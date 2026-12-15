import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { test } from 'node:test'
import { runWasm } from './abi.mjs'

const memory = '(import "env" "memory" (memory 65536 65536))'
function compile(wat) {
  const image = process.env.LTP_IMAGE
  const args = image ? ['docker', 'run', '--rm', '-i', '--network', 'none', image] : []
  const [cmd, ...rest] = [...args, 'wasm-tools', 'parse']
  return new WebAssembly.Module(execFileSync(cmd, rest, { input: wat }))
}

const provider = compile(`(module ${memory}
  (func (export "load") (param i32) (result i32) local.get 0 i32.load8_u))`)
const verifier = compile(`(module ${memory}
  (import "field-e" "load" (func $load (param i32) (result i32)))
  (func (export "verify_execution")
    (param i32 i32 i32 i32 i32 i32 i32 i32 i32 i32) (result i32)
    (local $last i32)
    local.get 8 local.get 9 i32.add i32.const 1 i32.sub local.set $last
    local.get $last i32.const -1 i32.ne if unreachable end
    local.get $last local.get 0 i32.load8_u i32.store8
    local.get 6 local.get $last call $load i32.store8
    i32.const 1))`)
const inputs = [Buffer.of(42), Buffer.alloc(32), Buffer.of(1)]

test('provider sees the last byte of the same 4 GiB memory', () => {
  const modules = new Map([['verifier', verifier], ['field-e', provider]])
  assert.deepEqual(runWasm(modules, inputs), Buffer.of(42))
})

test('missing provider and undeclared import fail', () => {
  const modules = new Map([['verifier', verifier]])
  assert.throws(() => runWasm(modules, inputs), /missing module field-e/)
  modules.set('field-e', verifier)
  assert.throws(() => runWasm(modules, inputs), /undeclared import/)
})
