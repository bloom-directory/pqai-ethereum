import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { test } from 'node:test'
import { createHash } from 'node:crypto'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { tmpdir } from 'node:os'
import { replayModules } from './replay.mjs'
import { runWasm } from './abi.mjs'

const memory = '(import "env" "memory" (memory 65536 65536))'
const binaries = new WeakMap()
function compile(wat) {
  const image = process.env.LTP_IMAGE
  const args = image ? ['docker', 'run', '--rm', '-i', '--network', 'none', image] : []
  const [cmd, ...rest] = [...args, 'wasm-tools', 'parse']
  const bytes = execFileSync(cmd, rest, { input: wat })
  const module = new WebAssembly.Module(bytes)
  binaries.set(module, bytes)
  return module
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

test('registered unary field exports run their fixtures and unregistered exports fail', async () => {
  const { operations, exercise } = await import('./field-registry.mjs')
  const id = 'field-k.identity'
  const word = 'fffffffffffffffe'
  const ops = operations([{ id }], { [id]: [{ input: [word], expected: word }] })
  const module = compile('(module (func (export "k_identity") (param i64) (result i64) local.get 0))')
  exercise(module, ops, [id])
  assert.throws(() => exercise(module, new Map(), []), /unexpected export/)
  assert.throws(() => exercise(module, ops, ['field-k.missing']), /missing export/)
  ops.get('k_identity').vectors[0].result = 1n
  assert.throws(() => exercise(module, ops, [id]), /field-k.identity/)
})

test('conformance uses only the linked bytes from the current replay', t => {
  const dir = mkdtempSync(join(tmpdir(), 'replay-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  function artifact(id, module) {
    const bytes = binaries.get(module)
    const file = id + '.wasm'
    writeFileSync(join(dir, file), bytes)
    return { name: id, file, source: 'targets/' + id + '/test.wat',
             sha256: createHash('sha256').update(bytes).digest('hex') }
  }
  const own = artifact('verifier', verifier)
  const dep = artifact('field-e', provider)
  const execution = { id: 'verifier.execution', status: 'open', artifacts: ['verifier', 'field-e'] }
  const root = { artifacts: [], milestones: [execution] }
  const targets = { verifier: root, 'field-e': { artifacts: [{ ...dep }] } }
  function read() {
    writeFileSync(join(dir, 'manifest.json'), JSON.stringify({ revision: 'test', schema_version: 2, targets }))
    return replayModules(dir, 'test')
  }
  assert.equal(read(), null)
  root.artifacts.push(own)
  assert.throws(read, /expected one replayed module/)
  root.artifacts.push(dep)
  assert.deepEqual(runWasm(read(), inputs), Buffer.of(42))
  execution.status = 'proved'
  assert.deepEqual(runWasm(read(), inputs), Buffer.of(42))
  assert.throws(() => replayModules(dir, 'other'), /wrong replay revision/)
  execution.artifacts.pop()
  assert.throws(read, /unbound module/)
  execution.artifacts.push('field-e')
  targets['field-e'].artifacts[0].sha256 = 'wrong'
  assert.throws(read, /provider replay mismatch/)
  targets['field-e'].artifacts[0].sha256 = dep.sha256
  writeFileSync(join(dir, dep.file), 'changed')
  assert.throws(read, /changed bytes/)
  root.artifacts = [artifact('verifier', provider)]
  assert.throws(read, /missing verify_execution/)
})
