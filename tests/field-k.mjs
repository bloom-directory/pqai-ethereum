import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'

const dir = new URL('../targets/field-k/', import.meta.url)
const wat = fileURLToPath(new URL('k.wat', dir))
const bytes = process.argv[2] ? readFileSync(process.argv[2]) : execFileSync('wasm-tools', ['parse', wat])
const module = new WebAssembly.Module(bytes)
assert.deepEqual(WebAssembly.Module.imports(module), [])
assert.deepEqual(WebAssembly.Module.exports(module), [{ name: 'k_add', kind: 'function' }])
const { k_add } = new WebAssembly.Instance(module).exports
assert.equal(k_add.length, 2)

function check(x, y, expected) {
  assert.equal(BigInt.asUintN(64, k_add(x, y)), expected, x.toString(16) + ' + ' + y.toString(16))
}
const vectors = JSON.parse(readFileSync(new URL('fixtures.json', dir), 'utf8'))
for (const row of vectors) check(...row.map(hex => BigInt('0x' + hex)))

// Exercise every ordered pair of basis elements, including cancellation.
for (let i = 0n; i < 64n; i++) {
  for (let j = 0n; j < 64n; j++) {
    const x = 1n << i, y = 1n << j
    check(x, y, i === j ? 0n : x + y)
  }
}
console.log(vectors.length + ' examples and 4096 basis pairs passed')
