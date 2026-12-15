import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'

const dir = new URL('../targets/field-k/', import.meta.url)
// Reference via a full polynomial product followed by long division.
function product(x, y) {
  let p = 0n
  for (; y; y >>= 1n, x <<= 1n) if (y & 1n) p ^= x
  for (let i = 126n; i >= 64n; i--) {
    if ((p >> i) & 1n) p ^= 0x1000000000000001bn << (i - 64n)
  }
  return p
}

const { cases } = JSON.parse(readFileSync(new URL('fixtures.json', dir), 'utf8'))
function word(hex) {
  assert.match(hex, /^[0-9a-f]{16}$/)
  return BigInt('0x' + hex)
}
const vectors = []
for (const [id, reference] of [['field-k.add', (x, y) => x ^ y], ['field-k.mul', product]]) {
  for (const { kind, input, expected, forbidden } of cases[id]) {
    assert.equal(input.length, 2)
    const [x, y] = input.map(word)
    assert.equal(reference(x, y), word(expected), id)
    if (kind === 'negative') assert.notEqual(word(forbidden), word(expected))
    vectors.push([x, y])
  }
}
console.log(vectors.length, 'field fixtures verified')
if (process.argv.includes('--fixtures')) process.exit(0)

const wat = fileURLToPath(new URL('k.wat', dir))
const binary = process.argv.slice(2).find(arg => arg !== '--mul')
const bytes = binary ? readFileSync(binary) : execFileSync('wasm-tools', ['parse', wat])
const module = new WebAssembly.Module(bytes)
assert.deepEqual(WebAssembly.Module.imports(module), [])
for (const { name, kind } of WebAssembly.Module.exports(module)) {
  assert(kind === 'function' && ['k_add', 'k_mul'].includes(name), 'unexpected export ' + name)
}
const { k_add, k_mul } = new WebAssembly.Instance(module).exports
assert.equal(k_add.length, 2)

if (k_mul || process.argv.includes('--mul')) assert.equal(k_mul?.length, 2)
function check(x, y, expected) {
  if (k_mul) assert.equal(BigInt.asUintN(64, k_mul(x, y)), product(x, y))
  assert.equal(BigInt.asUintN(64, k_add(x, y)), expected, x.toString(16) + ' + ' + y.toString(16))
}
for (const [x, y] of vectors) check(x, y, x ^ y)

// Exercise every ordered pair of basis elements, including cancellation.
for (let i = 0n; i < 64n; i++) {
  for (let j = 0n; j < 64n; j++) {
    const x = 1n << i, y = 1n << j
    check(x, y, i === j ? 0n : x + y)
  }
}
console.log(k_mul ? 'add + mul' : 'add', vectors.length + ' examples and 4096 basis pairs passed')
