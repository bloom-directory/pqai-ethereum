import { operations, exercise } from './field-registry.mjs'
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
const { milestones } = JSON.parse(readFileSync(new URL('milestones.json', dir)))
const ops = operations(milestones, cases)
for (const [name, { vectors }] of ops) {
  for (const { args: [x, y], result } of vectors) {
    if (name === 'k_add') assert.equal(result, x ^ y)
    if (name === 'k_mul') assert.equal(result, product(x, y))
    if (name === 'k_square') assert.equal(result, product(x, x))
    if (name === 'k_inv') assert.equal(x === 0n ? result : product(x, result), x === 0n ? 0n : 1n)
  }
}
console.log('Verified fixtures for', [...ops.keys()].join(', '))
if (process.argv.includes('--fixtures')) process.exit(0)

const wat = fileURLToPath(new URL('k.wat', dir))
const args = process.argv.slice(2)
const binary = args.find(arg => !arg.startsWith('--'))
const bytes = binary ? readFileSync(binary) : execFileSync('wasm-tools', ['parse', wat])
const required = ['field-k.add', ...args.filter(a => a.startsWith('--require=')).map(a => a.slice(10))]
if (args.includes('--mul')) required.push('field-k.mul')
const { k_add, k_mul } = exercise(new WebAssembly.Module(bytes), ops, required)

// Exercise every ordered pair of basis elements, including cancellation.
for (let i = 0n; i < 64n; i++) {
  for (let j = 0n; j < 64n; j++) {
    const x = 1n << i, y = 1n << j
    assert.equal(BigInt.asUintN(64, k_add(x, y)), i === j ? 0n : x + y)
    if (k_mul) assert.equal(BigInt.asUintN(64, k_mul(x, y)), product(x, y))
  }
}
console.log('4096 basis pairs passed')
