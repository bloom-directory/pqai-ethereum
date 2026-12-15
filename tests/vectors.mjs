import assert from 'node:assert/strict'
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const [checkout, corpus, candidate] = process.argv.slice(2)
assert(corpus, 'Usage: node tests/vectors.mjs LEANVM FIXTURES [VERIFIER.wasm]')
const { upstream } = JSON.parse(readFileSync(new URL('../catalogue.json', import.meta.url)))
const git = (...args) => execFileSync('git', ['-C', checkout, ...args], { encoding: 'utf8' }).trim()
assert.equal(git('rev-parse', 'HEAD'), upstream.commit)
assert.equal(git('status', '--porcelain', '--', 'crates/verifier'), '', 'modified Rust verifier')
const wasm = candidate && new WebAssembly.Module(readFileSync(candidate))
if (wasm) assert.deepEqual(WebAssembly.Module.imports(wasm), [
  { module: 'env', name: 'memory', kind: 'memory' }
])
const files = ['bytecode.bin', 'public_input.bin', 'proof.bin']
const cases = readdirSync(corpus, { withFileTypes: true }).filter(d => d.isDirectory())
assert(cases.length, 'empty fixture corpus')

function runWasm(inputs) {
  const memory = new WebAssembly.Memory({ initial: 1024, maximum: 1024 })
  const { verify_execution } = new WebAssembly.Instance(wasm, { env: { memory } }).exports
  assert.equal(verify_execution.length, 10)
  const bytes = Buffer.from(memory.buffer)
  let cursor = 0
  function reserve(size) {
    const start = cursor
    cursor += Math.ceil(size / 8) * 8
    assert(cursor <= bytes.length, 'fixture exceeds runner budget')
    return start
  }
  const args = inputs.flatMap(input => {
    const offset = reserve(input.length)
    bytes.set(input, offset)
    return [offset, input.length]
  })
  const output = reserve(8 * 1024 * 1024)
  const size = verify_execution(...args, output, cursor - output, cursor, bytes.length - cursor)
  assert.notEqual(size, -1, 'candidate exceeded the test budget')
  assert(Number.isInteger(size) && size > 0 && size <= cursor - output, 'invalid result length')
  inputs.forEach((input, i) => assert(bytes.subarray(args[2 * i], args[2 * i] + input.length).equals(input),
                                    'verifier wrote to an input'))
  return bytes.subarray(output, output + size)
}

const temp = mkdtempSync(join(tmpdir(), 'pqai-'))
try {
  const lib = join(temp, 'libverifier.rlib')
  const oracle = join(temp, 'oracle')
  const compile = (...args) => execFileSync('rustc', ['--edition=2024', '-O', ...args])
  compile('--crate-type=rlib', '--crate-name=verifier', resolve(checkout, 'crates/verifier/src/lib.rs'), '-o', lib)
  compile(fileURLToPath(new URL('oracle.rs', import.meta.url)), '--extern', 'verifier=' + lib, '-o', oracle)
  let count = 0
  for (const entry of cases) {
    const inputs = files.map(name => readFileSync(join(corpus, entry.name, name)))
    const [bc, pub, proof] = inputs
    const changed = Buffer.from(pub)
    changed[0] ^= 1
    const bad = Buffer.from(proof)
    bad[8] ^= 1
    const variants = {
      honest: inputs,
      bytecode: [bc.subarray(1), pub, proof],
      public: [bc, changed, proof],
      scalar: [bc, pub, bad],
      truncated: [bc, pub, proof.subarray(0, -1)],
      extended: [bc, pub, Buffer.concat([proof, Buffer.of(0)])]
    }
    for (const [name, vector] of Object.entries(variants)) {
      const label = entry.name + '/' + name
      const paths = files.map((file, i) => {
        const path = join(temp, file)
        writeFileSync(path, vector[i])
        return path
      })
      const expected = execFileSync(oracle, paths, { maxBuffer: 8 * 1024 * 1024 })
      assert.equal(expected[0], name === 'honest' ? 0 : 1, label)
      if (process.env.LEAN_VERIFY) {
        const lean = spawnSync(process.env.LEAN_VERIFY, paths, { encoding: 'utf8' })
        assert.equal(lean.status, expected[0], label)
        assert(!lean.stderr.includes('PANIC'), label)
        assert.equal(lean.stdout.trim().split('\n').at(-1), expected[0] ? 'verification failed' : 'verification succeeded', label)
      }
      if (wasm) assert(runWasm(vector).equals(expected), label + ' differs from checked Rust')
      count++
    }
  }
  console.log(count, 'cases passed:', 'Rust', process.env.LEAN_VERIFY ? '+ Lean' : '',
              wasm ? '+ Wasm' : '(reference only)')
} finally {
  rmSync(temp, { recursive: true, force: true })
}
