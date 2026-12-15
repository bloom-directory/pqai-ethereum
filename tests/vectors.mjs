import assert from 'node:assert/strict'
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { replayModules } from './replay.mjs'
import { runWasm } from './abi.mjs'

const [checkout, corpus, candidate, ...providers] = process.argv.slice(2)
assert(corpus, 'Usage: node tests/vectors.mjs LEANVM FIXTURES [VERIFIER.wasm [target=path.wasm ...]]')
const { upstream } = JSON.parse(readFileSync(new URL('../catalogue.json', import.meta.url)))
const git = (...args) => execFileSync('git', ['-C', checkout, ...args], { encoding: 'utf8' }).trim()
assert.equal(git('rev-parse', 'HEAD'), upstream.commit)
assert.equal(git('status', '--porcelain', '--', 'crates/verifier'), '', 'modified Rust verifier')
const modules = candidate === '--replay' ? replayModules(providers[0]) : new Map()
if (candidate === '--replay') {
  assert(providers.length === 1 && modules, 'expected one replay bundle with verify_execution')
} else if (candidate) {
  modules.set('verifier', new WebAssembly.Module(readFileSync(candidate)))
  for (const arg of providers) {
    const at = arg.indexOf('=')
    const id = arg.slice(0, at)
    assert(at > 0 && !modules.has(id), 'expected a unique target=path.wasm')
    modules.set(id, new WebAssembly.Module(readFileSync(arg.slice(at + 1))))
  }
}
const files = ['bytecode.bin', 'public_input.bin', 'proof.bin']
const cases = readdirSync(corpus, { withFileTypes: true }).filter(d => d.isDirectory())
assert(cases.length, 'empty fixture corpus')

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
      if (candidate) assert(runWasm(modules, vector).equals(expected), label + ' differs from checked Rust')
      count++
    }
  }
  console.log(count, 'cases passed:', 'Rust', process.env.LEAN_VERIFY ? '+ Lean' : '',
              candidate ? '+ Wasm' : '(reference only)')
} finally {
  rmSync(temp, { recursive: true, force: true })
}
