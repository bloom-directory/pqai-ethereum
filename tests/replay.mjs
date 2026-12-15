import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

// Follow actual function imports, not the larger set of logical prerequisites.
// Every loaded module must be present in the verifier's own replay and match
// the independently replayed artifact of the target that owns the source.
export function replayModules(directory, revision = execFileSync('git', ['rev-parse', 'HEAD'], { encoding: 'utf8' }).trim()) {
  const manifest = JSON.parse(readFileSync(join(directory, 'manifest.json')))
  assert.equal(manifest.schema_version, 2)
  assert.equal(manifest.revision, revision, 'wrong replay revision')
  const root = manifest.targets.verifier
  if (!root) return null
  const execution = root.milestones.find(m => m.id === 'verifier.execution')
  const proved = execution?.status === 'proved'
  if (!root.artifacts.length && !proved) return null

  const modules = new Map()
  function load(id) {
    if (modules.has(id)) return modules.get(id)
    const matches = root.artifacts.filter(a => a.source.startsWith('targets/' + id + '/'))
    assert.equal(matches.length, 1, 'expected one replayed module for ' + id)
    const artifact = matches[0]
    const owner = manifest.targets[id]?.artifacts.find(a => a.source === artifact.source)
    assert(owner && owner.sha256 === artifact.sha256 && owner.name === artifact.name,
           'provider replay mismatch for ' + id)
    if (proved) assert(execution.artifacts.includes(artifact.name), 'unbound module ' + id)
    const bytes = readFileSync(join(directory, artifact.file))
    assert.equal(createHash('sha256').update(bytes).digest('hex'), artifact.sha256, 'changed bytes for ' + id)
    const module = new WebAssembly.Module(bytes)
    modules.set(id, module)
    return module
  }

  const entry = load('verifier')
  if (!WebAssembly.Module.exports(entry).some(e => e.name === 'verify_execution')) {
    assert(!proved, 'proved verifier missing verify_execution')
    return null
  }
  for (const module of modules.values()) {
    for (const dep of WebAssembly.Module.imports(module)) {
      if (dep.kind === 'function') load(dep.module)
    }
  }
  return modules
}

if (resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  console.log(replayModules(process.argv[2]) ? 'true' : 'false')
}
