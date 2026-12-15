import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const { targets } = JSON.parse(readFileSync(new URL('../catalogue.json', import.meta.url)))
const dependencies = new Map(targets.map(t => [t.id, t.requires]))

// Instantiate each provider once per invocation. Wasm checks function types at link time.
function link(modules, memory) {
  const instances = new Map()
  function load(id) {
    if (instances.has(id)) return instances.get(id)
    const module = modules.get(id)
    assert(module, 'missing module ' + id)
    const imports = Object.create(null)
    for (const entry of WebAssembly.Module.imports(module)) {
      if (entry.kind === 'memory' && entry.module === 'env' && entry.name === 'memory') {
        assert(!imports.env, 'duplicate memory import')
        imports.env = { memory }
      } else {
        assert(entry.kind === 'function' && dependencies.get(id).includes(entry.module),
               id + ' has undeclared import ' + entry.module + '.' + entry.name)
        imports[entry.module] = load(entry.module)
      }
    }
    if (id === 'verifier') assert(imports.env, 'verifier requires env.memory')
    const { exports } = new WebAssembly.Instance(module, imports)
    instances.set(id, exports)
    return exports
  }
  const verifier = load('verifier')
  assert.equal(instances.size, modules.size, 'unused provider')
  return verifier
}

export function runWasm(modules, inputs) {
  const memory = new WebAssembly.Memory({ initial: 65536, maximum: 65536 })
  const { verify_execution } = link(modules, memory)
  assert.equal(verify_execution.length, 10)
  const capacity = memory.buffer.byteLength
  let cursor = 0
  function reserve(size) {
    const start = cursor
    assert(size < 2 ** 32 && start < capacity, 'unrepresentable wasm32 region')
    cursor += Math.ceil(size / 8) * 8
    assert(cursor <= capacity, 'fixture exceeds runner budget')
    return start
  }
  const args = inputs.flatMap(input => {
    const offset = reserve(input.length)
    new Uint8Array(memory.buffer, offset, input.length).set(input)
    return [offset, input.length]
  })
  const output = reserve(8 * 1024 * 1024)
  assert(cursor < capacity, 'no addressable scratch region')
  const size = verify_execution(...args, output, cursor - output, cursor, capacity - cursor)
  assert.notEqual(size, -2, 'candidate rejected the supplied regions')
  assert.notEqual(size, -1, 'candidate exceeded the test budget')
  assert(Number.isInteger(size) && size > 0 && size <= cursor - output, 'invalid result length')
  inputs.forEach((input, i) => assert(Buffer.from(memory.buffer, args[2 * i], input.length).equals(input),
                                    'verifier wrote to an input'))
  return Buffer.from(memory.buffer, output, size)
}
