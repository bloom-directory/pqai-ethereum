import assert from 'node:assert/strict'

function word(hex) {
  assert.match(hex, /^[0-9a-f]{16}$/)
  return BigInt('0x' + hex)
}

// One scalar export per registered operation. The fixtures fix the arity.
export function operations(milestones, cases) {
  const ops = new Map()
  for (const { id } of milestones) {
    assert.match(id, /^field-k\.[a-z0-9-]+$/)
    const name = 'k_' + id.split('.')[1].replaceAll('-', '_')
    const vectors = cases[id].map(({ input, expected, kind, forbidden }) => {
      const result = word(expected)
      if (kind === 'negative') assert.notEqual(word(forbidden), result)
      return { args: input.map(word), result }
    })
    const arity = vectors[0].args.length
    assert(vectors.every(v => v.args.length === arity), id + ': inconsistent arity')
    ops.set(name, { id, arity, vectors })
  }
  return ops
}

export function exercise(module, ops, required) {
  assert.deepEqual(WebAssembly.Module.imports(module), [])
  for (const { name, kind } of WebAssembly.Module.exports(module)) {
    assert(kind === 'function' && ops.has(name), 'unexpected export ' + name)
  }
  const { exports } = new WebAssembly.Instance(module)
  const checked = new Set()
  for (const [name, { id, arity, vectors }] of ops) {
    if (!exports[name]) continue
    assert.equal(exports[name].length, arity, id)
    for (const { args, result } of vectors) {
      assert.equal(BigInt.asUintN(64, exports[name](...args)), result, id)
    }
    checked.add(id)
  }
  for (const id of required) assert(checked.has(id), 'missing export for ' + id)
  return exports
}
