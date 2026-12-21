(module
  (import "env" "memory" (memory 65536 65536))
  (import "field-e" "e_codec" (func (param i32 i32 i32 i32 i32 i32) (result i32)))
  (func (export "hash_halves")
    (param i32 i32 i32 i32 i32 i32) (result i32)
    ;; Locals 6, 7 and 8 cache exclusive ends in i64 so 4 GiB fits.
    (local i64 i64 i64)
    local.get 0 i64.extend_i32_u i64.const 32 i64.add local.set 6
    local.get 2 i64.extend_i32_u local.get 3 i64.extend_i32_u i64.add local.set 7
    local.get 4 i64.extend_i32_u local.get 5 i64.extend_i32_u i64.add local.set 8
    i32.const -2
    local.get 1 i32.const 32 i32.eq
    ;; The low three bits of all starts must vanish together.
    local.get 0 local.get 2 i32.or local.get 4 i32.or i32.const 7 i32.and i32.eqz i32.and
    local.get 6 i64.const 4294967296 i64.le_u i32.and
    local.get 7 i64.const 4294967296 i64.le_u i32.and
    local.get 8 i64.const 4294967296 i64.le_u i32.and
    ;; Empty ranges never overlap. A valid input is always 32 bytes.
    local.get 3 i32.eqz
    local.get 6 local.get 2 i64.extend_i32_u i64.le_u i32.or
    local.get 7 local.get 0 i64.extend_i32_u i64.le_u i32.or i32.and
    local.get 5 i32.eqz
    local.get 6 local.get 4 i64.extend_i32_u i64.le_u i32.or
    local.get 8 local.get 0 i64.extend_i32_u i64.le_u i32.or i32.and
    local.get 3 i32.eqz local.get 5 i32.eqz i32.or
    local.get 7 local.get 4 i64.extend_i32_u i64.le_u i32.or
    local.get 8 local.get 2 i64.extend_i32_u i64.le_u i32.or i32.and
    i32.eqz br_if 0
    drop
    ;; Only a valid layout may return the short-output error.
    i32.const -1
    local.get 3 i32.const 48 i32.lt_u br_if 0
    drop

    ;; Stack six address/value pairs, then store in reverse order.
    ;; Each pair of digest words is followed by a zero coefficient.
    local.get 2 local.get 0 i64.load
    local.get 2 local.get 0 i64.load offset=8
    local.get 2 i64.const 0
    local.get 2 local.get 0 i64.load offset=16
    local.get 2 local.get 0 i64.load offset=24
    local.get 2 i64.const 0
    i64.store offset=40
    i64.store offset=32
    i64.store offset=24
    i64.store offset=16
    i64.store offset=8
    i64.store
    i32.const 48))
