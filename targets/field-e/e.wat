(module
  (type $k_binary (func (param i64 i64) (result i64)))
  (type $codec (func (param i32 i32 i32 i32 i32 i32) (result i32)))
  (type $add (func (param i32 i32 i32 i32 i32 i32 i32 i32) (result i32)))
  (import "env" "memory" (memory 65536 65536))
  ;; Required by the addition milestone. Addition in K is XOR, so e_add
  ;; computes each coefficient inline and never calls the import.
  (import "field-k" "k_add" (func $k_add (type $k_binary)))
  (func (export "e_codec") (type $codec)
    ;; Keep the error code below the condition for br_if to the function.
    i32.const -2
    local.get 1 i32.const 24 i32.eq

    ;; Each start is aligned. For nonempty ranges -len is 2^32 - len,
    ;; so a region ending at exactly 2^32 is valid without adding in i32.
    local.get 0 i32.const 7 i32.and i32.const 0 i32.eq
    local.get 1 i32.const 0 i32.eq
    local.get 0 i32.const 0 local.get 1 i32.sub i32.le_u
    i32.or i32.and i32.and
    local.get 2 i32.const 7 i32.and i32.const 0 i32.eq
    local.get 3 i32.const 0 i32.eq
    local.get 2 i32.const 0 local.get 3 i32.sub i32.le_u
    i32.or i32.and i32.and
    local.get 4 i32.const 7 i32.and i32.const 0 i32.eq
    local.get 5 i32.const 0 i32.eq
    local.get 4 i32.const 0 local.get 5 i32.sub i32.le_u
    i32.or i32.and i32.and

    ;; Empty ranges are disjoint. Otherwise compare the length of the
    ;; earlier range with the distance between starts, in either order.
    local.get 1 i32.const 0 i32.eq local.get 3 i32.const 0 i32.eq i32.or
    local.get 0 local.get 2 i32.le_u
    local.get 1 local.get 2 local.get 0 i32.sub i32.le_u i32.and i32.or
    local.get 2 local.get 0 i32.le_u
    local.get 3 local.get 0 local.get 2 i32.sub i32.le_u i32.and i32.or
    i32.and
    local.get 1 i32.const 0 i32.eq local.get 5 i32.const 0 i32.eq i32.or
    local.get 0 local.get 4 i32.le_u
    local.get 1 local.get 4 local.get 0 i32.sub i32.le_u i32.and i32.or
    local.get 4 local.get 0 i32.le_u
    local.get 5 local.get 0 local.get 4 i32.sub i32.le_u i32.and i32.or
    i32.and
    local.get 3 i32.const 0 i32.eq local.get 5 i32.const 0 i32.eq i32.or
    local.get 2 local.get 4 i32.le_u
    local.get 3 local.get 4 local.get 2 i32.sub i32.le_u i32.and i32.or
    local.get 4 local.get 2 i32.le_u
    local.get 5 local.get 2 local.get 4 i32.sub i32.le_u i32.and i32.or
    i32.and
    i32.const 0 i32.eq br_if 0
    drop

    ;; Only a valid layout may return the short-output error.
    i32.const -1
    local.get 3 i32.const 24 i32.lt_u br_if 0
    drop

    ;; Read all three little-endian limbs before the first write.
    local.get 2 local.get 0 i64.load
    local.get 2 local.get 0 i64.load offset=8
    local.get 2 local.get 0 i64.load offset=16
    i64.store offset=16
    i64.store offset=8
    i64.store
    i32.const 24)

  ;; Arguments: left, left_len, right, right_len, out, out_len, scratch,
  ;; scratch_len. Both inputs are checked against out and scratch with the
  ;; codec's rules, and against each other.
  (func (export "e_add") (type $add)
    i32.const -2
    local.get 1 i32.const 24 i32.eq local.get 0 i32.const 7 i32.and
    i32.const 0 i32.eq local.get 1 i32.const 0 i32.eq local.get 0
    i32.const 0 local.get 1 i32.sub i32.le_u i32.or i32.and i32.and
    local.get 4 i32.const 7 i32.and i32.const 0 i32.eq local.get 5
    i32.const 0 i32.eq local.get 4 i32.const 0 local.get 5 i32.sub
    i32.le_u i32.or i32.and i32.and local.get 6 i32.const 7 i32.and
    i32.const 0 i32.eq local.get 7 i32.const 0 i32.eq local.get 6
    i32.const 0 local.get 7 i32.sub i32.le_u i32.or i32.and i32.and
    local.get 1 i32.const 0 i32.eq local.get 5 i32.const 0 i32.eq
    i32.or local.get 0 local.get 4 i32.le_u local.get 1 local.get 4
    local.get 0 i32.sub i32.le_u i32.and i32.or local.get 4 local.get 0
    i32.le_u local.get 5 local.get 0 local.get 4 i32.sub i32.le_u
    i32.and i32.or i32.and local.get 1 i32.const 0 i32.eq local.get 7
    i32.const 0 i32.eq i32.or local.get 0 local.get 6 i32.le_u local.get 1
    local.get 6 local.get 0 i32.sub i32.le_u i32.and i32.or local.get 6
    local.get 0 i32.le_u local.get 7 local.get 0 local.get 6 i32.sub
    i32.le_u i32.and i32.or i32.and local.get 5 i32.const 0 i32.eq
    local.get 7 i32.const 0 i32.eq i32.or local.get 4 local.get 6
    i32.le_u local.get 5 local.get 6 local.get 4 i32.sub i32.le_u
    i32.and i32.or local.get 6 local.get 4 i32.le_u local.get 7 local.get 4
    local.get 6 i32.sub i32.le_u i32.and i32.or i32.and local.get 3
    i32.const 24 i32.eq local.get 2 i32.const 7 i32.and i32.const 0
    i32.eq local.get 3 i32.const 0 i32.eq local.get 2 i32.const 0
    local.get 3 i32.sub i32.le_u i32.or i32.and i32.and local.get 4
    i32.const 7 i32.and i32.const 0 i32.eq local.get 5 i32.const 0
    i32.eq local.get 4 i32.const 0 local.get 5 i32.sub i32.le_u i32.or
    i32.and i32.and local.get 6 i32.const 7 i32.and i32.const 0 i32.eq
    local.get 7 i32.const 0 i32.eq local.get 6 i32.const 0 local.get 7
    i32.sub i32.le_u i32.or i32.and i32.and local.get 3 i32.const 0
    i32.eq local.get 5 i32.const 0 i32.eq i32.or local.get 2 local.get 4
    i32.le_u local.get 3 local.get 4 local.get 2 i32.sub i32.le_u
    i32.and i32.or local.get 4 local.get 2 i32.le_u local.get 5 local.get 2
    local.get 4 i32.sub i32.le_u i32.and i32.or i32.and local.get 3
    i32.const 0 i32.eq local.get 7 i32.const 0 i32.eq i32.or local.get 2
    local.get 6 i32.le_u local.get 3 local.get 6 local.get 2 i32.sub
    i32.le_u i32.and i32.or local.get 6 local.get 2 i32.le_u local.get 7
    local.get 2 local.get 6 i32.sub i32.le_u i32.and i32.or i32.and
    local.get 5 i32.const 0 i32.eq local.get 7 i32.const 0 i32.eq
    i32.or local.get 4 local.get 6 i32.le_u local.get 5 local.get 6
    local.get 4 i32.sub i32.le_u i32.and i32.or local.get 6 local.get 4
    i32.le_u local.get 7 local.get 4 local.get 6 i32.sub i32.le_u
    i32.and i32.or i32.and i32.and local.get 1 i32.const 0 i32.eq
    local.get 3 i32.const 0 i32.eq i32.or local.get 0 local.get 2
    i32.le_u local.get 1 local.get 2 local.get 0 i32.sub i32.le_u
    i32.and i32.or local.get 2 local.get 0 i32.le_u local.get 3 local.get 0
    local.get 2 i32.sub i32.le_u i32.and i32.or i32.and i32.const 0
    i32.eq
    br_if 0
    drop

    i32.const -1
    local.get 5 i32.const 24 i32.lt_u br_if 0
    drop

    ;; Load and add all three coefficients before the first write.
    local.get 4 local.get 0 i64.load local.get 2 i64.load i64.xor
    local.get 4 local.get 0 i64.load offset=8 local.get 2 i64.load offset=8 i64.xor
    local.get 4 local.get 0 i64.load offset=16 local.get 2 i64.load offset=16 i64.xor
    i64.store offset=16
    i64.store offset=8
    i64.store
    i32.const 24))
