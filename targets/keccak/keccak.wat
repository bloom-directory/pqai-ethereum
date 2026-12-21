(module
  (import "env" "memory" (memory 65536 65536))
  (func (export "keccak_permute")
    (param i32 i32 i32 i32 i32 i32) (result i32)
    ;; Locals 6..30 hold the final lanes for serialization.
    (local i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64)
    ;; Keep the error code below the condition for br_if to the function.
    i32.const -2
    local.get 1 i32.const 200 i32.eq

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
    local.get 3 i32.const 200 i32.lt_u br_if 0
    drop

    ;; Stack order is x + 5*y, with lane 24 at the top.
    local.get 0 i64.load offset=0
    local.get 0 i64.load offset=8
    local.get 0 i64.load offset=16
    local.get 0 i64.load offset=24
    local.get 0 i64.load offset=32
    local.get 0 i64.load offset=40
    local.get 0 i64.load offset=48
    local.get 0 i64.load offset=56
    local.get 0 i64.load offset=64
    local.get 0 i64.load offset=72
    local.get 0 i64.load offset=80
    local.get 0 i64.load offset=88
    local.get 0 i64.load offset=96
    local.get 0 i64.load offset=104
    local.get 0 i64.load offset=112
    local.get 0 i64.load offset=120
    local.get 0 i64.load offset=128
    local.get 0 i64.load offset=136
    local.get 0 i64.load offset=144
    local.get 0 i64.load offset=152
    local.get 0 i64.load offset=160
    local.get 0 i64.load offset=168
    local.get 0 i64.load offset=176
    local.get 0 i64.load offset=184
    local.get 0 i64.load offset=192

    ;; Each call consumes the state and a round constant, returning 25 lanes.
    i64.const 0x0000000000000001 call 1
    i64.const 0x0000000000008082 call 1
    i64.const 0x800000000000808a call 1
    i64.const 0x8000000080008000 call 1
    i64.const 0x000000000000808b call 1
    i64.const 0x0000000080000001 call 1
    i64.const 0x8000000080008081 call 1
    i64.const 0x8000000000008009 call 1
    i64.const 0x000000000000008a call 1
    i64.const 0x0000000000000088 call 1
    i64.const 0x0000000080008009 call 1
    i64.const 0x000000008000000a call 1
    i64.const 0x000000008000808b call 1
    i64.const 0x800000000000008b call 1
    i64.const 0x8000000000008089 call 1
    i64.const 0x8000000000008003 call 1
    i64.const 0x8000000000008002 call 1
    i64.const 0x8000000000000080 call 1
    i64.const 0x000000000000800a call 1
    i64.const 0x800000008000000a call 1
    i64.const 0x8000000080008081 call 1
    i64.const 0x8000000000008080 call 1
    i64.const 0x0000000080000001 call 1
    i64.const 0x8000000080008008 call 1
    local.set 30  local.set 29  local.set 28  local.set 27  local.set 26
    local.set 25  local.set 24  local.set 23  local.set 22  local.set 21
    local.set 20  local.set 19  local.set 18  local.set 17  local.set 16
    local.set 15  local.set 14  local.set 13  local.set 12  local.set 11
    local.set 10  local.set 9  local.set 8  local.set 7  local.set 6
    ;; Write only the 200-byte output.
    local.get 2 local.get 6 i64.store offset=0
    local.get 2 local.get 7 i64.store offset=8
    local.get 2 local.get 8 i64.store offset=16
    local.get 2 local.get 9 i64.store offset=24
    local.get 2 local.get 10 i64.store offset=32
    local.get 2 local.get 11 i64.store offset=40
    local.get 2 local.get 12 i64.store offset=48
    local.get 2 local.get 13 i64.store offset=56
    local.get 2 local.get 14 i64.store offset=64
    local.get 2 local.get 15 i64.store offset=72
    local.get 2 local.get 16 i64.store offset=80
    local.get 2 local.get 17 i64.store offset=88
    local.get 2 local.get 18 i64.store offset=96
    local.get 2 local.get 19 i64.store offset=104
    local.get 2 local.get 20 i64.store offset=112
    local.get 2 local.get 21 i64.store offset=120
    local.get 2 local.get 22 i64.store offset=128
    local.get 2 local.get 23 i64.store offset=136
    local.get 2 local.get 24 i64.store offset=144
    local.get 2 local.get 25 i64.store offset=152
    local.get 2 local.get 26 i64.store offset=160
    local.get 2 local.get 27 i64.store offset=168
    local.get 2 local.get 28 i64.store offset=176
    local.get 2 local.get 29 i64.store offset=184
    local.get 2 local.get 30 i64.store offset=192
    i32.const 200)

  ;; Parameters 0..24 are the input lanes, 25 is the round constant.
  (func (param i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64)
    (result i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64 i64)
    (local i64 i64 i64 i64 i64)
    ;; Column parity in locals 26..30.
    i64.const 0 local.get 0 i64.xor local.get 5 i64.xor local.get 10 i64.xor local.get 15 i64.xor local.get 20 i64.xor
    i64.const 0 local.get 1 i64.xor local.get 6 i64.xor local.get 11 i64.xor local.get 16 i64.xor local.get 21 i64.xor
    i64.const 0 local.get 2 i64.xor local.get 7 i64.xor local.get 12 i64.xor local.get 17 i64.xor local.get 22 i64.xor
    i64.const 0 local.get 3 i64.xor local.get 8 i64.xor local.get 13 i64.xor local.get 18 i64.xor local.get 23 i64.xor
    i64.const 0 local.get 4 i64.xor local.get 9 i64.xor local.get 14 i64.xor local.get 19 i64.xor local.get 24 i64.xor
    local.set 30  local.set 29  local.set 28  local.set 27  local.set 26

    ;; Theta, rho and pi. Read the entire previous state before replacing it.
    local.get 0 local.get 30 local.get 27 i64.const 1 i64.rotl i64.xor i64.xor i64.const 0 i64.rotl
    local.get 6 local.get 26 local.get 28 i64.const 1 i64.rotl i64.xor i64.xor i64.const 44 i64.rotl
    local.get 12 local.get 27 local.get 29 i64.const 1 i64.rotl i64.xor i64.xor i64.const 43 i64.rotl
    local.get 18 local.get 28 local.get 30 i64.const 1 i64.rotl i64.xor i64.xor i64.const 21 i64.rotl
    local.get 24 local.get 29 local.get 26 i64.const 1 i64.rotl i64.xor i64.xor i64.const 14 i64.rotl
    local.get 3 local.get 28 local.get 30 i64.const 1 i64.rotl i64.xor i64.xor i64.const 28 i64.rotl
    local.get 9 local.get 29 local.get 26 i64.const 1 i64.rotl i64.xor i64.xor i64.const 20 i64.rotl
    local.get 10 local.get 30 local.get 27 i64.const 1 i64.rotl i64.xor i64.xor i64.const 3 i64.rotl
    local.get 16 local.get 26 local.get 28 i64.const 1 i64.rotl i64.xor i64.xor i64.const 45 i64.rotl
    local.get 22 local.get 27 local.get 29 i64.const 1 i64.rotl i64.xor i64.xor i64.const 61 i64.rotl
    local.get 1 local.get 26 local.get 28 i64.const 1 i64.rotl i64.xor i64.xor i64.const 1 i64.rotl
    local.get 7 local.get 27 local.get 29 i64.const 1 i64.rotl i64.xor i64.xor i64.const 6 i64.rotl
    local.get 13 local.get 28 local.get 30 i64.const 1 i64.rotl i64.xor i64.xor i64.const 25 i64.rotl
    local.get 19 local.get 29 local.get 26 i64.const 1 i64.rotl i64.xor i64.xor i64.const 8 i64.rotl
    local.get 20 local.get 30 local.get 27 i64.const 1 i64.rotl i64.xor i64.xor i64.const 18 i64.rotl
    local.get 4 local.get 29 local.get 26 i64.const 1 i64.rotl i64.xor i64.xor i64.const 27 i64.rotl
    local.get 5 local.get 30 local.get 27 i64.const 1 i64.rotl i64.xor i64.xor i64.const 36 i64.rotl
    local.get 11 local.get 26 local.get 28 i64.const 1 i64.rotl i64.xor i64.xor i64.const 10 i64.rotl
    local.get 17 local.get 27 local.get 29 i64.const 1 i64.rotl i64.xor i64.xor i64.const 15 i64.rotl
    local.get 23 local.get 28 local.get 30 i64.const 1 i64.rotl i64.xor i64.xor i64.const 56 i64.rotl
    local.get 2 local.get 27 local.get 29 i64.const 1 i64.rotl i64.xor i64.xor i64.const 62 i64.rotl
    local.get 8 local.get 28 local.get 30 i64.const 1 i64.rotl i64.xor i64.xor i64.const 55 i64.rotl
    local.get 14 local.get 29 local.get 26 i64.const 1 i64.rotl i64.xor i64.xor i64.const 39 i64.rotl
    local.get 15 local.get 30 local.get 27 i64.const 1 i64.rotl i64.xor i64.xor i64.const 41 i64.rotl
    local.get 21 local.get 26 local.get 28 i64.const 1 i64.rotl i64.xor i64.xor i64.const 2 i64.rotl
    local.set 24  local.set 23  local.set 22  local.set 21  local.set 20
    local.set 19  local.set 18  local.set 17  local.set 16  local.set 15
    local.set 14  local.set 13  local.set 12  local.set 11  local.set 10
    local.set 9  local.set 8  local.set 7  local.set 6  local.set 5
    local.set 4  local.set 3  local.set 2  local.set 1  local.set 0

    ;; Chi uses the same snapshot for every lane. Iota affects only lane 0.
    local.get 0 local.get 1 i64.const -1 i64.xor local.get 2 i64.and i64.xor local.get 25 i64.xor
    local.get 1 local.get 2 i64.const -1 i64.xor local.get 3 i64.and i64.xor
    local.get 2 local.get 3 i64.const -1 i64.xor local.get 4 i64.and i64.xor
    local.get 3 local.get 4 i64.const -1 i64.xor local.get 0 i64.and i64.xor
    local.get 4 local.get 0 i64.const -1 i64.xor local.get 1 i64.and i64.xor
    local.get 5 local.get 6 i64.const -1 i64.xor local.get 7 i64.and i64.xor
    local.get 6 local.get 7 i64.const -1 i64.xor local.get 8 i64.and i64.xor
    local.get 7 local.get 8 i64.const -1 i64.xor local.get 9 i64.and i64.xor
    local.get 8 local.get 9 i64.const -1 i64.xor local.get 5 i64.and i64.xor
    local.get 9 local.get 5 i64.const -1 i64.xor local.get 6 i64.and i64.xor
    local.get 10 local.get 11 i64.const -1 i64.xor local.get 12 i64.and i64.xor
    local.get 11 local.get 12 i64.const -1 i64.xor local.get 13 i64.and i64.xor
    local.get 12 local.get 13 i64.const -1 i64.xor local.get 14 i64.and i64.xor
    local.get 13 local.get 14 i64.const -1 i64.xor local.get 10 i64.and i64.xor
    local.get 14 local.get 10 i64.const -1 i64.xor local.get 11 i64.and i64.xor
    local.get 15 local.get 16 i64.const -1 i64.xor local.get 17 i64.and i64.xor
    local.get 16 local.get 17 i64.const -1 i64.xor local.get 18 i64.and i64.xor
    local.get 17 local.get 18 i64.const -1 i64.xor local.get 19 i64.and i64.xor
    local.get 18 local.get 19 i64.const -1 i64.xor local.get 15 i64.and i64.xor
    local.get 19 local.get 15 i64.const -1 i64.xor local.get 16 i64.and i64.xor
    local.get 20 local.get 21 i64.const -1 i64.xor local.get 22 i64.and i64.xor
    local.get 21 local.get 22 i64.const -1 i64.xor local.get 23 i64.and i64.xor
    local.get 22 local.get 23 i64.const -1 i64.xor local.get 24 i64.and i64.xor
    local.get 23 local.get 24 i64.const -1 i64.xor local.get 20 i64.and i64.xor
    local.get 24 local.get 20 i64.const -1 i64.xor local.get 21 i64.and i64.xor))
