(module
  (import "env" "memory" (memory 65536 65536))
  (import "keccak" "keccak_permute" (func $permute (param i32 i32 i32 i32 i32 i32) (result i32)))

  ;; hash_digest(input, input_len, out, out_len, scratch, scratch_len) -> i32
  ;; Locals: 6 in_ptr, 7 remaining, 8 state2, 9 byte_counter, 10 state2_ptr, 11 pad_addr
  (func (export "hash_digest") (param i32 i32 i32 i32 i32 i32) (result i32)
    (local i32 i32 i32 i32 i32 i32)

    ;; ---- guard: invalid regions return -2, store unchanged ----
    i32.const -2
    ;; fits(input, input_len)
    local.get 0 i32.const 7 i32.and i32.const 0 i32.eq
    local.get 1 i32.const 0 i32.eq
    local.get 0 i32.const 0 local.get 1 i32.sub i32.le_u
    i32.or i32.and
    ;; fits(out, out_len)
    local.get 2 i32.const 7 i32.and i32.const 0 i32.eq
    local.get 3 i32.const 0 i32.eq
    local.get 2 i32.const 0 local.get 3 i32.sub i32.le_u
    i32.or i32.and
    i32.and
    ;; fits(scratch, scratch_len)
    local.get 4 i32.const 7 i32.and i32.const 0 i32.eq
    local.get 5 i32.const 0 i32.eq
    local.get 4 i32.const 0 local.get 5 i32.sub i32.le_u
    i32.or i32.and
    i32.and
    ;; apart(input, input_len, out, out_len)
    local.get 1 i32.const 0 i32.eq local.get 3 i32.const 0 i32.eq i32.or
    local.get 0 local.get 2 i32.le_u
    local.get 1 local.get 2 local.get 0 i32.sub i32.le_u i32.and i32.or
    local.get 2 local.get 0 i32.le_u
    local.get 3 local.get 0 local.get 2 i32.sub i32.le_u i32.and i32.or
    i32.and
    ;; apart(input, input_len, scratch, scratch_len)
    local.get 1 i32.const 0 i32.eq local.get 5 i32.const 0 i32.eq i32.or
    local.get 0 local.get 4 i32.le_u
    local.get 1 local.get 4 local.get 0 i32.sub i32.le_u i32.and i32.or
    local.get 4 local.get 0 i32.le_u
    local.get 5 local.get 0 local.get 4 i32.sub i32.le_u i32.and i32.or
    i32.and
    ;; apart(out, out_len, scratch, scratch_len)
    local.get 3 i32.const 0 i32.eq local.get 5 i32.const 0 i32.eq i32.or
    local.get 2 local.get 4 i32.le_u
    local.get 3 local.get 4 local.get 2 i32.sub i32.le_u i32.and i32.or
    local.get 4 local.get 2 i32.le_u
    local.get 5 local.get 2 local.get 4 i32.sub i32.le_u i32.and i32.or
    i32.and
    i32.const 0 i32.eq br_if 0
    drop

    ;; ---- guard: short output or short scratch return -1, store unchanged ----
    i32.const -1
    local.get 3 i32.const 32 i32.lt_u
    local.get 5 i32.const 400 i32.lt_u
    i32.or br_if 0
    drop

    ;; ---- zero the 200-byte running state at scratch ----
    local.get 4 i64.const 0 i64.store offset=0
    local.get 4 i64.const 0 i64.store offset=8
    local.get 4 i64.const 0 i64.store offset=16
    local.get 4 i64.const 0 i64.store offset=24
    local.get 4 i64.const 0 i64.store offset=32
    local.get 4 i64.const 0 i64.store offset=40
    local.get 4 i64.const 0 i64.store offset=48
    local.get 4 i64.const 0 i64.store offset=56
    local.get 4 i64.const 0 i64.store offset=64
    local.get 4 i64.const 0 i64.store offset=72
    local.get 4 i64.const 0 i64.store offset=80
    local.get 4 i64.const 0 i64.store offset=88
    local.get 4 i64.const 0 i64.store offset=96
    local.get 4 i64.const 0 i64.store offset=104
    local.get 4 i64.const 0 i64.store offset=112
    local.get 4 i64.const 0 i64.store offset=120
    local.get 4 i64.const 0 i64.store offset=128
    local.get 4 i64.const 0 i64.store offset=136
    local.get 4 i64.const 0 i64.store offset=144
    local.get 4 i64.const 0 i64.store offset=152
    local.get 4 i64.const 0 i64.store offset=160
    local.get 4 i64.const 0 i64.store offset=168
    local.get 4 i64.const 0 i64.store offset=176
    local.get 4 i64.const 0 i64.store offset=184
    local.get 4 i64.const 0 i64.store offset=192

    ;; ---- loop setup ----
    local.get 0 local.set 6   ;; in_ptr = input
    local.get 1 local.set 7   ;; remaining = input_len
    local.get 4 i32.const 200 i32.add local.set 8   ;; state2 = scratch + 200

    ;; ---- absorb full 136-byte blocks ----
    (block $exit
      (loop $body
        ;; while remaining >= 136
        local.get 7 i32.const 136 i32.lt_u br_if 1

        ;; state2[0..136) = scratch[0..136) XOR input[in_ptr..in_ptr+136)
        local.get 8
        local.get 6 i64.load offset=0
        local.get 4 i64.load offset=0
        i64.xor
        i64.store offset=0
        local.get 8
        local.get 6 i64.load offset=8
        local.get 4 i64.load offset=8
        i64.xor
        i64.store offset=8
        local.get 8
        local.get 6 i64.load offset=16
        local.get 4 i64.load offset=16
        i64.xor
        i64.store offset=16
        local.get 8
        local.get 6 i64.load offset=24
        local.get 4 i64.load offset=24
        i64.xor
        i64.store offset=24
        local.get 8
        local.get 6 i64.load offset=32
        local.get 4 i64.load offset=32
        i64.xor
        i64.store offset=32
        local.get 8
        local.get 6 i64.load offset=40
        local.get 4 i64.load offset=40
        i64.xor
        i64.store offset=40
        local.get 8
        local.get 6 i64.load offset=48
        local.get 4 i64.load offset=48
        i64.xor
        i64.store offset=48
        local.get 8
        local.get 6 i64.load offset=56
        local.get 4 i64.load offset=56
        i64.xor
        i64.store offset=56
        local.get 8
        local.get 6 i64.load offset=64
        local.get 4 i64.load offset=64
        i64.xor
        i64.store offset=64
        local.get 8
        local.get 6 i64.load offset=72
        local.get 4 i64.load offset=72
        i64.xor
        i64.store offset=72
        local.get 8
        local.get 6 i64.load offset=80
        local.get 4 i64.load offset=80
        i64.xor
        i64.store offset=80
        local.get 8
        local.get 6 i64.load offset=88
        local.get 4 i64.load offset=88
        i64.xor
        i64.store offset=88
        local.get 8
        local.get 6 i64.load offset=96
        local.get 4 i64.load offset=96
        i64.xor
        i64.store offset=96
        local.get 8
        local.get 6 i64.load offset=104
        local.get 4 i64.load offset=104
        i64.xor
        i64.store offset=104
        local.get 8
        local.get 6 i64.load offset=112
        local.get 4 i64.load offset=112
        i64.xor
        i64.store offset=112
        local.get 8
        local.get 6 i64.load offset=120
        local.get 4 i64.load offset=120
        i64.xor
        i64.store offset=120
        local.get 8
        local.get 6 i64.load offset=128
        local.get 4 i64.load offset=128
        i64.xor
        i64.store offset=128

        ;; state2[136..200) = scratch[136..200)
        local.get 8
        local.get 4 i64.load offset=136
        i64.store offset=136
        local.get 8
        local.get 4 i64.load offset=144
        i64.store offset=144
        local.get 8
        local.get 4 i64.load offset=152
        i64.store offset=152
        local.get 8
        local.get 4 i64.load offset=160
        i64.store offset=160
        local.get 8
        local.get 4 i64.load offset=168
        i64.store offset=168
        local.get 8
        local.get 4 i64.load offset=176
        i64.store offset=176
        local.get 8
        local.get 4 i64.load offset=184
        i64.store offset=184
        local.get 8
        local.get 4 i64.load offset=192
        i64.store offset=192

        ;; scratch = keccak_permute(state2, 200, scratch, 200, 0, 0)
        local.get 8 i32.const 200 local.get 4 i32.const 200 i32.const 0 i32.const 0 call 0 drop

        local.get 6 i32.const 136 i32.add local.set 6
        local.get 7 i32.const 136 i32.sub local.set 7
        br 0
      )
    )

    ;; ---- final padded block ----
    ;; state2 = scratch (copy all 200 bytes)
    local.get 8
    local.get 4 i64.load offset=0
    i64.store offset=0
    local.get 8
    local.get 4 i64.load offset=8
    i64.store offset=8
    local.get 8
    local.get 4 i64.load offset=16
    i64.store offset=16
    local.get 8
    local.get 4 i64.load offset=24
    i64.store offset=24
    local.get 8
    local.get 4 i64.load offset=32
    i64.store offset=32
    local.get 8
    local.get 4 i64.load offset=40
    i64.store offset=40
    local.get 8
    local.get 4 i64.load offset=48
    i64.store offset=48
    local.get 8
    local.get 4 i64.load offset=56
    i64.store offset=56
    local.get 8
    local.get 4 i64.load offset=64
    i64.store offset=64
    local.get 8
    local.get 4 i64.load offset=72
    i64.store offset=72
    local.get 8
    local.get 4 i64.load offset=80
    i64.store offset=80
    local.get 8
    local.get 4 i64.load offset=88
    i64.store offset=88
    local.get 8
    local.get 4 i64.load offset=96
    i64.store offset=96
    local.get 8
    local.get 4 i64.load offset=104
    i64.store offset=104
    local.get 8
    local.get 4 i64.load offset=112
    i64.store offset=112
    local.get 8
    local.get 4 i64.load offset=120
    i64.store offset=120
    local.get 8
    local.get 4 i64.load offset=128
    i64.store offset=128
    local.get 8
    local.get 4 i64.load offset=136
    i64.store offset=136
    local.get 8
    local.get 4 i64.load offset=144
    i64.store offset=144
    local.get 8
    local.get 4 i64.load offset=152
    i64.store offset=152
    local.get 8
    local.get 4 i64.load offset=160
    i64.store offset=160
    local.get 8
    local.get 4 i64.load offset=168
    i64.store offset=168
    local.get 8
    local.get 4 i64.load offset=176
    i64.store offset=176
    local.get 8
    local.get 4 i64.load offset=184
    i64.store offset=184
    local.get 8
    local.get 4 i64.load offset=192
    i64.store offset=192

    ;; state2[0..remaining) ^= input[in_ptr..in_ptr+remaining), byte by byte
    local.get 7 local.set 9    ;; byte_counter = remaining
    local.get 8 local.set 10   ;; state2_ptr = state2
    (block $done
      (loop $copy
        local.get 9 i32.eqz br_if 1
        local.get 10
        local.get 10 i32.load8_u
        local.get 6 i32.load8_u
        i32.xor
        i32.store8
        local.get 10 i32.const 1 i32.add local.set 10
        local.get 6 i32.const 1 i32.add local.set 6
        local.get 9 i32.const 1 i32.sub local.set 9
        br 0
      )
    )

    ;; state2[remaining] ^= 0x01  (state2_ptr now points at state2+remaining)
    local.get 10
    local.get 10 i32.load8_u
    i32.const 1
    i32.xor
    i32.store8

    ;; state2[135] ^= 0x80
    local.get 8 i32.const 135 i32.add local.set 11
    local.get 11
    local.get 11 i32.load8_u
    i32.const 128
    i32.xor
    i32.store8

    ;; scratch = keccak_permute(state2, 200, scratch, 200, 0, 0)
    local.get 8 i32.const 200 local.get 4 i32.const 200 i32.const 0 i32.const 0 call 0 drop

    ;; ---- emit the first 32 bytes of the state ----
    local.get 2
    local.get 4 i64.load offset=0
    i64.store offset=0
    local.get 2
    local.get 4 i64.load offset=8
    i64.store offset=8
    local.get 2
    local.get 4 i64.load offset=16
    i64.store offset=16
    local.get 2
    local.get 4 i64.load offset=24
    i64.store offset=24

    i32.const 32
  )
)