(module
  (import "env" "memory" (memory 65536 65536))
  ;; protocol_parameters(input, input_len, out, out_len, scratch, scratch_len)
  (func (export "protocol_parameters")
    (param i32 i32 i32 i32 i32 i32) (result i32)
    ;; -2 unless the input has 88 bytes and all regions are aligned,
    ;; in bounds and pairwise disjoint (same checks as field-e e_codec).
    i32.const -2
    local.get 1 i32.const 88 i32.eq local.get 0 i32.const 7 i32.and i32.const 0
    i32.eq local.get 1 i32.const 0 i32.eq local.get 0 i32.const 0 local.get 1
    i32.sub i32.le_u i32.or i32.and i32.and local.get 2 i32.const 7 i32.and
    i32.const 0 i32.eq local.get 3 i32.const 0 i32.eq local.get 2 i32.const 0
    local.get 3 i32.sub i32.le_u i32.or i32.and i32.and local.get 4 i32.const 7
    i32.and i32.const 0 i32.eq local.get 5 i32.const 0 i32.eq local.get 4
    i32.const 0 local.get 5 i32.sub i32.le_u i32.or i32.and i32.and local.get 1
    i32.const 0 i32.eq local.get 3 i32.const 0 i32.eq i32.or local.get 0
    local.get 2 i32.le_u local.get 1 local.get 2 local.get 0 i32.sub i32.le_u
    i32.and i32.or local.get 2 local.get 0 i32.le_u local.get 3 local.get 0
    local.get 2 i32.sub i32.le_u i32.and i32.or i32.and local.get 1 i32.const 0
    i32.eq local.get 5 i32.const 0 i32.eq i32.or local.get 0 local.get 4
    i32.le_u local.get 1 local.get 4 local.get 0 i32.sub i32.le_u i32.and
    i32.or local.get 4 local.get 0 i32.le_u local.get 5 local.get 0 local.get 4
    i32.sub i32.le_u i32.and i32.or i32.and local.get 3 i32.const 0 i32.eq
    local.get 5 i32.const 0 i32.eq i32.or local.get 2 local.get 4 i32.le_u
    local.get 3 local.get 4 local.get 2 i32.sub i32.le_u i32.and i32.or
    local.get 4 local.get 2 i32.le_u local.get 5 local.get 2 local.get 4
    i32.sub i32.le_u i32.and i32.or i32.and i32.const 0 i32.eq
    br_if 0
    drop

    ;; Only a valid layout may return the short-output error.
    i32.const -1
    local.get 3 i32.const 32 i32.lt_u br_if 0
    drop

    ;; Push every report byte, reading the input before any write.
    ;; Flags compare whole little-endian u64 words, so high bits count.
    local.get 2 i32.const 108  ;; byte 0
    local.get 2 i32.const 101  ;; byte 1
    local.get 2 i32.const 97  ;; byte 2
    local.get 2 i32.const 110  ;; byte 3
    local.get 2 i32.const 118  ;; byte 4
    local.get 2 i32.const 109  ;; byte 5
    local.get 2 i32.const 45  ;; byte 6
    local.get 2 i32.const 118  ;; byte 7
    local.get 2 i32.const 49  ;; byte 8
    local.get 2 i32.const 4  ;; byte 9
    local.get 2 i32.const 6  ;; byte 10
    local.get 2 local.get 0 i64.load offset=0 i64.const 30 i64.le_u local.get 0 i64.load offset=0 i64.const 1 i64.ge_u i32.and  ;; byte 11
    local.get 2 local.get 0 i64.load offset=8 i64.const 30 i64.le_u local.get 0 i64.load offset=8 i64.const 16 i64.ge_u i32.and  ;; byte 12
    local.get 2 local.get 0 i64.load offset=16 i64.const 4 i64.le_u local.get 0 i64.load offset=16 i64.const 1 i64.ge_u i32.and  ;; byte 13
    local.get 2 local.get 0 i64.load offset=24 i64.const 30 i64.le_u  ;; byte 14
    local.get 2 local.get 0 i64.load offset=32 i64.const 512 i64.le_u  ;; byte 15
    local.get 2 i32.const 0  ;; byte 16
    local.get 2 i32.const 1  ;; byte 17
    local.get 2 i32.const 2  ;; byte 18
    local.get 2 i32.const 3  ;; byte 19
    local.get 2 i32.const 4  ;; byte 20
    local.get 2 i32.const 5  ;; byte 21
    local.get 2 i32.const 0  ;; byte 22
    local.get 2 i32.const 0  ;; byte 23
    local.get 2 local.get 0 i64.load offset=40 i64.const 30 i64.le_u  ;; byte 24
    local.get 2 local.get 0 i64.load offset=48 i64.const 30 i64.le_u  ;; byte 25
    local.get 2 local.get 0 i64.load offset=56 i64.const 30 i64.le_u  ;; byte 26
    local.get 2 local.get 0 i64.load offset=64 i64.const 30 i64.le_u  ;; byte 27
    local.get 2 local.get 0 i64.load offset=72 i64.const 30 i64.le_u  ;; byte 28
    local.get 2 local.get 0 i64.load offset=80 i64.const 30 i64.le_u  ;; byte 29
    local.get 2 i32.const 0  ;; byte 30
    local.get 2 i32.const 0  ;; byte 31

    ;; Store the 32 bytes, last pushed first. Each byte is written once.
    i32.store8 offset=31 i32.store8 offset=30 i32.store8 offset=29 i32.store8 offset=28
    i32.store8 offset=27 i32.store8 offset=26 i32.store8 offset=25 i32.store8 offset=24
    i32.store8 offset=23 i32.store8 offset=22 i32.store8 offset=21 i32.store8 offset=20
    i32.store8 offset=19 i32.store8 offset=18 i32.store8 offset=17 i32.store8 offset=16
    i32.store8 offset=15 i32.store8 offset=14 i32.store8 offset=13 i32.store8 offset=12
    i32.store8 offset=11 i32.store8 offset=10 i32.store8 offset=9 i32.store8 offset=8
    i32.store8 offset=7 i32.store8 offset=6 i32.store8 offset=5 i32.store8 offset=4
    i32.store8 offset=3 i32.store8 offset=2 i32.store8 offset=1 i32.store8 offset=0
    i32.const 32))
