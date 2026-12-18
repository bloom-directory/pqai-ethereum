(module
  ;; Addition in GF(2)[X]/(X^64 + X^4 + X^3 + X + 1) is coefficient-wise
  ;; addition modulo two, which is XOR of the basis words.
  (func (export "k_add") (param i64 i64) (result i64)
    local.get 0
    local.get 1
    i64.xor)

  ;; Carry-less multiplication, low bit first. Each round leaves one
  ;; summand on the stack and advances the two operands. Multiplication
  ;; by a single bit selects zero or the whole word without branching.
  (func (export "k_mul") (param i64 i64) (result i64)
    ;; Bit 0
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 1
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 2
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 3
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 4
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 5
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 6
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 7
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 8
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 9
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 10
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 11
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 12
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 13
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 14
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 15
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 16
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 17
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 18
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 19
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 20
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 21
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 22
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 23
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 24
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 25
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 26
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 27
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 28
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 29
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 30
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 31
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 32
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 33
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 34
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 35
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 36
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 37
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 38
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 39
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 40
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 41
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 42
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 43
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 44
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 45
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 46
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 47
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 48
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 49
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 50
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 51
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 52
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 53
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 54
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 55
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 56
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 57
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 58
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 59
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 60
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 61
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 62
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 63
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Fold the summands from the top of the stack.
    i64.const 0
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
  )

  (func (export "k_square") (param i64) (result i64) (local i64)
    ;; Copy the argument and reuse the carry-less product. In this field
    ;; that product is the square.
    local.get 0
    local.set 1
    ;; Bit 0
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 1
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 2
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 3
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 4
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 5
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 6
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 7
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 8
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 9
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 10
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 11
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 12
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 13
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 14
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 15
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 16
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 17
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 18
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 19
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 20
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 21
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 22
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 23
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 24
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 25
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 26
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 27
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 28
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 29
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 30
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 31
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 32
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 33
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 34
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 35
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 36
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 37
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 38
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 39
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 40
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 41
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 42
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 43
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 44
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 45
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 46
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 47
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 48
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 49
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 50
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 51
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 52
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 53
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 54
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 55
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 56
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 57
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 58
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 59
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 60
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 61
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 62
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Bit 63
    local.get 0  local.get 1  i64.const 1  i64.and  i64.mul
    local.get 0  i64.const 1  i64.shl
    local.get 0  i64.const 63  i64.shr_u  i64.const 0x1b  i64.mul
    i64.xor  local.set 0
    local.get 1  i64.const 1  i64.shr_u  local.set 1
    ;; Fold the summands from the top of the stack.
    i64.const 0
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
    i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor i64.xor
  )

  ;; Start at x. Each of 62 steps maps a to a^2 * x, giving
  ;; x^(2^63 - 1). The final square gives x^(2^64 - 2).
  ;; Function 2 is k_square and function 1 is k_mul.
  (func (export "k_inv") (param i64) (result i64)
    local.get 0
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2  local.get 0  call 1
    call 2)
)
