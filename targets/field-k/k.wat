(module
  ;; Addition in GF(2)[X]/(X^64 + X^4 + X^3 + X + 1) is coefficient-wise
  ;; addition modulo two, which is XOR of the basis words.
  (func (export "k_add") (param i64 i64) (result i64)
    local.get 0
    local.get 1
    i64.xor))
