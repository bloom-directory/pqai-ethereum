(module
  (import "env" "memory" (memory 65536 65536))
  (import "provider" "value" (func (result i32)))
  (func (export "own") (result i32) i32.const 7)
  (func (export "forward") (result i32) call 0))
