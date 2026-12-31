(module
  (import "env" "memory" (memory 65536 65536))
  ;; Every 24-byte scalar is valid, so decoding and encoding it again gives
  ;; the same bytes. The cursor copies them. It does not call the codec,
  ;; which needs an aligned output while tokens start at any address.
  (import "field-e" "e_codec"
    (func (param i32 i32 i32 i32 i32 i32) (result i32)))
  (func (export "transcript_cursor")
    (param i32 i32 i32 i32 i32 i32 i32 i32) (result i32)
    ;; 0 proof, 1 its length, 2 plan, 3 its length,
    ;; 4 output, 5 its length, 6 scratch, 7 its length
    (local i32 i32 i32 i32 i32 i32)
    ;; 8 plan bytes read, 9 proof bytes unread, 10 width of this request,
    ;; 11 response tag, 12 source and 13 target of the next copy

    ;; The checks of the regions follow field-e/e.wat.
    ;; The plan is a sequence of four-byte commands.
    local.get 3 i32.const 3 i32.and i32.const 0 i32.eq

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
    local.get 6 i32.const 7 i32.and i32.const 0 i32.eq
    local.get 7 i32.const 0 i32.eq
    local.get 6 i32.const 0 local.get 7 i32.sub i32.le_u
    i32.or i32.and i32.and

    ;; Empty ranges are disjoint. Otherwise compare the length of the
    ;; earlier range with the distance between starts, in either order.
    ;; Proof and plan
    local.get 1 i32.const 0 i32.eq local.get 3 i32.const 0 i32.eq i32.or
    local.get 0 local.get 2 i32.le_u
    local.get 1 local.get 2 local.get 0 i32.sub i32.le_u i32.and i32.or
    local.get 2 local.get 0 i32.le_u
    local.get 3 local.get 0 local.get 2 i32.sub i32.le_u i32.and i32.or
    i32.and
    ;; Proof and output
    local.get 1 i32.const 0 i32.eq local.get 5 i32.const 0 i32.eq i32.or
    local.get 0 local.get 4 i32.le_u
    local.get 1 local.get 4 local.get 0 i32.sub i32.le_u i32.and i32.or
    local.get 4 local.get 0 i32.le_u
    local.get 5 local.get 0 local.get 4 i32.sub i32.le_u i32.and i32.or
    i32.and
    ;; Proof and scratch
    local.get 1 i32.const 0 i32.eq local.get 7 i32.const 0 i32.eq i32.or
    local.get 0 local.get 6 i32.le_u
    local.get 1 local.get 6 local.get 0 i32.sub i32.le_u i32.and i32.or
    local.get 6 local.get 0 i32.le_u
    local.get 7 local.get 0 local.get 6 i32.sub i32.le_u i32.and i32.or
    i32.and
    ;; Plan and output
    local.get 3 i32.const 0 i32.eq local.get 5 i32.const 0 i32.eq i32.or
    local.get 2 local.get 4 i32.le_u
    local.get 3 local.get 4 local.get 2 i32.sub i32.le_u i32.and i32.or
    local.get 4 local.get 2 i32.le_u
    local.get 5 local.get 2 local.get 4 i32.sub i32.le_u i32.and i32.or
    i32.and
    ;; Plan and scratch
    local.get 3 i32.const 0 i32.eq local.get 7 i32.const 0 i32.eq i32.or
    local.get 2 local.get 6 i32.le_u
    local.get 3 local.get 6 local.get 2 i32.sub i32.le_u i32.and i32.or
    local.get 6 local.get 2 i32.le_u
    local.get 7 local.get 2 local.get 6 i32.sub i32.le_u i32.and i32.or
    i32.and
    ;; Output and scratch
    local.get 5 i32.const 0 i32.eq local.get 7 i32.const 0 i32.eq i32.or
    local.get 4 local.get 6 i32.le_u
    local.get 5 local.get 6 local.get 4 i32.sub i32.le_u i32.and i32.or
    local.get 6 local.get 4 i32.le_u
    local.get 7 local.get 4 local.get 6 i32.sub i32.le_u i32.and i32.or
    i32.and

    if (result i32)
      ;; First pass. Subtract every width from the unread length without
      ;; writing anything. The tag becomes 1 when a request is too long.
      ;; The length is meaningless from then on.
      local.get 1 local.set 9
      loop
        local.get 8 local.get 3 i32.ne
        if
          local.get 2 local.get 8 i32.add i32.load local.set 10
          local.get 10 i32.const -1 i32.eq
          if
            i32.const 24 local.set 10
          end
          local.get 11 local.get 9 local.get 10 i32.lt_u i32.or local.set 11
          local.get 9 local.get 10 i32.sub local.set 9
          local.get 8 i32.const 4 i32.add local.set 8
          br 1
        end
      end
      ;; Unread bytes after the last request give tag 2.
      local.get 11 i32.const 0 i32.eq local.get 9 i32.const 0 i32.ne i32.and
      if
        i32.const 2 local.set 11
      end
      ;; Both rejections answer with the tag alone. Without proof and plan
      ;; the second pass has nothing to copy.
      local.get 11
      if
        i32.const 0 local.set 1
        i32.const 0 local.set 3
      end

      ;; The response has one byte more than the tokens. It must fit the
      ;; output and stay below 2^31. Compare the tokens so nothing wraps.
      local.get 1 local.get 5 i32.lt_u
      local.get 1 i32.const 0x7fffffff i32.lt_u i32.and
      if (result i32)
        ;; Second pass. Every width fits, and the answer is known to fit.
        local.get 4 local.get 11 i32.store8
        local.get 4 i32.const 1 i32.add local.set 13
        local.get 1 local.set 9
        i32.const 0 local.set 8
        loop
          local.get 8 local.get 3 i32.ne
          if
            local.get 2 local.get 8 i32.add i32.load local.set 10
            local.get 10 i32.const -1 i32.eq
            if
              ;; One scalar from the front. Local 0 is the front.
              i32.const 24 local.set 10
              local.get 0 local.set 12
              local.get 0 i32.const 24 i32.add local.set 0
            else
              ;; A payload from the back.
              local.get 0 local.get 9 local.get 10 i32.sub i32.add local.set 12
            end
            local.get 9 local.get 10 i32.sub local.set 9
            local.get 13 local.get 12 local.get 10 memory.copy
            local.get 13 local.get 10 i32.add local.set 13
            local.get 8 i32.const 4 i32.add local.set 8
            br 1
          end
        end
        local.get 1 i32.const 1 i32.add
      else
        i32.const -1
      end
    else
      i32.const -2
    end))
