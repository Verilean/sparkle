# Finding compiler counterexamples

Start with a transformation's hidden precondition. Record which observable
would change if that precondition were false, then generate a valid source
program that violates just that assumption. Keep both the original and
the changed program. A passing control alone says little about the shortcut.

| Shortcut | Assumption to challenge | Discriminating experiment |
| --- | --- | --- |
| Lower a map directly on the input wire | The operand is exactly the bound variable | Move NOT inside the lambda before a slice or zero extension. Try zero. |
| Fold three operands from the left | The source expression preserves operator, order and multiplicity | Compare 4-bit left and right subtraction, reused and swapped inputs and mixed addition at (9,3,1). |
| Cast to a signed C container | Container sign bit equals hardware sign bit | Set only the hardware sign bit, shift by one, vary the width around container boundaries. |
| Emit a C shift | The amount is smaller than the promoted container width | Try width minus one, width and width plus one. Keep the amount representable. |

## Localize the first difference

1. Evaluate the original Lean definition, including bit widths and cycle.
2. Compare against an independent IR evaluator before and after optimization.
   Preserve a direct IR fixture so the backend test bypasses the frontend.
3. Replay identical inputs in JIT, fused JIT and emitted RTL where supported.
   Align reset, latency and observation time. Record the first divergent stage.
4. Classify a wrong value separately from explicit rejection, a proof refusal,
   timeout or a broken harness. A deliberately different expression needs its
   own oracle. For equivalent rewrites also assert source equivalence.
5. Reduce inputs, width and expression depth while preserving the divergence.
   Store a runnable witness per root cause. After a fix keep the witness,
   then mutate neighboring branches to check the fix generalizes.

Automate steps 2–5 one rule family at a time. Track untested assumptions
and distinct minimized failures. Record the tested denominator, compiler,
flags and target architecture. A biased boundary sweep does not estimate
the failure rate of ordinary designs.

## Arithmetic right shift probe

Run `lake exe jit-asr-probe` with a C compiler on PATH. The probe builds a
one-operation module directly. It compares Lean BitVec, IR evalOp and JIT
on 7 widths, 5 inputs, 6 amounts and 2 execution modes. It returns nonzero
on a mismatch. At fdb250ace on x86-64, 138 of 420 checks disagreed with
the IR. For example, at width 8, 128 shifted by 1 gave 64 instead of 192.
At width 64, even positive 1 shifted by 64 can expose an unguarded C shift.
The latter has undefined behavior in C, so its observed value is not portable.
This probe covers scalar dynamic shifts. It does not establish correctness
of other operators, wide operands, optimized IR or sequential execution.
