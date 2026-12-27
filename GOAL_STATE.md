# GOAL_STATE — erdos728-small-prime

Updated: 2026-12-28 00:50 (Asia/Shanghai)

## Current state
- Route confirmation: PASSED (`ROUTE_CONFIRMATION.md`).
- Final theorem: `Erdos728.erdos728Main` PROVED (no unfinished subgoal).
- Last successful build: `lake build` — "Build completed successfully".
- Axiom audit: `lake env lean CheckAxioms.lean` prints
  `'Erdos728.erdos728Main' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Forbidden-token grep over all project `.lean` files: no match.
- Active build dir: `/tmp/e728`; synchronized copy: `/home/user/e728/erdos728-small-prime`.

## Module status (all compiled)
- `Basic.lean`: trivial starter module.
- `Problem.lean`: `factorialDivides`, `erdos728Triple`, `erdos728UnboundedTriples`,
  `erdos728Statement` (definitions only).
- `Reduction.lean`: `factorialDivides_iff_binomialDivides`,
  `binomialDivides_iff_forall_prime_multiplicity_le`.
- `Valuation.lean`: residue exceedance / Kummer identity; small-prime vanishing.
- `Counting.lean`: interval residue-counting lemma (Lemma 5).
- `SmallPrimeCounting.lean`: sieve-style progression transfer (Lemma 12; route marker).
- `Parameters.lean`: `C`, `η`, `ε0`, `xval`, `yval`, `zval`, `lam`, `Jval`, `modulus`.
- `PrimeBounds.lean`: Chebyshev-type theta/pi bounds, `theta_le`, `pi_le`.
- `ModulusBound.lean`: `log_modulus_le_eighth`.
- `DigitCount.lean`: base-p digit vectors, low-weight counts, few-exceedance counts.
- `Asymptotics.lean`: exponential/logarithmic eventual inequalities.
- `Bounds.lean`: inverse-cube prime sums, low-weight residue bounds, coprimality.
- `GoodN.lean`: `MediumPrimes`, `GoodN`, `GoodThresholds`,
  `exists_goodN_of_thresholds`.
- `Thresholds.lean`: `eventually_goodThresholds`, `eventually_exists_goodN`, `sqrt_xval_eq`.
- `BadA.lean`: medium/large-prime bad-`a` bounds, `bad_card_le_four_terms`,
  Term 1–4 asymptotic lemmas, `eventually_exists_nonbad_a`.
- `Assembly.lean`: final proof `erdos728Main`.
- Root `Erdos728SmallPrime.lean` imports all modules including `Assembly`.
- `CheckAxioms.lean`: prints axioms of `Erdos728.erdos728Main`.

## Open TODO
- None for the Lean proof or axiom gate.
- Author metadata/ORCID and final portal upload remain editorial tasks in
  `SUBMISSION_CHECKLIST.md` (not mathematical gaps).

## Acceptance commands (verified)
```bash
lake build
grep -RInE '\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b' --include='*.lean' .
lake env lean CheckAxioms.lean
```
