import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Erdős problem #728: problem statement (small-prime route)

This module contains only definitions and the statement of the theorem.
No proof machinery lives here.

The statement is a math-equivalent reading of the Erdős #728 statement used in
the literature: for all `0 < C₁ < C₂` and `0 < ε < 1/2` there are infinitely
many triples `(a, b, n)` with `ε * n ≤ a, b ≤ (1 - ε) * n`,
`a! * b! ∣ n! * (a + b - n)!`, and `C₁ * log n < a + b - n < C₂ * log n`.
-/

namespace Erdos728

/-- The factorial divisibility condition `a! * b! ∣ n! * (a + b - n)!`. -/
def factorialDivides (a b n : ℕ) : Prop :=
  a.factorial * b.factorial ∣ n.factorial * (a + b - n).factorial

/-- A triple `(a, b, n)` satisfying all the Erdős #728 constraints with
parameters `ε, C₁, C₂`. -/
def erdos728Triple (ε C₁ C₂ : ℝ) (a b n : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < n ∧
  ε * (n : ℝ) ≤ (a : ℝ) ∧ ε * (n : ℝ) ≤ (b : ℝ) ∧
  (a : ℝ) ≤ (1 - ε) * (n : ℝ) ∧ (b : ℝ) ≤ (1 - ε) * (n : ℝ) ∧
  factorialDivides a b n ∧
  C₁ * Real.log (n : ℝ) < ((a + b - n : ℕ) : ℝ) ∧
  ((a + b - n : ℕ) : ℝ) < C₂ * Real.log (n : ℝ)

/-- There are infinitely many good triples: for every bound `M` there is a
good triple with `n ≥ M`. -/
def erdos728UnboundedTriples (ε C₁ C₂ : ℝ) : Prop :=
  ∀ M : ℕ, ∃ a b n : ℕ, M ≤ n ∧ erdos728Triple ε C₁ C₂ a b n

/-- Erdős problem #728, in the form targeted by the small-prime route. -/
def erdos728Statement : Prop :=
  ∀ C₁ C₂ ε : ℝ, 0 < C₁ → C₁ < C₂ → 0 < ε → ε < 1 / 2 →
    erdos728UnboundedTriples ε C₁ C₂

end Erdos728