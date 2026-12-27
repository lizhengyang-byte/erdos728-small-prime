import Erdos728SmallPrime.Problem
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Multiplicity

/-!
# Reduction: factorials to binomial coefficients

We prove that, with `N = a + b`, the factorial divisibility
`a! * b! ∣ n! * (a + b - n)!` is equivalent to the binomial divisibility
`N.choose (N - n) ∣ N.choose a`.

This is Lemma 9 of the small-prime paper ("A Deterministic Resolution of Erdos
Problem #728 via Small-Prime Annihilation"), proved here directly from
`Nat.choose_mul_factorial_mul_factorial`.
-/

namespace Erdos728

/-- `binomialDivides N k a` says: `N.choose k` divides `N.choose a`. -/
def binomialDivides (N k a : ℕ) : Prop :=
  N.choose k ∣ N.choose a

/-- Reduction from factorial divisibility to binomial divisibility
(Lemma 9 of the small-prime paper). -/
theorem factorialDivides_iff_binomialDivides {a b n : ℕ} (h : n ≤ a + b) :
    factorialDivides a b n ↔ binomialDivides (a + b) (a + b - n) a := by
  have han : a ≤ a + b := Nat.le_add_right a b
  -- `X * G = N!`
  have hX : (a + b).choose (a + b - n) * (n.factorial * (a + b - n).factorial)
      = (a + b).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := a + b) (k := a + b - n)
      (Nat.sub_le (a + b) n)
    rw [Nat.sub_sub_self h] at h1
    calc (a + b).choose (a + b - n) * (n.factorial * (a + b - n).factorial)
        = (a + b).choose (a + b - n) * (a + b - n).factorial * n.factorial := by ring
      _ = (a + b).factorial := h1
  -- `Y * F = N!`
  have hY : (a + b).choose a * (a.factorial * b.factorial) = (a + b).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := a + b) (k := a) han
    have hab : a + b - a = b := by omega
    rw [hab] at h1
    calc (a + b).choose a * (a.factorial * b.factorial)
        = (a + b).choose a * a.factorial * b.factorial := by ring
      _ = (a + b).factorial := h1
  have hFpos : 0 < a.factorial * b.factorial :=
    Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b)
  have hXpos : 0 < (a + b).choose (a + b - n) :=
    Nat.choose_pos (Nat.sub_le (a + b) n)
  unfold factorialDivides binomialDivides
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hEq : (a + b).choose a * (a.factorial * b.factorial)
        = ((a + b).choose (a + b - n) * t) * (a.factorial * b.factorial) := by
      calc (a + b).choose a * (a.factorial * b.factorial) = (a + b).factorial := hY
        _ = (a + b).choose (a + b - n) * (n.factorial * (a + b - n).factorial) := hX.symm
        _ = (a + b).choose (a + b - n) * ((a.factorial * b.factorial) * t) := by rw [ht]
        _ = ((a + b).choose (a + b - n) * t) * (a.factorial * b.factorial) := by ring
    exact (Nat.mul_right_cancel_iff hFpos).mp hEq
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hEq : (n.factorial * (a + b - n).factorial) * (a + b).choose (a + b - n)
        = ((a.factorial * b.factorial) * t) * (a + b).choose (a + b - n) := by
      calc (n.factorial * (a + b - n).factorial) * (a + b).choose (a + b - n)
          = (a + b).choose (a + b - n) * (n.factorial * (a + b - n).factorial) := by ring
        _ = (a + b).factorial := hX
        _ = (a + b).choose a * (a.factorial * b.factorial) := hY.symm
        _ = ((a + b).choose (a + b - n) * t) * (a.factorial * b.factorial) := by rw [ht]
        _ = ((a.factorial * b.factorial) * t) * (a + b).choose (a + b - n) := by ring
    exact (Nat.mul_right_cancel_iff hXpos).mp hEq

/-- Divisibility of binomial coefficients is detected by all `p`-adic
multiplicities at primes `p`. -/
theorem binomialDivides_iff_forall_prime_multiplicity_le {N k a : ℕ}
    (hk : k ≤ N) (ha : a ≤ N) :
    binomialDivides N k a ↔
      ∀ p : ℕ, p.Prime → multiplicity p (N.choose k) ≤ multiplicity p (N.choose a) := by
  have hfac := Nat.factorization_prime_le_iff_dvd (d := N.choose k) (n := N.choose a)
    (Nat.choose_pos hk).ne' (Nat.choose_pos ha).ne'
  rw [binomialDivides, ← hfac]
  refine forall₂_congr fun p hp => ?_
  rw [Nat.multiplicity_eq_factorization (n := N.choose k) hp,
    Nat.multiplicity_eq_factorization (n := N.choose a) hp]

end Erdos728
