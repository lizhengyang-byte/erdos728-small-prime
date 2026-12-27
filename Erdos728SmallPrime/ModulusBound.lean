import Erdos728SmallPrime.Parameters
import Erdos728SmallPrime.PrimeBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Size of the engineering modulus (Lemma 10)

We prove `log M ≤ k / (8 C)` for large `k`, using the elementary Chebyshev
bounds from `PrimeBounds.lean` and `ε₀ = 1/(1000 C)`.
-/

namespace Erdos728

open Finset Real

lemma modulus_eq_prod_primesLE (C : ℝ) (k : ℕ) :
    modulus C k = ∏ p ∈ Nat.primesLE (Nat.floor (yval C k)), p ^ lam k p := by
  unfold modulus
  rw [Nat.primesLE_eq_filter_range]

/-- Termwise bound `λ_p log p ≤ log(k+1) + log p` for a prime `p` and `k ≥ 1`. -/
lemma lam_mul_log_le {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    (lam k p : ℝ) * Real.log (p : ℝ) ≤ Real.log ((k : ℝ) + 1) + Real.log (p : ℝ) := by
  have hlpos : 0 < Real.log (p : ℝ) := hp.log_pos
  have hnonneg : 0 ≤ Real.log ((k : ℝ) + 1) / Real.log (p : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : 0 < k + 1)
    exact div_nonneg (Real.log_nonneg (by linarith)) hlpos.le
  have hceil : (lam k p : ℝ) < Real.log ((k : ℝ) + 1) / Real.log (p : ℝ) + 1 := by
    unfold lam
    exact Nat.ceil_lt_add_one hnonneg
  have hmul : (lam k p : ℝ) * Real.log (p : ℝ)
      ≤ (Real.log ((k : ℝ) + 1) / Real.log (p : ℝ) + 1) * Real.log (p : ℝ) := by
    exact mul_le_mul_of_nonneg_right hceil.le hlpos.le
  calc (lam k p : ℝ) * Real.log (p : ℝ)
      ≤ (Real.log ((k : ℝ) + 1) / Real.log (p : ℝ) + 1) * Real.log (p : ℝ) := hmul
    _ = Real.log ((k : ℝ) + 1) + Real.log (p : ℝ) := by
        field_simp [hlpos.ne']

/-- Logarithm of the modulus, as the sum of `λ_p log p`. -/
lemma log_modulus_eq_sum (C : ℝ) (k : ℕ) :
    Real.log (modulus C k : ℝ)
      = ∑ p ∈ Nat.primesLE (Nat.floor (yval C k)), (lam k p : ℝ) * Real.log (p : ℝ) := by
  rw [modulus_eq_prod_primesLE]
  have hcast : ((∏ p ∈ Nat.primesLE (Nat.floor (yval C k)), p ^ lam k p : ℕ) : ℝ)
      = ∏ p ∈ Nat.primesLE (Nat.floor (yval C k)), (p : ℝ) ^ lam k p := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_pow]
  rw [hcast, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero)

/-- **Lemma 10 (modulus size)**: for `k ≥ 2` and `y = ⌊ε₀ k⌋` large enough that
`y ≥ 4` and `log y ≥ log k / 2`, we have `log M ≤ k / (8 C)`. -/
theorem log_modulus_le_eighth {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 2 ≤ k)
    (hy4 : 4 ≤ Nat.floor (yval C k))
    (hlogy : Real.log (k : ℝ) ≤ 2 * Real.log (Nat.floor (yval C k))) :
    Real.log (modulus C k : ℝ) ≤ (k : ℝ) / (8 * C) := by
  set n := Nat.floor (yval C k) with hn
  have hn4 : 4 ≤ n := hy4
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  -- `log(k+1) ≤ 2 log k`
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlogk1 : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log (k : ℝ) := by
    have hle : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      linarith
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hle2 : (k : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by nlinarith
    calc Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) ^ 2) := by
          apply Real.log_le_log hk1pos hle2
      _ = 2 * Real.log (k : ℝ) := by
          rw [Real.log_pow]
          norm_num
  -- termwise sum bound
  have hsum_le : ∑ p ∈ Nat.primesLE n, (lam k p : ℝ) * Real.log (p : ℝ)
      ≤ (n : ℝ) * Real.log 4 + (pi n : ℝ) * (2 * Real.log (k : ℝ)) := by
    calc ∑ p ∈ Nat.primesLE n, (lam k p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE n, (Real.log ((k : ℝ) + 1) + Real.log (p : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          exact lam_mul_log_le (by omega) (Nat.prime_of_mem_primesLE hp)
      _ = (Nat.primesLE n).card * Real.log ((k : ℝ) + 1) + theta n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, theta]
      _ ≤ (pi n : ℝ) * (2 * Real.log (k : ℝ)) + (n : ℝ) * Real.log 4 := by
          have hcard : ((Nat.primesLE n).card : ℝ) = (pi n : ℝ) := rfl
          rw [hcard]
          have hlogk1' : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log (k : ℝ) := hlogk1
          have hpicard_nonneg : (0 : ℝ) ≤ (pi n : ℝ) := by positivity
          have h1 : (pi n : ℝ) * Real.log ((k : ℝ) + 1) ≤ (pi n : ℝ) * (2 * Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogk1' hpicard_nonneg
          have h2 : theta n ≤ (n : ℝ) * Real.log 4 := theta_le n
          linarith
      _ = (n : ℝ) * Real.log 4 + (pi n : ℝ) * (2 * Real.log (k : ℝ)) := by ring
  have hpi := pi_le n hn4
  -- `π(n) log(k+1) ≤ 40 n`
  have hpi_term : (pi n : ℝ) * (2 * Real.log (k : ℝ)) ≤ 40 * (n : ℝ) := by
    have h1 : (pi n : ℝ) ≤ 10 * (n : ℝ) / Real.log (n : ℝ) := hpi
    have h2 : Real.log (k : ℝ) ≤ 2 * Real.log (n : ℝ) := hlogy
    have h3 : (pi n : ℝ) * (2 * Real.log (k : ℝ))
        ≤ (10 * (n : ℝ) / Real.log (n : ℝ)) * (2 * (2 * Real.log (n : ℝ))) := by
      apply mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    have h4 : (10 * (n : ℝ) / Real.log (n : ℝ)) * (2 * (2 * Real.log (n : ℝ))) = 40 * (n : ℝ) := by
      field_simp [hlogn_pos.ne']
      norm_num
    linarith
  have hlogM : Real.log (modulus C k : ℝ) ≤ (n : ℝ) * Real.log 4 + 40 * (n : ℝ) := by
    rw [log_modulus_eq_sum]
    linarith [hsum_le, hpi_term]
  have hlog4 : Real.log 4 ≤ 2 := log_four_le_two
  have htheta_term : (n : ℝ) * Real.log 4 ≤ 2 * (n : ℝ) := by
    nlinarith
  have hn_le_y : (n : ℝ) ≤ yval C k := Nat.floor_le (by
    unfold yval eps0
    exact mul_nonneg (div_nonneg zero_le_one (by positivity)) (Nat.cast_nonneg k))
  have hy : yval C k = (k : ℝ) / (1000 * C) := by
    unfold yval eps0
    field_simp
  have hbound : (n : ℝ) * Real.log 4 + 40 * (n : ℝ) ≤ 42 * ((k : ℝ) / (1000 * C)) := by
    calc (n : ℝ) * Real.log 4 + 40 * (n : ℝ) ≤ 2 * (n : ℝ) + 40 * (n : ℝ) := by linarith
      _ = 42 * (n : ℝ) := by ring
      _ ≤ 42 * yval C k := by nlinarith
      _ = 42 * ((k : ℝ) / (1000 * C)) := by rw [hy]
  have hfinal : 42 * ((k : ℝ) / (1000 * C)) ≤ (k : ℝ) / (8 * C) := by
    field_simp [hC.ne', hkpos.ne']
    norm_num
  exact hlogM.trans (hbound.trans hfinal)

end Erdos728
