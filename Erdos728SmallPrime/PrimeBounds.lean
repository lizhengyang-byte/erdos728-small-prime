import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Chebyshev-type prime bounds

Elementary bounds for `θ(y) = ∑_{p ≤ y} log p` and `π(y) = #{p ≤ y}` derived
from the primorial estimate `n# ≤ 4^n` (`primorial_le_four_pow`).  These are
used in `ModulusBound.lean` to estimate the size of the engineering modulus.
-/

namespace Erdos728

open Finset Real

/-- `θ(y) = ∑_{p ≤ y, p prime} log p`. -/
noncomputable def theta (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ)

/-- `π(y) = #{p ≤ y, p prime}`. -/
def pi (n : ℕ) : ℕ := (Nat.primesLE n).card

/-- `log 4 ≤ 2` and `log n > 0` for `n ≥ 2`. -/
lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    exact this
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h4]
  linarith

/-- **Chebyshev θ bound**: `θ(y) ≤ y log 4`. -/
theorem theta_le (n : ℕ) : theta n ≤ (n : ℝ) * Real.log 4 := by
  have hpos : ∀ p ∈ Nat.primesLE n, (p : ℝ) ≠ 0 := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero
  have hcast : (∏ p ∈ Nat.primesLE n, (p : ℝ)) = (primorial n : ℝ) := by
    rw [primorial_eq_prod_primesLE]
    exact (Nat.cast_prod (R := ℝ) (fun p : ℕ => p) (Nat.primesLE n)).symm
  have hlog : theta n = Real.log (∏ p ∈ Nat.primesLE n, (p : ℝ)) := by
    rw [Real.log_prod hpos]
    rfl
  calc theta n = Real.log (primorial n : ℝ) := by
        rw [hlog, hcast]
    _ ≤ Real.log ((4 : ℝ) ^ n) := by
        apply Real.log_le_log
        · exact_mod_cast primorial_pos n
        · exact_mod_cast primorial_le_four_pow n
    _ = (n : ℝ) * Real.log 4 := by
        rw [Real.log_pow]

/-- `log n ≤ √n` for `n ≥ 4`. -/
lemma log_le_sqrt (n : ℕ) (hn : 4 ≤ n) : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (show (2 : ℕ) ^ 2 ≤ n by omega)
  have hlogeq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
    rw [Real.log_sqrt hnpos.le]
    ring
  set s := Real.sqrt (n : ℝ) with hsdef
  have hspos : 0 < s := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    exact this
  have hhalf : Real.log (s / 2) ≤ s / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog_mul : Real.log s = Real.log 2 + Real.log (s / 2) := by
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hhalfpos : s / 2 ≠ 0 := by positivity
    have hs_eq : s = 2 * (s / 2) := by ring
    conv_lhs => rw [hs_eq]
    exact Real.log_mul h2ne hhalfpos
  have h1 : Real.log s ≤ s / 2 := by linarith
  rw [hlogeq]
  linarith

/-- **Chebyshev π bound**: for `n ≥ 4`, `π(n) ≤ 10 n / log n`. -/
theorem pi_le (n : ℕ) (hn : 4 ≤ n) : (pi n : ℝ) ≤ 10 * (n : ℝ) / Real.log (n : ℝ) := by
  set P := Nat.primesLE n with hP
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hls : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := log_le_sqrt n hn
  have hsqrt_le_div : Real.sqrt (n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn]
    have : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_left hls (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hnpos.le] at this
    exact this
  -- split primes into small `p ≤ √n` and large `p > √n`
  set A := P.filter (fun p => p ≤ Nat.sqrt n) with hA
  set B := P.filter (fun p => ¬ p ≤ Nat.sqrt n) with hB
  have hcard : P.card = A.card + B.card := by
    rw [hA, hB, Finset.card_filter_add_card_filter_not]
  have hA_le : A.card ≤ Nat.sqrt n + 1 := by
    have hsub : A ⊆ Finset.range (Nat.sqrt n + 1) := by
      intro p hp
      simp only [hA, Finset.mem_filter, Finset.mem_range] at hp ⊢
      omega
    calc A.card ≤ (Finset.range (Nat.sqrt n + 1)).card := Finset.card_le_card hsub
      _ = Nat.sqrt n + 1 := Finset.card_range _
  -- on `B` each `log p > log n / 2`
  have hBsum : (B.card : ℝ) * (Real.log (n : ℝ) / 2) ≤ theta n := by
    have hterm : ∀ p ∈ B, Real.log (n : ℝ) / 2 ≤ Real.log (p : ℝ) := by
      intro p hp
      simp only [hB, Finset.mem_filter, hP] at hp
      have hpprime : p.Prime := Nat.prime_of_mem_primesLE hp.1
      have hpgt : Nat.sqrt n < p := by omega
      have hsq : n < p ^ 2 := (Nat.sqrt_lt'.mp hpgt)
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
      have hloglt : Real.log (n : ℝ) < Real.log ((p : ℝ) ^ 2) := by
        apply Real.log_lt_log hnpos
        exact_mod_cast hsq
      rw [Real.log_pow] at hloglt
      norm_num at hloglt
      linarith
    have hsumB : ((B.card : ℕ) : ℝ) * (Real.log (n : ℝ) / 2) = ∑ p ∈ B, Real.log (n : ℝ) / 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsumB]
    calc ∑ p ∈ B, Real.log (n : ℝ) / 2 ≤ ∑ p ∈ B, Real.log (p : ℝ) := Finset.sum_le_sum hterm
      _ ≤ theta n := by
        unfold theta
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [hB, Finset.mem_filter] at hp
          exact hp.1
        · intro p hp hnp
          exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
  -- bound B.card
  have hBcard : (B.card : ℝ) ≤ 2 * ((n : ℝ) * Real.log 4) / Real.log (n : ℝ) := by
    have h1 : (B.card : ℝ) * (Real.log (n : ℝ) / 2) ≤ (n : ℝ) * Real.log 4 :=
      hBsum.trans (theta_le n)
    have h2 : (B.card : ℝ) ≤ 2 * ((n : ℝ) * Real.log 4) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlogn]
      nlinarith
    exact h2
  set q : ℝ := (n : ℝ) / Real.log (n : ℝ) with hq
  have hqpos : 0 < q := by
    rw [hq]
    positivity
  have hsqrt_plus_one : (Nat.sqrt n : ℝ) + 1 ≤ 2 * q := by
    have hnat : (Nat.sqrt n : ℝ) ≤ q := by
      have hnat2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
        exact (Real.le_sqrt (by positivity) hnpos.le).mpr hsq
      exact hnat2.trans (by simpa [hq] using hsqrt_le_div)
    have hone : (1 : ℝ) ≤ q := by
      have hge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.one_le_sqrt]
        exact_mod_cast (show 1 ≤ n by omega)
      exact hge.trans (by simpa [hq] using hsqrt_le_div) |>.trans (by rfl)
    calc (Nat.sqrt n : ℝ) + 1 ≤ q + q := add_le_add hnat hone
      _ = 2 * q := by ring
  have hBterm : 2 * ((n : ℝ) * Real.log 4) / Real.log (n : ℝ) = 2 * Real.log 4 * q := by
    rw [hq]
    field_simp [hlogn.ne']
  have hsum : (pi n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 + 2 * Real.log 4 * q := by
    have h0 : (pi n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 + 2 * ((n : ℝ) * Real.log 4) / Real.log (n : ℝ) := by
      unfold pi
      rw [hcard]
      have hAcard : (A.card : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by exact_mod_cast hA_le
      push_cast
      linarith [hBcard]
    simpa [hBterm] using h0
  have hlog4q : 2 * Real.log 4 * q ≤ 4 * q := by
    have := log_four_le_two
    nlinarith
  have hfin : (pi n : ℝ) ≤ 6 * q := by linarith
  have h6 : 6 * q ≤ 10 * q := by linarith
  calc (pi n : ℝ) ≤ 6 * q := hfin
    _ ≤ 10 * q := h6
    _ = 10 * (n : ℝ) / Real.log (n : ℝ) := by rw [hq]; ring

end Erdos728
