import Erdos728SmallPrime.PrimeBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Elementary asymptotic toolkit

We avoid `Real.rpow`; all growth estimates use `Real.sqrt`, `Real.log` and
`Real.exp`.  The bounds are deliberately crude: the final proof only needs
some threshold depending on the fixed constants.
-/

namespace Erdos728

open Finset

lemma log_nat_le_four_sqrt_sqrt {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set t := Real.sqrt (Real.sqrt (k : ℝ)) with ht
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = Real.sqrt (k : ℝ) := by
    rw [ht]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t ^ 4 = (k : ℝ) := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (k : ℝ)) ^ 2 := by rw [ht2]
      _ = (k : ℝ) := Real.sq_sqrt hkpos.le
  have htpos : 0 < t := by
    rw [ht]
    exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hkpos)
  have hlogk : Real.log (k : ℝ) = 4 * Real.log t := by
    rw [← ht4, Real.log_pow]
    norm_num
  have hlogt : Real.log t ≤ t := by
    have h := Real.log_le_sub_one_of_pos htpos
    linarith
  rw [hlogk]
  nlinarith

/-- If `√k ≥ 16(D+1)/B`, then `A k^D ≤ exp(B k / log k)` (once `k ≥ 4` and
`k ≥ A`).  The proof uses `log k ≤ 4 (log k)^{1/4}` and
`(log k)^2 ≤ 16 √k`. -/
lemma const_mul_pow_le_exp_div_log_of_sqrt {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (D : ℕ) {k : ℕ} (hk4 : 4 ≤ k) (hkA : A ≤ (k : ℝ))
    (hsq : 16 * ((D + 1 : ℕ) : ℝ) / B ≤ Real.sqrt (k : ℝ)) :
    A * (k : ℝ) ^ D ≤ Real.exp (B * (k : ℝ) / Real.log (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hsqrt_nonneg : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hsqrt_sq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hkpos.le
  have hlog_le : Real.log (k : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (k : ℝ)) :=
    log_nat_le_four_sqrt_sqrt hk1
  have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := hlogpos.le
  -- `(log k)^2 ≤ 16 √k`
  have hlog_sq_le : (Real.log (k : ℝ)) ^ 2 ≤ 16 * Real.sqrt (k : ℝ) := by
    have h1 : (Real.log (k : ℝ)) ^ 2
        ≤ (4 * Real.sqrt (Real.sqrt (k : ℝ))) ^ 2 := by
      exact pow_le_pow_left₀ hlog_nonneg hlog_le 2
    have h2 : (4 * Real.sqrt (Real.sqrt (k : ℝ))) ^ 2
        = 16 * Real.sqrt (k : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg (k : ℝ))]
      norm_num
    linarith
  -- `(D+1) (log k)^2 ≤ B k`
  have hbig : ((D + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ B * (k : ℝ) := by
    have hmul : ((D + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2
        ≤ ((D + 1 : ℕ) : ℝ) * (16 * Real.sqrt (k : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
    have hs : 16 * ((D + 1 : ℕ) : ℝ) ≤ B * Real.sqrt (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsq hB.le
      field_simp [hB.ne'] at this
      linarith
    have hsq_nonneg : 0 ≤ Real.sqrt (k : ℝ) := hsqrt_nonneg
    have hmul2 : ((D + 1 : ℕ) : ℝ) * (16 * Real.sqrt (k : ℝ))
        = (16 * ((D + 1 : ℕ) : ℝ)) * Real.sqrt (k : ℝ) := by ring
    have h3 : (16 * ((D + 1 : ℕ) : ℝ)) * Real.sqrt (k : ℝ)
        ≤ (B * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) :=
      mul_le_mul_of_nonneg_right hs hsqrt_nonneg
    have hsqrt_mul : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := by
      calc Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)
          = (Real.sqrt (k : ℝ)) ^ 2 := by ring
        _ = (k : ℝ) := hsqrt_sq
    have h4 : (B * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) = B * (k : ℝ) := by
      rw [mul_assoc, hsqrt_mul]
    linarith
  -- `(D+1) log k ≤ B k / log k`
  have hlog_bound : ((D + 1 : ℕ) : ℝ) * Real.log (k : ℝ)
      ≤ B * (k : ℝ) / Real.log (k : ℝ) := by
    rw [le_div_iff₀ hlogpos]
    calc ((D + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log (k : ℝ)
        = ((D + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2 := by ring
      _ ≤ B * (k : ℝ) := hbig
  have hpow_le : A * (k : ℝ) ^ D ≤ (k : ℝ) ^ (D + 1) := by
    have h1 : A * (k : ℝ) ^ D ≤ (k : ℝ) * (k : ℝ) ^ D :=
      mul_le_mul_of_nonneg_right hkA (by positivity)
    calc A * (k : ℝ) ^ D ≤ (k : ℝ) * (k : ℝ) ^ D := h1
      _ = (k : ℝ) ^ (D + 1) := by rw [pow_succ']
  have hpow_exp : (k : ℝ) ^ (D + 1)
      = Real.exp (((D + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hkpos]
  calc A * (k : ℝ) ^ D ≤ (k : ℝ) ^ (D + 1) := hpow_le
    _ = Real.exp (((D + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := hpow_exp
    _ ≤ Real.exp (B * (k : ℝ) / Real.log (k : ℝ)) := by
      exact Real.exp_le_exp.mpr hlog_bound

/-- Linear exponential version: if `√k ≥ (D+1)/B` then
`A k^D ≤ exp(B k)`. -/
lemma const_mul_pow_le_exp_linear_of_sqrt {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (D : ℕ) {k : ℕ} (hk4 : 4 ≤ k) (hkA : A ≤ (k : ℝ))
    (hsq : ((D + 1 : ℕ) : ℝ) / B ≤ Real.sqrt (k : ℝ)) :
    A * (k : ℝ) ^ D ≤ Real.exp (B * (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hsqrt_sq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hkpos.le
  have hlog_le_sqrt : Real.log (k : ℝ) ≤ Real.sqrt (k : ℝ) :=
    log_le_sqrt k (by omega)
  have hlog_bound : ((D + 1 : ℕ) : ℝ) * Real.log (k : ℝ) ≤ B * (k : ℝ) := by
    have h1 : ((D + 1 : ℕ) : ℝ) * Real.log (k : ℝ)
        ≤ ((D + 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le_sqrt (by positivity)
    have hs : ((D + 1 : ℕ) : ℝ) ≤ B * Real.sqrt (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsq hB.le
      field_simp [hB.ne'] at this
      linarith
    have h3 : ((D + 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)
        ≤ (B * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) :=
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    have hsqrt_mul : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := by
      calc Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)
          = (Real.sqrt (k : ℝ)) ^ 2 := by ring
        _ = (k : ℝ) := hsqrt_sq
    have h4 : (B * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) = B * (k : ℝ) := by
      rw [mul_assoc, hsqrt_mul]
    linarith
  have hpow_le : A * (k : ℝ) ^ D ≤ (k : ℝ) ^ (D + 1) := by
    have h1 : A * (k : ℝ) ^ D ≤ (k : ℝ) * (k : ℝ) ^ D :=
      mul_le_mul_of_nonneg_right hkA (by positivity)
    calc A * (k : ℝ) ^ D ≤ (k : ℝ) * (k : ℝ) ^ D := h1
      _ = (k : ℝ) ^ (D + 1) := by rw [pow_succ']
  have hpow_exp : (k : ℝ) ^ (D + 1)
      = Real.exp (((D + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hkpos]
  calc A * (k : ℝ) ^ D ≤ (k : ℝ) ^ (D + 1) := hpow_le
    _ = Real.exp (((D + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := hpow_exp
    _ ≤ Real.exp (B * (k : ℝ)) := by exact Real.exp_le_exp.mpr hlog_bound

/-- Eventual version of `const_mul_pow_le_exp_div_log_of_sqrt`. -/
lemma eventually_const_mul_pow_le_exp_div_log {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (D : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      A * (k : ℝ) ^ D ≤ Real.exp (B * (k : ℝ) / Real.log (k : ℝ)) := by
  set R : ℝ := max (max 4 A) ((16 * ((D + 1 : ℕ) : ℝ) / B) ^ 2) with hR
  have hR_nonneg : 0 ≤ R := le_trans (by norm_num : (0 : ℝ) ≤ 4)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨K, hK⟩ := exists_nat_ge R
  refine ⟨K, ?_⟩
  intro k hk
  have hkR : R ≤ (k : ℝ) := le_trans hK (by exact_mod_cast hk)
  have hk4R : (4 : ℝ) ≤ (k : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkR
  have hk4 : 4 ≤ k := by exact_mod_cast hk4R
  have hkA : A ≤ (k : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkR
  have hsqR : (16 * ((D + 1 : ℕ) : ℝ) / B) ^ 2 ≤ (k : ℝ) :=
    le_trans (le_max_right _ _) hkR
  have hRpos : 0 ≤ 16 * ((D + 1 : ℕ) : ℝ) / B := by positivity
  have hsq : 16 * ((D + 1 : ℕ) : ℝ) / B ≤ Real.sqrt (k : ℝ) := by
    have h := Real.sqrt_le_sqrt hsqR
    rwa [Real.sqrt_sq hRpos] at h
  exact const_mul_pow_le_exp_div_log_of_sqrt hA hB D hk4 hkA hsq

/-- Eventual version of `const_mul_pow_le_exp_linear_of_sqrt`. -/
lemma eventually_const_mul_pow_le_exp_linear {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (D : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      A * (k : ℝ) ^ D ≤ Real.exp (B * (k : ℝ)) := by
  set R : ℝ := max (max 4 A) ((((D + 1 : ℕ) : ℝ) / B) ^ 2) with hR
  obtain ⟨K, hK⟩ := exists_nat_ge R
  refine ⟨K, ?_⟩
  intro k hk
  have hkR : R ≤ (k : ℝ) := le_trans hK (by exact_mod_cast hk)
  have hk4R : (4 : ℝ) ≤ (k : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkR
  have hk4 : 4 ≤ k := by exact_mod_cast hk4R
  have hkA : A ≤ (k : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkR
  have hsqR : (((D + 1 : ℕ) : ℝ) / B) ^ 2 ≤ (k : ℝ) := le_trans (le_max_right _ _) hkR
  have hRpos : 0 ≤ ((D + 1 : ℕ) : ℝ) / B := by positivity
  have hsq : ((D + 1 : ℕ) : ℝ) / B ≤ Real.sqrt (k : ℝ) := by
    have h := Real.sqrt_le_sqrt hsqR
    rwa [Real.sqrt_sq hRpos] at h
  exact const_mul_pow_le_exp_linear_of_sqrt hA hB D hk4 hkA hsq

/-- Master decay estimate: for every `A > 0`, `B > 0`, `D`, `δ > 0`, one has
`A k^D exp(-B k / log k) ≤ δ` eventually. -/
lemma eventually_const_pow_mul_exp_neg_div_log_le {A B δ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 < δ) (D : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      A * (k : ℝ) ^ D * Real.exp (- B * (k : ℝ) / Real.log (k : ℝ)) ≤ δ := by
  -- First half: `A k^D ≤ exp((B/2) k / log k)`.
  obtain ⟨K1, hK1⟩ := eventually_const_mul_pow_le_exp_div_log hA (by linarith : 0 < B / 2) D
  -- Second half: `exp(-(B/2) k / log k) ≤ δ` eventually.
  set R2 : ℝ := |2 * Real.log (1 / δ) / B| with hR2def
  set K2r : ℝ := max 4 (R2 ^ 2) with hK2r
  obtain ⟨K2, hK2⟩ := exists_nat_ge K2r
  refine ⟨max K1 K2, ?_⟩
  intro k hk
  have hk1 : K1 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : K2 ≤ k := le_trans (le_max_right _ _) hk
  have hk2r : K2r ≤ (k : ℝ) := le_trans hK2 (by exact_mod_cast hk2)
  have hk4R : (4 : ℝ) ≤ (k : ℝ) := le_trans (le_max_left _ _) hk2r
  have hk4 : 4 ≤ k := by exact_mod_cast hk4R
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogpos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hpow := hK1 k hk1
  -- `exp(-(B/2) k/log k) ≤ δ`
  have hlog_le_sqrt : Real.log (k : ℝ) ≤ Real.sqrt (k : ℝ) :=
    log_le_sqrt k (by omega)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hratio : Real.sqrt (k : ℝ) ≤ (k : ℝ) / Real.log (k : ℝ) := by
    rw [le_div_iff₀ hlogpos]
    have hsqrt_sq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hkpos.le
    calc Real.sqrt (k : ℝ) * Real.log (k : ℝ)
        ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le_sqrt hsqrt_nonneg
      _ = (Real.sqrt (k : ℝ)) ^ 2 := by ring
      _ = (k : ℝ) := hsqrt_sq
  have hsqrt_big : 2 * Real.log (1 / δ) / B ≤ Real.sqrt (k : ℝ) := by
    have hsqR2 : R2 ^ 2 ≤ (k : ℝ) := le_trans (le_max_right _ _) hk2r
    have hR2_nonneg : 0 ≤ R2 := by rw [hR2def]; positivity
    have hR2_le : R2 ≤ Real.sqrt (k : ℝ) := by
      have h := Real.sqrt_le_sqrt hsqR2
      rwa [Real.sqrt_sq hR2_nonneg] at h
    have hle : 2 * Real.log (1 / δ) / B ≤ R2 := by
      rw [hR2def]
      exact le_abs_self _
    exact le_trans hle hR2_le
  have hdecay1 : (B / 2) * Real.sqrt (k : ℝ) ≤ (B / 2) * ((k : ℝ) / Real.log (k : ℝ)) :=
    mul_le_mul_of_nonneg_left hratio (by linarith)
  have hdecay2 : Real.log (1 / δ) ≤ (B / 2) * Real.sqrt (k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsqrt_big (by linarith : 0 ≤ B / 2)
    have hcancel : (B / 2) * (2 * Real.log (1 / δ) / B) = Real.log (1 / δ) := by
      field_simp [hB.ne']
    linarith
  have hdecay3 : Real.log (1 / δ) ≤ (B / 2) * ((k : ℝ) / Real.log (k : ℝ)) :=
    le_trans hdecay2 (by
      have hBhalf : 0 ≤ B / 2 := by linarith
      -- same expression
      exact hdecay1)
  have hexp_le : Real.exp (- ((B / 2) * ((k : ℝ) / Real.log (k : ℝ))))
      ≤ Real.exp (- Real.log (1 / δ)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hexp_eq : Real.exp (- Real.log (1 / δ)) = δ := by
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / δ)]
    field_simp
  have hdecay : Real.exp (- (B / 2) * ((k : ℝ) / Real.log (k : ℝ))) ≤ δ := by
    have hrewrite : - (B / 2) * ((k : ℝ) / Real.log (k : ℝ))
        = - ((B / 2) * ((k : ℝ) / Real.log (k : ℝ))) := by ring
    rw [hrewrite]
    exact le_trans hexp_le (le_of_eq hexp_eq)
  calc A * (k : ℝ) ^ D * Real.exp (- B * (k : ℝ) / Real.log (k : ℝ))
      ≤ Real.exp ((B / 2) * (k : ℝ) / Real.log (k : ℝ))
          * Real.exp (- B * (k : ℝ) / Real.log (k : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (((B / 2) * (k : ℝ) / Real.log (k : ℝ))
          + (- B * (k : ℝ) / Real.log (k : ℝ))) := by rw [Real.exp_add]
    _ = Real.exp (- (B / 2) * ((k : ℝ) / Real.log (k : ℝ))) := by
        congr 1
        field_simp [hlogpos.ne']
        ring
    _ ≤ δ := hdecay

/-- Eventual comparison `A k^D exp(B k) ≤ exp(E k)` when `B < E`. -/
lemma eventually_const_pow_mul_exp_le_exp {A B E : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hBE : B < E) (D : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      A * (k : ℝ) ^ D * Real.exp (B * (k : ℝ)) ≤ Real.exp (E * (k : ℝ)) := by
  obtain ⟨K, hK⟩ := eventually_const_mul_pow_le_exp_linear hA (by linarith : 0 < E - B) D
  refine ⟨K, ?_⟩
  intro k hk
  have hpow := hK k hk
  calc A * (k : ℝ) ^ D * Real.exp (B * (k : ℝ))
      ≤ Real.exp ((E - B) * (k : ℝ)) * Real.exp (B * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (((E - B) * (k : ℝ)) + B * (k : ℝ)) := by rw [Real.exp_add]
    _ = Real.exp (E * (k : ℝ)) := by
        congr 1
        ring

end Erdos728
