import Erdos728SmallPrime.GoodN
import Erdos728SmallPrime.ModulusBound
import Erdos728SmallPrime.Asymptotics

/-!
# Eventual validity of the explicit thresholds for good `N`

This module proves `exists_goodN_of_thresholds` applies for all sufficiently
large `k`.  Each of the ten conditions in `GoodThresholds` is elementary except
the digit-weight sum, which is controlled by the master decay estimate.
-/

set_option maxHeartbeats 2000000

namespace Erdos728

open Finset Real

lemma floor_half_le_of_two_le (t : ℝ) (ht : 2 ≤ t) :
    t / 2 ≤ (Nat.floor t : ℝ) := by
  have h := Nat.lt_floor_add_one t
  linarith

/-- For fixed `C > 0`, all elementary numerical conditions in
`GoodThresholds` hold eventually. -/
lemma eventually_elementary_thresholds {C : ℝ} (hC : 0 < C) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      4 ≤ k ∧ 2 ≤ xval C k ∧ 16 * modulus C k ≤ Nat.floor (xval C k) ∧
      11 ≤ Nat.floor (yval C k) ∧ k < Nat.floor (yval C k) ^ 3 ∧
      128 * k ≤ Nat.floor (yval C k) ^ 2 ∧
      Real.log (modulus C k : ℝ) ≤ (k : ℝ) / (8 * C) := by
  classical
  set c := eps0 C with hcdef
  set a := c / 2 with hadef
  have hcpos : 0 < c := by
    rw [hcdef]
    unfold eps0
    positivity
  have hapos : 0 < a := by
    rw [hadef]
    positivity
  obtain ⟨K1, hK1⟩ := exists_nat_ge (4 : ℝ)
  obtain ⟨K2, hK2⟩ := exists_nat_ge (2 / c)
  obtain ⟨K3, hK3⟩ := exists_nat_ge (11 / a)
  obtain ⟨K4, hK4⟩ := exists_nat_ge C
  obtain ⟨K5, hK5⟩ := exists_nat_ge (2 / a ^ 3)
  obtain ⟨K6, hK6⟩ := exists_nat_ge (128 / a ^ 2)
  obtain ⟨K7, hK7⟩ := exists_nat_ge (1 / a ^ 2)
  obtain ⟨K8, hK8⟩ := exists_nat_ge ((31 : ℝ) * 8 * C / 7)
  refine ⟨K1 + K2 + K3 + K4 + K5 + K6 + K7 + K8, ?_⟩
  intro k hk
  have hk1 : K1 ≤ k := by omega
  have hk2 : K2 ≤ k := by omega
  have hk3 : K3 ≤ k := by omega
  have hk4 : K4 ≤ k := by omega
  have hk5 : K5 ≤ k := by omega
  have hk6 : K6 ≤ k := by omega
  have hk7 : K7 ≤ k := by omega
  have hk8 : K8 ≤ k := by omega
  have hkR1 : (4 : ℝ) ≤ (k : ℝ) := le_trans hK1 (by exact_mod_cast hk1)
  have hkR2 : 2 / c ≤ (k : ℝ) := le_trans hK2 (by exact_mod_cast hk2)
  have hkR3 : 11 / a ≤ (k : ℝ) := le_trans hK3 (by exact_mod_cast hk3)
  have hkR4 : C ≤ (k : ℝ) := le_trans hK4 (by exact_mod_cast hk4)
  have hkR5 : 2 / a ^ 3 ≤ (k : ℝ) := le_trans hK5 (by exact_mod_cast hk5)
  have hkR6 : 128 / a ^ 2 ≤ (k : ℝ) := le_trans hK6 (by exact_mod_cast hk6)
  have hkR7 : 1 / a ^ 2 ≤ (k : ℝ) := le_trans hK7 (by exact_mod_cast hk7)
  have hkR8 : (31 : ℝ) * 8 * C / 7 ≤ (k : ℝ) := le_trans hK8 (by exact_mod_cast hk8)
  have hk4nat : 4 ≤ k := by exact_mod_cast hkR1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hCK : c * (k : ℝ) ≥ 2 := by
    have := (div_le_iff₀ hcpos).mp hkR2
    linarith
  have haK : a * (k : ℝ) ≥ 11 := by
    have := (div_le_iff₀ hapos).mp hkR3
    linarith
  have hkC : 1 ≤ (k : ℝ) / C := by
    rw [le_div_iff₀ hC]
    linarith
  set Y : ℕ := Nat.floor (yval C k) with hYdef
  have hyval_eq : yval C k = c * (k : ℝ) := by
    rw [hYdef] at *
    simp only [yval, hcdef]
  have hYlow : a * (k : ℝ) ≤ (Y : ℝ) := by
    have ht : (2 : ℝ) ≤ c * (k : ℝ) := hCK
    have hfl := floor_half_le_of_two_le (c * (k : ℝ)) ht
    calc a * (k : ℝ) = (c * (k : ℝ)) / 2 := by rw [hadef]; ring
      _ ≤ (Nat.floor (c * (k : ℝ)) : ℝ) := hfl
      _ = (Y : ℝ) := by rw [hYdef, hyval_eq]
  have hY11 : 11 ≤ Y := by
    have : (11 : ℝ) ≤ (Y : ℝ) := le_trans haK hYlow
    exact_mod_cast this
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hx2 : 2 ≤ xval C k := by
    unfold xval
    have h2 : Real.exp (1 : ℝ) ≥ 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      norm_num at this
      linarith
    apply le_trans h2
    exact Real.exp_le_exp.mpr hkC
  -- cubic growth `k < Y^3`
  have hkYcube : k < Y ^ 3 := by
    have ha3k : 2 ≤ a ^ 3 * (k : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < a ^ 3)).mp hkR5
      linarith
    have hY3 : (k : ℝ) < (Y : ℝ) ^ 3 := by
      have h1 : (Y : ℝ) ^ 3 ≥ (a * (k : ℝ)) ^ 3 := by
        apply pow_le_pow_left₀ (by positivity) hYlow
      have h2 : (a * (k : ℝ)) ^ 3 = a ^ 3 * (k : ℝ) ^ 3 := by ring
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by linarith
      have h4 : 4 ≤ (a ^ 3 * (k : ℝ)) * (k : ℝ) := by
        have hh := mul_le_mul ha3k hk2 (by norm_num) (by positivity)
        norm_num at hh ⊢
        exact hh
      nlinarith [h1, h2, ha3k, hk2, hkpos, h4]
    exact_mod_cast hY3
  -- quadratic growth `128 k ≤ Y^2`
  have hkY2 : 128 * k ≤ Y ^ 2 := by
    have ha2k : 128 ≤ a ^ 2 * (k : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < a ^ 2)).mp hkR6
      linarith
    have hYsq : (128 : ℝ) * (k : ℝ) ≤ (Y : ℝ) ^ 2 := by
      have h1 : (Y : ℝ) ^ 2 ≥ (a * (k : ℝ)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) hYlow
      have h2 : (a * (k : ℝ)) ^ 2 = a ^ 2 * (k : ℝ) ^ 2 := by ring
      nlinarith [h1, h2, ha2k, hkpos]
    exact_mod_cast hYsq
  -- logarithm comparison for Lemma 10
  have hlogy : Real.log (k : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
    have ha2k1 : 1 ≤ a ^ 2 * (k : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < a ^ 2)).mp hkR7
      linarith
    have hksq : (k : ℝ) ≤ (Y : ℝ) ^ 2 := by
      have h1 : (Y : ℝ) ^ 2 ≥ (a * (k : ℝ)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) hYlow
      have h2 : (a * (k : ℝ)) ^ 2 = a ^ 2 * (k : ℝ) ^ 2 := by ring
      have : (a ^ 2 * (k : ℝ)) * (k : ℝ) ≥ 1 * (k : ℝ) :=
        mul_le_mul_of_nonneg_right ha2k1 hkpos.le
      nlinarith
    have hlog := Real.log_le_log hkpos hksq
    rw [Real.log_pow] at hlog
    norm_num at hlog
    exact hlog
  have hlogM : Real.log (modulus C k : ℝ) ≤ (k : ℝ) / (8 * C) := by
    apply log_modulus_le_eighth hC (by omega : 2 ≤ k) (by omega : 4 ≤ Nat.floor (yval C k))
    simpa [hYdef] using hlogy
  -- modulus versus floor x
  have hMle : (modulus C k : ℝ) ≤ Real.exp ((k : ℝ) / (8 * C)) := by
    have hMpos : (0 : ℝ) < (modulus C k : ℝ) := by exact_mod_cast modulus_pos C k
    calc (modulus C k : ℝ) = Real.exp (Real.log (modulus C k : ℝ)) := (Real.exp_log hMpos).symm
      _ ≤ Real.exp ((k : ℝ) / (8 * C)) := Real.exp_le_exp.mpr hlogM
  have hXlow : xval C k / 2 ≤ (Nat.floor (xval C k) : ℝ) :=
    floor_half_le_of_two_le (xval C k) hx2
  have hexp7 : (32 : ℝ) ≤ Real.exp (7 * (k : ℝ) / (8 * C)) := by
    have ht : (31 : ℝ) ≤ 7 * (k : ℝ) / (8 * C) := by
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7)).mp hkR8
      field_simp [hC.ne'] at this ⊢
      nlinarith
    have := Real.add_one_le_exp (7 * (k : ℝ) / (8 * C))
    linarith
  have h16M : 16 * modulus C k ≤ Nat.floor (xval C k) := by
    have h16M_R : (16 : ℝ) * (modulus C k : ℝ) ≤ (Nat.floor (xval C k) : ℝ) := by
      have hsplit : Real.exp ((k : ℝ) / C)
          = Real.exp (7 * (k : ℝ) / (8 * C)) * Real.exp ((k : ℝ) / (8 * C)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hC.ne']
        ring
      have hxval_eq : xval C k = Real.exp ((k : ℝ) / C) := rfl
      have h1 : 32 * Real.exp ((k : ℝ) / (8 * C))
          ≤ Real.exp (7 * (k : ℝ) / (8 * C)) * Real.exp ((k : ℝ) / (8 * C)) :=
        mul_le_mul_of_nonneg_right hexp7 (Real.exp_pos _).le
      have h2 : 16 * (modulus C k : ℝ) ≤ 16 * Real.exp ((k : ℝ) / (8 * C)) :=
        mul_le_mul_of_nonneg_left hMle (by norm_num)
      have h3 : xval C k / 2 ≤ (Nat.floor (xval C k) : ℝ) := hXlow
      have hx2' : Real.exp ((k : ℝ) / C) = xval C k := rfl
      nlinarith [h1, h2, h3, hsplit]
    exact_mod_cast h16M_R
  exact ⟨hk4nat, hx2, h16M, hY11, hkYcube, hkY2, hlogM⟩

/-- `√(exp(k/C)) = exp(k/(2C))`. -/
lemma sqrt_xval_eq {C : ℝ} (hC : 0 < C) (k : ℕ) :
    Real.sqrt (xval C k) = Real.exp ((k : ℝ) / (2 * C)) := by
  rw [xval, ← Real.exp_half]
  congr 1
  field_simp [hC.ne']

/-- First polynomial-exponential threshold: the `k(z+1)` term. -/
lemma eventually_threshold_poly1 {C : ℝ} (hC : 0 < C) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      128 * ((k : ℝ) * ((zval k + 1 : ℕ) : ℝ))
        ≤ Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) := by
  obtain ⟨K, hK⟩ := eventually_const_mul_pow_le_exp_linear
    (A := 256) (B := 7 / (8 * C)) (by norm_num) (by positivity) 5
  refine ⟨max K 1, ?_⟩
  intro k hk; have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hpow := hK k hkK
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hz : zval k + 1 ≤ 2 * k ^ 4 := by
    unfold zval
    have hk0 : 0 < k := by omega
    have : 0 < k ^ 4 := pow_pos hk0 4
    omega
  have hleft : 128 * ((k : ℝ) * ((zval k + 1 : ℕ) : ℝ)) ≤ 256 * (k : ℝ) ^ 5 := by
    have hzR : ((zval k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
      have := hz
      norm_num at this ⊢
      exact_mod_cast this
    have hnonneg : 0 ≤ (k : ℝ) := by positivity
    calc 128 * ((k : ℝ) * ((zval k + 1 : ℕ) : ℝ))
        ≤ 128 * ((k : ℝ) * (2 * (k : ℝ) ^ 4)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hzR hnonneg
      _ = 256 * (k : ℝ) ^ 5 := by ring
  have hpow' : 256 * (k : ℝ) ^ 5
      ≤ Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) := by
    convert hpow using 2
    field_simp [hC.ne']
  exact le_trans hleft hpow'

/-- Second polynomial-exponential threshold: the `(z+1)√x` term. -/
lemma eventually_threshold_poly2 {C : ℝ} (hC : 0 < C) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      128 * (((zval k + 1 : ℕ) : ℝ) * Real.sqrt (xval C k))
        ≤ Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) := by
  have hBpos : (0 : ℝ) < 1 / (2 * C) := by positivity
  have hBE : (1 : ℝ) / (2 * C) < 7 / (8 * C) := by
    field_simp [hC.ne']
    nlinarith
  obtain ⟨K, hK⟩ := eventually_const_pow_mul_exp_le_exp
    (A := 256) (B := 1 / (2 * C)) (E := 7 / (8 * C))
    (by norm_num) hBpos hBE 4
  refine ⟨max K 1, ?_⟩
  intro k hk; have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hpow := hK k hkK
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hz : zval k + 1 ≤ 2 * k ^ 4 := by
    unfold zval
    have hk0 : 0 < k := by omega
    have : 0 < k ^ 4 := pow_pos hk0 4
    omega
  have hzR : ((zval k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
    norm_num at hz ⊢
    exact_mod_cast hz
  rw [sqrt_xval_eq hC]
  have hleft : 128 * (((zval k + 1 : ℕ) : ℝ) * Real.exp ((k : ℝ) / (2 * C)))
      ≤ 256 * (k : ℝ) ^ 4 * Real.exp ((1 / (2 * C)) * (k : ℝ)) := by
    have heq : Real.exp ((k : ℝ) / (2 * C))
        = Real.exp ((1 / (2 * C)) * (k : ℝ)) := by congr 1; ring
    rw [heq]
    have hnonneg : 0 ≤ Real.exp ((1 / (2 * C)) * (k : ℝ)) := (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hzR (by norm_num : (0 : ℝ) ≤ 128)
    have hmul2 := mul_le_mul_of_nonneg_right hmul hnonneg
    calc 128 * (((zval k + 1 : ℕ) : ℝ) * Real.exp ((1 / (2 * C)) * (k : ℝ)))
        = (128 * ((zval k + 1 : ℕ) : ℝ)) * Real.exp ((1 / (2 * C)) * (k : ℝ)) := by ring
      _ ≤ (128 * (2 * (k : ℝ) ^ 4)) * Real.exp ((1 / (2 * C)) * (k : ℝ)) := hmul2
      _ = 256 * (k : ℝ) ^ 4 * Real.exp ((1 / (2 * C)) * (k : ℝ)) := by ring
  have hpow' : 256 * (k : ℝ) ^ 4 * Real.exp ((1 / (2 * C)) * (k : ℝ))
      ≤ Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) := by
    convert hpow using 2
    field_simp [hC.ne']
  exact le_trans hleft hpow'

/-- The weight sum threshold: medium-prime digit-weight penalties sum below `1/128`. -/
lemma eventually_threshold_sumW {C : ℝ} (hC : 0 < C) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (∑ p ∈ MediumPrimes C k, ((19 : ℝ) / 20) ^ (Jval C k p)) ≤ 1 / 128 := by
  classical
  have hBpos : (0 : ℝ) < 1 / (320 * C) := by positivity
  obtain ⟨Kdec, hKdec⟩ := eventually_const_pow_mul_exp_neg_div_log_le
    (A := 2) (B := 1 / (320 * C)) (δ := 1 / 128)
    (by norm_num) hBpos (by norm_num) 4
  obtain ⟨Kq, hKq⟩ := exists_nat_ge ((16 * C) ^ 2)
  refine ⟨max (max Kdec Kq) 4, ?_⟩
  intro k hk
  have hkdec : Kdec ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkq : Kq ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk2 : 4 ≤ k := le_trans (le_max_right _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hkgt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk4nat : 1 ≤ k ^ 4 := by
    have h0 : 0 < k ^ 4 := pow_pos (by omega : 0 < k) 4
    omega
  -- `√k ≥ 16 C`
  have hsqrt_ge : 16 * C ≤ Real.sqrt (k : ℝ) := by
    have hsq : ((16 * C) ^ 2) ≤ (k : ℝ) := le_trans hKq (by exact_mod_cast hkq)
    have h := Real.sqrt_le_sqrt hsq
    have hnonneg : 0 ≤ 16 * C := by positivity
    rw [Real.sqrt_sq hnonneg] at h
    exact h
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := by linarith [show (0 : ℝ) < 16 * C by positivity]
  have hsqrt_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := by
    rw [← sq, Real.sq_sqrt hkpos.le]
  -- `16 C log k ≤ k`
  have h16log : 16 * C * Real.log (k : ℝ) ≤ (k : ℝ) := by
    have hlog_le := log_le_sqrt k (by omega : 4 ≤ k)
    have h1 : 16 * C * Real.log (k : ℝ) ≤ 16 * C * Real.sqrt (k : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h2 : 16 * C * Real.sqrt (k : ℝ) ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_pos.le
    linarith
  -- pointwise weight estimate
  have hweight : ∀ p ∈ MediumPrimes C k,
      ((19 : ℝ) / 20) ^ (Jval C k p)
        ≤ Real.exp (- (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ)) := by
    intro p hp
    have hp' := hp
    unfold MediumPrimes at hp'
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hp'
    have hpz : p ≤ zval k := hp'.1.1
    have hpprime : p.Prime := hp'.1.2
    have hpzR : (p : ℝ) ≤ (k : ℝ) ^ 4 := by
      have h := hpz
      unfold zval at h
      exact_mod_cast h
    have hpRpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := hpprime.log_pos
    have hlogp_le : Real.log (p : ℝ) ≤ 4 * Real.log (k : ℝ) := by
      have h := Real.log_le_log hpRpos hpzR
      rw [Real.log_pow] at h
      norm_num at h
      exact h
    -- lower bound for `J_p`
    have ht2 : (2 : ℝ) ≤ ((k : ℝ) / C) / (2 * Real.log (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * Real.log (p : ℝ))]
      -- need `2*(2 log p) ≤ k/C`, follows from log p ≤ 4 log k and 16 C log k ≤ k
      have hmul : (2 * Real.log (p : ℝ)) * 2 ≤ 16 * Real.log (k : ℝ) := by
        nlinarith [hlogp_le]
      have hkC : 16 * Real.log (k : ℝ) ≤ (k : ℝ) / C := by
        apply (le_div_iff₀ hC).mpr
        nlinarith [h16log]
      nlinarith
    have hfl := floor_half_le_of_two_le (((k : ℝ) / C) / (2 * Real.log (p : ℝ))) ht2
    -- compare to `k / (8 C log k)`
    have ht_ge : (k : ℝ) / (8 * C * Real.log (k : ℝ))
        ≤ ((k : ℝ) / C) / (2 * Real.log (p : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity : 0 < 8 * C * Real.log (k : ℝ))
        (by positivity : 0 < 2 * Real.log (p : ℝ))]
      have : (k : ℝ) * (2 * Real.log (p : ℝ))
          ≤ ((k : ℝ) / C) * (8 * C * Real.log (k : ℝ)) := by
        have hR : ((k : ℝ) / C) * (8 * C * Real.log (k : ℝ))
            = 8 * (k : ℝ) * Real.log (k : ℝ) := by
          field_simp [hC.ne']
        rw [hR]
        nlinarith [hlogp_le, hkpos, hlogk_pos]
      exact this
    have hJlow : (k : ℝ) / (16 * C * Real.log (k : ℝ)) ≤ (Jval C k p : ℝ) := by
      unfold Jval
      calc (k : ℝ) / (16 * C * Real.log (k : ℝ))
          = ((k : ℝ) / (8 * C * Real.log (k : ℝ))) / 2 := by
              field_simp [hC.ne', hlogk_pos.ne']
              norm_num
          _ ≤ (((k : ℝ) / C) / (2 * Real.log (p : ℝ))) / 2 := by
              exact div_le_div_of_nonneg_right ht_ge (by norm_num)
          _ ≤ (Nat.floor (((k : ℝ) / C) / (2 * Real.log (p : ℝ))) : ℝ) := hfl
    have hJnonneg : 0 ≤ (Jval C k p : ℝ) := by
      have hdenpos : (0 : ℝ) < 16 * C * Real.log (k : ℝ) := by positivity
      exact le_trans (by positivity : (0 : ℝ) ≤ (k : ℝ) / (16 * C * Real.log (k : ℝ))) hJlow
    -- convert the power to an exponential
    have hbpos : (0 : ℝ) < (19 : ℝ) / 20 := by norm_num
    have hlogb : Real.log ((19 : ℝ) / 20) ≤ - (1 / 20 : ℝ) := by
      have := Real.log_le_sub_one_of_pos hbpos
      norm_num at this ⊢
      linarith
    have hpow_eq : ((19 : ℝ) / 20) ^ (Jval C k p)
        = Real.exp ((Jval C k p : ℝ) * Real.log ((19 : ℝ) / 20)) := by
      rw [Real.exp_nat_mul, Real.exp_log hbpos]
    have hexp_le1 : (Jval C k p : ℝ) * Real.log ((19 : ℝ) / 20)
        ≤ - (Jval C k p : ℝ) / 20 := by
      have := mul_le_mul_of_nonneg_left hlogb hJnonneg
      nlinarith
    have hexp_le2 : - (Jval C k p : ℝ) / 20
        ≤ - (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hJlow (by norm_num : (0 : ℝ) ≤ 20)
      -- h1 : k/(16C logk)/20 ≤ J/20
      have hleft : (k : ℝ) / (16 * C * Real.log (k : ℝ)) / 20
          = (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ) := by
        field_simp [hC.ne', hlogk_pos.ne']
        ring
      have hneg : - ((Jval C k p : ℝ) / 20)
          ≤ - ((k : ℝ) / (16 * C * Real.log (k : ℝ)) / 20) := by
        linarith
      calc - (Jval C k p : ℝ) / 20
          = - ((Jval C k p : ℝ) / 20) := by ring
        _ ≤ - ((k : ℝ) / (16 * C * Real.log (k : ℝ)) / 20) := hneg
        _ = - ((1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ)) := by rw [hleft]
        _ = - (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ) := by ring
    have hexp_mono : Real.exp ((Jval C k p : ℝ) * Real.log ((19 : ℝ) / 20))
        ≤ Real.exp (- (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ)) :=
      Real.exp_le_exp.mpr (le_trans hexp_le1 hexp_le2)
    exact le_trans (le_of_eq hpow_eq) hexp_mono
  -- sum bound
  have hsum_le : (∑ p ∈ MediumPrimes C k, ((19 : ℝ) / 20) ^ (Jval C k p))
      ≤ (MediumPrimes C k).card
          * Real.exp (- (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ)) := by
    calc (∑ p ∈ MediumPrimes C k, ((19 : ℝ) / 20) ^ (Jval C k p))
        ≤ ∑ p ∈ MediumPrimes C k,
            Real.exp (- (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ)) :=
          Finset.sum_le_sum hweight
      _ = (MediumPrimes C k).card
            * Real.exp (- (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((MediumPrimes C k).card : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
    have h1 : (MediumPrimes C k).card ≤ zval k + 1 := card_MediumPrimes_le C k
    have h2 : zval k + 1 ≤ 2 * k ^ 4 := by
      unfold zval
      omega
    have h3 : ((MediumPrimes C k).card : ℝ) ≤ ((2 * k ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast le_trans h1 h2
    simpa using h3
  have hexp_nonneg : 0 ≤ Real.exp (- (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ)) :=
    (Real.exp_pos _).le
  have hfinal : ((MediumPrimes C k).card : ℝ)
        * Real.exp (- (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ))
      ≤ 2 * (k : ℝ) ^ 4
        * Real.exp (- (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ)) :=
    mul_le_mul_of_nonneg_right hcard_le hexp_nonneg
  have hdec := hKdec k hkdec
  have hdec' : 2 * (k : ℝ) ^ 4
      * Real.exp (- (1 / (320 * C)) * (k : ℝ) / Real.log (k : ℝ)) ≤ 1 / 128 := by
    convert hdec using 1
  exact le_trans hsum_le (le_trans hfinal hdec')

/-- All ten thresholds in `GoodThresholds` hold for all sufficiently large `k`. -/
theorem eventually_goodThresholds {C : ℝ} (hC : 0 < C) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → GoodThresholds C k := by
  obtain ⟨Ke, hKe⟩ := eventually_elementary_thresholds hC
  obtain ⟨Kp1, hKp1⟩ := eventually_threshold_poly1 hC
  obtain ⟨Kp2, hKp2⟩ := eventually_threshold_poly2 hC
  obtain ⟨Ks, hKs⟩ := eventually_threshold_sumW hC
  refine ⟨max (max Ke Kp1) (max Kp2 Ks), ?_⟩
  intro k hk
  have hkE : Ke ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk1 : Kp1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk2 : Kp2 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hks : Ks ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  rcases hKe k hkE with ⟨hk4, hx2, h16M, hY11, hYcube, hY2, hlogM⟩
  have hp1 := hKp1 k hk1
  have hp2 := hKp2 k hk2
  have hs := hKs k hks
  unfold GoodThresholds
  dsimp only
  exact ⟨hk4, hlogM, hx2, h16M, hY11, hYcube, hY2, hp1, hp2, hs⟩

/-- Unconditional eventual existence of a good `N`: for every `C > 0`, all
sufficiently large `k` provide `N ∈ [⌊x⌋, 2⌊x⌋)` satisfying `GoodN`. -/
theorem eventually_exists_goodN {C : ℝ} (hC : 0 < C) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ N : ℕ, Nat.floor (xval C k) ≤ N ∧
        N < 2 * Nat.floor (xval C k) ∧ GoodN C k N := by
  obtain ⟨K, hK⟩ := eventually_goodThresholds hC
  refine ⟨K, ?_⟩
  intro k hk
  exact exists_goodN_of_thresholds hC (hK k hk)

end Erdos728
