import Erdos728SmallPrime.BadA
import Erdos728SmallPrime.Reduction
import Erdos728SmallPrime.Problem

/-!
# Assembly of the final theorem

We combine the reduction, the valuation/digit-count construction, the choice of
good `N`, and the four-term bad-`a` bound to obtain unboundedly many triples
satisfying the Erdős #728 conditions.
-/

set_option maxHeartbeats 2000000

namespace Erdos728

open Finset Real

/-- Final assembly for the small-prime route. -/
theorem erdos728Main : erdos728Statement := by
  intro C1 C2 ε hC1 hC1C2 hε0 hεhi
  unfold erdos728UnboundedTriples
  intro M
  set C : ℝ := (C1 + C2) / 2 with hCdef
  have hCpos : 0 < C := by rw [hCdef]; linarith
  have hC1lt : C1 < C := by rw [hCdef]; linarith
  have hCltC2 : C < C2 := by rw [hCdef]; linarith
  have hC2pos : 0 < C2 := lt_trans hC1 hC1C2
  set η : ℝ := ε / 2 + 1 / 4 with hηdef
  have hη0 : 0 < η := by rw [hηdef]; linarith
  have hηhi : η < 1 / 2 := by rw [hηdef]; linarith
  have hεltη : ε < η := by rw [hηdef]; linarith
  have hηεpos : 0 < η - ε := by linarith
  -- asymptotic thresholds supplied by the counting modules
  obtain ⟨Kgood, hKgood⟩ := eventually_exists_goodN (C := C) hCpos
  obtain ⟨Kth, hKth⟩ := eventually_goodThresholds (C := C) hCpos
  obtain ⟨Knonbad, hKnonbad⟩ := eventually_exists_nonbad_a (C := C) (η := η)
    hCpos hη0 hηhi
  -- growth threshold: `max 4 (2/(η-ε)) * k ≤ x`
  set A0 : ℝ := max 4 (2 / (η - ε)) with hA0def
  have hA0pos : 0 < A0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨Kgrowth, hKgrowth⟩ := eventually_const_mul_pow_le_exp_linear
    (A := A0) (B := 1 / C) hA0pos (by positivity) 1
  -- threshold for the two logarithmic gap inequalities
  set R1 : ℝ := (C1 * Real.log 2 * C) / (C - C1) with hR1def
  set R2 : ℝ := (C2 * Real.log 4 * C) / (C2 - C) with hR2def
  obtain ⟨Klog, hKlog⟩ := exists_nat_ge (max R1 R2 + 1)
  -- threshold making `x` at least `2*M`
  obtain ⟨KM, hKM⟩ := eventually_xval_ge (C := C) hCpos (2 * (M : ℝ))
  set K : ℕ := max (max (max Kgood Kth) (max Knonbad Kgrowth))
    (max Klog KM) with hKdef
  set k : ℕ := max K (M + 1) with hkdef
  have hkK : K ≤ k := le_max_left _ _
  have hkKM : M + 1 ≤ k := le_max_right _ _
  have hkM : M ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_good : Kgood ≤ k := le_trans (by unfold K; omega) hkK
  have hk_th : Kth ≤ k := le_trans (by unfold K; omega) hkK
  have hk_nonbad : Knonbad ≤ k := le_trans (by unfold K; omega) hkK
  have hk_growth : Kgrowth ≤ k := le_trans (by unfold K; omega) hkK
  have hk_log : Klog ≤ k := le_trans (by unfold K; omega) hkK
  have hk_MK : KM ≤ k := le_trans (by unfold K; omega) hkK
  -- choose good `N`
  obtain ⟨N, hNlow, hNlt, hGoodN⟩ := hKgood k hk_good
  have hT : GoodThresholds C k := hKth k hk_th
  -- choose a non-bad `a`
  obtain ⟨a, haI, ha_nonbad⟩ :=
    hKnonbad k hk_nonbad N hNlow hNlt hT hGoodN
  -- `x` is positive and larger than `A0*k`, `2*M`
  have hxpos : 0 < xval C k := by unfold xval; positivity
  have hxgrowth : A0 * (k : ℝ) ≤ xval C k := by
    have hp := hKgrowth k hk_growth
    simp only [pow_one] at hp
    unfold xval
    rw [show (k : ℝ) / C = (1 / C) * (k : ℝ) by field_simp]
    exact hp
  have hxM : 2 * (M : ℝ) ≤ xval C k := hKM k hk_MK
  have hx4 : 4 * (k : ℝ) ≤ xval C k := by
    have h4A : (4 : ℝ) ≤ A0 := le_max_left _ _
    have := mul_le_mul_of_nonneg_right h4A hkpos.le
    linarith
  have hxratio : (2 / (η - ε)) * (k : ℝ) ≤ xval C k := by
    have hA : 2 / (η - ε) ≤ A0 := le_max_right _ _
    have := mul_le_mul_of_nonneg_right hA hkpos.le
    linarith
  have hx2 : 2 ≤ xval C k := by
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith [hx4]
  -- floor bounds
  have hfl_half : xval C k / 2 ≤ (Nat.floor (xval C k) : ℝ) :=
    floor_half_le_of_two_le (xval C k) hx2
  have hfl_le : (Nat.floor (xval C k) : ℝ) ≤ xval C k := Nat.floor_le hxpos.le
  have hNge_floor : (Nat.floor (xval C k) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hNlow
  have hNge_2k : (2 * (k : ℝ)) ≤ (N : ℝ) := by
    have hhalf4 : (2 * (k : ℝ)) ≤ xval C k / 2 := by linarith
    linarith [hfl_half, hNge_floor]
  have hNge_xhalf : xval C k / 2 ≤ (N : ℝ) := le_trans hfl_half hNge_floor
  have hNle2x : (N : ℝ) < 2 * xval C k := by
    have hNltR : (N : ℝ) < 2 * (Nat.floor (xval C k) : ℝ) := by exact_mod_cast hNlt
    linarith
  have hNpos : 0 < N := by omega
  -- definitions of `b` and `n`
  set b : ℕ := N - a with hbdef
  set n : ℕ := N - k with hndef
  have ha_le_N : a ≤ N := by
    have h := goodInterval_le_N (η := η) (N := N) (a := a) hη0.le (by linarith) haI
    exact h
  have hk_le_N : k ≤ N := by
    have hkR : (k : ℝ) ≤ (N : ℝ) := by
      have hkR0 : (k : ℝ) ≤ 2 * (k : ℝ) := by linarith [hkpos]
      linarith
    exact_mod_cast hkR
  have hab_sum : a + b = N := by omega
  have hgap : a + b - n = k := by omega
  have hk2N_nat : 2 * k ≤ N := by exact_mod_cast hNge_2k
  have hn_le_N : n ≤ N := by rw [hndef]; omega
  have hn_pos_nat : 0 < n := by rw [hndef]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hk_le_n_nat : k ≤ n := by rw [hndef]; omega
  -- bounds from `a ∈ goodInterval η N`
  have ha_mem := (mem_goodInterval_iff (η := η) (N := N) (a := a)).mp haI
  have ha_low_ceil : Nat.ceil (η * (N : ℝ)) ≤ a := ha_mem.1
  have ha_high_floor : a ≤ Nat.floor ((1 - η) * (N : ℝ)) := ha_mem.2
  have ha_low : η * (N : ℝ) ≤ (a : ℝ) := by
    have hceil : η * (N : ℝ) ≤ (Nat.ceil (η * (N : ℝ)) : ℝ) := Nat.le_ceil _
    have hleR : (Nat.ceil (η * (N : ℝ)) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_low_ceil
    linarith
  have h1η_nonneg : 0 ≤ 1 - η := by linarith
  have ha_high : (a : ℝ) ≤ (1 - η) * (N : ℝ) := by
    have hfl : (Nat.floor ((1 - η) * (N : ℝ)) : ℝ) ≤ (1 - η) * (N : ℝ) :=
      Nat.floor_le (by positivity)
    have hleR : (a : ℝ) ≤ (Nat.floor ((1 - η) * (N : ℝ)) : ℝ) := by exact_mod_cast ha_high_floor
    linarith
  -- the `b` bounds
  have hbR : (b : ℝ) = (N : ℝ) - (a : ℝ) := by
    have : (b : ℕ) = N - a := rfl
    rw [this]
    exact Nat.cast_sub ha_le_N
  have hb_low : η * (N : ℝ) ≤ (b : ℝ) := by rw [hbR]; linarith
  have hb_high : (b : ℝ) ≤ (1 - η) * (N : ℝ) := by rw [hbR]; linarith
  -- the margin `(η-ε) N ≥ k`, hence `(η-ε) N ≥ (1-ε)k`
  have hNratio : (k : ℝ) / (η - ε) ≤ (N : ℝ) := by
    have h1 : (k : ℝ) / (η - ε) ≤ xval C k / 2 := by
      have h := mul_le_mul_of_nonneg_right hxratio (by positivity : 0 ≤ (1 : ℝ) / 2)
      field_simp [hηεpos.ne'] at h ⊢
      linarith
    exact le_trans h1 hNge_xhalf
  have hmargin_core : (k : ℝ) ≤ (η - ε) * (N : ℝ) := by
    have := (div_le_iff₀ hηεpos).mp hNratio
    linarith
  have hmargin : (1 - ε) * (k : ℝ) ≤ (η - ε) * (N : ℝ) := by
    have h1ε : (1 - ε) * (k : ℝ) ≤ 1 * (k : ℝ) := by
      have hεle : 0 ≤ ε := hε0.le
      exact mul_le_mul_of_nonneg_right (by linarith) hkpos.le
    linarith
  have hcentral_upper_common : (1 - η) * (N : ℝ) ≤ (1 - ε) * (n : ℝ) := by
    have hnR : (n : ℝ) = (N : ℝ) - (k : ℝ) := by
      have : (n : ℕ) = N - k := rfl
      rw [this]
      exact Nat.cast_sub hk_le_N
    rw [hnR]
    nlinarith
  -- two-sided centrality: lower side uses `ε < η`
  have hcentral_low_n : ε * (n : ℝ) ≤ η * (N : ℝ) := by
    have hεN : ε * (n : ℝ) ≤ ε * (N : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn_le_N) hε0.le
    have hεη : ε * (N : ℝ) ≤ η * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hεltη.le (by positivity)
    linarith
  have ha_low_eps : ε * (n : ℝ) ≤ (a : ℝ) := le_trans hcentral_low_n ha_low
  have hb_low_eps : ε * (n : ℝ) ≤ (b : ℝ) := le_trans hcentral_low_n hb_low
  have ha_high_eps : (a : ℝ) ≤ (1 - ε) * (n : ℝ) :=
    le_trans ha_high hcentral_upper_common
  have hb_high_eps : (b : ℝ) ≤ (1 - ε) * (n : ℝ) :=
    le_trans hb_high hcentral_upper_common
  -- positivity
  have ha_pos : 0 < a := by
    have hεn : 0 < ε * (n : ℝ) := mul_pos hε0 hn_pos
    have haR : 0 < (a : ℝ) := lt_of_lt_of_le hεn ha_low_eps
    exact_mod_cast haR
  have hb_pos : 0 < b := by
    have hεn : 0 < ε * (n : ℝ) := mul_pos hε0 hn_pos
    have hbRR : 0 < (b : ℝ) := lt_of_lt_of_le hεn hb_low_eps
    exact_mod_cast hbRR
  -- factorial divisibility through the binomial reduction
  have hmult : ∀ p : ℕ, p.Prime → multiplicity p (N.choose k) ≤ multiplicity p (N.choose a) := by
    intro p hp
    have hnot : ¬ BadFor p N k a := by
      intro hbad
      exact ha_nonbad ⟨p, hp, hbad⟩
    unfold BadFor at hnot
    omega
  have hbin : binomialDivides N k a :=
    (binomialDivides_iff_forall_prime_multiplicity_le hk_le_N ha_le_N).mpr hmult
  have hsumN : a + (N - a) = N := by omega
  have hsubkn : N - (N - k) = k := by omega
  have hle_sub : N - k ≤ a + (N - a) := by omega
  have hfac : factorialDivides a b n := by
    have hred := (factorialDivides_iff_binomialDivides (a := a) (b := N - a)
      (n := N - k) hle_sub).mpr ?_
    · simpa [hbdef, hndef] using hred
    · simpa [hsumN, hsubkn] using hbin
  -- logarithmic gap bounds
  have hnR : (n : ℝ) = (N : ℝ) - (k : ℝ) := by
    have : (n : ℕ) = N - k := rfl
    rw [this]
    exact Nat.cast_sub hk_le_N
  have hn_ge_quarter : xval C k / 4 ≤ (n : ℝ) := by
    rw [hnR]
    linarith
  have hn_le_2x : (n : ℝ) ≤ 2 * xval C k := by
    rw [hnR]
    linarith
  have hx4pos : 0 < xval C k / 4 := by positivity
  have hlogx : Real.log (xval C k) = (k : ℝ) / C := by
    unfold xval; rw [Real.log_exp]
  have hlog_lower : (k : ℝ) / C - Real.log 4 ≤ Real.log (n : ℝ) := by
    have hmono : Real.log (xval C k / 4) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) hn_ge_quarter
    rw [Real.log_div hxpos.ne' (by norm_num : (4 : ℝ) ≠ 0), hlogx] at hmono
    norm_num at hmono
    linarith
  have hlog_upper : Real.log (n : ℝ) ≤ Real.log 2 + (k : ℝ) / C := by
    have hmono : Real.log (n : ℝ) ≤ Real.log (2 * xval C k) :=
      Real.log_le_log (by positivity) hn_le_2x
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxpos.ne', hlogx] at hmono
    linarith
  -- numerical margin from `Klog`
  have hklogR : max R1 R2 + 1 ≤ (k : ℝ) := by
    have hKlog_le : (Klog : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_log
    have hcast : (max R1 R2 + 1) ≤ (Klog : ℝ) := hKlog
    linarith
  have hR1lt : R1 < (k : ℝ) := by
    have hle : R1 ≤ max R1 R2 := le_max_left _ _
    have hlt : R1 < max R1 R2 + 1 := by linarith
    exact lt_of_lt_of_le hlt hklogR
  have hR2lt : R2 < (k : ℝ) := by
    have hle : R2 ≤ max R1 R2 := le_max_right _ _
    have hlt : R2 < max R1 R2 + 1 := by linarith
    exact lt_of_lt_of_le hlt hklogR
  have hCminus1 : 0 < C - C1 := by linarith
  have hC2minusC : 0 < C2 - C := by linarith
  have hupper_pre : C1 * (Real.log 2 + (k : ℝ) / C) < (k : ℝ) := by
    have h1 : C1 * Real.log 2 < ((C - C1) / C) * (k : ℝ) := by
      have hR := hR1lt
      unfold R1 at hR
      have hmul := (div_lt_iff₀ hCminus1).mp hR
      have hCpos' := hCpos
      have h2 : C1 * Real.log 2 * C < k * (C - C1) := hmul
      have h3 : C1 * Real.log 2 < (k * (C - C1)) / C := by
        rw [lt_div_iff₀ hCpos']
        linarith
      calc C1 * Real.log 2 < (k * (C - C1)) / C := h3
        _ = ((C - C1) / C) * (k : ℝ) := by field_simp
    have h2 : C1 * ((Real.log 2) + (k : ℝ) / C)
        = C1 * Real.log 2 + (C1 / C) * (k : ℝ) := by field_simp
    rw [h2]
    have h4 : ((C - C1) / C) * (k : ℝ) + (C1 / C) * (k : ℝ) = (k : ℝ) := by
      field_simp [hCpos.ne']
      ring
    have h5 : C1 * Real.log 2 + (C1 / C) * (k : ℝ)
        < ((C - C1) / C) * (k : ℝ) + (C1 / C) * (k : ℝ) := by linarith
    rw [h4] at h5
    exact h5
  have hlower_pre : (k : ℝ) < C2 * ((k : ℝ) / C - Real.log 4) := by
    have h1 : C2 * Real.log 4 < ((C2 - C) / C) * (k : ℝ) := by
      have hR := hR2lt
      unfold R2 at hR
      have hmul := (div_lt_iff₀ hC2minusC).mp hR
      have h2 : C2 * Real.log 4 * C < k * (C2 - C) := by linarith
      have h3 : C2 * Real.log 4 < (k * (C2 - C)) / C := by
        rw [lt_div_iff₀ hCpos]
        linarith
      calc C2 * Real.log 4 < (k * (C2 - C)) / C := h3
        _ = ((C2 - C) / C) * (k : ℝ) := by field_simp
    have h2 : C2 * ((k : ℝ) / C - Real.log 4)
        = (C2 / C) * (k : ℝ) - C2 * Real.log 4 := by field_simp
    rw [h2]
    have hthis : (C2 / C) * (k : ℝ)
        = ((C2 - C) / C) * (k : ℝ) + (k : ℝ) := by
      field_simp [hCpos.ne']
      ring
    nlinarith [h1]
  have hgap_lower : C1 * Real.log (n : ℝ) < (k : ℝ) := by
    have h1 : C1 * Real.log (n : ℝ) ≤ C1 * (Real.log 2 + (k : ℝ) / C) :=
      mul_le_mul_of_nonneg_left hlog_upper hC1.le
    exact lt_of_le_of_lt h1 hupper_pre
  have hgap_upper : (k : ℝ) < C2 * Real.log (n : ℝ) := by
    have h1 : C2 * ((k : ℝ) / C - Real.log 4) ≤ C2 * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_lower hC2pos.le
    exact lt_of_lt_of_le hlower_pre h1
  -- package the triple
  have hgap_nat : ((a + b - n : ℕ) : ℝ) = (k : ℝ) := by
    rw [hgap]
  have hlog_gap_low : C1 * Real.log (n : ℝ) < ((a + b - n : ℕ) : ℝ) := by
    rw [hgap_nat]; exact hgap_lower
  have hlog_gap_high : ((a + b - n : ℕ) : ℝ) < C2 * Real.log (n : ℝ) := by
    rw [hgap_nat]; exact hgap_upper
  have htriple : erdos728Triple ε C1 C2 a b n := by
    unfold erdos728Triple
    exact ⟨ha_pos, hb_pos, hn_pos_nat, ha_low_eps, hb_low_eps,
      ha_high_eps, hb_high_eps, hfac, hlog_gap_low, hlog_gap_high⟩
  refine ⟨a, b, n, ?_, htriple⟩
  -- unboundedness
  have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkM
  have hn_ge_k : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n_nat
  exact le_trans (by exact_mod_cast hkM) hk_le_n_nat

end Erdos728
