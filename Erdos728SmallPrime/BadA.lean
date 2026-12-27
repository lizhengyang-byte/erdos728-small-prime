import Mathlib.Algebra.Field.GeomSum
import Erdos728SmallPrime.Thresholds
import Erdos728SmallPrime.DigitCount
import Erdos728SmallPrime.Counting

/-!
# Counting bad central values of `a` (Lemmas 14, 15 and Proposition 16)

We count the `a` in the central interval `I = [ηN, (1-η)N]` for which
`ν_p (N choose a) < ν_p (N choose k)` at some prime `p`.
-/

set_option maxHeartbeats 2000000

namespace Erdos728

open Finset Real

/-- The central interval `I = [ηN, (1-η)N]` as a finset of naturals. -/
noncomputable def goodInterval (η : ℝ) (N : ℕ) : Finset ℕ :=
  Finset.Ico (Nat.ceil (η * (N : ℝ))) (Nat.floor ((1 - η) * (N : ℝ)) + 1)

/-- `a` is bad for `p` if the `p`-adic valuation of `N choose a` is smaller
than that of `N choose k`. -/
def BadFor (p N k a : ℕ) : Prop :=
  multiplicity p (N.choose a) < multiplicity p (N.choose k)

noncomputable local instance badForDecidablePred (p N k : ℕ) :
    DecidablePred (fun a : ℕ => BadFor p N k a) :=
  Classical.decPred _

noncomputable local instance badExistsDecidablePred (N k : ℕ) :
    DecidablePred (fun a : ℕ => ∃ p : ℕ, p.Prime ∧ BadFor p N k a) :=
  Classical.decPred _

lemma mem_goodInterval_iff {η : ℝ} {N a : ℕ} :
    a ∈ goodInterval η N ↔
      Nat.ceil (η * (N : ℝ)) ≤ a ∧ a ≤ Nat.floor ((1 - η) * (N : ℝ)) := by
  unfold goodInterval
  rw [Finset.mem_Ico]
  omega

/-- The first `J` base-`p` digits of `a` depend only on `a mod p^J`. -/
lemma div_mod_pow_eq_of_mod_pow {p a J i : ℕ} (hp : 0 < p) (hi : i < J) :
    ((a % p ^ J) / p ^ i) % p = (a / p ^ i) % p := by
  set r := a % p ^ J with hrdef
  set q := a / p ^ J with hqdef
  have hN : a = q * p ^ J + r := by
    rw [hqdef, hrdef, Nat.mul_comm]
    exact (Nat.div_add_mod a (p ^ J)).symm
  have hpowpos : 0 < p ^ i := pow_pos hp _
  have hsplit : p ^ J = p ^ i * p ^ (J - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
  have hN2 : a = r + p ^ i * (q * p ^ (J - i)) := by
    rw [hN, hsplit]
    ring
  have hdiv : a / p ^ i = r / p ^ i + q * p ^ (J - i) := by
    rw [hN2, Nat.add_mul_div_left _ _ hpowpos]
  have hJi : 1 ≤ J - i := by omega
  have hpmul : q * p ^ (J - i) = p * (q * p ^ (J - i - 1)) := by
    have hexp : J - i = (J - i - 1) + 1 := by omega
    have hpowEq : p ^ (J - i) = p ^ (J - i - 1) * p := by
      conv_lhs => rw [hexp, pow_succ]
    calc q * p ^ (J - i)
        = q * (p ^ (J - i - 1) * p) := by rw [hpowEq]
      _ = p * (q * p ^ (J - i - 1)) := by ring
  rw [hdiv, hpmul, Nat.add_mul_mod_self_left]

/-- `digitExceedCount` depends only on `a mod p^J`. -/
lemma digitExceedCount_mod_pow {p N a J : ℕ} (hp : 0 < p) :
    digitExceedCount p N (a % p ^ J) J = digitExceedCount p N a J := by
  unfold digitExceedCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rw [← div_mod_pow_eq_of_mod_pow (p := p) (a := a) hp h.1]
    exact h.2
  · intro h
    refine ⟨h.1, ?_⟩
    rw [div_mod_pow_eq_of_mod_pow (p := p) (a := a) hp h.1]
    exact h.2

lemma digitWeight_nonneg (p J r : ℕ) : 0 ≤ digitWeight p J r := by
  unfold digitWeight
  apply Finset.sum_nonneg
  intro i _
  apply div_nonneg
  · positivity
  · positivity

lemma digitWeight_le_J (p J r : ℕ) (hp : 0 < p) : digitWeight p J r ≤ (J : ℝ) := by
  unfold digitWeight
  calc (∑ i : Fin J, (((p - 1 - (r / p ^ (i : ℕ)) % p : ℕ)) : ℝ) / (p : ℝ))
      ≤ ∑ _i : Fin J, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hlt : (r / p ^ (i : ℕ)) % p < p := Nat.mod_lt _ hp
        have hle : p - 1 - (r / p ^ (i : ℕ)) % p ≤ p := by omega
        have hcast : (((p - 1 - (r / p ^ (i : ℕ)) % p : ℕ)) : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast hle
        rw [div_le_one (by exact_mod_cast hp)]
        exact hcast
    _ = (J : ℝ) := by simp

/-- The small-prime annihilation lemma in the exact form needed for the
progression `N ≡ -1 (mod M)`. -/
lemma small_prime_multiplicity_zero {C : ℝ} (hC : 0 < C) {k N p : ℕ}
    (hk : 1 ≤ k) (hp : p.Prime) (hpY : p ≤ Nat.floor (yval C k))
    (hNprog : NProgression C k N) :
    multiplicity p (N.choose k) = 0 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  -- `λ_p ≥ 1` and `p^{λ_p} > k`
  have hlogp_pos : 0 < Real.log (p : ℝ) := hp.log_pos
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : 0 < k + 1)
  have hlogk1_pos : 0 < Real.log ((k : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
  have hratio_nonneg : 0 ≤ Real.log ((k : ℝ) + 1) / Real.log (p : ℝ) :=
    div_nonneg hlogk1_pos.le hlogp_pos.le
  have hceil_lower : Real.log ((k : ℝ) + 1) / Real.log (p : ℝ)
      ≤ (lam k p : ℝ) := Nat.le_ceil _
  have hlam_pos_real : 0 < (lam k p : ℝ) :=
    lt_of_lt_of_le (div_pos hlogk1_pos hlogp_pos) hceil_lower
  have hlam : 1 ≤ lam k p := by exact_mod_cast hlam_pos_real
  have hlog_le : Real.log ((k : ℝ) + 1) ≤ (lam k p : ℝ) * Real.log (p : ℝ) := by
    have := mul_le_mul_of_nonneg_right hceil_lower hlogp_pos.le
    rwa [div_mul_cancel₀ _ hlogp_pos.ne'] at this
  have hpow_ge : (k : ℝ) + 1 ≤ (p : ℝ) ^ (lam k p) := by
    calc (k : ℝ) + 1 = Real.exp (Real.log ((k : ℝ) + 1)) := (Real.exp_log hk1pos).symm
      _ ≤ Real.exp ((lam k p : ℝ) * Real.log (p : ℝ)) := Real.exp_le_exp.mpr hlog_le
      _ = (p : ℝ) ^ (lam k p) := by rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hp.pos)]
  have hk_lt : k < p ^ (lam k p) := by
    have hR : (k : ℝ) < ((p ^ (lam k p) : ℕ) : ℝ) := by
      have hpow_cast : ((p : ℝ) ^ (lam k p)) = ((p ^ (lam k p) : ℕ) : ℝ) := by push_cast; rfl
      linarith
    exact_mod_cast hR
  -- `p^{λ_p} ∣ modulus C k`
  set Y := Nat.floor (yval C k) with hYdef
  have hp_mem : p ∈ (Finset.range (Y + 1)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp⟩
  have hdvdM : p ^ (lam k p) ∣ modulus C k := by
    unfold modulus
    exact Finset.dvd_prod_of_mem (fun q => q ^ (lam k q)) hp_mem
  have hMpos : 0 < modulus C k := modulus_pos C k
  have hpleM : p ^ (lam k p) ≤ modulus C k := Nat.le_of_dvd hMpos hdvdM
  have hpow_two : 2 ≤ p ^ (lam k p) := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (lam k p) := Nat.pow_le_pow_right hp.pos hlam
  have hMgt1 : 1 < modulus C k := lt_of_lt_of_le (by omega : 1 < 2) (le_trans hpow_two hpleM)
  -- `modulus ∣ N + 1`
  have hmod_eq : N % modulus C k = modulus C k - 1 := by
    have h := hNprog
    unfold NProgression at h
    rw [h, Nat.mod_eq_of_lt (by omega : modulus C k - 1 < modulus C k)]
  have hM_dvd : modulus C k ∣ N + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : (N + 1) % modulus C k
        = (N % modulus C k + 1 % modulus C k) % modulus C k := Nat.add_mod _ _ _
    rw [h1, hmod_eq, Nat.mod_eq_of_lt (by omega : 1 < modulus C k)]
    have hsum : modulus C k - 1 + 1 = modulus C k := Nat.sub_add_cancel (by omega : 1 ≤ modulus C k)
    rw [hsum, Nat.mod_self]
  have hdvd : p ^ (lam k p) ∣ N + 1 := dvd_trans hdvdM hM_dvd
  exact multiplicity_choose_eq_zero_of_pow_dvd_add_one hlam hdvd hk_lt


/-- For a medium prime, condition (G1) bounds the valuation by 2: all residue
exceedances can occur only at `j = 1, 2`. -/
lemma medium_multiplicity_le_two {C : ℝ} {k N p : ℕ}
    (hpmed : p ∈ MediumPrimes C k)
    (hG1 : GCond1 C k N) (hp3k : k < p ^ 3) (hkN : k ≤ N) :
    multiplicity p (N.choose k) ≤ 2 := by
  classical
  have hpmed0 : p ∈ MediumPrimes C k := hpmed
  unfold MediumPrimes at hpmed
  simp only [Finset.mem_filter, Nat.mem_primesLE] at hpmed
  obtain ⟨⟨hplez, hp⟩, hpY⟩ := hpmed
  haveI : Fact p.Prime := ⟨hp⟩
  have hJ : N < p ^ (N + 1) := by
    calc N < 2 ^ N := N.lt_two_pow_self
      _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
      _ ≤ p ^ (N + 1) := Nat.pow_le_pow_left hp.two_le _
  rw [multiplicity_choose_eq_residueExceedCount (p := p) (N := N) (r := k)
      (J := N + 1) hkN hJ]
  unfold residueExceedCount
  have hsub : (Finset.Ico 1 (N + 2)).filter (fun j => N % p ^ j < k % p ^ j)
      ⊆ ({1, 2} : Finset ℕ) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    have hj3 : 3 ≤ j := by omega
    have hpj : p ^ 3 ∣ p ^ j := Nat.pow_dvd_pow p hj3
    have hkpj : k % p ^ j = k := by
      apply Nat.mod_eq_of_lt
      exact lt_of_lt_of_le hp3k (Nat.pow_le_pow_right hp.pos hj3)
    have hNmod : (N % p ^ j) % p ^ 3 = N % p ^ 3 := Nat.mod_mod_of_dvd N hpj
    have hlow : k ≤ (N % p ^ j) % p ^ 3 := by
      rw [hNmod]
      exact hG1 p hp hpY hplez
    have hlow' : k ≤ N % p ^ j := le_trans hlow (Nat.mod_le _ _)
    have hcmp : ¬ (N % p ^ j < k % p ^ j) := by
      rw [hkpj]
      exact not_lt.mpr hlow'
    exact hcmp hj.2
  calc ((Finset.Ico 1 (N + 2)).filter (fun j => N % p ^ j < k % p ^ j)).card
      ≤ ({1, 2} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 2 := by decide


/-- **Medium-prime exclusion (Lemma 15)** in interval form.  For a medium
prime `p`, the number of `a ∈ I` which are bad at `p` is at most
`(1 + pJ) exp(-3J/20) |I| + sqrt(x)`. -/
lemma medium_bad_card_le {C : ℝ} {k N p : ℕ} {η : ℝ}
    (hpmed : p ∈ MediumPrimes C k)
    (hgood : GoodN C k N)
    (hkN : k ≤ N)
    (hkp3 : k < p ^ 3)
    (hIleN : ∀ a ∈ goodInterval η N, a ≤ N)
    (hpJ_sqrt : ((p ^ Jval C k p : ℕ) : ℝ) ≤ Real.sqrt (xval C k)) :
    (((goodInterval η N).filter (fun a => BadFor p N k a)).card : ℝ)
      ≤ (1 + (p : ℝ) * (Jval C k p : ℝ))
          * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20)
          * ((goodInterval η N).card : ℝ) + Real.sqrt (xval C k) := by
  classical
  have hpmed0 : p ∈ MediumPrimes C k := hpmed
  unfold MediumPrimes at hpmed
  simp only [Finset.mem_filter, Nat.mem_primesLE] at hpmed
  obtain ⟨⟨hplez, hp⟩, hpY⟩ := hpmed
  haveI : Fact p.Prime := ⟨hp⟩
  set J := Jval C k p with hJdef
  set q := p ^ J with hqdef
  have hqpos : 0 < q := pow_pos hp.pos J
  set lo := Nat.ceil (η * (N : ℝ)) with hlodef
  set hi := Nat.floor ((1 - η) * (N : ℝ)) + 1 with hhidef
  set φ := (1 + (p : ℝ) * (J : ℝ))
      * Real.exp (-(3 : ℝ) * (J : ℝ) / 20) with hφdef
  have hφnonneg : 0 ≤ φ := by
    rw [hφdef]
    positivity
  set S := (Finset.range q).filter
      (fun r => vecExceedCount p N J (digitsVec p J r hp.pos) ≤ 1) with hSdef
  have hS_card_le : (S.card : ℝ) ≤ φ * (q : ℝ) := by
    have hbase := card_residue_exceedLeOne_le p N J hp.pos
    have hWle : digitWeight p J N ≤ (J : ℝ) := digitWeight_le_J p J N hp.pos
    have hWge : (3 : ℝ) * (J : ℝ) / 20 ≤ digitWeight p J N := by
      have hG2 := hgood.2.2 p hp hpY hplez
      simpa [J] using hG2
    have hWnn : 0 ≤ digitWeight p J N := digitWeight_nonneg p J N
    have hcoef : 0 ≤ 1 + (p : ℝ) * digitWeight p J N := by positivity
    have hstep1 : (1 + (p : ℝ) * digitWeight p J N)
        * Real.exp (- digitWeight p J N)
        ≤ (1 + (p : ℝ) * (J : ℝ)) * Real.exp (- digitWeight p J N) := by
      gcongr
    have hstep2 : (1 + (p : ℝ) * (J : ℝ)) * Real.exp (- digitWeight p J N)
        ≤ (1 + (p : ℝ) * (J : ℝ))
          * Real.exp (-(3 : ℝ) * (J : ℝ) / 20) := by
      have hexp_le : Real.exp (- digitWeight p J N)
          ≤ Real.exp (-(3 : ℝ) * (J : ℝ) / 20) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hqnn : 0 ≤ ((p : ℝ) ^ J) := by positivity
    have hqcast : ((q : ℕ) : ℝ) = (p : ℝ) ^ J := by
      rw [hqdef]; norm_num
    have hchain : (S.card : ℝ)
        ≤ (1 + (p : ℝ) * digitWeight p J N)
          * Real.exp (- digitWeight p J N) * (p : ℝ) ^ J := hbase
    calc (S.card : ℝ)
        ≤ (1 + (p : ℝ) * digitWeight p J N)
          * Real.exp (- digitWeight p J N) * (p : ℝ) ^ J := hchain
      _ ≤ (1 + (p : ℝ) * (J : ℝ))
          * Real.exp (-(3 : ℝ) * (J : ℝ) / 20) * (p : ℝ) ^ J := by
            have hprod : (1 + (p : ℝ) * digitWeight p J N)
                * Real.exp (- digitWeight p J N)
                ≤ (1 + (p : ℝ) * (J : ℝ))
                  * Real.exp (-(3 : ℝ) * (J : ℝ) / 20) :=
              le_trans hstep1 hstep2
            exact mul_le_mul_of_nonneg_right hprod hqnn
      _ = φ * (q : ℝ) := by rw [hqcast, hφdef]
  have hS_card_nat : S.card ≤ q := by
    rw [hSdef]
    calc ((Finset.range q).filter _).card ≤ (Finset.range q).card :=
          Finset.card_filter_le _ _
      _ = q := Finset.card_range q
  -- every bad `a` has its residue modulo `q` in `S`
  have hsub : (goodInterval η N).filter (fun a => BadFor p N k a)
      ⊆ (Finset.Ico lo hi).filter (fun x => x % q ∈ S) := by
    intro a ha
    simp only [Finset.mem_filter] at ha
    obtain ⟨haI, haBad⟩ := ha
    have hIco : a ∈ Finset.Ico lo hi := by
      simpa [goodInterval, hlodef, hhidef] using haI
    have hleN : a ≤ N := hIleN a haI
    have hmult2 : multiplicity p (N.choose k) ≤ 2 :=
      medium_multiplicity_le_two hpmed0 hgood.2.1 hkp3 hkN
    unfold BadFor at haBad
    have hmult_a_le_one : multiplicity p (N.choose a) ≤ 1 := by omega
    have hdigit_le : digitExceedCount p N a J ≤ 1 :=
      le_trans (digitExceedCount_le_multiplicity_choose' (p := p) (N := N)
        (r := a) (J := J) hleN) hmult_a_le_one
    have hdigit_mod : digitExceedCount p N (a % q) J ≤ 1 := by
      rw [hqdef, digitExceedCount_mod_pow (p := p) (N := N) (a := a) (J := J) hp.pos]
      exact hdigit_le
    have hmemS : a % q ∈ S := by
      rw [hSdef]
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hqpos, ?_⟩
      rw [vecExceedCount_digitsVec]
      exact hdigit_mod
    exact Finset.mem_filter.mpr ⟨hIco, hmemS⟩
  have hcount := card_filter_Ico_mod_mem_le q lo hi hqpos S
  have hcardI : (goodInterval η N).card = hi - lo := by
    simp [goodInterval, hlodef, hhidef]
  set L := hi - lo with hLdef
  have hL_eq : ((goodInterval η N).card : ℝ) = (L : ℝ) := by
    rw [hcardI]
  have hdiv_bound_nat : q * (L / q) ≤ L := by
    calc q * (L / q) = (L / q) * q := Nat.mul_comm _ _
      _ ≤ L := Nat.div_mul_le_self L q
  have hdiv_bound_real : (q : ℝ) * ((L / q : ℕ) : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast hdiv_bound_nat
  have hS_le_q_real : (S.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hS_card_nat
  have hqle : (q : ℝ) ≤ Real.sqrt (xval C k) := by
    simpa [q, J] using hpJ_sqrt
  have hcounter : (((goodInterval η N).filter (fun a => BadFor p N k a)).card : ℝ)
      ≤ (S.card : ℝ) * ((((L / q) + 1 : ℕ)) : ℝ) := by
    have h1 : ((goodInterval η N).filter (fun a => BadFor p N k a)).card
        ≤ ((Finset.Ico lo hi).filter (fun x => x % q ∈ S)).card :=
      Finset.card_le_card hsub
    have h2 : (((Finset.Ico lo hi).filter (fun x => x % q ∈ S)).card : ℝ)
        ≤ (S.card : ℝ) * ((((hi - lo) / q + 1 : ℕ)) : ℝ) := by
      exact_mod_cast hcount
    have h3 : (hi - lo) = L := by rw [hLdef]
    rw [h3] at h2
    exact le_trans (by exact_mod_cast h1) h2
  -- real arithmetic from `S.card ≤ φ q`, `S.card ≤ q`, and `q (L/q) ≤ L`
  have hrdiv_nn : (0 : ℝ) ≤ ((L / q : ℕ) : ℝ) := by positivity
  have hterm1 : (S.card : ℝ) * ((L / q : ℕ) : ℝ) ≤ φ * (L : ℝ) := by
    calc (S.card : ℝ) * ((L / q : ℕ) : ℝ)
        ≤ (φ * (q : ℝ)) * ((L / q : ℕ) : ℝ) := by
          exact mul_le_mul_of_nonneg_right hS_card_le hrdiv_nn
      _ = φ * ((q : ℝ) * ((L / q : ℕ) : ℝ)) := by ring
      _ ≤ φ * (L : ℝ) := by
          exact mul_le_mul_of_nonneg_left hdiv_bound_real hφnonneg
  have hterm2 : (S.card : ℝ) ≤ Real.sqrt (xval C k) := le_trans hS_le_q_real hqle
  calc (((goodInterval η N).filter (fun a => BadFor p N k a)).card : ℝ)
      ≤ (S.card : ℝ) * ((((L / q) + 1 : ℕ)) : ℝ) := hcounter
    _ = (S.card : ℝ) * ((L / q : ℕ) : ℝ) + (S.card : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    _ ≤ φ * (L : ℝ) + Real.sqrt (xval C k) := add_le_add hterm1 hterm2
    _ = (1 + (p : ℝ) * (J : ℝ))
          * Real.exp (-(3 : ℝ) * (J : ℝ) / 20)
          * ((goodInterval η N).card : ℝ) + Real.sqrt (xval C k) := by
        rw [hL_eq, hφdef, hJdef]


/-- If `q ∣ N - t` and `t < q`, then `N mod q = t`. -/
lemma mod_eq_of_dvd_sub {q N t : ℕ} (ht : t < q) (hle : t ≤ N)
    (hd : q ∣ N - t) : N % q = t := by
  have hzero : (N - t) % q = 0 := Nat.mod_eq_zero_of_dvd hd
  have hN : N = (N - t) + t := by omega
  calc N % q = ((N - t) + t) % q := by conv_lhs => rw [hN]
    _ = ((N - t) % q + t % q) % q := Nat.add_mod _ _ _
    _ = t := by simp [hzero, Nat.mod_eq_of_lt ht]

/-- For `p > k`, the valuation of `N.choose k` is the sum of the valuations
of the `k` consecutive descending factors `N - i`. -/
lemma factorization_choose_eq_sum {p N k : ℕ} (hp : p.Prime) (hk : k ≤ N)
    (hpk : k < p) :
    (N.choose k).factorization p
      = ∑ i ∈ Finset.range k, (N - i).factorization p := by
  classical
  have hfac_ne : (Nat.factorial k) ≠ 0 := Nat.factorial_ne_zero k
  have hchoose_ne : N.choose k ≠ 0 :=
    Nat.ne_of_gt (Nat.choose_pos hk)
  have hnon : ∀ i ∈ Finset.range k, N - i ≠ 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    omega
  calc (N.choose k).factorization p
      = ((Nat.factorial k).factorization p) + (N.choose k).factorization p := by
        rw [Nat.factorization_factorial_eq_zero_of_lt hpk, zero_add]
    _ = (Nat.factorial k * N.choose k).factorization p := by
        rw [Nat.factorization_mul hfac_ne hchoose_ne]
        simp [Finsupp.add_apply]
    _ = (N.descFactorial k).factorization p := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = (∏ i ∈ Finset.range k, (N - i)).factorization p := by
        rw [Nat.descFactorial_eq_prod_range]
    _ = ∑ i ∈ Finset.range k, (N - i).factorization p := by
        rw [Nat.factorization_prod_apply hnon]

/-- The same sum in terms of `multiplicity`. -/
lemma multiplicity_choose_eq_sum {p N k : ℕ} (hp : p.Prime) (hk : k ≤ N)
    (hpk : k < p) :
    multiplicity p (N.choose k)
      = ∑ i ∈ Finset.range k, multiplicity p (N - i) := by
  rw [Nat.multiplicity_eq_factorization hp]
  rw [factorization_choose_eq_sum hp hk hpk]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.multiplicity_eq_factorization hp]

/-- For a large prime `p > k` with `m_p ≥ 1`, all but one factor `N - t`,
`t < k`, have zero `p`-adic valuation; this gives the data of Lemma 15(a). -/
lemma large_t_data {p N k : ℕ} (hp : p.Prime) (hk : k ≤ N) (hpk : k < p)
    (hmp : 1 ≤ multiplicity p (N.choose k)) :
    ∃ t < k, p ∣ N - t ∧
      (∀ i < k, i ≠ t → multiplicity p (N - i) = 0) ∧
      multiplicity p (N.choose k) = multiplicity p (N - t) := by
  classical
  have hsum := multiplicity_choose_eq_sum (p := p) (N := N) (k := k) hp hk hpk
  have hsum_ne : (∑ i ∈ Finset.range k, multiplicity p (N - i)) ≠ 0 := by
    rw [← hsum]
    omega
  obtain ⟨t, htmem, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have htk : t < k := Finset.mem_range.mp htmem
  have htleN : t ≤ N := by omega
  have hfac_pos : 0 < (N - t).factorization p := by
    rw [← Nat.multiplicity_eq_factorization hp]
    omega
  have ht_dvd : p ∣ N - t := Nat.dvd_of_factorization_pos hfac_pos.ne'
  have htkp : t < p := lt_trans htk hpk
  have hmodt : N % p = t := mod_eq_of_dvd_sub htkp htleN ht_dvd
  have hother : ∀ i < k, i ≠ t → multiplicity p (N - i) = 0 := by
    intro i hik hit
    by_contra hz
    have hz_fac : (N - i).factorization p ≠ 0 := by
      rwa [← Nat.multiplicity_eq_factorization hp]
    have hi_dvd : p ∣ N - i := Nat.dvd_of_factorization_pos hz_fac
    have hip : i < p := lt_trans hik hpk
    have hileN : i ≤ N := by omega
    have hmodi : N % p = i := mod_eq_of_dvd_sub hip hileN hi_dvd
    have : i = t := by rw [← hmodi, hmodt]
    exact hit this
  have hsingle : (∑ i ∈ Finset.range k, multiplicity p (N - i))
      = multiplicity p (N - t) := by
    rw [Finset.sum_eq_single t]
    · intro i hi hit
      exact hother i (Finset.mem_range.mp hi) hit
    · intro htnot
      exact absurd htmem htnot
  refine ⟨t, htk, ht_dvd, hother, ?_⟩
  rw [hsum]
  exact hsingle


/-- Geometric bound: `∑_{i=0}^{m-1} p^{-(i+1)} ≤ 2 / p` for `p ≥ 2`. -/
lemma sum_inv_pow_range_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    (∑ i ∈ Finset.range m, (1 : ℝ) / (p : ℝ) ^ (i + 1)) ≤ 2 / (p : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1R : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hpden : (p : ℝ) - 1 ≠ 0 := by linarith
  set x : ℝ := (p : ℝ)⁻¹ with hxdef
  have hx1 : x ≠ 1 := by
    rw [hxdef]
    intro hx
    have hp_eq : (p : ℝ) = 1 := by
      have := congrArg (fun y : ℝ => y⁻¹) hx
      rw [inv_inv] at this
      rw [this]
      simp
    linarith
  have hsum_eq : (∑ i ∈ Finset.range m, (1 : ℝ) / (p : ℝ) ^ (i + 1))
      = x * ∑ i ∈ Finset.range m, x ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hxdef, one_div, inv_pow, pow_succ]
    ring
  have hgeom := geom_sum_eq (x := x) hx1 m
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hxle1 : x ≤ 1 := by
    rw [hxdef]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hxlt1 : x < 1 := lt_of_le_of_ne hxle1 hx1
  have hx1pos : 0 < 1 - x := by linarith
  have hxpow_le : x ^ m ≤ 1 := pow_le_one₀ hx0 hxle1
  have hxpow_nonneg : 0 ≤ x ^ m := pow_nonneg hx0 m
  have hnum_le : 1 - x ^ m ≤ 1 := by linarith
  have hSle : (∑ i ∈ Finset.range m, x ^ i) ≤ (1 - x)⁻¹ := by
    rw [hgeom]
    have hlin : (x ^ m - 1) / (x - 1) = (1 - x ^ m) / (1 - x) := by
      field_simp [hx1pos.ne']
      ring
    rw [hlin, ← one_div]
    exact div_le_div_of_nonneg_right hnum_le hx1pos.le
  have hratio : x * (1 - x)⁻¹ = 1 / ((p : ℝ) - 1) := by
    rw [hxdef]
    field_simp [hpR.ne', hpden]
  have hden_pos : 0 < (p : ℝ) - 1 := by linarith
  calc (∑ i ∈ Finset.range m, (1 : ℝ) / (p : ℝ) ^ (i + 1))
      = x * ∑ i ∈ Finset.range m, x ^ i := hsum_eq
    _ ≤ x * (1 - x)⁻¹ := by
        exact mul_le_mul_of_nonneg_left hSle hx0
    _ = 1 / ((p : ℝ) - 1) := hratio
    _ ≤ 2 / (p : ℝ) := by
        rw [div_le_div_iff₀ hden_pos hpR]
        have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        nlinarith


/-- **Large-prime exclusion (Lemma 15(b))**.  For a large prime `p > k` with
`m_p ≥ 1`, the bad `a ∈ I` are covered by `m_p` residue conditions modulo
`p, p^2, ..., p^{m_p}`; summing the sparse-residue bound gives
`2k|I|/p + k m_p`. -/
lemma large_bad_card_le {p N k : ℕ} {η : ℝ}
    (hp : p.Prime) (hk : k ≤ N) (hpk : k < p)
    (hmp : 1 ≤ multiplicity p (N.choose k))
    (hIleN : ∀ a ∈ goodInterval η N, a ≤ N) :
    (((goodInterval η N).filter (fun a => BadFor p N k a)).card : ℝ)
      ≤ 2 * (k : ℝ) * ((goodInterval η N).card : ℝ) / (p : ℝ)
          + (k : ℝ) * (multiplicity p (N.choose k) : ℝ) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, htk, ht_dvd, hother, hmeq⟩ :=
    large_t_data (p := p) (N := N) (k := k) hp hk hpk hmp
  set m := multiplicity p (N.choose k) with hmdef
  have hm_eq_t : m = multiplicity p (N - t) := hmeq
  -- For all `1 ≤ j ≤ m`, `N mod p^j = t`.
  have hNmod : ∀ j : ℕ, 1 ≤ j → j ≤ m → N % p ^ j = t := by
    intro j hj1 hjm
    have htj : t < p ^ j := by
      have htp : t < p := lt_trans htk hpk
      have hpge : p ≤ p ^ j := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
      exact lt_of_lt_of_le htp hpge
    have hNt_pos : 0 < N - t := by omega
    have hpow_dvd_Nt : p ^ j ∣ N - t := by
      have hjm_dvd : p ^ j ∣ p ^ m := Nat.pow_dvd_pow p hjm
      have hpm_dvd : p ^ m ∣ N - t := by
        rw [hm_eq_t]
        exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hNt_pos.ne').mpr le_rfl
      exact dvd_trans hjm_dvd hpm_dvd
    have htleN : t ≤ N := by omega
    exact mod_eq_of_dvd_sub htj htleN hpow_dvd_Nt
  -- Cover the bad `a` by `a mod p^(i+1) ≤ t`, `i < m`.
  set lo := Nat.ceil (η * (N : ℝ)) with hlodef
  set hi := Nat.floor ((1 - η) * (N : ℝ)) + 1 with hhidef
  set L := hi - lo with hLdef
  let A : ℕ → Finset ℕ := fun i =>
    (goodInterval η N).filter (fun a => a % p ^ (i + 1) ≤ t)
  let B := Finset.biUnion (Finset.range m) A
  have hbad_sub : (goodInterval η N).filter (fun a => BadFor p N k a) ⊆ B := by
    intro a ha
    simp only [Finset.mem_filter] at ha
    obtain ⟨haI, haBad⟩ := ha
    have hleN : a ≤ N := hIleN a haI
    by_contra hnotB
    -- every `j ∈ [1,m]` gives an exceedance, contradicting badness
    have hexceed : ∀ j : ℕ, 1 ≤ j → j ≤ m → N % p ^ j < a % p ^ j := by
      intro j hj1 hjm
      have hmemrange : j - 1 < m := by omega
      have hmem : j - 1 ∈ Finset.range m := Finset.mem_range.mpr hmemrange
      have hnotA : a ∉ A (j - 1) := by
        intro hmemA
        exact hnotB (Finset.mem_biUnion.mpr ⟨j - 1, hmem, hmemA⟩)
      have hnotcond : ¬ (a % p ^ ((j - 1) + 1) ≤ t) := by
        intro hc
        exact hnotA (Finset.mem_filter.mpr ⟨haI, hc⟩)
      have hsub_eq : (j - 1) + 1 = j := by omega
      rw [hsub_eq] at hnotcond
      have htlt : t < a % p ^ j := Nat.lt_of_not_le hnotcond
      rw [hNmod j hj1 hjm]
      exact htlt
    -- choose `J` large enough that residue count computes multiplicity and covers `1..m`
    set J := N + m + 1 with hJdef
    have hJlt : N < p ^ J := by
      have hJgtN : N < J := by omega
      calc N < 2 ^ N := N.lt_two_pow_self
        _ ≤ 2 ^ J := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        _ ≤ p ^ J := Nat.pow_le_pow_left hp.two_le J
    have hmult_a := multiplicity_choose_eq_residueExceedCount (p := p) (N := N)
      (r := a) (J := J) hleN hJlt
    have hcount_ge : m ≤ residueExceedCount p N a J := by
      unfold residueExceedCount
      have hsub : (Finset.Ico 1 (m + 1)).image (fun j => j) ⊆
          (Finset.Ico 1 (J + 1)).filter (fun j => N % p ^ j < a % p ^ j) := by
        intro j hj
        simp only [Finset.mem_image, Finset.mem_Ico] at hj
        obtain ⟨j', hjrange, rfl⟩ := hj
        have hj1 : 1 ≤ j' := hjrange.1
        have hjm : j' ≤ m := by omega
        have hjmJ : j' < J + 1 := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hjmJ⟩,
          hexceed j' hj1 hjm⟩
      have hcard := Finset.card_le_card hsub
      have himage : ((Finset.Ico 1 (m + 1)).image (fun j => j)).card = m := by
        rw [Finset.card_image_of_injective _ (fun x y hxy => hxy)]
        simp
      calc m = ((Finset.Ico 1 (m + 1)).image (fun j => j)).card := himage.symm
        _ ≤ ((Finset.Ico 1 (J + 1)).filter (fun j => N % p ^ j < a % p ^ j)).card := hcard
    have hbad_lt : multiplicity p (N.choose a) < m := haBad
    rw [hmult_a] at hbad_lt
    omega
  -- bound each piece `A i`
  have hLcard : (goodInterval η N).card = L := by
    simp [goodInterval, lo, hi, L, hlodef, hhidef]
  have hA_bound : ∀ i ∈ Finset.range m,
      ((A i).card : ℝ) ≤ (k : ℝ) * (L : ℝ) / (p : ℝ) ^ (i + 1) + (k : ℝ) := by
    intro i hi_mem
    set q := p ^ (i + 1) with hqdef
    have hqpos : 0 < q := pow_pos hp.pos _
    have hAi_sub : A i ⊆ (Finset.Ico lo hi).filter
        (fun x => x % q ∈ Finset.range (t + 1)) := by
      intro a ha
      simp only [A, Finset.mem_filter] at ha
      obtain ⟨haI, hacond⟩ := ha
      have hIco : a ∈ Finset.Ico lo hi := by
        simpa [goodInterval, hlodef, hhidef] using haI
      have hmodmem : a % q ≤ t := hacond
      exact Finset.mem_filter.mpr ⟨hIco, Finset.mem_range.mpr (by omega)⟩
    have hcnt := card_filter_Ico_mod_mem_le q lo hi hqpos (Finset.range (t + 1))
    have hcard_le : (A i).card ≤ (t + 1) * (L / q + 1) := by
      have h1 : (A i).card
          ≤ ((Finset.Ico lo hi).filter (fun x => x % q ∈ Finset.range (t + 1))).card :=
        Finset.card_le_card hAi_sub
      have h2 : ((Finset.Ico lo hi).filter
          (fun x => x % q ∈ Finset.range (t + 1))).card
          ≤ (Finset.range (t + 1)).card * ((hi - lo) / q + 1) := hcnt
      have h3 : (Finset.range (t + 1)).card = t + 1 := Finset.card_range _
      have h4 : hi - lo = L := by rw [hLdef]
      rw [h3, h4] at h2
      exact le_trans h1 h2
    have ht1 : t + 1 ≤ k := by omega
    have hcard_le_k : (A i).card ≤ k * (L / q + 1) :=
      le_trans hcard_le (Nat.mul_le_mul_right _ ht1)
    -- replace the integer quotient by the real quotient
    have hdiv_nat : q * (L / q) ≤ L := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self L q
    have hdiv_real : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := by
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
      rw [le_div_iff₀ hqR]
      have hcast : (q : ℝ) * ((L / q : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdiv_nat
      rwa [mul_comm] at hcast
    have hcount_real : ((A i).card : ℝ)
        ≤ (k : ℝ) * (((L / q : ℕ) : ℝ) + 1) := by
      exact_mod_cast hcard_le_k
    have hq_pow : (q : ℝ) = (p : ℝ) ^ (i + 1) := by rw [hqdef]; norm_num
    have hqRpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    calc ((A i).card : ℝ)
        ≤ (k : ℝ) * (((L / q : ℕ) : ℝ) + 1) := hcount_real
      _ ≤ (k : ℝ) * ((L : ℝ) / (q : ℝ) + 1) := by
          gcongr
      _ = (k : ℝ) * (L : ℝ) / (q : ℝ) + (k : ℝ) := by ring
      _ = (k : ℝ) * (L : ℝ) / (p : ℝ) ^ (i + 1) + (k : ℝ) := by rw [hq_pow]
  -- union bound and geometric summation
  have hB_card : (B.card : ℝ) ≤ (k : ℝ) * (L : ℝ)
      * (∑ i ∈ Finset.range m, (1 : ℝ) / (p : ℝ) ^ (i + 1))
      + (k : ℝ) * (m : ℝ) := by
    have hbi : B.card ≤ ∑ i ∈ Finset.range m, (A i).card := Finset.card_biUnion_le
    have hbi_real : (B.card : ℝ) ≤ (∑ i ∈ Finset.range m, (A i).card : ℝ) := by
      exact_mod_cast hbi
    have hsum_real : (∑ i ∈ Finset.range m, (A i).card : ℝ)
        ≤ ∑ i ∈ Finset.range m, ((k : ℝ) * (L : ℝ) / (p : ℝ) ^ (i + 1) + (k : ℝ)) := by
      exact Finset.sum_le_sum hA_bound
    have hsum_eval : (∑ i ∈ Finset.range m,
          ((k : ℝ) * (L : ℝ) / (p : ℝ) ^ (i + 1) + (k : ℝ)))
        = (k : ℝ) * (L : ℝ)
            * (∑ i ∈ Finset.range m, (1 : ℝ) / (p : ℝ) ^ (i + 1))
          + (k : ℝ) * (m : ℝ) := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i ∈ Finset.range m, (k : ℝ) * (L : ℝ) / (p : ℝ) ^ (i + 1))
          = (k : ℝ) * (L : ℝ)
              * (∑ i ∈ Finset.range m, (1 : ℝ) / (p : ℝ) ^ (i + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have h2 : (∑ i ∈ Finset.range m, (k : ℝ)) = (k : ℝ) * (m : ℝ) := by
        simp [mul_comm]
      rw [h1, h2]
    calc (B.card : ℝ)
        ≤ (∑ i ∈ Finset.range m, (A i).card : ℝ) := hbi_real
      _ ≤ ∑ i ∈ Finset.range m,
          ((k : ℝ) * (L : ℝ) / (p : ℝ) ^ (i + 1) + (k : ℝ)) := hsum_real
      _ = (k : ℝ) * (L : ℝ)
            * (∑ i ∈ Finset.range m, (1 : ℝ) / (p : ℝ) ^ (i + 1))
          + (k : ℝ) * (m : ℝ) := hsum_eval
  have hgeom := sum_inv_pow_range_le hp.two_le m
  have hfac_nonneg : 0 ≤ (k : ℝ) * (L : ℝ) := by positivity
  have hB_final : (B.card : ℝ) ≤
      2 * (k : ℝ) * (L : ℝ) / (p : ℝ) + (k : ℝ) * (m : ℝ) := by
    calc (B.card : ℝ)
        ≤ (k : ℝ) * (L : ℝ)
            * (∑ i ∈ Finset.range m, (1 : ℝ) / (p : ℝ) ^ (i + 1))
          + (k : ℝ) * (m : ℝ) := hB_card
      _ ≤ (k : ℝ) * (L : ℝ) * (2 / (p : ℝ)) + (k : ℝ) * (m : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hgeom hfac_nonneg
          linarith
      _ = 2 * (k : ℝ) * (L : ℝ) / (p : ℝ) + (k : ℝ) * (m : ℝ) := by ring
  have hbad_le_B : (((goodInterval η N).filter (fun a => BadFor p N k a)).card : ℝ)
      ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hbad_sub
  calc (((goodInterval η N).filter (fun a => BadFor p N k a)).card : ℝ)
      ≤ (B.card : ℝ) := hbad_le_B
    _ ≤ 2 * (k : ℝ) * (L : ℝ) / (p : ℝ) + (k : ℝ) * (m : ℝ) := hB_final
    _ = 2 * (k : ℝ) * ((goodInterval η N).card : ℝ) / (p : ℝ)
          + (k : ℝ) * (multiplicity p (N.choose k) : ℝ) := by
        rw [hLcard, hmdef]


/-- Active large primes `p > z` dividing `N choose k`. -/
noncomputable def LargePrimes (C : ℝ) (k N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter
    (fun p => zval k < p ∧ 1 ≤ multiplicity p (N.choose k))

lemma mem_LargePrimes {C : ℝ} {k N p : ℕ} :
    p ∈ LargePrimes C k N ↔
      p.Prime ∧ p ≤ N ∧ zval k < p ∧ 1 ≤ multiplicity p (N.choose k) := by
  unfold LargePrimes
  simp only [Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN, hpprime⟩, hz, hm⟩
    exact ⟨hpprime, hpN, hz, hm⟩
  · rintro ⟨hpprime, hpN, hz, hm⟩
    exact ⟨⟨hpN, hpprime⟩, hz, hm⟩

lemma lt_zval {k : ℕ} (hk : 2 ≤ k) : k < zval k := by
  unfold zval
  have hkpos : 0 < k := by omega
  have h1 : k < k ^ 2 := by
    calc k = k * 1 := by rw [mul_one]
      _ < k * k := Nat.mul_lt_mul_of_pos_left (by omega : 1 < k) hkpos
      _ = k ^ 2 := by ring
  have h2 : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right hkpos (by norm_num)
  omega

lemma factorization_prod_range_eq_multiplicity_choose {p N k : ℕ}
    (hp : p.Prime) (hk : k ≤ N) (hpk : k < p) :
    (∏ i ∈ Finset.range k, (N - i)).factorization p
      = multiplicity p (N.choose k) := by
  have hnon : ∀ i ∈ Finset.range k, N - i ≠ 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    omega
  rw [Nat.factorization_prod_apply hnon]
  rw [multiplicity_choose_eq_sum hp hk hpk]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.multiplicity_eq_factorization hp]

/-- The product of the active large prime powers divides the product of the
`k` consecutive factors `N - i`. -/
lemma largePrimePower_prod_dvd_desc {C : ℝ} {k N : ℕ}
    (hk : 2 ≤ k) (hkN : k ≤ N) (hzk : k < zval k) :
    (∏ p ∈ LargePrimes C k N, p ^ multiplicity p (N.choose k))
      ∣ (∏ i ∈ Finset.range k, (N - i)) := by
  classical
  set S := LargePrimes C k N with hS
  set M := ∏ i ∈ Finset.range k, (N - i) with hMdef
  have hMne : M ≠ 0 := by
    rw [hMdef]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [Finset.mem_range] at hi
    omega
  have hQne : (∏ p ∈ S, p ^ multiplicity p (N.choose k)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp' := (mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hp
    exact pow_ne_zero _ hp'.1.ne_zero
  rw [← Nat.factorization_le_iff_dvd hQne hMne]
  intro q
  -- evaluate the factorization of the left product
  have hLfac : (∏ p ∈ S, p ^ multiplicity p (N.choose k)).factorization q
      = ∑ p ∈ S, (p ^ multiplicity p (N.choose k)).factorization q := by
    rw [Nat.factorization_prod_apply]
    intro p hp
    have hp' := (mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hp
    exact pow_ne_zero _ hp'.1.ne_zero
  have hterm_fac : ∀ p ∈ S,
      (p ^ multiplicity p (N.choose k)).factorization q
        = if q = p then multiplicity p (N.choose k) else 0 := by
    intro p hp
    have hpprime : p.Prime := ((mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hp).1
    rw [hpprime.factorization_pow]
    by_cases hqp : q = p
    · subst q; simp
    · have hpq : p ≠ q := fun h => hqp h.symm
      simp [hqp, hpq]
  rw [hLfac]
  rw [Finset.sum_congr rfl hterm_fac]
  by_cases hqS : q ∈ S
  · rw [Finset.sum_eq_single q]
    · simp [hqS]
      -- need factorization M at q equals multiplicity q choose k
      have hqmem := (mem_LargePrimes (C := C) (k := k) (N := N) (p := q)).mp hqS
      have hqprime : q.Prime := hqmem.1
      have hqz : zval k < q := hqmem.2.2.1
      have hqk : k < q := lt_trans hzk hqz
      rw [factorization_prod_range_eq_multiplicity_choose (p := q) (N := N) (k := k)
        hqprime hkN hqk]
    · intro p hp hpne
      have hqp : q ≠ p := fun h => hpne h.symm
      simp [hqp]
    · intro hqnot
      exact absurd hqS hqnot
  · have hzero : (∑ p ∈ S, (if q = p then multiplicity p (N.choose k) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hqp : q ≠ p := by
        intro h; apply hqS; rw [h]; exact hp
      simp [hqp]
    rw [hzero]
    exact Nat.zero_le _

lemma largePrimes_bounds {C : ℝ} {k N : ℕ} (hC : 0 < C) (hk : 2 ≤ k)
    (hkN : k ≤ N) (hNle : (N : ℝ) ≤ 2 * xval C k) :
    ((LargePrimes C k N).card : ℝ) * Real.log (zval k)
        ≤ (k : ℝ) * Real.log (2 * xval C k) ∧
    (∑ p ∈ LargePrimes C k N,
        (multiplicity p (N.choose k) : ℝ)) * Real.log (zval k)
        ≤ (k : ℝ) * Real.log (2 * xval C k) := by
  classical
  set S := LargePrimes C k N with hS
  set M := ∏ i ∈ Finset.range k, (N - i) with hMdef
  have hzk : k < zval k := lt_zval hk
  have hzpos : 0 < zval k := by omega
  have hxpos : 0 < xval C k := by unfold xval; positivity
  have hMpos : 0 < M := by
    rw [hMdef]
    apply Finset.prod_pos
    intro i hi
    rw [Finset.mem_range] at hi
    omega
  have hMne : M ≠ 0 := Nat.ne_of_gt hMpos
  have hM_le_Npow : M ≤ N ^ k := by
    rw [hMdef]
    calc (∏ i ∈ Finset.range k, (N - i))
        ≤ ∏ _i ∈ Finset.range k, N := by
          apply Finset.prod_le_prod
          intro i hi
          rw [Finset.mem_range] at hi
          omega
      _ = N ^ k := by simp
  have hM_le_real : (M : ℝ) ≤ (2 * xval C k) ^ k := by
    have h1 : (M : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast hM_le_Npow
    have h2 : (N : ℝ) ^ k ≤ (2 * xval C k) ^ k := by
      exact pow_le_pow_left₀ (Nat.cast_nonneg N) hNle k
    exact le_trans h1 h2
  have hlogM : Real.log (M : ℝ) ≤ (k : ℝ) * Real.log (2 * xval C k) := by
    calc Real.log (M : ℝ)
        ≤ Real.log ((2 * xval C k) ^ k) :=
          Real.log_le_log (by exact_mod_cast hMpos) hM_le_real
      _ = (k : ℝ) * Real.log (2 * xval C k) := by rw [Real.log_pow]
  have hQmp_dvd : (∏ p ∈ S, p ^ multiplicity p (N.choose k)) ∣ M := by
    rw [hMdef]
    exact largePrimePower_prod_dvd_desc (C := C) hk hkN hzk
  have hQmp_ne : (∏ p ∈ S, p ^ multiplicity p (N.choose k)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hpp := (mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hp
    exact pow_ne_zero _ hpp.1.ne_zero
  have hQmp_le_M : (∏ p ∈ S, p ^ multiplicity p (N.choose k)) ≤ M :=
    Nat.le_of_dvd hMpos hQmp_dvd
  have hQmp_log_le_M :
      Real.log ((∏ p ∈ S, p ^ multiplicity p (N.choose k) : ℕ) : ℝ)
        ≤ Real.log (M : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast Nat.pos_of_ne_zero hQmp_ne
    · exact_mod_cast hQmp_le_M
  -- log expansion for Qmp
  have hQmp_log_expand :
      Real.log ((∏ p ∈ S, p ^ multiplicity p (N.choose k) : ℕ) : ℝ)
        = ∑ p ∈ S, (multiplicity p (N.choose k) : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod]
    rw [Real.log_prod]
    · apply Finset.sum_congr rfl
      intro p hp
      have hpp := (mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hp
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hpp := (mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hp
      have hpnz : p ^ multiplicity p (N.choose k) ≠ 0 :=
        pow_ne_zero _ hpp.1.ne_zero
      exact_mod_cast hpnz
  have hQmp_log_ge :
      (∑ p ∈ S, (multiplicity p (N.choose k) : ℝ)) * Real.log (zval k)
        ≤ Real.log ((∏ p ∈ S, p ^ multiplicity p (N.choose k) : ℕ) : ℝ) := by
    rw [hQmp_log_expand]
    calc (∑ p ∈ S, (multiplicity p (N.choose k) : ℝ)) * Real.log (zval k)
        = ∑ p ∈ S, (multiplicity p (N.choose k) : ℝ) * Real.log (zval k) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ p ∈ S, (multiplicity p (N.choose k) : ℝ) * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpp := (mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hp
          have hpz : zval k < p := hpp.2.2.1
          have hlp : Real.log (zval k) ≤ Real.log (p : ℝ) := by
            apply Real.log_le_log
            · exact_mod_cast hzpos
            · exact_mod_cast le_of_lt hpz
          exact mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg _)
  have hsum_mp_bound :
      (∑ p ∈ S, (multiplicity p (N.choose k) : ℝ)) * Real.log (zval k)
        ≤ (k : ℝ) * Real.log (2 * xval C k) :=
    le_trans hQmp_log_ge (le_trans hQmp_log_le_M hlogM)
  -- cardinal bound
  set Qcard := ∏ p ∈ S, p with hQcarddef
  have hQcard_dvd_Qmp : Qcard ∣ ∏ p ∈ S, p ^ multiplicity p (N.choose k) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpp := (mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hp
    have hmp : multiplicity p (N.choose k) ≠ 0 := by omega
    simpa using (dvd_pow_self p hmp)
  have hQcard_dvd_M : Qcard ∣ M := dvd_trans hQcard_dvd_Qmp hQmp_dvd
  have hQcard_pos : 0 < Qcard := by
    rw [hQcarddef]
    apply Finset.prod_pos
    intro p hp
    exact ((mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hp).1.pos
  have hQcard_le_M : Qcard ≤ M := Nat.le_of_dvd hMpos hQcard_dvd_M
  have hQcard_log_le_M : Real.log (Qcard : ℝ) ≤ Real.log (M : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast hQcard_pos
    · exact_mod_cast hQcard_le_M
  have hQcard_log_expand : Real.log (Qcard : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [hQcarddef, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast ((mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hp).1.ne_zero
  have hQcard_log_ge :
      (S.card : ℝ) * Real.log (zval k) ≤ Real.log (Qcard : ℝ) := by
    rw [hQcard_log_expand]
    calc (S.card : ℝ) * Real.log (zval k)
        = ∑ p ∈ S, Real.log (zval k) := by
          rw [Finset.sum_const]
          simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpp := (mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hp
          have hpz : zval k < p := hpp.2.2.1
          apply Real.log_le_log
          · exact_mod_cast hzpos
          · exact_mod_cast le_of_lt hpz
  have hcard_bound :
      (S.card : ℝ) * Real.log (zval k) ≤ (k : ℝ) * Real.log (2 * xval C k) :=
    le_trans hQcard_log_ge (le_trans hQcard_log_le_M hlogM)
  exact ⟨hcard_bound, hsum_mp_bound⟩

/-- For a medium prime `p`, `p^{J_p} ≤ √x`. -/
lemma prime_pow_Jval_le_sqrt {C : ℝ} (hC : 0 < C) {k p : ℕ}
    (hp : p.Prime) (hk : 0 < k) :
    ((p ^ Jval C k p : ℕ) : ℝ) ≤ Real.sqrt (xval C k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : 0 < (k : ℝ) / C := div_pos hkR hC
  have hlognp : 0 < Real.log (p : ℝ) := hp.log_pos
  have ht_nonneg : 0 ≤ ((k : ℝ) / C) / (2 * Real.log (p : ℝ)) := by positivity
  have hJle : (Jval C k p : ℝ) ≤ ((k : ℝ) / C) / (2 * Real.log (p : ℝ)) := by
    unfold Jval
    exact Nat.floor_le ht_nonneg
  have hmul := mul_le_mul_of_nonneg_right hJle hlognp.le
  have hdiv : (((k : ℝ) / C) / (2 * Real.log (p : ℝ))) * Real.log (p : ℝ)
      = (k : ℝ) / (2 * C) := by
    field_simp [hC.ne', hlognp.ne']
  have hJlog : (Jval C k p : ℝ) * Real.log (p : ℝ) ≤ (k : ℝ) / (2 * C) := by
    calc (Jval C k p : ℝ) * Real.log (p : ℝ)
        ≤ (((k : ℝ) / C) / (2 * Real.log (p : ℝ))) * Real.log (p : ℝ) := hmul
      _ = (k : ℝ) / (2 * C) := hdiv
  have hbase : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  calc ((p ^ Jval C k p : ℕ) : ℝ)
      = (p : ℝ) ^ Jval C k p := by norm_num
    _ = Real.exp (Real.log ((p : ℝ) ^ Jval C k p)) :=
        (Real.exp_log (pow_pos hbase _)).symm
    _ = Real.exp ((Jval C k p : ℝ) * Real.log (p : ℝ)) := by rw [Real.log_pow]
    _ ≤ Real.exp ((k : ℝ) / (2 * C)) := Real.exp_le_exp.mpr hJlog
    _ = Real.sqrt (xval C k) := (sqrt_xval_eq hC k).symm

/-- The central interval `I = [η N, (1-η)N]` has real cardinal at least
`(1-2η)N - 2`. -/
lemma goodInterval_card_lower {η : ℝ} {N : ℕ} (hη0 : 0 < η) (hη : η < 1 / 2) :
    ((1 - 2 * η) * (N : ℝ) - 2) ≤ ((goodInterval η N).card : ℝ) := by
  classical
  set lo := Nat.ceil (η * (N : ℝ)) with hlodef
  set hi := Nat.floor ((1 - η) * (N : ℝ)) + 1 with hhidef
  have hηN_nonneg : 0 ≤ η * (N : ℝ) := by positivity
  have hci : (lo : ℝ) < η * (N : ℝ) + 1 := by
    rw [hlodef]
    exact Nat.ceil_lt_add_one hηN_nonneg
  have hfl : (Nat.floor ((1 - η) * (N : ℝ)) : ℝ) + 1
      > (1 - η) * (N : ℝ) := by
    have := Nat.lt_floor_add_one ((1 - η) * (N : ℝ))
    linarith
  have hhi_gt : ((hi : ℕ) : ℝ) > (1 - η) * (N : ℝ) := by
    rw [hhidef]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  have hcomp : ((goodInterval η N).card : ℝ)
      ≥ ((hi : ℕ) : ℝ) - (lo : ℝ) := by
    unfold goodInterval
    change ((Finset.Ico lo hi).card : ℝ) ≥ (hi : ℝ) - (lo : ℝ)
    by_cases hle : lo ≤ hi
    · have hcard : (Finset.Ico lo hi).card = hi - lo := by simp
      rw [hcard, Nat.cast_sub hle]
    · have hcard0 : (Finset.Ico lo hi).card = 0 := by
        rw [Finset.card_eq_zero, Finset.Ico_eq_empty_iff]
        omega
      rw [hcard0, Nat.cast_zero]
      have : ((hi : ℕ) : ℝ) - (lo : ℝ) ≤ 0 := by
        have hhi_le_lo : (hi : ℕ) ≤ lo := by omega
        have hhiR_le_loR : ((hi : ℕ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hhi_le_lo
        linarith
      linarith
  have hreal : ((hi : ℕ) : ℝ) - (lo : ℝ) > (1 - 2 * η) * (N : ℝ) - 1 := by
    have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  linarith


lemma prime_le_N_of_badFor {p N k a : ℕ} (hp : p.Prime)
    (hbad : BadFor p N k a) : p ≤ N := by
  by_contra h
  have hNp : N < p := by omega
  have hfac := Nat.factorization_choose_eq_zero_of_lt (n := N) (k := k) hNp
  have hz : multiplicity p (N.choose k) = 0 := by
    rw [Nat.multiplicity_eq_factorization hp]
    exact hfac
  unfold BadFor at hbad
  omega

/-- Every bad prime is either a medium prime or belongs to the active large
prime set `LargePrimes`. -/
lemma badFor_mem_medium_or_large {C : ℝ} {k N p a : ℕ}
    (hC : 0 < C) (hk : 1 ≤ k) (hNprog : NProgression C k N)
    (hp : p.Prime) (hbad : BadFor p N k a) :
    p ∈ MediumPrimes C k ∨ p ∈ LargePrimes C k N := by
  classical
  have hpN : p ≤ N := prime_le_N_of_badFor hp hbad
  by_cases hsmall : p ≤ Nat.floor (yval C k)
  · have hz := small_prime_multiplicity_zero hC hk hp hsmall hNprog
    unfold BadFor at hbad
    omega
  · push_neg at hsmall
    by_cases hmed : p ≤ zval k
    · left
      unfold MediumPrimes
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨⟨hmed, hp⟩, hsmall⟩
    · push_neg at hmed
      right
      rw [mem_LargePrimes]
      unfold BadFor at hbad
      refine ⟨hp, hpN, hmed, ?_⟩
      omega


/-- If `0 ≤ η ≤ 1`, every element of the central interval is at most `N`. -/
lemma goodInterval_le_N {η : ℝ} {N a : ℕ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : a ∈ goodInterval η N) : a ≤ N := by
  have ha' := (mem_goodInterval_iff (η := η) (N := N) (a := a)).mp ha
  have hleFloor : a ≤ Nat.floor ((1 - η) * (N : ℝ)) := ha'.2
  have hbase_nonneg : 0 ≤ (1 - η) * (N : ℝ) := by
    have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hfloor_le : (Nat.floor ((1 - η) * (N : ℝ)) : ℝ) ≤ (1 - η) * (N : ℝ) :=
    Nat.floor_le hbase_nonneg
  have hleR : (a : ℝ) ≤ (1 - η) * (N : ℝ) := by
    have : (a : ℝ) ≤ (Nat.floor ((1 - η) * (N : ℝ)) : ℝ) := by exact_mod_cast hleFloor
    linarith
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hleN_R : (1 - η) * (N : ℝ) ≤ (N : ℝ) := by nlinarith
  have : (a : ℝ) ≤ (N : ℝ) := le_trans hleR hleN_R
  exact_mod_cast this

/-- **Proposition 16, four-term count**: the total number of bad `a ∈ I` is
bounded by the medium-prime and large-prime terms of the small-prime paper. -/
lemma bad_card_le_four_terms {C η : ℝ} {k N : ℕ}
    (hC : 0 < C) (hη0 : 0 < η) (hηhi : η < 1 / 2)
    (hT : GoodThresholds C k) (hgood : GoodN C k N)
    (hkN : k ≤ N) (hNle : (N : ℝ) ≤ 2 * xval C k) :
    (((goodInterval η N).filter
        (fun a => ∃ p : ℕ, p.Prime ∧ BadFor p N k a)).card : ℝ)
      ≤ (∑ p ∈ MediumPrimes C k,
            (1 + (p : ℝ) * (Jval C k p : ℝ))
              * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
          * ((goodInterval η N).card : ℝ)
        + ((MediumPrimes C k).card : ℝ) * Real.sqrt (xval C k)
        + 2 * (k : ℝ) * ((goodInterval η N).card : ℝ)
          * ((k : ℝ) * Real.log (2 * xval C k)
              / ((zval k : ℝ) * Real.log (zval k)))
        + (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
              / Real.log (zval k)) := by
  classical
  rcases hT with ⟨hk4, hlogM, hx2, h16M, hY11, hkY3, hY2, hpoly1, hpoly2, hsumW⟩
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hη1 : η ≤ 1 := by linarith
  have hIleN : ∀ a ∈ goodInterval η N, a ≤ N :=
    fun a ha => goodInterval_le_N hη0.le hη1 ha
  set I := goodInterval η N with hIdef
  set med := MediumPrimes C k with hmeddef
  set S := LargePrimes C k N with hSdef
  let B : ℕ → Finset ℕ := fun p => I.filter (fun a => BadFor p N k a)
  let Bad := I.filter (fun a => ∃ p : ℕ, p.Prime ∧ BadFor p N k a)
  let Umed := med.biUnion B
  let Ularge := S.biUnion B
  -- coverage of all bad `a` by medium and active large primes
  have hcov : Bad ⊆ Umed ∪ Ularge := by
    intro a ha
    simp only [Bad, Finset.mem_filter] at ha
    obtain ⟨haI, p, hp, hbad⟩ := ha
    have hmem := badFor_mem_medium_or_large hC hk1 hgood.1 hp hbad
    have haB : a ∈ B p := by
      simp only [B, Finset.mem_filter]
      exact ⟨haI, hbad⟩
    rcases hmem with hpm | hpS
    · rw [Finset.mem_union]
      left
      exact Finset.mem_biUnion.mpr ⟨p, hpm, haB⟩
    · rw [Finset.mem_union]
      right
      exact Finset.mem_biUnion.mpr ⟨p, hpS, haB⟩
  have hcard_union : (Bad.card : ℝ) ≤ (Umed.card : ℝ) + (Ularge.card : ℝ) := by
    have h1 : Bad.card ≤ (Umed ∪ Ularge).card := Finset.card_le_card hcov
    have h2 : (Umed ∪ Ularge).card ≤ Umed.card + Ularge.card :=
      Finset.card_union_le Umed Ularge
    exact_mod_cast le_trans h1 h2
  have hmed_bi : (Umed.card : ℝ) ≤ ∑ p ∈ med, ((B p).card : ℝ) := by
    have h := Finset.card_biUnion_le (s := med) (t := B)
    exact_mod_cast h
  have hlarge_bi : (Ularge.card : ℝ) ≤ ∑ p ∈ S, ((B p).card : ℝ) := by
    have h := Finset.card_biUnion_le (s := S) (t := B)
    exact_mod_cast h
  -- medium-prime term
  have hmed_each : ∀ p ∈ med,
      ((B p).card : ℝ)
        ≤ (1 + (p : ℝ) * (Jval C k p : ℝ))
            * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20)
            * ((I).card : ℝ) + Real.sqrt (xval C k) := by
    intro p hpmed
    have hpmed' : p ∈ MediumPrimes C k := by simpa [med] using hpmed
    unfold MediumPrimes at hpmed'
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hpmed'
    have hpz : p ≤ zval k := hpmed'.1.1
    have hpprime : p.Prime := hpmed'.1.2
    have hpY : Nat.floor (yval C k) < p := hpmed'.2
    have hkp3 : k < p ^ 3 := by
      have hYp3 : Nat.floor (yval C k) ^ 3 < p ^ 3 :=
        Nat.pow_lt_pow_left hpY (by norm_num : 3 ≠ 0)
      exact lt_trans hkY3 hYp3
    have hpJ : ((p ^ Jval C k p : ℕ) : ℝ) ≤ Real.sqrt (xval C k) :=
      prime_pow_Jval_le_sqrt hC hpprime (by omega)
    exact medium_bad_card_le (C := C) (k := k) (N := N) (η := η) (p := p)
      hpmed hgood hkN hkp3 hIleN hpJ
  have hmed_sum : (∑ p ∈ med, ((B p).card : ℝ))
      ≤ (∑ p ∈ med,
            (1 + (p : ℝ) * (Jval C k p : ℝ))
              * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
          * ((I).card : ℝ)
        + ((med).card : ℝ) * Real.sqrt (xval C k) := by
    calc (∑ p ∈ med, ((B p).card : ℝ))
        ≤ ∑ p ∈ med,
            ((1 + (p : ℝ) * (Jval C k p : ℝ))
              * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20)
              * ((I).card : ℝ) + Real.sqrt (xval C k)) :=
          Finset.sum_le_sum hmed_each
      _ = (∑ p ∈ med,
            (1 + (p : ℝ) * (Jval C k p : ℝ))
              * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
          * ((I).card : ℝ)
        + ((med).card : ℝ) * Real.sqrt (xval C k) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  -- large-prime term
  have hzpos_nat : 0 < zval k := by
    unfold zval
    exact pow_pos (by omega : 0 < k) 4
  have hz_log_pos : 0 < Real.log (zval k : ℝ) := by
    apply Real.log_pos
    have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hzr : (zval k : ℝ) = (k : ℝ) ^ 4 := by unfold zval; norm_num
    rw [hzr]
    have hk1R : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    exact one_lt_pow₀ hk1R (by norm_num)
  have hlarge_each : ∀ p ∈ S,
      ((B p).card : ℝ)
        ≤ 2 * (k : ℝ) * ((I).card : ℝ) / (p : ℝ)
            + (k : ℝ) * (multiplicity p (N.choose k) : ℝ) := by
    intro p hpS
    have hpS' := (mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hpS
    have hpprime : p.Prime := hpS'.1
    have hpN : p ≤ N := hpS'.2.1
    have hpz : zval k < p := hpS'.2.2.1
    have hmp : 1 ≤ multiplicity p (N.choose k) := hpS'.2.2.2
    have hpk : k < p := lt_trans (lt_zval hk2) hpz
    exact large_bad_card_le (p := p) (N := N) (k := k) (η := η)
      hpprime hkN hpk hmp hIleN
  have hlarge_sum : (∑ p ∈ S, ((B p).card : ℝ))
      ≤ 2 * (k : ℝ) * ((I).card : ℝ) * (∑ p ∈ S, 1 / (p : ℝ))
        + (k : ℝ) * (∑ p ∈ S, (multiplicity p (N.choose k) : ℝ)) := by
    calc (∑ p ∈ S, ((B p).card : ℝ))
        ≤ ∑ p ∈ S,
            (2 * (k : ℝ) * ((I).card : ℝ) / (p : ℝ)
              + (k : ℝ) * (multiplicity p (N.choose k) : ℝ)) :=
          Finset.sum_le_sum hlarge_each
      _ = (∑ p ∈ S, 2 * (k : ℝ) * ((I).card : ℝ) / (p : ℝ))
            + (k : ℝ) * (∑ p ∈ S, (multiplicity p (N.choose k) : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (k : ℝ) * ((I).card : ℝ) * (∑ p ∈ S, 1 / (p : ℝ))
            + (k : ℝ) * (∑ p ∈ S, (multiplicity p (N.choose k) : ℝ)) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          ring
  -- bounds on the two large-prime sums
  have hbounds := largePrimes_bounds (C := C) (k := k) (N := N)
    hC hk2 hkN hNle
  have hcardS_le : (S.card : ℝ) ≤
      (k : ℝ) * Real.log (2 * xval C k) / Real.log (zval k : ℝ) := by
    rw [le_div_iff₀ hz_log_pos]
    exact hbounds.1
  have hsum_inv_le_z : (∑ p ∈ S, 1 / (p : ℝ)) ≤ (S.card : ℝ) / (zval k : ℝ) := by
    have hzRpos : (0 : ℝ) < (zval k : ℝ) := by exact_mod_cast hzpos_nat
    calc (∑ p ∈ S, 1 / (p : ℝ))
        ≤ ∑ p ∈ S, 1 / (zval k : ℝ) := by
          apply Finset.sum_le_sum
          intro p hpS
          have hpS' := (mem_LargePrimes (C := C) (k := k) (N := N) (p := p)).mp hpS
          have hpz : zval k < p := hpS'.2.2.1
          have hzRle : (zval k : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hpz
          have hppos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hzRpos hzRle
          exact one_div_le_one_div_of_le hzRpos hzRle
      _ = (S.card : ℝ) / (zval k : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hsum_inv_bound : (∑ p ∈ S, 1 / (p : ℝ)) ≤
      (k : ℝ) * Real.log (2 * xval C k)
        / ((zval k : ℝ) * Real.log (zval k : ℝ)) := by
    have hzRpos : (0 : ℝ) < (zval k : ℝ) := by exact_mod_cast hzpos_nat
    calc (∑ p ∈ S, 1 / (p : ℝ))
        ≤ (S.card : ℝ) / (zval k : ℝ) := hsum_inv_le_z
      _ ≤ ((k : ℝ) * Real.log (2 * xval C k) / Real.log (zval k : ℝ))
            / (zval k : ℝ) := by
          exact div_le_div_of_nonneg_right hcardS_le hzRpos.le
      _ = (k : ℝ) * Real.log (2 * xval C k)
            / ((zval k : ℝ) * Real.log (zval k : ℝ)) := by
          field_simp [hzRpos.ne', hz_log_pos.ne']
  have hsum_mp_bound :
      (∑ p ∈ S, (multiplicity p (N.choose k) : ℝ)) ≤
        (k : ℝ) * Real.log (2 * xval C k) / Real.log (zval k : ℝ) := by
    rw [le_div_iff₀ hz_log_pos]
    exact hbounds.2
  have hlarge_final : (∑ p ∈ S, ((B p).card : ℝ))
      ≤ 2 * (k : ℝ) * ((I).card : ℝ)
          * ((k : ℝ) * Real.log (2 * xval C k)
              / ((zval k : ℝ) * Real.log (zval k : ℝ)))
        + (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
              / Real.log (zval k : ℝ)) := by
    calc (∑ p ∈ S, ((B p).card : ℝ))
        ≤ 2 * (k : ℝ) * ((I).card : ℝ) * (∑ p ∈ S, 1 / (p : ℝ))
            + (k : ℝ) * (∑ p ∈ S, (multiplicity p (N.choose k) : ℝ)) := hlarge_sum
      _ ≤ 2 * (k : ℝ) * ((I).card : ℝ)
            * ((k : ℝ) * Real.log (2 * xval C k)
                / ((zval k : ℝ) * Real.log (zval k : ℝ)))
          + (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
                / Real.log (zval k : ℝ)) := by
          have hcoef : 0 ≤ 2 * (k : ℝ) * ((I).card : ℝ) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hsum_inv_bound hcoef
          have hkR : 0 ≤ (k : ℝ) := hkpos.le
          have h2 := mul_le_mul_of_nonneg_left hsum_mp_bound hkR
          exact add_le_add h1 h2
  calc (Bad.card : ℝ)
      ≤ (Umed.card : ℝ) + (Ularge.card : ℝ) := hcard_union
    _ ≤ (∑ p ∈ med, ((B p).card : ℝ)) + (∑ p ∈ S, ((B p).card : ℝ)) :=
        add_le_add hmed_bi hlarge_bi
    _ ≤ ((∑ p ∈ med,
            (1 + (p : ℝ) * (Jval C k p : ℝ))
              * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
          * ((I).card : ℝ)
        + ((med).card : ℝ) * Real.sqrt (xval C k))
        + (2 * (k : ℝ) * ((I).card : ℝ)
            * ((k : ℝ) * Real.log (2 * xval C k)
                / ((zval k : ℝ) * Real.log (zval k : ℝ)))
          + (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
                / Real.log (zval k : ℝ))) :=
        add_le_add hmed_sum hlarge_final
    _ = (∑ p ∈ med,
            (1 + (p : ℝ) * (Jval C k p : ℝ))
              * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
          * ((I).card : ℝ)
        + ((med).card : ℝ) * Real.sqrt (xval C k)
        + 2 * (k : ℝ) * ((I).card : ℝ)
          * ((k : ℝ) * Real.log (2 * xval C k)
              / ((zval k : ℝ) * Real.log (zval k : ℝ)))
        + (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
              / Real.log (zval k : ℝ)) := by ring


/-- If `N ≥ ⌊x⌋`, `x ≥ 2`, `η < 1/2` and `(1-2η)x ≥ 8`, then
`|I| ≥ ((1-2η)/4) x`. -/
lemma goodInterval_card_ge_quarter_x {C η : ℝ} {k N : ℕ}
    (hη0 : 0 < η) (hηhi : η < 1 / 2)
    (hx2 : 2 ≤ xval C k)
    (hNlow : Nat.floor (xval C k) ≤ N)
    (hxbig : 8 ≤ (1 - 2 * η) * xval C k) :
    ((1 - 2 * η) / 4) * xval C k ≤ ((goodInterval η N).card : ℝ) := by
  have hlow := goodInterval_card_lower (η := η) (N := N) hη0 hηhi
  have hfl := floor_half_le_of_two_le (xval C k) hx2
  have hflR : xval C k / 2 ≤ (Nat.floor (xval C k) : ℝ) := hfl
  have hNge : (Nat.floor (xval C k) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNlow
  have hNge_half : xval C k / 2 ≤ (N : ℝ) := le_trans hflR hNge
  have hnonneg : 0 ≤ 1 - 2 * η := by linarith
  have hmulN : (1 - 2 * η) * (xval C k / 2) ≤ (1 - 2 * η) * (N : ℝ) :=
    mul_le_mul_of_nonneg_left hNge_half hnonneg
  have hxbig' : 8 / (1 - 2 * η) ≤ xval C k := by
    have hpos : 0 < 1 - 2 * η := by linarith
    rw [div_le_iff₀ hpos]
    linarith
  have hsub : 2 ≤ ((1 - 2 * η) / 4) * xval C k := by
    have hpos : 0 < 1 - 2 * η := by linarith
    have : (1 - 2 * η) * xval C k / 4 ≥ 2 := by linarith
    calc 2 ≤ (1 - 2 * η) * xval C k / 4 := this
      _ = ((1 - 2 * η) / 4) * xval C k := by ring
  linarith

/-- `x = exp(k/C)` eventually dominates any fixed real bound. -/
lemma eventually_xval_ge {C : ℝ} (hC : 0 < C) (R : ℝ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → R ≤ xval C k := by
  set A : ℝ := max R 1 with hAdef
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBpos : 0 < 1 / (2 * C) := by positivity
  obtain ⟨K0, hK0⟩ := eventually_const_mul_pow_le_exp_linear
    (A := A) (B := 1 / (2 * C)) hApos hBpos 0
  refine ⟨max K0 1, ?_⟩
  intro k hk
  have hk0 : K0 ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hpow := hK0 k hk0
  have hkRnonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
  have hA_le : A ≤ Real.exp ((1 / (2 * C)) * (k : ℝ)) := by
    simpa using hpow
  have hR_le_A : R ≤ A := le_max_left _ _
  have hkR : 0 ≤ (k : ℝ) := hkRnonneg
  have hCpos : 0 < C := hC
  have hexp_le : Real.exp ((1 / (2 * C)) * (k : ℝ))
      ≤ Real.exp ((1 / C) * (k : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hcoef : (1 / (2 * C)) ≤ (1 / C) := by
      rw [one_div, one_div, inv_le_inv₀ (by positivity : (0 : ℝ) < 2 * C) hC]
      linarith
    exact mul_le_mul_of_nonneg_right hcoef hkRnonneg
  have hxeq : xval C k = Real.exp ((1 / C) * (k : ℝ)) := by
    unfold xval
    congr 1
    ring
  calc R ≤ A := hR_le_A
    _ ≤ Real.exp ((1 / (2 * C)) * (k : ℝ)) := hA_le
    _ ≤ Real.exp ((1 / C) * (k : ℝ)) := hexp_le
    _ = xval C k := hxeq.symm

/-- The elementary threshold `16 C log k ≤ k` holds eventually. -/
lemma eventually_16C_log_le {C : ℝ} (hC : 0 < C) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      4 ≤ k ∧ 16 * C * Real.log (k : ℝ) ≤ (k : ℝ) := by
  obtain ⟨K0, hK0⟩ := exists_nat_ge ((16 * C) ^ 2)
  refine ⟨max K0 4, ?_⟩
  intro k hk
  have hk0 : K0 ≤ k := le_trans (le_max_left _ _) hk
  have hk4 : 4 ≤ k := le_trans (le_max_right _ _) hk
  refine ⟨hk4, ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsq : (16 * C) ^ 2 ≤ (k : ℝ) := le_trans hK0 (by exact_mod_cast hk0)
  have hsqrt_ge : 16 * C ≤ Real.sqrt (k : ℝ) := by
    have h := Real.sqrt_le_sqrt hsq
    have hnn : 0 ≤ 16 * C := by positivity
    rwa [Real.sqrt_sq hnn] at h
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := by linarith [show (0 : ℝ) < 16 * C by positivity]
  have hlog_le : Real.log (k : ℝ) ≤ Real.sqrt (k : ℝ) := log_le_sqrt k hk4
  have h1 : 16 * C * Real.log (k : ℝ) ≤ 16 * C * Real.sqrt (k : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have h2 : 16 * C * Real.sqrt (k : ℝ) ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
    mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_pos.le
  have hsqk : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := by
    rw [← sq, Real.sq_sqrt hkpos.le]
  linarith


/-- Lower bound for `J_p` on medium primes: `J_p ≥ k/(16 C log k)`. -/
lemma Jval_ge_medium {C : ℝ} (hC : 0 < C) {k p : ℕ}
    (hk4 : 4 ≤ k) (hp : p.Prime) (hpz : p ≤ zval k)
    (h16 : 16 * C * Real.log (k : ℝ) ≤ (k : ℝ)) :
    (k : ℝ) / (16 * C * Real.log (k : ℝ)) ≤ (Jval C k p : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hpRpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hpRge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hlogp_pos : 0 < Real.log (p : ℝ) := hp.log_pos
  have hpzR : (p : ℝ) ≤ (k : ℝ) ^ 4 := by
    have h := hpz
    unfold zval at h
    exact_mod_cast h
  have hlogp_le : Real.log (p : ℝ) ≤ 4 * Real.log (k : ℝ) := by
    have h := Real.log_le_log hpRpos hpzR
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have ht2 : (2 : ℝ) ≤ ((k : ℝ) / C) / (2 * Real.log (p : ℝ)) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * Real.log (p : ℝ))]
    have hmul : (2 * Real.log (p : ℝ)) * 2 ≤ 16 * Real.log (k : ℝ) := by
      nlinarith [hlogp_le]
    have hkC : 16 * Real.log (k : ℝ) ≤ (k : ℝ) / C := by
      apply (le_div_iff₀ hC).mpr
      nlinarith [h16]
    nlinarith
  have hfl := floor_half_le_of_two_le (((k : ℝ) / C) / (2 * Real.log (p : ℝ))) ht2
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
  unfold Jval
  calc (k : ℝ) / (16 * C * Real.log (k : ℝ))
      = ((k : ℝ) / (8 * C * Real.log (k : ℝ))) / 2 := by
          field_simp [hC.ne', hlogk_pos.ne']
          norm_num
    _ ≤ (((k : ℝ) / C) / (2 * Real.log (p : ℝ))) / 2 := by
          exact div_le_div_of_nonneg_right ht_ge (by norm_num)
    _ ≤ (Nat.floor (((k : ℝ) / C) / (2 * Real.log (p : ℝ))) : ℝ) := hfl

/-- Upper bound for `J_p`: `J_p ≤ k/(2 C log 2)`. -/
lemma Jval_le_medium {C : ℝ} (hC : 0 < C) {k p : ℕ} (hp2 : 2 ≤ p) :
    (Jval C k p : ℝ) ≤ (k : ℝ) / (2 * C * Real.log 2) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpRpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hp2
  have hkRnonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hkC_nonneg : 0 ≤ (k : ℝ) / C := by positivity
  have ht_nonneg : 0 ≤ ((k : ℝ) / C) / (2 * Real.log (p : ℝ)) := by positivity
  have hJle : (Jval C k p : ℝ) ≤ ((k : ℝ) / C) / (2 * Real.log (p : ℝ)) := by
    unfold Jval
    exact Nat.floor_le ht_nonneg
  have ht_le : ((k : ℝ) / C) / (2 * Real.log (p : ℝ))
      ≤ ((k : ℝ) / C) / (2 * Real.log 2) := by
    have hdenp : 0 < 2 * Real.log (p : ℝ) := by positivity
    have hden2 : 0 < 2 * Real.log 2 := by positivity
    rw [div_le_div_iff₀ hdenp hden2]
    have hmul := mul_le_mul_of_nonneg_left hlogp_ge hkC_nonneg
    nlinarith
  have heq : ((k : ℝ) / C) / (2 * Real.log 2) = (k : ℝ) / (2 * C * Real.log 2) := by
    field_simp [hC.ne', hlog2_pos.ne']
  exact le_trans hJle (le_trans ht_le (le_of_eq heq))


/-- **Term 1 vanishes**: the sum of the medium-prime coefficients `φ_p`
tends to zero. -/
lemma eventually_sum_medium_phi_le {C : ℝ} (hC : 0 < C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (∑ p ∈ MediumPrimes C k,
        (1 + (p : ℝ) * (Jval C k p : ℝ))
          * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20)) ≤ δ := by
  classical
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set B0 : ℝ := 1 / (2 * C * Real.log 2) with hB0def
  have hB0pos : 0 < B0 := by rw [hB0def]; positivity
  set A1 : ℝ := 1 + B0 with hA1def
  have hA1pos : 0 < A1 := by linarith
  set Bdec : ℝ := 3 / (320 * C) with hBdecdef
  have hBdecpos : 0 < Bdec := by rw [hBdecdef]; positivity
  obtain ⟨Kdec, hKdec⟩ := eventually_const_pow_mul_exp_neg_div_log_le
    (A := 2 * A1) (B := Bdec) (δ := δ) (by positivity) hBdecpos hδ 9
  obtain ⟨K16, hK16⟩ := eventually_16C_log_le (C := C) hC
  refine ⟨max Kdec K16, ?_⟩
  intro k hk
  have hkdec : Kdec ≤ k := le_trans (le_max_left _ _) hk
  have hk16 : K16 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨hk4, h16⟩ := hK16 k hk16
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hkpow1 : (1 : ℝ) ≤ (k : ℝ) ^ 5 := by
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact one_le_pow₀ hk1R
  have hkn : 0 ≤ (k : ℝ) ^ 4 := by positivity
  -- pointwise coefficient/exponential estimate
  have hpoint : ∀ p ∈ MediumPrimes C k,
      (1 + (p : ℝ) * (Jval C k p : ℝ))
        * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20)
      ≤ A1 * (k : ℝ) ^ 5
        * Real.exp (- Bdec * (k : ℝ) / Real.log (k : ℝ)) := by
    intro p hpmed
    have hpmed' := hpmed
    unfold MediumPrimes at hpmed'
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hpmed'
    have hpz : p ≤ zval k := hpmed'.1.1
    have hpprime : p.Prime := hpmed'.1.2
    have hJlow : (k : ℝ) / (16 * C * Real.log (k : ℝ))
        ≤ (Jval C k p : ℝ) := Jval_ge_medium hC hk4 hpprime hpz h16
    have hJlow_nonneg : 0 ≤ (Jval C k p : ℝ) := by
      have hdenpos : 0 < 16 * C * Real.log (k : ℝ) := by positivity
      exact le_trans (by positivity : (0 : ℝ) ≤ (k : ℝ) / (16 * C * Real.log (k : ℝ))) hJlow
    have hJle : (Jval C k p : ℝ) ≤ (k : ℝ) / (2 * C * Real.log 2) :=
      Jval_le_medium hC hpprime.two_le
    have hpzR : (p : ℝ) ≤ (k : ℝ) ^ 4 := by
      have h := hpz
      unfold zval at h
      exact_mod_cast h
    have hppos : (0 : ℝ) ≤ (p : ℝ) := by positivity
    have hmul : (p : ℝ) * (Jval C k p : ℝ)
        ≤ (k : ℝ) ^ 4 * ((k : ℝ) / (2 * C * Real.log 2)) :=
      mul_le_mul hpzR hJle hJlow_nonneg (by positivity)
    have hmul' : (k : ℝ) ^ 4 * ((k : ℝ) / (2 * C * Real.log 2))
        = (k : ℝ) ^ 5 * B0 := by
      rw [hB0def]
      field_simp [hC.ne', hlog2_pos.ne']
    have hcoef : 1 + (p : ℝ) * (Jval C k p : ℝ) ≤ A1 * (k : ℝ) ^ 5 := by
      have h1 : (p : ℝ) * (Jval C k p : ℝ) ≤ (k : ℝ) ^ 5 * B0 :=
        le_trans hmul (le_of_eq hmul')
      have h2 : (k : ℝ) ^ 5 * B0 ≤ (k : ℝ) ^ 5 * B0 + ((k : ℝ) ^ 5 - 1) := by
        have : 0 ≤ (k : ℝ) ^ 5 - 1 := by linarith
        linarith
      have hsumle : 1 + (k : ℝ) ^ 5 * B0 ≤ A1 * (k : ℝ) ^ 5 := by
        rw [hA1def]
        nlinarith [hB0pos, hkpow1]
      linarith
    have hexp_arg : - (3 : ℝ) * (Jval C k p : ℝ) / 20
        ≤ - Bdec * (k : ℝ) / Real.log (k : ℝ) := by
      have hcoef20 : (3 : ℝ) / 20 * ((k : ℝ) / (16 * C * Real.log (k : ℝ)))
          ≤ (3 : ℝ) / 20 * (Jval C k p : ℝ) :=
        mul_le_mul_of_nonneg_left hJlow (by norm_num)
      have hleft_eq : (3 : ℝ) / 20 * ((k : ℝ) / (16 * C * Real.log (k : ℝ)))
          = Bdec * (k : ℝ) / Real.log (k : ℝ) := by
        rw [hBdecdef]
        field_simp [hC.ne', hlogk_pos.ne']
        ring
      rw [hleft_eq] at hcoef20
      have hcoef20' : Bdec * (k : ℝ) / Real.log (k : ℝ)
          ≤ 3 * (Jval C k p : ℝ) / 20 := by
        have hEq : (3 : ℝ) / 20 * (Jval C k p : ℝ)
            = 3 * (Jval C k p : ℝ) / 20 := by ring
        linarith
      have hneg := neg_le_neg hcoef20'
      convert hneg using 1 <;> ring
    have hexp_le : Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20)
        ≤ Real.exp (- Bdec * (k : ℝ) / Real.log (k : ℝ)) :=
      Real.exp_le_exp.mpr hexp_arg
    have hright_nonneg : 0 ≤ A1 * (k : ℝ) ^ 5 := by positivity
    have hexp_nn : 0 ≤ Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20) :=
      (Real.exp_pos _).le
    exact mul_le_mul hcoef hexp_le hexp_nn hright_nonneg
  -- sum over medium primes
  have hsum1 : (∑ p ∈ MediumPrimes C k,
        (1 + (p : ℝ) * (Jval C k p : ℝ))
          * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
      ≤ (MediumPrimes C k).card
        * (A1 * (k : ℝ) ^ 5
            * Real.exp (- Bdec * (k : ℝ) / Real.log (k : ℝ))) := by
    calc (∑ p ∈ MediumPrimes C k,
          (1 + (p : ℝ) * (Jval C k p : ℝ))
            * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
        ≤ ∑ _p ∈ MediumPrimes C k,
            (A1 * (k : ℝ) ^ 5
              * Real.exp (- Bdec * (k : ℝ) / Real.log (k : ℝ))) :=
          Finset.sum_le_sum hpoint
      _ = (MediumPrimes C k).card
            * (A1 * (k : ℝ) ^ 5
                * Real.exp (- Bdec * (k : ℝ) / Real.log (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((MediumPrimes C k).card : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
    have h1 : (MediumPrimes C k).card ≤ zval k + 1 := card_MediumPrimes_le C k
    have h2 : zval k + 1 ≤ 2 * k ^ 4 := by
      have hkpowpos : 0 < k ^ 4 := pow_pos (by omega : 0 < k) 4
      unfold zval
      omega
    have h3 : ((MediumPrimes C k).card : ℝ) ≤ ((2 * k ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast le_trans h1 h2
    simpa using h3
  have hfac_nonneg : 0 ≤ A1 * (k : ℝ) ^ 5
      * Real.exp (- Bdec * (k : ℝ) / Real.log (k : ℝ)) := by positivity
  have hsum2 : (∑ p ∈ MediumPrimes C k,
        (1 + (p : ℝ) * (Jval C k p : ℝ))
          * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
      ≤ (2 * (k : ℝ) ^ 4)
          * (A1 * (k : ℝ) ^ 5
              * Real.exp (- Bdec * (k : ℝ) / Real.log (k : ℝ))) :=
    le_trans hsum1 (mul_le_mul_of_nonneg_right hcard_le hfac_nonneg)
  have hfinal_eq : (2 * (k : ℝ) ^ 4)
        * (A1 * (k : ℝ) ^ 5
            * Real.exp (- Bdec * (k : ℝ) / Real.log (k : ℝ)))
      = (2 * A1) * (k : ℝ) ^ 9
            * Real.exp (- Bdec * (k : ℝ) / Real.log (k : ℝ)) := by
    ring
  have hdec := hKdec k hkdec
  calc (∑ p ∈ MediumPrimes C k,
        (1 + (p : ℝ) * (Jval C k p : ℝ))
          * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
      ≤ (2 * (k : ℝ) ^ 4)
          * (A1 * (k : ℝ) ^ 5
              * Real.exp (- Bdec * (k : ℝ) / Real.log (k : ℝ))) := hsum2
    _ = (2 * A1) * (k : ℝ) ^ 9
            * Real.exp (- Bdec * (k : ℝ) / Real.log (k : ℝ)) := hfinal_eq
    _ ≤ δ := hdec


/-- Elementary lower bound `log x ≥ 1 - 1/x`. -/
lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have hinvpos : 0 < 1 / x := by positivity
  have h := Real.log_le_sub_one_of_pos hinvpos
  have hlog : Real.log x = - Real.log (1 / x) := by
    rw [one_div, Real.log_inv]
    ring
  linarith

/-- **Term 2 vanishes relative to `x`**: `π(z)√x = o(x)`. -/
lemma eventually_medium_card_sqrt_le_x {C : ℝ} (hC : 0 < C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ((MediumPrimes C k).card : ℝ) * Real.sqrt (xval C k)
        ≤ δ * xval C k := by
  have hApos : 0 < 2 / δ := by positivity
  have hBpos : 0 < 1 / (2 * C) := by positivity
  obtain ⟨Kp, hKp⟩ := eventually_const_mul_pow_le_exp_linear
    (A := 2 / δ) (B := 1 / (2 * C)) hApos hBpos 4
  refine ⟨max Kp 4, ?_⟩
  intro k hk
  have hkK : Kp ≤ k := le_trans (le_max_left _ _) hk
  have hk4 : 4 ≤ k := le_trans (le_max_right _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hpow := hKp k hkK
  have hsqrt_eq : Real.sqrt (xval C k) = Real.exp ((1 / (2 * C)) * (k : ℝ)) := by
    rw [sqrt_xval_eq hC k]
    congr 1
    field_simp [hC.ne']
  have hsqrt_nonneg : 0 ≤ Real.sqrt (xval C k) := Real.sqrt_nonneg _
  have hsqrt_pos : 0 < Real.sqrt (xval C k) := by
    rw [hsqrt_eq]
    exact Real.exp_pos _
  have hx_nonneg : 0 ≤ xval C k := by
    unfold xval
    positivity
  have h1 : (2 / δ) * (k : ℝ) ^ 4 ≤ Real.sqrt (xval C k) := by
    rw [hsqrt_eq]
    exact hpow
  have h2 : 2 * (k : ℝ) ^ 4 ≤ δ * Real.sqrt (xval C k) := by
    have := mul_le_mul_of_nonneg_left h1 hδ.le
    field_simp [hδ.ne'] at this
    linarith
  have hcard_le : ((MediumPrimes C k).card : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
    have hc : (MediumPrimes C k).card ≤ zval k + 1 := card_MediumPrimes_le C k
    have hpowpos : 0 < k ^ 4 := pow_pos (by omega : 0 < k) 4
    have hz : zval k + 1 ≤ 2 * k ^ 4 := by
      unfold zval
      omega
    have hcR : ((MediumPrimes C k).card : ℝ) ≤ ((2 * k ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast le_trans hc hz
    simpa using hcR
  calc ((MediumPrimes C k).card : ℝ) * Real.sqrt (xval C k)
      ≤ (2 * (k : ℝ) ^ 4) * Real.sqrt (xval C k) :=
        mul_le_mul_of_nonneg_right hcard_le hsqrt_nonneg
    _ ≤ (δ * Real.sqrt (xval C k)) * Real.sqrt (xval C k) :=
        mul_le_mul_of_nonneg_right h2 hsqrt_nonneg
    _ = δ * (Real.sqrt (xval C k) * Real.sqrt (xval C k)) := by ring
    _ = δ * xval C k := by rw [Real.mul_self_sqrt hx_nonneg]

/-- **Term 3 coefficient vanishes**: after factoring out `|I|`, the large-prime
reciprocal sum is `o(1)`. -/
lemma eventually_term3_coeff_le {C : ℝ} (hC : 0 < C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      2 * (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
        / ((zval k : ℝ) * Real.log (zval k : ℝ))) ≤ δ := by
  set A0 : ℝ := 1 + 1 / C with hA0def
  have hA0pos : 0 < A0 := by rw [hA0def]; positivity
  set R : ℝ := max 4 ((2 * A0 / 3) / δ) with hRdef
  obtain ⟨K0, hK0⟩ := exists_nat_ge R
  refine ⟨K0, ?_⟩
  intro k hk
  have hkR : R ≤ (k : ℝ) := le_trans hK0 (by exact_mod_cast hk)
  have hk4R : (4 : ℝ) ≤ (k : ℝ) := le_trans (le_max_left _ _) hkR
  have hk4 : 4 ≤ k := by exact_mod_cast hk4R
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hRbound : (2 * A0 / 3) / δ ≤ (k : ℝ) := le_trans (le_max_right _ _) hkR
  have hlogk_ge : (3 : ℝ) / 4 ≤ Real.log (k : ℝ) := by
    have h1 := one_sub_inv_le_log hkpos
    have hinv_le : 1 / (k : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hk4R
    linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlogz_eq : Real.log (zval k : ℝ) = 4 * Real.log (k : ℝ) := by
    have hzr : (zval k : ℝ) = (k : ℝ) ^ 4 := by unfold zval; norm_num
    rw [hzr, Real.log_pow]
    norm_num
  have hlogz_pos : 0 < Real.log (zval k : ℝ) := by
    rw [hlogz_eq]; linarith
  have hzposR : 0 < (zval k : ℝ) := by
    unfold zval
    exact_mod_cast (pow_pos (by omega : 0 < k) 4)
  have hden_pos : 0 < (zval k : ℝ) * Real.log (zval k : ℝ) := by positivity
  have hlogx : Real.log (xval C k) = (k : ℝ) / C := by
    unfold xval
    rw [Real.log_exp]
  have hlog2x : Real.log (2 * xval C k)
      = Real.log 2 + (k : ℝ) / C := by
    have hxne : xval C k ≠ 0 := by unfold xval; positivity
    rw [Real.log_mul (by norm_num) hxne, hlogx]
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    exact this
  have hlog2x_le : Real.log (2 * xval C k) ≤ A0 * (k : ℝ) := by
    rw [hlog2x, hA0def]
    have hkCeq : (k : ℝ) / C = (1 / C) * (k : ℝ) := by field_simp
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [hkCeq]
    nlinarith
  have hnum_nonneg : 0 ≤ 2 * (k : ℝ) ^ 2 * Real.log (2 * xval C k) := by
    have hx_gt1 : 1 < xval C k := by
      unfold xval
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by positivity)
    have hxpos : 0 < xval C k := by linarith
    have hlog2x_pos : 0 < Real.log (2 * xval C k) :=
      Real.log_pos (by linarith)
    positivity
  have hnum_le : 2 * (k : ℝ) ^ 2 * Real.log (2 * xval C k)
      ≤ 2 * A0 * (k : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hlog2x_le (by positivity : 0 ≤ 2 * (k : ℝ) ^ 2)
    nlinarith
  have hzval_eq : (zval k : ℝ) = (k : ℝ) ^ 4 := by unfold zval; norm_num
  have hden_ge : 3 * (k : ℝ) ^ 4 ≤ (zval k : ℝ) * Real.log (zval k : ℝ) := by
    rw [hzval_eq, Real.log_pow]
    norm_num
    nlinarith [pow_pos hkpos 4]
  have hbigden_pos : 0 < 3 * (k : ℝ) ^ 4 := by positivity
  have hcross : (2 * (k : ℝ) ^ 2 * Real.log (2 * xval C k)) * (3 * (k : ℝ) ^ 4)
      ≤ (2 * A0 * (k : ℝ) ^ 3) * ((zval k : ℝ) * Real.log (zval k : ℝ)) := by
    have hstep1 := mul_le_mul_of_nonneg_right hnum_le hbigden_pos.le
    have hstep2 := mul_le_mul_of_nonneg_left hden_ge (by positivity : 0 ≤ 2 * A0 * (k : ℝ) ^ 3)
    nlinarith
  have hfrac : (2 * (k : ℝ) ^ 2 * Real.log (2 * xval C k))
        / ((zval k : ℝ) * Real.log (zval k : ℝ))
      ≤ (2 * A0 * (k : ℝ) ^ 3) / (3 * (k : ℝ) ^ 4) := by
    rw [div_le_div_iff₀ hden_pos hbigden_pos]
    exact hcross
  have hratio_eq : (2 * A0 * (k : ℝ) ^ 3) / (3 * (k : ℝ) ^ 4)
      = (2 * A0 / 3) / (k : ℝ) := by
    field_simp [hkpos.ne']
  have hratio_le : (2 * A0 / 3) / (k : ℝ) ≤ δ := by
    have hR' : 2 * A0 / 3 ≤ δ * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right hRbound hδ.le
      field_simp [hδ.ne'] at this
      linarith
    rw [div_le_iff₀ hkpos]
    linarith
  have hlhs_eq : 2 * (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
        / ((zval k : ℝ) * Real.log (zval k : ℝ)))
      = (2 * (k : ℝ) ^ 2 * Real.log (2 * xval C k))
        / ((zval k : ℝ) * Real.log (zval k : ℝ)) := by
    ring
  rw [hlhs_eq]
  exact le_trans hfrac (le_trans (le_of_eq hratio_eq) hratio_le)

/-- **Term 4 is `o(x)` and hence `o(|I|)`**: the large-prime multiplicity
coefficient decays exponentially relative to `x`. -/
lemma eventually_term4_coeff_le_x {C η : ℝ} (hC : 0 < C)
    (hη0 : 0 < η) (hηhi : η < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
          / Real.log (zval k : ℝ))
        ≤ δ * ((1 - 2 * η) / 4) * xval C k := by
  set cI : ℝ := (1 - 2 * η) / 4 with hcIdef
  have hcIpos : 0 < cI := by rw [hcIdef]; nlinarith
  set A0 : ℝ := 1 + 1 / C with hA0def
  have hA0pos : 0 < A0 := by rw [hA0def]; positivity
  set Ae : ℝ := (A0 / 3) / (δ * cI) with hAedef
  have hAepos : 0 < Ae := by rw [hAedef]; positivity
  obtain ⟨Kexp, hKexp⟩ := eventually_const_mul_pow_le_exp_linear
    (A := Ae) (B := 1 / C) hAepos (by positivity : 0 < 1 / C) 3
  refine ⟨max Kexp 4, ?_⟩
  intro k hk
  have hkK : Kexp ≤ k := le_trans (le_max_left _ _) hk
  have hk4 : 4 ≤ k := le_trans (le_max_right _ _) hk
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkp := hKexp k hkK
  have hxeq : xval C k = Real.exp ((1 / C) * (k : ℝ)) := by
    unfold xval; congr 1; ring
  have hAek_le : Ae * (k : ℝ) ^ 3 ≤ xval C k := by
    rw [hxeq]
    exact hkp
  have hlogk_ge : (3 : ℝ) / 4 ≤ Real.log (k : ℝ) := by
    have h1 := one_sub_inv_le_log hkpos
    have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hinv_le : 1 / (k : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hk4R
    linarith
  have hlogz_eq : Real.log (zval k : ℝ) = 4 * Real.log (k : ℝ) := by
    have hzr : (zval k : ℝ) = (k : ℝ) ^ 4 := by unfold zval; norm_num
    rw [hzr, Real.log_pow]
    norm_num
  have hlogz_ge : (3 : ℝ) ≤ Real.log (zval k : ℝ) := by
    rw [hlogz_eq]; linarith
  have hlogz_pos : 0 < Real.log (zval k : ℝ) := by linarith
  have hlog2x : Real.log (2 * xval C k)
      = Real.log 2 + (k : ℝ) / C := by
    have hxne : xval C k ≠ 0 := by unfold xval; positivity
    have hlogx : Real.log (xval C k) = (k : ℝ) / C := by
      unfold xval; rw [Real.log_exp]
    rw [Real.log_mul (by norm_num) hxne, hlogx]
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    exact this
  have hlog2x_le : Real.log (2 * xval C k) ≤ A0 * (k : ℝ) := by
    rw [hlog2x, hA0def]
    have hkCeq : (k : ℝ) / C = (1 / C) * (k : ℝ) := by field_simp
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [hkCeq]
    nlinarith
  have hquot_le : ((k : ℝ) * Real.log (2 * xval C k)
        / Real.log (zval k : ℝ)) ≤ (A0 / 3) * (k : ℝ) ^ 2 := by
    rw [div_le_iff₀ hlogz_pos]
    calc (k : ℝ) * Real.log (2 * xval C k)
        ≤ (k : ℝ) * (A0 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog2x_le hkpos.le
      _ = A0 * (k : ℝ) ^ 2 := by ring
      _ ≤ (A0 / 3) * (k : ℝ) ^ 2 * 3 := by nlinarith
      _ ≤ (A0 / 3) * (k : ℝ) ^ 2 * Real.log (zval k : ℝ) := by
          exact mul_le_mul_of_nonneg_left hlogz_ge (by positivity)
  have hcoeff_le : (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
        / Real.log (zval k : ℝ))
      ≤ (A0 / 3) * (k : ℝ) ^ 3 := by
    calc (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
          / Real.log (zval k : ℝ))
        ≤ (k : ℝ) * ((A0 / 3) * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hquot_le hkpos.le
      _ = (A0 / 3) * (k : ℝ) ^ 3 := by ring
  have htarget : (A0 / 3) * (k : ℝ) ^ 3 ≤ δ * cI * xval C k := by
    have h1 : δ * cI * (Ae * (k : ℝ) ^ 3) ≤ δ * cI * xval C k :=
      mul_le_mul_of_nonneg_left hAek_le (by positivity)
    have hAe_eq : δ * cI * Ae = A0 / 3 := by
      rw [hAedef]
      field_simp [hδ.ne', hcIpos.ne']
    calc (A0 / 3) * (k : ℝ) ^ 3
        = (δ * cI * Ae) * (k : ℝ) ^ 3 := by rw [hAe_eq]
      _ = δ * cI * (Ae * (k : ℝ) ^ 3) := by ring
      _ ≤ δ * cI * xval C k := h1
  exact le_trans hcoeff_le htarget



/-- **Existence of a non-bad central `a`**: for all sufficiently large `k` and
every good `N`, the four terms of Proposition 16 leave a non-bad `a` in the
central interval. -/
lemma eventually_exists_nonbad_a {C η : ℝ} (hC : 0 < C)
    (hη0 : 0 < η) (hηhi : η < 1 / 2) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ N : ℕ,
      Nat.floor (xval C k) ≤ N → N < 2 * Nat.floor (xval C k) →
      GoodThresholds C k → GoodN C k N →
      ∃ a : ℕ, a ∈ goodInterval η N ∧
        ¬ ∃ p : ℕ, p.Prime ∧ BadFor p N k a := by
  set cI : ℝ := (1 - 2 * η) / 4 with hcIdef
  have hcIpos : 0 < cI := by rw [hcIdef]; nlinarith
  obtain ⟨Kpow, hKpow⟩ := eventually_const_mul_pow_le_exp_linear
    (A := 2) (B := 1 / C) (by norm_num) (by positivity) 1
  obtain ⟨Kx, hKx⟩ := eventually_xval_ge (C := C) hC (max 4 (8 / (1 - 2 * η)))
  obtain ⟨K1, hK1⟩ := eventually_sum_medium_phi_le (C := C) hC (δ := 1 / 8) (by norm_num)
  obtain ⟨K2, hK2⟩ := eventually_medium_card_sqrt_le_x (C := C) hC
    (δ := cI / 8) (by positivity)
  obtain ⟨K3, hK3⟩ := eventually_term3_coeff_le (C := C) hC (δ := 1 / 8) (by norm_num)
  obtain ⟨K4, hK4⟩ := eventually_term4_coeff_le_x (C := C) (η := η) hC hη0 hηhi
    (δ := 1 / 8) (by norm_num)
  refine ⟨max (max (max Kpow Kx) K1) (max K2 (max K3 K4)), ?_⟩
  intro k hk N hNlow hNlt hT hgood
  have hkpow : Kpow ≤ k := le_trans (by omega) hk
  have hkx : Kx ≤ k := le_trans (by omega) hk
  have hk1 : K1 ≤ k := le_trans (by omega) hk
  have hk2 : K2 ≤ k := le_trans (by omega) hk
  have hk3 : K3 ≤ k := le_trans (by omega) hk
  have hk4 : K4 ≤ k := le_trans (by omega) hk
  have hTkeep : GoodThresholds C k := hT
  obtain ⟨hkT4, hlogM, hx2, h16M, hY11, hkY3, hY2, hpoly1, hpoly2, hsumW⟩ := hTkeep
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hxpos : 0 < xval C k := by unfold xval; positivity
  have hIcard_nonneg : 0 ≤ ((goodInterval η N).card : ℝ) := by positivity
  -- `k ≤ N`
  have hx_k : 2 * (k : ℝ) ≤ xval C k := by
    have hp := hKpow k hkpow
    simp only [pow_one] at hp
    unfold xval
    rw [show (k : ℝ) / C = (1 / C) * (k : ℝ) by field_simp]
    exact hp
  have hfl_half : xval C k / 2 ≤ (Nat.floor (xval C k) : ℝ) :=
    floor_half_le_of_two_le (xval C k) hx2
  have hfl_ge : (k : ℝ) ≤ (Nat.floor (xval C k) : ℝ) := by linarith
  have hfl_ge_nat : k ≤ Nat.floor (xval C k) := by exact_mod_cast hfl_ge
  have hkN : k ≤ N := le_trans hfl_ge_nat hNlow
  have hNle : (N : ℝ) ≤ 2 * xval C k := by
    have hfl_le : (Nat.floor (xval C k) : ℝ) ≤ xval C k :=
      Nat.floor_le hxpos.le
    have hNltR : (N : ℝ) < 2 * (Nat.floor (xval C k) : ℝ) := by exact_mod_cast hNlt
    linarith
  -- `x` meets the elementary lower bounds
  have hxR : max 4 (8 / (1 - 2 * η)) ≤ xval C k := hKx k hkx
  have hx4 : 4 ≤ xval C k := le_trans (le_max_left _ _) hxR
  have hxbig : 8 ≤ (1 - 2 * η) * xval C k := by
    have h8 : 8 / (1 - 2 * η) ≤ xval C k := le_trans (le_max_right _ _) hxR
    have hpos : 0 < 1 - 2 * η := by nlinarith
    have := (div_le_iff₀ hpos).mp h8
    linarith
  -- lower bound on `|I|` and positivity
  have hIge : cI * xval C k ≤ ((goodInterval η N).card : ℝ) :=
    goodInterval_card_ge_quarter_x (C := C) (η := η) (k := k) (N := N)
      hη0 hηhi hx2 hNlow hxbig
  have hIpos : 0 < ((goodInterval η N).card : ℝ) := by
    have : 0 < cI * xval C k := mul_pos hcIpos hxpos
    linarith
  -- four-term estimate
  set I := goodInterval η N with hIdef
  have hBad := bad_card_le_four_terms (C := C) (η := η) (k := k) (N := N)
    hC hη0 hηhi hT hgood hkN hNle
  -- Term 1
  have hT1 : (∑ p ∈ MediumPrimes C k,
        (1 + (p : ℝ) * (Jval C k p : ℝ))
          * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
      ≤ 1 / 8 := hK1 k hk1
  have hterm1 : (∑ p ∈ MediumPrimes C k,
        (1 + (p : ℝ) * (Jval C k p : ℝ))
          * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
        * ((I).card : ℝ) ≤ (1 / 8) * ((I).card : ℝ) :=
    mul_le_mul_of_nonneg_right hT1 hIcard_nonneg
  -- Term 2
  have hT2 : ((MediumPrimes C k).card : ℝ) * Real.sqrt (xval C k)
      ≤ (cI / 8) * xval C k := hK2 k hk2
  have hterm2 : ((MediumPrimes C k).card : ℝ) * Real.sqrt (xval C k)
      ≤ (1 / 8) * ((I).card : ℝ) := by
    have hcI8 : (cI / 8) * xval C k = (1 / 8) * (cI * xval C k) := by ring
    nlinarith
  -- Term 3
  have hT3 : 2 * (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
        / ((zval k : ℝ) * Real.log (zval k : ℝ))) ≤ 1 / 8 := hK3 k hk3
  have hterm3 : 2 * (k : ℝ) * ((I).card : ℝ)
        * ((k : ℝ) * Real.log (2 * xval C k)
            / ((zval k : ℝ) * Real.log (zval k)))
      ≤ (1 / 8) * ((I).card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hT3 hIcard_nonneg
    nlinarith
  -- Term 4
  have hT4 : (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
        / Real.log (zval k : ℝ)) ≤ (1 / 8) * cI * xval C k := by
    have h := hK4 k hk4
    have hrew : (1 / 8 : ℝ) * ((1 - 2 * η) / 4) * xval C k
        = (1 / 8) * cI * xval C k := by rw [hcIdef]
    linarith
  have hterm4 : (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
        / Real.log (zval k : ℝ)) ≤ (1 / 8) * ((I).card : ℝ) := by
    nlinarith
  -- Sum of the four pieces is at most half of `|I|`
  have hsum_le : (∑ p ∈ MediumPrimes C k,
            (1 + (p : ℝ) * (Jval C k p : ℝ))
              * Real.exp (-(3 : ℝ) * (Jval C k p : ℝ) / 20))
          * ((I).card : ℝ)
        + ((MediumPrimes C k).card : ℝ) * Real.sqrt (xval C k)
        + 2 * (k : ℝ) * ((I).card : ℝ)
          * ((k : ℝ) * Real.log (2 * xval C k)
              / ((zval k : ℝ) * Real.log (zval k)))
        + (k : ℝ) * ((k : ℝ) * Real.log (2 * xval C k)
              / Real.log (zval k))
      ≤ (1 / 2) * ((I).card : ℝ) := by
    linarith [hterm1, hterm2, hterm3, hterm4]
  have hbad_real_lt : ((I.filter
        (fun a => ∃ p : ℕ, p.Prime ∧ BadFor p N k a)).card : ℝ)
      < ((I).card : ℝ) := by
    linarith [hBad, hsum_le, hIpos]
  have hbad_nat_lt : (I.filter
        (fun a => ∃ p : ℕ, p.Prime ∧ BadFor p N k a)).card < I.card := by
    exact_mod_cast hbad_real_lt
  by_contra hcontra
  push_neg at hcontra
  have hsub : I ⊆ I.filter (fun a => ∃ p : ℕ, p.Prime ∧ BadFor p N k a) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨ha, hcontra a ha⟩
  have hcardle : I.card ≤ (I.filter
      (fun a => ∃ p : ℕ, p.Prime ∧ BadFor p N k a)).card :=
    Finset.card_le_card hsub
  omega

end Erdos728
