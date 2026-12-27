import Erdos728SmallPrime.Reduction
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Valuations: Kummer, residue exceedance, digit exceedance, small-prime annihilation

This module develops the `p`-adic valuation part of the small-prime route
using only Mathlib's `multiplicity` and Kummer's theorem
(`Nat.Prime.multiplicity_choose`, the renamed `padicValNat_choose`).

Paper correspondence:

* `multiplicity_choose_eq_residueExceedCount` -- Lemma 3 of the small-prime
  paper: `ν_p (N choose r) = #{j ≥ 1 : r mod p^j > N mod p^j}` (for `j` up to any
  bound `J` with `p^J > N`).  The proof rewrites Kummer's carry count
  `p^j ≤ r % p^j + (N - r) % p^j` into the residue-exceedance condition
  `N % p^j < r % p^j`.
* `digitExceedCount_le_multiplicity_choose` -- Corollary 4: the valuation is at
  least the number of base-`p` digit positions at which `r` exceeds `N`.
* `multiplicity_choose_eq_zero_of_pow_dvd_add_one` -- Lemma 11: if
  `p^λ ∣ N + 1` and `p^λ > k` then `ν_p (N choose k) = 0` (small-prime
  annihilation).
-/

namespace Erdos728

/-- Residue-exceedance count: the number of `j ∈ {1, ..., J}` such that the
residue of `N` mod `p^j` is smaller than the residue of `r` mod `p^j`. -/
def residueExceedCount (p N r J : ℕ) : ℕ :=
  ((Finset.Ico 1 (J + 1)).filter fun j => N % p ^ j < r % p ^ j).card

/-- Digit-exceedance count: the number of digit positions `i < J` at which the
`i`-th base-`p` digit of `r` is strictly larger than the `i`-th base-`p` digit
of `N`. -/
def digitExceedCount (p N r J : ℕ) : ℕ :=
  ((Finset.range J).filter fun i => (N / p ^ i) % p < (r / p ^ i) % p).card

/-- Splitting off the `i`-th base-`b` digit: the `(i+1)`-st residue of `a` in
base `b` equals the `i`-th residue plus `b^i` times the `i`-th digit of `a`. -/
theorem mod_pow_succ_eq (b a i : ℕ) (hb : 0 < b) :
    a % b ^ (i + 1) = a % b ^ i + b ^ i * ((a / b ^ i) % b) := by
  set q := b ^ i with hqdef
  set d := (a / q) % b with hddef
  set r := a % q with hrdef
  have hq : 0 < q := pow_pos hb i
  have hd : d < b := Nat.mod_lt _ hb
  have hr : r < q := Nat.mod_lt _ hq
  have h1 : q * (a / q) + r = a := by
    rw [hrdef, hqdef, Nat.div_add_mod]
  have h2 : b * (a / q / b) + d = a / q := by
    rw [hddef, Nat.div_add_mod]
  have hdecomp : a = b ^ (i + 1) * (a / q / b) + (q * d + r) := by
    calc a = q * (a / q) + r := h1.symm
      _ = q * (b * (a / q / b) + d) + r := by rw [h2]
      _ = b ^ (i + 1) * (a / q / b) + (q * d + r) := by
        rw [pow_succ, hqdef]; ring
  have hbound : q * d + r < b ^ (i + 1) := by
    have hstep : q * d + r < q * d + q := by omega
    have hle : q * d + q = q * (d + 1) := by ring
    have hd1 : d + 1 ≤ b := hd
    calc q * d + r < q * d + q := hstep
      _ = q * (d + 1) := hle
      _ ≤ q * b := Nat.mul_le_mul_left q hd1
      _ = b ^ (i + 1) := by rw [hqdef, pow_succ]
  calc a % b ^ (i + 1)
      = (b ^ (i + 1) * (a / q / b) + (q * d + r)) % b ^ (i + 1) := by conv_lhs => rw [hdecomp]
    _ = (q * d + r) % b ^ (i + 1) := Nat.mul_add_mod _ _ _
    _ = q * d + r := Nat.mod_eq_of_lt hbound
    _ = a % b ^ i + b ^ i * ((a / b ^ i) % b) := by
      rw [hqdef, hddef, hrdef, ← hqdef]; ring

/-- A carry across the `j`-th base-`p` digit position, in Kummer's form
`p^j ≤ r % p^j + (N - r) % p^j`, is the same as the residue-exceedance
condition `N % p^j < r % p^j`. -/
theorem pow_le_add_mod_iff (p N r j : ℕ) (hp : 0 < p) (hr : r ≤ N) :
    p ^ j ≤ r % p ^ j + (N - r) % p ^ j ↔ N % p ^ j < r % p ^ j := by
  set q := p ^ j with hqdef
  set A := r % q with hAdef
  set B := (N - r) % q with hBdef
  have hq : 0 < q := pow_pos hp j
  have hA : A < q := Nat.mod_lt _ hq
  have hB : B < q := Nat.mod_lt _ hq
  have hNr : r + (N - r) = N := Nat.add_sub_of_le hr
  have hmod : N % q = (A + B) % q := by
    conv_lhs => rw [← hNr]
    rw [Nat.add_mod, ← hAdef, ← hBdef]
  rw [hmod]
  by_cases hAB : q ≤ A + B
  · have hlt : A + B < 2 * q := by omega
    have h1 : (A + B) % q = A + B - q := by
      have := Nat.mod_eq_sub_mod hAB
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    omega
  · have h1 : (A + B) % q = A + B := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    omega

/-- **Lemma 3 of the small-prime paper** (residue form): for `r ≤ N < p^J`,
`ν_p (N choose r) = #{j ∈ {1, ..., J} : N % p^j < r % p^j}`. -/
theorem multiplicity_choose_eq_residueExceedCount {p N r J : ℕ} [hp : Fact p.Prime]
    (hr : r ≤ N) (hJ : N < p ^ J) :
    multiplicity p (N.choose r) = residueExceedCount p N r J := by
  have hlog : Nat.log p N < J + 1 :=
    Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero J) (by
      calc N < p ^ J := hJ
        _ ≤ p ^ (J + 1) := Nat.pow_le_pow_right hp.out.pos (Nat.le_succ J))
  rw [multiplicity_choose hr hlog, residueExceedCount]
  congr 1
  ext j
  simp only [Finset.mem_filter]
  constructor
  · intro h
    exact ⟨h.1, (pow_le_add_mod_iff p N r j hp.out.pos hr).mp h.2⟩
  · intro h
    exact ⟨h.1, (pow_le_add_mod_iff p N r j hp.out.pos hr).mpr h.2⟩

/-- If the `i`-th base-`p` digit of `r` is (strictly) larger than that of `N`,
then the residues mod `p^(i+1)` satisfy `N % p^(i+1) < r % p^(i+1)`. -/
theorem residue_exceed_of_digit_exceed {p N r i : ℕ} (hp : 0 < p)
    (h : (N / p ^ i) % p < (r / p ^ i) % p) :
    N % p ^ (i + 1) < r % p ^ (i + 1) := by
  rw [mod_pow_succ_eq p N i hp, mod_pow_succ_eq p r i hp]
  have hq : 0 < p ^ i := pow_pos hp i
  have hNr : N % p ^ i < p ^ i := Nat.mod_lt _ hq
  have hrr : r % p ^ i < p ^ i := Nat.mod_lt _ hq
  have hmul : p ^ i * ((N / p ^ i) % p) + p ^ i ≤ p ^ i * ((r / p ^ i) % p) := by
    have h1 : (N / p ^ i) % p + 1 ≤ (r / p ^ i) % p := h
    calc p ^ i * ((N / p ^ i) % p) + p ^ i = p ^ i * ((N / p ^ i) % p + 1) := by ring
      _ ≤ p ^ i * ((r / p ^ i) % p) := Nat.mul_le_mul_left _ h1
  calc N % p ^ i + p ^ i * ((N / p ^ i) % p)
      < p ^ i + p ^ i * ((N / p ^ i) % p) := Nat.add_lt_add_right hNr _
    _ = p ^ i * ((N / p ^ i) % p) + p ^ i := by ring
    _ ≤ p ^ i * ((r / p ^ i) % p) := hmul
    _ ≤ r % p ^ i + p ^ i * ((r / p ^ i) % p) := Nat.le_add_left _ _

/-- **Corollary 4 of the small-prime paper**: the `p`-adic valuation of
`N choose r` is at least the number of base-`p` digit positions at which `r`
exceeds `N`. -/
theorem digitExceedCount_le_multiplicity_choose {p N r J : ℕ} [hp : Fact p.Prime]
    (hr : r ≤ N) (hJ : N < p ^ J) :
    digitExceedCount p N r J ≤ multiplicity p (N.choose r) := by
  rw [multiplicity_choose_eq_residueExceedCount hr hJ]
  unfold digitExceedCount residueExceedCount
  set S := (Finset.range J).filter fun i => (N / p ^ i) % p < (r / p ^ i) % p
  have hcard : S.card = (S.image (· + 1)).card := (Finset.card_image_of_injective _ (fun x y h => by omega)).symm
  rw [hcard]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  simp only [S, Finset.mem_filter, Finset.mem_range] at hi
  rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨by omega, by omega⟩, residue_exceed_of_digit_exceed hp.out.pos hi.2⟩

/-- **Lemma 11 of the small-prime paper** (small-prime annihilation): if
`p^λ ∣ N + 1` with `λ ≥ 1` and `p^λ > k`, then `ν_p (N choose k) = 0`. -/
theorem multiplicity_choose_eq_zero_of_pow_dvd_add_one {p N k lam : ℕ} [hp : Fact p.Prime]
    (hlam : 1 ≤ lam) (hdvd : p ^ lam ∣ N + 1) (hk : k < p ^ lam) :
    multiplicity p (N.choose k) = 0 := by
  have hp1 : 1 < p := hp.out.one_lt
  -- Step 1: for every `j ≥ 1`, `k % p^j ≤ N % p^j`.
  have hmono : ∀ j : ℕ, 1 ≤ j → k % p ^ j ≤ N % p ^ j := by
    intro j hj
    by_cases hjlam : j ≤ lam
    · -- `j ≤ lam`: `p^j ∣ N + 1`, hence `N % p^j = p^j - 1`
      have hjdvd : p ^ j ∣ N + 1 := dvd_trans (pow_dvd_pow p hjlam) hdvd
      have hjpos : 0 < p ^ j := pow_pos hp.out.pos j
      have hres : N % p ^ j = p ^ j - 1 := by
        obtain ⟨s, hs⟩ := hjdvd
        have hs1 : 1 ≤ s := by
          by_contra h0
          have h0' : s = 0 := by omega
          rw [h0', mul_zero] at hs
          omega
        have hNeq : N = p ^ j * (s - 1) + (p ^ j - 1) := by
          have hstep : p ^ j * s = p ^ j * (s - 1) + p ^ j := by
            rw [← Nat.mul_succ, show (s - 1).succ = s from Nat.sub_add_cancel hs1]
          omega
        have hlt : p ^ j - 1 < p ^ j := by omega
        rw [hNeq, Nat.mul_comm (p ^ j) (s - 1), Nat.mul_add_mod_of_lt hlt]
      have hkmod : k % p ^ j < p ^ j := Nat.mod_lt _ hjpos
      omega
    · -- `j > lam`: `N + 1 = p^lam * t`, and `p^j = p^lam * p^(j - lam)`
      have hjlam' : lam < j := by omega
      have hle : p ^ lam ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos (by omega : lam ≤ j)
      have hklt : k < p ^ j := lt_of_lt_of_le hk hle
      rw [Nat.mod_eq_of_lt hklt]
      obtain ⟨t, ht⟩ := hdvd
      set mu := j - lam with hmu
      have hj_eq : j = lam + mu := by omega
      have hpj_eq : p ^ j = p ^ lam * p ^ mu := by rw [hj_eq, pow_add]
      have hp_mu_pos : 0 < p ^ mu := pow_pos hp.out.pos mu
      obtain ⟨u, v, hvlt, htuv⟩ :
          ∃ u v, v < p ^ mu ∧ t = p ^ mu * u + v :=
        ⟨t / p ^ mu, t % p ^ mu, Nat.mod_lt _ hp_mu_pos,
          (Nat.div_add_mod t (p ^ mu)).symm⟩
      have hN1 : N + 1 = p ^ j * u + p ^ lam * v := by
        calc N + 1 = p ^ lam * t := ht
          _ = p ^ lam * (p ^ mu * u + v) := by rw [htuv]
          _ = p ^ lam * p ^ mu * u + p ^ lam * v := by ring
          _ = p ^ j * u + p ^ lam * v := by rw [← hpj_eq]
      rcases Nat.eq_zero_or_pos v with hv0 | hvpos
      · -- `v = 0`
        rw [hv0, mul_zero, add_zero] at hN1
        have hu1 : 1 ≤ u := by
          by_contra h0
          have hu0 : u = 0 := by omega
          rw [hu0, mul_zero] at hN1
          omega
        have hN : N = p ^ j * (u - 1) + (p ^ j - 1) := by
          have hstep : p ^ j * u = p ^ j * (u - 1) + p ^ j := by
            rw [← Nat.mul_succ, show (u - 1).succ = u from Nat.sub_add_cancel hu1]
          omega
        have hposj : 0 < p ^ j := pow_pos hp.out.pos j
        have hlt : p ^ j - 1 < p ^ j := by omega
        have hres : N % p ^ j = p ^ j - 1 := by
          rw [hN, Nat.mul_comm (p ^ j) (u - 1), Nat.mul_add_mod_of_lt hlt]
        omega
      · -- `v ≥ 1`
        have hXv_lt : p ^ lam * v < p ^ j := by
          rw [hpj_eq]
          exact Nat.mul_lt_mul_of_pos_left hvlt (pow_pos hp.out.pos lam)
        have hXv_pos : 0 < p ^ lam * v := Nat.mul_pos (pow_pos hp.out.pos lam) hvpos
        have hN : N = p ^ j * u + (p ^ lam * v - 1) := by omega
        have hlt : p ^ lam * v - 1 < p ^ j := by omega
        have hres : N % p ^ j = p ^ lam * v - 1 := by
          rw [hN, Nat.mul_comm (p ^ j) u, Nat.mul_add_mod_of_lt hlt]
        have h1 : p ^ lam ≤ p ^ lam * v := Nat.le_mul_of_pos_right _ hvpos
        omega
  -- Step 2: apply Kummer's theorem at `J = log_p N + 1`
  by_cases hkN : k ≤ N
  · have hJlt : N < p ^ (Nat.log p N + 1) := by
      simpa using Nat.lt_pow_succ_log_self hp1 N
    rw [multiplicity_choose_eq_residueExceedCount hkN hJlt, residueExceedCount]
    have hempty : ((Finset.Ico 1 (Nat.log p N + 1 + 1)).filter
        fun j => N % p ^ j < k % p ^ j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      have hle := hmono j hj.1.1
      omega
    rw [hempty, Finset.card_empty]
  · have hzero : N.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, multiplicity_zero_right]


/-- Corollary 4 without an a priori bound `N < p^J`: the first `J` base-`p`
digit positions alone already force at least that many carries (choose a larger
digit window `L ≥ J` with `N < p^L`). -/
theorem digitExceedCount_le_multiplicity_choose' {p N r J : ℕ} [hp : Fact p.Prime]
    (hr : r ≤ N) :
    digitExceedCount p N r J ≤ multiplicity p (N.choose r) := by
  classical
  set L := max J (Nat.log p N + 1) with hL
  have hJL : J ≤ L := le_max_left _ _
  have hNlt : N < p ^ L := by
    have hlt : N < p ^ (Nat.log p N + 1) := by
      simpa using Nat.lt_pow_succ_log_self hp.out.one_lt N
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right hp.out.pos (le_max_right _ _))
  have hmono : digitExceedCount p N r J ≤ digitExceedCount p N r L := by
    unfold digitExceedCount
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨lt_of_lt_of_le hi.1 hJL, hi.2⟩
  exact hmono.trans (digitExceedCount_le_multiplicity_choose hr hNlt)

end Erdos728
