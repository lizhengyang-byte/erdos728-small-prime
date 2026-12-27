import Erdos728SmallPrime.Valuation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Base-`p` digit counting lemmas (Lemmas 7 and 8)

The paper counts base-`p` digit strings by elementary product formulas.
These lemmas are used to control the medium primes in the small-prime route.
We use the low-weight threshold `3J/20` instead of the paper's `J/8`; this
makes the numerical constant in Lemma 8 rational (`19/20`).
-/

namespace Erdos728

open Finset

/-- The `J` low base-`p` digits of `r`, viewed as a function `Fin J → Fin p`. -/
def digitsVec (p J r : ℕ) (hp : 0 < p) : Fin J → Fin p :=
  fun i => ⟨(r / p ^ (i : ℕ)) % p, Nat.mod_lt _ hp⟩

/-- `digitsVec` is injective on `{0, ..., p^J - 1}`. -/
lemma digitsVec_inj (p : ℕ) (hp : 0 < p) :
    ∀ (J : ℕ) {r s : ℕ}, r < p ^ J → s < p ^ J →
      digitsVec p J r hp = digitsVec p J s hp → r = s := by
  intro J
  induction J with
  | zero =>
      intro r s hr hs _
      simp [pow_zero] at hr hs
      omega
  | succ J ih =>
      intro r s hr hs h
      have h0 : r % p = s % p := by
        have := congrFun h 0
        simpa [digitsVec] using this
      have hrq : r / p < p ^ J := by
        rw [Nat.div_lt_iff_lt_mul hp]
        have hp2 : p * p ^ J = p ^ (J + 1) := by rw [pow_succ']
        linarith [hr, show p * p ^ J = p ^ (J + 1) by rw [pow_succ']]
      have hsq : s / p < p ^ J := by
        rw [Nat.div_lt_iff_lt_mul hp]
        linarith [hs, show p * p ^ J = p ^ (J + 1) by rw [pow_succ']]
      have hdig : digitsVec p J (r / p) hp = digitsVec p J (s / p) hp := by
        funext i
        apply Fin.ext
        have hi := congrFun h ⟨(i : ℕ) + 1, Nat.succ_lt_succ i.isLt⟩
        have hi' : r / p ^ ((i : ℕ) + 1) % p = s / p ^ ((i : ℕ) + 1) % p := by
          exact congrArg Fin.val hi
        simp only [digitsVec, Fin.val_mk] at hi' ⊢
        have h1 : r / p / p ^ (i : ℕ) = r / p ^ ((i : ℕ) + 1) := by
          rw [Nat.div_div_eq_div_mul, show p * p ^ (i : ℕ) = p ^ ((i : ℕ) + 1) by rw [pow_succ']]
        have h2 : s / p / p ^ (i : ℕ) = s / p ^ ((i : ℕ) + 1) := by
          rw [Nat.div_div_eq_div_mul, show p * p ^ (i : ℕ) = p ^ ((i : ℕ) + 1) by rw [pow_succ']]
        rw [h1, h2]
        exact hi'
      have hq : r / p = s / p := ih hrq hsq hdig
      calc r = p * (r / p) + r % p := (Nat.div_add_mod r p).symm
        _ = p * (s / p) + s % p := by rw [hq, h0]
        _ = s := Nat.div_add_mod s p

/-- `digitWeight p r J = ∑_{i<J} (p-1-r_i)/p`. -/
noncomputable def digitWeight (p J r : ℕ) : ℝ :=
  ∑ i : Fin J, (((p - 1 - (r / p ^ (i : ℕ)) % p : ℕ)) : ℝ) / (p : ℝ)

/-- The same weight for a digit vector. -/
noncomputable def vecWeight (p J : ℕ) (v : Fin J → Fin p) : ℝ :=
  ∑ i : Fin J, (((p - 1 - (v i).val : ℕ)) : ℝ) / (p : ℝ)

/-- Number of coordinates where `v` exceeds the corresponding digit of `N`. -/
def vecExceedCount (p N J : ℕ) (v : Fin J → Fin p) : ℕ :=
  (Finset.univ.filter fun i : Fin J => (N / p ^ (i : ℕ)) % p < (v i).val).card

lemma card_filter_univ_fin {J : ℕ} {P : ℕ → Prop} [DecidablePred P] :
    (Finset.univ.filter fun i : Fin J => P i.val).card
      = ((Finset.range J).filter P).card := by
  classical
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, hi⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact ⟨⟨n, hn.1⟩, by simp [hn.2], rfl⟩

lemma vecExceedCount_digitsVec (p N r J : ℕ) (hp : 0 < p) :
    vecExceedCount p N J (digitsVec p J r hp) = digitExceedCount p N r J := by
  unfold vecExceedCount digitExceedCount digitsVec
  exact card_filter_univ_fin (J := J)
    (P := fun i => (N / p ^ i) % p < (r / p ^ i) % p)


/-- Number of positions in the first `J` digits whose digit is at most `(p-1)/2`. -/
def lowDigitCount (p J : ℕ) (v : Fin J → Fin p) : ℕ :=
  (Finset.univ.filter fun i : Fin J => (v i).val < (p + 1) / 2).card

lemma card_fin_lt (p l : ℕ) (hl : l ≤ p) :
    ((Finset.univ : Finset (Fin p)).filter fun a : Fin p => a.val < l).card = l := by
  rw [card_filter_univ_fin (J := p) (P := fun n => n < l)]
  have h : (Finset.range p).filter (fun n => n < l) = Finset.range l := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

lemma sum_ite_half_lt (p l : ℕ) (hl : l ≤ p) :
    (∑ a : Fin p, if a.val < l then (1 / 2 : ℝ) else 1)
      = (l : ℝ) / 2 + ((p - l : ℕ) : ℝ) := by
  classical
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [card_fin_lt p l hl]
  have hnot : ((Finset.univ : Finset (Fin p)).filter fun a : Fin p => ¬ a.val < l).card
      = p - l := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin p))) (p := fun a : Fin p => a.val < l)
    rw [card_fin_lt p l hl, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [hnot, Nat.cast_sub hl]
  norm_num
  ring

/-- If a vector has weight `< 3J/20`, then it has at most `J/3` low digits. -/
lemma lowDigitCount_le_of_vecWeight_lt {p J : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (v : Fin J → Fin p) (hW : vecWeight p J v < (3 : ℝ) * (J : ℝ) / 20) :
    lowDigitCount p J v ≤ J / 3 := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set T := Finset.univ.filter (fun i : Fin J => (v i).val < (p + 1) / 2) with hT
  -- each low digit contributes at least `5/11` to the weight
  have hterm : ∀ i ∈ T, (5 : ℝ) / 11 ≤ (((p - 1 - (v i).val : ℕ)) : ℝ) / (p : ℝ) := by
    intro i hi
    rw [hT] at hi
    simp only [Finset.mem_filter] at hi
    have hval : (v i).val ≤ (p - 1) / 2 := by omega
    have hle : (v i).val ≤ p - 1 := by omega
    have hnum : (5 : ℝ) * (p : ℝ) ≤ 11 * ((p - 1 - (v i).val : ℕ) : ℝ) := by
      have hnat : 5 * p ≤ 11 * (p - 1 - (v i).val) := by omega
      exact_mod_cast hnat
    rw [div_le_div_iff₀ (by norm_num) hp_pos]
    nlinarith
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin J)), 0 ≤
      (((p - 1 - (v i).val : ℕ)) : ℝ) / (p : ℝ) := by
    intro i _
    apply div_nonneg
    · exact_mod_cast Nat.zero_le _
    · linarith
  have hsumT : (lowDigitCount p J v : ℝ) * ((5 : ℝ) / 11) ≤ vecWeight p J v := by
    have h1 : (lowDigitCount p J v : ℝ) * ((5 : ℝ) / 11)
        = ∑ i ∈ T, (5 : ℝ) / 11 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      unfold lowDigitCount
      rw [hT]
    rw [h1]
    calc ∑ i ∈ T, (5 : ℝ) / 11
        ≤ ∑ i ∈ T, (((p - 1 - (v i).val : ℕ)) : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin J)),
            (((p - 1 - (v i).val : ℕ)) : ℝ) / (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i _; simp
          · intro i _ _; exact hw_nonneg i (Finset.mem_univ i)
  have hSlt : (lowDigitCount p J v : ℝ) < (J : ℝ) / 3 := by
    have h1 : (lowDigitCount p J v : ℝ) * ((5 : ℝ) / 11) < (3 : ℝ) * (J : ℝ) / 20 :=
      lt_of_le_of_lt hsumT hW
    linarith
  have h3 : 3 * lowDigitCount p J v < J := by
    have : (3 * lowDigitCount p J v : ℝ) < (J : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
  omega

/-- Counting low-weight vectors: the number of digit vectors with at most `m` low
digits is at most `2^m (3p/4)^J`. -/
lemma card_lowDigitCount_le (p J m : ℕ) (hp : 0 < p) :
    (((Finset.univ : Finset (Fin J → Fin p)).filter
        fun v => lowDigitCount p J v ≤ m).card : ℝ)
      ≤ (2 : ℝ) ^ m * ((3 : ℝ) * (p : ℝ) / 4) ^ J := by
  classical
  set A := (Finset.univ : Finset (Fin J → Fin p)).filter
    (fun v => lowDigitCount p J v ≤ m) with hA
  set S := ∑ v : Fin J → Fin p, (1 / 2 : ℝ) ^ lowDigitCount p J v with hS
  have hlow_le : (A.card : ℝ) * (1 / 2 : ℝ) ^ m ≤ S := by
    have hstep1 : ∑ v ∈ A, (1 / 2 : ℝ) ^ m ≤
        ∑ v ∈ A, (1 / 2 : ℝ) ^ lowDigitCount p J v := by
      apply Finset.sum_le_sum
      intro v hv
      have hvA : v ∈ A := hv
      rw [hA] at hvA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvA
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hvA
    have hstep2 : ∑ v ∈ A, (1 / 2 : ℝ) ^ lowDigitCount p J v ≤
        ∑ v : Fin J → Fin p, (1 / 2 : ℝ) ^ lowDigitCount p J v := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro v hv; simp [hA, hv]
      · intro v _ _; exact pow_nonneg (by norm_num) _
    calc (A.card : ℝ) * (1 / 2 : ℝ) ^ m
        = ∑ v ∈ A, (1 / 2 : ℝ) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ A, (1 / 2 : ℝ) ^ lowDigitCount p J v := hstep1
      _ ≤ S := hstep2
  -- factorization of the weighted sum
  have hprod : S = ∏ i : Fin J, ∑ a : Fin p,
      (if a.val < (p + 1) / 2 then (1 / 2 : ℝ) else 1) := by
    rw [hS]
    have hfun : ∀ (v : Fin J → Fin p),
        (1 / 2 : ℝ) ^ lowDigitCount p J v
          = ∏ i : Fin J, (if (v i).val < (p + 1) / 2 then (1 / 2 : ℝ) else 1) := by
      intro v
      rw [Finset.prod_ite (s := (Finset.univ : Finset (Fin J)))
        (p := fun i : Fin J => (v i).val < (p + 1) / 2)
        (f := fun _ : Fin J => (1 / 2 : ℝ)) (g := fun _ : Fin J => (1 : ℝ))]
      rw [Finset.prod_const, Finset.prod_const]
      simp only [one_pow, mul_one]
      unfold lowDigitCount
      rfl
    simp_rw [hfun]
    symm
    exact Fintype.prod_sum (fun (i : Fin J) (a : Fin p) =>
      if a.val < (p + 1) / 2 then (1 / 2 : ℝ) else 1)
  have hinner : ∀ i : Fin J,
      (∑ a : Fin p, if a.val < (p + 1) / 2 then (1 / 2 : ℝ) else 1)
        ≤ (3 : ℝ) * (p : ℝ) / 4 := by
    intro _
    have hl : (p + 1) / 2 ≤ p := by omega
    rw [sum_ite_half_lt p ((p + 1) / 2) hl]
    have hge : (p : ℝ) / 2 ≤ (((p + 1) / 2 : ℕ) : ℝ) := by
      have hnat : p ≤ 2 * ((p + 1) / 2) := by omega
      have hreal : (p : ℝ) ≤ 2 * (((p + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rw [Nat.cast_sub hl]
    linarith
  have hSbound : S ≤ ((3 : ℝ) * (p : ℝ) / 4) ^ J := by
    rw [hprod]
    calc ∏ i : Fin J, ∑ a : Fin p,
          (if a.val < (p + 1) / 2 then (1 / 2 : ℝ) else 1)
        ≤ ∏ _i : Fin J, ((3 : ℝ) * (p : ℝ) / 4) :=
          Finset.prod_le_prod₀
            (fun i _ => by
              apply Finset.sum_nonneg
              intro a _
              split_ifs <;> norm_num)
            (fun i _ => hinner i)
      _ = ((3 : ℝ) * (p : ℝ) / 4) ^ J := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hhalf : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  have hcard : (A.card : ℝ) ≤ S * (2 : ℝ) ^ m := by
    have h1 : (A.card : ℝ) ≤ S / (1 / 2 : ℝ) ^ m := by
      rw [le_div_iff₀ hhalf]
      -- `(A.card) * (1/2)^m ≤ S`
      exact hlow_le
    calc (A.card : ℝ) ≤ S / (1 / 2 : ℝ) ^ m := h1
      _ = S * (2 : ℝ) ^ m := by
        rw [div_eq_mul_inv, ← inv_pow]
        norm_num
  calc (A.card : ℝ) ≤ S * (2 : ℝ) ^ m := hcard
    _ ≤ ((3 : ℝ) * (p : ℝ) / 4) ^ J * (2 : ℝ) ^ m := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
      exact mul_le_mul_of_nonneg_right hSbound this
    _ = (2 : ℝ) ^ m * ((3 : ℝ) * (p : ℝ) / 4) ^ J := by ring

/-- **Lemma 8 (low-weight count)**, with threshold `3J/20`:
the number of vectors with weight `< 3J/20` is at most `(19/20)^J p^J`. -/
lemma lowWeight_count_le {p J : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    (((Finset.univ : Finset (Fin J → Fin p)).filter
        fun v => vecWeight p J v < (3 : ℝ) * (J : ℝ) / 20).card : ℝ)
      ≤ ((19 : ℝ) / 20) ^ J * (p : ℝ) ^ J := by
  classical
  set A := (Finset.univ : Finset (Fin J → Fin p)).filter
    (fun v => vecWeight p J v < (3 : ℝ) * (J : ℝ) / 20) with hA
  set B := (Finset.univ : Finset (Fin J → Fin p)).filter
    (fun v => lowDigitCount p J v ≤ J / 3) with hB
  have hsub : A ⊆ B := by
    intro v hv
    rw [hA] at hv
    simp only [Finset.mem_filter] at hv
    rw [hB]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lowDigitCount_le_of_vecWeight_lt hp hp11 v hv.2
  have hcardAB : A.card ≤ B.card := Finset.card_le_card hsub
  have hAcast : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcardAB
  have hB := card_lowDigitCount_le p J (J / 3) hp.pos
  -- `2^(J/3) ≤ (19/15)^J`
  have hp2 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2pow : (2 : ℝ) ^ (J / 3) ≤ ((19 : ℝ) / 15) ^ J := by
    -- `(19/15)^3 ≥ 2`, so `2^(J/3) ≤ ((19/15)^3)^(J/3) ≤ (19/15)^J`
    have h3 : (2 : ℝ) ≤ ((19 : ℝ) / 15) ^ 3 := by norm_num
    have hdiv : J = 3 * (J / 3) + J % 3 := (Nat.div_add_mod J 3).symm
    have hpow1 : (2 : ℝ) ^ (J / 3) ≤ (((19 : ℝ) / 15) ^ 3) ^ (J / 3) :=
      pow_le_pow_left₀ (by norm_num) h3 _
    calc (2 : ℝ) ^ (J / 3) ≤ (((19 : ℝ) / 15) ^ 3) ^ (J / 3) := hpow1
      _ = ((19 : ℝ) / 15) ^ (3 * (J / 3)) := by rw [pow_mul]
      _ ≤ ((19 : ℝ) / 15) ^ J := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
  calc (A.card : ℝ) ≤ (B.card : ℝ) := hAcast
    _ ≤ (2 : ℝ) ^ (J / 3) * ((3 : ℝ) * (p : ℝ) / 4) ^ J := hB
    _ ≤ ((19 : ℝ) / 15) ^ J * ((3 : ℝ) * (p : ℝ) / 4) ^ J := by
        apply mul_le_mul_of_nonneg_right h2pow (by positivity)
    _ = (((19 : ℝ) / 15) * ((3 : ℝ) * (p : ℝ) / 4)) ^ J := by rw [← mul_pow]
    _ = ((19 : ℝ) / 20) ^ J * (p : ℝ) ^ J := by
        have : ((19 : ℝ) / 15) * ((3 : ℝ) * (p : ℝ) / 4) = ((19 : ℝ) / 20) * (p : ℝ) := by ring
        rw [this, mul_pow]


/-! ### Counting vectors with at most one digit exceedance (Lemma 7) -/

/-- Number of coordinates where `v` strictly exceeds the digit vector `n`. -/
def vecExceedCountD (p J : ℕ) (n : Fin J → Fin p) (v : Fin J → Fin p) : ℕ :=
  (Finset.univ.filter fun i : Fin J => (n i).val < (v i).val).card

lemma card_fin_le (p d : ℕ) (hd : d < p) :
    ((Finset.univ : Finset (Fin p)).filter fun a : Fin p => a.val ≤ d).card = d + 1 := by
  rw [card_filter_univ_fin (J := p) (P := fun n => n ≤ d)]
  have h : (Finset.range p).filter (fun n => n ≤ d) = Finset.range (d + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

lemma card_fin_gt (p d : ℕ) (hd : d < p) :
    ((Finset.univ : Finset (Fin p)).filter fun a : Fin p => d < a.val).card
      = p - 1 - d := by
  have hnot : ((Finset.univ : Finset (Fin p)).filter fun a : Fin p => ¬ a.val ≤ d).card
      = p - (d + 1) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin p))) (p := fun a : Fin p => a.val ≤ d)
    rw [card_fin_le p d hd, Finset.card_univ, Fintype.card_fin] at h
    omega
  have heq : ((Finset.univ : Finset (Fin p)).filter fun a : Fin p => d < a.val)
      = ((Finset.univ : Finset (Fin p)).filter fun a : Fin p => ¬ a.val ≤ d) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [heq, hnot]
  omega

lemma prod_le_digit_cards (p J : ℕ) (n : Fin J → Fin p) :
    (∏ i : Fin J, ((Finset.univ : Finset (Fin p)).filter
      fun a : Fin p => a.val ≤ (n i).val).card) = ∏ i, ((n i).val + 1) := by
  apply Finset.prod_congr rfl
  intro i _
  exact card_fin_le p (n i).val (n i).isLt

lemma card_all_le_vec (p J : ℕ) (n : Fin J → Fin p) :
    ((Finset.univ : Finset (Fin J → Fin p)).filter
      fun v => ∀ i, v i ≤ n i).card = ∏ i, ((n i).val + 1) := by
  classical
  let s : (i : Fin J) → Finset (Fin p) :=
    fun i => Finset.univ.filter fun a : Fin p => a.val ≤ (n i).val
  have hpi : Fintype.piFinset s
      = (Finset.univ : Finset (Fin J → Fin p)).filter (fun v => ∀ i, v i ≤ n i) := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and, s]
    constructor
    · intro h i; exact h i
    · intro h i; exact h i
  rw [← hpi, Fintype.card_piFinset]
  exact prod_le_digit_cards p J n

lemma card_exceed_at_vec (p J : ℕ) (n : Fin J → Fin p) (j : Fin J) :
    ((Finset.univ : Finset (Fin J → Fin p)).filter
      fun v => n j < v j ∧ ∀ i, i ≠ j → v i ≤ n i).card
      = (p - 1 - (n j).val)
        * ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1) := by
  classical
  let s : (i : Fin J) → Finset (Fin p) := fun i =>
    if i = j then Finset.univ.filter (fun a : Fin p => (n j).val < a.val)
    else Finset.univ.filter (fun a : Fin p => a.val ≤ (n i).val)
  have hpi : Fintype.piFinset s
      = (Finset.univ : Finset (Fin J → Fin p)).filter
          (fun v => n j < v j ∧ ∀ i, i ≠ j → v i ≤ n i) := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and, s]
    constructor
    · intro h
      constructor
      · simpa using h j
      · intro i hi
        have hne : i ≠ j := hi
        simpa [hne] using h i
    · intro h i
      by_cases hi : i = j
      · subst hi; simpa using h.1
      · simpa [hi] using h.2 i hi
  rw [← hpi, Fintype.card_piFinset]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin J))
    (fun i => (s i).card) (Finset.mem_univ j)]
  congr 1
  · have : s j = (Finset.univ : Finset (Fin p)).filter
        (fun a : Fin p => (n j).val < a.val) := by simp [s]
    rw [this, card_fin_gt p (n j).val (n j).isLt]
  · apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    have : s i = (Finset.univ : Finset (Fin p)).filter
        (fun a : Fin p => a.val ≤ (n i).val) := by simp [s, hne]
    rw [this, card_fin_le p (n i).val (n i).isLt]

lemma card_vecExceedLeOne_le (p J : ℕ) (n : Fin J → Fin p) :
    ((Finset.univ : Finset (Fin J → Fin p)).filter
      fun v => vecExceedCountD p J n v ≤ 1).card
      ≤ (∏ i, ((n i).val + 1))
        + ∑ j : Fin J, (p - 1 - (n j).val)
            * ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1) := by
  classical
  let A := (Finset.univ : Finset (Fin J → Fin p)).filter
    fun v => vecExceedCountD p J n v ≤ 1
  let B0 := (Finset.univ : Finset (Fin J → Fin p)).filter
    fun v => ∀ i, v i ≤ n i
  let Bj : Fin J → Finset (Fin J → Fin p) := fun j =>
    (Finset.univ : Finset (Fin J → Fin p)).filter
      fun v => n j < v j ∧ ∀ i, i ≠ j → v i ≤ n i
  have hcover : A ⊆ B0 ∪ (Finset.univ : Finset (Fin J)).biUnion Bj := by
    intro v hv
    have hvle : vecExceedCountD p J n v ≤ 1 := by
      simpa [A] using hv
    set S := (Finset.univ.filter fun i : Fin J => (n i).val < (v i).val) with hS
    by_cases hempty : S = ∅
    · apply Finset.mem_union_left
      simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have : i ∉ S := by rw [hempty]; simp
      rw [hS] at this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact Fin.le_iff_val_le_val.mpr this
    · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      have hjS : j ∈ S := hj
      have hSle : S.card ≤ 1 := by simpa [hS, vecExceedCountD] using hvle
      have hcard : S.card = 1 := by omega
      have huniq : ∀ i ∈ S, i = j := by
        have hle := Finset.card_le_one.mp hSle
        intro i hi
        exact hle i hi j hjS
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨j, Finset.mem_univ j, ?_⟩
      simp only [Bj, Finset.mem_filter, Finset.mem_univ, true_and]
      have hjlt : (n j).val < (v j).val := by
        rw [hS] at hjS
        simpa [Finset.mem_filter] using hjS
      constructor
      · exact Fin.lt_def.mpr hjlt
      · intro i hij
        by_contra hnot
        have hltFin : n i < v i := not_le.mp hnot
        have hlt : (n i).val < (v i).val := Fin.lt_def.mp hltFin
        have hiS : i ∈ S := by
          rw [hS]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hlt
        exact hij (huniq i hiS)
  have hcardcover := Finset.card_le_card hcover
  have hunion := Finset.card_union_le B0 ((Finset.univ : Finset (Fin J)).biUnion Bj)
  have hbi := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin J))) (t := Bj)
  have hB0 : B0.card = ∏ i, ((n i).val + 1) := card_all_le_vec p J n
  have hBj : ∀ j, (Bj j).card = (p - 1 - (n j).val)
      * ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1) := by
    intro j; exact card_exceed_at_vec p J n j
  calc A.card ≤ (B0 ∪ (Finset.univ : Finset (Fin J)).biUnion Bj).card := hcardcover
    _ ≤ B0.card + ((Finset.univ : Finset (Fin J)).biUnion Bj).card := hunion
    _ ≤ B0.card + ∑ j : Fin J, (Bj j).card := by
        have := hbi
        omega
    _ = (∏ i, ((n i).val + 1))
        + ∑ j : Fin J, (p - 1 - (n j).val)
            * ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1) := by
        rw [hB0]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        exact hBj j


lemma vecWeight_nonneg (p J : ℕ) (n : Fin J → Fin p) :
    0 ≤ vecWeight p J n := by
  unfold vecWeight
  apply Finset.sum_nonneg
  intro i _
  apply div_nonneg
  · exact_mod_cast Nat.zero_le _
  · exact_mod_cast Nat.zero_le p

lemma sum_digit_complement_eq (p J : ℕ) (hp : 0 < p) (n : Fin J → Fin p) :
    (∑ j : Fin J, (((p - 1 - (n j).val : ℕ)) : ℝ))
      = (p : ℝ) * vecWeight p J n := by
  unfold vecWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hpR]

lemma prod_digit_le_exp (p J : ℕ) (hp : 0 < p) (n : Fin J → Fin p) :
    ((∏ i : Fin J, ((n i).val + 1) : ℕ) : ℝ)
      ≤ (p : ℝ) ^ J * Real.exp (- vecWeight p J n) := by
  classical
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpne : (p : ℝ) ≠ 0 := hpR.ne'
  have hcast : ((∏ i : Fin J, ((n i).val + 1) : ℕ) : ℝ)
      = ∏ i : Fin J, (((n i).val + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
  have hterm : ∀ i : Fin J,
      (((n i).val + 1 : ℕ) : ℝ)
        = (p : ℝ) * (1 - (((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ)) := by
    intro i
    have hle : (n i).val + 1 ≤ p := by have := (n i).isLt; omega
    have hsum_nat : (p - 1 - (n i).val) + ((n i).val + 1) = p := by omega
    have hsum : (((p - 1 - (n i).val : ℕ)) : ℝ) + (((n i).val + 1 : ℕ) : ℝ)
        = (p : ℝ) := by exact_mod_cast hsum_nat
    field_simp [hpne]
    linarith
  have hw_nonneg : ∀ i : Fin J,
      0 ≤ (((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ) := by
    intro i
    apply div_nonneg
    · exact_mod_cast Nat.zero_le _
    · exact hpR.le
  have hprod_le : ∏ i : Fin J,
        (1 - (((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ))
      ≤ Real.exp (- vecWeight p J n) := by
    have hstep : ∏ i : Fin J,
          (1 - (((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ))
        ≤ ∏ i : Fin J, Real.exp
            (- ((((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ))) := by
      apply Finset.prod_le_prod₀
      · intro i _
        set w := (((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ)
        have hw0 : 0 ≤ w := hw_nonneg i
        have hwle : w ≤ 1 := by
          have hnum : (((p - 1 - (n i).val : ℕ)) : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (show p - 1 - (n i).val ≤ p by omega)
          rw [show w = (((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ) from rfl,
            div_le_iff₀ hpR]
          linarith
        linarith
      · intro i _
        have h := Real.add_one_le_exp
          (- ((((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ)))
        linarith
    calc ∏ i : Fin J, (1 - (((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ))
        ≤ ∏ i : Fin J, Real.exp
            (- ((((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ))) := hstep
      _ = Real.exp (∑ i : Fin J,
            - ((((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ))) := by
          rw [Real.exp_sum]
      _ = Real.exp (- vecWeight p J n) := by
          congr 1
          rw [Finset.sum_neg_distrib]
          congr 1
  calc ((∏ i : Fin J, ((n i).val + 1) : ℕ) : ℝ)
      = ∏ i : Fin J, (((n i).val + 1 : ℕ) : ℝ) := hcast
    _ = ∏ i : Fin J, ((p : ℝ) * (1 - (((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ))) := by
        apply Finset.prod_congr rfl
        intro i _
        exact hterm i
    _ = (∏ _i : Fin J, (p : ℝ)) * ∏ i : Fin J,
          (1 - (((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ)) := by
        rw [Finset.prod_mul_distrib]
    _ = (p : ℝ) ^ J * ∏ i : Fin J,
          (1 - (((p - 1 - (n i).val : ℕ)) : ℝ) / (p : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (p : ℝ) ^ J * Real.exp (- vecWeight p J n) := by
        exact mul_le_mul_of_nonneg_left hprod_le (by positivity)

lemma card_vecExceedLeOne_le_weight (p J : ℕ) (hp : 0 < p) (n : Fin J → Fin p) :
    (((Finset.univ : Finset (Fin J → Fin p)).filter
      fun v => vecExceedCountD p J n v ≤ 1).card : ℝ)
      ≤ (((∏ i : Fin J, ((n i).val + 1) : ℕ)) : ℝ)
          * (1 + (p : ℝ) * vecWeight p J n) := by
  classical
  have hcardNat := card_vecExceedLeOne_le p J n
  have hcast : (((Finset.univ : Finset (Fin J → Fin p)).filter
      fun v => vecExceedCountD p J n v ≤ 1).card : ℝ)
      ≤ ((∏ i : Fin J, ((n i).val + 1) : ℕ) : ℝ)
        + ∑ j : Fin J, ((((p - 1 - (n j).val)
            * ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hcardNat
  set B : ℕ := ∏ i : Fin J, ((n i).val + 1) with hB
  have hterm_le : ∀ j : Fin J,
      (((p - 1 - (n j).val)
          * ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1)) : ℕ)
        ≤ B * (p - 1 - (n j).val) := by
    intro j
    have hB_eq : B = ((n j).val + 1)
        * ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1) := by
      rw [hB]
      exact (Finset.mul_prod_erase (Finset.univ : Finset (Fin J))
        (fun i => ((n i).val + 1)) (Finset.mem_univ j)).symm
    set Bj := ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1)
    have hBj_le_B : Bj ≤ B := by
      rw [hB_eq]
      calc Bj = 1 * Bj := by ring
        _ ≤ ((n j).val + 1) * Bj := Nat.mul_le_mul_right Bj (by omega)
    calc (p - 1 - (n j).val) * Bj
        ≤ (p - 1 - (n j).val) * B := Nat.mul_le_mul_left _ hBj_le_B
      _ = B * (p - 1 - (n j).val) := Nat.mul_comm _ _
  have hsum_nat : (∑ j : Fin J, (((p - 1 - (n j).val)
      * ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1)) : ℕ))
      ≤ B * (∑ j : Fin J, (p - 1 - (n j).val)) := by
    calc ∑ j : Fin J, (((p - 1 - (n j).val)
          * ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1)) : ℕ)
        ≤ ∑ j : Fin J, B * (p - 1 - (n j).val) :=
          Finset.sum_le_sum (fun j _ => hterm_le j)
      _ = B * ∑ j : Fin J, (p - 1 - (n j).val) := by
          rw [Finset.mul_sum]
  have hsum_real : ((∑ j : Fin J, (((p - 1 - (n j).val)
      * ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1)) : ℕ)) : ℝ)
      ≤ (B : ℝ) * ((p : ℝ) * vecWeight p J n) := by
    have := hsum_nat
    have hcastsum : ((∑ j : Fin J, (((p - 1 - (n j).val)
        * ∏ i ∈ (Finset.univ : Finset (Fin J)).erase j, ((n i).val + 1)) : ℕ)) : ℝ)
        ≤ ((B * (∑ j : Fin J, (p - 1 - (n j).val)) : ℕ) : ℝ) := by
      exact_mod_cast this
    have hBcast : ((B * (∑ j : Fin J, (p - 1 - (n j).val)) : ℕ) : ℝ)
        = (B : ℝ) * (∑ j : Fin J, (((p - 1 - (n j).val : ℕ)) : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sum]
    rw [hBcast, sum_digit_complement_eq p J hp n] at hcastsum
    exact hcastsum
  calc (((Finset.univ : Finset (Fin J → Fin p)).filter
      fun v => vecExceedCountD p J n v ≤ 1).card : ℝ)
      ≤ (B : ℝ) + (B : ℝ) * ((p : ℝ) * vecWeight p J n) := by
        exact hcast.trans (by
          have hBcast : ((∏ i : Fin J, ((n i).val + 1) : ℕ) : ℝ) = (B : ℝ) := by rw [hB]
          rw [hBcast]
          linarith)
    _ = (B : ℝ) * (1 + (p : ℝ) * vecWeight p J n) := by ring


lemma card_vecExceedLeOne_le_exp (p J : ℕ) (hp : 0 < p) (n : Fin J → Fin p) :
    (((Finset.univ : Finset (Fin J → Fin p)).filter
      fun v => vecExceedCountD p J n v ≤ 1).card : ℝ)
      ≤ (1 + (p : ℝ) * vecWeight p J n) * Real.exp (- vecWeight p J n) * (p : ℝ) ^ J := by
  have hcard := card_vecExceedLeOne_le_weight p J hp n
  have hprod := prod_digit_le_exp p J hp n
  have hW : 0 ≤ vecWeight p J n := vecWeight_nonneg p J n
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.zero_le p
  have hfac : 0 ≤ 1 + (p : ℝ) * vecWeight p J n := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hprod hfac
  calc (((Finset.univ : Finset (Fin J → Fin p)).filter
      fun v => vecExceedCountD p J n v ≤ 1).card : ℝ)
      ≤ (((∏ i : Fin J, ((n i).val + 1) : ℕ)) : ℝ)
          * (1 + (p : ℝ) * vecWeight p J n) := hcard
    _ ≤ ((p : ℝ) ^ J * Real.exp (- vecWeight p J n))
          * (1 + (p : ℝ) * vecWeight p J n) := hmul
    _ = (1 + (p : ℝ) * vecWeight p J n) * Real.exp (- vecWeight p J n) * (p : ℝ) ^ J := by ring

lemma vecWeight_digitsVec (p J N : ℕ) (hp : 0 < p) :
    vecWeight p J (digitsVec p J N hp) = digitWeight p J N := by
  unfold vecWeight digitWeight digitsVec
  rfl

lemma vecExceedCountD_digitsVec (p J N : ℕ) (hp : 0 < p) (v : Fin J → Fin p) :
    vecExceedCountD p J (digitsVec p J N hp) v = vecExceedCount p N J v := by
  unfold vecExceedCountD vecExceedCount digitsVec
  rfl

/-- **Lemma 7 (few-exceedance count)** in residue form: among the `p^J`
residues `r mod p^J`, at most `(1 + pW) e^{-W} p^J` have at most one digit
position where `r` exceeds `N`, with `W = digitWeight p J N`. -/
lemma card_residue_exceedLeOne_le (p N J : ℕ) (hp : 0 < p) :
    ((((Finset.range (p ^ J)).filter fun r =>
        vecExceedCount p N J (digitsVec p J r hp) ≤ 1)).card : ℝ)
      ≤ (1 + (p : ℝ) * digitWeight p J N)
          * Real.exp (- digitWeight p J N) * (p : ℝ) ^ J := by
  classical
  set dN := digitsVec p J N hp with hdN
  set A := (Finset.range (p ^ J)).filter fun r =>
    vecExceedCount p N J (digitsVec p J r hp) ≤ 1 with hA
  set B := (Finset.univ : Finset (Fin J → Fin p)).filter
    fun v => vecExceedCountD p J dN v ≤ 1 with hB
  have hBbound := card_vecExceedLeOne_le_exp p J hp dN
  have hW : vecWeight p J dN = digitWeight p J N := by
    rw [hdN]
    exact vecWeight_digitsVec p J N hp
  rw [hW] at hBbound
  have hsub : A.image (fun r => digitsVec p J r hp) ⊆ B := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    simp only [hA, Finset.mem_filter, Finset.mem_range] at hr
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [vecExceedCountD_digitsVec]
    exact hr.2
  have hinj : Set.InjOn (fun r => digitsVec p J r hp) (A : Set ℕ) := by
    intro r hr s hs h
    have hr' : r ∈ A := hr
    have hs' : s ∈ A := hs
    rw [hA] at hr' hs'
    simp only [Finset.mem_filter, Finset.mem_range] at hr' hs'
    exact digitsVec_inj p hp J hr'.1 hs'.1 h
  have hcard : A.card = (A.image (fun r => digitsVec p J r hp)).card :=
    (Finset.card_image_of_injOn hinj).symm
  have hle : A.card ≤ B.card := by
    rw [hcard]
    exact Finset.card_le_card hsub
  have hleR : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hle
  exact hleR.trans hBbound

end Erdos728
