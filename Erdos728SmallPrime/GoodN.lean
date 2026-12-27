import Erdos728SmallPrime.Bounds
import Erdos728SmallPrime.SmallPrimeCounting

/-!
# Good values of `N` (Proposition 13 of the small-prime paper)

We construct `N ∈ [⌊x⌋, 2⌊x⌋)` in the progression `N ≡ -1 (mod M)` which
avoids the two exceptional events:
* (G1) `N mod p^3 ≥ k` for every medium prime `y < p ≤ z`;
* (G2) the base-`p` digit weight `W_p(N)` is at least `3J_p/20`.
-/

set_option maxHeartbeats 2000000

namespace Erdos728

open Finset Real

/-- The medium-prime range `y < p ≤ z` in `Nat.primesLE z` form. -/
noncomputable def MediumPrimes (C : ℝ) (k : ℕ) : Finset ℕ :=
  (Nat.primesLE (zval k)).filter (fun p => Nat.floor (yval C k) < p)

/-- Congruence `N ≡ -1 (mod M)`. -/
def NProgression (C : ℝ) (k N : ℕ) : Prop :=
  N % modulus C k = (modulus C k - 1) % modulus C k

/-- Genericity condition (G1): no medium prime has `N mod p^3 < k`. -/
def GCond1 (C : ℝ) (k N : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Nat.floor (yval C k) < p → p ≤ zval k → k ≤ N % (p ^ 3)

/-- Genericity condition (G2): sizeable base-`p` digit weight. -/
def GCond2 (C : ℝ) (k N : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Nat.floor (yval C k) < p → p ≤ zval k →
    (3 : ℝ) * (Jval C k p : ℝ) / 20 ≤ digitWeight p (Jval C k p) N

/-- A good `N` for the small-prime construction. -/
def GoodN (C : ℝ) (k N : ℕ) : Prop :=
  NProgression C k N ∧ GCond1 C k N ∧ GCond2 C k N

/-- The modulus is positive. -/
lemma modulus_pos (C : ℝ) (k : ℕ) : 0 < modulus C k := by
  unfold modulus
  apply Finset.prod_pos
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  exact pow_pos hp.2.pos (lam k p)

/-- The number of medium primes is at most `z + 1`. -/
lemma card_MediumPrimes_le (C : ℝ) (k : ℕ) :
    (MediumPrimes C k).card ≤ zval k + 1 := by
  classical
  have hsub : MediumPrimes C k ⊆ Finset.range (zval k + 1) := by
    intro p hp
    unfold MediumPrimes at hp
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hp
    rw [Finset.mem_range]
    have hle : p ≤ zval k := hp.1.1
    omega
  calc (MediumPrimes C k).card ≤ (Finset.range (zval k + 1)).card :=
        Finset.card_le_card hsub
    _ = zval k + 1 := Finset.card_range _

/-- The digit weight of `N` depends only on `N mod p^J`. -/
lemma digitWeight_mod_pow {p J N : ℕ} (hp : 0 < p) :
    digitWeight p J N = digitWeight p J (N % p ^ J) := by
  unfold digitWeight
  apply Finset.sum_congr rfl
  intro i hi
  have hiJ : (i : ℕ) < J := Finset.mem_range.mp (by simpa using hi)
  have key : (N / p ^ (i : ℕ)) % p = ((N % p ^ J) / p ^ (i : ℕ)) % p := by
    set r := N % p ^ J with hrdef
    set q := N / p ^ J with hqdef
    have hN : N = q * p ^ J + r := by
      rw [hqdef, hrdef, Nat.mul_comm]
      exact (Nat.div_add_mod N (p ^ J)).symm
    have hpowpos : 0 < p ^ (i : ℕ) := pow_pos hp _
    have hsplit : p ^ J = p ^ (i : ℕ) * p ^ (J - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hiJ)]
    have hN2 : N = r + p ^ (i : ℕ) * (q * p ^ (J - (i : ℕ))) := by
      rw [hN, hsplit]
      ring
    have hdiv : N / p ^ (i : ℕ) = r / p ^ (i : ℕ) + q * p ^ (J - (i : ℕ)) := by
      rw [hN2, Nat.add_mul_div_left _ _ hpowpos]
    have hJi : 1 ≤ J - (i : ℕ) := by omega
    have hpmul : q * p ^ (J - (i : ℕ)) = p * (q * p ^ (J - (i : ℕ) - 1)) := by
      have hexp : J - (i : ℕ) = (J - (i : ℕ) - 1) + 1 := by omega
      have hpowEq : p ^ (J - (i : ℕ)) = p ^ (J - (i : ℕ) - 1) * p := by
        conv_lhs => rw [hexp, pow_succ]
      calc q * p ^ (J - (i : ℕ))
          = q * (p ^ (J - (i : ℕ) - 1) * p) := by rw [hpowEq]
        _ = p * (q * p ^ (J - (i : ℕ) - 1)) := by ring
    rw [hdiv, hpmul, Nat.add_mul_mod_self_left]
  rw [key]

/-- The canonical set of low-weight residues modulo `p^J`. -/
noncomputable def lowWeightResidues (p J : ℕ) : Finset ℕ :=
  (Finset.range (p ^ J)).filter fun r => digitWeight p J r < (3 : ℝ) * (J : ℝ) / 20

/-- Lower bound for the number of progression points in `[X, 2X)`. -/
lemma card_progression_set_ge (X M : ℕ) (hM : 0 < M) (hX : 8 * M ≤ X) :
    X / (8 * M)
      ≤ ((Finset.Ico X (2 * X)).filter
          fun N => N % M = (M - 1) % M).card := by
  classical
  set L := X / (8 * M) with hL
  set t0 := X / M + 2 with ht0
  let f : ℕ → ℕ := fun j => (t0 + j) * M - 1
  have hXpos : 0 < X := by omega
  -- basic division inequalities
  have hfloordiv : X < (X / M + 1) * M := by
    have hdecomp : M * (X / M) + X % M = X := Nat.div_add_mod X M
    have hmodlt : X % M < M := Nat.mod_lt X hM
    have hrew : (X / M + 1) * M = M * (X / M) + M := by ring
    omega
  have hLle : L * (8 * M) ≤ X := Nat.div_mul_le_self X (8 * M)
  have hLM : L * M ≤ X / 8 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).mpr
    have h2 : (L * M) * 8 = L * (8 * M) := by ring
    rw [h2]
    exact hLle
  have ht0ge : X / M + 1 ≤ t0 := by
    rw [ht0]
    exact Nat.le_succ _
  have hmem : ∀ j ∈ Finset.range L, f j ∈
      (Finset.Ico X (2 * X)).filter fun N => N % M = (M - 1) % M := by
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    have htj : X / M + 1 ≤ t0 + j := by
      rw [ht0]
      exact le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
    have hmul_ge : (X / M + 1) * M ≤ (t0 + j) * M :=
      Nat.mul_le_mul_right M htj
    have hlow : X ≤ f j := by
      -- X < (X/M+1)*M ≤ (t0+j)*M, so X ≤ (t0+j)*M - 1
      have hpos : 1 ≤ (t0 + j) * M := by
        have hposnum : 0 < X / M + 1 := Nat.succ_pos _
        have hprodpos : 0 < (X / M + 1) * M := Nat.mul_pos hposnum hM
        have : 1 ≤ (X / M + 1) * M := hprodpos
        exact le_trans this hmul_ge
      dsimp [f]
      omega
    have hup : f j < 2 * X := by
      have ht0M : t0 * M ≤ X + 2 * M := by
        have hqr : (X / M) * M ≤ X := Nat.div_mul_le_self X M
        rw [ht0]
        have : (X / M + 2) * M = (X / M) * M + 2 * M := by ring
        omega
      have hjmul : j * M ≤ L * M := Nat.mul_le_mul_right M (by omega)
      have hf_eq : f j = (t0 + j) * M - 1 := rfl
      have htsum : (t0 + j) * M = t0 * M + j * M := by ring
      have h2M : 2 * M ≤ X / 4 := by omega
      have hx1 : X / 4 + X / 8 < X := by omega
      have hposf : 0 < f j := by
        have hleX : X ≤ f j := hlow
        omega
      rw [hf_eq, htsum]
      omega
    have hmod : f j % M = (M - 1) % M := by
      have ht0pos : 0 < t0 := by
        rw [ht0]
        exact Nat.succ_pos _
      have ht1 : 1 ≤ t0 + j :=
        Nat.succ_le_of_lt (Nat.lt_of_lt_of_le ht0pos (Nat.le_add_right _ _))
      have hsplit : (t0 + j) * M - 1 = ((t0 + j) - 1) * M + (M - 1) := by
        have hsucc : t0 + j = ((t0 + j) - 1) + 1 := by omega
        calc (t0 + j) * M - 1 = (((t0 + j) - 1) + 1) * M - 1 := by rw [← hsucc]
          _ = ((t0 + j - 1) * M + M) - 1 := by ring
          _ = ((t0 + j - 1) * M + (M - 1)) := by omega
      dsimp [f]
      rw [hsplit, Nat.mul_add_mod_of_lt (by omega : M - 1 < M)]
      exact (Nat.mod_eq_of_lt (by omega : M - 1 < M)).symm
    have hmemIco : f j ∈ Finset.Ico X (2 * X) := Finset.mem_Ico.mpr ⟨hlow, hup⟩
    exact Finset.mem_filter.mpr ⟨hmemIco, hmod⟩
  have hinj : Set.InjOn f (Finset.range L : Finset ℕ) := by
    intro a ha b hb hab
    have hMpos : 0 < M := hM
    have hta : X / M + 1 ≤ t0 + a := by
      rw [ht0]
      exact le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
    have htb : X / M + 1 ≤ t0 + b := by
      rw [ht0]
      exact le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
    have hpa : 1 ≤ (t0 + a) * M := by
      have hbase : 0 < t0 + a :=
        Nat.lt_of_lt_of_le (by rw [ht0]; exact Nat.succ_pos _) (Nat.le_add_right _ _)
      exact Nat.mul_pos hbase hM
    have hpb : 1 ≤ (t0 + b) * M := by
      have hbase : 0 < t0 + b :=
        Nat.lt_of_lt_of_le (by rw [ht0]; exact Nat.succ_pos _) (Nat.le_add_right _ _)
      exact Nat.mul_pos hbase hM
    have hmul : (t0 + a) * M = (t0 + b) * M := by
      dsimp [f] at hab
      omega
    have hplus : t0 + a = t0 + b := Nat.mul_right_cancel hM hmul
    omega
  have hcardimg : (Finset.range L).card
      = ((Finset.range L).image f).card := (Finset.card_image_of_injOn hinj).symm
  have hsub : (Finset.range L).image f ⊆
      (Finset.Ico X (2 * X)).filter fun N => N % M = (M - 1) % M := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact hmem j hj
  calc L = (Finset.range L).card := (Finset.card_range L).symm
    _ = ((Finset.range L).image f).card := hcardimg
    _ ≤ ((Finset.Ico X (2 * X)).filter
          fun N => N % M = (M - 1) % M).card := Finset.card_le_card hsub

/-- Numerical hypotheses needed in the counting proof of Proposition 13. -/
def GoodThresholds (C : ℝ) (k : ℕ) : Prop :=
  let Y := Nat.floor (yval C k)
  let X := Nat.floor (xval C k)
  let z := zval k
  4 ≤ k ∧
  Real.log (modulus C k : ℝ) ≤ (k : ℝ) / (8 * C) ∧
  2 ≤ xval C k ∧
  16 * modulus C k ≤ X ∧
  11 ≤ Y ∧
  k < Y ^ 3 ∧
  128 * k ≤ Y ^ 2 ∧
  128 * ((k : ℝ) * ((z + 1 : ℕ) : ℝ)) ≤ Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) ∧
  128 * (((z + 1 : ℕ) : ℝ) * Real.sqrt (xval C k))
      ≤ Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) ∧
  (∑ p ∈ MediumPrimes C k, ((19 : ℝ) / 20) ^ (Jval C k p)) ≤ 1 / 128

/-- **Proposition 13 (existence of a good `N`)**, conditional on the explicit
numerical thresholds. -/
theorem exists_goodN_of_thresholds {C : ℝ} (hC : 0 < C) {k : ℕ}
    (hT : GoodThresholds C k) :
    ∃ N : ℕ, Nat.floor (xval C k) ≤ N ∧ N < 2 * Nat.floor (xval C k) ∧
      GoodN C k N := by
  classical
  rcases hT with ⟨hk4, hlogM, hx2, hX8, hY11, hYcube, hY2, hpoly1, hpoly2, hsumW⟩
  set M := modulus C k with hMdef
  set X := Nat.floor (xval C k) with hXdef
  set Y := Nat.floor (yval C k) with hYdef
  set z := zval k with hzdef
  set P := MediumPrimes C k with hPdef
  have hMpos : 0 < M := modulus_pos C k
  have hXpos : 0 < X := by omega
  -- modulus upper bound `M ≤ exp(k/(8C))`
  have hMle : (M : ℝ) ≤ Real.exp ((k : ℝ) / (8 * C)) := by
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have h1 : Real.log (M : ℝ) ≤ (k : ℝ) / (8 * C) := hlogM
    have h2 : (M : ℝ) = Real.exp (Real.log (M : ℝ)) := (Real.exp_log hMposR).symm
    rw [h2]
    exact Real.exp_le_exp.mpr h1
  -- lower bound for the number of progression points
  have hX8' : 8 * M ≤ X := by omega
  have hcardA : X / (8 * M)
      ≤ ((Finset.Ico X (2 * X)).filter
          fun N => N % M = (M - 1) % M).card :=
    card_progression_set_ge X M hMpos hX8' 
  set A := (Finset.Ico X (2 * X)).filter
      fun N => N % M = (M - 1) % M with hAdef
  have hAcardR : ((X / (8 * M) : ℕ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcardA
  -- lower bound `A.card ≥ exp(7k/(8C))/32`
  have hXhalf : xval C k / 2 ≤ (X : ℝ) := by
    have hlt : xval C k < (X : ℝ) + 1 := by
      simpa using Nat.lt_floor_add_one (xval C k)
    linarith
  have hfloor_div : ((X / (8 * M) : ℕ) : ℝ) ≤ (X : ℝ) / (8 * (M : ℝ)) := by
    have h := Nat.cast_div_le (α := ℝ) (m := X) (n := 8 * M)
    simpa [Nat.cast_mul] using h
  have hq_lower : (X : ℝ) / (16 * (M : ℝ)) ≤ ((X / (8 * M) : ℕ) : ℝ) := by
    set q := X / (8 * M) with hq
    have hdenpos : (0 : ℝ) < 8 * (M : ℝ) := by
      have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
      positivity
    have hXdiv_lt : (X : ℝ) / (8 * (M : ℝ)) < (q : ℝ) + 1 := by
      have hcomp : 8 * M * q + X % (8 * M) = X := by
        rw [hq]
        exact Nat.div_add_mod X (8 * M)
      have hmodlt : X % (8 * M) < 8 * M := Nat.mod_lt X (by positivity)
      rw [div_lt_iff₀ hdenpos]
      have hcast : (X : ℝ) = (q : ℝ) * (8 * (M : ℝ)) + ((X % (8 * M) : ℕ) : ℝ) := by
        have hc := congrArg (fun t : ℕ => (t : ℝ)) hcomp
        push_cast at hc
        rw [mul_comm (8 * (M : ℝ)) (q : ℝ)] at hc
        linarith
      have hmodltR : ((X % (8 * M) : ℕ) : ℝ) < 8 * (M : ℝ) := by exact_mod_cast hmodlt
      nlinarith
    have hratio_ge2 : (2 : ℝ) ≤ (X : ℝ) / (8 * (M : ℝ)) := by
      rw [le_div_iff₀ hdenpos]
      have hX16R : (16 : ℝ) * (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX8
      nlinarith
    have hhalf : (X : ℝ) / (8 * (M : ℝ)) / 2 < (q : ℝ) + 1 - 1 / 2 := by linarith
    -- `q ≥ x/2 - 1 ≥ x/4 = X/(32M)` for x ≥ 2
    have hqR : (X : ℝ) / (16 * (M : ℝ)) ≤ (q : ℝ) := by
      have hxhalf : (X : ℝ) / (8 * (M : ℝ)) / 2 ≤ (q : ℝ) + 1 - 1 := by linarith
      -- since x/2 ≥1, x - 1 ≥ x/2 -> q ≥ x/2 -1 ≥ x/4?
      -- x≥2: x - 1 ≥ x/2, then x/2 -1? directly x - 1 ≥ x/2; q > x -1
      have hge : (X : ℝ) / (8 * (M : ℝ)) - 1 < (q : ℝ) := by linarith
      have hxge2 : (2 : ℝ) ≤ (X : ℝ) / (8 * (M : ℝ)) := hratio_ge2
      have hhalfx : (X : ℝ) / (8 * (M : ℝ)) / 2 ≤ (X : ℝ) / (8 * (M : ℝ)) - 1 := by linarith
      have htarget : (X : ℝ) / (16 * (M : ℝ)) = (X : ℝ) / (8 * (M : ℝ)) / 2 := by
        field_simp [show (M : ℝ) ≠ 0 by positivity]
        ring
      rw [htarget]
      linarith
    simpa [hq] using hqR
  have hexp_eq : Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) * Real.exp ((k : ℝ) / (8 * C))
      = Real.exp ((k : ℝ) / C) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hC.ne']
    ring
  have hxval_eq : xval C k = Real.exp ((k : ℝ) / C) := rfl
  have hA_lower : Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) / 32 ≤ (A.card : ℝ) := by
    have hAcardR' : ((X / (8 * M) : ℕ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcardA
    have hbig : Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) / 32
        ≤ (X : ℝ) / (16 * (M : ℝ)) := by
      have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
      have hdenpos : 0 < 16 * (M : ℝ) := by positivity
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 32) hdenpos]
      have hXge : Real.exp ((k : ℝ) / C) / 2 ≤ (X : ℝ) := by
        simpa [hxval_eq] using hXhalf
      have hMle' : (M : ℝ) * Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C))
          ≤ Real.exp ((k : ℝ) / C) := by
        have := mul_le_mul_of_nonneg_right hMle (Real.exp_pos ((7 : ℝ) * (k : ℝ) / (8 * C))).le
        calc (M : ℝ) * Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C))
            ≤ Real.exp ((k : ℝ) / (8 * C)) * Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) := this
          _ = Real.exp ((k : ℝ) / C) := by rw [mul_comm]; exact hexp_eq
      nlinarith
    calc Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) / 32
        ≤ (X : ℝ) / (16 * (M : ℝ)) := hbig
      _ ≤ ((X / (8 * M) : ℕ) : ℝ) := hq_lower
      _ ≤ (A.card : ℝ) := hAcardR'
  -- Define the failure sets.
  set Bad1 : ℕ → Finset ℕ := fun p =>
    (Finset.Ico X (2 * X)).filter
      (fun N => N % M = (M - 1) % M ∧ N % (p ^ 3) < k) with hBad1def
  set Bad2 : ℕ → Finset ℕ := fun p =>
    (Finset.Ico X (2 * X)).filter
      (fun N => N % M = (M - 1) % M ∧ N % (p ^ Jval C k p) ∈ lowWeightResidues p (Jval C k p)) with hBad2def
  -- Actually `lowWeightResidues` is a Finset, so membership is fine.
  set U1 := P.biUnion Bad1 with hU1def
  set U2 := P.biUnion Bad2 with hU2def
  -- Bound each Bad1 p
  have hBad1_bound : ∀ p ∈ P, (Bad1 p).card ≤ k * (X / (M * p ^ 3) + 1) := by
    intro p hp
    have hpprime : p.Prime := by
      have := hp
      unfold P MediumPrimes at this
      simp only [Finset.mem_filter, Nat.mem_primesLE] at this
      exact this.1.2
    have hpgt : Y < p := by
      have := hp
      unfold P MediumPrimes at this
      simp only [Finset.mem_filter] at this
      exact this.2
    have hp_cop : Nat.Coprime M (p ^ 3) := coprime_modulus_prime_pow hpprime hpgt
    have hp3pos : 0 < p ^ 3 := pow_pos hpprime.pos 3
    have hle := progressionTransfer_sieve M (p ^ 3) X hMpos hp3pos hp_cop (Finset.range k)
    have hset : (Finset.Ico X (2 * X)).filter
        (fun N => N % M = (M - 1) % M ∧ N % p ^ 3 ∈ Finset.range k)
        = Bad1 p := by
      unfold Bad1
      apply Finset.filter_congr
      intro N _
      constructor
      · intro h
        exact ⟨h.1, by simpa using h.2⟩
      · intro h
        exact ⟨h.1, by simp [h.2]⟩
    rw [hset] at hle
    simpa [Finset.card_range] using hle
  -- Bound each Bad2 p
  have hBad2_bound : ∀ p ∈ P, (Bad2 p).card
      ≤ (lowWeightResidues p (Jval C k p)).card *
          (X / (M * p ^ (Jval C k p)) + 1) := by
    intro p hp
    have hpprime : p.Prime := by
      have := hp
      unfold P MediumPrimes at this
      simp only [Finset.mem_filter, Nat.mem_primesLE] at this
      exact this.1.2
    have hpgt : Y < p := by
      have := hp
      unfold P MediumPrimes at this
      simp only [Finset.mem_filter] at this
      exact this.2
    have hpJpos : 0 < p ^ (Jval C k p) := pow_pos hpprime.pos _
    have hcop : Nat.Coprime M (p ^ (Jval C k p)) :=
      coprime_modulus_prime_pow hpprime hpgt
    have hle := progressionTransfer_sieve M (p ^ (Jval C k p)) X hMpos hpJpos hcop
      (lowWeightResidues p (Jval C k p))
    have hset : (Finset.Ico X (2 * X)).filter
        (fun N => N % M = (M - 1) % M ∧ N % p ^ (Jval C k p) ∈ lowWeightResidues p (Jval C k p))
        = Bad2 p := rfl
    rw [hset] at hle
    exact hle
  -- Real bound for sum Bad1
  have hU1_bound : (U1.card : ℝ) ≤
      (X : ℝ) / (M : ℝ) / 128 + ((k : ℝ) * ((z + 1 : ℕ) : ℝ)) := by
    have hcard : (U1.card : ℝ) ≤ ∑ p ∈ P, ((Bad1 p).card : ℝ) := by
      have := Finset.card_biUnion_le (s := P) (t := Bad1)
      exact_mod_cast this
    have hsum : ∑ p ∈ P, ((Bad1 p).card : ℝ)
        ≤ ∑ p ∈ P, ((k : ℝ) * (((X / (M * p ^ 3) : ℕ) : ℝ) + 1)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hb := hBad1_bound p hp
      have hbR : ((Bad1 p).card : ℝ) ≤ (k : ℝ) * (((X / (M * p ^ 3) + 1 : ℕ) : ℝ)) := by
        exact_mod_cast hb
      -- `↑(X/(M p^3)+1)` pushes to sum of casts
      simpa [Nat.cast_add, Nat.cast_one] using hbR
    have hterm : ∀ p ∈ P,
        ((k : ℝ) * (((X / (M * p ^ 3) : ℕ) : ℝ) + 1))
          ≤ (k : ℝ) * (((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ 3)) + (k : ℝ) := by
      intro p hp
      have hpprime : p.Prime := by
        have := hp; unfold P MediumPrimes at this
        simp only [Finset.mem_filter, Nat.mem_primesLE] at this
        exact this.1.2
      have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
      have hpRpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
      have hcast : ((X / (M * p ^ 3) : ℕ) : ℝ) ≤ (X : ℝ) / ((M * p ^ 3 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have hden : ((M * p ^ 3 : ℕ) : ℝ) = (M : ℝ) * (p : ℝ) ^ 3 := by
        rw [Nat.cast_mul, Nat.cast_pow]
      have hcast2 : ((X / (M * p ^ 3) : ℕ) : ℝ)
          ≤ ((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ 3) := by
        calc ((X / (M * p ^ 3) : ℕ) : ℝ) ≤ (X : ℝ) / ((M * p ^ 3 : ℕ) : ℝ) := hcast
          _ = (X : ℝ) / ((M : ℝ) * (p : ℝ) ^ 3) := by rw [hden]
          _ = ((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ 3) := by
              field_simp [hMposR.ne', hpRpos.ne']
      have hnonneg : 0 ≤ (X : ℝ) / (M : ℝ) := by positivity
      -- multiply and add
      nlinarith
    have hsum_bound : ∑ p ∈ P, ((Bad1 p).card : ℝ)
        ≤ (X : ℝ) / (M : ℝ) / 128 + (k : ℝ) * ((z + 1 : ℕ) : ℝ) := by
      have hsum2 : ∑ p ∈ P, ((k : ℝ) * (((X / (M * p ^ 3) : ℕ) : ℝ) + 1))
          ≤ ∑ p ∈ P, ((k : ℝ) * (((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ 3)) + (k : ℝ)) :=
        Finset.sum_le_sum (fun p hp => hterm p hp)
      have hsum3 : ∑ p ∈ P, ((k : ℝ) * (((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ 3)) + (k : ℝ))
          = (k : ℝ) * ((X : ℝ) / (M : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 3)
            + (P.card : ℝ) * (k : ℝ) := by
        rw [Finset.sum_add_distrib]
        have hconst : ∑ p ∈ P, (k : ℝ) = (P.card : ℝ) * (k : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        have hscalar : ∑ p ∈ P, ((k : ℝ) * (((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ 3)))
            = (k : ℝ) * ((X : ℝ) / (M : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 3) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          ring
        rw [hconst, hscalar]
      have hprimesum : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 3 ≤ 1 / ((Y : ℝ) ^ 2) := by
        have hPsub : P = (Nat.primesLE z).filter (fun p => Y + 1 ≤ p) := by
          unfold P MediumPrimes
          apply Finset.filter_congr
          intro p hp
          constructor <;> intro h <;> omega
        rw [hPsub]
        have hm : 2 ≤ Y + 1 := by omega
        have h := sum_inv_cube_primesLE_le (m := Y + 1) (N := z) hm
        have hsub : ((Y + 1 - 1 : ℕ) : ℝ) = (Y : ℝ) := by
          rw [show Y + 1 - 1 = Y by omega]
        rwa [hsub] at h
      have hPcard : (P.card : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by
        exact_mod_cast card_MediumPrimes_le C k
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      have hkR : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hXMnonneg : 0 ≤ (X : ℝ) / (M : ℝ) := by positivity
      have hfirst : (k : ℝ) * ((X : ℝ) / (M : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 3)
          ≤ (X : ℝ) / (M : ℝ) / 128 := by
        have h1 : (k : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 3)
            ≤ (k : ℝ) * (1 / (Y : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hprimesum hkR
        have h2 : (k : ℝ) * (1 / (Y : ℝ) ^ 2) ≤ 1 / 128 := by
          -- from `64 k ≤ Y^2`
          have hY2R : (128 : ℝ) * (k : ℝ) ≤ (Y : ℝ) ^ 2 := by exact_mod_cast hY2
          have hY2pos : 0 < (Y : ℝ) ^ 2 := by positivity
          rw [mul_one_div, div_le_div_iff₀ hY2pos (by norm_num : (0 : ℝ) < 128)]
          nlinarith
        have h3 : (k : ℝ) * ((X : ℝ) / (M : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 3)
            = ((X : ℝ) / (M : ℝ)) * ((k : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 3)) := by ring
        rw [h3]
        calc ((X : ℝ) / (M : ℝ)) * ((k : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 3))
            ≤ ((X : ℝ) / (M : ℝ)) * (1 / 128) :=
              mul_le_mul_of_nonneg_left (le_trans h1 h2) hXMnonneg
          _ = (X : ℝ) / (M : ℝ) / 128 := by ring
      have hsecond : (P.card : ℝ) * (k : ℝ) ≤ (k : ℝ) * ((z + 1 : ℕ) : ℝ) := by
        calc (P.card : ℝ) * (k : ℝ) ≤ ((z + 1 : ℕ) : ℝ) * (k : ℝ) :=
              mul_le_mul_of_nonneg_right hPcard hkR
          _ = (k : ℝ) * ((z + 1 : ℕ) : ℝ) := by ring
      calc ∑ p ∈ P, ((Bad1 p).card : ℝ)
          ≤ ∑ p ∈ P, ((k : ℝ) * (((X / (M * p ^ 3) : ℕ) : ℝ) + 1)) := hsum
        _ ≤ ∑ p ∈ P, ((k : ℝ) * (((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ 3)) + (k : ℝ)) := hsum2
        _ = (k : ℝ) * ((X : ℝ) / (M : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 3)
            + (P.card : ℝ) * (k : ℝ) := hsum3
        _ ≤ (X : ℝ) / (M : ℝ) / 128 + (k : ℝ) * ((z + 1 : ℕ) : ℝ) := by linarith
    exact le_trans hcard hsum_bound
  -- Real bound for sum Bad2
  have hU2_bound : (U2.card : ℝ) ≤
      (X : ℝ) / (M : ℝ) / 128 + (((z + 1 : ℕ) : ℝ) * Real.sqrt (xval C k)) := by
    have hcard : (U2.card : ℝ) ≤ ∑ p ∈ P, ((Bad2 p).card : ℝ) := by
      have := Finset.card_biUnion_le (s := P) (t := Bad2)
      exact_mod_cast this
    have hsum : ∑ p ∈ P, ((Bad2 p).card : ℝ)
        ≤ ∑ p ∈ P, ((lowWeightResidues p (Jval C k p)).card : ℝ)
            * (((X / (M * p ^ (Jval C k p)) : ℕ) : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro p hp
      have hb := hBad2_bound p hp
      exact_mod_cast hb
    -- each term bounded by `(19/20)^J * X/M + sqrt x`
    have hterm : ∀ p ∈ P,
        ((lowWeightResidues p (Jval C k p)).card : ℝ)
          * (((X / (M * p ^ (Jval C k p)) : ℕ) : ℝ) + 1)
        ≤ ((19 : ℝ) / 20) ^ (Jval C k p) * ((X : ℝ) / (M : ℝ))
          + Real.sqrt (xval C k) := by
      intro p hp
      have hpprime : p.Prime := by
        have := hp; unfold P MediumPrimes at this
        simp only [Finset.mem_filter, Nat.mem_primesLE] at this
        exact this.1.2
      have hpgt : Y < p := by
        have := hp; unfold P MediumPrimes at this
        simp only [Finset.mem_filter] at this
        exact this.2
      have hpz : p ≤ z := by
        have := hp; unfold P MediumPrimes at this
        simp only [Finset.mem_filter, Nat.mem_primesLE] at this
        exact this.1.1
      have hp11 : 11 ≤ p := by omega
      have hpJpos : 0 < p ^ (Jval C k p) := pow_pos hpprime.pos _
      have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
      have hpRpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
      have hlow := card_residue_lowWeight_le (p := p) (J := Jval C k p) hpprime hp11
      -- `lowWeightResidues` agrees with the residue filter in `card_residue_lowWeight_le`
      have hlow' : ((lowWeightResidues p (Jval C k p)).card : ℝ)
          ≤ ((19 : ℝ) / 20) ^ (Jval C k p) * (p : ℝ) ^ (Jval C k p) := hlow
      have hcast : ((X / (M * p ^ (Jval C k p)) : ℕ) : ℝ)
          ≤ ((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ (Jval C k p)) := by
        have h := Nat.cast_div_le (α := ℝ) (m := X) (n := M * p ^ (Jval C k p))
        have hden : ((M * p ^ (Jval C k p) : ℕ) : ℝ)
            = (M : ℝ) * (p : ℝ) ^ (Jval C k p) := by
          rw [Nat.cast_mul, Nat.cast_pow]
        calc ((X / (M * p ^ (Jval C k p)) : ℕ) : ℝ)
            ≤ (X : ℝ) / ((M * p ^ (Jval C k p) : ℕ) : ℝ) := h
          _ = (X : ℝ) / ((M : ℝ) * (p : ℝ) ^ (Jval C k p)) := by rw [hden]
          _ = ((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ (Jval C k p)) := by
              field_simp [hMposR.ne', hpRpos.ne']
      have hXnonneg : 0 ≤ (X : ℝ) / (M : ℝ) := by positivity
      -- `p^J ≤ sqrt x`
      have hpJ_le_sqrt : (p : ℝ) ^ (Jval C k p) ≤ Real.sqrt (xval C k) := by
        have hJle : (Jval C k p : ℝ) ≤ ((k : ℝ) / C) / (2 * Real.log (p : ℝ)) := by
          unfold Jval
          exact Nat.floor_le (by
            apply div_nonneg
            · positivity
            · have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.one_lt
              have := Real.log_pos hp2
              linarith)
        have hlogp_pos : 0 < Real.log (p : ℝ) := hpprime.log_pos
        have hJlog : (Jval C k p : ℝ) * Real.log (p : ℝ) ≤ (k : ℝ) / (2 * C) := by
          have h2 := mul_le_mul_of_nonneg_right hJle (by linarith [hlogp_pos] : 0 ≤ 2 * Real.log (p : ℝ))
          have hsimp : (((k : ℝ) / C) / (2 * Real.log (p : ℝ))) * (2 * Real.log (p : ℝ))
              = (k : ℝ) / C := by
            field_simp [hC.ne', hlogp_pos.ne']
          rw [hsimp] at h2
          have hrhs : (k : ℝ) / C = 2 * ((k : ℝ) / (2 * C)) := by
            field_simp [hC.ne']
          nlinarith [h2]
        have hpJ_exp : ((p : ℝ) ^ (Jval C k p))
            = Real.exp ((Jval C k p : ℝ) * Real.log (p : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hpRpos]
        have hsquare : (((p : ℝ) ^ (Jval C k p)) ^ 2) ≤ xval C k := by
          rw [hpJ_exp, sq, ← Real.exp_add, hxval_eq]
          apply Real.exp_le_exp.mpr
          have : (Jval C k p : ℝ) * Real.log (p : ℝ)
              + (Jval C k p : ℝ) * Real.log (p : ℝ) ≤ (k : ℝ) / C := by
            have hrhs : (k : ℝ) / C = 2 * ((k : ℝ) / (2 * C)) := by
              field_simp [hC.ne']
            nlinarith [hJlog]
          exact this
        have hnonneg1 : 0 ≤ (p : ℝ) ^ (Jval C k p) := by positivity
        have hnonneg2 : 0 ≤ Real.sqrt (xval C k) := Real.sqrt_nonneg _
        rw [Real.le_sqrt hnonneg1 (by positivity)]
        exact hsquare
      -- combine
      have hprod_le : ((lowWeightResidues p (Jval C k p)).card : ℝ)
          * ((((X / (M * p ^ (Jval C k p)) : ℕ) : ℝ) + 1))
          ≤ ((lowWeightResidues p (Jval C k p)).card : ℝ)
            * ((((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ (Jval C k p))) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      have hlow_nonneg : 0 ≤ ((lowWeightResidues p (Jval C k p)).card : ℝ) := by positivity
      -- use `low'` to bound product
      have hstep1 : ((lowWeightResidues p (Jval C k p)).card : ℝ)
          * ((((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ (Jval C k p))) + 1)
          ≤ (((19 : ℝ) / 20) ^ (Jval C k p) * (p : ℝ) ^ (Jval C k p))
            * ((((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ (Jval C k p))) + 1) := by
        apply mul_le_mul_of_nonneg_right hlow'
        positivity
      have hstep2 : (((19 : ℝ) / 20) ^ (Jval C k p) * (p : ℝ) ^ (Jval C k p))
          * ((((X : ℝ) / (M : ℝ)) * (1 / (p : ℝ) ^ (Jval C k p))) + 1)
          = ((19 : ℝ) / 20) ^ (Jval C k p) * ((X : ℝ) / (M : ℝ))
            + ((19 : ℝ) / 20) ^ (Jval C k p) * (p : ℝ) ^ (Jval C k p) := by
        field_simp [hpRpos.ne']
      have hpow19_le_one : ((19 : ℝ) / 20) ^ (Jval C k p) ≤ 1 := by
        apply pow_le_one₀ (by norm_num) (by norm_num)
      have hstep3 : ((19 : ℝ) / 20) ^ (Jval C k p) * (p : ℝ) ^ (Jval C k p)
          ≤ Real.sqrt (xval C k) := by
        calc ((19 : ℝ) / 20) ^ (Jval C k p) * (p : ℝ) ^ (Jval C k p)
            ≤ 1 * (p : ℝ) ^ (Jval C k p) :=
              mul_le_mul_of_nonneg_right hpow19_le_one (by positivity)
          _ = (p : ℝ) ^ (Jval C k p) := one_mul _
          _ ≤ Real.sqrt (xval C k) := hpJ_le_sqrt
      -- from hstep1, hstep2, hstep3
      have htmp : ((lowWeightResidues p (Jval C k p)).card : ℝ)
          * ((((X / (M * p ^ (Jval C k p)) : ℕ) : ℝ) + 1))
          ≤ ((19 : ℝ) / 20) ^ (Jval C k p) * ((X : ℝ) / (M : ℝ))
            + Real.sqrt (xval C k) := by
        calc _ ≤ _ := hprod_le
          _ ≤ _ := hstep1
          _ = _ := hstep2
          _ ≤ _ := by linarith [hstep3]
      exact htmp
    have hsum_bound : ∑ p ∈ P, ((Bad2 p).card : ℝ)
        ≤ (X : ℝ) / (M : ℝ) / 128 + ((z + 1 : ℕ) : ℝ) * Real.sqrt (xval C k) := by
      calc ∑ p ∈ P, ((Bad2 p).card : ℝ)
          ≤ ∑ p ∈ P, ((lowWeightResidues p (Jval C k p)).card : ℝ)
              * (((X / (M * p ^ (Jval C k p)) : ℕ) : ℝ) + 1) := hsum
        _ ≤ ∑ p ∈ P, (((19 : ℝ) / 20) ^ (Jval C k p) * ((X : ℝ) / (M : ℝ))
              + Real.sqrt (xval C k)) := Finset.sum_le_sum (fun p hp => hterm p hp)
        _ = ((X : ℝ) / (M : ℝ)) * (∑ p ∈ P, ((19 : ℝ) / 20) ^ (Jval C k p))
              + (P.card : ℝ) * Real.sqrt (xval C k) := by
            rw [Finset.sum_add_distrib]
            have hconst : ∑ p ∈ P, Real.sqrt (xval C k) = (P.card : ℝ) * Real.sqrt (xval C k) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            have hscalar : ∑ p ∈ P,
                (((19 : ℝ) / 20) ^ (Jval C k p) * ((X : ℝ) / (M : ℝ)))
                = (∑ p ∈ P, ((19 : ℝ) / 20) ^ (Jval C k p)) * ((X : ℝ) / (M : ℝ)) := by
              rw [Finset.sum_mul]
            rw [hconst, hscalar]
            ring
        _ ≤ ((X : ℝ) / (M : ℝ)) * (1 / 128) + ((z + 1 : ℕ) : ℝ) * Real.sqrt (xval C k) := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_left hsumW (by positivity)
            · have hPcard : (P.card : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by
                exact_mod_cast card_MediumPrimes_le C k
              apply mul_le_mul_of_nonneg_right hPcard (Real.sqrt_nonneg _)
        _ = (X : ℝ) / (M : ℝ) / 128 + ((z + 1 : ℕ) : ℝ) * Real.sqrt (xval C k) := by ring
    exact le_trans hcard hsum_bound
  -- Combine U1 and U2: card(U1 ∪ U2) < A.card
  have hbad_lt : (U1 ∪ U2).card < A.card := by
    have hunion : ((U1 ∪ U2).card : ℝ) ≤ ((U1.card : ℝ) + (U2.card : ℝ)) := by
      have := Finset.card_union_le U1 U2
      exact_mod_cast this
    have hsum_bound : ((U1.card : ℝ) + (U2.card : ℝ)) ≤
        (X : ℝ) / (M : ℝ) / 64
        + ((k : ℝ) * ((z + 1 : ℕ) : ℝ))
        + ((z + 1 : ℕ) : ℝ) * Real.sqrt (xval C k) := by
      have h1 := hU1_bound
      have h2 := hU2_bound
      linarith
    -- compare each of the three terms with `A.card`
    have hAposR : (0 : ℝ) < (A.card : ℝ) := by
      have hlow : (0 : ℝ) < Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) / 32 := by positivity
      exact lt_of_lt_of_le hlow hA_lower
    have hAmain : (X : ℝ) / (M : ℝ) / 64 ≤ (A.card : ℝ) / 4 := by
      have hA : (X : ℝ) / (16 * (M : ℝ)) ≤ (A.card : ℝ) := by
        have hAcardR' : ((X / (8 * M) : ℕ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcardA
        exact le_trans hq_lower hAcardR'
      have hrew : (X : ℝ) / (M : ℝ) / 64 = (X : ℝ) / (16 * (M : ℝ)) / 4 := by
        have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
        field_simp [hMposR.ne']
        ring
      rw [hrew]
      linarith
    have hAtail1 : (k : ℝ) * ((z + 1 : ℕ) : ℝ) ≤ (A.card : ℝ) / 4 := by
      have hlow := hA_lower
      have hpoly := hpoly1
      have hExp : (k : ℝ) * ((z + 1 : ℕ) : ℝ)
          ≤ Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) / 128 := by
        linarith
      linarith
    have hAtail2 : ((z + 1 : ℕ) : ℝ) * Real.sqrt (xval C k) ≤ (A.card : ℝ) / 4 := by
      have hlow := hA_lower
      have hpoly := hpoly2
      have hExp : ((z + 1 : ℕ) : ℝ) * Real.sqrt (xval C k)
          ≤ Real.exp ((7 : ℝ) * (k : ℝ) / (8 * C)) / 128 := by
        linarith
      linarith
    -- total ≤ 3/4 A < A
    have hltR : ((U1 ∪ U2).card : ℝ) < (A.card : ℝ) := by
      have : ((U1.card : ℝ) + (U2.card : ℝ)) ≤ (A.card : ℝ) * (3 / 4) := by
        linarith
      linarith
    exact_mod_cast hltR
  -- Show U1 ∪ U2 ⊆ A
  have hsubU1 : U1 ⊆ A := by
    intro N hN
    unfold U1 at hN
    obtain ⟨p, hp, hNp⟩ := Finset.mem_biUnion.mp hN
    unfold Bad1 at hNp
    simp only [Finset.mem_filter] at hNp
    exact Finset.mem_filter.mpr ⟨hNp.1, hNp.2.1⟩
  have hsubU2 : U2 ⊆ A := by
    intro N hN
    unfold U2 at hN
    obtain ⟨p, hp, hNp⟩ := Finset.mem_biUnion.mp hN
    unfold Bad2 at hNp
    simp only [Finset.mem_filter] at hNp
    exact Finset.mem_filter.mpr ⟨hNp.1, hNp.2.1⟩
  have hsub : U1 ∪ U2 ⊆ A := by
    intro N hN
    rcases Finset.mem_union.mp hN with h | h
    · exact hsubU1 h
    · exact hsubU2 h
  -- A \ (U1 ∪ U2) nonempty
  have hdiff_nonempty : (A \ (U1 ∪ U2)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hsub]
    exact Nat.sub_pos_of_lt hbad_lt
  obtain ⟨N, hN⟩ := hdiff_nonempty
  rw [Finset.mem_sdiff] at hN
  have hNinA : N ∈ A := hN.1
  have hNnot : N ∉ U1 ∪ U2 := hN.2
  simp only [hAdef, Finset.mem_filter, Finset.mem_Ico] at hNinA
  have hprog : NProgression C k N := by
    exact hNinA.2
  have hG1 : GCond1 C k N := by
    intro p hp hpy hpz
    by_contra hlt
    have hlt' : N % p ^ 3 < k := by omega
    have hpP : p ∈ P := by
      unfold P MediumPrimes
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨⟨hpz, hp⟩, hpy⟩
    have hmemBad : N ∈ Bad1 p := by
      unfold Bad1
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨hNinA.1, hNinA.2, hlt'⟩
    have hmemU : N ∈ U1 := Finset.mem_biUnion.mpr ⟨p, hpP, hmemBad⟩
    exact hNnot (Finset.mem_union_left U2 hmemU)
  have hG2 : GCond2 C k N := by
    intro p hp hpy hpz
    by_contra hlt
    have hlt' : digitWeight p (Jval C k p) N
        < (3 : ℝ) * (Jval C k p : ℝ) / 20 := lt_of_not_ge hlt
    have hpP : p ∈ P := by
      unfold P MediumPrimes
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨⟨hpz, hp⟩, hpy⟩
    have hmodlt : N % p ^ (Jval C k p) < p ^ (Jval C k p) :=
      Nat.mod_lt _ (pow_pos hp.pos _)
    have hmemS : N % p ^ (Jval C k p) ∈ lowWeightResidues p (Jval C k p) := by
      unfold lowWeightResidues
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hmodlt, ?_⟩
      rw [← digitWeight_mod_pow hp.pos]
      exact hlt'
    have hmemBad : N ∈ Bad2 p := by
      unfold Bad2
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨hNinA.1, hNinA.2, hmemS⟩
    have hmemU : N ∈ U2 := Finset.mem_biUnion.mpr ⟨p, hpP, hmemBad⟩
    exact hNnot (Finset.mem_union_right U1 hmemU)
  refine ⟨N, hNinA.1.1, hNinA.1.2, hprog, hG1, hG2⟩

end Erdos728
