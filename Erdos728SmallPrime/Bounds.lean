import Erdos728SmallPrime.ModulusBound
import Erdos728SmallPrime.DigitCount
import Erdos728SmallPrime.Asymptotics

/-!
# Small auxiliary bounds for the small-prime counting modules

* a telescoping bound on `∑ p^{-3}` over primes above `m`;
* the number of low-weight residue classes modulo `p^J` (Lemma 8 in residue
  form);
* coprimality of the modulus `M` with prime powers above the small-prime
  cutoff.
-/

namespace Erdos728

open Finset Real

/-- Elementary inequality `1/n^3 ≤ 1/(n-1)^2 - 1/n^2` for `n ≥ 2`. -/
lemma inv_cube_le_sub_inv_sq {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / (n : ℝ) ^ 3
      ≤ 1 / (((n - 1 : ℕ) : ℝ) ^ 2) - 1 / (n : ℝ) ^ 2 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  rw [hsub]
  have hnpos : 0 < (n : ℝ) := by linarith
  have hn1pos : 0 < (n : ℝ) - 1 := by linarith
  field_simp [hnpos.ne', hn1pos.ne']
  ring_nf
  nlinarith [sq_nonneg ((n : ℝ) - 1), sq_nonneg ((n : ℝ))]

/-- Telescoping bound `∑_{n=m}^{N-1} n^{-3} ≤ (m-1)^{-2}` for `m ≥ 2`. -/
lemma sum_inv_cube_Ico_le (m N : ℕ) (hm : 2 ≤ m) :
    ∑ n ∈ Finset.Ico m N, (1 : ℝ) / (n : ℝ) ^ 3
      ≤ 1 / (((m - 1 : ℕ) : ℝ) ^ 2) := by
  have hstrong : ∀ N', m ≤ N' →
      ∑ n ∈ Finset.Ico m N', (1 : ℝ) / (n : ℝ) ^ 3
        ≤ 1 / (((m - 1 : ℕ) : ℝ) ^ 2) - 1 / (((N' - 1 : ℕ) : ℝ) ^ 2) := by
    intro N' hN'
    induction N', hN' using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
        have hsplit : Finset.Ico m (N + 1) = Finset.Ico m N ∪ {N} := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
          omega
        have hnot : N ∉ Finset.Ico m N := by simp
        rw [hsplit, Finset.sum_union (by
          rw [Finset.disjoint_singleton_right]; exact hnot), Finset.sum_singleton]
        have hstep : (1 : ℝ) / (N : ℝ) ^ 3
            ≤ 1 / (((N - 1 : ℕ) : ℝ) ^ 2) - 1 / ((N : ℝ) ^ 2) := by
          exact inv_cube_le_sub_inv_sq (by omega)
        have hNsucc : N + 1 - 1 = N := by omega
        rw [hNsucc]
        have hcancel : 1 / (((m - 1 : ℕ) : ℝ) ^ 2) - 1 / (((N - 1 : ℕ) : ℝ) ^ 2)
            + (1 / (((N - 1 : ℕ) : ℝ) ^ 2) - 1 / ((N : ℝ) ^ 2))
            = 1 / (((m - 1 : ℕ) : ℝ) ^ 2) - 1 / ((N : ℝ) ^ 2) := by ring
        linarith
  by_cases hNm : m ≤ N
  · have h := hstrong N hNm
    have hnonneg : 0 ≤ 1 / (((N - 1 : ℕ) : ℝ) ^ 2) := by positivity
    linarith
  · have hempty : Finset.Ico m N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

/-- Sum of `p^{-3}` over primes `p ≥ m` up to `N`. -/
lemma sum_inv_cube_primesLE_le {m N : ℕ} (hm : 2 ≤ m) :
    ∑ p ∈ (Nat.primesLE N).filter (fun p => m ≤ p), (1 : ℝ) / (p : ℝ) ^ 3
      ≤ 1 / (((m - 1 : ℕ) : ℝ) ^ 2) := by
  classical
  have hsub : (Nat.primesLE N).filter (fun p => m ≤ p) ⊆ Finset.Ico m (N + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hp
    simp only [Finset.mem_Ico]
    omega
  have hnonneg : ∀ x ∈ Finset.Ico m (N + 1),
      0 ≤ (1 : ℝ) / (x : ℝ) ^ 3 := by intro x _; positivity
  calc ∑ p ∈ (Nat.primesLE N).filter (fun p => m ≤ p), (1 : ℝ) / (p : ℝ) ^ 3
      ≤ ∑ x ∈ Finset.Ico m (N + 1), (1 : ℝ) / (x : ℝ) ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnonneg x hx)
    _ ≤ 1 / (((m - 1 : ℕ) : ℝ) ^ 2) := sum_inv_cube_Ico_le m (N + 1) hm

/-- **Lemma 8 in residue form**: the number of residues `r < p^J` whose digit
weight is `< 3J/20` is at most `(19/20)^J p^J`. -/
lemma card_residue_lowWeight_le {p J : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    (((Finset.range (p ^ J)).filter fun r =>
        digitWeight p J r < (3 : ℝ) * (J : ℝ) / 20).card : ℝ)
      ≤ ((19 : ℝ) / 20) ^ J * (p : ℝ) ^ J := by
  classical
  set A := (Finset.range (p ^ J)).filter fun r =>
    digitWeight p J r < (3 : ℝ) * (J : ℝ) / 20 with hA
  set B := (Finset.univ : Finset (Fin J → Fin p)).filter
    fun v => vecWeight p J v < (3 : ℝ) * (J : ℝ) / 20 with hB
  have hsub : A.image (fun r => digitsVec p J r hp.pos) ⊆ B := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    simp only [hA, Finset.mem_filter, Finset.mem_range] at hr
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [vecWeight_digitsVec p J r hp.pos]
    exact hr.2
  have hinj : Set.InjOn (fun r => digitsVec p J r hp.pos) (A : Set ℕ) := by
    intro r hr s hs h
    have hr' : r ∈ A := hr
    have hs' : s ∈ A := hs
    rw [hA] at hr' hs'
    simp only [Finset.mem_filter, Finset.mem_range] at hr' hs'
    exact digitsVec_inj p hp.pos J hr'.1 hs'.1 h
  have hcard : A.card = (A.image (fun r => digitsVec p J r hp.pos)).card :=
    (Finset.card_image_of_injOn hinj).symm
  have hle : A.card ≤ B.card := by
    rw [hcard]
    exact Finset.card_le_card hsub
  have hleR : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hle
  exact hleR.trans (lowWeight_count_le hp hp11)

/-- A prime strictly above `⌊y⌋` does not divide the engineering modulus `M`. -/
lemma prime_not_dvd_modulus {C : ℝ} {k p : ℕ} (hp : p.Prime)
    (hpy : Nat.floor (yval C k) < p) : ¬ p ∣ modulus C k := by
  classical
  unfold modulus
  have hnot : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ q ≤ Nat.floor (yval C k)) →
      ¬ p ∣ ∏ q ∈ s, q ^ lam k q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _ h
        simp at h
        exact hp.ne_one h
    | insert a s ha ih =>
        intro hs hdiv
        rw [Finset.prod_insert ha] at hdiv
        rcases hp.dvd_mul.mp hdiv with h | h
        · have hpa : p ∣ a := hp.dvd_of_dvd_pow h
          have ha_info := hs a (Finset.mem_insert_self a s)
          have hEq : p = a := (Nat.prime_dvd_prime_iff_eq hp ha_info.1).mp hpa
          omega
        · exact ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) h
  apply hnot
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_range] at hq
  exact ⟨hq.2, by omega⟩

/-- The engineering modulus is coprime to any prime power at a prime above
the small-prime cutoff. -/
lemma coprime_modulus_prime_pow {C : ℝ} {k p e : ℕ} (hp : p.Prime)
    (hpy : Nat.floor (yval C k) < p) :
    Nat.Coprime (modulus C k) (p ^ e) := by
  have hnot : ¬ p ∣ modulus C k := prime_not_dvd_modulus hp hpy
  have hcop : Nat.Coprime p (modulus C k) :=
    (hp.coprime_iff_not_dvd).mpr hnot
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; simp
  · rw [Nat.coprime_comm, Nat.coprime_pow_left_iff he]
    exact hcop

end Erdos728
