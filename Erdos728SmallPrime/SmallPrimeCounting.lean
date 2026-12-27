import Erdos728SmallPrime.Counting

/-!
# Small-prime counting: sieve-type progression transfer

This is the "different route" core module of the small-prime formalization.

Paper correspondence:

* `card_progCount_le` is a general form of **Lemma 12 of the small-prime paper**
  ("Progression transfer"): among integers in an interval of length `L` that lie
  in one fixed residue class modulo `M`, the condition `N mod q ∈ S` (with
  `gcd(M, q) = 1`) holds for at most `|S| * (L / (M * q) + 1)` values.
  The paper's proof is: by the Chinese Remainder Theorem the two congruences cut
  out `|S|` residue classes modulo `M * q`; then apply Lemma 5 to the interval.
  Our proof of the "at most one class per `s ∈ S`" step avoids the CRT entirely:
  if two integers `x, y` satisfy both `x ≡ y ≡ a (mod M)` and `x ≡ y ≡ s (mod q)`
  then `M ∣ x - y` and `q ∣ x - y`, hence `M * q ∣ x - y` by coprimality
  (`Nat.Coprime.mul_dvd_of_dvd_of_dvd`), so the fibre over `s` is contained in a
  single residue class modulo `M * q`, and Lemma 5 (`card_filter_Ico_mod_le`)
  bounds its size.

* `progressionTransfer_sieve` is the paper's Lemma 12 in the exact range form
  `N ∈ [x, 2x]`, `N ≡ -1 (mod M)`.

These statements have no counterpart in the higher-power carry-compensation
formalization: they are sieve/counting statements about residue classes, not
`p`-adic carry statements.
-/

namespace Erdos728

/-- `progCount M q a lo hi S` is the number of `N ∈ [lo, hi)` such that
`N ≡ a (mod M)` and `N mod q ∈ S`. -/
def progCount (M q a lo hi : ℕ) (S : Finset ℕ) : ℕ :=
  ((Finset.Ico lo hi).filter fun N => N % M = a % M ∧ N % q ∈ S).card

/-- **Lemma 12 of the small-prime paper (Progression transfer, general form)**.
Let `gcd(M, q) = 1`.  Among the integers `N ∈ [lo, hi)` in a fixed residue
class modulo `M`, the condition `N mod q ∈ S` holds for at most
`|S| * ((hi - lo) / (M * q) + 1)` values of `N`. -/
theorem card_progCount_le (M q a lo hi : ℕ) (hM : 0 < M) (hq : 0 < q)
    (hcop : Nat.Coprime M q) (S : Finset ℕ) :
    progCount M q a lo hi S ≤ S.card * ((hi - lo) / (M * q) + 1) := by
  classical
  have hMq : 0 < M * q := Nat.mul_pos hM hq
  set T := (Finset.Ico lo hi).filter (fun N => N % M = a % M ∧ N % q ∈ S) with hT
  -- the fibre of `T` over a fixed residue `s ∈ S`
  set Fib : ℕ → Finset ℕ :=
    fun s => (Finset.Ico lo hi).filter (fun N => N % M = a % M ∧ N % q = s) with hFib
  -- Step 1: each fibre is contained in a single residue class modulo `M * q`
  have hfib : ∀ s : ℕ, (Fib s).card ≤ (hi - lo) / (M * q) + 1 := by
    intro s
    rcases (Fib s).eq_empty_or_nonempty with hempty | hne
    · rw [hempty]
      exact Nat.zero_le _
    have hprop : ∀ x ∈ Fib s, lo ≤ x ∧ x < hi ∧ x % M = a % M ∧ x % q = s := by
      intro x hx
      simp only [hFib, Finset.mem_filter, Finset.mem_Ico] at hx
      exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
    set a0 := (Fib s).min' hne with ha0def
    have ha0 : a0 ∈ Fib s := Finset.min'_mem _ hne
    have hleA : ∀ x ∈ Fib s, a0 ≤ x := fun x hx => Finset.min'_le _ x hx
    have ha0p := hprop a0 ha0
    -- every element of the fibre is congruent to `a0` modulo `M * q`
    have hdvd : ∀ x ∈ Fib s, M * q ∣ x - a0 := by
      intro x hx
      have hxp := hprop x hx
      have h1 : M ∣ x - a0 :=
        Nat.dvd_of_mod_eq_zero
          (Nat.sub_mod_eq_zero_of_mod_eq (by rw [hxp.2.2.1, ha0p.2.2.1]))
      have h2 : q ∣ x - a0 :=
        Nat.dvd_of_mod_eq_zero
          (Nat.sub_mod_eq_zero_of_mod_eq (by rw [hxp.2.2.2, ha0p.2.2.2]))
      exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
    have hinj : Set.InjOn (fun x : ℕ => (x - a0) / (M * q)) ((Fib s : Finset ℕ) : Set ℕ) := by
      intro x hx y hy hxy
      have hxp := hprop x hx
      have hyp := hprop y hy
      have hxle : a0 ≤ x := hleA x hx
      have hyle : a0 ≤ y := hleA y hy
      change (x - a0) / (M * q) = (y - a0) / (M * q) at hxy
      have hx0 : (x - a0) % (M * q) = 0 :=
        Nat.mod_eq_zero_of_dvd (hdvd x hx)
      have hy0 : (y - a0) % (M * q) = 0 :=
        Nat.mod_eq_zero_of_dvd (hdvd y hy)
      have hxdecomp : x = a0 + (M * q) * ((x - a0) / (M * q)) := by
        have h1 : (M * q) * ((x - a0) / (M * q)) + (x - a0) % (M * q) = x - a0 :=
          Nat.div_add_mod _ _
        rw [hx0] at h1
        omega
      have hydecomp : y = a0 + (M * q) * ((y - a0) / (M * q)) := by
        have h1 : (M * q) * ((y - a0) / (M * q)) + (y - a0) % (M * q) = y - a0 :=
          Nat.div_add_mod _ _
        rw [hy0] at h1
        omega
      rw [hxdecomp, hydecomp, hxy]
    have hcard1 : (Fib s).card =
        ((Fib s).image (fun x : ℕ => (x - a0) / (M * q))).card :=
      (Finset.card_image_iff.mpr hinj).symm
    have hsub : (Fib s).image (fun x : ℕ => (x - a0) / (M * q)) ⊆
        Finset.range ((hi - lo) / (M * q) + 1) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have hxp := hprop x hx
      have hxle : a0 ≤ x := hleA x hx
      rw [Finset.mem_range]
      have hxle' : x - a0 ≤ hi - lo := by omega
      calc (x - a0) / (M * q) ≤ (hi - lo) / (M * q) := Nat.div_le_div_right hxle'
        _ < (hi - lo) / (M * q) + 1 := Nat.lt_succ_self _
    calc (Fib s).card = ((Fib s).image (fun x : ℕ => (x - a0) / (M * q))).card := hcard1
      _ ≤ (Finset.range ((hi - lo) / (M * q) + 1)).card := Finset.card_le_card hsub
      _ = (hi - lo) / (M * q) + 1 := Finset.card_range _
  -- Step 2: `T` is covered by the fibres over `s ∈ S`
  have hcov : T ⊆ S.biUnion Fib := by
    intro N hN
    simp only [hT, Finset.mem_filter] at hN
    exact Finset.mem_biUnion.mpr
      ⟨N % q, hN.2.2, by
        simp only [hFib, Finset.mem_filter]
        exact ⟨hN.1, hN.2.1, trivial⟩⟩
  calc T.card ≤ (S.biUnion Fib).card := Finset.card_le_card hcov
    _ ≤ ∑ s ∈ S, (Fib s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ S, ((hi - lo) / (M * q) + 1) := Finset.sum_le_sum fun s _ => hfib s
    _ = S.card * ((hi - lo) / (M * q) + 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- **Lemma 12 of the small-prime paper** in the exact range form used for
Proposition 13: integers `N ∈ [x, 2x]` with `N ≡ -1 (mod M)` and
`N mod q ∈ S`, with `gcd(M, q) = 1`, number at most `|S| * (x / (M * q) + 1)`. -/
theorem progressionTransfer_sieve (M q x : ℕ) (hM : 0 < M) (hq : 0 < q)
    (hcop : Nat.Coprime M q) (S : Finset ℕ) :
    ((Finset.Ico x (2 * x)).filter fun N => N % M = (M - 1) % M ∧ N % q ∈ S).card
      ≤ S.card * (x / (M * q) + 1) := by
  have h := card_progCount_le M q (M - 1) x (2 * x) hM hq hcop S
  have hlen : 2 * x - x = x := by omega
  simp only [progCount, hlen] at h
  exact h

end Erdos728