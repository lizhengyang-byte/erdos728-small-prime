import Erdos728SmallPrime.Valuation

/-!
# Counting tools: an interval meets a residue class sparsely

Paper correspondence: `card_filter_Ico_mod_le` is Lemma 5 of the small-prime
paper ("an interval of `L` consecutive integers meets a residue class mod `q`
in at most `L / q + 1` points").  `card_filter_Ico_mod_mem_le` is its
`|S|`-residue-classes form as stated in the paper.

These are elementary counting facts, used by the small-prime route for the
medium- and large-prime exclusions; they are independent of any carry
predicate machinery.
-/

namespace Erdos728

/-- **Lemma 5 of the small-prime paper** (single residue class): an interval
`[lo, hi)` of `hi - lo` consecutive integers meets the residue class
`t mod q` in at most `(hi - lo) / q + 1` points. -/
theorem card_filter_Ico_mod_le (q lo hi t : ℕ) (hq : 0 < q) :
    ((Finset.Ico lo hi).filter fun x => x % q = t % q).card ≤ (hi - lo) / q + 1 := by
  classical
  set A := (Finset.Ico lo hi).filter (fun x => x % q = t % q) with hA
  rcases A.eq_empty_or_nonempty with hempty | hne
  · rw [hempty]
    exact Nat.zero_le _
  have hprop : ∀ x ∈ A, lo ≤ x ∧ x < hi ∧ x % q = t % q := by
    intro x hx
    simp only [hA, Finset.mem_filter, Finset.mem_Ico] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  -- the anchor is the *least* element of `A`, so that every `x ∈ A` satisfies `a0 ≤ x`
  set a0 := A.min' hne with ha0def
  have ha0 : a0 ∈ A := Finset.min'_mem A hne
  have hleA : ∀ x ∈ A, a0 ≤ x := fun x hx => Finset.min'_le A x hx
  have ha0p : lo ≤ a0 ∧ a0 < hi ∧ a0 % q = t % q := hprop a0 ha0
  have hinj : Set.InjOn (fun x : ℕ => (x - a0) / q) (A : Set ℕ) := by
    intro x hx y hy hxy
    have hxp := hprop x hx
    have hyp := hprop y hy
    have hxle : a0 ≤ x := hleA x hx
    have hyle : a0 ≤ y := hleA y hy
    change (x - a0) / q = (y - a0) / q at hxy
    have hx0 : (x - a0) % q = 0 :=
      Nat.sub_mod_eq_zero_of_mod_eq (by rw [hxp.2.2, ha0p.2.2])
    have hy0 : (y - a0) % q = 0 :=
      Nat.sub_mod_eq_zero_of_mod_eq (by rw [hyp.2.2, ha0p.2.2])
    have hxdecomp : x = a0 + q * ((x - a0) / q) := by
      have h1 : q * ((x - a0) / q) + (x - a0) % q = x - a0 := Nat.div_add_mod _ _
      rw [hx0] at h1
      omega
    have hydecomp : y = a0 + q * ((y - a0) / q) := by
      have h1 : q * ((y - a0) / q) + (y - a0) % q = y - a0 := Nat.div_add_mod _ _
      rw [hy0] at h1
      omega
    rw [hxdecomp, hydecomp, hxy]
  have hcard1 : A.card = (A.image (fun x : ℕ => (x - a0) / q)).card :=
    (Finset.card_image_iff.mpr hinj).symm
  have hsub : A.image (fun x : ℕ => (x - a0) / q) ⊆
      Finset.range ((hi - lo) / q + 1) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    have hxp := hprop x hx
    rw [Finset.mem_range]
    have hxle : x - a0 ≤ hi - lo := by omega
    calc (x - a0) / q ≤ (hi - lo) / q := Nat.div_le_div_right hxle
      _ < (hi - lo) / q + 1 := Nat.lt_succ_self _
  calc A.card = (A.image (fun x : ℕ => (x - a0) / q)).card := hcard1
    _ ≤ (Finset.range ((hi - lo) / q + 1)).card := Finset.card_le_card hsub
    _ = (hi - lo) / q + 1 := Finset.card_range _

/-- **Lemma 5 of the small-prime paper** (`|S|` residue classes form): an
interval `[lo, hi)` meets at most `|S|` residue classes mod `q` in at most
`|S| * ((hi - lo) / q + 1)` points in total. -/
theorem card_filter_Ico_mod_mem_le (q lo hi : ℕ) (hq : 0 < q) (S : Finset ℕ) :
    ((Finset.Ico lo hi).filter fun x => x % q ∈ S).card
      ≤ S.card * ((hi - lo) / q + 1) := by
  classical
  set T := (Finset.Ico lo hi).filter (fun x => x % q ∈ S) with hT
  -- each residue class `y ∈ S` contributes at most the single-class bound
  have hclass : ∀ y ∈ S,
      ((Finset.Ico lo hi).filter fun x => x % q = y).card ≤ (hi - lo) / q + 1 := by
    intro y _
    by_cases hy : y < q
    · have : ((Finset.Ico lo hi).filter fun x => x % q = y).card
          = ((Finset.Ico lo hi).filter fun x => x % q = y % q).card := by
        congr 1
        apply Finset.ext
        intro x
        simp only [Finset.mem_filter, Nat.mod_eq_of_lt hy]
      rw [this]
      exact card_filter_Ico_mod_le q lo hi y hq
    · have hempty : (Finset.Ico lo hi).filter (fun x => x % q = y) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        simp only [Finset.mem_filter] at hx
        have hxq : x % q < q := Nat.mod_lt _ hq
        omega
      rw [hempty]
      exact Nat.zero_le _
  -- `T` is covered by the union of these residue classes over `y ∈ S`
  have hcov : T ⊆ S.biUnion (fun y => (Finset.Ico lo hi).filter fun x => x % q = y) := by
    intro x hx
    simp only [hT, Finset.mem_filter] at hx
    exact Finset.mem_biUnion.mpr ⟨x % q, hx.2, by simp [hx.1, Finset.mem_filter]⟩
  calc T.card ≤ (S.biUnion (fun y => (Finset.Ico lo hi).filter fun x => x % q = y)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ y ∈ S, ((Finset.Ico lo hi).filter fun x => x % q = y).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ S, ((hi - lo) / q + 1) := Finset.sum_le_sum hclass
    _ = S.card * ((hi - lo) / q + 1) := by rw [Finset.sum_const, smul_eq_mul]

end Erdos728