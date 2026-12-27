import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Parameters (Table 1 of the small-prime paper)

All quantities are functions of the fixed constants `0 < C₁ < C₂`, `0 < ε < 1/2`
and of the running integer `k`.

| symbol | value |
|---|---|
| `C` | `(C₁ + C₂)/2` |
| `η` | `ε/2 + 1/4` |
| `ε₀` | `1/(1000 C)` |
| `x` | `e^{k/C}` |
| `y` | `ε₀ k` |
| `z` | `k^4` |
| `λ_p` | `⌈log(k+1)/log p⌉` |
| `J_p` | `⌊(k/C)/(2 log p)⌋` |
| `M` | `∏_{p ≤ y prime} p^{λ_p}` |

The proofs of the size estimate for `M` (Lemma 10) live in the counting
modules, not here; this file only fixes the notation.
-/

namespace Erdos728

/-- `C = (C₁ + C₂)/2` : target ratio `k / log n`. -/
noncomputable def Cbar (C₁ C₂ : ℝ) : ℝ := (C₁ + C₂) / 2

/-- `η = ε/2 + 1/4` : centrality parameter (`ε < η < 1/2`). -/
noncomputable def eta (ε : ℝ) : ℝ := ε / 2 + 1 / 4

/-- `ε₀ = 1/(1000 C)` : small-prime cutoff ratio. -/
noncomputable def eps0 (C : ℝ) : ℝ := 1 / (1000 * C)

/-- `x = exp(k/C)` : scale of `N`. -/
noncomputable def xval (C : ℝ) (k : ℕ) : ℝ := Real.exp ((k : ℝ) / C)

/-- `y = ε₀ k` : small / medium prime boundary. -/
noncomputable def yval (C : ℝ) (k : ℕ) : ℝ := eps0 C * (k : ℝ)

/-- `z = k⁴` : medium / large prime boundary. -/
def zval (k : ℕ) : ℕ := k ^ 4

/-- `λ_p = ⌈log(k+1)/log p⌉` for `p ≤ y` (so `k < p^{λ_p} ≤ p (k+1)`). -/
noncomputable def lam (k p : ℕ) : ℕ :=
  Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log (p : ℝ))

/-- `J_p = ⌊(k/C)/(2 log p)⌋ = ⌊log x / (2 log p)⌋` for `y < p ≤ z`:
the base-`p` digit window (`p^{J_p} ≤ x`). -/
noncomputable def Jval (C : ℝ) (k p : ℕ) : ℕ :=
  Nat.floor (((k : ℝ) / C) / (2 * Real.log (p : ℝ)))

/-- The engineering modulus `M = ∏_{p ≤ y, p prime} p^{λ_p}`. -/
noncomputable def modulus (C : ℝ) (k : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (Nat.floor (yval C k) + 1)).filter Nat.Prime, p ^ (lam k p)

end Erdos728