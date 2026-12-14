import Mathlib

def wishpool_target_prop : Prop := (
let F : (ℕ → ℕ) → ℝ → ℕ → ENat :=
  fun a X k => {i : ℕ | (((Finset.range k).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X}.encard
∃ (a : ℕ → ℕ) (c X₀ : ℝ),
  0 < a 0 ∧ StrictMono a ∧ 0 < c ∧ 1 < X₀ ∧
    ∀ X : ℝ, X₀ ≤ X →
      (c * X ^ (1 / 3 : ℝ) * Real.log X).toEReal < (F a X 3 : EReal)
)
