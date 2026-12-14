/-
Adapted from the work of Kenta Kitamura at
https://github.com/KitaKen1/erdos-873-lean/tree/44cbf183239517795522bd3f18124b08c095cc6d/lean
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.
Changes prepare names and source for the Lean4Human verifier.
-/

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
Finite reciprocal identities for the integral-free proof of the supplementary
question around Erdős problem #873.

The statements are independent of LCMs: `r` is the first integer time at which
one window is counted.
-/

open Finset

namespace Erdos873

/-- The elementary reciprocal difference used in the telescoping sum. -/
theorem reciprocal_step (x : ℝ) (hx : 0 < x) :
    1 / (x * (x + 1)) = 1 / x - 1 / (x + 1) := by
  field_simp
  ring

/-- A window arriving at positive time `r` has total charge `1 / r` through
time `N`: a terminal charge `1 / N`, plus all preceding step charges. -/
theorem one_window_charge (r N : ℕ) (hr : 0 < r) (hrN : r ≤ N) :
    1 / (N : ℝ) +
        ∑ n ∈ Ico r N, 1 / ((n : ℝ) * ((n : ℝ) + 1)) =
      1 / (r : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrN
  induction m with
  | zero => simp
  | succ m ih =>
      rw [← Nat.add_assoc]
      rw [sum_Ico_succ_top (by omega : r ≤ r + m)]
      rw [reciprocal_step]
      · have hih := ih (by omega : r ≤ r + m)
        push_cast at hih ⊢
        linarith
      · exact_mod_cast (by omega : 0 < r + m)

/-- Summing the one-window identity over a finite family.  This is the stage
immediately before exchanging the order of summation to obtain the counting
function `B(n)`.
-/
theorem finite_window_charge {ι : Type*} (s : Finset ι) (r : ι → ℕ) (N : ℕ)
    (hr : ∀ i ∈ s, 0 < r i) (hrN : ∀ i ∈ s, r i ≤ N) :
    ∑ i ∈ s, 1 / (r i : ℝ) =
      ∑ i ∈ s, (1 / (N : ℝ) +
        ∑ n ∈ Ico (r i) N, 1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
  apply sum_congr rfl
  intro i hi
  exact (one_window_charge (r i) N (hr i hi) (hrN i hi)).symm


end Erdos873
