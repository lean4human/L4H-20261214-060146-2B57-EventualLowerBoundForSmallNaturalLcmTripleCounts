/-
Adapted from the work of Kenta Kitamura at
https://github.com/KitaKen1/erdos-873-lean/tree/44cbf183239517795522bd3f18124b08c095cc6d/lean
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.
Changes prepare names and source for the Lean4Human verifier.
-/

import Kitamura873.LocalLog
import Mathlib.Tactic

/-!
The two-step telescoping sum used after the local logarithmic estimate.
The finite interval endpoint is kept explicit; selecting the maximal valid
window index is a separate (order-theoretic) task.
-/

open Finset

namespace Erdos873

theorem sum_two_step_sub (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range m, (g (i + 2) - g i) =
      g m + g (m + 1) - g 0 - g 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [sum_range_succ, ih]
      ring

theorem finite_log_gap_bound {a : ℕ → ℕ} (ha : ∀ i, 0 < a i)
    (hmono : Monotone a) (N m : ℕ) (hN : 0 < N)
    (hendpoint : a (m + 1) ≤ N ^ 3) :
    ∑ i ∈ range m,
        (Real.log (a (i + 2) : ℝ) - Real.log (a i : ℝ)) ≤
      6 * Real.log (N : ℝ) := by
  have ha_m : (a m : ℝ) ≤ (N ^ 3 : ℕ) := by
    exact_mod_cast (hmono (Nat.le_succ m)).trans hendpoint
  have ha_m1 : (a (m + 1) : ℝ) ≤ (N ^ 3 : ℕ) := by
    exact_mod_cast hendpoint
  have hlog_m : Real.log (a m : ℝ) ≤ Real.log (N ^ 3 : ℕ) := by
    exact Real.log_le_log (by exact_mod_cast (ha m)) ha_m
  have hlog_m1 : Real.log (a (m + 1) : ℝ) ≤ Real.log (N ^ 3 : ℕ) := by
    exact Real.log_le_log (by exact_mod_cast (ha (m + 1))) ha_m1
  have hlog0 : 0 ≤ Real.log (a 0 : ℝ) := by
    apply Real.log_nonneg
    have ha0 : 1 ≤ a 0 :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (ha 0))
    exact_mod_cast ha0
  have hlog1 : 0 ≤ Real.log (a 1 : ℝ) := by
    apply Real.log_nonneg
    have ha1 : 1 ≤ a 1 :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (ha 1))
    exact_mod_cast ha1
  have hpow : Real.log (N ^ 3 : ℕ) = 3 * Real.log (N : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  calc
    ∑ i ∈ range m,
        (Real.log (a (i + 2) : ℝ) - Real.log (a i : ℝ)) =
      Real.log (a m : ℝ) + Real.log (a (m + 1) : ℝ) -
        Real.log (a 0 : ℝ) - Real.log (a 1 : ℝ) := by
      simpa using (sum_two_step_sub (fun i => Real.log (a i : ℝ)) m)
    _ ≤ 2 * Real.log (N ^ 3 : ℕ) := by linarith
    _ = 6 * Real.log (N : ℝ) := by rw [hpow]; ring


end Erdos873
