/-
Adapted from the work of Kenta Kitamura at
https://github.com/KitaKen1/erdos-873-lean/tree/44cbf183239517795522bd3f18124b08c095cc6d/lean
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.
Changes prepare names and source for the Lean4Human verifier.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The local logarithmic estimate used by the integral-free proof of the
supplementary question around Erdős problem #873.

This file deliberately isolates the analytic part from the LCM arithmetic.
-/

open Finset

namespace Erdos873

/-- For positive `a ≤ c`, the symmetric relative gap is bounded by the log gap.

The proof reuses the first term of mathlib's Taylor lower bound for
`(1 / 2) * log ((1 + x) / (1 - x))`, with `x = (c - a) / (c + a)`.
-/
theorem two_mul_sub_div_add_le_log_sub_log {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    2 * (c - a) / (a + c) ≤ Real.log c - Real.log a := by
  let x : ℝ := (c - a) / (c + a)
  have hc : 0 < c := ha.trans_le hac
  have hsum : 0 < c + a := add_pos hc ha
  have hsum' : 0 < a + c := add_pos ha hc
  have hx0 : 0 ≤ x := by
    dsimp [x]
    exact div_nonneg (sub_nonneg.mpr hac) hsum.le
  have hx1 : x < 1 := by
    dsimp [x]
    rw [div_lt_one hsum]
    linarith
  have hTaylor := Real.sum_range_le_log_div hx0 hx1 1
  norm_num at hTaylor
  have hratio : (1 + x) / (1 - x) = c / a := by
    dsimp [x]
    field_simp [ha.ne', hc.ne', hsum.ne', hsum'.ne']
    ring
  rw [hratio, Real.log_div hc.ne' ha.ne'] at hTaylor
  dsimp [x] at hTaylor
  rw [add_comm c a] at hTaylor
  calc
    2 * (c - a) / (a + c) = 2 * ((c - a) / (a + c)) := by ring
    _ ≤ Real.log c - Real.log a := by linarith [hTaylor]


end Erdos873
