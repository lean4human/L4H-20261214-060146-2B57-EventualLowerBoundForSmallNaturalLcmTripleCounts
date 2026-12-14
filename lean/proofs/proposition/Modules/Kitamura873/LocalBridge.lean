/-
Adapted from the work of Kenta Kitamura at
https://github.com/KitaKen1/erdos-873-lean/tree/44cbf183239517795522bd3f18124b08c095cc6d/lean
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.
Changes prepare names and source for the Lean4Human verifier.
-/

import Kitamura873.Arrival
import Kitamura873.LocalLog

/-!
Bridge from the integer LCM estimate to the real reciprocal/log estimate.

The arrival time `r` is kept explicit here.  A later file can instantiate it
with the least natural satisfying `L < r^3`.
-/

namespace Erdos873

/-- If the window LCM is below `r³`, its reciprocal arrival cost is controlled
by the symmetric endpoint gap. -/
theorem one_div_le_two_gap_div_add {a b c r : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hr : 0 < r)
    (hL : tripleLcm a b c < r ^ 3) :
    (1 : ℝ) / r ≤ 2 * (c - a : ℕ) / (a + c : ℕ) := by
  have hgap : 0 < c - a := Nat.sub_pos_of_lt (hab.trans hbc)
  have hcubic := add_cube_le_eight_lcm_mul_gap_cube ha hab hbc
  have hmul :
      8 * tripleLcm a b c * (c - a) ^ 3 < 8 * r ^ 3 * (c - a) ^ 3 := by
    gcongr
  have hpow : (a + c) ^ 3 < (2 * r * (c - a)) ^ 3 := by
    calc
      (a + c) ^ 3 ≤ 8 * tripleLcm a b c * (c - a) ^ 3 := hcubic
      _ < 8 * r ^ 3 * (c - a) ^ 3 := hmul
      _ = (2 * r * (c - a)) ^ 3 := by ring
  have hlinear : a + c < 2 * r * (c - a) :=
    (Nat.pow_lt_pow_iff_left (by norm_num : 3 ≠ 0)).mp hpow
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hacR : (0 : ℝ) < a + c := by positivity
  rw [Nat.cast_add, Nat.cast_sub (hab.trans hbc).le]
  apply (div_le_div_iff₀ hrR hacR).2
  norm_num only [one_mul]
  calc
    (a : ℝ) + c = ((a + c : ℕ) : ℝ) := by norm_num
    _ ≤ ((2 * r * (c - a) : ℕ) : ℝ) := by exact_mod_cast hlinear.le
    _ = 2 * ((c : ℝ) - a) * r := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (hab.trans hbc).le]
      ring

/-- The complete local estimate needed before summing over windows. -/
theorem one_div_le_log_gap {a b c r : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hr : 0 < r)
    (hL : tripleLcm a b c < r ^ 3) :
    (1 : ℝ) / r ≤ Real.log c - Real.log a := by
  calc
    (1 : ℝ) / r ≤ 2 * (c - a : ℕ) / (a + c : ℕ) :=
      one_div_le_two_gap_div_add ha hab hbc hr hL
    _ = 2 * ((c : ℝ) - a) / ((a : ℝ) + c) := by
      rw [Nat.cast_sub (hab.trans hbc).le]
      norm_num
    _ ≤ Real.log c - Real.log a :=
      two_mul_sub_div_add_le_log_sub_log (by exact_mod_cast ha) (by exact_mod_cast (hab.trans hbc).le)

/-- The same local estimate with the canonical least arrival time. -/
theorem arrival_inv_le_log_gap {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (1 : ℝ) / cubeArrival (tripleLcm a b c) ≤ Real.log c - Real.log a := by
  exact one_div_le_log_gap ha hab hbc
    (cubeArrival_pos (tripleLcm a b c))
    (cubeArrival_spec (tripleLcm a b c))


end Erdos873
