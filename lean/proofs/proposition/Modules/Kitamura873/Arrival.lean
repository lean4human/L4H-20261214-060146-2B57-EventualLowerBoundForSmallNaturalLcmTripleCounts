/-
Adapted from the work of Kenta Kitamura at
https://github.com/KitaKen1/erdos-873-lean/tree/44cbf183239517795522bd3f18124b08c095cc6d/lean
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.
Changes prepare names and source for the Lean4Human verifier.
-/

import Kitamura873.LocalArithmetic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
The natural arrival time used to avoid real cube roots:
`cubeArrival L` is the least `r` with `L < r^3`.
-/

namespace Erdos873

theorem exists_cube_threshold (L : ℕ) : ∃ r : ℕ, L < r ^ 3 := by
  refine ⟨L + 1, ?_⟩
  nlinarith [Nat.zero_le L, Nat.zero_le (L ^ 2), Nat.zero_le (L ^ 3)]

noncomputable def cubeArrival (L : ℕ) : ℕ := Nat.find (exists_cube_threshold L)

theorem cubeArrival_spec (L : ℕ) : L < cubeArrival L ^ 3 :=
  Nat.find_spec (exists_cube_threshold L)

theorem cubeArrival_min (L r : ℕ) (hr : L < r ^ 3) : cubeArrival L ≤ r :=
  Nat.find_min' (exists_cube_threshold L) hr

theorem cubeArrival_pos (L : ℕ) : 0 < cubeArrival L := by
  by_contra h
  have hz : cubeArrival L = 0 := Nat.eq_zero_of_not_pos h
  have hs := cubeArrival_spec L
  rw [hz] at hs
  norm_num at hs

theorem cube_threshold_iff (L n : ℕ) : L < n ^ 3 ↔ cubeArrival L ≤ n := by
  constructor
  · exact cubeArrival_min L n
  · intro h
    exact (cubeArrival_spec L).trans_le (Nat.pow_le_pow_left h 3)


end Erdos873
