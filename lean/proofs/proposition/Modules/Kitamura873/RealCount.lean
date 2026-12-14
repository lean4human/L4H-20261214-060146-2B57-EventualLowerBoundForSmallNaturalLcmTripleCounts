/-
Adapted from the work of Kenta Kitamura at
https://github.com/KitaKen1/erdos-873-lean/tree/44cbf183239517795522bd3f18124b08c095cc6d/lean
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.
Changes prepare names and source for the Lean4Human verifier.
-/

import Kitamura873.GlobalBound
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
The paper's counting function has a real threshold `X`.  A positive threshold
can only see finitely many indices: strict increase gives `i < L_i < X`, hence
`i < Nat.ceil X`.  We therefore represent the real function by this finite
prefix.  The cube-specialization theorem below is the API bridge to the
discrete `countBelow` used by the contradiction module.
-/

open Finset

namespace Erdos873

noncomputable def F_A (a : ℕ → ℕ) (X : ℝ) : ℕ :=
  ((range (Nat.ceil X)).filter (fun i => (windowLcm a i : ℝ) < X)).card

theorem index_lt_ceil_of_window_lt {a : ℕ → ℕ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    {i : ℕ} {X : ℝ} (hi : (windowLcm a i : ℝ) < X) :
    i < Nat.ceil X := by
  apply (Nat.lt_ceil).2
  have hdiv : a i ∣ windowLcm a i := by
    unfold windowLcm tripleLcm
    exact (Nat.dvd_lcm_left (a i) (a (i + 1))).trans
      (Nat.dvd_lcm_left (Nat.lcm (a i) (a (i + 1))) (a (i + 2)))
  have hLpos : 0 < windowLcm a i := by
    unfold windowLcm tripleLcm
    exact Nat.lcm_pos (Nat.lcm_pos (hpos i) (hpos (i + 1))) (hpos (i + 2))
  have hai : a i ≤ windowLcm a i := Nat.le_of_dvd hLpos hdiv
  have hidx : i + 1 ≤ windowLcm a i :=
    Nat.le_trans (index_succ_le_value hpos hstrict i) hai
  have hidx' : i < windowLcm a i := by omega
  have hidxReal : (i : ℝ) < (windowLcm a i : ℝ) := by
    exact_mod_cast hidx'
  exact hidxReal.trans hi

theorem mem_F_A_prefix_iff {a : ℕ → ℕ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    {i : ℕ} {X : ℝ} (hi : (windowLcm a i : ℝ) < X) :
    i ∈ range (Nat.ceil X) ∧ (windowLcm a i : ℝ) < X := by
  exact ⟨by simpa only [mem_range] using
    index_lt_ceil_of_window_lt hpos hstrict hi, hi⟩


end Erdos873
