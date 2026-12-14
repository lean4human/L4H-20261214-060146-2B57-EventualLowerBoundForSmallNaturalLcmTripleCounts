/-
Adapted from the work of Kenta Kitamura at
https://github.com/KitaKen1/erdos-873-lean/tree/44cbf183239517795522bd3f18124b08c095cc6d/lean
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.
Changes prepare names and source for the Lean4Human verifier.
-/

import Kitamura873.LocalBridge
import Kitamura873.Telescoping
import Mathlib.Tactic

/-!
The first global assembly step for the discrete proof.  We do not yet choose
the maximal valid index; instead this theorem accepts any finite index set
`s` contained in a prefix `range m`.  This isolates the analytic summation
from the later order-theoretic bookkeeping.
-/

open Finset

namespace Erdos873

def windowLcm (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  tripleLcm (a i) (a (i + 1)) (a (i + 2))

noncomputable def windowArrival (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  cubeArrival (windowLcm a i)

noncomputable def validWindows (a : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (range (N ^ 3)).filter (fun i => windowArrival a i ≤ N)

noncomputable def countBelow (a : ℕ → ℕ) (X : ℕ) : ℕ :=
  ((range X).filter (fun i => windowLcm a i < X)).card

theorem mem_validWindows_iff {a : ℕ → ℕ} (N i : ℕ) :
    i ∈ validWindows a N ↔ i < N ^ 3 ∧ windowArrival a i ≤ N := by
  simp [validWindows]

theorem countBelow_cube_eq_validWindows_card {a : ℕ → ℕ} (N : ℕ) :
    countBelow a (N ^ 3) = (validWindows a N).card := by
  unfold countBelow validWindows
  congr 1
  apply filter_congr
  intro i hi
  exact cube_threshold_iff (windowLcm a i) N

theorem index_succ_le_value {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i)
    (hstrict : StrictMono a) (i : ℕ) : i + 1 ≤ a i := by
  induction i with
  | zero =>
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (hpos 0))
  | succ i ih =>
      have hs : a i < a (i + 1) := hstrict (Nat.lt_succ_self i)
      omega

theorem window_index_lt_of_arrival_le {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i)
    (hstrict : StrictMono a) {i N : ℕ}
    (hi : windowArrival a i ≤ N) : i < N ^ 3 := by
  have hL : windowLcm a i < N ^ 3 :=
    (cube_threshold_iff (windowLcm a i) N).2 hi
  have hdiv : a (i + 2) ∣ windowLcm a i := by
    unfold windowLcm tripleLcm
    exact Nat.dvd_lcm_right (Nat.lcm (a i) (a (i + 1))) (a (i + 2))
  have hLpos : 0 < windowLcm a i := by
    unfold windowLcm tripleLcm
    exact Nat.lcm_pos (Nat.lcm_pos (hpos i) (hpos (i + 1))) (hpos (i + 2))
  have hc_le : a (i + 2) ≤ windowLcm a i := Nat.le_of_dvd hLpos hdiv
  have hc_lt : a (i + 2) < N ^ 3 := hc_le.trans_lt hL
  have hidx := index_succ_le_value hpos hstrict (i + 2)
  omega

theorem mem_validWindows_of_arrival_le {a : ℕ → ℕ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    {i N : ℕ} (hi : windowArrival a i ≤ N) :
    i ∈ validWindows a N := by
  rw [mem_validWindows_iff]
  exact ⟨window_index_lt_of_arrival_le hpos hstrict hi, hi⟩

theorem exists_cube_crossing {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i)
    (hstrict : StrictMono a) (N : ℕ) :
    ∃ m, N ^ 3 ≤ a (m + 2) := by
  refine ⟨N ^ 3, ?_⟩
  have hidx := index_succ_le_value hpos hstrict (N ^ 3 + 2)
  omega

noncomputable def firstCubeCrossing (a : ℕ → ℕ)
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a) (N : ℕ) : ℕ :=
  Nat.find (exists_cube_crossing hpos hstrict N)

theorem firstCubeCrossing_spec {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i)
    (hstrict : StrictMono a) (N : ℕ) :
    N ^ 3 ≤ a (firstCubeCrossing a hpos hstrict N + 2) := by
  exact Nat.find_spec (exists_cube_crossing hpos hstrict N)

theorem firstCubeCrossing_endpoint_lt {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i)
    (hstrict : StrictMono a) (N : ℕ)
    (hm : 0 < firstCubeCrossing a hpos hstrict N) :
    a (firstCubeCrossing a hpos hstrict N + 1) < N ^ 3 := by
  let m := firstCubeCrossing a hpos hstrict N
  have hnot (k : ℕ) (hk : k < m) : ¬ N ^ 3 ≤ a (k + 2) := by
    intro hkcross
    have hle : m ≤ k := Nat.find_min' (exists_cube_crossing hpos hstrict N) hkcross
    exact (Nat.not_lt_of_ge hle) hk
  have hkm : m - 1 < m := by omega
  have hnotprev := hnot (m - 1) hkm
  have heq : m - 1 + 2 = m + 1 := by omega
  rw [heq] at hnotprev
  exact Nat.lt_of_not_ge hnotprev

theorem validWindows_subset_firstCubeCrossing {a : ℕ → ℕ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a) (N : ℕ) :
    validWindows a N ⊆ range (firstCubeCrossing a hpos hstrict N) := by
  intro i hi
  have hi' := (mem_validWindows_iff N i).1 hi
  have hL : windowLcm a i < N ^ 3 :=
    (cube_threshold_iff (windowLcm a i) N).2 hi'.2
  have hdiv : a (i + 2) ∣ windowLcm a i := by
    unfold windowLcm tripleLcm
    exact Nat.dvd_lcm_right (Nat.lcm (a i) (a (i + 1))) (a (i + 2))
  have hLpos : 0 < windowLcm a i := by
    unfold windowLcm tripleLcm
    exact Nat.lcm_pos (Nat.lcm_pos (hpos i) (hpos (i + 1))) (hpos (i + 2))
  have hc_lt : a (i + 2) < N ^ 3 :=
    (Nat.le_of_dvd hLpos hdiv).trans_lt hL
  by_contra hnot
  have hnot' : ¬ i < firstCubeCrossing a hpos hstrict N := by
    simpa using hnot
  have hmi : firstCubeCrossing a hpos hstrict N ≤ i := Nat.le_of_not_gt hnot'
  have hmon : a (firstCubeCrossing a hpos hstrict N + 2) ≤ a (i + 2) :=
    hstrict.monotone (by omega)
  have hcross : N ^ 3 ≤ a (i + 2) :=
    (firstCubeCrossing_spec hpos hstrict N).trans hmon
  omega

theorem window_log_gap_nonneg {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i)
    (hstrict : StrictMono a) (i : ℕ) :
    0 ≤ Real.log (a (i + 2) : ℝ) - Real.log (a i : ℝ) := by
  have hlt : a i ≤ a (i + 2) := hstrict.monotone (by omega)
  have hlog : Real.log (a i : ℝ) ≤ Real.log (a (i + 2) : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by
        change (0 : ℝ) < a i
        exact_mod_cast hpos i)
      (by
        change (0 : ℝ) < a (i + 2)
        exact_mod_cast hpos (i + 2))
      (by exact_mod_cast hlt)
  linarith

theorem window_arrival_le_log_gap {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i)
    (hstrict : StrictMono a) (i : ℕ) :
    (1 : ℝ) / windowArrival a i ≤
      Real.log (a (i + 2) : ℝ) - Real.log (a i : ℝ) := by
  unfold windowArrival windowLcm
  exact arrival_inv_le_log_gap (hpos i)
    (hstrict (Nat.lt_succ_self i))
    (hstrict (by omega))

theorem weighted_window_bound {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i)
    (hstrict : StrictMono a) (s : Finset ℕ) (m N : ℕ)
    (hs : s ⊆ range m) (hN : 0 < N)
    (hendpoint : a (m + 1) ≤ N ^ 3) :
    ∑ i ∈ s, (1 : ℝ) / windowArrival a i ≤ 6 * Real.log (N : ℝ) := by
  have hlocal (i : ℕ) (hi : i ∈ s) :
      (1 : ℝ) / windowArrival a i ≤
        Real.log (a (i + 2) : ℝ) - Real.log (a i : ℝ) :=
    window_arrival_le_log_gap hpos hstrict i
  have hsum_local :
      ∑ i ∈ s, (1 : ℝ) / windowArrival a i ≤
        ∑ i ∈ s,
          (Real.log (a (i + 2) : ℝ) - Real.log (a i : ℝ)) := by
    exact sum_le_sum fun i hi => hlocal i hi
  have hsum_subset :
      ∑ i ∈ s,
          (Real.log (a (i + 2) : ℝ) - Real.log (a i : ℝ)) ≤
        ∑ i ∈ range m,
          (Real.log (a (i + 2) : ℝ) - Real.log (a i : ℝ)) := by
    exact sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => window_log_gap_nonneg hpos hstrict i)
  have htel := finite_log_gap_bound (a := a) hpos hstrict.monotone N m hN hendpoint
  linarith

theorem valid_window_weight_bound {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i)
    (hstrict : StrictMono a) (N : ℕ) (hN : 0 < N) :
    ∑ i ∈ validWindows a N, (1 : ℝ) / windowArrival a i ≤
      6 * Real.log (N : ℝ) := by
  by_cases hm : firstCubeCrossing a hpos hstrict N = 0
  · have hempty : validWindows a N = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hsub := validWindows_subset_firstCubeCrossing hpos hstrict N hi
      simpa [hm] using hsub
    rw [hempty]
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by linarith)
    simp
    linarith
  · have hmpos : 0 < firstCubeCrossing a hpos hstrict N := Nat.pos_of_ne_zero hm
    exact weighted_window_bound hpos hstrict (validWindows a N)
      (firstCubeCrossing a hpos hstrict N) N
      (validWindows_subset_firstCubeCrossing hpos hstrict N)
      hN (firstCubeCrossing_endpoint_lt hpos hstrict N hmpos).le


end Erdos873
