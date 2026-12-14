/-
Adapted from the work of Kenta Kitamura at
https://github.com/KitaKen1/erdos-873-lean/tree/44cbf183239517795522bd3f18124b08c095cc6d/lean
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.
Changes prepare names and source for the Lean4Human verifier.
-/

import Kitamura873.WeightedPrefix
import Mathlib.Tactic

/-!
The finite counting-function identity behind the competitive-programming style
argument.  This file stops just after the finite sum exchange; no asymptotics
or real liminf are used here.
-/

open Finset

namespace Erdos873

def countLE {ι : Type*} (s : Finset ι) (r : ι → ℕ) (n : ℕ) : ℕ :=
  (s.filter (fun i => r i ≤ n)).card

theorem weighted_prefix_identity_range {ι : Type*} (s : Finset ι) (r : ι → ℕ) (N : ℕ)
    (hr : ∀ i ∈ s, 0 < r i) (hrN : ∀ i ∈ s, r i ≤ N) :
    ∑ i ∈ s, 1 / (r i : ℝ) =
      (s.card : ℝ) / N +
        ∑ n ∈ range N,
          (countLE s r n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  classical
  have hcharge := finite_window_charge s r N hr hrN
  rw [hcharge]
  have hset (i : ι) (hi : i ∈ s) :
      Ico (r i) N = (range N).filter (fun n => r i ≤ n) := by
    ext n
    simp only [mem_Ico, mem_filter, mem_range]
    constructor
    · intro h
      exact ⟨h.2, h.1⟩
    · intro h
      exact ⟨h.2, h.1⟩
  have hinner (i : ι) (hi : i ∈ s) :
      ∑ n ∈ Ico (r i) N,
          1 / ((n : ℝ) * ((n : ℝ) + 1)) =
        ∑ n ∈ range N,
          if r i ≤ n then 1 / ((n : ℝ) * ((n : ℝ) + 1)) else 0 := by
    rw [hset i hi, sum_filter]
  have hcount (n : ℕ) :
      ∑ i ∈ s,
          (if r i ≤ n then 1 / ((n : ℝ) * ((n : ℝ) + 1)) else 0) =
        (countLE s r n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    rw [← sum_filter]
    simp [countLE, div_eq_mul_inv, mul_comm]
  calc
    ∑ i ∈ s,
        (1 / (N : ℝ) +
          ∑ n ∈ Ico (r i) N,
            1 / ((n : ℝ) * ((n : ℝ) + 1))) =
        ∑ i ∈ s, 1 / (N : ℝ) +
          ∑ i ∈ s, ∑ n ∈ Ico (r i) N,
            1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      rw [sum_add_distrib]
    _ = (s.card : ℝ) / N +
          ∑ i ∈ s, ∑ n ∈ Ico (r i) N,
            1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      simp [div_eq_mul_inv, mul_comm]
    _ = (s.card : ℝ) / N +
          ∑ i ∈ s, ∑ n ∈ range N,
            if r i ≤ n then 1 / ((n : ℝ) * ((n : ℝ) + 1)) else 0 := by
      apply congrArg (fun z : ℝ => (s.card : ℝ) / N + z)
      apply sum_congr rfl
      intro i hi
      exact hinner i hi
    _ = (s.card : ℝ) / N +
          ∑ n ∈ range N, ∑ i ∈ s,
            (if r i ≤ n then 1 / ((n : ℝ) * ((n : ℝ) + 1)) else 0) := by
      rw [sum_comm]
    _ = (s.card : ℝ) / N +
          ∑ n ∈ range N,
            (countLE s r n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
      apply congrArg (fun z : ℝ => (s.card : ℝ) / N + z)
      apply sum_congr rfl
      intro n hn
      exact hcount n


end Erdos873
