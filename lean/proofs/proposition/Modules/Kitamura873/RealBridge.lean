/-
Adapted from the work of Kenta Kitamura at
https://github.com/KitaKen1/erdos-873-lean/tree/44cbf183239517795522bd3f18124b08c095cc6d/lean
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.
Changes prepare names and source for the Lean4Human verifier.
-/

import Kitamura873.RealCount
import Kitamura873.Contradiction

/-!
The last discrete-to-real bridge: the cube-scale counterexample from
`Contradiction` is restated using the finite-prefix real function `F_A`.
The paper-level all-real negation is now included below; the sharp liminf
statement remains a separate final target.
-/

namespace Erdos873

open Finset

theorem cube_rpow_third (n : ℕ) (hn : 1 ≤ n) :
    ((n ^ 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have h := Real.rpow_mul hn0 (3 : ℝ) (1 / 3 : ℝ)
  rw [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
    Real.rpow_one] at h
  simpa [Real.rpow_natCast, Nat.cast_pow] using h.symm

theorem F_A_cube_eq_countBelow (a : ℕ → ℕ) (N : ℕ) :
    F_A a (N ^ 3 : ℝ) = countBelow a (N ^ 3) := by
  have hcast : (N ^ 3 : ℝ) = ((N ^ 3 : ℕ) : ℝ) := by norm_num
  rw [hcast]
  simp only [F_A, countBelow, Nat.ceil_natCast]
  congr 1
  apply filter_congr
  intro i hi
  exact Nat.cast_lt

theorem F_A_cube_counterexample {a : ℕ → ℕ} {c : ℝ} {n₀ : ℕ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    (hc : 0 < c) (h₀ : 1 ≤ n₀) :
    ∃ n, n₀ ≤ n ∧
      (F_A a (n ^ 3 : ℝ) : ℝ) <
        c * (n : ℝ) * Real.log ((n ^ 3 : ℕ) : ℝ) := by
  obtain ⟨n, hn, hlt⟩ :=
    exists_large_cube_counterexample hpos hstrict hc h₀
  refine ⟨n, hn, ?_⟩
  rw [F_A_cube_eq_countBelow]
  exact hlt

theorem exists_real_cube_ratio_lt {a : ℕ → ℕ} {C : ℝ} {n₀ : ℕ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    (hC : 6 < C) (h₀ : 1 ≤ n₀) :
    ∃ n, n₀ ≤ n ∧
      (F_A a ((n ^ 3 : ℕ) : ℝ) : ℝ) / (n : ℝ) < C := by
  obtain ⟨n, hn, hlt⟩ :=
    exists_large_cube_linear_counterexample hpos hstrict hC h₀
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  refine ⟨n, hn, ?_⟩
  apply (div_lt_iff₀ hnpos).2
  have harg : (n : ℝ) ^ 3 = ((n ^ 3 : ℕ) : ℝ) := by
    norm_num
  have hF : F_A a ((n ^ 3 : ℕ) : ℝ) = countBelow a (n ^ 3) := by
    rw [← harg]
    exact F_A_cube_eq_countBelow a n
  rw [hF]
  exact hlt

theorem exists_real_counterexample {a : ℕ → ℕ} {c X₀ : ℝ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a) (hc : 0 < c) :
    ∃ X : ℝ, max (2 : ℝ) X₀ ≤ X ∧
      (F_A a X : ℝ) < c * X ^ (1 / 3 : ℝ) * Real.log X := by
  let M : ℝ := max 2 X₀
  let n₀ : ℕ := max 1 (Nat.ceil M)
  have hn₀ : 1 ≤ n₀ := by
    exact le_max_left 1 (Nat.ceil M)
  obtain ⟨n, hn, hlt⟩ :=
    F_A_cube_counterexample hpos hstrict hc hn₀
  have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
  have hceil_n₀ : Nat.ceil M ≤ n₀ := le_max_right 1 (Nat.ceil M)
  have hM_n₀ : M ≤ (n₀ : ℝ) := by
    exact hceil.trans (by exact_mod_cast hceil_n₀)
  have hMn : M ≤ (n : ℝ) := by
    exact hM_n₀.trans (by exact_mod_cast hn)
  have hn₁ : 1 ≤ n := le_trans hn₀ hn
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 :=
    (one_le_sq_iff₀ (by positivity)).2 hnreal
  have hn_cube_real : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc
      (n : ℝ) = (n : ℝ) * 1 := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hn_sq (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have hn_cube : (n : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow] using hn_cube_real
  refine ⟨((n ^ 3 : ℕ) : ℝ), ?_, ?_⟩
  · exact (by simpa [M] using hMn.trans hn_cube)
  · have harg : (n : ℝ) ^ 3 = ((n ^ 3 : ℕ) : ℝ) := by
      norm_num
    rw [harg] at hlt
    simpa only [cube_rpow_third n hn₁] using hlt

theorem exists_real_ratio_counterexample {a : ℕ → ℕ} {C X₀ : ℝ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a) (hC : 6 < C) :
    ∃ X : ℝ, max (2 : ℝ) X₀ ≤ X ∧
      (F_A a X : ℝ) / X ^ (1 / 3 : ℝ) < C := by
  let M : ℝ := max 2 X₀
  let n₀ : ℕ := max 1 (Nat.ceil M)
  have hn₀ : 1 ≤ n₀ := by
    exact le_max_left 1 (Nat.ceil M)
  obtain ⟨n, hn, hlt⟩ :=
    exists_real_cube_ratio_lt hpos hstrict hC hn₀
  have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
  have hceil_n₀ : Nat.ceil M ≤ n₀ := le_max_right 1 (Nat.ceil M)
  have hM_n₀ : M ≤ (n₀ : ℝ) := by
    exact hceil.trans (by exact_mod_cast hceil_n₀)
  have hMn : M ≤ (n : ℝ) := by
    exact hM_n₀.trans (by exact_mod_cast hn)
  have hn₁ : 1 ≤ n := le_trans hn₀ hn
  have hn_cube_real : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 :=
      (one_le_sq_iff₀ (by positivity)).2 hnreal
    calc
      (n : ℝ) = (n : ℝ) * 1 := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hn_sq (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have hn_cube : (n : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow] using hn_cube_real
  let X : ℝ := ((n ^ 3 : ℕ) : ℝ)
  have hXlarge : max (2 : ℝ) X₀ ≤ X := by
    have hMX : M ≤ X := by
      simpa [X] using hMn.trans hn_cube
    simpa [M] using hMX
  have hroot : X ^ (1 / 3 : ℝ) = (n : ℝ) := by
    simpa [X] using cube_rpow_third n hn₁
  refine ⟨X, hXlarge, ?_⟩
  rw [hroot]
  exact hlt

theorem no_eventual_real_log_lower_bound {a : ℕ → ℕ} {c : ℝ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a) (hc : 0 < c) :
    ¬ ∃ X₀ : ℝ, ∀ X : ℝ, max (2 : ℝ) X₀ ≤ X →
      c * X ^ (1 / 3 : ℝ) * Real.log X ≤ (F_A a X : ℝ) := by
  rintro ⟨X₀, hXlower⟩
  obtain ⟨X, hXlarge, hXsmall⟩ :=
    exists_real_counterexample (a := a) (c := c) (X₀ := X₀)
      hpos hstrict hc
  exact (not_lt_of_ge (hXlower X hXlarge)) hXsmall


end Erdos873
