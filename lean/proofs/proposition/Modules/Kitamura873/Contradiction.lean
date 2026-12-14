/-
Adapted from the work of Kenta Kitamura at
https://github.com/KitaKen1/erdos-873-lean/tree/44cbf183239517795522bd3f18124b08c095cc6d/lean
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.
Changes prepare names and source for the Lean4Human verifier.
-/

import Kitamura873.GlobalBound
import Kitamura873.CountingIdentity
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic

/-!
Finite lower-bound bookkeeping for the contradiction step.  The asymptotic
quantifier is intentionally not introduced yet; this file first records the
exact harmonic sum that appears when `B(n)` is bounded below by a linear
function.
-/

open Finset
open Filter

namespace Erdos873

theorem inv_succ_sum_Ico (p q : ℕ) (hpq : p ≤ q) :
    ∑ n ∈ Ico p q, (1 : ℝ) / (n + 1) =
      (harmonic q : ℝ) - (harmonic p : ℝ) := by
  rw [sum_Ico_eq_sub _ hpq]
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hq :
      (∑ k ∈ range q, (1 : ℝ) / (k + 1)) =
        ∑ k ∈ range q, (↑(k + 1) : ℝ)⁻¹ := by
    apply sum_congr rfl
    intro k hk
    simp only [div_eq_mul_inv, one_mul]
    rw [Nat.cast_add, Nat.cast_one]
  have hp :
      (∑ k ∈ range p, (1 : ℝ) / (k + 1)) =
        ∑ k ∈ range p, (↑(k + 1) : ℝ)⁻¹ := by
    apply sum_congr rfl
    intro k hk
    simp only [div_eq_mul_inv, one_mul]
    rw [Nat.cast_add, Nat.cast_one]
  rw [hq, hp]

theorem linear_term_le_weight {C : ℝ} {n : ℕ} {k : ℕ}
    (hn : 0 < n) (hcount : C * (n : ℝ) ≤ (k : ℝ)) :
    C / ((n : ℝ) + 1) ≤
      (k : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hden : 0 < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  have hdiv := div_le_div_of_nonneg_right hcount hden.le
  calc
    C / ((n : ℝ) + 1) = C * (n : ℝ) /
        ((n : ℝ) * ((n : ℝ) + 1)) := by
      field_simp
    _ ≤ (k : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := hdiv

theorem linear_count_lower_sum {ι : Type*} {C : ℝ} {s : Finset ι} {r : ι → ℕ}
    {n₀ N : ℕ} (h₀ : 1 ≤ n₀) (hN : n₀ ≤ N)
    (hcount : ∀ n ∈ Finset.Ico n₀ N,
      C * (n : ℝ) ≤ (countLE s r n : ℝ)) :
    C * ((harmonic N : ℝ) - (harmonic n₀ : ℝ)) ≤
      ∑ n ∈ Finset.range N,
        (countLE s r n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hlocal :
      ∑ n ∈ Finset.Ico n₀ N, C / ((n : ℝ) + 1) ≤
        ∑ n ∈ Finset.Ico n₀ N,
          (countLE s r n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    apply sum_le_sum
    intro n hn
    have hn' := hn
    simp only [mem_Ico] at hn'
    exact linear_term_le_weight (by omega)
      (hcount n (by simpa only [mem_Ico] using hn'))
  have hsubset : Finset.Ico n₀ N ⊆ Finset.range N := by
    intro n hn
    simp only [mem_Ico] at hn
    simpa only [mem_range] using hn.2
  have hnonneg (n : ℕ) (hn : n ∈ Finset.range N) (_ : n ∉ Finset.Ico n₀ N) :
      0 ≤ (countLE s r n : ℝ) /
        ((n : ℝ) * ((n : ℝ) + 1)) := by positivity
  have hsum_subset :
      (∑ n ∈ Finset.Ico n₀ N,
          (countLE s r n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) ≤
        ∑ n ∈ Finset.range N,
          (countLE s r n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    exact sum_le_sum_of_subset_of_nonneg hsubset hnonneg
  calc
    C * ((harmonic N : ℝ) - (harmonic n₀ : ℝ)) =
        C * (∑ n ∈ Finset.Ico n₀ N, (1 : ℝ) / (n + 1)) := by
      rw [inv_succ_sum_Ico n₀ N hN]
    _ = ∑ n ∈ Finset.Ico n₀ N, C / ((n : ℝ) + 1) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro n hn
      ring
    _ ≤ ∑ n ∈ Finset.Ico n₀ N,
          (countLE s r n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := hlocal
    _ ≤ ∑ n ∈ Finset.range N,
          (countLE s r n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := hsum_subset

theorem finite_linear_lower_vs_six {ι : Type*} {C : ℝ}
    {s : Finset ι} {r : ι → ℕ} {n₀ N : ℕ}
    (h₀ : 1 ≤ n₀) (hN₀ : n₀ ≤ N)
    (hcount : ∀ n ∈ Finset.Ico n₀ N,
      C * (n : ℝ) ≤ (countLE s r n : ℝ))
    (hr : ∀ i ∈ s, 0 < r i) (hrN : ∀ i ∈ s, r i ≤ N)
    (hupper : ∑ i ∈ s, (1 : ℝ) / r i ≤ 6 * Real.log (N : ℝ)) :
    C * ((harmonic N : ℝ) - (harmonic n₀ : ℝ)) ≤ 6 * Real.log (N : ℝ) := by
  have hlower := linear_count_lower_sum h₀ hN₀ hcount
  have hid := weighted_prefix_identity_range s r N hr hrN
  have hS_le :
      (∑ n ∈ Finset.range N,
        (countLE s r n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) ≤
        ∑ i ∈ s, (1 : ℝ) / r i := by
    rw [hid]
    have hcard : 0 ≤ (s.card : ℝ) / N := by positivity
    linarith
  exact hlower.trans (hS_le.trans hupper)

theorem countLE_validWindows_eq_countBelow_cube {a : ℕ → ℕ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    {n N : ℕ} (hnN : n ≤ N) :
    countLE (validWindows a N) (windowArrival a) n = countBelow a (n ^ 3) := by
  have hfilter :
      (validWindows a N).filter (fun i => windowArrival a i ≤ n) =
        validWindows a n := by
    ext i
    constructor
    · intro hi
      simp only [mem_filter] at hi
      rw [mem_validWindows_iff]
      refine ⟨?_, hi.2⟩
      exact window_index_lt_of_arrival_le hpos hstrict hi.2
    · intro hi
      have hi' := (mem_validWindows_iff n i).1 hi
      have hiN : i ∈ validWindows a N := by
        rw [mem_validWindows_iff]
        exact ⟨hi'.1.trans_le (Nat.pow_le_pow_left hnN 3), le_trans hi'.2 hnN⟩
      simp only [mem_filter]
      exact ⟨hiN, hi'.2⟩
  change ((validWindows a N).filter (fun i => windowArrival a i ≤ n)).card =
    countBelow a (n ^ 3)
  rw [hfilter, countBelow_cube_eq_validWindows_card]

theorem finite_window_linear_lower_vs_six {a : ℕ → ℕ} {C : ℝ}
    {n₀ N : ℕ} (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    (h₀ : 1 ≤ n₀) (hN₀ : n₀ ≤ N)
    (hB : ∀ n ∈ Finset.Ico n₀ N,
      C * (n : ℝ) ≤ (countBelow a (n ^ 3) : ℝ)) :
    C * ((harmonic N : ℝ) - (harmonic n₀ : ℝ)) ≤ 6 * Real.log (N : ℝ) := by
  have hr : ∀ i ∈ validWindows a N, 0 < windowArrival a i := by
    intro i hi
    simpa [windowArrival] using cubeArrival_pos (windowLcm a i)
  have hrN : ∀ i ∈ validWindows a N, windowArrival a i ≤ N := by
    intro i hi
    exact (mem_validWindows_iff N i).1 hi |>.2
  have hcount : ∀ n ∈ Finset.Ico n₀ N,
      C * (n : ℝ) ≤
        (countLE (validWindows a N) (windowArrival a) n : ℝ) := by
    intro n hn
    have hn' : n ≤ N := by
      have hnm := hn
      simp only [mem_Ico] at hnm
      exact hnm.2.le
    rw [countLE_validWindows_eq_countBelow_cube hpos hstrict hn']
    exact hB n hn
  exact finite_linear_lower_vs_six h₀ hN₀ hcount hr hrN
    (valid_window_weight_bound hpos hstrict N (by omega))

theorem finite_log_constraint_of_lower {a : ℕ → ℕ} {C : ℝ}
    {n₀ N : ℕ} (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    (h₀ : 1 ≤ n₀) (hN₀ : n₀ ≤ N) (hC : 6 < C)
    (hB : ∀ n ∈ Finset.Ico n₀ N,
      C * (n : ℝ) ≤ (countBelow a (n ^ 3) : ℝ)) :
    (C - 6) * Real.log (N : ℝ) ≤
      C * (1 + Real.log (n₀ : ℝ)) := by
  have hfin := finite_window_linear_lower_vs_six hpos hstrict h₀ hN₀ hB
  have hC0 : 0 ≤ C := by linarith
  have hlowN : Real.log ((N + 1 : ℕ) : ℝ) ≤ (harmonic N : ℝ) := by
    exact log_add_one_le_harmonic N
  have hhigh0 : (harmonic n₀ : ℝ) ≤ 1 + Real.log (n₀ : ℝ) := by
    exact harmonic_le_one_add_log n₀
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hlogmono : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by
        change (0 : ℝ) < N
        exact hNpos)
      (by
        change (0 : ℝ) < (N + 1 : ℕ)
        positivity)
      (by exact_mod_cast (Nat.le_succ N))
  have hlowmul := mul_le_mul_of_nonneg_left hlowN hC0
  have hhighmul := mul_le_mul_of_nonneg_left hhigh0 hC0
  have hlogmul := mul_le_mul_of_nonneg_left hlogmono hC0
  nlinarith

theorem no_eventual_linear_lower_bound {a : ℕ → ℕ} {C : ℝ} {n₀ : ℕ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    (h₀ : 1 ≤ n₀) (hC : 6 < C)
    (hB : ∀ n, n₀ ≤ n →
      C * (n : ℝ) ≤ (countBelow a (n ^ 3) : ℝ)) : False := by
  let K : ℝ := C * (1 + Real.log (n₀ : ℝ))
  have hupper : ∀ᶠ N : ℕ in atTop,
      (C - 6) * Real.log (N : ℝ) ≤ K := by
    filter_upwards [eventually_ge_atTop (max n₀ 1)] with N hN
    have hn₀N : n₀ ≤ N := le_trans (Nat.le_max_left _ _) hN
    have h1N : 1 ≤ N := le_trans (Nat.le_max_right _ _) hN
    have hBfinite : ∀ n ∈ Finset.Ico n₀ N,
        C * (n : ℝ) ≤ (countBelow a (n ^ 3) : ℝ) := by
      intro n hn
      have hnm := hn
      simp only [mem_Ico] at hnm
      exact hB n hnm.1
    exact finite_log_constraint_of_lower hpos hstrict h₀ hn₀N hC hBfinite
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiverge : Tendsto (fun N : ℕ => (C - 6) * Real.log (N : ℝ)) atTop atTop :=
    hlog.const_mul_atTop (sub_pos.mpr hC)
  obtain ⟨N, hle, hgt⟩ :=
    (hupper.and (hdiverge.eventually_gt_atTop K)).exists
  exact (not_lt_of_ge hle) hgt

/- The logarithmic all-scale lower bound from the supplementary question
   already implies an eventual linear lower bound with any fixed positive coefficient,
   for example `7`.  This is the direct bridge from the harmonic contradiction
   to the statement that the proposed lower bound cannot hold eventually. -/
theorem no_eventual_log_lower_bound {a : ℕ → ℕ} {c : ℝ} {n₀ : ℕ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    (hc : 0 < c) (h₀ : 1 ≤ n₀)
    (hB : ∀ n, n₀ ≤ n →
      c * (n : ℝ) * Real.log ((n ^ 3 : ℕ) : ℝ) ≤
        (countBelow a (n ^ 3) : ℝ)) : False := by
  have hlogcube : Tendsto
      (fun n : ℕ => Real.log ((n ^ 3 : ℕ) : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun x : ℝ => x ^ 3) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    have hnatpow : Tendsto (fun n : ℕ => ((n : ℝ) ^ 3)) atTop atTop :=
      hpow.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Nat.cast_pow] using
      Real.tendsto_log_atTop.comp hnatpow
  have hscaled : Tendsto
      (fun n : ℕ => c * Real.log ((n ^ 3 : ℕ) : ℝ)) atTop atTop :=
    hlogcube.const_mul_atTop hc
  obtain ⟨N₁, hN₁⟩ := (eventually_atTop.1 (hscaled.eventually_gt_atTop 7))
  let n₁ : ℕ := max n₀ (max N₁ 1)
  have hn₁ : 1 ≤ n₁ := by
    simpa [n₁] using (le_max_right N₁ 1).trans
      (le_max_right n₀ (max N₁ 1))
  have hB7 : ∀ n, n₁ ≤ n →
      (7 : ℝ) * (n : ℝ) ≤ (countBelow a (n ^ 3) : ℝ) := by
    intro n hn
    have hn0 : n₀ ≤ n := le_trans (le_max_left n₀ (max N₁ 1)) hn
    have hN : N₁ ≤ n := le_trans (le_max_left N₁ 1) <|
      le_trans (le_max_right n₀ (max N₁ 1)) hn
    have hlog7 : (7 : ℝ) < c * Real.log ((n ^ 3 : ℕ) : ℝ) := hN₁ n hN
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast (show 0 < n by omega)
    have hlinear : (7 : ℝ) * (n : ℝ) ≤
        c * (n : ℝ) * Real.log ((n ^ 3 : ℕ) : ℝ) := by
      nlinarith
    exact hlinear.trans (hB n hn0)
  exact no_eventual_linear_lower_bound hpos hstrict hn₁ (by norm_num) hB7

theorem exists_large_cube_counterexample {a : ℕ → ℕ} {c : ℝ} {n₀ : ℕ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    (hc : 0 < c) (h₀ : 1 ≤ n₀) :
    ∃ n, n₀ ≤ n ∧
      (countBelow a (n ^ 3) : ℝ) <
        c * (n : ℝ) * Real.log ((n ^ 3 : ℕ) : ℝ) := by
  by_contra hcontra
  have hB : ∀ n, n₀ ≤ n →
      c * (n : ℝ) * Real.log ((n ^ 3 : ℕ) : ℝ) ≤
        (countBelow a (n ^ 3) : ℝ) := by
    intro n hn
    have hnot : ¬ ((countBelow a (n ^ 3) : ℝ) <
        c * (n : ℝ) * Real.log ((n ^ 3 : ℕ) : ℝ)) := by
      intro hlt
      exact hcontra ⟨n, hn, hlt⟩
    exact le_of_not_gt hnot
  exact no_eventual_log_lower_bound hpos hstrict hc h₀ hB

theorem exists_large_cube_linear_counterexample {a : ℕ → ℕ} {C : ℝ} {n₀ : ℕ}
    (hpos : ∀ i, 0 < a i) (hstrict : StrictMono a)
    (hC : 6 < C) (h₀ : 1 ≤ n₀) :
    ∃ n, n₀ ≤ n ∧
      (countBelow a (n ^ 3) : ℝ) < C * (n : ℝ) := by
  by_contra h
  push_neg at h
  have hlower : ∀ n, n₀ ≤ n →
      C * (n : ℝ) ≤ (countBelow a (n ^ 3) : ℝ) := by
    intro n hn
    exact h n hn
  exact no_eventual_linear_lower_bound hpos hstrict h₀ hC hlower


end Erdos873
