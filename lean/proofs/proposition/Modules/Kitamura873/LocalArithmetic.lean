/-
Adapted from the work of Kenta Kitamura at
https://github.com/KitaKen1/erdos-873-lean/tree/44cbf183239517795522bd3f18124b08c095cc6d/lean
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.
Changes prepare names and source for the Lean4Human verifier.
-/

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
Arithmetic spike for the LCM part of the integral-free proof around Erdős #873.

The factorization proof below avoids developing a bespoke three-variable
gcd/lcm library: at each prime it is the elementary max/min identity.
-/

namespace Erdos873

/-- LCM of one length-three window. -/
def tripleLcm (a b c : ℕ) : ℕ := Nat.lcm (Nat.lcm a b) c

/-- The exact three-variable gcd/lcm identity used to bound a window gap. -/
theorem triple_lcm_mul_pairwise_gcd (a b c : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    tripleLcm a b c * Nat.gcd a b * Nat.gcd a c * Nat.gcd b c =
      a * b * c * Nat.gcd (Nat.gcd a b) c := by
  apply Nat.factorization_inj
  · simp [tripleLcm, ha, hb, hc]
  · simp [ha, hb, hc]
  ext p
  simp [tripleLcm, Nat.factorization_mul, Nat.factorization_lcm,
    Nat.factorization_gcd, ha, hb, hc]
  omega

/-- A gcd of two distinct positive integers is at most their positive gap. -/
theorem gcd_le_gap {a b : ℕ} (hab : a < b) : Nat.gcd a b ≤ b - a := by
  apply Nat.le_of_dvd (Nat.sub_pos_of_lt hab)
  exact Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)

/-- The product estimate obtained by charging each pairwise gcd to the
corresponding difference. -/
theorem four_mul_product_le_lcm_mul_gap_cube {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    4 * (a * b * c) ≤ tripleLcm a b c * (c - a) ^ 3 := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hg : Nat.gcd (Nat.gcd a b) c ≠ 0 := by
    simp [ha.ne', hb.ne', hc.ne']
  have hid := triple_lcm_mul_pairwise_gcd a b c ha.ne' hb.ne' hc.ne'
  have hprod : a * b * c ≤
      tripleLcm a b c * Nat.gcd a b * Nat.gcd a c * Nat.gcd b c := by
    calc
      a * b * c = a * b * c * 1 := by ring
      _ ≤ a * b * c * Nat.gcd (Nat.gcd a b) c := by
        exact Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr hg)
      _ = tripleLcm a b c * Nat.gcd a b * Nat.gcd a c * Nat.gcd b c := hid.symm
  have hpairs :
      tripleLcm a b c * Nat.gcd a b * Nat.gcd a c * Nat.gcd b c ≤
        tripleLcm a b c * (b - a) * (c - a) * (c - b) := by
    gcongr
    · exact gcd_le_gap hab
    · exact gcd_le_gap (hab.trans hbc)
    · exact gcd_le_gap hbc
  have hsum : (b - a) + (c - b) = c - a := by omega
  have hquad : 4 * (b - a) * (c - b) ≤ (c - a) ^ 2 := by
    have hsumR : ((b - a : ℕ) : ℝ) + ((c - b : ℕ) : ℝ) = ((c - a : ℕ) : ℝ) := by
      exact_mod_cast hsum
    have hsquare : 0 ≤ (((b - a : ℕ) : ℝ) - ((c - b : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    exact_mod_cast (show
      (4 : ℝ) * (b - a : ℕ) * (c - b : ℕ) ≤ ((c - a : ℕ) : ℝ) ^ 2 by
        nlinarith)
  calc
    4 * (a * b * c) ≤ 4 *
        (tripleLcm a b c * Nat.gcd a b * Nat.gcd a c * Nat.gcd b c) :=
      Nat.mul_le_mul_left 4 hprod
    _ ≤ 4 * (tripleLcm a b c * (b - a) * (c - a) * (c - b)) :=
      Nat.mul_le_mul_left 4 hpairs
    _ = tripleLcm a b c * (c - a) * (4 * (b - a) * (c - b)) := by ring
    _ ≤ tripleLcm a b c * (c - a) * (c - a) ^ 2 :=
      Nat.mul_le_mul_left _ hquad
    _ = tripleLcm a b c * (c - a) ^ 3 := by ring

/-- The local cubic inequality used to turn an LCM threshold into a reciprocal
gap bound.  This is the full arithmetic node L1 of the discrete blueprint. -/
theorem add_cube_le_eight_lcm_mul_gap_cube {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (a + c) ^ 3 ≤ 8 * tripleLcm a b c * (c - a) ^ 3 := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hfour := four_mul_product_le_lcm_mul_gap_cube ha hab hbc
  by_cases hsmall : c ≤ 2 * a
  · have hac : a ≤ c := (hab.trans hbc).le
    have ha3 : a ^ 3 ≤ a * b * c := by
      have haa : a * a ≤ a * b := Nat.mul_le_mul_left a hab.le
      simpa [pow_succ] using Nat.mul_le_mul haa hac
    calc
      (a + c) ^ 3 ≤ (a + 2 * a) ^ 3 := Nat.pow_le_pow_left (Nat.add_le_add_left hsmall a) 3
      _ = 27 * a ^ 3 := by ring
      _ ≤ 32 * a ^ 3 := by omega
      _ ≤ 32 * (a * b * c) := Nat.mul_le_mul_left 32 ha3
      _ = 8 * (4 * (a * b * c)) := by ring
      _ ≤ 8 * (tripleLcm a b c * (c - a) ^ 3) := Nat.mul_le_mul_left 8 hfour
      _ = 8 * tripleLcm a b c * (c - a) ^ 3 := by ring
  · have hlarge : 2 * a < c := Nat.lt_of_not_ge hsmall
    have hacgap : a + c ≤ 3 * (c - a) := by omega
    have hc_dvd : c ∣ tripleLcm a b c := Nat.dvd_lcm_right (Nat.lcm a b) c
    have hLpos : 0 < tripleLcm a b c := by
      exact Nat.pos_of_ne_zero (by simp [tripleLcm, ha.ne', hb.ne', hc.ne'])
    have hL4 : 4 ≤ tripleLcm a b c := by
      by_cases hc4 : 4 ≤ c
      · exact hc4.trans (Nat.le_of_dvd hLpos hc_dvd)
      · have ha1 : a = 1 := by omega
        have hb2 : b = 2 := by omega
        have hc3 : c = 3 := by omega
        norm_num [tripleLcm, ha1, hb2, hc3]
    calc
      (a + c) ^ 3 ≤ (3 * (c - a)) ^ 3 := Nat.pow_le_pow_left hacgap 3
      _ = 27 * (c - a) ^ 3 := by ring
      _ ≤ 32 * (c - a) ^ 3 := by omega
      _ = 8 * 4 * (c - a) ^ 3 := by ring
      _ ≤ 8 * tripleLcm a b c * (c - a) ^ 3 := by gcongr


end Erdos873
