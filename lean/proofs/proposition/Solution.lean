import Target
import Kitamura873.RealBridge

open Finset

private def windowLCM (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  (range 3).lcm (fun m => a (i + m))

private theorem windowLCM_eq (a : ℕ → ℕ) (i : ℕ) :
    windowLCM a i = ((a i).lcm (a (i + 1))).lcm (a (i + 2)) := by
  unfold windowLCM
  rw [show range 3 = ({2, 1, 0} : Finset ℕ) by decide]
  simp only [Finset.lcm_insert, Finset.lcm_singleton, Nat.add_zero, normalize_eq, lcm_eq_nat_lcm]
  rw [Nat.lcm_comm (a (i + 2)), Nat.lcm_comm (a (i + 1)) (a i)]

noncomputable def finiteWindowCount (a : ℕ → ℕ) (X : ℝ) : ℕ :=
  ((range (Nat.ceil X)).filter (fun i => (windowLCM a i : ℝ) < X)).card

theorem encard_window_eq (a : ℕ → ℕ) (ha : 0 < a 0) (hm : StrictMono a) (X : ℝ) :
    {i : ℕ | (windowLCM a i : ℝ) < X}.encard = (finiteWindowCount a X : ENat) := by
  classical
  let s := (range (Nat.ceil X)).filter (fun i => (windowLCM a i : ℝ) < X)
  have hi (i : ℕ) : i < a i := by
    induction i with
    | zero => exact ha
    | succ i ih =>
      have hstep := hm (Nat.lt_succ_self i)
      change a i < a (i + 1) at hstep
      change i + 1 < a (i + 1)
      omega
  have hindex (i : ℕ) (hX : (windowLCM a i : ℝ) < X) : i < Nat.ceil X := by
    have hpos : 0 < windowLCM a i := by
      apply Nat.pos_of_ne_zero
      exact Finset.lcm_ne_zero_iff.mpr (fun j _ => ((Nat.zero_le (i + j)).trans_lt (hi (i + j))).ne')
    have hdiv : a i ∣ windowLCM a i := by
      simpa [windowLCM] using (Finset.dvd_lcm (f := fun m => a (i + m))
        (show 0 ∈ range 3 by decide))
    have hle := Nat.le_of_dvd hpos hdiv
    exact Nat.lt_ceil.mpr ((Nat.cast_lt.mpr ((hi i).trans_le hle)).trans hX)
  have hset : {i : ℕ | (windowLCM a i : ℝ) < X} = (s : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, s, mem_filter, mem_range]
    exact ⟨fun hi => ⟨hindex i hi, hi⟩, And.right⟩
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  rfl

theorem neg_frozen_of_real_counterexample
    (counterexample : ∀ {a : ℕ → ℕ} {c X₀ : ℝ},
      (∀ i, 0 < a i) → StrictMono a → 0 < c →
      ∃ X : ℝ, max (2 : ℝ) X₀ ≤ X ∧
        (finiteWindowCount a X : ℝ) < c * X ^ (1 / 3 : ℝ) * Real.log X) :
    ¬ wishpool_target_prop := by
  rintro ⟨a, c, X₀, ha, hm, hc, _, hlower⟩
  have hp (i : ℕ) : 0 < a i := ha.trans_le (hm.monotone (Nat.zero_le i))
  obtain ⟨X, hX, hsmall⟩ := counterexample (X₀ := X₀) hp hm hc
  have hbig := hlower X ((le_max_right 2 X₀).trans hX)
  change (c * X ^ (1 / 3 : ℝ) * Real.log X).toEReal <
    (({i : ℕ | (windowLCM a i : ℝ) < X}.encard : ENat) : EReal) at hbig
  rw [encard_window_eq a ha hm X] at hbig
  have hco : (((finiteWindowCount a X : ENat) : EReal)) =
      (finiteWindowCount a X : ℝ).toEReal := by simp
  rw [hco] at hbig
  exact (not_lt_of_ge (le_of_lt hsmall)) (EReal.coe_lt_coe_iff.mp hbig)


theorem wishpool_disproof : ¬ wishpool_target_prop := by
  apply neg_frozen_of_real_counterexample
  intro a c X₀ hp hm hc
  have count_eq (X : ℝ) : finiteWindowCount a X = Erdos873.F_A a X := by
    unfold finiteWindowCount Erdos873.F_A
    congr 1
    ext i
    simp only [Finset.mem_filter, windowLCM_eq, Erdos873.windowLcm, Erdos873.tripleLcm]
    exact ⟨fun h => Finset.mem_filter.mpr h, fun h => Finset.mem_filter.mp h⟩
  obtain ⟨X, hX, hlt⟩ := Erdos873.exists_real_counterexample (X₀ := X₀) hp hm hc
  exact ⟨X, hX, count_eq X ▸ hlt⟩
