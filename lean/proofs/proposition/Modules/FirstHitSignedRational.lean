import FirstHitAvoidBridge

open D5.S1.Words.Forbidden.ForbiddenWordCounting
open D5.S1.Words.Forbidden.ForbiddenWordGrowth
open D5.S1.Words.Forbidden.ForbiddenWordRationalBoundary
open D5.S1.Words.Forbidden.BorderImbalanceExclusion
open scoped BigOperators

theorem FirstHit.tail_imbalance (w : List Bool) {j : ℕ} (hj : j ≤ w.length) :
    (2 * ((w.drop j).count true : ℝ) - (w.length - j : ℕ)) -
      (2 * (w.count true : ℝ) - w.length) = -(D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w j : ℝ) := by
  have hc := congrArg (fun u : List Bool => u.count true) (List.take_append_drop j w)
  simp only [List.count_append] at hc
  unfold D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance
  rw [List.length_take_of_le hj]
  push_cast
  have hcr : ((w.take j).count true : ℝ) + ((w.drop j).count true : ℝ) = (w.count true : ℝ) := by
    exact_mod_cast hc
  have hlen : (w.length : ℝ) = (j : ℝ) + ((w.length - j : ℕ) : ℝ) := by
    exact_mod_cast (show w.length = j + (w.length - j) by omega)
  linarith

theorem FirstHit.overlap_imbalance_difference (w : List Bool) {x : ℝ} (hx : x ≠ 0) :
    overlapMomentEval w x - (2 * (w.count true : ℝ) - w.length) * overlapEval w x =
      -(x ^ w.length * hEval w (1 / x)) := by
  rw [hEval_eq_border_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  unfold overlapMomentEval overlapEval
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle := (mem_borderLengths.mp hj).2.1
  have hpow : x ^ w.length * (1 / x) ^ j = x ^ (w.length - j) := by
    calc
      _ = (x ^ (w.length - j) * x ^ j) * (1 / x) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjle]
      _ = _ := by rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx), mul_one]
  calc
    _ = ((2 * ((w.drop j).count true : ℝ) - (w.length - j : ℕ)) -
        (2 * (w.count true : ℝ) - w.length)) * x ^ (w.length - j) := by ring
    _ = _ := by rw [FirstHit.tail_imbalance w hjle, ← hpow]; ring

theorem FirstHit.denom_pos (w : List Bool) {x : ℝ} (hx : 0 < x) (hhalf : x ≤ 1 / 2) :
    0 < denomEval w x := by
  have hC : 0 ≤ overlapEval w x := by
    unfold overlapEval
    exact Finset.sum_nonneg fun _ _ => pow_nonneg hx.le _
  unfold denomEval
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hC) (pow_pos hx _)

theorem FirstHit.avoid_imbalance_rational {w : List Bool} (hw : w ≠ []) {x : ℝ}
    (hx : 0 < x) (hhalf : x ≤ 1 / 2) :
    seriesEval (realImbalanceSeries w) x * (denomEval w x)^2 =
      -(x ^ w.length)^2 * hEval w (1 / x) := by
  have hrate : growthRate w hw * x < 1 := by
    have hl := mul_lt_mul_of_pos_right (growthRate_lt_two hw) hx
    linarith
  have hA := scalar_counting_identity hw hx.le hrate
  have hB := scalar_moment_identity hw hx.le hrate
  have hsign : seriesEval (realImbalanceSeries w) x * (denomEval w x)^2 =
      overlapMomentEval w x * denomEval w x -
      overlapEval w x * denomMomentEval w x := by
    linear_combination denomEval w x * hB - denomMomentEval w x * hA
  rw [hsign]
  unfold denomEval denomMomentEval
  calc
    _ = x ^ w.length *
        (overlapMomentEval w x - (2 * (w.count true : ℝ) - w.length) * overlapEval w x) := by ring
    _ = _ := by rw [FirstHit.overlap_imbalance_difference w hx.ne']; ring
