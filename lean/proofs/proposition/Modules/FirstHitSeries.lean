import FirstHitSignedRational

open D5.S1.Words.Forbidden.ForbiddenWordCounting
open D5.S1.Words.Forbidden.ForbiddenWordGrowth
open D5.S1.Words.Forbidden.ForbiddenWordRationalBoundary
open Filter
open scoped BigOperators Topology

theorem FirstHit.rate_mul_lt_one {w : List Bool} (hw : w ≠ []) {x : ℝ}
    (hx : 0 < x) (hhalf : x ≤ 1 / 2) : growthRate w hw * x < 1 := by
  have h := mul_lt_mul_of_pos_right (growthRate_lt_two hw) hx
  linarith

theorem FirstHit.signed_avoid_abs_summable {w : List Bool} (hw : w ≠ []) {x : ℝ}
    (hx : 0 < x) (hhalf : x ≤ 1 / 2) :
    Summable (fun n => |PowerSeries.coeff n (realImbalanceSeries w)| * x^n) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hx.le _)) _
    (weighted_avoidCount_summable hw 1 hx.le (FirstHit.rate_mul_lt_one hw hx hhalf))
  intro n
  simp only [pow_one, realImbalanceSeries, PowerSeries.coeff_mk]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (pow_nonneg hx.le _)
  · linarith [(avoidOnes_bounds w n).1]
  · linarith [(avoidOnes_bounds w n).2]

theorem FirstHit.signed_hit_abs_summable {w : List Bool} (hw : w ≠ []) {x : ℝ}
    (hx : 0 < x) (hhalf : x ≤ 1 / 2) :
    Summable (fun n => |FirstHit.hitSum w n FirstHit.imbalance| * x^n) := by
  let B := fun n => PowerSeries.coeff n (realImbalanceSeries w)
  have hB : Summable (fun n => |B n| * x^n) := FirstHit.signed_avoid_abs_summable hw hx hhalf
  have htail : Summable (fun n => |B (n+1)| * x^n) := by
    have hshift := (summable_nat_add_iff (f := fun n => |B n| * x^n) 1).2 hB
    refine (hshift.mul_right x⁻¹).congr fun n => ?_
    rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hx.le _)) _ ((hB.mul_left 2).add htail)
  intro n
  rw [FirstHit.hit_imbalance_eq]
  change |2 * B n - B (n+1)| * x^n ≤ 2 * (|B n| * x^n) + |B (n+1)| * x^n
  rw [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx.le _)
  simpa only [sub_zero, zero_sub, abs_neg, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    using abs_sub_le (2 * B n) 0 (B (n+1))

theorem FirstHit.signed_series_identity {w : List Bool} (hw : w ≠ []) {x : ℝ}
    (hx : 0 < x) (hhalf : x ≤ 1 / 2) :
    x * (∑' n, FirstHit.hitSum w n FirstHit.imbalance * x^n) =
      (2*x-1) * seriesEval (realImbalanceSeries w) x := by
  let B := fun n => PowerSeries.coeff n (realImbalanceSeries w)
  let a := fun n => B n * x^n
  have ha : Summable a := by
    apply Summable.of_norm_bounded (FirstHit.signed_avoid_abs_summable hw hx hhalf)
    intro n
    simp [a, B, Real.norm_eq_abs, abs_of_pos hx]
  have ha0 : a 0 = 0 := by
    change PowerSeries.coeff 0 (realImbalanceSeries w) * x^0 = 0
    rw [← FirstHit.avoidSum_imbalance]
    classical
    simp [FirstHit.avoidSum, FirstHit.imbalance]
  have htail : Summable (fun n => a (n+1)) := (summable_nat_add_iff 1).2 ha
  have htail_sum : (∑' n, a (n+1)) = ∑' n, a n := by
    simpa [Finset.sum_range_one, ha0] using ha.sum_add_tsum_nat_add 1
  rw [← tsum_mul_left]
  have hterm (n : ℕ) : x * (FirstHit.hitSum w n FirstHit.imbalance * x^n) =
      (2*x) * a n - a (n+1) := by
    rw [FirstHit.hit_imbalance_eq]
    simp only [a, B, pow_succ]
    ring
  simp_rw [hterm]
  rw [(ha.mul_left (2*x)).tsum_sub htail, tsum_mul_left, htail_sum]
  change (2*x) * (∑' n, a n) - ∑' n, a n = (2*x-1) * (∑' n, a n)
  ring
