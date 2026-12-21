import FirstHitSignedRational

open D5.S1.Words.Forbidden.ForbiddenWordCounting
open D5.S1.Words.Forbidden.ForbiddenWordGrowth
open Filter
open scoped BigOperators Topology

theorem FirstHit.hit_count_nonneg (w : List Bool) (n : ℕ) :
    0 ≤ FirstHit.hitSum w n (fun _ => 1) := by
  classical
  unfold FirstHit.hitSum
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem FirstHit.hit_mass (w : List Bool) (hw : w ≠ []) :
    HasSum (fun n => FirstHit.hitSum w n (fun _ => 1) * (1 / 2 : ℝ)^(n+1)) 1 := by
  let a := fun n => avoidCount w n * (1 / 2 : ℝ)^n
  have ha : Summable a :=
    avoidCount_summable hw (by norm_num) (by linarith [growthRate_lt_two hw])
  have ha0 : a 0 = 1 := by
    change avoidCount w 0 * (1 / 2 : ℝ)^0 = 1
    rw [← FirstHit.avoidSum_one]
    classical
    simp [FirstHit.avoidSum, hw]
  have hterm (n : ℕ) :
      FirstHit.hitSum w n (fun _ => 1) * (1 / 2 : ℝ)^(n+1) = a n - a (n+1) := by
    have h := FirstHit.hit_add_avoid_count w n
    rw [show FirstHit.hitSum w n (fun _ => 1) =
      2 * avoidCount w n - avoidCount w (n+1) by linarith only [h]]
    simp only [a, pow_succ]
    ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n =>
    mul_nonneg (FirstHit.hit_count_nonneg w n) (by positivity))]
  simp_rw [hterm, Finset.sum_range_sub', ha0]
  simpa using tendsto_const_nhds.sub ha.tendsto_atTop_zero
