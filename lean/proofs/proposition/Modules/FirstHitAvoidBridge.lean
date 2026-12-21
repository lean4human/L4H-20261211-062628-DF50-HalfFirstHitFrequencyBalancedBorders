import FirstHitCounts
import D5.S1.Words.Forbidden.ForbiddenWordRationalBoundary

open D5.S1.Words.Forbidden.ForbiddenWordCounting
open D5.S1.Words.Forbidden.ForbiddenWordGrowth
open D5.S1.Words.Forbidden.ForbiddenWordRationalBoundary
open scoped BigOperators

theorem FirstHit.avoidSum_eq (w : List Bool) (m : ℕ) (f : List Bool → ℝ) :
    FirstHit.avoidSum w m f = ∑ u ∈ omega w m, f u := by
  classical
  unfold FirstHit.avoidSum omega words
  rw [Finset.sum_filter, Finset.sum_image (fun _ _ _ _ h => List.ofFn_injective h)]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : List.IsInfix w (List.ofFn u) <;> simp [h]

theorem FirstHit.avoidSum_one (w : List Bool) (m : ℕ) :
    FirstHit.avoidSum w m (fun _ => 1) = avoidCount w m := by
  rw [FirstHit.avoidSum_eq, avoidCount]
  simp

theorem FirstHit.avoidSum_imbalance (w : List Bool) (m : ℕ) :
    FirstHit.avoidSum w m FirstHit.imbalance =
      PowerSeries.coeff m (realImbalanceSeries w) := by
  rw [FirstHit.avoidSum_eq, realImbalanceSeries, PowerSeries.coeff_mk]
  unfold FirstHit.imbalance avoidOnes avoidCount
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ _u ∈ omega w m, (m : ℝ) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [(mem_omega.mp hu).1]
    _ = _ := by simp [mul_comm]

theorem FirstHit.hit_add_avoid_count (w : List Bool) (m : ℕ) :
    FirstHit.hitSum w m (fun _ => 1) + avoidCount w (m+1) = 2 * avoidCount w m := by
  rw [← FirstHit.avoidSum_one, FirstHit.hit_add_avoid, ← FirstHit.avoidSum_one]
  unfold FirstHit.avoidSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  split <;> norm_num

theorem FirstHit.hit_imbalance_eq (w : List Bool) (m : ℕ) :
    FirstHit.hitSum w m FirstHit.imbalance =
      2 * PowerSeries.coeff m (realImbalanceSeries w) -
        PowerSeries.coeff (m+1) (realImbalanceSeries w) := by
  have h := FirstHit.hit_add_avoid_imbalance w m
  rw [FirstHit.avoidSum_imbalance, FirstHit.avoidSum_imbalance] at h
  linarith
