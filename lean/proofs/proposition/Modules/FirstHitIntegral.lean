import FirstHitSignedRational

open MeasureTheory Set
open scoped BigOperators

theorem FirstHit.power_series_integral (a : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hs : Summable (fun n => |a n| * r^n)) :
    IntervalIntegrable (fun x : ℝ => ∑' n, a n * x^n) volume 0 r ∧
      (∫ x : ℝ in 0..r, ∑' n, a n * x^n) =
        ∑' n, a n * r^(n+1) / (n+1 : ℝ) := by
  have hbound (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 r) : ‖a n * x^n‖ ≤ |a n| * r^n := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (abs_nonneg _)
  have hCont : ContinuousOn (fun x : ℝ => ∑' n, a n * x^n) (Icc 0 r) :=
    continuousOn_tsum (fun n => by fun_prop) hs hbound
  refine ⟨hCont.intervalIntegrable_of_Icc hr, ?_⟩
  have hint (n : ℕ) : Integrable (fun x : ℝ => a n * x ^ n) (volume.restrict (Ioc 0 r)) :=
    ((show Continuous fun x : ℝ => a n * x ^ n by fun_prop).intervalIntegrable 0 r).1
  have hboundInt (n : ℕ) :
      (∫ x : ℝ, ‖a n * x ^ n‖ ∂volume.restrict (Ioc 0 r)) ≤ (|a n| * r^n) * r := by
    have hmeas := measurableSet_Ioc (a := (0 : ℝ)) (b := r)
    calc
      _ ≤ ∫ _x : ℝ, |a n| * r^n ∂volume.restrict (Ioc 0 r) := by
        apply integral_mono_ae (hint n).norm (integrable_const _)
        change ∀ᵐ x ∂volume.restrict (Ioc 0 r), ‖a n * x^n‖ ≤ |a n| * r^n

        rw [ae_restrict_iff' hmeas]
        exact Filter.Eventually.of_forall fun x hx => hbound n x ⟨hx.1.le,hx.2⟩
      _ = _ := by
        rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
        simp [ENNReal.toReal_ofReal hr, mul_comm]
  have hsumInt : Summable (fun n => ∫ x : ℝ, ‖a n * x^n‖ ∂volume.restrict (Ioc 0 r)) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) hboundInt
    exact hs.mul_right r
  rw [intervalIntegral.integral_of_le hr, ← integral_tsum_of_summable_integral_norm hint hsumInt]
  apply tsum_congr
  intro n
  rw [← intervalIntegral.integral_of_le hr, intervalIntegral.integral_const_mul, integral_pow]
  have hpos : 0 < n + 1 := Nat.succ_pos n
  rw [zero_pow hpos.ne', sub_zero]
  ring
