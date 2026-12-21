import FirstHitSeries
import FirstHitIntegral
import FirstHitSign

open D5.S1.Words.Forbidden.ForbiddenWordCounting
open D5.S1.Words.Forbidden.ForbiddenWordRationalBoundary
open D5.S1.Words.Forbidden.BorderImbalanceExclusion
open Set MeasureTheory

noncomputable def FirstHit.signedDensity (w : List Bool) (x : ℝ) : ℝ :=
  ∑' n, FirstHit.hitSum w n FirstHit.imbalance * x^n

theorem FirstHit.signed_density_factor {w : List Bool} (hw : w ≠ []) {x : ℝ}
    (hx : 0 < x) (hhalf : x ≤ 1 / 2) :
    (x * denomEval w x ^ 2) * FirstHit.signedDensity w x =
      ((1 - 2*x) * (x ^ w.length)^2) * hEval w (1 / x) := by
  have hs := FirstHit.signed_series_identity hw hx hhalf
  change x * FirstHit.signedDensity w x = _ at hs
  calc
    _ = (x * FirstHit.signedDensity w x) * denomEval w x ^ 2 := by ring
    _ = (2*x-1) * (seriesEval (realImbalanceSeries w) x * denomEval w x ^ 2) := by rw [hs]; ring
    _ = _ := by rw [FirstHit.avoid_imbalance_rational hw hx hhalf]; ring

theorem FirstHit.signed_integral_zero_iff {w : List Bool} (hw : w ≠ []) :
    (∫ x : ℝ in (0 : ℝ)..(1 / 2 : ℝ), FirstHit.signedDensity w x) = 0 ↔ BalancedBorders w := by
  have hint : IntervalIntegrable (FirstHit.signedDensity w) volume 0 (1 / 2) :=
    (FirstHit.power_series_integral _ (by norm_num)
      (FirstHit.signed_hit_abs_summable hw (by norm_num) le_rfl)).1
  have hpositive (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
      0 < x * denomEval w x ^ 2 ∧ 0 < (1 - 2*x) * (x ^ w.length)^2 :=
    ⟨mul_pos hx.1 (pow_pos (FirstHit.denom_pos w hx.1 hx.2.le) _),
      mul_pos (by linarith [hx.2]) (pow_pos (pow_pos hx.1 _) _)⟩
  constructor
  · intro hz
    by_contra hb
    rcases FirstHit.hEval_signed_of_unbalanced hb with hp | hn
    · have h : 0 < ∫ x : ℝ in (0 : ℝ)..(1 / 2 : ℝ), FirstHit.signedDensity w x := by
        apply intervalIntegral.intervalIntegral_pos_of_pos_on hint _ (by norm_num)
        intro x hx
        have hge : 2 ≤ 1 / x := (le_div_iff₀ hx.1).mpr (by linarith [hx.2])
        have hfactor := FirstHit.signed_density_factor hw hx.1 hx.2.le
        have hmul := mul_pos (hpositive x hx).2 (hp _ hge)
        rw [← hfactor] at hmul
        exact pos_of_mul_pos_right hmul (hpositive x hx).1.le
      exact h.ne' hz
    · have h : 0 < ∫ x : ℝ in (0 : ℝ)..(1 / 2 : ℝ), -FirstHit.signedDensity w x := by
        apply intervalIntegral.intervalIntegral_pos_of_pos_on hint.neg _ (by norm_num)
        intro x hx
        have hge : 2 ≤ 1 / x := (le_div_iff₀ hx.1).mpr (by linarith [hx.2])
        have hfactor := FirstHit.signed_density_factor hw hx.1 hx.2.le
        have hmul := mul_neg_of_pos_of_neg (hpositive x hx).2 (hn _ hge)
        rw [← hfactor] at hmul
        exact neg_pos.mpr (neg_of_mul_neg_right hmul (hpositive x hx).1.le)
      rw [intervalIntegral.integral_neg, hz, neg_zero] at h
      exact (lt_irrefl _ h)
  · intro hb
    have heq (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) : FirstHit.signedDensity w x = 0 := by
      have h := FirstHit.signed_density_factor hw hx.1 hx.2
      rw [FirstHit.hEval_of_balanced hb, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero hx.1.ne' (pow_ne_zero _ (FirstHit.denom_pos w hx.1 hx.2).ne'))
    have hc : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc (0 : ℝ) (1 / 2) → FirstHit.signedDensity w x = 0 :=
      Filter.Eventually.of_forall (fun x h => heq x (by
        simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h))
    simpa using intervalIntegral.integral_congr_ae (g := fun _ => 0) hc
