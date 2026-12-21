-- trureturing-ref: 546e48de4ea87595ec83f4c7b676f386ff6bca4b
import Target
import FirstHitMass
import FirstHitIntegralSign

open D5.S1.Words.Forbidden.ForbiddenWordCounting
open scoped BigOperators

noncomputable def FirstHit.expectedTerm (w : List Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (fun u : Fin (n + 1) → Bool =>
      List.IsSuffix w (List.ofFn u) ∧ ¬ List.IsInfix w ((List.ofFn u).take n)),
    ((List.count true (List.ofFn u) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ)^(n+1)

noncomputable def FirstHit.massTerm (w : List Bool) (n : ℕ) : ℝ :=
  FirstHit.hitSum w n (fun _ => 1) * (1 / 2 : ℝ)^(n+1)

noncomputable def FirstHit.biasTerm (w : List Bool) (n : ℕ) : ℝ :=
  FirstHit.hitSum w n FirstHit.imbalance * (1 / 2 : ℝ)^(n+1) / (n+1 : ℝ)

theorem FirstHit.term_decompose (w : List Bool) (n : ℕ) :
    FirstHit.expectedTerm w n = (1 / 2 : ℝ) * FirstHit.massTerm w n +
      (1 / 2 : ℝ) * FirstHit.biasTerm w n := by
  classical
  unfold FirstHit.expectedTerm FirstHit.massTerm FirstHit.biasTerm FirstHit.hitSum
  rw [Finset.sum_filter]
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  split
  · simp only [FirstHit.imbalance, List.length_ofFn, Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · simp

theorem FirstHit.bias_summable {w : List Bool} (hw : w ≠ []) :
    Summable (FirstHit.biasTerm w) := by
  have hs := FirstHit.signed_hit_abs_summable hw (x := 1 / 2) (by norm_num) le_rfl
  apply Summable.of_norm_bounded (hs.mul_right (1 / 2))
  intro n
  rw [FirstHit.biasTerm, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (n+1)),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), pow_succ (1 / 2 : ℝ) n, ← mul_assoc]
  exact div_le_self (by positivity) (by linarith [(show (0 : ℝ) ≤ n by positivity)])

theorem FirstHit.expected_sum {w : List Bool} (hw : w ≠ []) :
    HasSum (FirstHit.expectedTerm w)
      ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (∫ x : ℝ in (0 : ℝ)..(1 / 2 : ℝ), FirstHit.signedDensity w x)) := by
  have hs := FirstHit.signed_hit_abs_summable hw (x := 1 / 2) (by norm_num) le_rfl
  have hi := (FirstHit.power_series_integral _ (by norm_num) hs).2
  change (∫ x : ℝ in (0 : ℝ)..(1 / 2 : ℝ), FirstHit.signedDensity w x) = ∑' n, FirstHit.biasTerm w n at hi
  have hm := (FirstHit.hit_mass w hw).mul_left (1 / 2 : ℝ)
  simp only [mul_one] at hm
  rw [hi]
  refine (hm.add
    ((FirstHit.bias_summable hw).hasSum.mul_left (1 / 2 : ℝ))).congr_fun ?_
  intro n
  exact FirstHit.term_decompose w n

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro w hw
  change HasSum (FirstHit.expectedTerm w) (1 / 2 : ℝ) ↔ _
  refine Iff.trans ?_ (show BalancedBorders w ↔ _ from ?_)
  swap
  · exact ⟨fun h b hne hp hs => h b ⟨hne, hp, hs⟩,
      fun h b hb => h b hb.1 hb.2.1 hb.2.2⟩
  rw [← FirstHit.signed_integral_zero_iff hw]
  constructor
  · intro h
    have eq := (FirstHit.expected_sum hw).unique h
    linarith only [eq]
  · intro h
    simpa only [h, mul_zero, add_zero] using FirstHit.expected_sum hw
