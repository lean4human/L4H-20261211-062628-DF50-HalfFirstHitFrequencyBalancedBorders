import FirstHitSignedRational
import FirstHitDominance

open D5.S1.Words.Forbidden.ForbiddenWordCounting
open D5.S1.Words.Forbidden.BorderImbalanceExclusion
open Finset

theorem FirstHit.prefix_imbalance_le {w : List Bool} {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ w.length) :
    |(D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w k : ℝ) - (D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w j : ℝ)| ≤ (k - j : ℕ) := by
  have hlk := List.length_take_of_le (l := w) hk
  have hlj := List.length_take_of_le (l := w) (hjk.trans hk)
  have ht := congrArg (fun u : List Bool => u.count true) (List.take_append_drop j (w.take k))
  simp only [List.count_append, List.take_take, Nat.min_eq_left hjk] at ht
  have htail := List.count_le_length (a := true) (l := (w.take k).drop j)
  rw [List.length_drop, hlk] at htail
  have hi : |D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w k - D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w j| ≤ ((k - j : ℕ) : ℤ) := by
    unfold D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance
    rw [hlk, hlj, abs_le]
    constructor <;> omega
  exact_mod_cast hi

theorem FirstHit.hEval_of_balanced {w : List Bool} (hb : BalancedBorders w) (x : ℝ) :
    hEval w x = 0 := by
  rw [hEval_eq_border_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [(balanced_iff_imbalance_zero w).mp hb j hj]
  simp

theorem FirstHit.hEval_signed_of_unbalanced {w : List Bool} (hb : ¬ BalancedBorders w) :
    (∀ x, 2 ≤ x → 0 < hEval w x) ∨ (∀ x, 2 ≤ x → hEval w x < 0) := by
  classical
  let S := (borderLengths w).filter (fun j => D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w j ≠ 0)
  have hS : S.Nonempty := by
    rw [balanced_iff_imbalance_zero] at hb
    push Not at hb
    obtain ⟨j,hj,h⟩ := hb
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩
  let k := S.max' hS
  obtain ⟨hkb, hk⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  change k ∈ borderLengths w at hkb
  change D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w k ≠ 0 at hk

  have hkn := (mem_borderLengths.mp hkb).2.1
  have hzero (j : ℕ) (h : k < j) : signedCoeff w j = 0 := by
    unfold signedCoeff
    by_cases hj : j ∈ borderLengths w
    · have hz : D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w j = 0 := by
        by_contra hn
        exact h.not_ge (S.le_max' j (Finset.mem_filter.mpr ⟨hj,hn⟩))
      simp [hj,hz]
    · simp [hj]
  have hsum (x : ℝ) : hEval w x = ∑ j ∈ range (k+1), signedCoeff w j * x^j := by
    unfold hEval
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro j hj hn
    have hjk : k < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
    rw [hzero j hjk, zero_mul]
  have hmain (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hK : 1 ≤ ε * (D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w k : ℝ)) :
      ∀ x, 2 ≤ x → 0 < ε * hEval w x := by
    intro x hx
    have hc (j : ℕ) (hjk : j ≤ k) :
        1 - ((k-j : ℕ) : ℝ) ≤ ε * signedCoeff w j := by
      unfold signedCoeff
      by_cases hj : j ∈ borderLengths w
      · rw [ite_eq_left hj]
        have h := abs_le.mp (FirstHit.prefix_imbalance_le hjk hkn)
        rcases hε with rfl | rfl <;> linarith only [h.1,h.2,hK]
      · rw [ite_eq_right hj, mul_zero]
        have hne : j ≠ k := fun he => hj (he.symm ▸ hkb)
        have hm : 1 ≤ k - j := by omega
        have hm' : (1 : ℝ) ≤ ((k-j : ℕ) : ℝ) := by exact_mod_cast hm
        linarith
    have hh := firstHitLongestBorderPositive (fun j => ε * signedCoeff w j) k hx hc
    rw [hsum, Finset.mul_sum]
    simpa only [mul_assoc] using hh
  rcases lt_or_gt_of_ne hk with h | h
  · right
    have hl : (D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w k : ℝ) ≤ -1 := by exact_mod_cast (show D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w k ≤ -1 by omega)
    intro x hx
    have hp := hmain (-1) (Or.inr rfl) (by linarith only [hl]) x hx
    linarith only [hp]
  · left
    have hl : (1 : ℝ) ≤ (D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w k : ℝ) := by
      exact_mod_cast (show 1 ≤ D5.S1.Words.Forbidden.ForbiddenWordCounting.imbalance w k by omega)
    simpa using hmain 1 (Or.inl rfl) (by simpa using hl)
