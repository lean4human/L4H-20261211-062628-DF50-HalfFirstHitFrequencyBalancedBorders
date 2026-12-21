import Mathlib

def firstHitLower (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (1 - ((k-j : ℕ) : ℝ)) * x^j

theorem firstHitLower_step (k : ℕ) (x : ℝ) :
    firstHitLower (k+1) x = x * firstHitLower k x - (k : ℝ) := by
  unfold firstHitLower
  rw [Finset.sum_range_succ', Finset.mul_sum]
  push_cast
  simp only [pow_zero, mul_one]
  have hsum :
      (∑ j ∈ Finset.range (k+1), (1 - ((k-j : ℕ) : ℝ)) * x^(j+1)) =
      ∑ j ∈ Finset.range (k+1), x * ((1 - ((k-j : ℕ) : ℝ)) * x^j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ]
    ring
  rw [hsum]
  ring

theorem firstHitLower_ge (k : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    (k : ℝ) + 1 ≤ firstHitLower k x := by
  induction k with
  | zero => simp [firstHitLower]
  | succ k ih =>
      rw [firstHitLower_step]
      simp only [Nat.cast_succ]
      have hx0 : 0 ≤ x := by linarith
      have hk : 0 ≤ (k : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left ih hx0,
        mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem firstHitLongestBorderPositive (a : ℕ → ℝ) (k : ℕ) {x : ℝ}
    (hx : 2 ≤ x)
    (hcoeff : ∀ j ≤ k, 1 - ((k-j : ℕ) : ℝ) ≤ a j) :
    0 < ∑ j ∈ Finset.range (k+1), a j * x^j := by
  have hbound : firstHitLower k x ≤ ∑ j ∈ Finset.range (k+1), a j * x^j := by
    unfold firstHitLower
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right
      (hcoeff j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj))
      (pow_nonneg (by linarith) _)
  have hk : 0 ≤ (k : ℝ) := by positivity
  linarith [firstHitLower_ge k hx]
