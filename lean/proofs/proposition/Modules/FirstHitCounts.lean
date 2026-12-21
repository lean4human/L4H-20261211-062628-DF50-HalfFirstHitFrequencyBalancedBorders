import FirstHitPrefix

open scoped BigOperators

theorem FirstHit.ofFn_snoc {α : Type*} {n : ℕ} (xs : Fin n → α) (x : α) :
    List.ofFn (Fin.snoc xs x) = List.ofFn xs ++ [x] := by
  rw [Fin.snoc_eq_append, List.ofFn_fin_append]
  simp [List.ofFn_succ]

noncomputable def FirstHit.avoidSum (w : List Bool) (n : ℕ) (f : List Bool → ℝ) : ℝ := by
  classical
  exact ∑ u : Fin n → Bool, if List.IsInfix w (List.ofFn u) then 0 else f (List.ofFn u)

noncomputable def FirstHit.hitSum (w : List Bool) (n : ℕ) (f : List Bool → ℝ) : ℝ := by
  classical
  exact ∑ u : Fin (n + 1) → Bool,
    if List.IsSuffix w (List.ofFn u) ∧ ¬ List.IsInfix w ((List.ofFn u).take n)
    then f (List.ofFn u) else 0

theorem FirstHit.partition_summand (w u : List Bool) (b : Bool) (f : List Bool → ℝ) :
    (if List.IsSuffix w (u ++ [b]) ∧ ¬ List.IsInfix w ((u ++ [b]).take u.length)
      then f (u ++ [b]) else 0) +
    (if List.IsInfix w (u ++ [b]) then 0 else f (u ++ [b])) =
      if List.IsInfix w u then 0 else f (u ++ [b]) := by
  classical
  by_cases h : List.IsInfix w u
  · have he := h.trans (List.prefix_append u [b]).isInfix
    simp [h, he]
  · by_cases he : List.IsInfix w (u ++ [b])
    · have hs := (FirstHit.infix_append_singleton_cases he).resolve_left h
      simp [h, he, hs]
    · simp [h, he, show ¬ List.IsSuffix w (u ++ [b]) from fun hs => he hs.isInfix]

theorem FirstHit.hit_add_avoid (w : List Bool) (n : ℕ) (f : List Bool → ℝ) :
    FirstHit.hitSum w n f + FirstHit.avoidSum w (n + 1) f =
      FirstHit.avoidSum w n (fun u => f (u ++ [true]) + f (u ++ [false])) := by
  classical
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    Fin.snocEquiv (fun _ => Bool)
  unfold FirstHit.hitSum FirstHit.avoidSum
  rw [← Finset.sum_add_distrib, ← e.sum_comp, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_bool]
  change ((if List.IsSuffix w (List.ofFn (Fin.snoc u true)) ∧
      ¬ List.IsInfix w ((List.ofFn (Fin.snoc u true)).take n)
      then f (List.ofFn (Fin.snoc u true)) else 0) +
      (if List.IsInfix w (List.ofFn (Fin.snoc u true)) then 0 else f (List.ofFn (Fin.snoc u true)))) +
    ((if List.IsSuffix w (List.ofFn (Fin.snoc u false)) ∧
      ¬ List.IsInfix w ((List.ofFn (Fin.snoc u false)).take n)
      then f (List.ofFn (Fin.snoc u false)) else 0) +
      (if List.IsInfix w (List.ofFn (Fin.snoc u false)) then 0 else f (List.ofFn (Fin.snoc u false)))) =
    _
  simp_rw [FirstHit.ofFn_snoc]
  have htrue := FirstHit.partition_summand w (List.ofFn u) true f
  have hfalse := FirstHit.partition_summand w (List.ofFn u) false f
  simp only [List.length_ofFn] at htrue hfalse
  rw [htrue, hfalse]
  split <;> simp

def FirstHit.imbalance (u : List Bool) : ℝ := 2 * (u.count true : ℝ) - u.length

theorem FirstHit.imbalance_extend_sum (u : List Bool) :
    FirstHit.imbalance (u ++ [true]) + FirstHit.imbalance (u ++ [false]) = 2 * FirstHit.imbalance u := by
  simp [FirstHit.imbalance, List.count_append]
  ring

theorem FirstHit.hit_add_avoid_imbalance (w : List Bool) (n : ℕ) :
    FirstHit.hitSum w n FirstHit.imbalance + FirstHit.avoidSum w (n + 1) FirstHit.imbalance =
      2 * FirstHit.avoidSum w n FirstHit.imbalance := by
  rw [FirstHit.hit_add_avoid]
  unfold FirstHit.avoidSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  dsimp only
  rw [FirstHit.imbalance_extend_sum]
  split <;> simp
