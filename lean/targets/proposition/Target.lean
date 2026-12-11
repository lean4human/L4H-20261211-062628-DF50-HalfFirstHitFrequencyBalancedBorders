import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ w : List Bool, w ≠ [] →
      (HasSum
        (fun k : ℕ =>
          let n := k + 1
          let firstHits : Finset (Fin n → Bool) :=
            Finset.univ.filter (fun bits =>
              let u := List.ofFn bits
              List.IsSuffix w u ∧ ¬ List.IsInfix w (u.take k))
          Finset.sum firstHits (fun bits =>
            ((List.count true (List.ofFn bits) : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ n))
        (1 / 2 : ℝ) ↔
        ∀ b : List Bool, b ≠ [] → List.IsPrefix b w → List.IsSuffix b w →
          2 * List.count true b = b.length)
