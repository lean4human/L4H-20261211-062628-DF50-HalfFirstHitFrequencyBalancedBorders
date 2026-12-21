import Mathlib

theorem FirstHit.infix_append_singleton_cases {α : Type*} {w u : List α} {b : α}
    (h : List.IsInfix w (u ++ [b])) :
    List.IsInfix w u ∨ List.IsSuffix w (u ++ [b]) := by
  obtain ⟨p, t, he⟩ := h
  induction t using List.reverseRecOn with
  | nil =>
    exact Or.inr ⟨p, by simpa using he⟩
  | append_singleton t c _ =>
    rw [← List.append_assoc] at he
    have hc : c = b := by
      have hl := congrArg List.getLast? he
      simpa using hl
    subst c
    exact Or.inl ⟨p, t, List.append_cancel_right he⟩
