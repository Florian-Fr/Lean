module

public import NeuralCodes.Digits

/-!
# Enumerating polynomial ranges

Each cursor position contributes the least significant digit of an index. Iterating
over these positions for every preceding index enumerates the range in increasing order.
The leading digit ranges over a fixed list.
-/

@[expose] public section

namespace NeuralCodes.Cook

variable {X Y : Type} {C : Ctx X} {D : Ctx Y} {ρ : Y → X}

/-- An index available in an enclosing context remains available in an extension. -/
theorem Index.lift {i : X → ℕ} {c d : ℕ} (h : Index C c d i) (e : Ext C D ρ) :
    Index D c d (fun y => i (ρ y)) := by
  induction d generalizing i with
  | zero =>
    rw [Index] at h ⊢
    obtain ⟨a, ha, he⟩ := h
    exact ⟨a, ha, fun y => he (ρ y)⟩
  | succ d ih =>
    rw [Index] at h ⊢
    obtain ⟨u, v, hu, ⟨a, ha, hv⟩, he⟩ := h
    let v' : (y : Y) → Pos (D.word y) := fun y =>
      ⟨(v (ρ y)).val, by rw [e.word]; exact (v (ρ y)).isLt⟩
    refine ⟨_, v', ih hu, ⟨a, lt_of_lt_of_le ha e.le, ?_⟩, ?_⟩
    · intro y
      change D.track a y = ((D.word y).drop (v (ρ y)).val).map some
      rw [e.track a ha y, hv, e.word]
    · intro y
      change i (ρ y) = u (ρ y) * ((D.word y).length + 1) + (v (ρ y)).val
      rw [he, e.word]

private theorem range_fin (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i h k
  rw [List.getElem_range, List.getElem_map, List.getElem_finRange]
  rfl

private theorem range_mul (m n : ℕ) (g : ℕ → Tape) :
    (List.range (m * n)).flatMap g = (List.range m).flatMap fun i =>
      (List.range n).flatMap fun j => g (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.range_succ, List.flatMap_append, ih,
      List.flatMap_map, List.flatMap_append, List.flatMap_singleton]

private theorem push_ext (e : Ext C D ρ) :
    Ext C (push D) (fun y => ρ y.1) := by
  refine ⟨fun y => e.word y.1, e.le.trans (Nat.le_succ _), ?_⟩
  intro a ha y
  have h : a ≠ D.used := (ha.trans_le e.le).ne
  simp [push, h, e.track a ha]

private theorem push_self (D : Ctx Y) : Ext D (push D) Sigma.fst := by
  refine ⟨fun _ => rfl, Nat.le_succ _, ?_⟩
  intro a ha y
  simp [push, ha.ne]

/-- Print a block for each index in the polynomial range. The body may access the
index and every cursor from the enclosing context. -/
theorem Write.range {f : X → ℕ → Tape} (c d : ℕ)
    (h : ∀ {Y : Type} (D : Ctx Y) (ρ : Y → X), Ext C D ρ →
      ∀ i : Y → ℕ, Index D c d i → Write D (fun y => f (ρ y) (i y))) :
    Write C (fun x => (List.range (span c d (C.word x))).flatMap (f x)) := by
  induction d generalizing f with
  | zero =>
    simp only [span, pow_zero, Nat.mul_one, range_fin, List.flatMap_map]
    apply Write.flatMap
    intro a
    exact h C id ⟨fun _ => rfl, le_rfl, fun _ _ _ => rfl⟩ (fun _ => a.val)
      (by rw [Index]; exact ⟨a.val, a.isLt, fun _ => rfl⟩)
  | succ d ih =>
    let g := fun (x : X) i => (List.range ((C.word x).length + 1)).flatMap fun j =>
      f x (i * ((C.word x).length + 1) + j)
    refine (ih (f := g) ?_).congr ?_
    · intro Y D ρ e i hi
      let b := fun (y : Y) (v : Pos (D.word y)) =>
        f (ρ y) (i y * ((D.word y).length + 1) + v.val)
      refine (Write.positions (C := D) (f := b) ?_).congr ?_
      · refine h (push D) _ (push_ext e)
          (fun y => i y.1 * ((D.word y.1).length + 1) + y.2.val) ?_
        rw [Index]
        refine ⟨_, (fun y => y.2), hi.lift (push_self D), ?_, fun _ => rfl⟩
        exact ⟨D.used, Nat.lt_succ_self _, fun y => by simp [push]⟩
      · intro y
        unfold g
        rw [← e.word y, range_fin, List.flatMap_map]
    · intro x
      rw [show span c (d + 1) (C.word x) =
        span c d (C.word x) * ((C.word x).length + 1) by rw [span, span, pow_succ, Nat.mul_assoc],
        range_mul]

end NeuralCodes.Cook
