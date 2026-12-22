module

public import NeuralCodes.DigitTests
public import NeuralCodes.DigitLoop
public import NeuralCodes.GridWord

/-!
# Unary output for addresses in the tableau

An index is the number of smaller indices in the same range. For each smaller index
one can emit a single symbol or a whole row of symbols. These loops print the row
and column contributions to the address of a cell.
-/

@[expose] public section

namespace NeuralCodes.Cook

variable {X : Type} {C : Ctx X} {f g i j : X → ℕ} {c d : ℕ}

/-- Print a unary count without a terminator. -/
def Count (C : Ctx X) (n : X → ℕ) : Prop :=
  Write C (fun x => List.replicate (n x) (some true))

theorem Count.const (n : ℕ) : Count C (fun _ => n) := Write.const _

theorem Count.add (hf : Count C f) (hg : Count C g) :
    Count C (fun x => f x + g x) :=
  (Write.append hf hg).congr (fun x => (List.replicate_add (f x) (g x) _).symm)

theorem Count.mul_const (hf : Count C f) (k : ℕ) : Count C (fun x => f x * k) := by
  induction k with
  | zero => simpa using (Count.const (C := C) 0)
  | succ k ih => simpa only [Nat.mul_succ] using ih.add hf

theorem Count.block (hf : Count C f) : Write C (fun x => (block (f x)).map some) := by
  apply (Write.append hf (Write.const [some false])).congr
  intro x
  simp [Cook.block]

private theorem rows (m n : ℕ) :
    ((List.range m).flatMap fun _ => List.replicate n (some true)) =
      List.replicate (m * n) (some true) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      Nat.succ_mul, List.replicate_add]

private theorem initial (m n k : ℕ) (h : k ≤ m) :
    ((List.range m).flatMap fun j => if j < k then List.replicate n (some true) else []) =
      List.replicate (k * n) (some true) := by
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    simp [hk]
  | succ m ih =>
    by_cases hk : k ≤ m
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ite_eq_right (by omega),
        List.append_nil]
      exact ih hk
    have he : k = m + 1 := by omega
    subst k
    refine List.flatMap_congr (fun j hj => ite_eq_left (List.mem_range.mp hj)) |>.trans (rows _ n)

/-- A represented index belongs to its polynomial range. -/
theorem Index.bound (hi : Index C c d i) (x : X) : i x < span c d (C.word x) := by
  induction d generalizing i with
  | zero =>
    obtain ⟨a, ha, he⟩ := hi
    simpa [span, he] using ha
  | succ d ih =>
    obtain ⟨a, u, ha, -, he⟩ := hi
    have hb := Nat.mul_le_mul_right ((C.word x).length + 1) (ih ha)
    rw [Nat.succ_mul] at hb
    rw [he, show span c (d + 1) (C.word x) =
      span c d (C.word x) * ((C.word x).length + 1) by rw [span, span, pow_succ, Nat.mul_assoc]]
    have := (u x).isLt
    omega

/-- One symbol per available index. -/
theorem Count.full (C : Ctx X) (c d : ℕ) : Count C (fun x => span c d (C.word x)) := by
  apply (Write.range (C := C) (f := fun _ _ => [some true]) c d
    (fun _ _ _ _ _ => Write.const _)).congr
  intro x
  simpa using rows (span c d (C.word x)) 1

/-- The number of cells in a square array. -/
theorem Count.square (C : Ctx X) (c d : ℕ) :
    Count C (fun x => span c d (C.word x) * span c d (C.word x)) := by
  let f := fun (x : X) (_ : ℕ) => List.replicate (span c d (C.word x)) (some true)
  refine (Write.range (C := C) (f := f) c d ?_).congr (fun x => rows _ _)
  intro Y D ρ e _ _
  exact Write.congr (Count.full D c d) (fun y => by simp [f, e.word])

private theorem repeat_before (hi : Index C c d i)
    (h : ∀ {Y : Type} (D : Ctx Y) (ρ : Y → X), Ext C D ρ → Count D (fun y => f (ρ y))) :
    Count C (fun x => i x * f x) := by
  let w := fun (x : X) (k : ℕ) => if k < i x then List.replicate (f x) (some true) else []
  refine (Write.range (C := C) (f := w) c d ?_).congr (fun x => initial _ _ _ (hi.bound x).le)
  intro Y D ρ e k hk
  exact Write.branch (hk.lt (hi.lift e)) (h D ρ e) (Write.const [])

/-- Print the unary address of a tagged cell in the tableau. -/
theorem Index.address_count (hi : Index C c d i) (hj : Index C c d j)
    {B : Type} [Fintype B] (b : B) :
    Count C (fun x => address (span c d (C.word x)) (i x) (j x) b) := by
  have hrow : Count C (fun x => i x * span c d (C.word x)) := by
    refine repeat_before hi ?_
    intro Y D ρ e
    exact Write.congr (Count.full D c d) (fun y => by simp [e.word])
  have hcol : Count C j := by
    simpa only [Nat.mul_one] using
      (repeat_before (f := fun _ => 1) hj (fun _ _ _ => Count.const 1))
  exact ((hrow.add hcol).mul_const (Fintype.card B)).add (Count.const (Fintype.equivFin B b).val)

end NeuralCodes.Cook
