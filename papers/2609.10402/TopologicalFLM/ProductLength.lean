module

public import TopologicalFLM.PrintedAlgebra

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Table
variable {F : Type} [Field F] {A : Table F} {r k d : ℕ}
/-- A left-associated product of exactly k positive-degree homogeneous
classes, each in the family of subspaces G. -/
inductive Word (A : Table F) (G : ∀ d,Submodule F (A.M d)) : (k d : ℕ) → A.M d → Prop
  | first {d x} : 0 < d → x ∈ G d → Word A G 1 d x
  | next {k a b d x y} : a+b=d → Word A G k a x → 0 < b → y ∈ G b → Word A G (k+1) d (A.mul d a b x y)
def LengthAt (A : Table F) (G : ∀ d,Submodule F (A.M d)) (k : ℕ) :=
  ∃ d,∃ x,Word A G k d x ∧ x ≠ 0
variable {G : ∀ d,Submodule F (A.M d)} {x : A.M d}
theorem Word.pos (h : Word A G k d x) : 0 < k ∧ 0 < d := by cases h <;> omega
theorem Word.part (h : Word A (A.space r 1) k d x) : A.Part r k d x := by
  induction h with
  | first _ hx => exact hx
  | @next k a b d x y he hw hb hy ih =>
    obtain ⟨hl,ha⟩ := hw.pos
    exact .mul (by omega) ⟨ha,hb,he⟩ (by simpa [previous,max_eq_right (by omega : 1 ≤ k)] using ih) hy

theorem span_word (h : A.Part r k d x) (hd : 0 < d) :
    x ∈ Submodule.span F {v | Word A (A.space r 1) k d v} := by
  induction h with
  | unit => omega
  | low h x => exact Submodule.subset_span (Word.first hd (Part.low h x))
  | zero => exact Submodule.zero_mem _
  | add _ _ i j => exact Submodule.add_mem _ (i hd) (j hd)
  | smul t _ i => exact Submodule.smul_mem _ t (i hd)
  | @mul k d a b x y hk ht hx hy ih _ =>
    by_cases h : k=1
    · subst k;exact Submodule.subset_span (Word.first hd (Part.mul hk ht hx hy))
    have hs : previous k + 1 = k := by unfold previous;omega
    let L := (A.mul d a b).flip y
    let S := Submodule.span F {v | Word A (A.space r 1) k d v}
    have hh : Submodule.span F {v | Word A (A.space r 1) (previous k) a v} ≤ S.comap L :=
      Submodule.span_le.mpr (fun z hz => by
        change A.mul _ _ _ z y ∈ S
        have hi := Word.next ht.2.2 hz ht.2.1 (show y ∈ A.space r 1 b from hy)
        rw [hs] at hi
        exact Submodule.subset_span hi)
    exact hh (ih ht.1)

theorem length_at (A : Table F) (r : ℕ) : A.Nonvanishing r = LengthAt A (A.space r 1) := by
  funext k;apply propext
  constructor
  · rintro ⟨d,hd,x,hx,hne⟩
    by_contra h
    have hz : Submodule.span F {v | Word A (A.space r 1) k d v} ≤ ⊥ :=
      Submodule.span_le.mpr (fun z h' => by by_contra hn;exact h ⟨d,z,h',hn⟩)
    exact hne (hz (span_word hx hd))
  rintro ⟨d,x,hx,he⟩
  exact ⟨d,hx.pos.2,x,hx.part,he⟩

namespace TapeMachine
theorem Realizes.cup_length {z : Output F} (h : Realizes A r z) : Maximum (LengthAt A (A.space r 1)) z.2.2 := by
  rw [←length_at];exact h.1
theorem Realizes.full_length {z : Output F} (h : Realizes A r z) (hg : Full A r) :
    Maximum (LengthAt A (fun _ => ⊤)) z.2.2 := by
  rw [←funext hg];exact h.cup_length
end TapeMachine
end TopologicalFLM.Algorithms
