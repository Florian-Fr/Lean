module

public import TopologicalFLM.RingProgram
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Table Module
variable {F C : Type} [Field F] {A B : Table F} {r D : ℕ}
    {o : Ops F C} {g : Grid C D}
abbrev Slot (g : Grid C D) (d : ℕ) := Fin (get g 1 d).length
abbrev getCol (g : Grid C D) {d} (i : Slot g d) := (get g 1 d).get i
abbrev BasisFamily (A : Table F) (r : ℕ) (g : Grid C D) := ∀ d,Basis (Slot g d) F (A.space r 1 d)

theorem reads_basis (w : Reads B o D)
    (h : ∀ d,sp w.v d (get g 1 d) = B.space r 1 d ∧ independent w.v d (get g 1 d)) (d) :
    ∃ b : Basis (Slot g d) F (B.space r 1 d),∀ i,(b i).val = w.v d (getCol g i) := by
  obtain ⟨hs,li⟩ := h d
  let v := fun i : Slot g d => w.v d (getCol g i)
  have hv : LinearIndependent F v := li
  have hr : Set.range v = vectors w.v d (get g 1 d) := by
    ext y;constructor
    · rintro ⟨i,rfl⟩;exact ⟨_,List.get_mem _ i,rfl⟩
    rintro ⟨x,hx,rfl⟩;obtain ⟨i,rfl⟩ := List.get_of_mem hx;exact ⟨i,rfl⟩
  have he : Submodule.span F (Set.range v) = B.space r 1 d := by rw [hr];exact hs
  rw [←he]
  exact ⟨Basis.span hv,fun i => Basis.coe_span_apply ..⟩

def ProductLaw (basis : BasisFamily A r g) (o : Ops F C) :=
  ∀ (a b) (i : Slot g a) (j : Slot g b),
  ∑ l : Slot g (a+b),o.entry g a b (getCol g i) (getCol g j) l • (basis (a+b) l).val =
    A.mul (a+b) a b (basis a i).val (basis b j).val

theorem slot_degree (a) (i : Slot g a) : a ≤ D := by
  by_contra! h
  have hlen := i.isLt
  simp [get,not_le.mpr h] at hlen

/-- Explicitly realizes the printed coordinates in the original algebra.
The basis is the inverse image of the displayed skeletal basis. -/
theorem Presentation.original {t : A.Hom B} (h : Presentation t r D o g) (hu : A.Unital) :
    ∃ (w : Reads B o D) (b : BasisFamily A r g),
      (∀ d i,t.f d (b d i).val = w.v d (getCol g i)) ∧ ProductLaw b o := by
  classical
  obtain ⟨hi,⟨w,hb,hp⟩,_⟩ := h
  choose b hb' using reads_basis w hb
  let e d := LinearEquiv.ofBijective (t.induced r 1 d) (hi 1 d)
  let u : BasisFamily A r g := fun d => (b d).map (e d).symm
  have hm (d) (i : Slot g d) : t.f d (u d i).val = w.v d (getCol g i) := by
    change (e d (u d i)).val = _
    rw [show u d i = (e d).symm (b d i) by simp [u],LinearEquiv.apply_symm_apply,hb']
  refine ⟨w,u,hm,fun a b i j => ?_⟩
  let v := A.mul (a+b) a b (u a i).val (u b j).val
  have hv : v ∈ A.space r 1 (a+b) := Table.Part.closed hu rfl (u a i).2 (u b j).2
  let c := o.entry g a b (getCol g i) (getCol g j)
  let x := ∑ l : Slot g (a+b),c l • (u (a+b) l).val
  have hx : x ∈ A.space r 1 (a+b) := Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (u (a+b) l).2)
  have he : t.induced r 1 (a+b) ⟨x,hx⟩ = t.induced r 1 (a+b) ⟨v,hv⟩ := by
    apply Subtype.ext
    change t.f _ x = t.f _ v
    simp only [x,v,map_sum,map_smul,t.mul,hm]
    exact hp a b (slot_degree a i) (slot_degree b j) _ (List.get_mem _ i) _ (List.get_mem _ j)
  exact congrArg Subtype.val ((hi 1 _).1 he)

variable {V : Type} [Fintype V] {K : AbstractSimplicialComplex V} {u : HF F K.Realization 0}
theorem UnitInput.unital (h : UnitInput K u) : (coho u).Unital := by
  constructor
  · intro d x
    let t := skeletalMap K u d
    apply (show Function.Injective (t.f d) from (restriction K d d le_rfl).1)
    rw [t.mul,t.unit,(h (d+1)).1]
  intro d x
  let t := skeletalMap K u d
  apply (show Function.Injective (t.f d) from (restriction K d d le_rfl).1)
  rw [t.mul,t.unit,(h (d+1)).2]
end TopologicalFLM.Algorithms
