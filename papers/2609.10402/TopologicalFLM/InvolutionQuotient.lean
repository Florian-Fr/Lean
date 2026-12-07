module

public import TopologicalFLM.HeightProgram
public import Mathlib.Topology.Covering.Quotient

@[expose] public section
noncomputable section

namespace TopologicalFLM.OrbitCover

open Set Topology
variable {E : Type} [TopologicalSpace E]

/-- Regard an involution as the action of the two integer units. -/
@[instance_reducible] def signs (τ : E → E) (hi : Function.Involutive τ) : MulAction ℤˣ E where
  smul g e := if g = 1 then e else τ e
  one_smul _ := rfl
  mul_smul := by
    intro g h e
    let f (a : ℤˣ) (x : E) := if a = 1 then x else τ x
    change f (g*h) e = f g (f h e)
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
      simp [f,hi e]

abbrev Base (τ : C(E,E)) := Quot (fun x y => τ x = y)

def projection (τ : C(E,E)) : C(E,Base τ) := ⟨Quot.mk _,continuous_quot_mk⟩

theorem same_fiber (τ : C(E,E)) (hi : Function.Involutive τ) {x y : E} :
    projection τ x = projection τ y ↔ x = y ∨ x = τ y := by
  let := signs τ hi
  let f : Base τ → MulAction.orbitRel.Quotient ℤˣ E := Quot.lift (Quotient.mk _) (by
    intro a b hb
    subst b
    change Quotient.mk (MulAction.orbitRel ℤˣ E) a = Quotient.mk _ (τ a)
    apply Quotient.sound
    refine ⟨(-1 : ℤˣ), ?_⟩
    change τ (τ a) = a
    exact hi a)
  constructor
  · intro h
    have eq : (Quotient.mk (MulAction.orbitRel ℤˣ E) x) = Quotient.mk _ y := congrArg f h
    obtain ⟨g,hg⟩ := Quotient.exact eq
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact Or.inl ((one_smul _ y).symm.trans hg).symm
    · exact Or.inr hg.symm
  · rintro (rfl | rfl)
    · rfl
    · exact (Quot.sound (r := fun a b => τ a = b) (a := y) (b := τ y) rfl).symm

/-- The raw orbit quotient used by the height algorithm is a principal double cover
for every fixed-point-free continuous involution of a Hausdorff space. -/
theorem principal [T2Space E] (τ : C(E,E)) (hi : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) :
    letI := signs τ hi
    IsQuotientCoveringMap (projection τ) ℤˣ := by
  let := signs τ hi
  have : ContinuousConstSMul ℤˣ E := ⟨fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact continuous_id
    · exact τ.continuous⟩
  refine { toIsQuotientMap := isQuotientMap_quot_mk, apply_eq_iff_mem_orbit := ?_, disjoint := ?_ }
  · intro x y
    rw [same_fiber τ hi]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1,rfl⟩
      · exact ⟨-1,rfl⟩
    · rintro ⟨g,hg⟩
      rcases Int.units_eq_one_or g with rfl | rfl
      · exact Or.inl hg.symm
      · exact Or.inr hg.symm
  · intro x
    obtain ⟨U,W,hU,hW,hx,ht,dis⟩ := t2_separation (hf x).symm
    refine ⟨U ∩ τ ⁻¹' W, (hU.inter (hW.preimage τ.continuous)).mem_nhds ⟨hx,ht⟩, fun g h => ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · obtain ⟨z,⟨y,hy,rfl⟩,hz⟩ := h
      exact (Set.disjoint_left.mp dis hz.1 hy.2).elim

end TopologicalFLM.OrbitCover

namespace TopologicalFLM.Algorithms.Involution

variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

theorem map_involutive : Function.Involutive t.map := by
  intro x
  apply Subtype.ext
  ext v
  change Neighborhood.coord K (t.map (t.map x)) v = Neighborhood.coord K x v
  simp only [t.coord, Function.comp_apply, t.ss v]

theorem map_free : ∀ x, t.map x ≠ x := by
  intro x he
  obtain ⟨v,hv⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)
  have hval := congrArg (fun y => Neighborhood.coord K y v) he
  rw [t.coord] at hval
  have hmem : t.s v ∈ x.val.support :=
    Finsupp.mem_support_iff.mpr (hval.trans_ne (Finsupp.mem_support_iff.mp hv))
  exact t.noPair _ (K.support_mem x) v hv hmem

/-- The quotient in the sheet algorithm carries the geometric double cover of the involution. -/
theorem principal_cover :
    letI := OrbitCover.signs t.map t.map_involutive
    IsQuotientCoveringMap (OrbitCover.projection t.map) ℤˣ :=
  OrbitCover.principal t.map t.map_involutive t.map_free

end TopologicalFLM.Algorithms.Involution
