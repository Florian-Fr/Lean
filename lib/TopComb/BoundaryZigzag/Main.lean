module

public import TopComb.BoundaryZigzag.Extension
public import TopComb.BoundaryZigzag.Decomposition
public import TopComb.BoundaryZigzag.Order
public import TopComb.BoundaryZigzag.Rank

/-!
# Generalized rank via the boundary zigzag

Theorem 3.12 of arXiv:2111.15058. Each canonical limit-to-colimit map factors through
the other. In one direction this follows by restriction. The opposite factorization
uses the lower and upper zigzags and the central arrow in the boundary cap.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open TopComb.PersistenceModules

universe u

namespace TopComb.BoundaryZigzag

variable {I : Interval}

section Comparison

variable {C : Type*} [Category* C] (M : I.carrier ⥤ C)
  [HasLimit M] [HasColimit M] [HasLimit (zigzag M)] [HasColimit (zigzag M)]

/-- Restrict a section to the boundary cap and map its colimit class to the interval. -/
theorem canonical_via_boundary :
    canonical M = limit.pre M (boundary I) ≫ canonical (zigzag M) ≫ colimit.pre M (boundary I) := by
  let v := Vertex.low (I := I) I.lower.first
  rw [canonical_eq M ((boundary I).obj v), canonical_eq (zigzag M) v]
  erw [Category.assoc, colimit.ι_pre, ← Category.assoc, limit.pre_π]

/-- Extending from the lower and upper zigzags gives the reverse factorization,
as in the proof of Theorem 3.12 of arXiv:2111.15058. -/
theorem canonical_boundary_via_interval :
    canonical (zigzag M) =
      limit.lift M (lowerCone M (limit.cone (zigzag M))) ≫ canonical M ≫
        colimit.desc M (upperCocone M (colimit.cocone (zigzag M))) := by
  let v := Vertex.low (I := I) I.lower.first
  let w := Vertex.high (I := I) I.upper.first
  have h : limit.π (zigzag M) v ≫ M.map (homOfLE I.first_le) = limit.π (zigzag M) w :=
    limit.w (zigzag M) (homOfLE (show v ≤ w from Vertex.Rel.bridge))
  rw [canonical_eq (zigzag M) w, canonical_eq M (OrderDual.ofDual I.upper.first.val)]
  erw [Category.assoc, colimit.ι_desc, upperCocone_high,
    ← limit.w M (homOfLE I.first_le), Category.assoc, limit.lift_π_assoc, lowerCone_low]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ colimit.ι (zigzag M) w) h)
    |>.symm

end Comparison

variable {k : Type u} [Field k] (M : I.carrier ⥤ ModuleCat.{u} k)

theorem rank_factor {A B C D : ModuleCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
    (f ≫ g ≫ h).hom.rank ≤ g.hom.rank :=
  (LinearMap.rank_comp_le_left f.hom (h.hom.comp g.hom)).trans
    (LinearMap.rank_comp_le_right g.hom h.hom)

/-- The generalized rank agrees with that of the boundary zigzag,
the rank comparison in Theorem 3.12 of arXiv:2111.15058. -/
theorem generalizedRank_eq_boundary : generalizedRank M = generalizedRank (zigzag M) := by
  apply congrArg Cardinal.toNat
  change (canonical M).hom.rank = (canonical (zigzag M)).hom.rank
  apply le_antisymm
  · rw [canonical_via_boundary M]
    exact rank_factor _ _ _
  · rw [canonical_boundary_via_interval M]
    exact rank_factor _ _ _

/-- Theorem 3.12 of arXiv:2111.15058. For every interval decomposition of the
boundary zigzag, the multiplicity of the full interval equals the generalized rank
of the given module on the grid interval. -/
theorem generalizedRank_eq_boundary_fullMultiplicity {A : Type*} {J : A → Set (Vertex I)}
    (D : IntervalDecomposition (zigzag M) J) : generalizedRank M = fullMultiplicity J :=
  (generalizedRank_eq_boundary M).trans (generalizedRank_eq_fullMultiplicity D)

/-- Theorem 3.12 of arXiv:2111.15058, including existence of the boundary barcode.
The bars are nonempty, connected and order-convex. Multiplicities are represented by
distinct indices in the finite type `A`. -/
theorem exists_boundary_barcode [IsPointwiseFinite M] :
    ∃ (A : Type) (_ : Finite A) (J : A → Set (Vertex I)),
      (∀ i, (J i).OrdConnected ∧ CategoryTheory.IsConnected (J i)) ∧
      Nonempty (IntervalDecomposition (zigzag M) J) ∧
      generalizedRank M = fullMultiplicity J := by
  have : IsPointwiseFinite (zigzag M) := fun v ↦
    (inferInstance : IsPointwiseFinite M) ((boundary I).obj v)
  obtain ⟨_, path⟩ := Vertex.exists_path I
  obtain ⟨A, hA, J, hJ, ⟨D⟩⟩ := path.exists_decomposition (zigzag M)
  refine ⟨A, hA, J, ?_, ⟨D⟩, generalizedRank_eq_boundary_fullMultiplicity M D⟩
  intro i
  obtain ⟨_, hp⟩ := hJ i
  exact ⟨D.ordConnected i, hp.connected⟩

end TopComb.BoundaryZigzag
