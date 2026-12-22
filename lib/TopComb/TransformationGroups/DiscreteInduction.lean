module

public import TopComb.TransformationGroups.DiscreteChangeFunctor
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Admissibility and the index of the change-of-groups functor

We first verify that a change of coordinates by an equivalence of the source category
preserves admissibility and the individual multiplicities. We then apply this to the
intrinsic subgroup fundamental category.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction

universe u

namespace TopComb

section Equivalence

variable {Δ Γ Λ : Type u} [SmallCategory Δ] [SmallCategory Γ] [SmallCategory Λ]
  (E : Δ ⥤ Γ) [E.IsEquivalence] {F : Γ ⥤ Λ} {y : Λ} {ι : Type u}
  {v : ι → Γ} {a : ∀ i, F.obj (v i) ⟶ y}

/-- Transport a restricted basis along an equivalence of the source category. -/
theorem restrictionBasis_comp_equivalence
    (h : ∀ z, Function.Bijective (restrictionBasisMap F y v a z)) (x : Δ) :
    Function.Bijective (restrictionBasisMap (E ⋙ F) y (fun i => E.objPreimage (v i))
      (fun i => F.map (E.objObjPreimageIso (v i)).hom ≫ a i) x) := by
  let e : (Σ i, x ⟶ E.objPreimage (v i)) ≃ (Σ i, E.obj x ⟶ v i) :=
    Equiv.sigmaCongrRight fun i =>
      (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans
        (Iso.homCongr (Iso.refl _) (E.objObjPreimageIso (v i)))
  suffices he : restrictionBasisMap (E ⋙ F) y (fun i => E.objPreimage (v i))
      (fun i => F.map (E.objObjPreimageIso (v i)).hom ≫ a i) x =
      restrictionBasisMap F y v a (E.obj x) ∘ e by
    rw [he]
    exact (h (E.obj x)).comp e.bijective
  funext ⟨i, f⟩
  change F.map (E.map f) ≫ F.map (E.objObjPreimageIso (v i)).hom ≫ a i =
    F.map ((𝟙 _) ≫ E.map f ≫ (E.objObjPreimageIso (v i)).hom) ≫ a i
  rw [Category.id_comp, F.map_comp, Category.assoc]

variable [IsEICategory Δ] [IsEICategory Γ]

/-- Admissibility is preserved under a change of coordinates in the source. -/
theorem KAdmissible.comp_equivalence (h : KAdmissible F) : KAdmissible (E ⋙ F) := by
  rw [kAdmissible_iff_restrictionBasis] at h ⊢
  intro y
  obtain ⟨ι, v, a, hι, h⟩ := h y
  exact ⟨ι, _, _, hι, restrictionBasis_comp_equivalence E h⟩

/-- Each individual index is preserved by this change of coordinates. -/
theorem irreducibleIndex_comp_equivalence (h : KAdmissible F) (x : Δ) (y : Λ) :
    irreducibleIndex (E ⋙ F) x y = irreducibleIndex F (E.obj x) y := by
  obtain ⟨ι, v, a, _, hb⟩ := kAdmissible_iff_restrictionBasis.mp h y
  rw [irreducibleIndex_of_basis (restrictionBasis_comp_equivalence E hb),
    irreducibleIndex_of_basis hb]
  apply Cardinal.mk_congr
  apply Equiv.subtypeEquivRight
  intro i
  exact ⟨fun e => ⟨E.mapIso e.some ≪≫ E.objObjPreimageIso (v i)⟩,
    fun e => ⟨E.preimageIso (e.some ≪≫ (E.objObjPreimageIso (v i)).symm)⟩⟩

end Equivalence

namespace DiscreteFundamental

open DiscreteSubgroup

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {H : Subgroup G}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (x : DiscreteFundamental H X) (y : DiscreteFundamental G X)

/-- A restricted orbit contains a point of the prescribed stabilizer whose image
under the target equivariant point is joined to the source in the fixed space. -/
def Matches (i : Pieces H y) : Prop :=
  ∃ t : y.Orb, piece H t = i ∧ stabilizer H t = x.sub ∧
    ∃ p : {a : X // ∀ h ∈ x.sub, h • a = a},
      p.val = y.map t ∧ Joined (fixedPointEquiv x.sub x.map) p

section Closed

variable [IsClosed (H : Set G)] [CompactSpace H] [Finite (G ⧸ H)]

variable (H X) in
/-- Induction of equivariant points and their path classes along the subgroup inclusion. -/
def changeGroup : DiscreteFundamental H X ⥤ DiscreteFundamental G X :=
  induced X H ⋙ inclusion X H

variable (H X) in
/-- **(11.40)(i)** Admissibility of the change-of-groups functor. -/
theorem changeGroup_admissible : KAdmissible (changeGroup X H) :=
  (inclusion_admissible X H).comp_equivalence (induced X H)

omit [CompactSpace H] [Finite (G ⧸ H)] [CompactSpace G] in
theorem matches_iff (i : Pieces H y) : Matches x y i ↔ Fits (indObj x) y i := by
  have ht (t : y.Orb) :
      stabilizer H t = x.sub ↔ isotropy H t = (indObj x).obj.sub := by
    change _ ↔ isotropy H t = x.sub.map H.subtype
    have he : (stabilizer H t).map H.subtype = isotropy H t := by
      ext g
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨h.property, hh⟩
      · intro hg
        exact ⟨⟨g, hg.1⟩, hg.2, rfl⟩
    rw [← he]
    exact (Subgroup.map_injective H.subtype_injective).eq_iff.symm
  let e := Homeomorph.setCongr (fixed_eq (X := X) x.sub)
  have he : e (fixedPointEquiv x.sub x.map) =
      fixedPointEquiv (indObj x).obj.sub (indObj x).obj.map :=
    Subtype.ext (expand_one x.sub x.map).symm
  constructor
  · rintro ⟨t, h, hs, p, hp, hpath⟩
    refine ⟨t, h, (ht t).mp hs, e p, hp, ?_⟩
    rw [← he]
    exact hpath.map e.continuous
  · rintro ⟨t, h, hs, p, hp, hpath⟩
    refine ⟨t, h, (ht t).mpr hs, e.symm p, hp, ?_⟩
    rw [← he] at hpath
    simpa only [Homeomorph.symm_apply_apply] using hpath.map e.symm.continuous

/-- **(11.40)(ii)** The index counts precisely the orbits satisfying the fixed-space
path condition. -/
theorem changeGroup_index :
    irreducibleIndex (changeGroup X H) x y = Cardinal.mk {i : Pieces H y // Matches x y i} := by
  unfold changeGroup
  rw [irreducibleIndex_comp_equivalence _ (inclusion_admissible X H), inclusion_index]
  exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun i => (matches_iff x y i).symm)

end Closed

variable [CompactSpace H]

variable (X) in
/-- The change-of-groups functor for an open subgroup of a compact group. -/
def openChange (h : IsOpen (H : Set G)) :
    DiscreteFundamental H X ⥤ DiscreteFundamental G X := by
  have : IsClosed (H : Set G) := H.isClosed_of_isOpen h
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen h
  exact changeGroup X H

variable (X) in
theorem openChange_admissible (h : IsOpen (H : Set G)) : KAdmissible (openChange X h) := by
  have : IsClosed (H : Set G) := H.isClosed_of_isOpen h
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen h
  exact changeGroup_admissible X H

theorem openChange_index (h : IsOpen (H : Set G)) :
    irreducibleIndex (openChange X h) x y = Cardinal.mk {i : Pieces H y // Matches x y i} := by
  have : IsClosed (H : Set G) := H.isClosed_of_isOpen h
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen h
  exact changeGroup_index x y

end DiscreteFundamental

end TopComb
