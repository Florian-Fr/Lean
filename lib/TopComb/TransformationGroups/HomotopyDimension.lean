module

public import TopComb.TransformationGroups.HomotopyExpansion
public import PaperLib.Topology.Dimension.LocalDimension

/-!
# Dimensions of orbit strata in a cylinder

The orbit space of a cylinder, with trivial action in the time coordinate, is the
cylinder on the orbit space. Each orbit type appearing off the prescribed homotopy
domain occurs already in the base complement. Its image in the quotient gains at most
one dimension. This is the dimension estimate for Corollary 1.1 of Kushkuley and
Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 26.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction unitInterval TopologicalSpace

namespace TopComb

attribute [local instance] homotopyAction

variable {G X : Type*} [Group G] [MulAction G X] {A : Set X} {B : Set I}

/-- The time coordinate does not affect stabilizers. -/
theorem stabilizer_homotopyAction (G : Type*) [Group G] [MulAction G X] (p : X × I) :
    stabilizer G p = stabilizer G p.1 := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩

/-- Orbit types off the homotopy domain already occur off the base of its side. -/
theorem finite_orbitType_homotopyDomain (h : (orbitTypeOf G '' Aᶜ).Finite) :
    (orbitTypeOf G '' (homotopyDomain A B)ᶜ).Finite := by
  apply h.subset
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p.1, fun h => hp (Or.inl ⟨h, mem_univ _⟩),
    congrArg OrbitType.mk (stabilizer_homotopyAction G p).symm⟩

variable [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X]

/-- **Orbit space of the cylinder** for a group action fixing the time coordinate. -/
def orbitHomotopyHomeomorph (G X : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    orbitRel.Quotient G (X × I) ≃ₜ orbitRel.Quotient G X × I where
  toFun q := Quotient.liftOn' q (fun p => (Quotient.mk _ p.1, p.2)) fun p p' h => by
    obtain ⟨g, rfl⟩ := h
    exact Prod.ext (Quotient.sound ⟨g, rfl⟩) rfl
  invFun p := Quotient.liftOn' p.1 (fun x => Quotient.mk _ (x, p.2)) fun x y h => by
    obtain ⟨g, rfl⟩ := h
    exact Quotient.sound ⟨g, rfl⟩
  left_inv q := by obtain ⟨p⟩ := q; rfl
  right_inv p := by obtain ⟨⟨x⟩, t⟩ := p; rfl
  continuous_toFun := by
    refine isQuotientMap_quotient_mk'.continuous_iff.2 ?_
    exact (continuous_quotient_mk'.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := by
    have hq : IsOpenQuotientMap (Prod.map (Quotient.mk (orbitRel G X)) id : X × I → _) :=
      MulAction.isOpenQuotientMap_quotientMk.prodMap .id
    exact hq.isQuotientMap.continuous_iff.2 continuous_quotient_mk'

/-- **Cylinder dimension estimate on an orbit stratum** (Kushkuley and Balanov,
Corollary 1.1). The time set can be arbitrary, in particular the two endpoints. -/
theorem hasCoveringDimLE_homotopyDomain [IsTopologicalGroup G] [CompactSpace G]
    [MetrizableSpace X] (H : Subgroup G) {n : ℕ}
    (hd : HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A) :
      Set (orbitRel.Quotient G X)) n) :
    HasCoveringDimLE (Quotient.mk (orbitRel G (X × I)) ''
      (pointsOfType G H \ homotopyDomain A B) : Set (orbitRel.Quotient G (X × I))) (n + 1) := by
  have : MetrizableSpace (orbitRel.Quotient G X) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  let S := Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A)
  let T := Quotient.mk (orbitRel G (X × I)) '' (pointsOfType G H \ homotopyDomain A B)
  let e := orbitHomotopyHomeomorph G X
  have hs (q : T) : (e q.val).1 ∈ S := by
    obtain ⟨_, p, ⟨hp, h⟩, rfl⟩ := q
    refine ⟨p.1, ⟨?_, fun ha => h (Or.inl ⟨ha, mem_univ _⟩)⟩, rfl⟩
    exact (congrArg OrbitType.mk (stabilizer_homotopyAction G p).symm).trans hp
  let j : T → S × I := fun q => (⟨_, hs q⟩, (e q.val).2)
  have hj : IsEmbedding j :=
    (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)).1
      (e.isEmbedding.comp IsEmbedding.subtypeVal)
  exact hj.hasCoveringDimLE (hd.prod_Icc_of_paracompact 0 1)

end TopComb
