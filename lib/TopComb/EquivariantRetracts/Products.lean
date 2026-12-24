module

public import TopComb.EquivariantRetracts.Characterization
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import Mathlib.Algebra.Group.Action.Sum

/-!
# Products and disjoint unions of equivariant Euclidean neighborhood retracts

* `TopComb.isENR_of_retraction`: a space with a continuous map to a finite-dimensional normed space
  that is inverted by a continuous map defined on an open neighbourhood of the image.
* `TopComb.IsENR.prod`, `TopComb.IsENR.sum`: products and disjoint unions of two Euclidean
  neighborhood retracts are Euclidean neighborhood retracts.
* `TopComb.finite_range_orbitTypeOf_prod`: if a compact Lie group `G` acts on `X` with finitely
  many orbit types and closed isotropy groups, and `Y` is a `G`-ENR, then `X × Y` has finitely many
  orbit types.
* `TopComb.IsGENR.prod`, `TopComb.IsGENR.sum`: products, with the diagonal action, and disjoint
  unions of two `G`-ENRs are `G`-ENRs.
* `TopComb.isGENR_of_trivial`: a Euclidean neighborhood retract with trivial action is a `G`-ENR.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace

namespace TopComb

section ENR

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Retracts of open sets in finite-dimensional normed spaces**: if `g : Z → F` is continuous,
`U ⊆ F` is an open set containing `g(Z)` and `r : U → Z` is continuous with `r(g(z)) = z`, then `Z`
is a Euclidean neighborhood retract. -/
theorem isENR_of_retraction {Z F : Type*} [TopologicalSpace Z] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {g : Z → F} (hg : Continuous g) {U : Set F}
    (hU : IsOpen U) (hgU : ∀ z, g z ∈ U) {r : F → Z} (hr : ContinuousOn r U)
    (hrg : ∀ z, r (g z) = z) : IsENR Z := by
  let L : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hr' : Continuous fun u : U ↦ r u := continuousOn_iff_continuous_domRestrict.1 hr
  have he' : IsEmbedding fun z ↦ (⟨g z, hgU z⟩ : U) :=
    IsEmbedding.of_leftInverse (f := fun u : U ↦ r u) (fun z ↦ hrg z) hr' (hg.subtype_mk _)
  have he : IsEmbedding g := IsEmbedding.subtypeVal.comp he'
  refine Or.inr ⟨_, L ∘ g, L.symm ⁻¹' U, r ∘ L.symm, L.toHomeomorph.isEmbedding.comp he,
    hU.preimage L.symm.continuous, ?_, hr.comp L.symm.continuous.continuousOn fun _ h ↦ h, ?_⟩
  · rintro _ ⟨z, rfl⟩
    simpa using hgU z
  · intro z
    simpa using hrg z

/-- **Products of Euclidean neighborhood retracts** are Euclidean neighborhood retracts. -/
theorem IsENR.prod (hX : IsENR X) (hY : IsENR Y) : IsENR (X × Y) := by
  rcases hX with hX | ⟨N, e, U, r, he, hU, heU, hr, hre⟩
  · exact Or.inl inferInstance
  rcases hY with hY | ⟨M, f, V, s, hf, hV, hfV, hs, hsf⟩
  · exact Or.inl inferInstance
  exact isENR_of_retraction (g := Prod.map e f) (U := U ×ˢ V) (r := Prod.map r s)
    (he.continuous.prodMap hf.continuous) (hU.prod hV)
    (fun z ↦ ⟨heU (mem_range_self _), hfV (mem_range_self _)⟩) (hr.prodMap hs)
    fun z ↦ Prod.ext (hre _) (hsf _)

/-- **Disjoint unions of two Euclidean neighborhood retracts** are Euclidean neighborhood
retracts. -/
theorem IsENR.sum (hX : IsENR X) (hY : IsENR Y) : IsENR (X ⊕ Y) := by
  classical
  rcases hX with hX | ⟨N, e, U, r, he, hU, heU, hr, hre⟩
  · exact hY.of_homeomorph (Homeomorph.emptySum _ _).symm
  rcases hY with hY | ⟨M, f, V, s, hf, hV, hfV, hs, hsf⟩
  · exact IsENR.of_homeomorph (Or.inr ⟨N, e, U, r, he, hU, heU, hr, hre⟩)
      (Homeomorph.sumEmpty _ _).symm
  let F := ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)
  let U₁ : Set F := {p | p.1 < 1 / 2 ∧ p.2.1 ∈ U}
  let V₁ : Set F := {p | 1 / 2 < p.1 ∧ p.2.2 ∈ V}
  have hU₁ : IsOpen U₁ := (isOpen_lt continuous_fst continuous_const).inter
    (hU.preimage (continuous_fst.comp continuous_snd))
  have hV₁ : IsOpen V₁ := (isOpen_lt continuous_const continuous_fst).inter
    (hV.preimage (continuous_snd.comp continuous_snd))
  let ρ : F → X ⊕ Y := fun p ↦ if p.1 < 1 / 2 then .inl (r p.2.1) else .inr (s p.2.2)
  refine isENR_of_retraction (F := F) (U := U₁ ∪ V₁) (r := ρ)
    (g := Sum.elim (fun x ↦ (0, e x, 0)) fun y ↦ (1, 0, f y)) ?_ (hU₁.union hV₁) ?_ ?_ ?_
  · exact Continuous.sumElim (by have := he.continuous; fun_prop)
      (by have := hf.continuous; fun_prop)
  · rintro (x | y)
    · exact Or.inl ⟨by norm_num, heU (mem_range_self _)⟩
    · exact Or.inr ⟨by norm_num, hfV (mem_range_self _)⟩
  · refine ContinuousOn.union_of_isOpen ?_ ?_ hU₁ hV₁
    · have hm : MapsTo (fun p : F ↦ p.2.1) U₁ U := fun p hp ↦ hp.2
      refine (continuous_inl.comp_continuousOn (hr.comp
        (continuous_fst.comp continuous_snd).continuousOn hm)).congr fun p hp ↦ ?_
      exact ite_eq_left hp.1
    · have hm : MapsTo (fun p : F ↦ p.2.2) V₁ V := fun p hp ↦ hp.2
      refine (continuous_inr.comp_continuousOn (hs.comp
        (continuous_snd.comp continuous_snd).continuousOn hm)).congr fun p hp ↦ ?_
      exact ite_eq_right hp.1.not_gt
  · rintro (x | y)
    · exact (ite_eq_left (by norm_num)).trans (congrArg Sum.inl (hre x))
    · exact (ite_eq_right (by norm_num)).trans (congrArg Sum.inr (hsf y))

end ENR

section GENR

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {X Y : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [TopologicalSpace Y] in
/-- The isotropy group of a point of a product is the intersection of the isotropy groups. -/
theorem stabilizer_prod_eq_inf (x : X) (y : Y) :
    stabilizer G (x, y) = stabilizer G x ⊓ stabilizer G y := by
  ext g
  simp only [mem_stabilizer_iff, Subgroup.mem_inf, Prod.smul_mk, Prod.mk.injEq]

omit [TopologicalSpace X] in
/-- **Finitely many orbit types on products**: let the compact Lie group `G` act on `X` with
finitely many orbit types and closed isotropy groups, and let `Y` be a `G`-ENR. Then the diagonal
action on `X × Y` has finitely many orbit types: up to conjugation the isotropy group of `(x, y)`
is the isotropy group of `y` in one of finitely many closed subgroups `H = G_x`. -/
theorem finite_range_orbitTypeOf_prod (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite)
    (hcl : ∀ x : X, IsClosed (stabilizer G x : Set G)) (hY : IsGENR G Y) :
    (range (orbitTypeOf G : X × Y → OrbitType G)).Finite := by
  have := hG.isTopologicalGroup
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [range_eq_empty]
    exact finite_empty
  choose! x₀ hx₀ using fun o : OrbitType G ↦ fun ho : o ∈ range (orbitTypeOf G : X → OrbitType G) ↦
    ho
  have hfinY : ∀ x : X, (range (orbitTypeOf (stabilizer G x) :
      Y → OrbitType (stabilizer G x))).Finite := fun x ↦ by
    have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.1 (hcl x).isCompact
    exact (hY.of_monoidHom (stabilizer G x).subtype continuous_subtype_val
      fun _ _ ↦ rfl).finite_range_orbitTypeOf
        (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ (hcl x))
  refine (hfin.biUnion fun o _ ↦ (hfinY (x₀ o)).image fun p ↦
    OrbitType.mk (p.out.map (stabilizer G (x₀ o)).subtype)).subset ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have ho := hx₀ (orbitTypeOf G x) (mem_range_self x)
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 ho.symm
  rw [← stabilizer_smul_eq_stabilizer_map_conj] at hg
  refine mem_biUnion (mem_range_self x)
    ⟨orbitTypeOf (stabilizer G (x₀ (orbitTypeOf G x))) (g • y), mem_range_self _, ?_⟩
  generalize x₀ (orbitTypeOf G x) = x₁ at hg
  obtain ⟨a, ha⟩ : ∃ a : stabilizer G x₁, (orbitTypeOf (stabilizer G x₁) (g • y)).out.map
      (MulAut.conj a).toMonoidHom = stabilizer (stabilizer G x₁) (g • y) :=
    orbitType_mk_eq_mk_iff.1 (Quotient.out_eq _)
  have hxy : orbitTypeOf G (x, y) = OrbitType.mk (stabilizer G x₁ ⊓ stabilizer G (g • y)) := by
    rw [← orbitTypeOf_smul (G := G) g, orbitTypeOf, Prod.smul_mk, stabilizer_prod_eq_inf, hg]
  rw [hxy]
  refine orbitType_mk_eq_mk_iff.2 ⟨a, ?_⟩
  have hs : stabilizer G x₁ ⊓ stabilizer G (g • y) =
      (stabilizer (stabilizer G x₁) (g • y)).map (stabilizer G x₁).subtype := by
    ext k
    constructor
    · exact fun hk ↦ ⟨⟨k, hk.1⟩, hk.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k.2, hk⟩
  rw [hs, ← ha, Subgroup.map_map, Subgroup.map_map]
  rfl

/-- **Products of `G`-ENRs**, with the diagonal action, are `G`-ENRs for a compact Lie group
`G`. -/
theorem IsGENR.prod (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsGENR G X)
    (hY : IsGENR G Y) : IsGENR G (X × Y) := by
  have := hG.isTopologicalGroup
  have := hX.continuousSMul
  have := hY.continuousSMul
  have := hX.isENR.metrizableSpace
  have h := hX.isENR.prod hY.isENR
  refine (isGENR_iff hG).2 ⟨h.metrizableSpace, h.separableSpace, h.exists_hasCoveringDimLE,
    h.locallyCompactSpace, finite_range_orbitTypeOf_prod hG (hX.finite_range_orbitTypeOf hG)
      (fun x ↦ isClosed_stabilizer_of_continuousSMul x) hY, fun z ↦ ?_⟩
  exact ((hX.fixedPoints (stabilizer G z)).isENR.prod
    (hY.fixedPoints (stabilizer G z)).isENR).of_homeomorph
    { toFun := fun p ↦ ⟨(p.1.1, p.2.1), fun k hk ↦ Prod.ext (p.1.2 k hk) (p.2.2 k hk)⟩
      invFun := fun p ↦ (⟨p.1.1, fun k hk ↦ congrArg Prod.fst (p.2 k hk)⟩,
        ⟨p.1.2, fun k hk ↦ congrArg Prod.snd (p.2 k hk)⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

omit [TopologicalSpace G] [CompactSpace G] in
variable (X Y) in
/-- **Fixed points of a disjoint union**: `X^K ⊔ Y^K ≃ₜ (X ⊔ Y)^K`. -/
def fixedSubMulActionSumHomeomorph (K : Subgroup G) :
    fixedSubMulAction K X ⊕ fixedSubMulAction K Y ≃ₜ fixedSubMulAction K (X ⊕ Y) :=
  (Equiv.toHomeomorphOfContinuousOpen
    { toFun := Sum.elim (fun x ↦ ⟨.inl x, fun k hk ↦ congrArg Sum.inl (x.2 k hk)⟩)
        fun y ↦ ⟨.inr y, fun k hk ↦ congrArg Sum.inr (y.2 k hk)⟩
      invFun := fun z ↦ match z with
        | ⟨.inl x, h⟩ => .inl ⟨x, fun k hk ↦ Sum.inl_injective (h k hk)⟩
        | ⟨.inr y, h⟩ => .inr ⟨y, fun k hk ↦ Sum.inr_injective (h k hk)⟩
      left_inv := by rintro (x | y) <;> rfl
      right_inv := by rintro ⟨x | y, h⟩ <;> rfl }
    (Continuous.sumElim ((continuous_inl.comp continuous_subtype_val).subtype_mk _)
      ((continuous_inr.comp continuous_subtype_val).subtype_mk _)) (by
        refine IsOpenMap.sumElim ?_ ?_
        · rintro _ ⟨W, hW, rfl⟩
          refine ⟨Sum.inl '' W, isOpenMap_inl W hW, ?_⟩
          ext ⟨z, hz⟩
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨⟨x, fun k hk ↦ Sum.inl_injective (hz k hk)⟩, hx, rfl⟩
          · rintro ⟨x, hx, h⟩
            exact ⟨x, hx, congrArg Subtype.val h⟩
        · rintro _ ⟨W, hW, rfl⟩
          refine ⟨Sum.inr '' W, isOpenMap_inr W hW, ?_⟩
          ext ⟨z, hz⟩
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨⟨x, fun k hk ↦ Sum.inr_injective (hz k hk)⟩, hx, rfl⟩
          · rintro ⟨x, hx, h⟩
            exact ⟨x, hx, congrArg Subtype.val h⟩))

/-- **Disjoint unions of two `G`-ENRs** are `G`-ENRs for a compact Lie group `G`. -/
theorem IsGENR.sum (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsGENR G X)
    (hY : IsGENR G Y) : IsGENR G (X ⊕ Y) := by
  have := hG.isTopologicalGroup
  have := hX.continuousSMul
  have := hY.continuousSMul
  have h := hX.isENR.sum hY.isENR
  have : ContinuousSMul G (X ⊕ Y) := by
    refine ⟨?_⟩
    have hc : Continuous fun p : G × X ⊕ G × Y ↦
        Sum.elim (fun p ↦ (Sum.inl (p.1 • p.2) : X ⊕ Y)) (fun p ↦ Sum.inr (p.1 • p.2)) p :=
      Continuous.sumElim (continuous_inl.comp continuous_smul)
        (continuous_inr.comp continuous_smul)
    refine (hc.comp Homeomorph.prodSumDistrib.continuous).congr ?_
    rintro ⟨g, x | y⟩ <;> rfl
  refine (isGENR_iff hG).2 ⟨h.metrizableSpace, h.separableSpace, h.exists_hasCoveringDimLE,
    h.locallyCompactSpace, ((hX.finite_range_orbitTypeOf hG).union
      (hY.finite_range_orbitTypeOf hG)).subset ?_, fun z ↦ ?_⟩
  · rintro _ ⟨x | y, rfl⟩
    · refine Or.inl ⟨x, congrArg OrbitType.mk (Subgroup.ext fun g ↦ ?_)⟩
      exact Sum.inl_injective.eq_iff.symm
    · refine Or.inr ⟨y, congrArg OrbitType.mk (Subgroup.ext fun g ↦ ?_)⟩
      exact Sum.inr_injective.eq_iff.symm
  · exact ((hX.fixedPoints _).isENR.sum (hY.fixedPoints _).isENR).of_homeomorph
      (fixedSubMulActionSumHomeomorph X Y _)

/-- **Euclidean neighborhood retracts with trivial action** are `G`-ENRs for a compact Lie group
`G`. -/
theorem isGENR_of_trivial (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsENR X)
    (htriv : ∀ (g : G) (x : X), g • x = x) : IsGENR G X := by
  have : ContinuousSMul G X := ⟨continuous_snd.congr fun p ↦ (htriv p.1 p.2).symm⟩
  refine (isGENR_iff hG).2 ⟨hX.metrizableSpace, hX.separableSpace, hX.exists_hasCoveringDimLE,
    hX.locallyCompactSpace, (finite_singleton (OrbitType.mk (⊤ : Subgroup G))).subset ?_,
    fun x ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact congrArg OrbitType.mk (eq_top_iff.2 fun g _ ↦ htriv g x)
  · exact hX.of_homeomorph
      { toFun := fun y ↦ ⟨y, fun k _ ↦ htriv k y⟩
        invFun := fun y ↦ y
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }

end GENR

end TopComb
