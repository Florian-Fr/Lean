module

public import TopComb.EquivariantRetracts.StrataExtension.SingleStratum
public import TopComb.EquivariantRetracts.StrataExtension.ClosedFamilies

/-!
# Extension of equivariant maps controlled by the dimension of the orbit spaces of the strata

Let `G` be a compact Lie group, `(M, A)` a pair of compact `G`-ENRs and `Y` a `G`-space. For a
subgroup `K` let `M_(K)` be the set of points of orbit type `G/K`. The condition on `Y` in this file
is, for the isotropy groups `K` of points of `M ∖ A`: there is `n` with
`dim (M_(K) ∖ A)/G ≤ n` (covering dimension) such that `Y^K` is nonempty and `πᵢ(Y^K) = 0` for all
`i < n` and all base points (`TopologicalSpace.IsConnBelow n`). For `n = 0` this means that `Y^K` is
nonempty, for `n = 1` that it is nonempty and path-connected.

* `TopComb.IsGENR.exists_extension_step`: extension from a closed subspace to a larger one which has
  only one more orbit type.
* `TopComb.IsGENR.exists_extension_of_isConnBelow`: every equivariant map `A → Y` extends to `M`.
* `TopComb.IsGENR.exists_extension_of_isConnBelow_of_isClosed`: the same for an invariant closed
  subspace `B` between `A` and `M` in place of `M`, with conditions only for the points of `B ∖ A`.

There is no local condition on `Y`. The dimension takes the place of the dimension of the cells in
the corresponding statement on `G`-complexes, T. tom Dieck, *Transformation Groups*, II (3.15).
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type v}
  [TopologicalSpace M] [CompactSpace M] [MulAction G M] {Y : Type*} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

omit [CompactSpace M] in
/-- The dimension of a set of orbits in an invariant subspace `B` is at most the dimension of a set
of orbits of the whole space which contains it. -/
theorem hasCoveringDimLE_image_orbit_subtype [IsTopologicalGroup G] [ContinuousSMul G M]
    [MetrizableSpace M] (B : SubMulAction G M) {S : Set B} {T : Set M} {n : ℕ}
    (hT : HasCoveringDimLE (Quotient.mk (orbitRel G M) '' T : Set (orbitRel.Quotient G M)) n)
    (hST : ∀ x ∈ S, (x : M) ∈ T) :
    HasCoveringDimLE (Quotient.mk (orbitRel G B) '' S : Set (orbitRel.Quotient G B)) n := by
  have h2 : ∀ z ∈ (Quotient.mk (orbitRel G B) '' S : Set (orbitRel.Quotient G B)),
      orbitSpaceMap ((↑) : B → M) (fun g s => SubMulAction.val_smul g s) z ∈
        (Quotient.mk (orbitRel G M) '' T : Set (orbitRel.Quotient G M)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hST x hx, rfl⟩
  have h3 : IsEmbedding fun z : (Quotient.mk (orbitRel G B) '' S : Set (orbitRel.Quotient G B)) ↦
      (⟨_, h2 z z.2⟩ : (Quotient.mk (orbitRel G M) '' T : Set (orbitRel.Quotient G M))) :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
      ((isEmbedding_orbitSpaceMap_subtype B).comp IsEmbedding.subtypeVal)
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  exact h3.hasCoveringDimLE hT

/-- **Extension over one more orbit type.** Let `M` be a compact `G`-ENR for a compact Lie group
`G`, and `B' ⊆ B` closed invariant subspaces which are `G`-ENRs, such that all points of `B ∖ B'`
have type `G/K` and `dim (B ∖ B')/G ≤ n`. If `Y^K` is nonempty and `πᵢ(Y^K) = 0` for `i < n`, then
every equivariant map `B' → Y` extends to `B`. The maps are given by functions on `M`. -/
theorem IsGENR.exists_extension_step (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsGENR G M) {B' B : SubMulAction G M} (hB'B : B' ≤ B) (hB' : IsClosed (B' : Set M))
    (hB : IsClosed (B : Set M)) (hB'G : IsGENR G B') (hBG : IsGENR G B) {K : Subgroup G}
    (htype : ∀ x ∈ B, x ∉ B' → orbitTypeOf G x = OrbitType.mk K) {n : ℕ}
    (hn : HasCoveringDimLE (Quotient.mk (orbitRel G M) '' ((B : Set M) \ B') :
      Set (orbitRel.Quotient G M)) n)
    (hY : IsConnBelow n (MulAction.fixedPoints K Y)) {f : M → Y} (hf : ContinuousOn f B')
    (hfG : ∀ (g : G), ∀ x ∈ B', f (g • x) = g • f x) :
    ∃ F : M → Y, ContinuousOn F B ∧ (∀ (g : G), ∀ x ∈ B, F (g • x) = g • F x) ∧ EqOn F f B' := by
  classical
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  let A : SubMulAction G B := ⟨{x | (x : M) ∈ B'}, fun g x hx ↦ B'.smul_mem g hx⟩
  have hAG : IsGENR G A := hB'G.of_homeomorph
    { toFun := fun x ↦ ⟨⟨x, hB'B x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun _ _ ↦ rfl
  have hdim : HasCoveringDimLE (Quotient.mk (orbitRel G B) '' (A : Set B)ᶜ :
      Set (orbitRel.Quotient G B)) n :=
    hasCoveringDimLE_image_orbit_subtype B hn fun x hx ↦ ⟨x.2, hx⟩
  obtain ⟨F, hFG, hFf⟩ := hBG.exists_extension_of_oneType (Y := Y) hG A
    (hB'.preimage continuous_subtype_val) hAG (K := K)
    (fun x hx ↦ (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul x)).trans
      (htype x x.2 hx)) hdim hY (f := fun x ↦ f x)
    (hf.comp continuous_subtype_val.continuousOn fun x hx ↦ hx) fun g x hx ↦ hfG g x hx
  let F' : M → Y := fun x ↦ if h : x ∈ B then F ⟨x, h⟩ else f x
  have hF' : ∀ x (hx : x ∈ B), F' x = F ⟨x, hx⟩ := fun x hx ↦ dite_eq_left hx
  refine ⟨F', ?_, fun g x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (B : Set M).domRestrict F' = fun x : B ↦ F x := funext fun x ↦ hF' x x.2
    rw [this]
    exact F.continuous
  · rw [hF' _ (B.smul_mem g hx), hF' x hx]
    exact hFG g ⟨x, hx⟩
  · rw [hF' x (hB'B hx)]
    exact hFf (x := ⟨x, hB'B hx⟩) hx

/-- **Extension of equivariant maps controlled by the dimension of orbit spaces**, with functions
on `M` as maps. See `TopComb.IsGENR.exists_extension_of_isConnBelow`. -/
theorem IsGENR.exists_extendOn_of_isConnBelow (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsGENR G M) {A : SubMulAction G M} (hA : IsClosed (A : Set M)) (hAG : IsGENR G A)
    (hY : ∀ x ∉ A, ∃ n : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel G M) ''
      (TopComb.pointsOfType G (stabilizer G x) \ A) : Set (orbitRel.Quotient G M)) n ∧
      IsConnBelow n (MulAction.fixedPoints (stabilizer G x) Y)) {f : M → Y}
    (hf : ContinuousOn f A) (hfG : ∀ (g : G), ∀ x ∈ A, f (g • x) = g • f x) :
    ∃ F : C(M, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ EqOn F f A := by
  obtain ⟨F, h1, h2, h3⟩ := hM.orbitType_induction hG hA hAG
    (P := fun B ↦ ∃ F : M → Y, ContinuousOn F B ∧ (∀ (g : G), ∀ x ∈ B, F (g • x) = g • F x) ∧
      EqOn F f A) ⟨f, hf, hfG, fun _ _ ↦ rfl⟩ (by
    rintro x B' B hx hAB' hB' hB hB'G hBG hBi hB'A - ⟨F, h1, h2, h3⟩
    obtain ⟨n, hn, hYn⟩ := hY x hx
    have := hG.isTopologicalGroup
    have := hM.continuousSMul
    have := hM.isENR.metrizableSpace
    have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
    have hB'B : B' ≤ B := fun y hy ↦ (hBi y).2 (Or.inl hy)
    have ht : ∀ y ∈ B, y ∉ B' → orbitTypeOf G y = orbitTypeOf G x := fun y hy hy' ↦
      ((hBi y).1 hy).resolve_left hy'
    have hsub : Quotient.mk (orbitRel G M) '' ((B : Set M) \ B') ⊆
        Quotient.mk (orbitRel G M) '' (TopComb.pointsOfType G (stabilizer G x) \ A) :=
      image_mono fun y hy ↦ ⟨ht y hy.1 hy.2, fun h ↦ hy.2 (hAB' h)⟩
    obtain ⟨F', h1', h2', h3'⟩ := hM.exists_extension_step hG hB'B hB' hB hB'G hBG
      (K := stabilizer G x) ht ((IsEmbedding.inclusion hsub).hasCoveringDimLE hn) hYn h1 h2
    exact ⟨F', h1', h2', fun a ha ↦ (h3' (hAB' ha)).trans (h3 ha)⟩)
  exact ⟨⟨F, continuousOn_univ.1 h1⟩, fun g x ↦ h2 g x trivial, h3⟩

/-- **Extension of equivariant maps controlled by the dimension of orbit spaces** (compare
T. tom Dieck, *Transformation Groups*, II (3.15) and II.4, for `G`-complexes). Let `G` be a compact
Lie group, `M` a compact `G`-ENR, `A` a closed invariant subspace which is a `G`-ENR, and `Y` a
`G`-space. For each isotropy group `K` of a point of `M ∖ A` let there be `n` with
`dim (M_(K) ∖ A)/G ≤ n` such that `Y^K` is nonempty and `πᵢ(Y^K) = 0` for `i < n`. Then every
equivariant map `A → Y` extends to an equivariant map `M → Y`. -/
theorem IsGENR.exists_extension_of_isConnBelow (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsGENR G M) (A : SubMulAction G M) (hA : IsClosed (A : Set M)) (hAG : IsGENR G A)
    (hY : ∀ x ∉ A, ∃ n : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel G M) ''
      (TopComb.pointsOfType G (stabilizer G x) \ A) : Set (orbitRel.Quotient G M)) n ∧
      IsConnBelow n (MulAction.fixedPoints (stabilizer G x) Y)) (f : C(A, Y))
    (hf : ∀ (g : G) a, f (g • a) = g • f a) :
    ∃ F : C(M, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  classical
  rcases isEmpty_or_nonempty Y with hE | ⟨⟨y₀⟩⟩
  · -- `M` is empty in this case
    have hMe : IsEmpty M := ⟨fun x ↦ by
      by_cases hx : x ∈ A
      · exact hE.elim (f ⟨x, hx⟩)
      · obtain ⟨n, -, ⟨y⟩, -⟩ := hY x hx
        exact hE.elim y⟩
    exact ⟨⟨fun x ↦ hMe.elim x, continuous_of_discreteTopology⟩, fun _ x ↦ hMe.elim x,
      fun a ↦ hMe.elim a⟩
  let f' : M → Y := fun x ↦ if h : x ∈ A then f ⟨x, h⟩ else y₀
  have hf' : ∀ a : A, f' a = f a := fun a ↦ dite_eq_left a.2
  obtain ⟨F, hFG, hF⟩ := hM.exists_extendOn_of_isConnBelow hG hA hAG hY (f := f') (by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr fun a ↦ (hf' a).symm) fun g x hx ↦
      (hf' ⟨g • x, A.smul_mem g hx⟩).trans ((hf g ⟨x, hx⟩).trans
        (congrArg (g • ·) (hf' ⟨x, hx⟩).symm))
  exact ⟨F, hFG, fun a ↦ (hF a.2).trans (hf' a)⟩

/-- **Extension to a closed subspace.** Let `A ⊆ B` be closed invariant subspaces of the compact
`G`-ENR `M` which are `G`-ENRs. With the condition of
`TopComb.IsGENR.exists_extension_of_isConnBelow` for the isotropy groups of the points of `B ∖ A`
only, every equivariant map `A → Y` extends to `B`. For example, `B` can consist of `A` and the
points with orbit type in a family which is closed under passage to larger isotropy groups
(`TopComb.IsGENR.withTypesIn`). -/
theorem IsGENR.exists_extension_of_isConnBelow_of_isClosed
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsGENR G M) {A B : SubMulAction G M}
    (hAB : A ≤ B) (hA : IsClosed (A : Set M)) (hB : IsClosed (B : Set M)) (hAG : IsGENR G A)
    (hBG : IsGENR G B)
    (hY : ∀ x ∈ B, x ∉ A → ∃ n : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel G M) ''
      ((B : Set M) ∩ (TopComb.pointsOfType G (stabilizer G x) \ A)) :
        Set (orbitRel.Quotient G M)) n ∧
      IsConnBelow n (MulAction.fixedPoints (stabilizer G x) Y)) {f : M → Y}
    (hf : ContinuousOn f A) (hfG : ∀ (g : G), ∀ x ∈ A, f (g • x) = g • f x) :
    ∃ F : M → Y, ContinuousOn F B ∧ (∀ (g : G), ∀ x ∈ B, F (g • x) = g • F x) ∧ EqOn F f A := by
  classical
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  let A' : SubMulAction G B := ⟨{x | (x : M) ∈ A}, fun g x hx ↦ A.smul_mem g hx⟩
  have hA'G : IsGENR G A' := hAG.of_homeomorph
    { toFun := fun x ↦ ⟨⟨x, hAB x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun _ _ ↦ rfl
  obtain ⟨F, hFG, hF⟩ := hBG.exists_extendOn_of_isConnBelow (Y := Y) hG (A := A')
    (hA.preimage continuous_subtype_val) hA'G (fun x hx ↦ by
      obtain ⟨n, hn, hYn⟩ := hY x x.2 hx
      rw [SubMulAction.stabilizer_of_subMul]
      exact ⟨n, hasCoveringDimLE_image_orbit_subtype B hn fun y hy ↦ ⟨y.2,
        (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul y)).symm.trans hy.1, hy.2⟩,
        hYn⟩)
    (f := fun x ↦ f x) (hf.comp continuous_subtype_val.continuousOn fun x hx ↦ hx)
    fun g x hx ↦ hfG g x hx
  let F' : M → Y := fun x ↦ if h : x ∈ B then F ⟨x, h⟩ else f x
  have hF' : ∀ x (hx : x ∈ B), F' x = F ⟨x, hx⟩ := fun x hx ↦ dite_eq_left hx
  refine ⟨F', ?_, fun g x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (B : Set M).domRestrict F' = fun x : B ↦ F x := funext fun x ↦ hF' x x.2
    rw [this]
    exact F.continuous
  · rw [hF' _ (B.smul_mem g hx), hF' x hx]
    exact hFG g ⟨x, hx⟩
  · rw [hF' x (hAB hx)]
    exact hF (x := ⟨x, hAB hx⟩) hx

end TopComb
