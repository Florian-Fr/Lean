module

public import TopComb.EquivariantRetracts.Extension
public import TopComb.TransformationGroups.StratumSections

/-!
# Extension of equivariant maps with a dimension bound for each orbit type

Let a finite group `G` act on a metrizable space `X`, and let `f : A → Y` be an equivariant map on a
closed invariant subset. Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*, Theorem 1.3 (p. 25), compare the dimension of the set `X_(H)` of the points of
orbit type `(H)` with the connectivity of `Y^H`. The bounds may be different for different orbit
types, and only the points outside `A` matter.

* `TopComb.hasCoveringDimLE_orbit_image`: the image of a set of points of one orbit type in the
  orbit space has at most the dimension of the set.
* `TopComb.exists_equivariant_extension_of_orbitTypes`: extension to `X`.
* `TopComb.exists_equivariant_extension_union_of_orbitTypes`: extension from `A` to `A ∪ B`, with
  bounds for the points of `B ∖ A` only.
* `TopComb.exists_equivariant_map_of_orbitTypes`: existence of equivariant maps.
* `TopComb.exists_equivariant_extension_near_of_orbitTypes`: extension to a neighbourhood.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction

namespace TopComb

/-- A compact Euclidean neighborhood retract which is connected below `n` has the extension property
over closed sections of relative dimension at most `n`. -/
theorem IsENR.extendsOnSections_univ {X Z : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [TopologicalSpace Z] [CompactSpace Z] {A : Set X} {n : ℕ} (hz : IsENR Z)
    (hc : IsConnBelow n Z) : ExtendsOnSections A univ Z n := by
  intro D P hD hP hp _ hd u
  let S : Set D := Subtype.val ⁻¹' P
  have hdim : HasCoveringDimLE (Sᶜ : Set D) n :=
    ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict (D \ P)
      (fun x : ↥(Sᶜ : Set D) => ⟨x.val.2, x.2⟩)).hasCoveringDimLE hd
  have : Nonempty Z := hc.1
  obtain ⟨v, hv⟩ :=
    exists_extension_of_hasCoveringDimLE_compl_of_isEuclideanNeighborhoodRetract hdim
      (hz.resolve_left fun h => h.false hc.1.some) hc (hP.preimage continuous_subtype_val)
      (u.comp (⟨fun x => ⟨x.val, x.2⟩, by fun_prop⟩ : C(S, P)))
  exact ⟨D, hD, Subset.rfl, hp, v, fun x => hv ⟨inclusion hp x, x.2⟩, by simp⟩

section Finite

variable {G X Y : Type*} [Group G] [Finite G] [TopologicalSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y]

/-- The image in the orbit space of an invariant set of points of one orbit type has at most the
dimension of the set. -/
theorem hasCoveringDimLE_orbit_image {S : Set X} {H : Subgroup G}
    (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hH : S ⊆ pointsOfType G H) {n : ℕ}
    (hd : HasCoveringDimLE S n) : HasCoveringDimLE (Quotient.mk (orbitRel G X) '' S) n := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  refine hasCoveringDimLE_of_forall_exists_isOpen fun q => ?_
  obtain ⟨U, ho, hq, s, hs⟩ := exists_local_fixed_section_of_stratum hS
    (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G)
    (fun _ h => orbitTypeOf_eq_mk_iff_isOrbitOfType.mp (hH h)) q
  refine ⟨U, ho, hq, ?_⟩
  have he : IsEmbedding s := by
    apply IsEmbedding.of_comp s.continuous
      (show Continuous (Quotient.mk (orbitRel G X)) from continuous_quot_mk)
    rw [show Quotient.mk (orbitRel G X) ∘ s = fun u : U => u.1.1 from
      funext fun u => (hs u).2.2]
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  exact (he.codRestrict S fun u => (hs u).1).hasCoveringDimLE hd

variable {A : Set X} (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)

include ha

/-- **Equivariant extension with a bound for each orbit type** (Kushkuley and Balanov, Theorem 1.3).
For every orbit type `(H)` outside `A` let the set of the points of this type outside `A` have
dimension at most `n(H)`, and let `Y^H` be a compact Euclidean neighborhood retract which is
connected below `n(H)`. Then every equivariant map `A → Y` extends to an equivariant map `X → Y`. -/
theorem exists_equivariant_extension_of_orbitTypes [CompactSpace Y] [T2Space Y]
    (n : OrbitType G → ℕ)
    (hd : ∀ x ∉ A, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ A : Set X)
      (n (orbitTypeOf G x)))
    (hy : ∀ x ∉ A, IsENR (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow (n (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) Y))
    (f : C(A, Y)) (hf : ∀ (g : G) (a : A), f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ F : C(X, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  have hdim (x : X) (hx : x ∉ A) := hasCoveringDimLE_orbit_image (G := G)
    (S := pointsOfType G (stabilizer G x) \ A)
    (fun g y h => ⟨smul_mem_pointsOfType g h.1, fun hk => h.2 (by simpa using hi g⁻¹ _ hk)⟩)
    sdiff_subset (hd x hx)
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : ContinuousSMul G Y :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  obtain ⟨E, _, _, _, F, he, hv, hdis⟩ := hasExtensionNear_of_finite_orbitTypes (L := univ)
    (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G) ha hi (toFinite _)
    isClosed_univ (fun _ _ _ => mem_univ _) (fun H ⟨x, hx, hH⟩ => by
      subst hH
      have : CompactSpace (fixedSubMulAction (stabilizer G x) Y) :=
        isCompact_iff_compactSpace.mp
          (isClosed_fixedSubMulAction (H := stabilizer G x) (X := Y)).isCompact
      exact ⟨n (orbitTypeOf G x), hdim x hx, (hy x hx).1.extendsOnSections_univ (hy x hx).2⟩) hf
  have hu (x : X) : x ∈ E := Classical.byContradiction fun hn =>
    disjoint_left.mp hdis (mem_univ x) (subset_closure ⟨mem_univ _, hn⟩)
  exact ⟨F.comp ⟨fun x => ⟨x, hu x⟩, by fun_prop⟩, fun g x => he g ⟨x, hu x⟩, fun a => hv a⟩

/-- **Extension to a neighbourhood.** If the points of each orbit type outside `A` form a
finite-dimensional set and the corresponding fixed sets of `Y` are Euclidean neighborhood retracts,
an equivariant map on `A` extends to an invariant open neighbourhood. No connectivity is needed. -/
theorem exists_equivariant_extension_near_of_orbitTypes (n : OrbitType G → ℕ)
    (hd : ∀ x ∉ A, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ A : Set X)
      (n (orbitTypeOf G x)))
    (hy : ∀ x ∉ A, IsENR (fixedSubMulAction (stabilizer G x) Y))
    (f : C(A, Y)) (hf : ∀ (g : G) (a : A), f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (U : Set X) (_ : IsOpen U) (hu : A ⊆ U) (hiu : ∀ g : G, ∀ a ∈ U, g • a ∈ U)
      (F : C(U, Y)), (∀ (g : G) (x : U), F ⟨g • (x : X), hiu g x x.2⟩ = g • F x) ∧
      ∀ a : A, F (inclusion hu a) = f a := by
  have hdim (x : X) (hx : x ∉ A) := hasCoveringDimLE_orbit_image (G := G)
    (S := pointsOfType G (stabilizer G x) \ A)
    (fun g y h => ⟨smul_mem_pointsOfType g h.1, fun hk => h.2 (by simpa using hi g⁻¹ _ hk)⟩)
    sdiff_subset (hd x hx)
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : ContinuousSMul G Y :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  obtain ⟨E, _, hiE, _, F, he, hv, hdis⟩ := hasExtensionNear_of_finite_orbitTypes (L := A)
    (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G) ha hi (toFinite _)
    ha hi (fun H ⟨x, hx, hH⟩ => by
      subst hH
      exact ⟨n (orbitTypeOf G x), hdim x hx, (hy x hx).extendsOnSections A _⟩) hf
  have hu : A ⊆ interior E := by
    rw [show univ \ E = Eᶜ by ext; simp, closure_compl] at hdis
    exact fun x hx => Classical.byContradiction fun hn => disjoint_left.mp hdis hx hn
  have hg (g : G) (a : X) (ha : a ∈ interior E) : g • a ∈ interior E := by
    have ho := (isOpen_interior (s := E)).preimage (continuous_const_smul (T := X) g⁻¹)
    refine interior_maximal (fun x hx => ?_) ho (by simpa)
    simpa using hiE g _ (interior_subset hx)
  exact ⟨_, isOpen_interior, hu, hg, F.comp ⟨inclusion interior_subset, continuous_inclusion _⟩,
    fun g x => he g (inclusion interior_subset x), fun a => hv a⟩

/-- **Extension from `A` to `A ∪ B`.** Only the points of `B ∖ A` enter the dimension bounds. -/
theorem exists_equivariant_extension_union_of_orbitTypes [CompactSpace Y] [T2Space Y]
    {B : Set X} (hb : IsClosed B) (hj : ∀ g : G, ∀ b ∈ B, g • b ∈ B) (n : OrbitType G → ℕ)
    (hd : ∀ x ∈ B \ A, HasCoveringDimLE (B ∩ (pointsOfType G (stabilizer G x) \ A) : Set X)
      (n (orbitTypeOf G x)))
    (hy : ∀ x ∈ B \ A, IsENR (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow (n (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) Y))
    (f : C(A, Y)) (hf : ∀ (g : G) (a : A), f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (hu : ∀ g : G, ∀ a ∈ A ∪ B, g • a ∈ A ∪ B) (F : C(↥(A ∪ B), Y)),
      (∀ (g : G) (x : ↥(A ∪ B)), F ⟨g • (x : X), hu g x x.2⟩ = g • F x) ∧
      ∀ a : A, F ⟨a, Or.inl a.2⟩ = f a := by
  have hu (g : G) (a : X) (h : a ∈ A ∪ B) : g • a ∈ A ∪ B := h.imp (hi g a) (hj g a)
  let S : SubMulAction G X := ⟨A ∪ B, fun g _ => hu g _⟩
  have hs : IsClosedEmbedding ((↑) : S → X) := (ha.union hb).isClosedEmbedding_subtypeVal
  have : MetrizableSpace S := hs.isEmbedding.metrizableSpace
  have hst (x : S) : stabilizer G x = stabilizer G (x : X) := by
    ext g
    simp only [mem_stabilizer_iff, Subtype.ext_iff, SubMulAction.val_smul]
  have hty (x : S) : orbitTypeOf G x = orbitTypeOf G (x : X) := congrArg OrbitType.mk (hst x)
  let D : Set S := ((↑) : S → X) ⁻¹' A
  have hx (x : S) (h : x ∉ D) : (x : X) ∈ B \ A := ⟨x.2.resolve_left h, h⟩
  let p : C(D, A) := ⟨fun x => ⟨x.val, x.2⟩, by fun_prop⟩
  obtain ⟨F, hF, hFa⟩ := exists_equivariant_extension_of_orbitTypes (X := S) (A := D)
    (ha.preimage hs.continuous) (fun g a h => hi g a h) n (fun x h => by
      rw [hst, hty]
      refine ((hs.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ ?_).hasCoveringDimLE
        (hd x (hx x h))
      intro y
      exact ⟨(hx y.1 y.2.2).1, (hty y.1).symm.trans y.2.1, y.2.2⟩)
    (fun x h => by rw [hst, hty]; exact hy x (hx x h)) (f.comp p) (fun g a => hf g (p a))
  exact ⟨hu, F, hF, fun a => hFa ⟨⟨a, Or.inl a.2⟩, a.2⟩⟩

omit ha in
/-- **Existence of equivariant maps.** For every orbit type `(H)` of `X` let the points of this type
form a set of dimension at most `n(H)`, and let `Y^H` be a Euclidean neighborhood retract which is
connected below `n(H)`. Then there is an equivariant map from `X` to the compact space `Y`. -/
theorem exists_equivariant_map_of_orbitTypes [CompactSpace Y] [T2Space Y] (n : OrbitType G → ℕ)
    (hd : ∀ x : X, HasCoveringDimLE (pointsOfType G (stabilizer G x) : Set X) (n (orbitTypeOf G x)))
    (hy : ∀ x : X, IsENR (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow (n (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) Y)) :
    ∃ F : C(X, Y), ∀ (g : G) x, F (g • x) = g • F x := by
  obtain ⟨F, hF, _⟩ := exists_equivariant_extension_of_orbitTypes (X := X) (A := ∅)
    isClosed_empty (fun _ _ h => h.elim) n (fun x _ => by rw [sdiff_empty]; exact hd x)
    (fun x _ => hy x) ⟨fun x => x.2.elim, continuous_of_discreteTopology⟩ (fun _ x => x.2.elim)
  exact ⟨F, hF⟩

end Finite

end TopComb
