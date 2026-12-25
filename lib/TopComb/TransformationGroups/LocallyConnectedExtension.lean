module

public import TopComb.Dimension.LocallyConnectedExtension
public import TopComb.TransformationGroups.RelativeOrbitExtension

/-!
# Extending equivariant maps into spaces with locally connected fixed point sets

The equivariant Kuratowski–Dugundji theorem (Theorem 1.3 of A. Kushkuley and Z. Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, p. 25). Let a compact Lie group `G` act
on metrizable spaces `X` and `Y`, and let `A ⊆ X` be closed and invariant, such that `X ∖ A` has
finitely many orbit types. For every isotropy group `H` of a point outside `A` let `n` be a number
such that the points of type `G/H` outside `A` have an image of dimension at most `n` in the orbit
space.

* `TopComb.exists_equivariant_extension_of_isLocallyConnBelow`: if each `Y^H` is
  `(n - 1)`-connected and locally `(n - 1)`-connected, then every equivariant map `A → Y` extends
  to an equivariant map `X → Y`.
* `TopComb.exists_equivariant_extension_neighborhood_of_isLocallyConnBelow`: if each `Y^H` is
  locally `(n - 1)`-connected, then every equivariant map `A → Y` extends to an equivariant map on
  an invariant open neighbourhood of `A`.

The fixed point sets need not be compact, locally compact or finite-dimensional. The extension over
one orbit type is `TopComb.IsLocallyConnBelow.exists_extension` on closed sections of the orbit map
(`TopComb.hasExtensionNear_of_finite_orbitTypes`).
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction

namespace TopComb

section Sections

variable {X Z : Type*} [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Z]
  [PseudoMetrizableSpace Z] {A : Set X} {n : ℕ}

private theorem hasCoveringDimLE_compl_preimage {D P : Set X}
    (h : HasCoveringDimLE (D \ P : Set X) n) :
    HasCoveringDimLE ((Subtype.val ⁻¹' P : Set D)ᶜ : Set D) n := by
  have h' : IsEmbedding (fun x : ↥((Subtype.val ⁻¹' P : Set D)ᶜ) => (x.val : X)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  exact (h'.codRestrict (D \ P) (fun x => ⟨x.val.2, x.2⟩)).hasCoveringDimLE h

/-- An `(n - 1)`-connected and locally `(n - 1)`-connected space has the global extension property
over closed sections of relative dimension at most `n`. -/
theorem IsLocallyConnBelow.extendsOnSections (hz : IsLocallyConnBelow n Z)
    (hc : IsConnBelow n Z) : ExtendsOnSections A univ Z n := by
  intro D P hD hP hp _ hd u
  let S : Set D := Subtype.val ⁻¹' P
  let j : C(S, P) := ⟨fun x => ⟨x.val, x.2⟩, by fun_prop⟩
  obtain ⟨v, hv⟩ := hz.exists_extension hc (hP.preimage continuous_subtype_val)
    (hasCoveringDimLE_compl_preimage hd) (u.comp j)
  exact ⟨D, hD, Subset.rfl, hp, v, fun x => hv ⟨inclusion hp x, x.2⟩, by simp⟩

/-- A locally `(n - 1)`-connected space has the extension property near `A` over closed sections of
relative dimension at most `n`. -/
theorem IsLocallyConnBelow.extendsOnSections_near (hz : IsLocallyConnBelow n Z) :
    ExtendsOnSections A A Z n := by
  intro D P hD hP hp hA hd u
  let S : Set D := Subtype.val ⁻¹' P
  have hS : IsClosed S := hP.preimage continuous_subtype_val
  let j : C(S, P) := ⟨fun x => ⟨x.val, x.2⟩, by fun_prop⟩
  obtain ⟨U, ho, hu, v, hv⟩ := hz.exists_extension_neighborhood hS
    (hasCoveringDimLE_compl_preimage hd) (u.comp j)
  obtain ⟨V, hVo, hV, hVU⟩ := normal_exists_closure_subset hS ho hu
  -- the closure of `V`, as a closed subset of the ambient space
  let K : Set X := Subtype.val '' closure V
  have hK : IsClosed K := hD.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
  have hKD : K ⊆ D := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hKU : ∀ x (hx : x ∈ K), (⟨x, hKD hx⟩ : D) ∈ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hVU hx
  have hPK : P ⊆ K := fun x hx => ⟨⟨x, hp hx⟩, subset_closure (hV hx), rfl⟩
  let i : C(K, U) := ⟨fun x => ⟨⟨x, hKD x.2⟩, hKU x x.2⟩, by fun_prop⟩
  refine ⟨K, hK, hKD, hPK, v.comp i, fun x => hv ⟨⟨x, hp x.2⟩, x.2⟩, ?_⟩
  -- the remaining part of `D` lies in the closed set `D ∖ V`, which does not meet `A`
  have hs : D \ K ⊆ Subtype.val '' Vᶜ :=
    fun x hx => ⟨⟨x, hx.1⟩, fun h => hx.2 ⟨_, subset_closure h, rfl⟩, rfl⟩
  rw [disjoint_left]
  intro x ha hx
  obtain ⟨y, hy, rfl⟩ := closure_minimal hs
    (hD.isClosedEmbedding_subtypeVal.isClosedMap _ hVo.isClosed_compl) hx
  exact hy (hV (hA ⟨y.2, ha⟩))

end Sections

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MulAction G Y] [ContinuousSMul G Y] {A : Set X}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (ha : IsClosed A)
  (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (hfin : (orbitTypeOf G '' Aᶜ).Finite)

include hG ha hfin

/-- **The equivariant Kuratowski–Dugundji theorem** (Theorem 1.3 of Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, p. 25, global statement). Let a compact
Lie group `G` act on metrizable spaces `X` and `Y`, let `A ⊆ X` be closed and invariant, and let
`X ∖ A` have finitely many orbit types. Suppose that for every isotropy group `H` of a point outside
`A` there is an `n` such that the image of the points of type `G/H` outside `A` in the orbit space
has dimension at most `n`, and `Y^H` is `(n - 1)`-connected and locally `(n - 1)`-connected. Then
every equivariant map `A → Y` extends to an equivariant map `X → Y`. -/
theorem exists_equivariant_extension_of_isLocallyConnBelow
    (hd : ∀ H : Subgroup G, (∃ x ∉ A, stabilizer G x = H) → ∃ n : ℕ,
      HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A)) n ∧
      IsLocallyConnBelow n (fixedSubMulAction H Y) ∧ IsConnBelow n (fixedSubMulAction H Y))
    (f : C(A, Y)) (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ F : C(X, Y), (∀ g : G, ∀ x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  obtain ⟨E, _, _, _, F, he, hv, hdis⟩ := hasExtensionNear_of_finite_orbitTypes hG ha hi hfin
    isClosed_univ (fun _ _ _ => mem_univ _) (fun H hx => by
      obtain ⟨n, hdim, hl, hc⟩ := hd H hx
      have : PseudoMetrizableSpace (fixedSubMulAction H Y) :=
        IsInducing.subtypeVal.pseudoMetrizableSpace
      exact ⟨n, hdim, hl.extendsOnSections hc⟩) hf
  have hu (x : X) : x ∈ E := Classical.byContradiction fun hn =>
    disjoint_left.mp hdis (mem_univ x) (subset_closure ⟨mem_univ _, hn⟩)
  exact ⟨F.comp ⟨fun x => ⟨x, hu x⟩, by fun_prop⟩,
    fun g x => he g ⟨x, hu x⟩, fun a => hv a⟩

/-- **The equivariant Kuratowski–Dugundji theorem, neighbourhood form** (Theorem 1.3 of Kushkuley
and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 25, local statement). Let
a compact Lie group `G` act on metrizable spaces `X` and `Y`, let `A ⊆ X` be closed and invariant,
and let `X ∖ A` have finitely many orbit types. Suppose that for every isotropy group `H` of a point
outside `A` there is an `n` such that the image of the points of type `G/H` outside `A` in the orbit
space has dimension at most `n`, and `Y^H` is locally `(n - 1)`-connected. Then every equivariant
map `A → Y` extends to an equivariant map on an invariant open neighbourhood of `A`. -/
theorem exists_equivariant_extension_neighborhood_of_isLocallyConnBelow
    (hd : ∀ H : Subgroup G, (∃ x ∉ A, stabilizer G x = H) → ∃ n : ℕ,
      HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A)) n ∧
      IsLocallyConnBelow n (fixedSubMulAction H Y))
    (f : C(A, Y)) (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (U : Set X) (_ : IsOpen U) (hu : A ⊆ U) (hiu : ∀ g : G, ∀ a ∈ U, g • a ∈ U)
      (F : C(U, Y)), (∀ g : G, ∀ x : U, F ⟨g • (x : X), hiu g x x.2⟩ = g • F x) ∧
      ∀ a : A, F (inclusion hu a) = f a := by
  obtain ⟨E, _, hiE, _, F, he, hv, hdis⟩ := hasExtensionNear_of_finite_orbitTypes hG ha hi hfin
    ha hi (fun H hx => by
      obtain ⟨n, hdim, hl⟩ := hd H hx
      have : PseudoMetrizableSpace (fixedSubMulAction H Y) :=
        IsInducing.subtypeVal.pseudoMetrizableSpace
      exact ⟨n, hdim, hl.extendsOnSections_near⟩) hf
  have hu : A ⊆ interior E := by
    rw [show univ \ E = Eᶜ by ext; simp, closure_compl] at hdis
    exact fun x hx => Classical.byContradiction fun hn => disjoint_left.mp hdis hx hn
  have hg (g : G) (a : X) (ha : a ∈ interior E) : g • a ∈ interior E := by
    have ho := (isOpen_interior (s := E)).preimage (continuous_const_smul (T := X) g⁻¹)
    refine interior_maximal (fun x hx => ?_) ho (by simpa)
    simpa using hiE g _ (interior_subset hx)
  exact ⟨_, isOpen_interior, hu, hg, F.comp ⟨inclusion interior_subset, continuous_inclusion _⟩,
    fun g x => he g (inclusion interior_subset x), fun a => hv a⟩

end TopComb
