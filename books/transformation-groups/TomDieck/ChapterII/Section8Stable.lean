module

public import TopComb.EquivariantHomotopy.StableStem.RetractIndex
public import TopComb.EquivariantHomotopy.StableStem.TransferIndex

/-!
# Chapter II, Section 8: the Burnside ring and stable self-maps of `S⁰`

T. tom Dieck, *Transformation Groups*, pp. 155–157, and Exercises (8.13).1 and (8.13).5, p. 160,
for a finite group `G`.

**The ring `ω₀ᴳ`** is `TopComb.StableStem G`, the group `ω₀ᴳ(S⁰; S⁰)` of Section II.6. The element
represented by a pointed `G`-map `f : S^V → S^V`, for a complex representation `V`, is
`TopComb.stemClass f`. For an isomorphism `φ : U ⊕ V ≅ W` of representations, `f ∧ g` is
`TopComb.sphereSmash φ _ f g : S^W → S^W`. The ring structure (`TopComb.StableStem.instCommRing`)
exists for every group `G`.

**The degree function** `δ : ω₀ᴳ → C(G)` is `TopComb.stemGhostHom G`, where `C(G)` is the ring of
functions `OrbitType G → ℤ` on the conjugacy classes of subgroups; its value at `(H)` is
`TopComb.stemDegree H`. For `f : S^V → S^V` with `V^H ≠ 0` it is the degree
`TopComb.sphereFixedDegree f H` of `f^H`.

**The Burnside ring** `A(G)` appears in two forms. `TopComb.BurnsideRing G` is the Grothendieck ring
of finite `G`-sets. `TopComb.EulerClassGroup G` consists of the classes of compact `G`-ENRs `X`, two
of them being equivalent if `χ(X^K/NK) = χ(Y^K/NK)` for all subgroups `K`.

**The index** `I(S)` of a finite `G`-set `S` is `TopComb.stemIndex G S`. An embedding of `S` in `V`
with disjoint balls about its points is `TopComb.SeparatedPoints G S V`; the map `S^V → S^V` of
pp. 156–157 for the retraction `r` of the union of the balls to `S` is
`TopComb.SeparatedPoints.indexMap`, given by `v ↦ ϱ(v) (v - r(v))` with
`ϱ(v) = (ε - ‖v - r(v)‖)⁻¹` in the balls of radius `ε`.
-/

@[expose] public section

noncomputable section

open Module OnePoint TopComb

namespace TomDieck

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G]

section Representations

variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  [DistribMulAction G U] [SMulCommClass G ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W] [SMulCommClass G ℂ W]

/-- **The ring structure of `ω₀ᴳ`** (pp. 155–156): the composition `f ∘ f'` of self-maps of `S^V`
and the smash product `f ∧ g` of self-maps of `S^U` and `S^V` represent the products in the
commutative ring `ω₀ᴳ`; the identity represents `1`. In particular both assignments are well defined
on stable classes, and they give the same multiplication. -/
theorem stableStem_multiplication :
    (∀ f f' : SphereSelfMap G V, stemClass (f.comp f') = stemClass f * stemClass f') ∧
    (∀ (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (f : SphereSelfMap G U)
      (f' : SphereSelfMap G V),
      stemClass (sphereSmash (φ.restrictScalars ℝ) hφ f f') = stemClass f * stemClass f') ∧
    stemClass (.id G ∞ : SphereSelfMap G V) = 1 :=
  ⟨stemClass_comp, stemClass_smash, stemClass_id⟩

variable [Finite G]

/-- **Degrees do not change under suspension** (p. 156): if `f : S^U → S^U` and `f' : S^V → S^V`
represent the same element of `ω₀ᴳ`, then `deg f^H = deg f'^H` for each `H` with `U^H ≠ 0` and
`V^H ≠ 0`, and this number is the value at `(H)` of the degree function of the element. -/
theorem degreeFunction_welldefined {f : SphereSelfMap G U} {f' : SphereSelfMap G V}
    (h : stemClass f = stemClass f') {H : Subgroup G} (hU : 0 < finrank ℝ (repFixed U H))
    (hV : 0 < finrank ℝ (repFixed V H)) :
    sphereFixedDegree f H = sphereFixedDegree f' H ∧
      stemGhostHom G (stemClass f) (OrbitType.mk H) = sphereFixedDegree f H :=
  ⟨sphereFixedDegree_eq_of_stemClass_eq hU hV h,
    (stemGhostHom_mk _ H).trans (stemDegree_stemClass hU f)⟩

/-- **The Hopf theorem for `[S^V, S^V]⁰_G`** (Exercise (8.13).5, p. 160, the hint): for a complex
representation `V` with `V^G ≠ 0`, two pointed `G`-maps `S^V → S^V` are homotopic if and only if
their degree functions are equal. -/
theorem exercise_II_8_13_5_unstable (hV : 0 < finrank ℝ (repFixed V (⊤ : Subgroup G)))
    (f f' : SphereSelfMap G V) : PointedEquivariantHomotopic f f' ↔
      ∀ H : Subgroup G, sphereFixedDegree f H = sphereFixedDegree f' H :=
  sphereSelfMap_homotopic_iff (hasEvenGaps_of_complex hV) f f'

variable {S : Type} [MulAction G S] [Finite S]

/-- **The index of a finite `G`-set** (pp. 156–157): for each embedding of `S` in a complex
representation `V` with `V^G ≠ 0` and each radius, the constructed map `f : S^V → S^V` represents
the same element `I(S)` of `ω₀ᴳ`, and `f^H` has degree `χ(S^H) = |S^H|`. -/
theorem index_independent (a : SeparatedPoints G S V)
    (hV : 0 < finrank ℝ (repFixed V (⊤ : Subgroup G))) :
    stemClass a.indexMap = stemIndex G S ∧ ∀ H : Subgroup G,
      sphereFixedDegree a.indexMap H = Nat.card (MulAction.fixedPointsSet H S) :=
  ⟨stemClass_indexMap a hV, fun H ↦ a.sphereFixedDegree_indexMap
    ((hasEvenGaps_of_complex hV).two_le_finrank H)⟩

end Representations

variable [Finite G]

/-- **Exercise (8.13).5** (p. 160; used on p. 156) for finite `G`: the ring homomorphism
`δ : ω₀ᴳ → C(G)`, which associates to an element its degree function, is injective. -/
theorem exercise_II_8_13_5 :
    Function.Injective (stemGhostHom G : StableStem G →+* (OrbitType G → ℤ)) :=
  stemGhostHom_injective

/-- **`A(G)` and `ω₀ᴳ` are described by the same congruences** (p. 157, the computational proof),
for finite `G`: the images of `δ : ω₀ᴳ → C(G)` and of `A(G) → C(G)` agree, and a function `d`
belongs to them if and only if, for each `H`, the sum `∑_{w ∈ WH} d(⟨w⟩H)` is divisible by `|WH|`,
where `⟨w⟩H` is the preimage in `NH` of the subgroup generated by `w`. -/
theorem degreeFunction_congruences :
    (stemGhostHom G).range = (BurnsideRing.ghostHom : BurnsideRing G →+* _).range ∧
    ∀ d : OrbitType G → ℤ, d ∈ (stemGhostHom G).range ↔ ∀ H : Subgroup G,
      (Nat.card H.WeylGroup : ℤ) ∣ ∑ᶠ w : H.WeylGroup,
        d (OrbitType.mk (weylPreimage H (Subgroup.zpowers w))) :=
  ⟨range_stemGhostHom, mem_range_stemGhostHom_iff⟩

/-- **(8.4)** (p. 157) for finite `G`, with `A(G)` the Grothendieck ring of finite `G`-sets: there
is exactly one additive map `I : A(G) → ω₀ᴳ` which sends the class of each finite `G`-set `S` to
its index `I(S)`. It is an isomorphism of rings, and the degree function of `I(S)` is
`(H) ↦ |S^H|`. -/
theorem display_II_8_4 :
    ∃ I : BurnsideRing G ≃+* StableStem G,
      (∀ (S : Type) [MulAction G S] [Finite S], I (BurnsideRing.classOf S) = stemIndex G S) ∧
      (∀ (S : Type) [MulAction G S] [Finite S] (H : Subgroup G),
        stemGhostHom G (I (BurnsideRing.classOf S)) (OrbitType.mk H) =
          Nat.card (MulAction.fixedPointsSet H S)) ∧
      ∀ J : BurnsideRing G →+ StableStem G,
        (∀ (S : Type) [MulAction G S] [Finite S], J (BurnsideRing.classOf S) = stemIndex G S) →
          ∀ x, J x = I x := by
  refine ⟨burnsideStemEquiv G, fun S _ _ ↦ burnsideStemEquiv_classOf S, fun S _ _ H ↦ ?_,
    fun J hJ ↦ ?_⟩
  · rw [burnsideStemEquiv_classOf, stemGhostHom_mk, stemDegree_stemIndex]
  · have h : J = (burnsideStemEquiv G).toAddMonoidHom := BurnsideRing.addHom_ext fun o ↦ by
      have h1 := (hJ (G ⧸ o.out)).trans (burnsideStemEquiv_classOf (G ⧸ o.out)).symm
      rwa [BurnsideRing.classOf_quotient, OrbitType.mk_out] at h1
    exact DFunLike.congr_fun h

/-- **(8.4)** (p. 157) for finite `G`, with the classes of compact `G`-ENRs: there is an isomorphism
of rings from the ring of Euler characteristic classes of compact `G`-ENRs to `ω₀ᴳ` which sends the
class of each orbit `G/H` to the index `I(G/H)`, and the class of a finite `G`-complex `Y` to an
element with degree function `(H) ↦ χ(Y^H)`. -/
theorem display_II_8_4_retracts [TopologicalSpace G] [DiscreteTopology G]
    [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :
    ∃ I : EulerClassGroup G ≃+* StableStem G,
      (∀ H : Subgroup G,
        I (EulerClassGroup.of (.orbit hG.out H (isClosed_discrete _))) = stemIndex G (G ⧸ H)) ∧
      ∀ (Y : FiniteGComplex G) (H : Subgroup G)
        [TauCeti.FiniteCWType (fixedSubMulAction H Y.space)],
        stemGhostHom G (I (EulerClassGroup.ofComplex Y)) (OrbitType.mk H) =
          TauCeti.eulerChar (fixedSubMulAction H Y.space) :=
  ⟨retractStemEquiv G, retractStemEquiv_orbit, fun Y H _ ↦
    (stemGhostHom_mk _ H).trans (stemDegree_retractStemEquiv_ofComplex Y H)⟩

/-- **Exercise (8.13).1** (p. 160) for finite `G`-sets: the index is compatible with sums and
products, `I(S ⊔ T) = I(S) + I(T)` and `I(S × T) = I(S) I(T)`, and the index of a point is `1`. -/
theorem exercise_II_8_13_1 (S T : Type) [MulAction G S] [MulAction G T] [Finite S] [Finite T] :
    stemIndex G (S ⊕ T) = stemIndex G S + stemIndex G T ∧
      stemIndex G (S × T) = stemIndex G S * stemIndex G T ∧ stemIndex G Unit = 1 :=
  ⟨stemIndex_sum S T, stemIndex_prod S T, stemIndex_unit⟩

/-- **The basis of `ω₀ᴳ`** (p. 156, after (8.2), with the elements `I(G/H)` of (8.5)) for finite
`G`: the elements `I(G/H)`, `(H)` running through the conjugacy classes of subgroups, form a basis
of the abelian group `ω₀ᴳ`. The proof uses the congruences, not the decomposition (8.1). -/
theorem stableStem_basis :
    ∃ b : Basis (OrbitType G) ℤ (StableStem G), ∀ H : Subgroup G,
      b (OrbitType.mk H) = stemIndex G (G ⧸ H) :=
  ⟨stemBasis G, stemBasis_mk⟩

/-- **Proposition (8.5)** (p. 157) for finite `G`, in the form of the transfer from `H` to `G`: the
composition `ω₀ᴴ(S⁰; S⁰) → ω₀ᴳ(S⁰; G₊ ∧_H S⁰) → ω₀ᴳ(S⁰; S⁰)` of the extension homomorphism of (6.13)
with the map induced by the projection sends the class of the identity to `I(G/H)`. More generally
it sends the restriction of `z ∈ ω₀ᴳ` to `I(G/H) z`. -/
theorem proposition_II_8_5_transfer [TopologicalSpace G] [DiscreteTopology G] (H : Subgroup G) :
    stemTransfer H (StableClasses.res H 1) = stemIndex G (G ⧸ H) ∧
      ∀ z : StableStem G, stemTransfer H (StableClasses.res H z) = stemIndex G (G ⧸ H) * z :=
  ⟨stemTransfer_one H, stemTransfer_res H⟩

end TomDieck
