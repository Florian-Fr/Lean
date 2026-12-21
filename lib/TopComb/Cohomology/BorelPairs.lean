module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TopComb.Volovikov.Borel

/-!
# Borel cohomology of pairs

For a discrete group `G`, a `G`-space `Y` and a `G`-invariant subset `A ⊆ Y`, the Borel
construction `A_G = EG ×_G A` of `A` is a subspace of `Y_G = EG ×_G Y`: the map
`A_G → Y_G` induced by the inclusion is an embedding
(`TopComb.isEmbedding_borelMap_subMulActionIncl`; for open `A` this is
`TopComb.Volovikov.isOpenEmbedding_borelMap_subMulActionIncl`). Hence `(Y_G, A_G)` is a
topological pair (`TopComb.borelPair`), the relative Borel cohomology
`H*_G(Y, A) = H*(Y_G, A_G)` is its relative singular cohomology, and the long exact sequence of the
pair is the exact sequence

`⋯ → Hⁿ_G(Y, A) → Hⁿ_G(Y) → Hⁿ_G(A) → Hⁿ⁺¹_G(Y, A) → ⋯`

(`TopComb.borelPair_exact_relative`, `borelPair_exact_space`, `borelPair_exact_subspace`).

This is T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), III.(1.4), p. 178.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti Set Topology

namespace TopComb

variable {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- The quotient map `EG × Y → EG ×_G Y`, `(e, y) ↦ [e, y]`, is an open quotient map. -/
theorem isOpenQuotientMap_borelMk :
    IsOpenQuotientMap (fun p : universalGSpace G × Y => borelMk G p.1 p.2) :=
  (isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap_balancedProductMk Y

/-- **The Borel construction of an invariant subset is a subspace**: for a `G`-invariant subset
`A ⊆ Y`, the map `A_G → Y_G` induced by the inclusion is an embedding. -/
theorem isEmbedding_borelMap_subMulActionIncl (A : SubMulAction G Y) :
    IsEmbedding (borelMap (Volovikov.subMulActionIncl A)) := by
  have hinj : Function.Injective (borelMap (Volovikov.subMulActionIncl A)) := by
    intro z z' h
    obtain ⟨⟨e, y⟩, rfl⟩ := borelMk_surjective z
    obtain ⟨⟨e', y'⟩, rfl⟩ := borelMk_surjective z'
    simp only [borelMap_mk, Volovikov.subMulActionIncl_apply, borelMk_eq_borelMk_iff] at h ⊢
    obtain ⟨g, hge, hgy⟩ := h
    exact ⟨g, hge, Subtype.ext hgy⟩
  refine ⟨⟨?_⟩, hinj⟩
  ext s
  rw [isOpen_induced_iff]
  constructor
  · intro hs
    have hqA : Continuous (fun p : universalGSpace G × A => borelMk G p.1 p.2) :=
      (isOpenQuotientMap_borelMk (G := G) (Y := A)).continuous
    have hemb : IsEmbedding (Prod.map id Subtype.val : universalGSpace G × A → _ × Y) :=
      IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    obtain ⟨W, hW, hWP⟩ := hemb.isOpen_iff.mp (hs.preimage hqA)
    let W' : Set (universalGSpace G × Y) := ⋃ g : G, (fun p => g • p) ⁻¹' W
    have hW' : IsOpen W' := isOpen_iUnion fun g => hW.preimage (continuous_const_smul g)
    refine ⟨(fun p : universalGSpace G × Y => borelMk G p.1 p.2) '' W',
      (isOpenQuotientMap_borelMk (G := G) (Y := Y)).isOpenMap _ hW', ?_⟩
    ext z
    obtain ⟨⟨e, a⟩, rfl⟩ := borelMk_surjective z
    simp only [mem_preimage, borelMap_mk, Volovikov.subMulActionIncl_apply, mem_image]
    constructor
    · rintro ⟨⟨e', y'⟩, hmem, heq⟩
      obtain ⟨g, hge, hgy⟩ := borelMk_eq_borelMk_iff.mp heq
      obtain ⟨h, hh⟩ := mem_iUnion.mp hmem
      have hP : ((h * g) • e, (h * g) • a) ∈
          (fun p : universalGSpace G × A => borelMk G p.1 p.2) ⁻¹' s := by
        rw [← hWP]
        change ((h * g) • e, (h * g) • (a : Y)) ∈ W
        rw [mul_smul, mul_smul, hge, hgy]
        exact hh
      have hb : borelMk G ((h * g) • e) ((h * g) • a) = borelMk G e a :=
        borelMk_eq_borelMk_iff.mpr ⟨h * g, rfl, rfl⟩
      simpa [hb] using hP
    · intro hz
      refine ⟨(e, a), mem_iUnion.mpr ⟨1, ?_⟩, rfl⟩
      have : (e, a) ∈ (fun p : universalGSpace G × A => borelMk G p.1 p.2) ⁻¹' s := hz
      rw [← hWP] at this
      simpa using this
  · rintro ⟨t, ht, rfl⟩
    exact ht.preimage (borelMap _).continuous

/-- The pair `(Y_G, A_G)` of Borel constructions of a `G`-space `Y` and an invariant subset `A`. -/
def borelPair (A : SubMulAction G Y) : TopPair :=
  TopPair.of (A := TopCat.of (borelSpace G A)) (X := TopCat.of (borelSpace G Y))
    (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl A)))
    (isEmbedding_borelMap_subMulActionIncl A)

variable {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C) (k : Type*) [Ring k]
  [Linear k C] (M : C) (A : SubMulAction G Y)

/-- The relative Borel cohomology `Hⁿ_G(Y, A) = Hⁿ(Y_G, A_G)`. -/
abbrev borelCohomologyRel (n : ℕ) : ModuleCat k := (borelPair A).singularCohomology R k M n

/-- `Hⁿ_G(Y, A) → Hⁿ_G(Y)`. -/
abbrev borelRelToAbs (n : ℕ) :
    borelCohomologyRel R k M A n ⟶ (TopCat.of (borelSpace G Y)).singularCohomology R k M n :=
  (borelPair A).singularCohomologyπ R k M n

/-- `Hⁿ_G(Y) → Hⁿ_G(A)`, the restriction along `A_G → Y_G`. -/
abbrev borelRestrict (n : ℕ) :
    (TopCat.of (borelSpace G Y)).singularCohomology R k M n ⟶
      (TopCat.of (borelSpace G A)).singularCohomology R k M n :=
  TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl A))) n

/-- The connecting map `Hⁿ_G(A) → Hⁿ⁺¹_G(Y, A)`. -/
abbrev borelConnecting (n : ℕ) :
    (TopCat.of (borelSpace G A)).singularCohomology R k M n ⟶ borelCohomologyRel R k M A (n + 1) :=
  (borelPair A).singularCohomologyδ R k M n (n + 1) rfl

theorem borelRelToAbs_comp_borelRestrict (n : ℕ) :
    borelRelToAbs R k M A n ≫ borelRestrict R k M A n = 0 :=
  (borelPair A).singularCohomologyπ_comp_singularCohomologyMap R k M n

theorem borelRestrict_comp_borelConnecting (n : ℕ) :
    borelRestrict R k M A n ≫ borelConnecting R k M A n = 0 :=
  (borelPair A).singularCohomologyMap_comp_singularCohomologyδ R k M n (n + 1) rfl

theorem borelConnecting_comp_borelRelToAbs (n : ℕ) :
    borelConnecting R k M A n ≫ borelRelToAbs R k M A (n + 1) = 0 :=
  ((borelPair A).shortExact_singularCochainComplexShortComplex R k M).δ_comp n (n + 1)
    (by simp)

/-- Exactness at `Hⁿ_G(Y)`. -/
theorem borelPair_exact_space (n : ℕ) :
    (ShortComplex.mk _ _ (borelRelToAbs_comp_borelRestrict R k M A n)).Exact :=
  (borelPair A).singularCohomology_exact_space R k M n

/-- Exactness at `Hⁿ_G(A)`. -/
theorem borelPair_exact_subspace (n : ℕ) :
    (ShortComplex.mk _ _ (borelRestrict_comp_borelConnecting R k M A n)).Exact :=
  (borelPair A).singularCohomology_exact_subspace R k M n (n + 1) rfl

/-- Exactness at `Hⁿ⁺¹_G(Y, A)`. -/
theorem borelPair_exact_relative (n : ℕ) :
    (ShortComplex.mk _ _ (borelConnecting_comp_borelRelToAbs R k M A n)).Exact :=
  (borelPair A).singularCohomology_exact_relative R k M n (n + 1) rfl

end TopComb
