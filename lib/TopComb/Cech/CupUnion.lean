module

public import TopComb.Cech.CupConnecting
public import TopComb.Cech.TripleExcision

@[expose] public section

/-!
# The product of a class of `(X, S)` with a class of a pair in `X`, relative to `S`

For closed sets `S`, `B ⊆ A` of a paracompact Hausdorff space `X`, a class `u ∈ Ȟ^q(X, S; M₁)` and
a class `x ∈ Ȟᵖ_X(A, B; M₂)` of the pair `(A, B)` in `X`, the product `u ∪ x` lies in
`Ȟⁿ_X(S ∪ A, S ∪ B; M₃)` (`Cech.cupInUnion`): closed excision identifies this group with
`Ȟⁿ_X(A, (S ∩ A) ∪ B; M₃)`, where it is the product `Cech.cupInLeft`. Its
connecting map is that of the product: `δ(u ∪ x) = (−1)^q u ∪ δx` in `Ȟⁿ⁺¹(X, S ∪ A; M₃)`
(`Cech.cohomologyInConnecting_cupInUnion`), and `i^*(u ∪ v) = u ∪ i^*v` for
`i^* : Ȟ(X, B) → Ȟ_X(A, B)` (`Cech.cohomologyToIn_cupInUnion`). These are the compatibilities of
the Thom maps with the sequences of triples (Bredon, *Introduction to Compact Transformation
Groups*, p. 162).

On the nerve of a covering `𝒰`, the subcomplex of the faces meeting `S ∪ A` is the union of those
meeting `S` and those meeting `A`; the product of a cocycle of `C(K, L(S))` with the extension by
zero of a cocycle of `C(L(A), L(B))` restricts to a cocycle of `C(L(S ∪ A), L(S ∪ B))`
(`Smith.tripleCupHomLeftUnion`), with the Leibniz rule and the connecting map formula of the
products of `TopComb.Smith.CupTriple`.
-/

noncomputable section

open Set CategoryTheory Limits HomologicalComplex TauCeti Finsupp AbstractSimplicialComplex

namespace TopComb

universe u v

namespace Smith

open TauCeti.ChainComplex

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L₁ L₂ L₃ L₂' L₃' : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **Products of cochains agreeing on `C(L₂', L₂)`** agree on `C(L₃', L₃)` when every face of
`K` in `L₃'` lies in `L₁` or in `L₂'`. -/
theorem tripleInclusion_cupCochain_congr_right_union (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃')
    (hL' : CupCompatible K L₁ L₂' L₃') {n p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    {α β : (relChainComplex K L₂ R).X q ⟶ M₂}
    (hαβ : (tripleInclusion R hL₂).f q ≫ α = (tripleInclusion R hL₂).f q ≫ β) :
    (tripleInclusion R hL₃).f n ≫ cupCochain L₃ μ n φ α =
      (tripleInclusion R hL₃).f n ≫ cupCochain L₃ μ n φ β := by
  refine tripleCochain_ext hL₃ fun c hc => ?_
  change cochainHom (cupCochain L₃ μ n φ α) (single c 1) =
    cochainHom (cupCochain L₃ μ n φ β) (single c 1)
  rw [cupCochain_single, cupCochain_single, seqCup, seqCup]
  rcases hL' _ c.cell.1.2 hc with h₁ | h₂
  · rw [tupleEval_eq_zero_of_mem φ (image_seqSeg_mem_of_mem c.cell h₁ p), map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply]
  · rw [tupleEval_eq_of_tripleInclusion hL₂ hαβ (image_seqSeg_shift_mem_of_mem c.cell h₂ p q)]

/-- **The Leibniz rule for the product on `C(L₂', L₂)`**, relative to the union. -/
theorem tripleCupLeft_leibniz_union (hL : CupCompatible K L₁ L₂ L₃) (hL₂ : L₂ ≤ L₂')
    (hL₃ : L₃ ≤ L₃') (hL' : CupCompatible K L₁ L₂' L₃') {n p q : ℕ} (h : p + q = n)
    (ψ : (relChainComplex K L₁ R).X p ⟶ M₁) (φ : (tripleChainComplex K R hL₂).X q ⟶ M₂) :
    (tripleChainComplex K R hL₃).d (n + 1) n ≫ tripleCupLeft μ hL₂ hL₃ n ψ φ =
      tripleCupLeft μ hL₂ hL₃ (n + 1) ((relChainComplex K L₁ R).d (p + 1) p ≫ ψ) φ +
        ((-1 : ℤ) ^ p) •
          tripleCupLeft μ hL₂ hL₃ (n + 1) ψ ((tripleChainComplex K R hL₂).d (q + 1) q ≫ φ) := by
  rw [tripleCupLeft, ← Category.assoc, ← (tripleInclusion R hL₃).comm, Category.assoc,
    cupCochain_leibniz μ hL h, Preadditive.comp_add, Preadditive.comp_zsmul,
    tripleInclusion_cupCochain_congr_right_union μ hL₂ hL₃ hL' _
      (tripleInclusion_d_tripleLift hL₂ φ)]
  rfl

/-- **The product on `C(L₂', L₂)` relative to the union, as a pairing of cochain complexes.** -/
def triplePairingLeftUnion (hL : CupCompatible K L₁ L₂ L₃) (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃')
    (hL' : CupCompatible K L₁ L₂' L₃') :
    CochainPairing (relChainComplex K L₁ R) (tripleChainComplex K R hL₂)
      (tripleChainComplex K R hL₃) M₁ M₂ M₃ where
  toFun := tripleCupLeftBilin μ hL hL₂ hL₃
  leibniz _ _ _ h ψ φ := tripleCupLeft_leibniz_union μ hL hL₂ hL₃ hL' h ψ φ

/-- **The product `H^q(K, L₁; M₁) × Hᵖ(C(L₂', L₂); M₂) → Hⁿ(C(L₃', L₃); M₃)`** for every face of
`K` in `L₃` lying in `L₁` or in `L₂` and every face in `L₃'` lying in `L₁` or in `L₂'`. -/
def tripleCupHomLeftUnion (hL : CupCompatible K L₁ L₂ L₃) (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃')
    (hL' : CupCompatible K L₁ L₂' L₃') {p q n : ℕ} (h : p + q = n) :
    relCohomology K L₁ R M₁ p →ₗ[R]
      ((tripleChainComplex K R hL₂).linearYonedaObj R M₂).homology q →ₗ[R]
        ((tripleChainComplex K R hL₃).linearYonedaObj R M₃).homology n :=
  (triplePairingLeftUnion μ hL hL₂ hL₃ hL').homologyPairing p q n h

/-- The coboundary of the product of a cocycle `ψ` with the extension by zero of a cochain
`φ`, for `δφ̃` the pullback of `ζ`, relative to the union. -/
theorem tripleProjection_cupCochain_d_tripleLift_union (hL : CupCompatible K L₁ L₂ L₃)
    (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃') (hL' : CupCompatible K L₁ L₂' L₃') {p q n : ℕ}
    (h : q + p = n) (h' : q + (p + 1) = n + 1) (ψ : (relChainComplex K L₁ R).X q ⟶ M₁)
    (φ : (tripleChainComplex K R hL₂).X p ⟶ M₂)
    (hψ : (relChainComplex K L₁ R).d (q + 1) q ≫ ψ = 0)
    (ζ : (relChainComplex K L₂' R).X (p + 1) ⟶ M₂)
    (hζ : (tripleProjection R hL₂).f (p + 1) ≫ ζ =
      (relChainComplex K L₂ R).d (p + 1) p ≫ tripleLift M₂ hL₂ φ) :
    (tripleProjection R hL₃).f (n + 1) ≫ (((-1 : ℤ) ^ q) • cupCochain L₃' μ (n + 1) ψ ζ) =
      (relChainComplex K L₃ R).d (n + 1) n ≫ cupCochain L₃ μ n ψ (tripleLift M₂ hL₂ φ) := by
  rw [Preadditive.comp_zsmul, tripleProjection_cupCochain_right μ hL' hL₂ hL₃ h', hζ,
    cupCochain_leibniz μ hL h, hψ, cupCochain_zero_left, zero_add]

/-- **The connecting map and the product relative to the union**: `δ(y ∪ x) = (−1)^q y ∪ δx`
for `y ∈ H^q(K, L₁; M₁)` and `x ∈ Hᵖ(C(L₂', L₂); M₂)`. -/
theorem tripleCohomologyConnecting_tripleCupHomLeftUnion (hL : CupCompatible K L₁ L₂ L₃)
    (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃') (hL' : CupCompatible K L₁ L₂' L₃') {p q n : ℕ}
    (h : q + p = n) (h' : q + (p + 1) = n + 1) (y : relCohomology K L₁ R M₁ q)
    (x : ((tripleChainComplex K R hL₂).linearYonedaObj R M₂).homology p) :
    (tripleCohomologyConnecting M₃ hL₃ n).hom (tripleCupHomLeftUnion μ hL hL₂ hL₃ hL' h y x) =
      ((-1 : ℤ) ^ q) • cupHom μ hL' h' y ((tripleCohomologyConnecting M₂ hL₂ p).hom x) := by
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q y
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p x
  obtain ⟨z, hz, hδ⟩ := exists_tripleLift_d hL₂ a
  have hψ : (relChainComplex K L₁ R).d (q + 1) q ≫ (relCochainComplex K L₁ R M₁).iCycles q b = 0 :=
    d_comp_linearYonedaObj_iCycles _ _ b
  rw [hδ, cupHom_homologyπ, tripleCupHomLeftUnion, CochainPairing.homologyPairing_homologyπ,
    ← map_zsmul]
  refine (tripleCochainShortExact (K := K) M₃ hL₃).moduleCat_δ_homologyπ n (n + 1) rfl _
    (cupCochain L₃ μ n ((relCochainComplex K L₁ R M₁).iCycles q b)
      (tripleLift M₂ hL₂ (((tripleChainComplex K R hL₂).linearYonedaObj R M₂).iCycles p a)))
    ?_ _ ?_
  · exact (CochainPairing.iCycles_cycles (triplePairingLeftUnion μ hL hL₂ hL₃ hL') q p n h b
      a).symm
  · change (tripleProjection R hL₃).f (n + 1) ≫ (relCochainComplex K L₃' R M₃).iCycles (n + 1)
      (((-1 : ℤ) ^ q) • (cupPairing μ hL').cycles q (p + 1) (n + 1) h' b z) =
      (relChainComplex K L₃ R).d (n + 1) n ≫ _
    rw [map_zsmul, iCycles_cupPairing_cycles]
    exact tripleProjection_cupCochain_d_tripleLift_union μ hL hL₂ hL₃ hL' h h' _ _ hψ _ hz

/-- The pullback of a product along the identity of `K`, from `C(K, N)` to `C(K, L)` for
`L ≤ N`. -/
theorem relChainComplexMap_id_cupCochain {N : PreAbstractSimplicialComplex ι}
    (hN : CupCompatible K L₁ L₂ N)
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex) (hfid : ∀ v, f v = v)
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L₃ → s.image f ∈ N) {p q n : ℕ} (h : p + q = n)
    (φ : (relChainComplex K L₁ R).X p ⟶ M₁) (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) :
    (relChainComplexMap R f hf).f n ≫ cupCochain N μ n φ ψ = cupCochain L₃ μ n φ ψ := by
  obtain rfl : f = PreAbstractSimplicialComplex.SimplicialMap.id _ := DFunLike.ext _ _ fun v =>
    (hfid v).trans (PreAbstractSimplicialComplex.SimplicialMap.id_apply v).symm
  refine cochain_ext fun c => ?_
  have hK := image_vertexEmbedding_mem c.cell
  have hmono := c.cell.strictMono_vertexEmbedding
  rw [← tupleEval_vertexEmbedding, tupleEval_map _ _ _ _ hK, cupCochain_single, one_smul,
    coe_simplicialMap_id, Function.id_comp]
  exact tupleEval_cupCochain μ hN h φ ψ hmono hK

/-- **The restriction of the product relative to the union** along the identity of `K`, from
`C(N₃', N₃)` to `C(L₃', L₃)` for `L₃' ≤ N₃'`, `L₃ ≤ N₃` and `L₃' ≤ L₂'`, is the product of
`Smith.tripleCupHomLeft`. -/
theorem cohomologyMap_tripleChainMap_tripleCupHomLeftUnion {N₃ N₃' : PreAbstractSimplicialComplex ι}
    (hL : CupCompatible K L₁ L₂ L₃) (hN : CupCompatible K L₁ L₂ N₃) (hL₂ : L₂ ≤ L₂')
    (hL₃ : L₃ ≤ L₃') (hN₃ : N₃ ≤ N₃') (h₃₂ : L₃' ≤ L₂') (hN' : CupCompatible K L₁ L₂' N₃')
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex) (hfid : ∀ v, f v = v)
    (hf₃ : ∀ ⦃s : Finset ι⦄, s ∈ L₃ → s.image f ∈ N₃)
    (hf₃' : ∀ ⦃s : Finset ι⦄, s ∈ L₃' → s.image f ∈ N₃') {p q n : ℕ} (h : p + q = n)
    (y : relCohomology K L₁ R M₁ p)
    (x : ((tripleChainComplex K R hL₂).linearYonedaObj R M₂).homology q) :
    (cohomologyMap (tripleChainMap R hf₃ hf₃' hL₃ hN₃) M₃ n).hom
        (tripleCupHomLeftUnion μ hN hL₂ hN₃ hN' h y x) =
      tripleCupHomLeft μ hL hL₂ hL₃ h₃₂ h y x := by
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p y
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q x
  rw [tripleCupHomLeftUnion, CochainPairing.homologyPairing_homologyπ,
    homologyMap_linearYonedaFunctor_map_homologyπ_apply, tripleCupHomLeft,
    CochainPairing.homologyPairing_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [iCycles_cyclesMap_linearYonedaFunctor_map_apply, CochainPairing.iCycles_cycles,
    CochainPairing.iCycles_cycles]
  set ψ : (relChainComplex K L₁ R).X p ⟶ M₁ := (relCochainComplex K L₁ R M₁).iCycles p b
  set φ : (tripleChainComplex K R hL₂).X q ⟶ M₂ :=
    ((tripleChainComplex K R hL₂).linearYonedaObj R M₂).iCycles q a
  have hc : (tripleChainMap R hf₃ hf₃' hL₃ hN₃).f n ≫ (tripleInclusion R hN₃).f n =
      (tripleInclusion R hL₃).f n ≫ (relChainComplexMap R f hf₃).f n :=
    congrArg (fun g => g.f n) (tripleShortComplexMap R hf₃ hf₃' hL₃ hN₃).comm₁₂
  change (tripleChainMap R hf₃ hf₃' hL₃ hN₃).f n ≫ tripleCupLeft μ hL₂ hN₃ n ψ φ =
    tripleCupLeft μ hL₂ hL₃ n ψ φ
  unfold tripleCupLeft
  rw [← Category.assoc, hc, Category.assoc, relChainComplexMap_id_cupCochain μ hN f hfid hf₃ h]

end Smith

namespace Cech

section Product

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {R : Type v}
  [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {S A B : Set X}
  (hS : IsClosed S) (hA : IsClosed A) (hB : IsClosed B) (hBA : B ⊆ A) {p q n : ℕ}

/-- The set `(S ∩ A) ∪ B`, the trace of `S ∪ B` on `A`. -/
abbrev unionTrace (S A B : Set X) : Set X := (S ∩ A) ∪ B

omit [TopologicalSpace X] [ParacompactSpace X] [T2Space X] in
theorem unionTrace_subset (hBA : B ⊆ A) : unionTrace S A B ⊆ A :=
  union_subset inter_subset_right hBA

omit [TopologicalSpace X] [ParacompactSpace X] [T2Space X] in
theorem unionTrace_subset_union : unionTrace S A B ⊆ S ∪ B :=
  union_subset (inter_subset_left.trans subset_union_left) subset_union_right

variable (S M₃ n) in
/-- **Excision for the product relative to the union**: the restriction
`Ȟⁿ_X(S ∪ A, S ∪ B) → Ȟⁿ_X(A, (S ∩ A) ∪ B)`, a bijection for closed `S`, `A`, `B`. -/
def unionExcision :
    cohomologyIn PUnit.{1} X (union_subset_union_right S hBA) M₃ n ⟶
      cohomologyIn PUnit.{1} X (unionTrace_subset hBA : unionTrace S A B ⊆ A) M₃ n :=
  cohomologyInMap .rel M₃ n continuous_id (punit_equivariant _) (unionTrace_subset hBA)
    (union_subset_union_right S hBA) subset_union_right unionTrace_subset_union

include hS hA hB in
theorem bijective_unionExcision : Function.Bijective (unionExcision M₃ S hBA n).hom :=
  bijective_cohomologyInMap_excision M₃ n hA (hS.union hB) _ _ _ _
    (fun _ hx => hx.elim (fun h => Or.inr (Or.inl h)) Or.inl)
    (fun _ ⟨hxA, hx⟩ => hx.elim (fun h => Or.inl ⟨h, hxA⟩) Or.inr)

variable (M₃ n) in
/-- `Cech.unionExcision` as a linear equivalence. -/
def unionExcisionEquiv :
    cohomologyIn PUnit.{1} X (union_subset_union_right S hBA) M₃ n ≃ₗ[R]
      cohomologyIn PUnit.{1} X (unionTrace_subset hBA : unionTrace S A B ⊆ A) M₃ n :=
  LinearEquiv.ofBijective _ (bijective_unionExcision hS hA hB hBA (M₃ := M₃) (n := n))

/-- **The product of a class of `(X, S)` with a class of a pair `(A, B)` in `X`**:
`Ȟ^q(X, S; M₁) × Ȟᵖ_X(A, B; M₂) → Ȟⁿ_X(S ∪ A, S ∪ B; M₃)` for closed `S`, `B ⊆ A` in a
paracompact Hausdorff space and `q + p = n`, through the excision
`Ȟⁿ_X(S ∪ A, S ∪ B) ≅ Ȟⁿ_X(A, (S ∩ A) ∪ B)` and the product `Cech.cupInLeft`. -/
def cupInUnion (h : q + p = n) :
    cohomology PUnit.{1} X S M₁ q →ₗ[R] cohomologyIn PUnit.{1} X hBA M₂ p →ₗ[R]
      cohomologyIn PUnit.{1} X (union_subset_union_right S hBA) M₃ n :=
  (cupInLeft μ unionTrace_subset_union hBA (unionTrace_subset hBA) subset_rfl h).compr₂
    (unionExcisionEquiv M₃ hS hA hB hBA n).symm.toLinearMap

theorem unionExcision_cupInUnion (h : q + p = n) (u : cohomology PUnit.{1} X S M₁ q)
    (x : cohomologyIn PUnit.{1} X hBA M₂ p) :
    (unionExcision M₃ S hBA n).hom (cupInUnion μ hS hA hB hBA h u x) =
      cupInLeft μ unionTrace_subset_union hBA (unionTrace_subset hBA) subset_rfl h u x :=
  (unionExcisionEquiv M₃ hS hA hB hBA n).apply_symm_apply _

/-- **The map `i^* : Ȟ(X, S ∪ B) → Ȟ_X(S ∪ A, S ∪ B)` and the product relative to the union**:
`i^*(u ∪ v) = u ∪ i^*v` for `u ∈ Ȟ^q(X, S; M₁)` and `v ∈ Ȟᵖ(X, B; M₂)`. -/
theorem cohomologyToIn_cupInUnion (h : q + p = n) (u : cohomology PUnit.{1} X S M₁ q)
    (v : cohomology PUnit.{1} X B M₂ p) :
    (cohomologyToIn PUnit.{1} .rel (union_subset_union_right S hBA) M₃ n).hom
        (cup μ (subset_rfl : S ∪ B ⊆ S ∪ B) h u v) =
      cupInUnion μ hS hA hB hBA h u ((cohomologyToIn PUnit.{1} .rel hBA M₂ p).hom v) := by
  apply (bijective_unionExcision hS hA hB hBA (M₃ := M₃) (n := n)).1
  rw [unionExcision_cupInUnion, ← cohomologyToIn_cup' μ unionTrace_subset_union hBA
    (unionTrace_subset hBA) subset_rfl h u v]
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M₃) (n := n) continuous_id
      (punit_equivariant _) (hBA := unionTrace_subset hBA)
      (hBA' := union_subset_union_right S hBA) (subset_union_right : A ⊆ id ⁻¹' (S ∪ A))
      unionTrace_subset_union)) (cup μ (subset_rfl : S ∪ B ⊆ S ∪ B) h u v)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [unionExcision, ← e, cohomologyMap_cup continuous_id (punit_equivariant _) μ _
    unionTrace_subset_union (subset_rfl : S ⊆ id ⁻¹' S) (subset_rfl : B ⊆ id ⁻¹' B),
    cohomologyMap_id, cohomologyMap_id]
  rfl

/-- **The connecting map and the product relative to the union** (Bredon, *Introduction to
Compact Transformation Groups*, p. 162): for `u ∈ Ȟ^q(X, S; M₁)` and `x ∈ Ȟᵖ_X(A, B; M₂)`,
`δ(u ∪ x) = (−1)^q u ∪ δx` in `Ȟⁿ⁺¹(X, S ∪ A; M₃)`. -/
theorem cohomologyInConnecting_cupInUnion (h : q + p = n) (h' : q + (p + 1) = n + 1)
    (u : cohomology PUnit.{1} X S M₁ q) (x : cohomologyIn PUnit.{1} X hBA M₂ p) :
    (cohomologyInConnecting PUnit.{1} .rel (union_subset_union_right S hBA) M₃ n).hom
        (cupInUnion μ hS hA hB hBA h u x) =
      ((-1 : ℤ) ^ q) • cup μ (subset_rfl : S ∪ A ⊆ S ∪ A) h' u
        ((cohomologyInConnecting PUnit.{1} .rel hBA M₂ p).hom x) := by
  obtain ⟨𝒰, b, a, rfl, rfl⟩ := exists_rep_toCohomology_toCohomologyIn u x
  have key : cupInUnion μ hS hA hB hBA h ((toCohomology .rel S M₁ q 𝒰).hom b)
      ((toCohomologyIn .rel hBA M₂ p 𝒰).hom a) =
      (toCohomologyIn .rel (union_subset_union_right S hBA) M₃ n 𝒰).hom
        (Smith.tripleCupHomLeftUnion μ (𝒰.cupCompatible (subset_rfl : S ∪ B ⊆ S ∪ B))
          (𝒰.subnerve_mono (k := .rel) hBA)
          (𝒰.subnerve_mono (k := .rel) (union_subset_union_right S hBA))
          (𝒰.cupCompatible (subset_rfl : S ∪ A ⊆ S ∪ A)) h b a) := by
    apply (bijective_unionExcision hS hA hB hBA (M₃ := M₃) (n := n)).1
    rw [unionExcision_cupInUnion, cupInLeft_toCohomologyIn, unionExcision,
      toCohomologyIn_cohomologyInMap_apply continuous_id (punit_equivariant _) _ _
        (GCovering.isProjection_id 𝒰)]
    exact congrArg _ (Smith.cohomologyMap_tripleChainMap_tripleCupHomLeftUnion μ _ _ _ _ _ _ _
      _ (fun _ => rfl) _ _ h b a).symm
  rw [key, toCohomologyIn_cohomologyInConnecting_apply, toCohomologyIn_cohomologyInConnecting_apply,
    cup_toCohomology_self, Smith.tripleCohomologyConnecting_tripleCupHomLeftUnion μ _ _ _ _ h h',
    map_zsmul]

end Product

end Cech

end TopComb
