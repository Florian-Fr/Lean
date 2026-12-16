module

public import TopComb.TransformationGroups.OneOrbitType
import Mathlib.Tactic.Group

/-!
# The orbit map of a `G`-space with one orbit type

Results of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Chapter II, Section 5, on a `G`-space `X` all of whose orbits have type `G/H`, for a compact group
`G` and a subgroup `H`, under the hypothesis that every point of `X` has a slice (which Theorem
II.5.4 of the book provides for compact Lie groups acting on completely regular spaces).
`K = N(H) ⧸ H` is `NormalizerQuotient H` and `X^H` is `fixedSubMulAction H X`.

* `exists_localTrivialization_of_isSlice`: `X / G` is covered by open sets `A` with
  `G`-equivariant homeomorphisms `(G ⧸ H) × A ≅ π⁻¹(A)` over `A` (Theorem II.5.8, first part);
* `exists_transition`, `exists_transition_of_isOrbitOfType`: two such homeomorphisms differ by
  right translation by a map `A ∩ B → N(H) ⧸ H` (the transition functions in the proof of
  Theorem II.5.8);
* `fixedSectionEquiv`: `K`-equivariant maps `X^H → Y^H` correspond to the sections of
  `Y^H ×_K X^H → X^H / K`, `f ↦ (K(x) ↦ [f(x), x])`;
* `exists_equivariantMap_equiv_section`: equivariant maps `X → Y` correspond to these sections,
  `f ↦ (K(x) ↦ [f(x), x])` for `x ∈ X^H` (Theorem II.5.13).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Function TauCeti Filter

namespace TopComb

/-- A map into the range of an embedding lifts to a map into its domain. -/
theorem exists_continuous_lift_of_isEmbedding {α β Z : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace Z] {f : α → β} (hf : IsEmbedding f) {u : Z → β}
    (hu : Continuous u) (h : ∀ z, u z ∈ range f) : ∃ v : C(Z, α), ∀ z, f (v z) = u z :=
  ⟨⟨fun z => hf.toHomeomorph.symm ⟨u z, h z⟩,
    hf.toHomeomorph.symm.continuous.comp (hu.subtype_mk _)⟩, fun z =>
      congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨u z, h z⟩)⟩

variable {G : Type*} [Group G] {H : Subgroup G}

/-! ### The embedding `N(H) ⧸ H → G ⧸ H` -/

section Normalizer

/-- The map `N(H) ⧸ H → G ⧸ H`, `n H ↦ n H`. -/
def normalizerQuotientToCoset (k : NormalizerQuotient H) : G ⧸ H :=
  rightTranslate k ((1 : G) : G ⧸ H)

@[simp]
theorem normalizerQuotientToCoset_mk (n : Subgroup.normalizer (H : Set G)) :
    normalizerQuotientToCoset (n : NormalizerQuotient H) = ((n : G) : G ⧸ H) := by
  rw [normalizerQuotientToCoset, rightTranslate_mk, one_mul]

theorem normalizerQuotientToCoset_mk_mul (n : Subgroup.normalizer (H : Set G))
    (k : NormalizerQuotient H) :
    normalizerQuotientToCoset ((n : NormalizerQuotient H) * k) =
      (n : G) • normalizerQuotientToCoset k := by
  induction k using QuotientGroup.induction_on with | H n' =>
  rw [← QuotientGroup.mk_mul, normalizerQuotientToCoset_mk, normalizerQuotientToCoset_mk,
    MulAction.Quotient.smul_coe, smul_eq_mul, Subgroup.coe_mul]

theorem rightTranslate_eq_smul (k : NormalizerQuotient H) (g : G) :
    rightTranslate k (g : G ⧸ H) = g • normalizerQuotientToCoset k := by
  induction k using QuotientGroup.induction_on with | H n =>
  rw [rightTranslate_mk, normalizerQuotientToCoset_mk, MulAction.Quotient.smul_coe, smul_eq_mul]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- For compact `G` and closed `H`, `N(H) ⧸ H → G ⧸ H` is a closed embedding. -/
theorem isClosedEmbedding_normalizerQuotientToCoset (hH : IsClosed (H : Set G)) :
    IsClosedEmbedding (normalizerQuotientToCoset (H := H)) := by
  have : IsClosed (H : Set G) := hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 (isClosed_normalizer hH).isCompact
  refine Continuous.isClosedEmbedding ?_ fun k k' hkk => ?_
  · have : (normalizerQuotientToCoset (H := H)) = fun k => k⁻¹ • ((1 : G) : G ⧸ H) := by
      funext k
      rw [smul_eq_rightTranslate, inv_inv]
      rfl
    rw [this]
    exact continuous_inv.smul continuous_const
  · induction k using QuotientGroup.induction_on with | H n =>
    induction k' using QuotientGroup.induction_on with | H n' =>
    rw [normalizerQuotientToCoset_mk, normalizerQuotientToCoset_mk, QuotientGroup.eq] at hkk
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 hkk)

end Normalizer

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type*} [MulAction G X] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]

/-! ### Slices in a space with one orbit type -/

section Slices

/-- For a closed subgroup `H` of a compact group and a point `x₀` with isotropy group `H`, the map
`G ⧸ H → X`, `g H ↦ g x₀`, is a closed embedding. -/
theorem isClosedEmbedding_cosetSMul (hH : IsClosed (H : Set G)) (x₀ : fixedSubMulAction H X)
    (hst : stabilizer G (x₀ : X) = H) :
    IsClosedEmbedding fun q : G ⧸ H => cosetSMul q x₀ := by
  have : IsClosed (H : Set G) := hH
  refine (continuous_cosetSMul.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
    fun q q' hqq => ?_
  induction q using QuotientGroup.induction_on with | H g =>
  induction q' using QuotientGroup.induction_on with | H g' =>
  change g • (x₀ : X) = g' • (x₀ : X) at hqq
  refine QuotientGroup.eq.2 ?_
  rw [← hst, mem_stabilizer_iff, mul_smul, ← hqq, inv_smul_smul]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [ContinuousSMul G X] in
theorem isOpen_univ_smul_of_isSlice {x₀ : X} {S : Set X} (hS : IsSlice G x₀ S) :
    IsOpen ((univ : Set G) • S) := by
  obtain ⟨_, _, ht⟩ := hS
  have := ht.isOpenEmbedding.isOpen_range
  rwa [TwistedProduct.range_twistedSMul] at this

variable (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)
include hX

/-- A slice at a point of `X^H` lies in `X^H`: the isotropy groups of its points lie in `H` and
are conjugate to `H`. -/
theorem IsSlice.subset_fixedSubMulAction {x₀ : X} (hx₀ : x₀ ∈ fixedSubMulAction H X) {S : Set X}
    (hS : IsSlice G x₀ S) : S ⊆ fixedSubMulAction H X := by
  intro s hs
  have hst := stabilizer_eq_of_mem_fixedSubMulAction hX hx₀
  have hle : ∀ g ∈ stabilizer G s, g ∈ H := fun g hg => by
    rw [← hst]
    exact hS.mem_stabilizer hs (by rw [mem_stabilizer_iff.mp hg]; exact hs)
  obtain ⟨c, hc⟩ := exists_mem_stabilizer_iff hX s
  have hN : c ∈ Subgroup.normalizer (H : Set G) := by
    refine (mem_normalizer_iff_forall_conj_mem (isClosed_of_isOrbitOfType hX x₀)).2
      fun h hh => hle _ ((hc _).2 ?_)
    simpa [mul_assoc] using hh
  intro h hh
  have hN' := Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hN) h
  rw [inv_inv] at hN'
  exact mem_stabilizer_iff.mp ((hc h).2 (hN'.1 hh))

/-- For a slice `S` at a point `x₀ ∈ X^H`, an equivariant map `G(S) → G ⧸ H` sending `S` to the
coset `eH`, obtained from the retraction `G(S) → G(x₀)` of Theorem II.4.2 and `G(x₀) ≅ G ⧸ H`. -/
theorem IsSlice.exists_cosetRetraction {x₀ : X} (hx₀ : x₀ ∈ fixedSubMulAction H X) {S : Set X}
    (hS : IsSlice G x₀ S) :
    ∃ κ : C(saturation G S, G ⧸ H), (∀ (g : G) (y : saturation G S), κ (g • y) = g • κ y) ∧
      ∀ y : saturation G S, (y : X) ∈ S → κ y = ((1 : G) : G ⧸ H) := by
  obtain ⟨f, hf, -, hfS⟩ := hS.exists_retraction
  have hι := isClosedEmbedding_cosetSMul (isClosed_of_isOrbitOfType hX x₀) ⟨x₀, hx₀⟩
    (stabilizer_eq_of_mem_fixedSubMulAction hX hx₀)
  obtain ⟨κ, hκ⟩ := exists_continuous_lift_of_isEmbedding hι.isEmbedding
    (continuous_subtype_val.comp f.continuous) fun y => by
      obtain ⟨g, hg⟩ := (f y).2
      exact ⟨g, hg⟩
  refine ⟨κ, fun g y => hι.injective ?_, fun y hy => hι.injective ?_⟩
  · rw [hκ, cosetSMul_smul, hκ, comp_apply, comp_apply, hf]
    rfl
  · rw [hκ, comp_apply, (hfS y).2 hy, cosetSMul_mk, one_smul]

/-- For a slice `S` at a point `x₀ ∈ X^H`, the orbit map restricted to `S` is an open embedding
`S → X / G` (from Proposition II.4.7, since `G_{x₀} = H` acts trivially on `S`). -/
theorem IsSlice.isOpenEmbedding_orbitRel_mk {x₀ : X} (hx₀ : x₀ ∈ fixedSubMulAction H X)
    {S : Set X} (hS : IsSlice G x₀ S) :
    IsOpenEmbedding fun s : S => Quotient.mk (orbitRel G X) (s : X) := by
  have hst := stabilizer_eq_of_mem_fixedSubMulAction hX hx₀
  have hSfix := hS.subset_fixedSubMulAction hX hx₀
  set T := subMulActionOfSMulSubset (stabilizer G x₀) S hS.2.1.subset
  have h1 := (IsSlice.isOpenEmbedding_orbitQuotientMap T hS).1
  have h2 : IsOpenEmbedding (Quotient.mk (orbitRel (stabilizer G x₀) T)) := by
    refine .of_continuous_injective_isOpenMap continuous_quotient_mk' (fun t t' htt => ?_)
      (isOpenMap_quotient_mk'_mul (Γ := stabilizer G x₀) (T := T))
    obtain ⟨g, hg⟩ := Quotient.exact htt.symm
    have hgH : (g : G) ∈ H := hst ▸ g.2
    rw [← hg]
    exact Subtype.ext (hSfix t.2 _ hgH).symm
  exact h1.comp h2

/-! ### Theorem II.5.8, first part: local products -/

/-- If all orbits of `X` have type `G/H` and every point has a slice, then `X / G` is covered by
open sets `A` with `G`-equivariant homeomorphisms `φ : (G ⧸ H) × A ≅ π⁻¹(A)` over `A` (Bredon,
*Introduction to Compact Transformation Groups*, Theorem II.5.8, first part (p. 88), from tubes:
a slice `S` at a point of `X^H` is fixed by `H` and `φ(g H, π(s)) = g s` for `s ∈ S`). -/
theorem exists_localTrivialization_of_isSlice (hslice : ∀ x : X, ∃ S : Set X, IsSlice G x S)
    (q : orbitRel.Quotient G X) :
    ∃ (A : Set (orbitRel.Quotient G X))
      (φ : (G ⧸ H) × A ≃ₜ ↥(Quotient.mk (orbitRel G X) ⁻¹' A)),
      IsOpen A ∧ q ∈ A ∧ (∀ p, Quotient.mk (orbitRel G X) (φ p : X) = p.2) ∧
        ∀ (g : G) (p : (G ⧸ H) × A), (φ (g • p.1, p.2) : X) = g • (φ p : X) := by
  induction q using Quotient.inductionOn with | h x =>
  obtain ⟨g₀, hg₀⟩ := exists_smul_mem_fixedSubMulAction hX x
  obtain ⟨S, hS⟩ := hslice (g₀ • x)
  have hSfix := hS.subset_fixedSubMulAction hX hg₀
  have hι := hS.isOpenEmbedding_orbitRel_mk hX hg₀
  obtain ⟨κ, hκ, hκS⟩ := hS.exists_cosetRetraction hX hg₀
  set ι : S → orbitRel.Quotient G X := fun s => Quotient.mk (orbitRel G X) (s : X)
  set σ := hι.isEmbedding.toHomeomorph
  have hπ : ∀ (g : G) (y : X), Quotient.mk (orbitRel G X) (g • y) = Quotient.mk _ y :=
    fun g y => Quotient.sound ⟨g, rfl⟩
  have hπc : ∀ (q : G ⧸ H) (s : fixedSubMulAction H X),
      Quotient.mk (orbitRel G X) (cosetSMul q s) = Quotient.mk _ (s : X) := fun q s => by
    induction q using QuotientGroup.induction_on with | H g => exact hπ g s
  have hισ : ∀ a : range ι, ι (σ.symm a) = a := fun a =>
    congrArg Subtype.val (σ.apply_symm_apply a)
  have hpre : ∀ y : X, Quotient.mk (orbitRel G X) y ∈ range ι ↔ y ∈ (univ : Set G) • S := by
    intro y
    rw [mem_univ_smul_iff]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨g, hg⟩ := Quotient.exact hs
      refine ⟨g⁻¹, ?_⟩
      rw [inv_inv, show g • y = s from hg]
      exact s.2
    · rintro ⟨g, hg⟩
      exact ⟨⟨_, hg⟩, hπ _ y⟩
  let sec : range ι → fixedSubMulAction H X := fun a => ⟨σ.symm a, hSfix (σ.symm a).2⟩
  have hsec : Continuous sec := (continuous_subtype_val.comp σ.symm.continuous).subtype_mk _
  have hmem : ∀ p : (G ⧸ H) × range ι,
      cosetSMul p.1 (sec p.2) ∈ Quotient.mk (orbitRel G X) ⁻¹' range ι := fun p => by
    rw [mem_preimage, hπc]
    exact ⟨σ.symm p.2, rfl⟩
  let φ : (G ⧸ H) × range ι ≃ₜ ↥(Quotient.mk (orbitRel G X) ⁻¹' range ι) :=
    { toFun := fun p => ⟨cosetSMul p.1 (sec p.2), hmem p⟩
      invFun := fun y => (κ ⟨y, (hpre y).1 y.2⟩, ⟨Quotient.mk _ (y : X), y.2⟩)
      left_inv := fun p => by
        obtain ⟨q, a⟩ := p
        induction q using QuotientGroup.induction_on with | H g =>
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change κ (g • (⟨_, subset_saturation S (σ.symm a).2⟩ : saturation G S)) = _
          rw [hκ, hκS _ (σ.symm a).2, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
        · change Quotient.mk (orbitRel G X) (cosetSMul (g : G ⧸ H) (sec a)) = _
          rw [hπc]
          exact hισ a
      right_inv := fun y => by
        obtain ⟨g, hg⟩ := mem_univ_smul_iff.mp ((hpre y).1 y.2)
        have hy : (⟨y, (hpre y).1 y.2⟩ : saturation G S) =
            g • (⟨g⁻¹ • (y : X), subset_saturation S hg⟩ : saturation G S) :=
          Subtype.ext (smul_inv_smul g (y : X)).symm
        have hs : σ.symm ⟨Quotient.mk _ (y : X), y.2⟩ = ⟨g⁻¹ • (y : X), hg⟩ := by
          rw [Homeomorph.symm_apply_eq]
          exact Subtype.ext (hπ _ _).symm
        have hs' : sec ⟨Quotient.mk _ (y : X), y.2⟩ = ⟨g⁻¹ • (y : X), hSfix hg⟩ := by
          apply Subtype.ext
          change ((σ.symm ⟨Quotient.mk _ (y : X), y.2⟩ : S) : X) = _
          rw [hs]
        refine Subtype.ext ?_
        change cosetSMul (κ ⟨y, (hpre y).1 y.2⟩) (sec ⟨Quotient.mk _ (y : X), y.2⟩) = (y : X)
        rw [hy, hκ, hκS _ hg, hs', MulAction.Quotient.smul_coe, smul_eq_mul, mul_one,
          cosetSMul_mk, smul_inv_smul]
      continuous_toFun := (continuous_cosetSMul.comp
        (continuous_fst.prodMk (hsec.comp continuous_snd))).subtype_mk hmem
      continuous_invFun := (κ.continuous.comp (continuous_subtype_val.subtype_mk _)).prodMk
        ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _) }
  refine ⟨range ι, φ, hι.isOpen_range, ⟨⟨g₀ • x, hS.1⟩, hπ g₀ x⟩, fun p => ?_, fun g p => ?_⟩
  · change Quotient.mk (orbitRel G X) (cosetSMul p.1 (sec p.2)) = _
    rw [hπc]
    exact hισ p.2
  · exact cosetSMul_smul g p.1 (sec p.2)

omit [T2Space X] [ContinuousSMul G X] hX in
/-- Two `G`-equivariant local product structures `φ_A : (G ⧸ H) × A ≅ π⁻¹(A)` and
`φ_B : (G ⧸ H) × B ≅ π⁻¹(B)` over `A` and `B` differ by right translation by a map
`θ : A ∩ B → N(H) ⧸ H`: `φ_A(g H, b) = φ_B(g H θ(b), b)` (the transition functions in the proof of
Theorem II.5.8 of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem exists_transition (hH : IsClosed (H : Set G)) {A B : Set (orbitRel.Quotient G X)}
    (φA : (G ⧸ H) × A ≃ₜ ↥(Quotient.mk (orbitRel G X) ⁻¹' A))
    (φB : (G ⧸ H) × B ≃ₜ ↥(Quotient.mk (orbitRel G X) ⁻¹' B))
    (hA : ∀ p, Quotient.mk (orbitRel G X) (φA p : X) = p.2)
    (hAG : ∀ (g : G) (p : (G ⧸ H) × A), (φA (g • p.1, p.2) : X) = g • (φA p : X))
    (hB : ∀ p, Quotient.mk (orbitRel G X) (φB p : X) = p.2)
    (hBG : ∀ (g : G) (p : (G ⧸ H) × B), (φB (g • p.1, p.2) : X) = g • (φB p : X)) :
    ∃ θ : C(↥(A ∩ B), NormalizerQuotient H), ∀ (q : G ⧸ H) (b : ↥(A ∩ B)),
      (φA (q, ⟨b, b.2.1⟩) : X) = φB (rightTranslate (θ b) q, ⟨b, b.2.2⟩) := by
  let w : ↥(A ∩ B) → ↥(Quotient.mk (orbitRel G X) ⁻¹' B) := fun b =>
    ⟨φA (((1 : G) : G ⧸ H), ⟨b, b.2.1⟩), by rw [mem_preimage, hA]; exact b.2.2⟩
  have hw : Continuous w := ((continuous_subtype_val.comp φA.continuous).comp
    (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))).subtype_mk _
  let ζ : ↥(A ∩ B) → G ⧸ H := fun b => (φB.symm (w b)).1
  have hζ : Continuous ζ := continuous_fst.comp (φB.symm.continuous.comp hw)
  have hsymm : ∀ b, φB.symm (w b) = (ζ b, ⟨b, b.2.2⟩) := fun b => by
    refine Prod.ext rfl (Subtype.ext ?_)
    have h1 := hB (φB.symm (w b))
    rw [φB.apply_symm_apply] at h1
    rw [← h1]
    exact hA _
  have hBw : ∀ b, φB (ζ b, ⟨b, b.2.2⟩) = w b := fun b => by
    rw [← hsymm, φB.apply_symm_apply]
  have hAζ : ∀ (g : G) (b : ↥(A ∩ B)),
      (φA ((g : G ⧸ H), ⟨b, b.2.1⟩) : X) = φB (g • ζ b, ⟨b, b.2.2⟩) := fun g b => by
    have h1 : ((g : G) : G ⧸ H) = g • ((1 : G) : G ⧸ H) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    rw [h1, hAG g (_, ⟨b, b.2.1⟩), hBG g (_, ⟨b, b.2.2⟩), hBw]
  have hrange : ∀ b, ζ b ∈ range (normalizerQuotientToCoset (H := H)) := fun b => by
    obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective (ζ b)
    have hN : c⁻¹ ∈ Subgroup.normalizer (H : Set G) := by
      refine (mem_normalizer_iff_forall_conj_mem hH).2 fun h hh => ?_
      have h1 : ((h : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := QuotientGroup.eq.2 (by simpa using hh)
      have h2 := hAζ h b
      rw [h1, hAζ 1 b, one_smul] at h2
      have h3 := congrArg Prod.fst (φB.injective (Subtype.ext h2))
      simp only at h3
      rw [← hc, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at h3
      simpa [mul_assoc] using h3
    exact ⟨(⟨c, by simpa using Subgroup.inv_mem _ hN⟩ : Subgroup.normalizer (H : Set G)),
      by rw [normalizerQuotientToCoset_mk, ← hc]⟩
  obtain ⟨θ, hθ⟩ := exists_continuous_lift_of_isEmbedding
    (isClosedEmbedding_normalizerQuotientToCoset hH).isEmbedding hζ hrange
  refine ⟨θ, fun q b => ?_⟩
  induction q using QuotientGroup.induction_on with | H g =>
  rw [hAζ, rightTranslate_eq_smul, hθ]

/-- The transition functions of Theorem II.5.8 when all orbits have type `G/H`
(`exists_transition`, with `H` closed when `X` is nonempty). -/
theorem exists_transition_of_isOrbitOfType {A B : Set (orbitRel.Quotient G X)}
    (φA : (G ⧸ H) × A ≃ₜ ↥(Quotient.mk (orbitRel G X) ⁻¹' A))
    (φB : (G ⧸ H) × B ≃ₜ ↥(Quotient.mk (orbitRel G X) ⁻¹' B))
    (hA : ∀ p, Quotient.mk (orbitRel G X) (φA p : X) = p.2)
    (hAG : ∀ (g : G) (p : (G ⧸ H) × A), (φA (g • p.1, p.2) : X) = g • (φA p : X))
    (hB : ∀ p, Quotient.mk (orbitRel G X) (φB p : X) = p.2)
    (hBG : ∀ (g : G) (p : (G ⧸ H) × B), (φB (g • p.1, p.2) : X) = g • (φB p : X)) :
    ∃ θ : C(↥(A ∩ B), NormalizerQuotient H), ∀ (q : G ⧸ H) (b : ↥(A ∩ B)),
      (φA (q, ⟨b, b.2.1⟩) : X) = φB (rightTranslate (θ b) q, ⟨b, b.2.2⟩) := by
  by_cases hne : Nonempty X
  · exact exists_transition (isClosed_of_isOrbitOfType hX hne.some) φA φB hA hAG hB hBG
  · refine ⟨ContinuousMap.const _ 1, fun q b => ?_⟩
    obtain ⟨x, -⟩ := Quotient.exists_rep (b : orbitRel.Quotient G X)
    exact (hne ⟨x⟩).elim

end Slices

/-! ### Theorem II.5.13: equivariant maps and sections -/

section Sections

variable (Y : Type*) [MulAction G Y] [TopologicalSpace Y]

/-- The projection `Y^H ×_K X^H → X^H / K`, `[y, x] ↦ K(x)`. -/
def balancedFixedProj :
    BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X) →
      orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X) :=
  Quotient.lift (fun p => Quotient.mk _ p.2) fun p p' hp => by
    obtain ⟨k, hk⟩ := hp
    exact Quotient.sound ⟨k, congrArg Prod.snd hk⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
  [T2Space X] [ContinuousSMul G X] [TopologicalSpace Y] in
@[simp]
theorem balancedFixedProj_mk (y : fixedSubMulAction H Y) (x : fixedSubMulAction H X) :
    balancedFixedProj Y (BalancedProduct.mk _ y x) = Quotient.mk _ x :=
  rfl

variable {Y}

/-- `K = N(H) ⧸ H` acts freely on `X^H` when all orbits have type `G/H`. -/
theorem eq_one_of_smul_eq (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)
    {k : NormalizerQuotient H} {x : fixedSubMulAction H X} (h : k • x = x) : k = 1 := by
  induction k using QuotientGroup.induction_on with | H n =>
  have hn : (n : G) ∈ stabilizer G (x : X) := congrArg Subtype.val h
  rw [stabilizer_eq_of_mem_fixedSubMulAction hX x.2] at hn
  exact (QuotientGroup.eq_one_iff n).2 hn

omit [TopologicalSpace Y] in
theorem eq_of_balancedProduct_mk_eq
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) {y y' : fixedSubMulAction H Y}
    {x : fixedSubMulAction H X}
    (h : BalancedProduct.mk (NormalizerQuotient H) y x = BalancedProduct.mk _ y' x) : y = y' := by
  obtain ⟨k, hky, hkx⟩ := BalancedProduct.mk_eq_mk_iff.mp h
  rw [eq_one_of_smul_eq hX hkx, one_smul] at hky
  exact hky.symm

/-- The section `K(x) ↦ [f(x), x]` of `Y^H ×_K X^H → X^H / K` defined by a `K`-equivariant map
`f : X^H → Y^H`. -/
def sectionOfFixedMap (f : C(fixedSubMulAction H X, fixedSubMulAction H Y))
    (hf : ∀ (k : NormalizerQuotient H) x, f (k • x) = k • f x) :
    C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
      BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X)) where
  toFun := Quotient.lift (fun x => BalancedProduct.mk _ (f x) x) fun x x' hx => by
    obtain ⟨k, hk⟩ := hx
    change k • x' = x at hk
    rw [← hk, hf]
    exact BalancedProduct.mk_eq_mk_iff.mpr ⟨k, rfl, rfl⟩
  continuous_toFun :=
    (continuous_quotient_mk'.comp (f.continuous.prodMk continuous_id)).quotient_lift _

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space X]
  [ContinuousSMul G X] in
@[simp]
theorem sectionOfFixedMap_mk (f : C(fixedSubMulAction H X, fixedSubMulAction H Y))
    (hf : ∀ (k : NormalizerQuotient H) x, f (k • x) = k • f x) (x : fixedSubMulAction H X) :
    sectionOfFixedMap f hf (Quotient.mk _ x) = BalancedProduct.mk _ (f x) x :=
  rfl

variable [ContinuousSMul G Y]
  (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (hslice : ∀ x : X, ∃ S : Set X, IsSlice G x S)
include hX hslice

/-- Every section of `Y^H ×_K X^H → X^H / K` has the form `K(x) ↦ [f(x), x]` for a
`K`-equivariant map `f : X^H → Y^H`, when every point of `X` has a slice. Continuity of `f` near
`x₀` comes from the slice at `x₀`: on `X^H ∩ G(S)` the coset of the retraction `G(S) → G ⧸ H`
gives a continuous `K`-equivariant map `κ` to `K`, and `f(x) = κ(x) λ(s(K(x)))` with
`λ[y, x] = κ(x)⁻¹ y`. -/
theorem exists_fixedMap_of_section
    (s : C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
      BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X)))
    (hs : ∀ q, balancedFixedProj Y (s q) = q) :
    ∃ f : C(fixedSubMulAction H X, fixedSubMulAction H Y),
      (∀ (k : NormalizerQuotient H) x, f (k • x) = k • f x) ∧
        ∀ x, s (Quotient.mk _ x) = BalancedProduct.mk _ (f x) x := by
  classical
  have hex : ∀ x : fixedSubMulAction H X, ∃ y : fixedSubMulAction H Y,
      s (Quotient.mk _ x) = BalancedProduct.mk _ y x := by
    intro x
    obtain ⟨⟨y', x'⟩, hp⟩ := Quotient.exists_rep (s (Quotient.mk _ x))
    have h1 : (Quotient.mk _ x' : orbitRel.Quotient (NormalizerQuotient H)
        (fixedSubMulAction H X)) = Quotient.mk _ x := by
      rw [← hs (Quotient.mk _ x), ← hp]
      rfl
    obtain ⟨k, hk⟩ := Quotient.exact h1
    refine ⟨k⁻¹ • y', ?_⟩
    rw [← hp]
    exact BalancedProduct.mk_eq_mk_iff.mpr ⟨k, smul_inv_smul k y', hk⟩
  choose F hF using hex
  have hFeq : ∀ (k : NormalizerQuotient H) x, F (k • x) = k • F x := fun k x => by
    apply eq_of_balancedProduct_mk_eq hX (x := k • x)
    rw [← hF, show (Quotient.mk _ (k • x) : orbitRel.Quotient (NormalizerQuotient H)
      (fixedSubMulAction H X)) = Quotient.mk _ x from Quotient.sound ⟨k, rfl⟩, hF]
    exact BalancedProduct.mk_eq_mk_iff.mpr ⟨k⁻¹, inv_smul_smul k _, inv_smul_smul k _⟩
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun x₀ => ?_⟩, hFeq, hF⟩
  have hH := isClosed_of_isOrbitOfType hX (x₀ : X)
  obtain ⟨S, hS⟩ := hslice (x₀ : X)
  have hSfix := hS.subset_fixedSubMulAction hX x₀.2
  obtain ⟨κ, hκ, hκS⟩ := hS.exists_cosetRetraction hX x₀.2
  set U : Set (fixedSubMulAction H X) := {x | (x : X) ∈ (univ : Set G) • S} with hUdef
  have hU : IsOpen U := (isOpen_univ_smul_of_isSlice hS).preimage continuous_subtype_val
  have hx₀U : x₀ ∈ U := subset_saturation S hS.1
  have hUk : ∀ (k : NormalizerQuotient H) x, k • x ∈ U ↔ x ∈ U := by
    intro k x
    induction k using QuotientGroup.induction_on with | H n =>
    change (n : G) • (x : X) ∈ saturation G S ↔ (x : X) ∈ saturation G S
    refine ⟨fun h => ?_, fun h => (saturation G S).smul_mem _ h⟩
    simpa using (saturation G S).smul_mem (n : G)⁻¹ h
  -- The map `U → G ⧸ H` given by the retraction, and its lift to `K`.
  let ιU : U → saturation G S := fun x => ⟨(x.1 : X), x.2⟩
  have hιU : Continuous ιU :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.2
  have hrange : ∀ x : U, κ (ιU x) ∈ range (normalizerQuotientToCoset (H := H)) := by
    rintro ⟨x, hx⟩
    obtain ⟨g, hg⟩ := mem_univ_smul_iff.mp hx
    have hgN : g ∈ Subgroup.normalizer (H : Set G) :=
      mem_normalizer_of_smul_mem hX (hSfix hg) (by rw [smul_inv_smul]; exact x.2)
    have h1 : ιU ⟨x, hx⟩ = g • (⟨g⁻¹ • (x : X), subset_saturation S hg⟩ : saturation G S) :=
      Subtype.ext (smul_inv_smul g _).symm
    refine ⟨((⟨g, hgN⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H), ?_⟩
    rw [h1, hκ, hκS _ hg, normalizerQuotientToCoset_mk, MulAction.Quotient.smul_coe, smul_eq_mul,
      mul_one]
  obtain ⟨κK, hκK⟩ := exists_continuous_lift_of_isEmbedding
    (isClosedEmbedding_normalizerQuotientToCoset hH).isEmbedding (κ.continuous.comp hιU) hrange
  let κ' : fixedSubMulAction H X → NormalizerQuotient H := fun x =>
    if hx : x ∈ U then κK ⟨x, hx⟩ else 1
  have hκ'U : ∀ x (hx : x ∈ U), κ' x = κK ⟨x, hx⟩ := fun x hx =>
    dite_eq_left_of_eq_true (eq_true hx)
  have hκ'eq : ∀ (k : NormalizerQuotient H) x, x ∈ U → κ' (k • x) = k * κ' x := by
    intro k x hx
    induction k using QuotientGroup.induction_on with | H n =>
    rw [hκ'U ((n : NormalizerQuotient H) • x) ((hUk (n : NormalizerQuotient H) x).2 hx),
      hκ'U x hx]
    apply (isClosedEmbedding_normalizerQuotientToCoset hH).injective
    rw [normalizerQuotientToCoset_mk_mul, hκK, hκK, comp_apply, comp_apply, ← hκ]
    rfl
  have hκ'at : ContinuousAt κ' x₀ := by
    have : ContinuousOn κ' U := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert κK.continuous using 1
      funext x
      exact hκ'U x x.2
    exact this.continuousAt (hU.mem_nhds hx₀U)
  -- The map `λ[y, x] = κ(x)⁻¹ y` near the fibre over `K(x₀)`.
  let Λ : BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y)
      (fixedSubMulAction H X) → fixedSubMulAction H Y :=
    Quotient.lift (fun p => if p.2 ∈ U then (κ' p.2)⁻¹ • p.1 else F x₀) fun p p' hp => by
      obtain ⟨k, rfl⟩ := hp
      change (if k • p'.2 ∈ U then (κ' (k • p'.2))⁻¹ • k • p'.1 else F x₀) =
        if p'.2 ∈ U then (κ' p'.2)⁻¹ • p'.1 else F x₀
      by_cases h : p'.2 ∈ U
      · rw [ite_eq_left ((hUk k _).2 h), ite_eq_left h, hκ'eq k _ h, mul_inv_rev, mul_smul,
          inv_smul_smul]
      · rw [ite_eq_right (mt (hUk k _).1 h), ite_eq_right h]
  have hΛ : ContinuousAt Λ (s (Quotient.mk _ x₀)) := by
    rw [hF x₀]
    refine (isOpenQuotientMap_balancedProduct_mk (G := NormalizerQuotient H)
      (X := fixedSubMulAction H Y) (Y := fixedSubMulAction H X)).continuousAt_comp_iff.1 ?_
    have h1 : ContinuousAt (fun p : fixedSubMulAction H Y × fixedSubMulAction H X => κ' p.2)
        (F x₀, x₀) := ContinuousAt.comp (g := κ') (f := Prod.snd) (x := (F x₀, x₀)) hκ'at
          continuousAt_snd
    have hc : ContinuousAt (fun p : fixedSubMulAction H Y × fixedSubMulAction H X =>
        (κ' p.2)⁻¹ • p.1) (F x₀, x₀) := h1.inv.smul continuousAt_fst
    refine hc.congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hU.mem_nhds hx₀U)] with p hp
    exact (ite_eq_left hp).symm
  have hev : (fun x => κ' x • Λ (s (Quotient.mk _ x))) =ᶠ[𝓝 x₀] F := by
    filter_upwards [hU.mem_nhds hx₀U] with x hx
    rw [hF x]
    change κ' x • (if x ∈ U then (κ' x)⁻¹ • F x else F x₀) = F x
    rw [ite_eq_left hx, smul_inv_smul]
  exact (hκ'at.smul (ContinuousAt.comp (g := Λ) hΛ
    (s.continuous.comp continuous_quotient_mk').continuousAt)).congr hev

/-- `K`-equivariant maps `f : X^H → Y^H` correspond to the sections of
`Y^H ×_K X^H → X^H / K` through `f ↦ (K(x) ↦ [f(x), x])`, when every point of `X` has a slice. -/
def fixedSectionEquiv :
    {f : C(fixedSubMulAction H X, fixedSubMulAction H Y) //
      ∀ (k : NormalizerQuotient H) x, f (k • x) = k • f x} ≃
    {s : C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
      BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X)) //
      ∀ q, balancedFixedProj Y (s q) = q} where
  toFun f := ⟨sectionOfFixedMap f.1 f.2, fun q => Quotient.inductionOn q fun _ => rfl⟩
  invFun s := ⟨(exists_fixedMap_of_section hX hslice s.1 s.2).choose,
    (exists_fixedMap_of_section hX hslice s.1 s.2).choose_spec.1⟩
  left_inv f := by
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    have h := (exists_fixedMap_of_section hX hslice (sectionOfFixedMap f.1 f.2)
      fun q => Quotient.inductionOn q fun _ => rfl).choose_spec.2 x
    exact eq_of_balancedProduct_mk_eq hX (h.symm.trans (sectionOfFixedMap_mk f.1 f.2 x))
  right_inv s := Subtype.ext (ContinuousMap.ext fun q => Quotient.inductionOn q fun x =>
    ((exists_fixedMap_of_section hX hslice s.1 s.2).choose_spec.2 x).symm)

theorem fixedSectionEquiv_apply_mk
    (f : {f : C(fixedSubMulAction H X, fixedSubMulAction H Y) //
      ∀ (k : NormalizerQuotient H) x, f (k • x) = k • f x}) (x : fixedSubMulAction H X) :
    (fixedSectionEquiv hX hslice f).1 (Quotient.mk _ x) = BalancedProduct.mk _ (f.1 x) x :=
  rfl

variable (Y) in
/-- If all orbits of `X` have type `G/H` and every point of `X` has a slice, then for every
`G`-space `Y` the equivariant maps `f : X → Y` correspond to the sections `f̄` of
`Y^H ×_K X^H → X^H / K`, characterized by `f̄(K(x)) = [f(x), x]` for `x ∈ X^H` (Bredon,
*Introduction to Compact Transformation Groups*, Theorem II.5.13 (p. 90), with the orbit space
`X / G` read as `X^H / K`, Corollary II.5.10). -/
theorem exists_equivariantMap_equiv_section :
    ∃ e : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x} ≃
      {s : C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
        BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X)) //
        ∀ q, balancedFixedProj Y (s q) = q},
      ∀ f (x : fixedSubMulAction H X) (y : fixedSubMulAction H Y), (y : Y) = f.1 x →
        (e f).1 (Quotient.mk _ x) = BalancedProduct.mk _ y x := by
  refine ⟨(fixedRestrictEquiv hX Y).trans (fixedSectionEquiv hX hslice), fun f x y hy => ?_⟩
  change BalancedProduct.mk _ ((fixedRestrictEquiv hX Y f).1 x) x = _
  congr 1
  exact Subtype.ext hy.symm

end Sections

end TopComb
