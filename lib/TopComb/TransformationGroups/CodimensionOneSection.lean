module

public import TopComb.TransformationGroups.CodimensionOne
public import TopComb.TransformationGroups.OneOrbitType
public import TopComb.TransformationGroups.PathLifting

/-!
# Cross sections of orbit spaces of codimension one

Cross sections used in Section IV.8 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), pp. 205–206, for a compact Lie group `G`.

## Main results

* `TopComb.exists_section_stabilizer_eq`: if all orbits of `X` have type `G/H` and `X/G` is
  homeomorphic to an interval of `ℝ`, then the orbit map has a cross section `σ` with
  `G_{σ(q)} = H` for all `q`, through any given point of `X^H` (Lemma II.6.1 for the action of
  `N(H)` on `X^H`, with Corollary II.5.10);
* `TopComb.isHomeomorph_cosetSection`: such a section gives an equivalence `G/H × X/G ≅ X`,
  `(g H, q) ↦ g σ(q)`, with `G` acting trivially on `X/G`;
* `TopComb.exists_ray`: in codimension one, near a nonprincipal orbit `G(x)` the orbit map has a
  cross section over a half-line `[0, ∞)`, a ray in a linear slice, starting at a point of `G(x)`
  and with isotropy group exactly a given principal isotropy group `H` off its starting point.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function
open scoped NNReal

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-! ### Sections with prescribed isotropy -/

/-- **Cross sections with isotropy `H`** (Bredon, *Introduction to Compact Transformation Groups*,
Lemma II.6.1 and Corollary II.5.10, p. 90 and p. 89). Let a compact Lie group `G` act on a
completely regular Hausdorff space `X` all of whose orbits have type `G/H`, and let `X/G` be
homeomorphic to an interval `J ⊆ ℝ`. Then for every `x₀ ∈ X` with `G_{x₀} = H` there is a cross
section `σ` of the orbit map with `σ(G(x₀)) = x₀` and `G_{σ(q)} = H` for all `q`. -/
theorem exists_section_stabilizer_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [CompletelyRegularSpace X] {H : Subgroup G} (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)
    {J : Set ℝ} (hJ : J.OrdConnected) (e : orbitRel.Quotient G X ≃ₜ J) {x₀ : X}
    (hx₀ : stabilizer G x₀ = H) :
    ∃ σ : C(orbitRel.Quotient G X, X), (∀ q, Quotient.mk (orbitRel G X) (σ q) = q) ∧
      (∀ q, stabilizer G (σ q) = H) ∧ σ (Quotient.mk _ x₀) = x₀ := by
  have := hG.isTopologicalGroup
  have hHc : IsClosed (H : Set G) := hx₀ ▸ isClosed_stabilizer_of_continuousSMul x₀
  set N := Subgroup.normalizer (H : Set G)
  have hN := isFiniteDimRealLieGroup_subgroup_of_isClosed hG N (isClosed_normalizer hHc)
  have : CompactSpace N := isCompact_iff_compactSpace.1 (isClosed_normalizer hHc).isCompact
  set F := fixedOrbitQuotientHomeomorph hX
  obtain ⟨σ', hσ'⟩ := exists_section_of_homeomorph hN hJ (F.trans e)
  have hx₀F : x₀ ∈ fixedSubMulAction H X := fun h hh => by
    rw [← hx₀] at hh
    exact hh
  have hsec : ∀ q, Quotient.mk (orbitRel G X) (σ' (F.symm q) : X) = q := fun q => by
    rw [← fixedOrbitQuotientHomeomorph_mk hX, hσ', Homeomorph.apply_symm_apply]
  -- translate `σ'` by an element of `N(H)` to pass through `x₀`
  set y := (σ' (F.symm (Quotient.mk _ x₀)) : X)
  obtain ⟨g, hg⟩ : ∃ g : G, g • y = x₀ := by
    obtain ⟨g, hg⟩ := Quotient.exact (hsec (Quotient.mk _ x₀)).symm
    exact ⟨g, hg⟩
  have hgN : g ∈ N := mem_normalizer_of_smul_mem hX (σ' _).2 (hg ▸ hx₀F)
  refine ⟨⟨fun q => g • (σ' (F.symm q) : X),
    (continuous_const.smul (continuous_subtype_val.comp (σ'.continuous.comp F.symm.continuous)))⟩,
    fun q => ?_, fun q => ?_, hg⟩
  · change Quotient.mk _ (g • _) = q
    rw [Quotient.sound (mem_orbit _ g : g • (σ' (F.symm q) : X) ∈ orbit G _), hsec]
  · exact stabilizer_eq_of_mem_fixedSubMulAction hX
      ((fixedSubMulAction H X).smul_mem (⟨g, hgN⟩ : N) (σ' (F.symm q)).2)

/-! ### The product given by a section -/

/-- The map `G/H × X/G → X`, `(g H, q) ↦ g σ(q)`, for a map `σ : X/G → X` with values fixed by
`H`. -/
def cosetSection {H : Subgroup G} (σ : orbitRel.Quotient G X → X)
    (hσ : ∀ q, ∀ h ∈ H, h • σ q = σ q) (p : (G ⧸ H) × orbitRel.Quotient G X) : X :=
  Quotient.liftOn' p.1 (fun g => g • σ p.2) fun g g' hgg' => by
    have : g⁻¹ * g' ∈ H := QuotientGroup.leftRel_apply.1 hgg'
    change g • σ p.2 = g' • σ p.2
    rw [← mul_inv_cancel_left g g', mul_smul, hσ p.2 _ this]

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [ContinuousSMul G X]
  [T2Space X] in
theorem cosetSection_mk {H : Subgroup G} (σ : orbitRel.Quotient G X → X)
    (hσ : ∀ q, ∀ h ∈ H, h • σ q = σ q) (g : G) (q : orbitRel.Quotient G X) :
    cosetSection σ hσ ((g : G ⧸ H), q) = g • σ q :=
  rfl

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [ContinuousSMul G X]
  [T2Space X] in
theorem cosetSection_smul {H : Subgroup G} (σ : orbitRel.Quotient G X → X)
    (hσ : ∀ q, ∀ h ∈ H, h • σ q = σ q) (g : G) (p : (G ⧸ H) × orbitRel.Quotient G X) :
    cosetSection σ hσ (g • p.1, p.2) = g • cosetSection σ hσ p := by
  obtain ⟨q, r⟩ := p
  induction q using QuotientGroup.induction_on with | H g' =>
  change (g * g') • σ r = g • g' • σ r
  rw [mul_smul]

/-- **The product given by a cross section** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem IV.8.1, p. 205). Let a compact group `G` act on a locally compact
Hausdorff space `X`, and let `σ` be a cross section of the orbit map with `G_{σ(q)} = H` for all
`q`. Then `(g H, q) ↦ g σ(q)` is a homeomorphism `G/H × X/G ≅ X`; it is equivariant for the
action of `G` on `G/H` and the trivial action on `X/G`. -/
theorem isHomeomorph_cosetSection [IsTopologicalGroup G] [LocallyCompactSpace X]
    {H : Subgroup G} (σ : C(orbitRel.Quotient G X, X))
    (hσ : ∀ q, Quotient.mk (orbitRel G X) (σ q) = q) (hσH : ∀ q, stabilizer G (σ q) = H) :
    IsHomeomorph (cosetSection (H := H) σ fun q h hh => by rw [← hσH q] at hh; exact hh) := by
  set Φ := cosetSection (H := H) σ fun q h hh => by rw [← hσH q] at hh; exact hh
  have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ H)
      (id : orbitRel.Quotient G X → orbitRel.Quotient G X)) :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap .id).isQuotientMap
  have hc : Continuous Φ := hq.continuous_iff.2 <|
    continuous_fst.smul (σ.continuous.comp continuous_snd)
  have hπ : ∀ p, Quotient.mk (orbitRel G X) (Φ p) = p.2 := fun p => by
    obtain ⟨q, r⟩ := p
    induction q using QuotientGroup.induction_on with | H g =>
    change Quotient.mk _ (g • σ r) = r
    rw [Quotient.sound (mem_orbit _ g : g • σ r ∈ orbit G (σ r)), hσ]
  have hinj : Injective Φ := by
    rintro ⟨q, r⟩ ⟨q', r'⟩ h
    obtain rfl : r = r' := (hπ (q, r)).symm.trans ((congrArg _ h).trans (hπ (q', r')))
    induction q using QuotientGroup.induction_on with | H g =>
    induction q' using QuotientGroup.induction_on with | H g' =>
    change g • σ r = g' • σ r at h
    refine Prod.ext (QuotientGroup.eq.2 ?_) rfl
    rw [← hσH r, mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
  have hsurj : Surjective Φ := fun x => by
    obtain ⟨g, hg⟩ := Quotient.exact (hσ (Quotient.mk _ x)).symm
    exact ⟨((g : G ⧸ H), Quotient.mk _ x), hg⟩
  have hprop : IsProperMap Φ := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun C hC => ?_⟩
    refine (isCompact_univ.prod (hC.image continuous_quotient_mk')).of_isClosed_subset
      (hC.isClosed.preimage hc) fun p hp => ⟨mem_univ _, Φ p, hp, hπ p⟩
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hc, hprop.isClosedMap, hinj, hsurj⟩

/-! ### Rays in linear slices -/

variable [PreconnectedSpace (orbitRel.Quotient G X)]

/-- **Rays at a nonprincipal orbit** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Theorem IV.8.2, p. 206). Let a compact Lie group `G` act locally smoothly on a Hausdorff
space `X` with preconnected orbit space in which the points with a neighbourhood homeomorphic to
`ℝ` are dense, let `H` be a principal isotropy group and `G(x)` a nonprincipal orbit. Then there
are `x' ∈ G(x)` with `H ⊆ G_{x'}` and a map `r : [0, ∞) → X` with `r(0) = x'`, `G_{r(t)} = H` for
`t > 0`, and `t ↦ G(r(t))` an open embedding of `[0, ∞)` into `X/G`: a ray `t ↦ t u` in a linear
slice at `x'`, `u` a unit vector of principal isotropy type. -/
theorem exists_ray (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) {x : X} (hx : ¬IsPrincipalOrbit G x) :
    ∃ (x' : X) (r : C(ℝ≥0, X)), x' ∈ orbit G x ∧ H ≤ stabilizer G x' ∧ r 0 = x' ∧
      (∀ t, t ≠ 0 → stabilizer G (r t) = H) ∧
      IsOpenEmbedding fun t => Quotient.mk (orbitRel G X) (r t) := by
  have := hG.isTopologicalGroup
  obtain ⟨S, hS⟩ := hX x
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hS.exists_zero
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  obtain ⟨f, hf, hfs⟩ := hS.1.exists_isOpenEmbedding_orbitSpace e he
  have hDK := dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf
  have hnt := hx
  rw [isPrincipalOrbit_iff_forall_smul_eq ρ e hG hX hS.1 hρ he] at hnt
  push Not at hnt
  obtain ⟨k, v, hkv⟩ := hnt
  obtain ⟨-, h, hh⟩ := exists_homeomorph_euclideanHalfSpace_orthogonal ρ
    (isFiniteDimRealLieGroup_stabilizer hG x) hρ hDK k v hkv
  have hv : v ≠ 0 := fun hv => hkv (by
    rw [hv, (isLinearIsometricAction_orthogonalMulAction ρ).smul_zero])
  set u : EuclideanSpace ℝ (Fin m) := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  -- the ray in the slice and its image in the orbit space
  set r₀ : ℝ≥0 → X := fun t => (e.symm ((t : ℝ) • u) : X)
  have hr₀ : Continuous r₀ := continuous_subtype_val.comp
    (e.symm.continuous.comp (NNReal.continuous_coe.smul continuous_const))
  have hmk : ∀ t, Quotient.mk (orbitRel G X) (r₀ t) =
      f (h.symm (nnrealHomeomorphEuclideanHalfSpace t)) := fun t => by
    rw [← hfs, Homeomorph.apply_symm_apply]
    refine congrArg f (h.eq_symm_apply.2 (Subtype.ext ?_))
    ext i
    rw [Subsingleton.elim i 0, hh, norm_smul, hu, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (NNReal.coe_nonneg t)]
    rfl
  have hemb : IsOpenEmbedding fun t => Quotient.mk (orbitRel G X) (r₀ t) := by
    rw [funext hmk]
    exact hf.comp (h.symm.isOpenEmbedding.comp nnrealHomeomorphEuclideanHalfSpace.isOpenEmbedding)
  -- off `0` the ray consists of principal points with a common isotropy group
  have hstab : ∀ t : ℝ≥0, t ≠ 0 → stabilizer G (r₀ t) =
      (stabilizer (stabilizer G x) u).map (stabilizer G x).subtype := fun t ht => by
    rw [stabilizer_coe_symm e hS.1 he]
    congr 1
    ext l
    rw [mem_stabilizer_iff, mem_stabilizer_iff,
      (isLinearIsometricAction_orthogonalMulAction ρ).smul_real_smul,
      smul_right_inj (by exact_mod_cast ht : ((t : ℝ)) ≠ 0)]
  have hprinc : IsPrincipalOrbit G (r₀ 1) := by
    rw [← not_not (a := IsPrincipalOrbit G _), ← mk_mem_manifoldBoundary_iff hG hX hD, hmk,
      mem_manifoldBoundary_iff_of_isOpenEmbedding hf,
      ← preimage_manifoldBoundary_of_homeomorph h, mem_preimage,
      Homeomorph.apply_symm_apply, mem_manifoldBoundary_euclideanHalfSpace]
    exact one_ne_zero
  obtain ⟨c, hc⟩ := orbitType_mk_eq_mk_iff.1 (hH.mk_eq hprinc)
  rw [hstab 1 one_ne_zero] at hc
  have hconj : ∀ y : X, stabilizer G (c⁻¹ • y) =
      (stabilizer G y).map (MulAut.conj c⁻¹).toMonoidHom := fun y =>
    stabilizer_smul_eq_stabilizer_map_conj c⁻¹ y
  have hcH : ((H.map (MulAut.conj c).toMonoidHom).map (MulAut.conj c⁻¹).toMonoidHom) = H := by
    rw [Subgroup.map_map]
    convert Subgroup.map_id H
    ext g
    simp [MulAut.conj_apply, mul_assoc]
  refine ⟨c⁻¹ • x, ⟨fun t => c⁻¹ • r₀ t, continuous_const.smul hr₀⟩, ⟨c⁻¹, rfl⟩, ?_, ?_,
    fun t ht => ?_, ?_⟩
  · rw [hconj, ← hcH, hc]
    exact Subgroup.map_mono (Subgroup.map_subtype_le _)
  · change c⁻¹ • (e.symm ((0 : ℝ) • u) : X) = c⁻¹ • x
    rw [zero_smul, ← hx0, e.symm_apply_apply]
  · change stabilizer G (c⁻¹ • r₀ t) = H
    rw [hconj, hstab t ht, ← hc, hcH]
  · convert hemb using 2 with t
    exact Quotient.sound (mem_orbit _ c⁻¹)

end TopComb
