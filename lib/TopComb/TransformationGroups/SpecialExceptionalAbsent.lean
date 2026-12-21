module

public import TopComb.Cech.TopDegreeComponents
public import TopComb.TransformationGroups.FixedStratumCohomology
public import TopComb.TransformationGroups.PrincipalOrbitOrientation

/-!
# Absence of special exceptional orbits

Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.3.12 (p. 185): let a compact
Lie group `G` act locally smoothly on an `n`-manifold `M` with `M/G` connected. If
`Ȟⁿ⁻¹(M⁺, ∞; ℤ₂) = 0` and a principal orbit is connected, then there are no special
exceptional orbits, and `dim E ≤ n − 2`.

The proof is the book's. A connected principal orbit makes every orbit connected (each orbit is an
image of `G/H`), so `M` is connected. If `G(x)` is special exceptional, with isotropy group `K`
and linear slice `S ≅ ℝᵐ`, then `dim G/K + m = n` (the tube `G ×_K S` is an open subset of `M`),
and `M_(K)` has dimension `n − 1` at `x`; with `D = G(M^K)`, the points of type at most `G/K`,
Proposition IV.3.9 (in the form of the remark after it) gives `Ȟⁿ⁻¹(D⁺, ∞; ℤ₂) ≠ 0`. As
`Ȟⁿ⁻¹(M⁺, ∞; ℤ₂) = 0`, the sequence of the triple `(M⁺, D⁺, ∞)` shows that `M − D` is not
connected (`TopComb.Cech.not_isPreconnected_compl_of_not_surjective`). But `M − D` is a union of
connected orbits whose image in `M*` lies between the connected dense set `M*_(H)` of principal
orbits (Theorem IV.3.1) and its closure; so `M − D` is connected.

* `TopComb.isPreconnected_of_isOpenMap`: a saturated open set with connected fibres over a
  connected image under an open map is connected.
* `TopComb.isPreconnected_orbit_of_isPrincipalOrbit`,
  `TopComb.preconnectedSpace_of_isPreconnected_orbit`: a connected principal orbit makes all
  orbits and `M` connected.
* `TopComb.add_eq_of_isSlice`: `m + dim G/G_x = n` for a slice `S ≅ ℝᵐ` at `x`.
* `TopComb.not_isSpecialExceptionalOrbit`, `TopComb.coveringDim_exceptionalSet_add_two_le`:
  Theorem IV.3.12.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Pointwise Module
open scoped ContDiff

namespace TopComb

universe u

/-! ### Connectedness through open maps -/

section OpenMap

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- **Connectedness from the image and the fibres**: let `f` be an open map and `s` an open set
containing the fibres of its points. If `f(s)` and these fibres are preconnected, so is `s`. -/
theorem isPreconnected_of_isOpenMap {f : α → β} (hf : IsOpenMap f) {s : Set α} (hs : IsOpen s)
    (hfib : ∀ a ∈ s, IsPreconnected (f ⁻¹' {f a}) ∧ f ⁻¹' {f a} ⊆ s)
    (himg : IsPreconnected (f '' s)) : IsPreconnected s := by
  intro u v hu hv hsuv ⟨a, has, hau⟩ ⟨b, hbs, hbv⟩
  obtain ⟨y, -, ⟨c, ⟨hcs, hcu⟩, rfl⟩, ⟨d, ⟨-, hdv⟩, hdc⟩⟩ :=
    himg (f '' (s ∩ u)) (f '' (s ∩ v)) (hf _ (hs.inter hu)) (hf _ (hs.inter hv))
      (by
        rintro _ ⟨w, hw, rfl⟩
        rcases hsuv hw with h | h
        · exact Or.inl ⟨w, ⟨hw, h⟩, rfl⟩
        · exact Or.inr ⟨w, ⟨hw, h⟩, rfl⟩)
      ⟨f a, ⟨a, has, rfl⟩, a, ⟨has, hau⟩, rfl⟩ ⟨f b, ⟨b, hbs, rfl⟩, b, ⟨hbs, hbv⟩, rfl⟩
  obtain ⟨hpre, hsub⟩ := hfib c hcs
  obtain ⟨w, hw, hwu, hwv⟩ := hpre u v hu hv (hsub.trans hsuv)
    ⟨c, mem_singleton _, hcu⟩ ⟨d, hdc, hdv⟩
  exact ⟨w, hsub hw, hwu, hwv⟩

end OpenMap

/-! ### Connected orbits -/

section Orbits

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace M]
  [T2Space M] [ContinuousSMul G M] in
/-- The fibre of the orbit map through `a` is the orbit `G(a)`. -/
theorem preimage_quotient_mk_singleton (a : M) :
    Quotient.mk (orbitRel G M) ⁻¹' {Quotient.mk (orbitRel G M) a} = orbit G a := by
  ext b
  simp only [mem_preimage, mem_singleton_iff, Quotient.eq]
  exact orbitRel_apply

omit [IsTopologicalGroup G] in
/-- **A connected principal orbit makes all orbits connected** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.3.12, p. 185): if a principal orbit `G(z₀)` is connected, then
every orbit `G(y)` is connected, as the image of `G/G_z ≅ G(z)` for `z = g z₀` with
`G_z = g G_{z₀} g⁻¹ ⊆ G_y`. -/
theorem isPreconnected_orbit_of_isPrincipalOrbit {z₀ : M} (hz₀ : IsPrincipalOrbit G z₀)
    (hc : IsPreconnected (orbit G z₀)) (y : M) : IsPreconnected (orbit G y) := by
  obtain ⟨g, hle⟩ := hz₀.2 y
  set z := g • z₀
  have hz : stabilizer G z = (stabilizer G z₀).map (MulAut.conj g).toMonoidHom :=
    stabilizer_smul_eq_stabilizer_map_conj g z₀
  have hcz : IsPreconnected (orbit G z) := by rw [orbit_smul]; exact hc
  have : PreconnectedSpace (orbit G z) := Subtype.preconnectedSpace hcz
  have : PreconnectedSpace (G ⧸ stabilizer G z) := by
    set φz := (quotientStabilizerHomeomorphOrbit (G := G) z).symm
    refine ⟨?_⟩
    rw [← image_univ_of_surjective φz.surjective]
    exact isPreconnected_univ.image _ φz.continuous.continuousOn
  let φ : G ⧸ stabilizer G z → M := fun q => Quotient.liftOn' q (fun g => g • y)
    fun a b hab => by
      rw [QuotientGroup.leftRel_apply, hz] at hab
      have h : (a⁻¹ * b) • y = y := hle hab
      rw [mul_smul, inv_smul_eq_iff] at h
      exact h.symm
  have hφ : Continuous φ :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_id.smul continuous_const)
  have hrange : range φ = orbit G y := by
    ext w
    constructor
    · rintro ⟨q, rfl⟩
      induction q using QuotientGroup.induction_on with
      | H g => exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨(g : G ⧸ stabilizer G z), rfl⟩
  rw [← hrange]
  exact isPreconnected_range hφ

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space M] in
/-- **Connected orbits over a connected orbit space**: if `M/G` is connected and every orbit is
connected, then `M` is connected. -/
theorem preconnectedSpace_of_isPreconnected_orbit [PreconnectedSpace (orbitRel.Quotient G M)]
    (horb : ∀ y : M, IsPreconnected (orbit G y)) : PreconnectedSpace M := by
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)
  refine ⟨isPreconnected_of_isOpenMap hq.isOpenMap isOpen_univ
    (fun a _ => ⟨preimage_quotient_mk_singleton (G := G) a ▸ horb a, subset_univ _⟩) ?_⟩
  rw [image_univ_of_surjective hq.surjective]
  exact isPreconnected_univ

end Orbits

/-! ### Theorem IV.3.12 -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I

omit [SecondCountableTopology M] in
/-- **The dimension of a slice** (Bredon, *Introduction to Compact Transformation Groups*, p. 185,
"`dim S = n − d`"): for a compact Lie group `G` acting on a space `M` that is locally Euclidean of
dimension `n`, a slice `S ≅ ℝᵐ` at `x` and `G/G_x` locally Euclidean of dimension `c`,
`m + c = n`: the tube `G ×_{G_x} S` is open in `M` and locally Euclidean of dimension `m + c`. -/
theorem add_eq_of_isSlice {n : ℕ} (hn : Cech.IsLocallyEuclidean n M) {x : M} {S : Set M}
    (hS : IsSlice G x S) {m : ℕ} (e : S ≃ₜ EuclideanSpace ℝ (Fin m)) {c : ℕ}
    (hc : ∀ q : G ⧸ stabilizer G x, IsLocallyEuclideanAt q c) : m + c = n := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  obtain ⟨hxS, hS', ht⟩ := hS
  set T := subMulActionOfSMulSubset (stabilizer G x) S hS'.subset
  let eT : T ≃ₜ EuclideanSpace ℝ (Fin m) := e
  have hA : ∀ a : T, IsLocallyEuclideanAt a m := fun a => by
    simpa using (isLocallyEuclideanAt_euclideanSpace (eT a)).map eT.symm.isOpenEmbedding
  have hK : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  have h1 := isLocallyEuclideanAt_twistedProduct I hK hA hc
    (TwistedProduct.mk (1 : G) (⟨x, hxS⟩ : T))
  have h2 := h1.map ht.isOpenEmbedding
  rw [TwistedProduct.twistedSMul_mk, one_smul] at h2
  exact h2.eq (Cech.isLocallyEuclidean_iff.1 hn x)

/-- **Theorem IV.3.12** (Bredon, *Introduction to Compact Transformation Groups*, p. 185): let a
compact Lie group `G` act locally smoothly on a Hausdorff, second countable space `M` that is
locally Euclidean of dimension `n`, with `M/G` connected. If `Ȟⁿ⁻¹(M⁺, ∞; ℤ₂) = 0` and a
principal orbit is connected, then there are no special exceptional orbits. (The book assumes
`H₁(M; ℤ₂) = 0`, which gives `Ȟⁿ⁻¹(M⁺, ∞; ℤ₂) = 0` by Poincaré duality.) -/
theorem not_isSpecialExceptionalOrbit (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) [PreconnectedSpace (orbitRel.Quotient G M)]
    (hH1 : Subsingleton (Cech.cohomology PUnit.{1} (OnePoint M) {OnePoint.infty}
      (Smith.fieldCoeff.{0, u} (ZMod 2)) (n - 1)))
    (hconn : ∃ z : M, IsPrincipalOrbit G z ∧ IsPreconnected (orbit G z)) (x : M) :
    ¬IsSpecialExceptionalOrbit G x := by
  rintro ⟨⟨hnp, -⟩, S, m, ρ, e, hS, hρ, he, hF⟩
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  have := hMn.locallyCompactSpace
  have hK : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hG hK
  have hmc := add_eq_of_isSlice I hMn hS e hc
  have hloc := (isLocallyEuclideanAt_pointsOfType_of_slice hM hS he hc).1
  set f := finrank ℝ (orthogonalFixed ρ)
  obtain rfl : n = (c + f) + 1 := by omega
  rw [Nat.add_sub_cancel] at hH1
  -- the principal orbits; all orbits and `M` are connected
  have : Nonempty M := ⟨x⟩
  obtain ⟨H, hH, -, hHd, hHc⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
  obtain ⟨z₀, hz₀, hc₀⟩ := hconn
  have horb := isPreconnected_orbit_of_isPrincipalOrbit hz₀ hc₀
  have : PreconnectedSpace M := preconnectedSpace_of_isPreconnected_orbit horb
  -- `D = G(M^K)` and `Ȟⁿ⁻¹(D⁺, ∞; ℤ₂) ≠ 0` (Proposition IV.3.9)
  set D : Set M := pointsOfTypeLE G (stabilizer G x)
  have hD : IsClosed D := isClosed_pointsOfTypeLE
  have hUo : IsOpen (Subtype.val ⁻¹' (pointsOfType G (stabilizer G x) : Set M) : Set D) := by
    convert (isClosed_pointsOfTypeLT hG (H := stabilizer G x) (X := M)).isOpen_compl.preimage
      (continuous_subtype_val (p := (· ∈ D))) using 1
    ext z
    rw [pointsOfType_eq_diff hK]
    exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  have hnt := nontrivial_cohomology_zmod_two_of_subset I hM (stabilizer G x) hD subset_rfl hUo
    subset_rfl (mem_pointsOfType_stabilizer x) hloc
  have hns : ¬Function.Surjective
      (Cech.onePointRestriction (Smith.fieldCoeff.{0, u} (ZMod 2)) (c + f) hD).hom := by
    intro hs
    obtain ⟨a, b, hab⟩ := exists_pair_ne (Cech.cohomology PUnit.{1} (OnePoint D)
      {OnePoint.infty} (Smith.fieldCoeff.{0, u} (ZMod 2)) (c + f))
    obtain ⟨a', rfl⟩ := hs a
    obtain ⟨b', rfl⟩ := hs b
    exact hab (by rw [Subsingleton.elim a' b'])
  refine Cech.not_isPreconnected_compl_of_not_surjective hMn hD hns ?_
  -- `M − D` is connected
  have hPD : (pointsOfType G H : Set M) ⊆ Dᶜ := by
    intro y hyH hyD
    have h1 : OrbitType.mk (stabilizer G x) ≤ OrbitType.mk (stabilizer G y) := hyD
    have h2 : OrbitType.mk (stabilizer G y) = OrbitType.mk H := hyH
    have h3 : OrbitType.mk H ≤ OrbitType.mk (stabilizer G x) := (isPrincipalIsotropy_iff.1 hH).2 x
    rw [h2] at h1
    have h4 := orbitType_mk_eq_of_le_of_le hK h1 h3
    exact hnp ((isPrincipalOrbit_iff_mem_pointsOfType hH).2 h4)
  have himg : IsPreconnected (Quotient.mk (orbitRel G M) '' Dᶜ) := by
    refine hHc.isPreconnected.subset_closure (image_mono hPD) ?_
    rw [((MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)).surjective.denseRange
      |>.dense_image continuous_quotient_mk' hHd).closure_eq]
    exact subset_univ _
  refine isPreconnected_of_isOpenMap
    (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)).isOpenMap hD.isOpen_compl
    (fun a ha => ?_) himg
  rw [preimage_quotient_mk_singleton]
  refine ⟨horb a, ?_⟩
  rintro _ ⟨g, rfl⟩ hgD
  refine ha ?_
  have := smul_mem_pointsOfTypeLE g⁻¹ hgD
  rwa [inv_smul_smul] at this

/-- **Theorem IV.3.12, `dim E ≤ n − 2`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 185): under the hypotheses of `TopComb.not_isSpecialExceptionalOrbit`, for a principal isotropy
group `H` the set `E` of points on exceptional orbits has `dim E ≤ n − 2`, in the form
`dim E + 2 ≤ n` (display (3.10), as `E` has no special exceptional points). -/
theorem coveringDim_exceptionalSet_add_two_le (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) [PreconnectedSpace (orbitRel.Quotient G M)]
    [Nonempty M]
    (hH1 : Subsingleton (Cech.cohomology PUnit.{1} (OnePoint M) {OnePoint.infty}
      (Smith.fieldCoeff.{0, u} (ZMod 2)) (n - 1)))
    (hconn : ∃ z : M, IsPrincipalOrbit G z ∧ IsPreconnected (orbit G z)) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) :
    coveringDim (exceptionalSet G H : Set M) + 2 ≤ n := by
  have h := coveringDim_exceptionalSet_diff_add_two_le (isFiniteDimRealLieGroup_of_lieGroup I G)
    hM (Cech.isLocallyEuclidean_iff.1 hMn) hH
  have hE : exceptionalSet G H \ {x | IsSpecialExceptionalOrbit G x} =
      (exceptionalSet G H : Set M) := by
    ext y
    exact ⟨fun hy => hy.1, fun hy => ⟨hy, not_isSpecialExceptionalOrbit I hM hMn hH1 hconn y⟩⟩
  rwa [hE] at h

end Main

end TopComb
