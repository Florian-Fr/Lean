module

public import TopComb.InvolutionInfiniteOrder.EndIndex
public import TopComb.InvolutionInfiniteOrder.EuclideanInvolutions
public import TopComb.InvolutionInfiniteOrder.FibreClasses
public import TopComb.InvolutionInfiniteOrder.FixedSets
public import TopComb.InvolutionInfiniteOrder.TubePieces
public import TopComb.InvolutionSignature.FinitePieces
public import TopComb.OddFunctionTubes.NormalBundle

@[expose] public section

/-!
# Involutions with a positive end: the dimension of the fixed set

Let `S` be a homotopy sphere of dimension `2m + 1`, `m` odd, that is the boundary of the disk in
`ℝ²ᵐ⁺²`, and let `T` be an involution of `S` with a fixed set of odd dimension `d`,
`m < d < 2m + 1`. Then there is no smooth involution `J` of `ℝ²ᵐ⁺²` that is `T` near infinity
together with an odd function on `S`, regular at its zeros, whose pairing is positive
(`TopComb.InvolutionInfiniteOrder.not_isPositiveEnd`).

The index of the form `(x, y) ↦ ⟨x ⌣ J^*y, [ℝ²ᵐ⁺²]⟩` on `Hᵐ⁺¹(ℝ²ᵐ⁺², {‖z‖ > R}; ℝ) = 0` is the sum
of a contribution of the end, which is not zero, and of the index of the critical points `Y` of an
odd function on the fixed set `F` of `J`. The normal bundle of `Y` in `ℝ²ᵐ⁺²` is the restriction of
the sum of two copies of the normal bundle of `F`, and `F` has no real cohomology in positive
degrees, so the index of `Y` is zero. This is the argument for Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.8.6 (p. 346).
-/

noncomputable section

open Set Function Topology Module Metric TauCeti
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionSignature
  TopComb.OddFunctionTubes

open scoped Manifold ContDiff

namespace TopComb.InvolutionInfiniteOrder

/-- An open subset of a Euclidean space is modelled on the space. -/
theorem nonempty_chartedSpace_of_isOpenEmbedding {X N : Type} [TopologicalSpace X]
    [TopologicalSpace N] {ι : N → X} (hι : IsOpenEmbedding ι) : Nonempty (ChartedSpace X N) := by
  rcases isEmpty_or_nonempty N with h | h
  · exact ⟨ChartedSpace.empty X N⟩
  · exact ⟨hι.singletonChartedSpace⟩

/-- A form on a space with one element has index zero. -/
theorem quadIndex_eq_zero_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Subsingleton V] (Q : QuadraticForm ℝ V) : quadIndex Q = 0 := by
  have h : Q = 0 := QuadraticMap.ext fun x => by
    rw [Subsingleton.elim x 0, QuadraticMap.map_zero, zero_apply]
  rw [h, quadIndex_zero]

section Cone

variable {n : ℕ} {S : Type} [TopologicalSpace S] (h : S ≃ₜ USph n) {b : ℝ}

/-- **The end of** `ℝⁿ⁺¹`: the map `(s, r) ↦ r h(s)` for `r > b`. -/
def endEmbedding (b : ℝ) : C(S × Ioi b, Euc (n + 1)) :=
  ⟨fun z => (z.2 : ℝ) • (h z.1 : Euc (n + 1)), by fun_prop⟩

theorem norm_endEmbedding (hb : 0 ≤ b) (z : S × Ioi b) : ‖endEmbedding h b z‖ = z.2 := by
  change ‖(z.2 : ℝ) • (h z.1 : Euc (n + 1))‖ = z.2
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hb.trans z.2.2.le)]

theorem isOpenEmbedding_endEmbedding (hb : 0 ≤ b) :
    IsOpenEmbedding (endEmbedding h b) ∧ range (endEmbedding h b) = {z | b < ‖z‖} := by
  have hn (z : {z : Euc (n + 1) | b < ‖z‖}) : ‖(z : Euc (n + 1))‖ ≠ 0 := (hb.trans_lt z.2).ne'
  let e : S × Ioi b ≃ₜ {z : Euc (n + 1) | b < ‖z‖} :=
    { toFun := fun z => ⟨endEmbedding h b z, z.2.2.trans_eq (norm_endEmbedding h hb z).symm⟩
      invFun := fun z => (h.symm (endToSphere n hb z), ⟨‖(z : Euc (n + 1))‖, z.2⟩)
      left_inv := fun z => by
        refine Prod.ext (h.injective ((h.apply_symm_apply _).trans (Subtype.ext ?_)))
          (Subtype.ext (norm_endEmbedding h hb z))
        change ‖endEmbedding h b z‖⁻¹ • (z.2 : ℝ) • (h z.1 : Euc (n + 1)) = h z.1
        rw [norm_endEmbedding h hb, smul_smul, inv_mul_cancel₀ (hb.trans_lt z.2.2).ne', one_smul]
      right_inv := fun z => Subtype.ext (by
        change ‖(z : Euc (n + 1))‖ • (h (h.symm (endToSphere n hb z)) : Euc (n + 1)) = z
        rw [h.apply_symm_apply]
        change ‖(z : Euc (n + 1))‖ • ‖(z : Euc (n + 1))‖⁻¹ • (z : Euc (n + 1)) = z
        rw [smul_smul, mul_inv_cancel₀ (hn z), one_smul])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have ho : IsOpen {z : Euc (n + 1) | b < ‖z‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_⟩
  have h₁ : range (Subtype.val ∘ e) = {z : Euc (n + 1) | b < ‖z‖} := by
    rw [e.surjective.range_comp, Subtype.range_val]
  exact h₁

end Cone

/-- The two descriptions of the form of the end agree. -/
theorem endForm_eq_connectingForm {S : Type} [TopologicalSpace S] (T : C(S, S)) {U : Set S}
    (hU : IsOpen U) (hUT : U ∪ T ⁻¹' U = univ) {m q : ℕ} (hq : m + m = q)
    (ev : AbsH ℝ S (q + 1) →ₗ[ℝ] ℝ) :
    endForm T hU hUT hq ev = connectingForm T hU hUT hq ev := by
  refine LinearMap.ext₂ fun x y => ?_
  have h : absPull (ContinuousMap.inclusion (inter_subset_right (s := U) (t := T ⁻¹' U))) m
      (absPull (k := ℝ) (preimageMap T U) m y) =
        absPull (mapsToMap (A := U ∩ T ⁻¹' U) (B := U) T fun _ h => h.2) m y :=
    absPull_absPull _ _ m y
  exact congrArg (fun z => ev (openConnecting ℝ hU (hU.preimage T.continuous) hUT q
    (cohomologyCup (X := TopCat.of ↥(U ∩ T ⁻¹' U)) hq (absRestrict ℝ m inter_subset_left x) z)))
      h.symm

/-! ### The tube -/

section Tube

variable {n p r : ℕ} {S : Type} {h : S ≃ USph n} {T : S → S} {J : Euc (n + 1) → Euc (n + 1)}
  {φ : Euc (n + 1) → ℝ} {R ρ σ : ℝ}
  {e : totalSpace (fixedCritical J φ) (normalPart J) → Euc (n + 1)}
  {H : Euc (n + 1) → Euc (n + 1) × Euc (n + 1) × Euc (n + 1)}

theorem isIdempotentElem_normalProj (hJ : ContDiff ℝ ∞ J) (hi : Involutive J)
    {Y : Set (Euc (n + 1))} (hY : ∀ y ∈ Y, J y = y) (y : Y) :
    IsIdempotentElem (normalProj hJ Y y) :=
  ContinuousLinearMap.ext fun a => normalPart_idem hJ hi (hY y y.2) a

/-- The rank of the normal bundle of the fixed set. -/
theorem finrank_range_normalProj (hJ : ContDiff ℝ ∞ J)
    (hr : ∀ x, J x = x → finrank ℝ (fixedSpace J x) + r = n + 1) {Y : Set (Euc (n + 1))}
    (hY : ∀ y ∈ Y, J y = y) (y : Y) :
    finrank ℝ (LinearMap.range (normalProj hJ Y y : Euc (n + 1) →ₗ[ℝ] Euc (n + 1))) =
      finrank ℝ (EuclideanSpace ℝ (Fin r)) := by
  have hE : finrank ℝ (Euc (n + 1)) = n + 1 := finrank_euclideanSpace_fin
  have hF : finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  have h₁ := (normalPart J y : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)).finrank_range_add_finrank_ker
  have h₂ : LinearMap.ker (normalPart J y : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) = fixedSpace J y := by
    ext a
    exact normalPart_eq_zero_iff
  rw [h₂, hE] at h₁
  have h₃ := hr y (hY y y.2)
  rw [hF]
  change finrank ℝ (LinearMap.range (normalPart J y : Euc (n + 1) →ₗ[ℝ] Euc (n + 1))) = r
  omega

/-- **The tube has index zero**: let `J` be a smooth involution of `ℝⁿ⁺¹` that is conical near
infinity, with a fixed set of codimension `r`, and let `Y` be the set of critical points, of
dimension `2p`, `p > 0` even, of an odd function on the fixed set. The form of the tube of `Y` has
index zero, and it is defined on a space of finite dimension. -/
theorem quadIndex_tube_eq_zero (hJ : ContDiff ℝ ∞ J) (hi : Involutive J) (hR : 0 ≤ R)
    (hJT : ∀ s, ∀ q > R, J (q • (h s : Euc (n + 1))) = q • (h (T s) : Euc (n + 1)))
    (hY : IsCompact (fixedCritical J φ))
    (ht : IsTubeOf J φ fstSq sndSq shrinkTotal swapTotal e σ) (he : IsOddTube J φ ρ e H)
    (hσ : 4 * σ ≤ ρ ^ 2) (hr : ∀ x, J x = x → finrank ℝ (fixedSpace J x) + r = n + 1)
    (hr₂ : 2 ≤ r) (hre : Even r) (hp : Even p) (hp₀ : 0 < p) (hpr : (p + p) + (r + r) = n + 1)
    (o : HomologicalOrientation (Euc (n + 1)) (Euc (n + 1)) (n + 1))
    (hn : finrank ℝ (Euc (n + 1)) = n + 1)
    [ChartedSpace (Euc (n + 1)) (doubleTube (normalProj hJ (fixedCritical J φ)) (√σ))]
    (P : Piece (doubleTube (normalProj hJ (fixedCritical J φ)) (√σ))) (hT : P.T = tubeSwap _ _)
    (hU : InvolutionSignature.IsLowerSet P.low) {m : ℕ} (hm : m + m = n + 1) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap
      (P.form (k := ℝ) (o.comap (isOpenEmbedding_tubeEmbedding hJ ht)) hn hm)) = 0 ∧
        FiniteDimensional ℝ (PairH ℝ (doubleTube (normalProj hJ (fixedCritical J φ)) (√σ))
          P.low m) := by
  let F := EuclideanSpace ℝ (Fin r)
  have hF : finrank ℝ F = r := finrank_euclideanSpace_fin
  let K : Set (Euc (n + 1)) := {x | J x = x}
  let Q := normalProj hJ K
  have hQ : ∀ x, IsIdempotentElem (Q x) := isIdempotentElem_normalProj hJ hi fun _ hy => hy
  have hQr : ∀ x, finrank ℝ (LinearMap.range (Q x : Euc (n + 1) →ₗ[ℝ] Euc (n + 1))) =
    finrank ℝ F := finrank_range_normalProj hJ hr fun _ hy => hy
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : PairH ℝ (Tot Q) {z | z.vec ≠ 0} (finrank ℝ F), IsFibrewiseNonzero F Θ :=
    exists_fibrewise_ne_zero_fixed hJ hi Q hQ hQr
  have : CompactSpace (fixedCritical J φ) := isCompact_iff_compactSpace.1 hY
  let j : C(fixedCritical J φ, K) := ⟨fun y => ⟨y, y.2.1⟩, by fun_prop⟩
  have hj : ∀ y, Q (j y) = normalProj hJ (fixedCritical J φ) y := fun _ => rfl
  have hF₂ : 2 ≤ finrank ℝ F := by omega
  have hpr' : (p + p) + (finrank ℝ F + finrank ℝ F) = n + 1 := by omega
  have H₁ := isTransverseZeroSet_tube hJ ht he hσ hi hY
  have hinv := inverse_tubeEmbedding hJ ht he hσ
  obtain ⟨C, hC⟩ := exists_norm_normalPart_le hJ (map_smul_of_end h hR hJT)
  -- the cohomology of `Y`
  let F' := EuclideanSpace ℝ (Fin (finrank ℝ F + finrank ℝ F))
  have hF' : finrank ℝ F + finrank ℝ F = finrank ℝ F' := finrank_euclideanSpace_fin.symm
  have hfin : FiniteDimensional ℝ (AbsH ℝ (fixedCritical J φ) p) :=
    finiteDimensional_absH_of_isTransverseZeroSet (F := F') H₁ (isIdempotentElem_dblProj Q hQ)
      (fun x => (finrank_range_dblProj Q x).trans ((congrArg₂ (· + ·) (hQr x) (hQr x)).trans hF'))
      (by omega) (isFibrewiseNonzero_dblClass hQr hQ hF₂ hF' hΘ) (d := p + p) (by omega) p
  have hK : Subsingleton (AbsH ℝ K (p + p)) :=
    subsingleton_absH_of_rat (subsingleton_homology_fixed hJ hi hJT (by omega))
  have hQY := isIdempotentElem_normalProj hJ hi (Y := fixedCritical J φ) fun _ hy => hy.1
  have hQYr := finrank_range_normalProj hJ hr (Y := fixedCritical J φ) fun _ hy => hy.1
  have hΘY := isNonzeroOnFibres_bundlePull (j := j) hj hΘ
  have hσ₀ : 0 < √σ := Real.sqrt_pos.2 ht.pos
  refine ⟨?_, finiteDimensional_pairH_doubleTube hσ₀ hQY hF₂ hQYr hΘY hU (p := p) (by omega)⟩
  rw [quadIndex_form_doubleTube _ hn hσ₀ hQY hF₂ hQYr (by rwa [hF]) hΘY P hT hU (p := p)
    (by omega) hm hpr']
  exact cupIndex_tubeFunctional_eq_zero o hn hσ₀ hj H₁ (isOpenEmbedding_tubeEmbedding hJ ht)
    (tubeEmbedding_zero hJ ht he) (fun z => Subtype.ext (congrArg Prod.fst (hinv z)))
    (fun z => congrArg Prod.snd (hinv z)) hQ (fun x => hC x) hQr hF₂ hΘ hp hp₀ hK hpr'

end Tube

/-! ### The sum of the two contributions -/

section Main

variable {n : ℕ} {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (Euc n) S]

/-- **The contribution of the end**: for a positive end and small `δ > 0`, the form of a piece of
the end of `ℝ²ᵐ⁺²` with the lower set `{f < δ, r < R₁} ∪ {r > R₂}` has a nonzero index. -/
theorem quadIndex_end_ne_zero [Nonempty S] {j : ℕ} (hj : Even j) (T : C(S, S)) {U : Set S}
    (hU : IsOpen U) (hUT : U ∪ T ⁻¹' U = univ)
    (hI : ∀ ev : AbsH ℝ S ((j + 1) + (j + 1) + 1) →ₗ[ℝ] ℝ, ev ≠ 0 →
      quadIndex (LinearMap.BilinMap.toQuadraticMap (endForm T hU hUT rfl ev)) ≠ 0)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {R₀ R₁ R₂ : ℝ}
    [ChartedSpace E (S × Ioi R₀)]
    (o : HomologicalOrientation (S × Ioi R₀) E ((j + 1) + (j + 1) + 1 + 1))
    (hn : finrank ℝ E = (j + 1) + (j + 1) + 1 + 1) (h₀ : R₀ < R₁) (h₁ : R₁ < R₂)
    (P : Piece (S × Ioi R₀)) (hPT : P.T = endMap T R₀) (hlow : P.low = endLow R₀ U R₁ R₂)
    (hup : P.up = endLow R₀ (T ⁻¹' U) R₁ R₂)
    (h' : (j + 1 + 1) + (j + 1 + 1) = (j + 1) + (j + 1) + 1 + 1) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn h')) ≠ 0 := by
  rw [P.quadIndex_form_eq_connectingForm o hn T hU hUT h₀ h₁ hPT hlow hup hj rfl h',
    ← endForm_eq_connectingForm]
  exact hI _ (endEval_ne_zero o hn h₀ h₁)

/-- **Involutions with a positive end and a fixed set of large dimension**: let `m` and `d` be odd,
`m < d < 2m + 1`. An involution of a homotopy sphere of dimension `2m + 1` that is the end of a
smooth involution `J` of `ℝ²ᵐ⁺²` with a fixed set of dimension `d + 1` has no positive end. -/
theorem not_isPositiveEnd {m d : ℕ} {T : C(S, S)} {h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n}
    {J : Euc (n + 1) → Euc (n + 1)} {f : S → ℝ} (hm : Odd m) (hn : n = m + m + 1) (hd : Odd d)
    (hmd : m < d) (hdn : d < n) (hfix : ∀ z, J z = z → finrank ℝ (fixedSpace J z) = d + 1) :
    ¬IsPositiveEnd m T h J f := by
  intro hP
  obtain ⟨δ₂, hδ₂, hI⟩ := hP.exists_quadIndex_ne_zero (by obtain ⟨c, rfl⟩ := hm; omega) hn
  obtain ⟨hJ, hi, ⟨R₀, hJT⟩, hf, hfr, hfT, -⟩ := hP
  obtain ⟨φ, R, ρ, e, H, hφ, he, hR, hR₀, hb, hJn, hφr, hφe⟩ :=
    exists_isOddTube_of_sphere h hf hfr hfT hJ hi hJT
  obtain ⟨σ, a, δ₁, ht, hc, hRa, hσ, hea, hδ₁, hδ₁σ, hD⟩ :=
    exists_euclidean_detects hφ he hR hb hJn hφr
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by obtain ⟨c, rfl⟩ := hm; omega⟩
  subst hn
  have hj : Even j := by
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, by omega⟩
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδσ : 8 * δ < σ := by
    have : δ ≤ δ₁ := min_le_left _ _
    linarith
  let c := ht.cut hc hδ hδσ
  have hE : finrank ℝ (Euc ((j + 1) + (j + 1) + 1 + 1)) = (j + 1) + (j + 1) + 1 + 1 :=
    finrank_euclideanSpace_fin
  have hY := isCompact_fixedCritical hφ hb
  -- the two pieces
  let ι := tubeEmbedding hJ ht
  have hι : IsOpenEmbedding ι := isOpenEmbedding_tubeEmbedding hJ ht
  let κ := endEmbedding h.toHomeomorph (a + 2)
  have ha : 0 ≤ a + 2 := by linarith
  obtain ⟨hκ, hκr⟩ := isOpenEmbedding_endEmbedding h.toHomeomorph ha
  have hr₀ (q : ℝ) (hq : R < q) (z : Euc ((j + 1) + (j + 1) + 1 + 1)) : q < max ‖z‖ R ↔ q < ‖z‖ :=
    lt_max_iff.trans (or_iff_left hq.not_gt)
  have hκr' : range κ = {z | a + 2 < max ‖z‖ R} :=
    hκr.trans (Set.ext fun z => (hr₀ (a + 2) (by linarith) z).symm)
  have hpart : range ι ∪ range κ = c.part := by
    rw [hκr', range_tubeEmbedding]
    rfl
  have hdisj : Disjoint (range ι) (range κ) := by
    rw [hκr', range_tubeEmbedding]
    exact ht.disjoint_part hea
  have hc₁ : ∀ z, ι (tubeSwap _ _ z) = c.T (ι z) := tubeEmbedding_tubeSwap hJ ht
  have hc₂ : ∀ z, κ (endMap T (a + 2) z) = c.T (κ z) := fun z =>
    (hJT z.1 z.2 (by have := z.2.2; have : a + 2 < z.2 := this; linarith)).symm
  have hF : IsCompact c.finᶜ := ht.isCompact_compl_fin hc hδ hδσ
  have hK₁ := c.isCompact_preimage hF hι hκ hpart hdisj
  have hK₂ := c.isCompact_preimage hF hκ hι ((union_comm _ _).trans hpart) hdisj.symm
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isOpenEmbedding hι
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isOpenEmbedding hκ
  -- the orientation
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := Euc ((j + 1) + (j + 1) + 1 + 1)) (E := Euc ((j + 1) + (j + 1) + 1 + 1)) hE
  have := connectedSpace_fixed_euclidean hi hJ.continuous
  obtain ⟨z₀, hz₀⟩ : Nonempty {z | J z = z} := inferInstance
  have hJe : IsOpenEmbedding J := (hi.toPerm.toHomeomorphOfContinuousOpen hJ.continuous
    (fun O hO => by
      rw [show ⇑hi.toPerm = J from rfl, hi.image_eq_preimage_symm]
      exact hO.preimage hJ.continuous)).isOpenEmbedding
  have ho : o.comap hJe = o := by
    refine comap_involution_eq_self hJ hi hz₀ ?_ o hJe
    rw [hfix z₀ hz₀]
    obtain ⟨b, hb⟩ := hd
    exact ⟨j + 1 - b, by omega⟩
  -- the form of the whole space
  have hfin : c.fin = {z | a + 4 < ‖z‖} := Set.ext fun z => hr₀ (a + 4) (by linarith) z
  have hX : Subsingleton (PairH ℝ (Euc ((j + 1) + (j + 1) + 1 + 1)) c.fin (j + 1 + 1)) := by
    rw [hfin]
    exact subsingleton_pairH_end (by omega) (by omega) (by linarith)
  have hm : (j + 1 + 1) + (j + 1 + 1) = (j + 1) + (j + 1) + 1 + 1 := by omega
  -- the tube
  let r := (j + 1) + (j + 1) + 1 - d
  let P₁ := (c.piece hF).comap ι (tubeSwap _ _) hc₁ hK₁
  have hlow₁ : P₁.low = ι ⁻¹' ht.low (fun z => max ‖z‖ R) a δ := by
    refine Set.ext fun z => or_iff_left fun hz => ?_
    have h₁ : a + 4 < max ‖ι z‖ R := hz
    have h₂ : ht.level (ι z) < σ := (range_tubeEmbedding hJ ht).subset (mem_range_self z)
    have h₃ := ht.level_of_le (r := fun z => max ‖z‖ R) hea (x := ι z)
      (by linarith : a ≤ max ‖ι z‖ R)
    linarith [ht.pos]
  obtain ⟨p, hp⟩ : ∃ p, d = j + 1 + p := ⟨d - (j + 1), by omega⟩
  have hpe : Even p := by
    obtain ⟨b, hb⟩ := hd
    obtain ⟨b', hb'⟩ := hj
    exact ⟨b - b', by omega⟩
  obtain ⟨h₁, hf₁⟩ := quadIndex_tube_eq_zero (h := h.toEquiv) (p := p) (r := r) hJ hi hR.le
    (fun s q hq => hJT s q (hR₀.trans hq)) hY ht he hσ
    (fun x hx => by rw [hfix x hx]; omega) (by obtain ⟨b, hb⟩ := hd; omega)
    (by obtain ⟨b, hb⟩ := hd; exact ⟨j + 1 - b, by omega⟩) hpe (by omega) (by omega) o hE P₁ rfl
    (hlow₁ ▸ isLowerSet_preimage_low hJ ht hea hδ hδσ) hm
  -- the end
  let P₂ := (c.piece hF).comap κ (endMap T (a + 2)) hc₂ hK₂
  let U : Set S := {s | f s < δ}
  have hU : IsOpen U := isOpen_lt hf.continuous continuous_const
  have hUT : U ∪ T ⁻¹' U = univ := eq_univ_of_forall fun s => by
    by_cases hs : f s < δ
    · exact .inl hs
    · refine .inr ?_
      change f (T s) < δ
      rw [hfT]
      linarith
  have hκn (z : S × Ioi (a + 2)) : max ‖κ z‖ R = z.2 := by
    have h₁ : a + 2 < z.2 := z.2.2
    rw [norm_endEmbedding h.toHomeomorph ha, max_eq_left (by linarith)]
  have hκl (z : S × Ioi (a + 2)) : κ z ∈ ht.low (fun z => max ‖z‖ R) a δ ↔
      f z.1 < δ ∧ (z.2 : ℝ) < a + 3 := by
    have h₁ : a + 2 < z.2 := z.2.2
    rw [ht.mem_low_iff_of_le hea hδσ.le (by rw [hκn]; linarith), hκn]
    exact and_congr_left' (by rw [← hφe z.1 z.2 (by linarith)]; rfl)
  have hκf (z : S × Ioi (a + 2)) : κ z ∈ c.fin ↔ a + 4 < z.2 := by
    rw [← hκn z]
    rfl
  have hlow₂ : P₂.low = endLow (a + 2) U (a + 3) (a + 4) :=
    Set.ext fun z => or_congr (hκl z) (hκf z)
  have hup₂ : P₂.up = endLow (a + 2) (T ⁻¹' U) (a + 3) (a + 4) := by
    refine Set.ext fun z => or_congr ?_ (hκf z)
    have h₁ := hκl (endMap T (a + 2) z)
    rw [hc₂ z] at h₁
    exact h₁
  obtain ⟨s₀⟩ : Nonempty (USph ((j + 1) + (j + 1) + 1)) := inferInstance
  have : Nonempty S := ⟨h.symm s₀⟩
  have h₂ := quadIndex_end_ne_zero hj T hU hUT
    (fun ev hev => (hI δ hδ (min_le_right _ _) hU hUT ev hev).2) (o.comap hκ) hE (by linarith)
    (by linarith) P₂ rfl hlow₂ hup₂ hm
  have hf₂ : FiniteDimensional ℝ (PairH ℝ (S × Ioi (a + 2)) P₂.low (j + 1 + 1)) := by
    obtain ⟨ev, hev⟩ : ∃ ev : AbsH ℝ S ((j + 1) + (j + 1) + 1) →ₗ[ℝ] ℝ, ev ≠ 0 :=
      ⟨_, endEval_ne_zero (o.comap hκ) hE (by linarith : a + 2 < a + 3)
        (by linarith : a + 3 < a + 4)⟩
    have := (hI δ hδ (min_le_right _ _) hU hUT ev hev).1
    rw [hlow₂]
    exact finiteDimensional_pairH_endLow (by linarith) (by linarith) j
  have hf₁' : FiniteDimensional ℝ (PairH ℝ _ (ι ⁻¹' c.lowFin) (j + 1 + 1)) := hf₁
  have hf₂' : FiniteDimensional ℝ (PairH ℝ _ (κ ⁻¹' c.lowFin) (j + 1 + 1)) := hf₂
  have := c.finiteDimensional_part (k := ℝ) hι hκ hpart hdisj (j + 1)
  have h₃ := c.quadIndex_eq_add o hE hm (hj.add_one.add_one) hF hJe ho
    (hD δ hδ hδσ (min_le_left _ _) ℝ (j + 1 + 1)) hι hκ hpart hdisj hc₁ hc₂ hK₁ hK₂
  rw [quadIndex_eq_zero_of_subsingleton] at h₃
  have h₄ := h₃.trans (congrArg (· + _) h₁)
  rw [zero_add] at h₄
  exact h₂ h₄.symm

end Main

end TopComb.InvolutionInfiniteOrder
