module

public import TopComb.NormalFieldCuts.BoundaryTerm
public import TopComb.InvolutionInvariant.StratumVanishing
public import TopComb.InvolutionInvariant.TubeValues

@[expose] public section

/-!
# The functionals of the tubes of the zero set

The index of an involution is a sum of the indices of the parts `Yₚ` of the zero set of a normal
field, for the functionals of the tubes of `Yₚ`. These functionals have the signs of the induced
orientation of `Yₚ` (`TopComb.InvolutionInvariant.hasFamilySigns_rankTube`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.NormalFieldCuts TopComb.OddFunctionTubes
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup
open scoped InnerProductSpace

namespace TopComb.InvolutionInvariant

section Tube

variable {E X V V₁ G₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V₁]
  [InnerProductSpace ℝ V₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] {S : X → X}
  {η : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} {h k : X → V₁} {n d q r : ℕ} {Y : Set X} {Z : Set V}
  [CompactSpace Z] [ChartedSpace G₁ Z] {P : C(Z, V →L[ℝ] V)} {ρ : ℝ}
  [ChartedSpace E (doubleTube P ρ)] {ι : C(doubleTube P ρ, X)} {G : X → V × V × V}

variable (G₁) in
include G₁ in
/-- **The functional of a tube has the signs of the induced orientation**, for a class `Ω` that is
locally of the form `Θ_u ⌣ Θ_w`. The tube is described as in `exists_normalCoordinates`. -/
theorem hasFamilySigns_tube (e₀ : Z ≃ₜ Y) (hι : IsOpenEmbedding ι)
    (hG : ∀ z, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V × V × V) 1 G (ι z))
    (hGι : ∀ z, G (ι z) = (z.1.1.1, z.1.2.1, z.1.2.2)) (hρ : 0 < ρ)
    (hι₀ : ∀ (z : Z) (hz : (z, 0, 0) ∈ doubleTube P ρ), ι ⟨_, hz⟩ = e₀ z)
    (hS : ∀ z, ι (tubeSwap P ρ z) = S (ι z))
    (hSm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ S) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V₁) ∞ h)
    (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V₁) ∞ k) (hhS : ∀ x, h (S x) = h x) (hkS : ∀ x, k (S x) = -k x)
    (hh₀ : ∀ y ∈ Y, h y = 0) (H : ∀ y ∈ Y, ∀ᶠ x in 𝓝 y,
      4 * ⟪h x, k x⟫_ℝ = ⟪(G x).2.2, (G x).2.2⟫_ℝ - ⟪(G x).2.1, (G x).2.1⟫_ℝ)
    (hhk : ∀ y ∈ Y, ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) S y v : E) = v →
      mvfderiv 𝓘(ℝ, E) h y v = mvfderiv 𝓘(ℝ, E) k y (fieldDeriv 𝓘(ℝ, E) η y v))
    (hki : ∀ y ∈ Y, ∀ b : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) S y b : E) = -b →
      mvfderiv 𝓘(ℝ, E) k y b = 0 → b = 0)
    (hY : IsRegularZeroSet 𝓘(ℝ, E) S η Y) (hYq : Y ⊆ stratum 𝓘(ℝ, E) S q)
    (hP : ∀ z v, P z (P z v) = P z v)
    (hPq : ∀ z, finrank ℝ (P z : V →ₗ[ℝ] V).range = q)
    (o : HomologicalOrientation X E (n + 1)) (hn : finrank ℝ E = n + 1)
    (hr : finrank ℝ (EuclideanSpace ℝ (Fin q)) = r)
    {Ω : PairH ℝ (doubleTube P ρ) (tubeCompl P ρ) (r + r)}
    (hΩ : ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      ∃ Θ : PairH ℝ (imageBundle (P.comp (inclMap U))) (imageBundleCompl (P.comp (inclMap U))) r,
        IsNonzeroOnFibres (EuclideanSpace ℝ (Fin q)) Θ ∧
          pairPull (tubeMap P ρ (inclMap U)) (mapsTo_tubeMap _) _ Ω = tubeClass ρ Θ)
    (h₂ : d + (r + r) = n + 1) (h₃ : d + (q + q) = n + 1) :
    HasFamilySigns S η (pointFunctional o hn) h₃
      (orientedFunctional (o.comap hι) hn hρ Ω h₂ ∘ₗ absPull (e₀ : C(Z, Y)) d) := by
  obtain rfl : q = r := finrank_euclideanSpace_fin.symm.trans hr
  intro y
  obtain ⟨D, U, L, j, κ, hκj, hκ, hPκ, hL, hU, hyU, hUj, hdom, hD, hDc⟩ :=
    exists_normalCoordinates e₀ hι hG hGι hρ hι₀ hS hSm hh hk hhS hkS hh₀ H hhk hki hY hYq hP hPq y
  obtain ⟨U₁, hU₁, hyU₁, Θ, hΘ, hΩΘ⟩ := hΩ (e₀.symm y)
  have hz₀ : (e₀.symm y, 0, 0) ∈ doubleTube P ρ :=
    ⟨map_zero _, map_zero _, by simpa using pow_pos hρ 2⟩
  obtain ⟨Θ₀, hΘ₀, key⟩ := exists_localValue_tube G₁ e₀ hι hρ hz₀
    ((hι₀ _ _).trans (congrArg _ (e₀.apply_symm_apply y))) hP D hκj hκ hPκ hL hU hyU hUj hdom hD hDc
    o hn Ω h₂ hU₁ hyU₁ hΘ hΩΘ
  exact ⟨D, Θ₀, 1, hΘ₀, one_pos, fun α ↦ (key α).trans (one_mul _).symm⟩

end Tube

/-- The charts of `B` on a homeomorphic space `A`. -/
@[reducible] def chartedSpaceOfHomeomorph (G : Type) {A B : Type} [TopologicalSpace G]
    [TopologicalSpace A] [TopologicalSpace B] [ChartedSpace G B] (e : A ≃ₜ B) :
    ChartedSpace G A where
  atlas := range fun y ↦ e.toOpenPartialHomeomorph.trans (chartAt G (e y))
  chartAt y := e.toOpenPartialHomeomorph.trans (chartAt G (e y))
  mem_chart_source y := ⟨mem_univ _, mem_chart_source G (e y)⟩
  chart_mem_atlas y := mem_range_self y

section Parts

variable {l : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (l + 1 + 1)) W]
  [IsManifold (𝓡∂ (l + 1 + 1)) ∞ W] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1))) X] [IsManifold (𝓡 (l + 1 + 1)) ∞ X]
  {M : Type} [TopologicalSpace M] {T : C(W, W)} {S : X → X} {e : X → W} {c : ClosedCollar W M}
  {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (l + 1 + 1)) x} {η : ∀ x : X, TangentSpace (𝓡 (l + 1 + 1)) x}
  {g : M → ℝ} {q d r : ℕ}

variable (hX : IsInterior (l + 1) T S e)
  (hr : ∀ x, mfderiv (𝓡 (l + 1 + 1)) (𝓡∂ (l + 1 + 1)) e x (η x) = ξ₁ (e x))
  (hsm : ContMDiff (𝓡∂ (l + 1 + 1)) (𝓡∂ (l + 1 + 1)) ∞ T)
  (hξ : IsNormalField (𝓡∂ (l + 1 + 1)) T ξ₁) (hη : IsNormalField (𝓡 (l + 1 + 1)) S η)
  (ht : IsTransverseField (𝓡∂ (l + 1 + 1)) T ξ₁)

include hX hr hsm hξ hη ht

/-- **The functional of the tube of a part of the zero set has the signs of the induced
orientation.** Here `Y` is the part of rank `q` of the zero set, `Ω` is a class of the tube of
`ν ⊕ ν` that is locally of the form `Θ_u ⌣ Θ_w`. -/
theorem hasFamilySigns_rankTube (D : AdaptedTube T S e c ξ₁ g) {ρ : ℝ} (hρ : 0 < ρ)
    (hρD : 4 * ρ ^ 2 ≤ D.ρ ^ 2) {Y : Set X}
    (hY : Y = e ⁻¹' zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ∩ stratum (𝓡 (l + 1 + 1)) S q)
    (e₀ : D.rankPart q ≃ₜ Y) (he₀ : ∀ z, D.θ (e₀ z) = z) [CompactSpace (D.rankPart q)]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) (D.rankPart q)]
    [ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1))) (D.rankTube q ρ)]
    {Ω : PairH ℝ (D.rankTube q ρ) (tubeCompl _ ρ)
      (finrank ℝ (EuclideanSpace ℝ (Fin q)) + finrank ℝ (EuclideanSpace ℝ (Fin q)))}
    (hΩ : IsLocalSquare (EuclideanSpace ℝ (Fin q)) Ω) {ι : C(D.rankTube q ρ, X)}
    (hι : IsOpenEmbedding ι)
    (hιt : ∀ z : D.rankTube q ρ,
      ι z = D.tube (partPoint D.continuousOn (D.rankPart_subset q) z))
    (o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (l + 1 + 1))) (l + 1 + 1))
    (h₂ : d + (finrank ℝ (EuclideanSpace ℝ (Fin q)) + finrank ℝ (EuclideanSpace ℝ (Fin q))) =
      l + 1 + 1) (h : d + (q + q) = l + 1 + 1) :
    HasFamilySigns S η (pointFunctional o finrank_euclideanSpace_fin) h
      (orientedFunctional (o.comap hι) finrank_euclideanSpace_fin hρ Ω h₂ ∘ₗ
        absPull (e₀ : C(D.rankPart q, Y)) d) := by
  obtain ⟨N, a, b, P, hP⟩ := D.exists_pair
  have hYz : Y ⊆ zeroSet (𝓡 (l + 1 + 1)) S η := by
    rw [zeroSet_interior hX hr, hY]
    exact inter_subset_left
  have hball (z : D.rankTube q ρ) : partPoint D.continuousOn (D.rankPart_subset q) z ∈
      ballBundle _ _ D.ρ :=
    (fstSq_add_sndSq_partPoint D.continuousOn (D.rankPart_subset q) z).trans_le
      (by nlinarith [sq_nonneg ρ])
  have hopen : IsOpen (D.tube '' ballBundle _ _ D.ρ) :=
    D.isNormalTube.isOpen_image _ subset_rfl (isOpen_ballBundle _)
  have hG (z) : ContMDiffAt (𝓡 (l + 1 + 1))
      𝓘(ℝ, DoubleSpace D.n × DoubleSpace D.n × DoubleSpace D.n) 1 D.coord (ι z) := by
    have h₁ : ι z ∈ D.tube '' ballBundle _ _ D.ρ := hιt z ▸ mem_image_of_mem _ (hball z)
    exact (D.isNormalTube.smooth_inv.contMDiffAt (hopen.mem_nhds h₁)).of_le (by simp)
  have hGι (z) : D.coord (ι z) = (z.1.1.1, z.1.2.1, z.1.2.2) := by
    rw [hιt]
    exact D.isNormalTube.left_inv _ (hball z)
  have hι₀ (z : D.rankPart q) (hz : (z, 0, 0) ∈ D.rankTube q ρ) : ι ⟨_, hz⟩ = e₀ z := by
    refine D.isSmoothEmbedding.isEmbedding.injective ?_
    rw [hιt, he₀]
    exact D.isNormalTube.apply_zero ⟨z, D.rankPart_subset _ z.2⟩
  have hS (z) : ι (tubeSwap _ ρ z) = S (ι z) := by
    rw [hιt, hιt]
    exact D.isNormalTube.apply_swap _ (hball z)
  have ha₀ (y) (hy : y ∈ Y) : (a ∘ e) y = 0 := by
    have h₁ : e y ∈ zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ := (hY.subset hy).1
    exact (P.fst_eq _ h₁.1).trans (by rw [h₁.2]; exact map_zero _)
  have H (y) (hy : y ∈ Y) : ∀ᶠ x in 𝓝 y, 4 * ⟪(a ∘ e) x, (b ∘ e) x⟫_ℝ =
      ⟪(D.coord x).2.2, (D.coord x).2.2⟫_ℝ - ⟪(D.coord x).2.1, (D.coord x).2.1⟫_ℝ := by
    have h₁ : e y ∈ zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ := (hY.subset hy).1
    have h₂ : y ∈ D.tube '' ballBundle _ _ D.ρ :=
      ⟨zeroTotal ⟨D.θ y, y, h₁, rfl⟩, zeroTotal_mem_ballBundle _ D.isNormalTube.pos,
        D.isSmoothEmbedding.isEmbedding.injective (D.isNormalTube.apply_zero _)⟩
    filter_upwards [hopen.mem_nhds h₂,
      hX.isOpenEmbedding.continuous.continuousAt.eventually (hP _ h₁)] with x hx hx'
    obtain ⟨p, hp, rfl⟩ := hx
    rw [D.isNormalTube.left_inv p hp, comp_apply, comp_apply, ← hx', real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    have h₃ : D.f (e (D.tube p)) = _ := D.isNormalTube.apply_eq p hp
    rw [h₃]
    ring
  refine hasFamilySigns_tube (EuclideanSpace ℝ (Fin d)) (h := a ∘ e) (k := b ∘ e) (G := D.coord) e₀
    hι hG hGι hρ hι₀ hS hX.contMDiff_invol (P.contMDiff_fst.comp hX.contMDiff)
    (P.contMDiff_snd.comp hX.contMDiff) (fun x ↦ ?_) (fun x ↦ ?_) ha₀ H (fun y hy v hv ↦ ?_)
    (fun y hy v hv hv₀ ↦ ?_) (isRegularZeroSet_interior hX hr hsm hξ hη ht hYz)
    (hY.subset.trans inter_subset_right)
    (fun z v ↦ DFunLike.congr_fun (D.normalProj_rankPart hX z.2).1 v)
    (fun z ↦ (D.normalProj_rankPart hX z.2).2) o _ rfl hΩ h₂ h
  · rw [comp_apply, hX.apply_invol, P.fst_invol, comp_apply]
  · rw [comp_apply, hX.apply_invol, P.snd_invol, comp_apply]
  · have h₁ : e y ∈ zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ := (hY.subset hy).1
    have hy₀ : y ∈ zeroSet (𝓡 (l + 1 + 1)) S η := hYz hy
    refine (hX.mvfderiv_comp P.contMDiff_fst y v).trans ((P.mvfderiv_fst _ h₁ _
      ((hX.mfderiv_invol hsm hy₀.1 v).symm.trans (congrArg _ hv))).trans ?_)
    refine Eq.trans ?_ (hX.mvfderiv_comp P.contMDiff_snd y _).symm
    exact congrArg (mvfderiv (𝓡∂ (l + 1 + 1)) b (e y)) (fieldDeriv_related (hX.contMDiff _)
      (hη.contMDiff _) (hξ.contMDiff _) (.of_forall hr) hy₀.2 v).symm
  · have hy₀ : y ∈ zeroSet (𝓡 (l + 1 + 1)) S η := hYz hy
    refine (hX.bijective_mfderiv y).1 (Eq.trans ?_ (map_zero _).symm)
    exact P.injective _ (hX.invol_eq_iff.1 hy₀.1) _ ((hX.mfderiv_invol hsm hy₀.1 v).symm.trans
      ((congrArg _ hv).trans (map_neg (mfderiv (𝓡 (l + 1 + 1)) (𝓡∂ (l + 1 + 1)) e y) v)))
      ((hX.mvfderiv_comp P.contMDiff_snd y v).symm.trans hv₀)

omit [IsManifold (𝓡 (l + 1 + 1)) ∞ X] hr hsm hξ hη ht in
/-- The functional of the tube of a part of the zero set is not zero on the nonzero classes of the
points. -/
theorem rankTube_toAbs_ne_zero (D : AdaptedTube T S e c ξ₁ g) {ρ : ℝ} (hρ : 0 < ρ) {Y : Set X}
    (e₀ : D.rankPart q ≃ₜ Y) (he₀ : ∀ z, D.θ (e₀ z) = z) [CompactSpace (D.rankPart q)]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) (D.rankPart q)]
    [ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1))) (D.rankTube q ρ)]
    {Ω : PairH ℝ (D.rankTube q ρ) (tubeCompl _ ρ)
      (finrank ℝ (EuclideanSpace ℝ (Fin q)) + finrank ℝ (EuclideanSpace ℝ (Fin q)))}
    (hΩ : IsLocalSquare (EuclideanSpace ℝ (Fin q)) Ω) {ι : C(D.rankTube q ρ, X)}
    (hι : IsOpenEmbedding ι)
    (hιt : ∀ z : D.rankTube q ρ,
      ι z = D.tube (partPoint D.continuousOn (D.rankPart_subset q) z))
    (o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (l + 1 + 1))) (l + 1 + 1))
    (h₂ : d + (finrank ℝ (EuclideanSpace ℝ (Fin q)) + finrank ℝ (EuclideanSpace ℝ (Fin q))) =
      l + 1 + 1) (hd : d ≠ 1) (hq : q ≠ 1) (y : Y) (α : PairH ℝ Y {y}ᶜ d) (hα : α ≠ 0) :
    (orientedFunctional (o.comap hι) finrank_euclideanSpace_fin hρ Ω h₂ ∘ₗ
        absPull (e₀ : C(D.rankPart q, Y)) d) (toAbs _ d α) ≠ 0 := by
  refine orientedFunctional_toAbs_ne_zero (EuclideanSpace ℝ (Fin d)) finrank_euclideanSpace_fin hd
    hq e₀ hι hρ (fun z hz ↦ ?_)
    (fun z v ↦ DFunLike.congr_fun (D.normalProj_rankPart hX z.2).1 v)
    (fun z ↦ (D.normalProj_rankPart hX z.2).2) o _ rfl hΩ h₂ y hα
  refine D.isSmoothEmbedding.isEmbedding.injective ?_
  rw [hιt, he₀]
  exact D.isNormalTube.apply_zero ⟨z, D.rankPart_subset _ z.2⟩

omit [T2Space X] [IsManifold (𝓡 (l + 1 + 1)) ∞ X] hr hξ hη ht in
/-- The part of rank `q` of the zero set in the Euclidean space is the part in `X`. -/
theorem exists_homeomorph_rankPart (D : AdaptedTube T S e c ξ₁ g) (q : ℕ) :
    ∃ e₀ : D.rankPart q ≃ₜ (e ⁻¹' (zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ∩
      stratum (𝓡∂ (l + 1 + 1)) T q) : Set X), ∀ z, D.θ (e₀ z) = z := by
  obtain ⟨e₀, he₀⟩ := exists_homeomorph_image D.isRetraction
    D.isSmoothEmbedding.contMDiff.continuous
    (e ⁻¹' (zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ∩ stratum (𝓡∂ (l + 1 + 1)) T q))
  have h : D.rankPart q = D.θ '' (e ⁻¹' (zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ∩
      stratum (𝓡∂ (l + 1 + 1)) T q)) := by
    rw [preimage_inter, ← stratum_interior hX hsm]
    rfl
  exact ⟨(Homeomorph.setCongr h).trans e₀, fun z ↦ he₀ _⟩

omit [T2Space X] hr hξ hη ht in
/-- **The parts of the zero set are closed manifolds** of the dimension `d = dim W - 2q`. -/
theorem compactSpace_zeroPart (D : AdaptedTube T S e c ξ₁ g) (q : ℕ)
    (hYe : zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ⊆ range e) :
    CompactSpace ↥(zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ∩ stratum (𝓡∂ (l + 1 + 1)) T q) ∧
      ∀ d, d + (q + q) = l + 1 + 1 → Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
        ↥(zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ∩ stratum (𝓡∂ (l + 1 + 1)) T q)) := by
  obtain ⟨e₀, -⟩ := exists_homeomorph_rankPart hX hsm D q
  let e₁ := e₀.trans (interiorHomeomorph hX.isOpenEmbedding (inter_subset_left.trans hYe))
  have : CompactSpace (D.rankPart q) := isCompact_iff_compactSpace.1 (D.isCompact_rankPart hX q)
  refine ⟨e₁.compactSpace, fun d hd ↦ ?_⟩
  choose P hP using fun y : D.rankPart q ↦
    D.exists_isSubsetParam_rankPart hX (q := q) (d := d) (by omega) y y.2
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (D.rankPart q) :=
    { atlas := range fun y ↦ (P y).symm
      chartAt y := (P y).symm
      mem_chart_source y := by
        have h₁ := (P y).map_source (hP y).zero_mem
        rwa [Subtype.ext (hP y).apply_zero] at h₁
      chart_mem_atlas y := mem_range_self y }
  exact ⟨chartedSpaceOfHomeomorph _ e₁.symm⟩

/-- **The functional of the tube on the cohomology of the part of the zero set in** `W`: it has the
signs of the orientation induced by the class `w`, it is not zero on the nonzero classes of the
points, and it has the index of the functional of the tube. This index is zero if the part `F` of
the fixed set has the cohomology `Hᵈ(F; ℝ) = 0`. In the interior `X` there is a functional `ψ` with
the signs of the induced orientation. -/
theorem exists_hasInducedSigns_rankTube [CompactSpace W] [T2Space W]
    [ChartedSpace (EuclideanSpace ℝ (Fin (l + 1))) M] {τ : M → M} {i : M → W} (hT : Involutive T)
    (hc : IsSmoothCollar (𝓡∂ (l + 1 + 1)) (𝓡 (l + 1)) T τ i c) (hce : range e = {x | 0 < c.dist x})
    (D : AdaptedTube T S e c ξ₁ g) {ρ : ℝ} (hρ : 0 < ρ) (hρD : 4 * ρ ^ 2 ≤ D.ρ ^ 2)
    (hYe : zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ⊆ range e) [CompactSpace (D.rankPart q)]
    [ChartedSpace (EuclideanSpace ℝ (Fin (l + 1 + 1))) (D.rankTube q ρ)]
    {Ω : PairH ℝ (D.rankTube q ρ) (tubeCompl _ ρ)
      (finrank ℝ (EuclideanSpace ℝ (Fin q)) + finrank ℝ (EuclideanSpace ℝ (Fin q)))}
    (hΩ : IsLocalSquare (EuclideanSpace ℝ (Fin q)) Ω) {ι : C(D.rankTube q ρ, X)}
    (hι : IsOpenEmbedding ι)
    (hιt : ∀ z, ι z = D.tube (partPoint D.continuousOn (D.rankPart_subset q) z))
    {w : PairHomology W ((𝓡∂ (l + 1 + 1)).boundary W) (l + 1 + 1)}
    {o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (l + 1 + 1))) (l + 1 + 1)}
    {hA : ∀ x, e x ∉ (𝓡∂ (l + 1 + 1)).boundary W}
    (ho : IsRestrictedOrientation hX.isOpenEmbedding hA w o)
    (h₂ : d + (finrank ℝ (EuclideanSpace ℝ (Fin q)) + finrank ℝ (EuclideanSpace ℝ (Fin q))) =
      l + 1 + 1) (h : d + (q + q) = l + 1 + 1) :
    ∃ φ : AbsH ℝ ↥(zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ∩ stratum (𝓡∂ (l + 1 + 1)) T q) d →ₗ[ℝ] ℝ,
      HasInducedSigns T ξ₁ w h φ ∧
      (d ≠ 1 → q ≠ 1 → ∀ y, ∀ α : PairH ℝ _ {y}ᶜ d, α ≠ 0 → φ (toAbs _ d α) ≠ 0) ∧
      (∃ ψ : AbsH ℝ (e ⁻¹' (zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ∩ stratum (𝓡∂ (l + 1 + 1)) T q) : Set X) d
        →ₗ[ℝ] ℝ, HasFamilySigns S η (pointFunctional o finrank_euclideanSpace_fin) h ψ) ∧
      ∀ {k : ℕ} (hk : k + k = d), cupIndex hk φ =
        cupIndex hk (orientedFunctional (o.comap hι) finrank_euclideanSpace_fin hρ Ω h₂) ∧
          (Subsingleton (AbsH ℝ (stratum (𝓡∂ (l + 1 + 1)) T q) d) → Even k → Even q →
            cupIndex hk φ = 0) := by
  obtain ⟨e₀, he₀⟩ := exists_homeomorph_rankPart hX hsm D q
  obtain ⟨hK, hC⟩ := compactSpace_zeroPart hX hsm D q hYe
  obtain ⟨C⟩ := hC d h
  have hY : zeroSet (𝓡∂ (l + 1 + 1)) T ξ₁ ∩ stratum (𝓡∂ (l + 1 + 1)) T q ⊆ range e :=
    inter_subset_left.trans hYe
  let eY := interiorHomeomorph hX.isOpenEmbedding hY
  let _ := chartedSpaceOfHomeomorph (EuclideanSpace ℝ (Fin d)) eY
  let _ := chartedSpaceOfHomeomorph (EuclideanSpace ℝ (Fin d)) (e₀.trans eY)
  have h₁ := hasFamilySigns_rankTube hX hr hsm hξ hη ht D hρ hρD
    (by rw [preimage_inter, stratum_interior hX hsm]) e₀ he₀ hΩ hι hιt o h₂ h
  refine ⟨_, h₁.hasInducedSigns hX hr hsm hξ hη hY inter_subset_left ho,
    fun hd hq ↦ absPull_toAbs_ne_zero eY
      (rankTube_toAbs_ne_zero hX D hρ e₀ he₀ hΩ hι hιt o h₂ hd hq),
    ⟨_, h₁⟩, fun hk ↦ ?_⟩
  have h₃ := cupIndex_comp_absPull hk _ (bijective_absPull_homeomorph eY _)
    (orientedFunctional (o.comap hι) finrank_euclideanSpace_fin hρ Ω h₂ ∘ₗ absPull (e₀ : C(_, _)) d)
  exact ⟨h₃.trans (cupIndex_comp_absPull hk _ (bijective_absPull_homeomorph e₀ _) _),
    fun hF hk₂ hq ↦ h₃.trans (h₁.cupIndex_eq_zero hX hr hsm hξ hη ht hT hc hce D.pos D.lt_dist rfl
      (isCompact_iff_compactSpace.2 eY.symm.compactSpace) hF hk hk₂ hq)⟩

end Parts

end TopComb.InvolutionInvariant
