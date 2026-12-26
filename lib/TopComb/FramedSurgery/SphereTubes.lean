module

public import TopComb.FramedSurgery.Operation
public import TauCeti.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section

/-!
# Tubes from maps with injective derivative

* `TopComb.FramedSurgery.exists_euclidean_retraction`: a compact subset of a manifold has a
  neighbourhood that is a smooth retract of an open subset of a Euclidean space;
* `TopComb.FramedSurgery.exists_isSphereTube`: a smooth map of a neighbourhood of `Sⁱ × 0` in
  `Sⁱ × ℝˡ⁺¹` to a manifold of the same dimension that is injective on `Sⁱ × 0`, with injective
  derivatives there, is a tube after the fibres are shrunk.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric Module TopologicalSpace

open scoped ContDiff Manifold EuclideanSpace

namespace TopComb.FramedSurgery

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Euclidean neighbourhood retracts.** A compact subset `K` of a manifold has an open
neighbourhood `N` with smooth maps `e : N → ℝᵐ` and `r : O → U`, `O ⊆ ℝᵐ` open, with `r ∘ e = 1`,
for a given open neighbourhood `U` of `K`. -/
theorem exists_euclidean_retraction {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hne : K.Nonempty) :
    ∃ (m : ℕ) (e : X → EuclideanSpace ℝ (Fin m)) (r : EuclideanSpace ℝ (Fin m) → X) (N : Set X)
      (O : Set (EuclideanSpace ℝ (Fin m))), IsOpen N ∧ K ⊆ N ∧ IsOpen O ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ e N ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ r O ∧
        (∀ x ∈ N, e x ∈ O ∧ r (e x) = x) ∧ ∀ z ∈ O, r z ∈ U := by
  obtain ⟨W, hW, -, m, ⟨e⟩⟩ := hK.exists_opens_nonempty_smoothEmbedding_euclidean (I := 𝓘(ℝ, E))
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty W := ⟨⟨x₀, hW hx₀⟩⟩
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨O, hO, heO, -, r, hr, hre⟩ := e.exists_contMDiffOn_retraction isOpen_univ
    (subset_univ _)
  let r' : EuclideanSpace ℝ (Fin m) → X := fun z ↦ r z
  have hr' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ r' O :=
    contMDiff_subtype_val.comp_contMDiffOn hr
  let e' : X → EuclideanSpace ℝ (Fin m) := extend Subtype.val e fun _ ↦ 0
  have he' : ∀ x : W, e' x = e x := fun x ↦ Subtype.val_injective.extend_apply _ _ x
  refine ⟨m, e', r', W ∩ U, O ∩ r' ⁻¹' U, W.isOpen.inter hU, subset_inter hW hKU,
    hr'.continuousOn.isOpen_inter_preimage hO hU, ?_, hr'.mono inter_subset_left, ?_,
    fun z hz ↦ hz.2⟩
  · rintro x ⟨hx, -⟩
    refine ((contMDiffAt_subtype_iff (U := W) (x := ⟨x, hx⟩)).1 ?_).contMDiffWithinAt
    exact (e.contMDiff ⟨x, hx⟩).congr_of_eventuallyEq (.of_forall he')
  · rintro x ⟨hx, hxU⟩
    have h1 : r' (e' x) = x := (congrArg r' (he' ⟨x, hx⟩)).trans
      (congrArg Subtype.val (hre ⟨x, hx⟩))
    refine ⟨⟨?_, ?_⟩, h1⟩
    · rw [he' ⟨x, hx⟩]
      exact heO (mem_range_self _)
    · change r' (e' x) ∈ U
      rwa [h1]

variable {i l : ℕ}

/-- The map `(x, b) ↦ (x, ρ(b))` for the diffeomorphism `ρ : ℝˡ⁺¹ → {‖b‖ < ε}`. -/
def fibreShrink (i l : ℕ) (ε : ℝ) (p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))) :
    UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) :=
  (p.1, OpenPartialHomeomorph.univBall 0 ε p.2)

theorem fibreShrink_mem {ε : ℝ} (hε : 0 < ε)
    (p : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))) : ‖(fibreShrink i l ε p).2‖ < ε := by
  have h1 := (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin (l + 1))) ε).map_source
    (x := p.2) (by simp)
  rw [OpenPartialHomeomorph.univBall_target _ hε] at h1
  exact mem_ball_zero_iff.1 h1

theorem fibreShrink_zero (ε : ℝ) (x : UnitSphere i) : fibreShrink i l ε (x, 0) = (x, 0) :=
  Prod.ext rfl (OpenPartialHomeomorph.univBall_apply_zero _ _)

theorem injective_fibreShrink (ε : ℝ) : Injective (fibreShrink i l ε) := by
  intro p q h
  have h1 : (fibreShrink i l ε p).1 = (fibreShrink i l ε q).1 := congrArg Prod.fst h
  have h2 : (fibreShrink i l ε p).2 = (fibreShrink i l ε q).2 := congrArg Prod.snd h
  exact Prod.ext h1 ((OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin (l + 1))) ε).injOn
    (by simp) (by simp) h2)

theorem isLocalDiffeomorph_fibreShrink {ε : ℝ} (hε : 0 < ε) :
    IsLocalDiffeomorph ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))))
      ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)))) ∞ (fibreShrink i l ε) := by
  let ρ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin (l + 1))) ε
  have ht : ρ.target = ball 0 ε := OpenPartialHomeomorph.univBall_target _ hε
  let Φ : PartialDiffeomorph ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))))
      ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))))
      (UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)))
      (UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))) ∞ :=
    { (PartialEquiv.refl (UnitSphere i)).prod ρ.toPartialEquiv with
      open_source := isOpen_univ.prod ρ.open_source
      open_target := isOpen_univ.prod ρ.open_target
      contMDiffOn_toFun := (contMDiff_fst.prodMk
        (OpenPartialHomeomorph.contDiff_univBall.contMDiff.comp contMDiff_snd)).contMDiffOn
      contMDiffOn_invFun := contMDiff_fst.contMDiffOn.prodMk
        ((OpenPartialHomeomorph.contDiffOn_univBall_symm (c := 0) (r := ε)).contMDiffOn.comp
          contMDiff_snd.contMDiffOn fun q hq ↦ ht ▸ hq.2) }
  exact fun p ↦ Φ.isLocalDiffeomorphAt _ _ _ ⟨trivial, by simp [ρ]⟩

/-- The derivative of the diffeomorphism `ℝˡ⁺¹ → {‖b‖ < ε}` at zero is the multiplication by
`ε`. -/
theorem hasFDerivAt_univBall_zero {ε : ℝ} (hε : 0 < ε) :
    HasFDerivAt (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin (l + 1))) ε)
      (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (l + 1)))) 0 := by
  have h1 : ⇑(OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin (l + 1))) ε) =
      fun b ↦ (ε * (√(1 + ‖b‖ ^ 2))⁻¹) • b := by
    funext b
    rw [OpenPartialHomeomorph.univBall, dite_eq_left hε]
    change ε • ((√(1 + ‖b‖ ^ 2))⁻¹ • b) + 0 = _
    rw [add_zero, smul_smul]
  have h2 : DifferentiableAt ℝ (fun b : EuclideanSpace ℝ (Fin (l + 1)) ↦
      ε * (√(1 + ‖b‖ ^ 2))⁻¹) 0 := by
    have h3 : DifferentiableAt ℝ (fun b : EuclideanSpace ℝ (Fin (l + 1)) ↦ 1 + ‖b‖ ^ 2) 0 :=
      (differentiableAt_id.norm_sq ℝ).const_add _
    exact ((h3.sqrt (by simp)).inv (by simp)).const_mul _
  rw [h1]
  refine (h2.hasFDerivAt.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin (l + 1))))).congr_fderiv ?_
  ext1 z
  simp

/-- **Tubes from maps with injective derivative.** Let `φ₀` be a smooth map of a neighbourhood of
`Sⁱ × 0` in `Sⁱ × ℝˡ⁺¹` to a manifold of dimension `i + l + 1` that is injective on `Sⁱ × 0` and has
injective derivatives there. For small `ε > 0` the map `(x, b) ↦ φ₀(x, ρ(b))`,
`ρ : ℝˡ⁺¹ → {‖b‖ < ε}`, is a tube. Its image has compact closure in a given neighbourhood of
`φ₀(Sⁱ × 0)`. -/
theorem exists_isSphereTube (hE : finrank ℝ E = i + l + 1)
    {φ₀ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → X}
    {Ω : Set (UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)))} (hΩ : IsOpen Ω)
    (hφ : ContMDiffOn ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)))) 𝓘(ℝ, E) ∞ φ₀ Ω)
    (h₀ : ∀ x, (x, 0) ∈ Ω) (hi : Injective fun x ↦ φ₀ (x, 0))
    (hd : ∀ x, Injective (mfderiv ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)))) 𝓘(ℝ, E) φ₀
      (x, 0))) {U : Set X} (hU : IsOpen U) (hφU : ∀ x, φ₀ (x, 0) ∈ U) :
    ∃ ε > 0, IsSphereTube (E := E) (φ₀ ∘ fibreShrink i l ε) ∧
      ∃ K, IsCompact K ∧ K ⊆ U ∧ range (φ₀ ∘ fibreShrink i l ε) ⊆ K := by
  let Z : Set (UnitSphere i × EuclideanSpace ℝ (Fin (l + 1))) := univ ×ˢ {0}
  have hZ : IsCompact Z := isCompact_univ.prod isCompact_singleton
  have hZ' : ∀ p ∈ Z, p = (p.1, 0) := fun p hp ↦ Prod.ext rfl hp.2
  have hloc : ∀ p ∈ Z, IsLocalDiffeomorphAt ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))))
      𝓘(ℝ, E) ∞ φ₀ p := by
    intro p hp
    rw [hZ' p hp]
    refine isLocalDiffeomorphAt_of_injective_mfderiv hφ hΩ (h₀ _) ?_ (by simp) (hd _) ?_
    · exact BoundarylessManifold.isInteriorPoint
    · rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hE]
      ring
  have hinj : InjOn φ₀ Z := fun p hp q hq h ↦ by
    rw [hZ' p hp, hZ' q hq] at h ⊢
    exact Prod.ext (hi h) rfl
  obtain ⟨A, hA, hZA, hAi, hAd⟩ := hinj.exists_isOpen_superset_isLocalDiffeomorphOn hZ hloc
  have hV := hφ.continuousOn.isOpen_inter_preimage hΩ hU
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin (l + 1))))) (hA.inter hV)
    (fun p hp ↦ ⟨hZA hp, by rw [hZ' p hp]; exact ⟨h₀ _, hφU _⟩⟩)
  obtain ⟨ε, hε, hεv⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hv.mem_nhds (h0v (mem_singleton _)))
  have hsub : (univ : Set (UnitSphere i)) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin (l + 1))) ε ⊆
      A ∩ (Ω ∩ φ₀ ⁻¹' U) := fun p hp ↦ huv ⟨hu trivial, hεv hp.2⟩
  have hmem : ∀ p, fibreShrink i l ε p ∈ (univ : Set (UnitSphere i)) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin (l + 1))) ε := fun p ↦
    ⟨trivial, mem_closedBall_zero_iff.2 (fibreShrink_mem hε p).le⟩
  have hl : IsLocalDiffeomorph ((𝓡 i).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)))) 𝓘(ℝ, E) ∞
      (φ₀ ∘ fibreShrink i l ε) := fun p ↦
    (isLocalDiffeomorph_fibreShrink hε p).comp _ _ (hAd ⟨_, (hsub (hmem p)).1⟩)
  refine ⟨ε, hε, ⟨.of_continuous_injective_isOpenMap hl.contMDiff.continuous
    (fun p q h ↦ injective_fibreShrink ε (hAi (hsub (hmem p)).1 (hsub (hmem q)).1 h))
      hl.isOpenMap, hl⟩, φ₀ '' (univ ×ˢ closedBall 0 ε), ?_, ?_, ?_⟩
  · exact (isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (hφ.continuousOn.mono fun p hp ↦ (hsub hp).2.1)
  · rintro _ ⟨p, hp, rfl⟩
    exact (hsub hp).2.2
  · rintro _ ⟨p, rfl⟩
    exact mem_image_of_mem _ (hmem p)

end TopComb.FramedSurgery
