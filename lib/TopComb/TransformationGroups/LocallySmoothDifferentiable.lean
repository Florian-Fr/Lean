module

public import TopComb.TransformationGroups.LocallySmoothTube
public import TopComb.TransformationGroups.LinearSlice
public import PaperLib.Geometry.Manifold.CompactLieSlice.SliceTheorem

/-!
# Smooth actions are locally smooth

A smooth action of a compact Lie group on a smooth manifold (boundaryless, Hausdorff, second
countable) is locally smooth (G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), Chapter VI, Section 2, stated on p. 171), and so is an orthogonal action
on `ℝⁿ` (p. 171, from Corollary II.5.2).

* `isLocallySmooth_of_contMDiffSMul`: the vendored Koszul–Palais slice theorem
  (`Manifold.exists_riemannian_slice_ball`) gives, for a `G`-invariant Riemannian metric, a ball
  `B` in the normal space `W` of the orbit at `x` with `G ×_{G_x} B → M`, `[g, v] ↦ g exp_x(v)`, a
  tube; `G_x` acts on `W` by linear isometries, and `W ≅ B` equivariantly, so the tube is linear;
* `isLocallySmooth_orthogonalMulAction`: orthogonal actions of compact Lie groups on `ℝⁿ` are
  smooth, hence locally smooth; `isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup`
  states this for `TopologicalGroup.IsFiniteDimRealLieGroup`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Bundle TauCeti TauCeti.Manifold

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section Smooth

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) [IX.Boundaryless]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [CompactSpace G]
  (M : Type*) [TopologicalSpace M] [ChartedSpace HX M] [IsManifold IX ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul IG IX ∞ G M]

include IG IX

/-- **Smooth actions are locally smooth** (Bredon, *Introduction to Compact Transformation
Groups*, Chapter VI, Section 2, announced on p. 171). A smooth action of a compact Lie group `G`
on a boundaryless Hausdorff second countable smooth manifold `M` is locally smooth. -/
theorem isLocallySmooth_of_contMDiffSMul : IsLocallySmooth G M := by
  intro x
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := IG) (I' := IX) ∞
  obtain ⟨g_met, hinv⟩ := exists_invariant_contMDiffRiemannianMetric IG IX G M
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace IX y) := ⟨g_met.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle IX ∞ EX (fun y : M ↦ TangentSpace IX y) :=
    instIsContMDiffRiemannianBundle g_met
  obtain ⟨ε, hε, -, hopen, hcont, hiff⟩ := exists_riemannian_slice_ball IG IX G hinv x
  set W := (orbitTangentSubspace IG IX G x)ᗮ
  set τ := orthogonalSubrepresentation IG IX G x hinv
  let _ : MulAction (stabilizer G x) W := contRepMulAction τ
  have hτ : Continuous τ := continuous_orthogonalSubrepresentation IG IX G x hinv
  have := continuousSMul_of_contRepresentation τ hτ fun _ _ => rfl
  set r := radialBallHomeomorph W ε hε
  have hr : ∀ (h : stabilizer G x) (w : W), (r (τ h w) : W) = τ h (r w) := fun h w =>
    coe_radialBallHomeomorph_map hε (L := (τ h : W →L[ℝ] W).toLinearMap)
      (norm_orthogonalSubrepresentation_apply IG IX G x hinv h) w
  set σ : W → M := fun w => riemannianExp IX M x ((r w : W) : TangentSpace IX x) with hσdef
  have hσc : Continuous σ := hcont.comp r.continuous
  have hσ0 : σ 0 = x := by
    simp only [hσdef, r, radialBallHomeomorph_zero, ZeroMemClass.coe_zero]
    exact riemannianExp_zero (I := IX) x
  have hσsmul : ∀ (h : stabilizer G x) (w : W), (h : G) • σ w = σ (h • w) := fun h w =>
    (hiff (h : G) (r w) (r (τ h w))).mpr ⟨h.2, (hr h w).symm⟩
  set φ : TwistedProduct (stabilizer G x) W → M :=
    lift (fun g w => g • σ w) fun g h w => by rw [mul_smul, hσsmul]
  have hφmk : ∀ g w, φ (mk g w) = g • σ w := fun g w => lift_mk _ _ g w
  have hφ : IsTube φ (orbit G x) := by
    have hequi : ∀ (g' : G) z, φ (g' • z) = g' • φ z := fun g' => ind fun g w => by
      rw [smul_mk, hφmk, hφmk, mul_smul]
    refine ⟨isOrbitOfType_orbit_stabilizer x, hequi, ?_, ?_⟩
    · refine .of_continuous_injective_isOpenMap
        (continuous_lift (continuous_fst.smul (hσc.comp continuous_snd))) ?_ ?_
      · refine ind fun g w => ind fun g' w' hgw => ?_
        rw [hφmk, hφmk] at hgw
        have hc : (g'⁻¹ * g) • σ w = σ w' := by rw [mul_smul, hgw, inv_smul_smul]
        obtain ⟨hcs, hcw⟩ := (hiff (g'⁻¹ * g) (r w) (r w')).mp hc
        set c : stabilizer G x := ⟨g'⁻¹ * g, hcs⟩
        have hw' : τ c w = w' := by
          apply r.injective
          apply Subtype.ext
          rw [hr]
          exact hcw
        refine mk_eq_mk_iff.mpr ⟨c⁻¹, by simp [c], ?_⟩
        rw [← hw']
        change w = τ c⁻¹ (τ c w)
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      · intro U hU
        have hO : IsOpen ((mk' : G × W → TwistedProduct (stabilizer G x) W) ⁻¹' U) :=
          hU.preimage continuous_mk'
        have himg : φ '' U = sweptExpSliceMap IG IX G x ε ''
            ((Prod.map id r) '' (mk' ⁻¹' U)) := by
          rw [image_image]
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨z, hz, rfl⟩
            obtain ⟨g, w, rfl⟩ := mk_surjective z
            exact ⟨(g, w), hz, by rw [hφmk]; rfl⟩
          · rintro _ ⟨⟨g, w⟩, hz, rfl⟩
            exact ⟨mk g w, hz, by rw [hφmk]; rfl⟩
        rw [himg]
        exact hopen _ (((Homeomorph.refl G).prodCongr r).isOpenMap _ hO)
    · rintro _ ⟨g, rfl⟩
      exact ⟨mk g 0, by rw [hφmk, hσ0]⟩
  exact ⟨_, isLinearSlice_of_isTube rfl τ hτ (fun _ _ => rfl) hφ 0 (by rw [hφmk, one_smul, hσ0])⟩

end Smooth

section Orthogonal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  {n : ℕ}

include I

/-- An orthogonal action of a Lie group on `ℝⁿ` is smooth. -/
theorem contMDiffSMul_orthogonalMulAction (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)
    (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G (EuclideanSpace ℝ (Fin n)) :=
  letI := orthogonalMulAction ρ
  ⟨((contMDiff_orthogonalOp I ρ hρ).comp contMDiff_fst).clm_apply contMDiff_snd⟩

/-- **Orthogonal actions are locally smooth** (Bredon, *Introduction to Compact Transformation
Groups*, p. 171, from Corollary II.5.2). An orthogonal action of a compact Lie group on `ℝⁿ` is
locally smooth. -/
theorem isLocallySmooth_orthogonalMulAction [CompactSpace G]
    (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    IsLocallySmooth G (EuclideanSpace ℝ (Fin n)) :=
  letI := orthogonalMulAction ρ
  have := contMDiffSMul_orthogonalMulAction I ρ hρ
  isLocallySmooth_of_contMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G _

end Orthogonal

/-- **Orthogonal actions are locally smooth**, for `TopologicalGroup.IsFiniteDimRealLieGroup`
(Bredon, *Introduction to Compact Transformation Groups*, p. 171). -/
theorem isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup {G : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {n : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    IsLocallySmooth G (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨-, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  exact isLocallySmooth_orthogonalMulAction (𝓡 d) ρ hρ

end TopComb
