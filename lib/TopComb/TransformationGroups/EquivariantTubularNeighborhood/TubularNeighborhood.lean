module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.WholeBundle.Diffeomorph
public import TopComb.TransformationGroups.EquivariantTubularNeighborhood.NormalBundle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Lie.Basic
import TopComb.TransformationGroups.EquivariantTubularNeighborhood.InvariantRadius

/-!
# Equivariant tubular neighbourhoods in orthogonal representations

Let the compact Lie group `G` act linearly and by isometries on the Euclidean space `V`, and let
`f : M → V` be an equivariant smooth embedding of a smooth `G`-manifold, with normal bundle
`E = {(x, v) | v ∈ N_x}` as in `TopComb.embeddingNormalBundle`. Neither `M` nor `f(M) ⊆ V` is
assumed to be compact or closed.

* `exists_diffeomorph_invariant_normalTube`: for a suitable positive smooth `G`-invariant function
  `ρ` on `M`, the map `(x, v) ↦ f(x) + v` is a diffeomorphism from the open neighbourhood
  `{(x, v) | |v| < ρ(x)}` of the zero section onto an open neighbourhood of `f(M)`;
* `exists_equivariant_diffeomorph_normalBundle`: the whole normal bundle is equivariantly
  diffeomorphic to an open `G`-neighbourhood of `f(M)`;
* `exists_equivariant_retraction`: `f(M)` is an equivariant smooth retract of an open
  `G`-neighbourhood.
-/

public section

noncomputable section

open Set Topology Manifold Bundle Function Module TauCeti TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [ContMDiffSMul I IM ∞ G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

include I

omit [DistribMulAction G V] [SMulCommClass G ℝ V] in
variable (G) in
/-- An invariant radius on which the normal addition is a partial diffeomorphism. -/
private theorem exists_partialDiffeomorph_invariant [Nonempty M] {f : M → V}
    (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) (hF : finrank ℝ F = finrank ℝ V - finrank ℝ EM)
    {O : Set V} (hO : IsOpen O) (hfO : range f ⊆ O) :
    letI := embeddingNormalFiberBundle hf hF
    ∃ ρ : M → ℝ, ContMDiff IM 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ (∀ (g : G) (x : M), ρ (g • x) = ρ x) ∧
      ∃ Ψ : PartialDiffeomorph (IM.prod 𝓘(ℝ, F)) 𝓘(ℝ, V)
          (TotalSpace F fun x ↦ normalSubspace IM f x) V ∞,
        Ψ.source = {p | ‖(p.2 : V)‖ < ρ p.proj} ∧ Ψ.target ⊆ O ∧
          ∀ p, Ψ p = f p.proj + (p.2 : V) := by
  let := embeddingNormalFiberBundle hf hF
  have himm := mfderiv_injective_of_isSmoothEmbedding hf
  have hf' : ContMDiff IM 𝓘(ℝ, V) (∞ + 1) f := by simpa using hf.contMDiff
  have : IsManifold IM (∞ + 1) M := by simpa using (inferInstance : IsManifold IM ∞ M)
  have hemb := hf.isEmbedding
  have : T2Space M := hemb.t2Space
  have : SecondCountableTopology M := hemb.isInducing.secondCountableTopology
  have : LocallyCompactSpace HM := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace HM M
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  obtain ⟨r, hr, Ψ, h1, h2, h3⟩ := exists_partialDiffeomorph_normalBundle_add_subset
    (hf.contMDiff.of_le (by simp)) himm hemb.isInducing hF
    (fun x ↦ isLocalDiffeomorphAt_normalBundle_add_zeroSection hf' himm hF x (by simp)) hO hfO
  obtain ⟨ρ, h4, h5, h6, h7⟩ := exists_invariant_contMDiff_pos_le I (G := G) (IM := IM)
    r.contMDiff.continuous hr
  let S : Set (TotalSpace F fun x ↦ normalSubspace IM f x) := {p | ‖(p.2 : V)‖ < ρ p.proj}
  have hS : IsOpen S := by
    have he := (isEmbedding_totalSpace_normalSubspace (I := IM) (F := F) f).continuous
    exact isOpen_lt (continuous_norm.comp he.snd) (h4.continuous.comp he.fst)
  refine ⟨ρ, h4, h5, h7, Ψ.restrOpen S hS, ?_, ?_, fun p ↦ ?_⟩
  · rw [PartialDiffeomorph.restrOpen_source, h1]
    exact inter_eq_right.2 fun p hp ↦ lt_of_lt_of_le hp (h6 _)
  · refine Subset.trans (fun y hy ↦ ?_) h2
    rw [PartialDiffeomorph.restrOpen_toPartialEquiv] at hy
    exact hy.1
  · rw [PartialDiffeomorph.coe_restrOpen]
    exact h3 p

omit [CompactSpace G] [IM.Boundaryless] [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
  [LieGroup I ∞ G] in
/-- The image of an invariant tube under the normal addition is invariant. -/
private theorem smul_mem_of_forall_mem_iff (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {f : M →[G] V}
    (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) {ρ : M → ℝ} (hρ : ∀ (g : G) (x : M), ρ (g • x) = ρ x)
    {W : Set V} (hW : ∀ y, y ∈ W ↔ ∃ x, ∃ v ∈ normalSubspace IM f x, ‖v‖ < ρ x ∧ f x + v = y)
    (g : G) {y : V} (hy : y ∈ W) : g • y ∈ W := by
  obtain ⟨x, v, h1, h2, rfl⟩ := (hW y).1 hy
  refine (hW _).2 ⟨g • x, g • v, smul_mem_normalSubspace hV
    (mdifferentiable_smul_of_contMDiffSMul I) (hf.contMDiff.mdifferentiable (by simp)) g h1, ?_, ?_⟩
  · rwa [hV, hρ]
  · rw [map_smul, smul_add]

/-- **The normal addition on an invariant tube** (T. tom Dieck, *Transformation Groups*, Exercise
I.(5.18) 5, p. 45). Let `f : M → V` be an equivariant smooth embedding of a smooth `G`-manifold
into an orthogonal representation of the compact Lie group `G`, and let `O` be an open neighbourhood
of `f(M)`. There is a positive smooth `G`-invariant function `ρ` on `M` such that
`(x, v) ↦ f(x) + v` is a diffeomorphism from the open neighbourhood
`S = {(x, v) ∈ E | |v| < ρ(x)}` of the zero section onto an open `G`-invariant set `W ⊆ O`. -/
theorem exists_diffeomorph_invariant_normalTube (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖)
    {f : M →[G] V} (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f)
    (hF : finrank ℝ F = finrank ℝ V - finrank ℝ EM) {O : Set V} (hO : IsOpen O)
    (hfO : range f ⊆ O) :
    letI := embeddingNormalFiberBundle hf hF
    ∃ ρ : M → ℝ, ContMDiff IM 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ (∀ (g : G) (x : M), ρ (g • x) = ρ x) ∧
      ∃ (S : Opens (TotalSpace F fun x ↦ normalSubspace IM f x)) (W : Opens V),
        (∀ p, p ∈ S ↔ ‖(p.2 : V)‖ < ρ p.proj) ∧ (W : Set V) ⊆ O ∧
        (∀ (g : G), ∀ y ∈ W, g • y ∈ W) ∧
        ∃ Φ : S ≃ₘ^∞⟮IM.prod 𝓘(ℝ, F), 𝓘(ℝ, V)⟯ W,
          ∀ p : S, (Φ p : V) = f p.1.proj + (p.1.2 : V) := by
  let := embeddingNormalFiberBundle hf hF
  cases isEmpty_or_nonempty M with
  | inl hM =>
    have : IsEmpty (TotalSpace F fun x ↦ normalSubspace IM f x) := ⟨fun p ↦ hM.false p.proj⟩
    refine ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos, fun _ _ ↦ rfl, ⊥, ⊥,
      fun p ↦ isEmptyElim p, empty_subset _, fun _ _ h ↦ h.elim, ?_⟩
    have : IsEmpty (⊥ : Opens V) := ⟨fun y ↦ y.2⟩
    exact ⟨{ Equiv.equivOfIsEmpty _ _ with
      contMDiff_toFun := fun p ↦ isEmptyElim p.1
      contMDiff_invFun := fun y ↦ isEmptyElim y }, fun p ↦ isEmptyElim p.1⟩
  | inr hM =>
    obtain ⟨ρ, h1, h2, h3, Ψ, h4, h5, h6⟩ :=
      exists_partialDiffeomorph_invariant I G (F := F) hf hF hO hfO
    refine ⟨ρ, h1, h2, h3, ⟨Ψ.source, Ψ.open_source⟩, ⟨Ψ.target, Ψ.open_target⟩,
      fun p ↦ iff_of_eq (congrArg (p ∈ ·) h4), h5, fun g y hy ↦ ?_,
      Ψ.toDiffeomorphSourceTarget, 
      fun p ↦ (Ψ.toDiffeomorphSourceTarget_apply_coe p).trans (h6 p)⟩
    refine smul_mem_of_forall_mem_iff I hV hf h3 (W := Ψ.target) (fun z ↦ ?_) g hy
    rw [← Ψ.toPartialEquiv.image_source_eq_target, h4]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.proj, p.2, p.2.2, hp, (h6 p).symm⟩
    · rintro ⟨x, v, hv, hx, rfl⟩
      exact ⟨⟨x, ⟨v, hv⟩⟩, hx, h6 _⟩

omit I in
/-- The radial compression of the normal vectors commutes with isometries. -/
private theorem univUnitBall_smul {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) (g : G) (v : V) :
    OpenPartialHomeomorph.univUnitBall (g • v) = g • OpenPartialHomeomorph.univUnitBall v := by
  simp only [OpenPartialHomeomorph.univUnitBall_apply, hV]
  exact (smul_comm g _ v).symm

/-- **Equivariant tubular neighbourhoods** (T. tom Dieck, *Transformation Groups*, Exercise
I.(5.18) 5, p. 45). Let `f : M → V` be an equivariant smooth embedding of a smooth `G`-manifold into
an orthogonal representation of the compact Lie group `G`, with normal bundle `E`. Inside every open
neighbourhood `O` of `f(M)` there is an open `G`-neighbourhood `W` of `f(M)` with an equivariant
diffeomorphism `E → W` which maps the zero vector over `x` to `f(x)`. -/
theorem exists_equivariant_diffeomorph_normalBundle (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖)
    {f : M →[G] V} (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f)
    (hF : finrank ℝ F = finrank ℝ V - finrank ℝ EM) {O : Set V} (hO : IsOpen O)
    (hfO : range f ⊆ O) :
    letI := embeddingNormalFiberBundle hf hF
    letI := embeddingNormalMulAction I hV hf F
    ∃ W : Opens V, (∀ x, f x ∈ W) ∧ (W : Set V) ⊆ O ∧ (∀ (g : G), ∀ y ∈ W, g • y ∈ W) ∧
      ∃ Φ : (TotalSpace F fun x ↦ normalSubspace IM f x) ≃ₘ^∞⟮IM.prod 𝓘(ℝ, F), 𝓘(ℝ, V)⟯ W,
        (∀ (g : G) p, (Φ (g • p) : V) = g • (Φ p : V)) ∧
        ∀ x, (Φ (zeroSection F (fun x ↦ normalSubspace IM f x) x) : V) = f x := by
  let := embeddingNormalFiberBundle hf hF
  let := embeddingNormalMulAction I hV hf F
  cases isEmpty_or_nonempty M with
  | inl hM =>
    have : IsEmpty (TotalSpace F fun x ↦ normalSubspace IM f x) := ⟨fun p ↦ hM.false p.proj⟩
    have : IsEmpty (⊥ : Opens V) := ⟨fun y ↦ y.2⟩
    refine ⟨⊥, fun x ↦ isEmptyElim x, empty_subset _, fun _ _ h ↦ h.elim, ?_⟩
    exact ⟨{ Equiv.equivOfIsEmpty _ _ with
      contMDiff_toFun := fun p ↦ isEmptyElim p
      contMDiff_invFun := fun y ↦ isEmptyElim y }, fun _ p ↦ isEmptyElim p, fun x ↦ isEmptyElim x⟩
  | inr hM =>
    obtain ⟨ρ, h1, h2, h3, Ψ, h4, h5, h6⟩ :=
      exists_partialDiffeomorph_invariant I G (F := F) hf hF hO hfO
    have himm := mfderiv_injective_of_isSmoothEmbedding hf
    have hf' : ContMDiff IM 𝓘(ℝ, V) (∞ + 1) f := by simpa using hf.contMDiff
    have : IsManifold IM (∞ + 1) M := by simpa using (inferInstance : IsManifold IM ∞ M)
    let R := normalBundleRadialPartialDiffeomorphOfRadius hf' himm hF h1 h2
    have hR1 : R.source = univ :=
      normalBundleRadialPartialDiffeomorphOfRadius_source hf' himm hF h1 h2
    have hR2 : R.target = Ψ.source := by
      rw [normalBundleRadialPartialDiffeomorphOfRadius_target, h4]
    have hs : (R.trans Ψ).source = univ := by
      have h7 : R ⁻¹' Ψ.source = univ :=
        eq_univ_of_forall fun p ↦ hR2 ▸ R.map_source (hR1 ▸ mem_univ p)
      simp [hR1, h7]
    have hform (p : TotalSpace F fun x ↦ normalSubspace IM f x) : (R.trans Ψ) p =
        f p.proj + ρ p.proj • OpenPartialHomeomorph.univUnitBall (p.2 : V) := by
      simp [h6, R, normalBundleRadialPartialDiffeomorphOfRadius_apply]
    have hzero (x : M) : (R.trans Ψ) (zeroSection F (fun x ↦ normalSubspace IM f x) x) = f x := by
      rw [hform]
      simp [zeroSection]
    have heq (g : G) (p : TotalSpace F fun x ↦ normalSubspace IM f x) :
        (R.trans Ψ) (g • p) = g • (R.trans Ψ) p := by
      rw [hform, hform, smul_add, ← map_smul, smul_comm g, ← univUnitBall_smul hV]
      exact congrArg
        (fun c ↦ f (g • p.proj) + c • OpenPartialHomeomorph.univUnitBall (g • (p.2 : V)))
        (h3 g p.proj)
    let T : Opens (TotalSpace F fun x ↦ normalSubspace IM f x) :=
      ⟨(R.trans Ψ).source, (R.trans Ψ).open_source⟩
    have hT : T = ⊤ := Opens.ext hs
    let Θ := (Diffeomorph.ofTop (I := IM.prod 𝓘(ℝ, F)) (n := ∞) T hT).symm.trans
      (R.trans Ψ).toDiffeomorphSourceTarget
    have hΘ (p) : (Θ p : V) = (R.trans Ψ) p :=
      ((R.trans Ψ).toDiffeomorphSourceTarget_apply_coe
        ((Diffeomorph.ofTop (I := IM.prod 𝓘(ℝ, F)) (n := ∞) T hT).symm p)).trans
        (congrArg (R.trans Ψ) (Diffeomorph.coe_ofTop_symm_apply p))
    refine ⟨⟨(R.trans Ψ).target, (R.trans Ψ).open_target⟩, fun x ↦ ?_, fun y hy ↦ h5 hy.1,
      fun g y hy ↦ ?_, Θ, fun g p ↦ ?_, fun x ↦ (hΘ _).trans (hzero x)⟩
    · exact hzero x ▸ (R.trans Ψ).map_source (hs ▸ mem_univ _)
    · obtain ⟨p, -, rfl⟩ := (R.trans Ψ).toPartialEquiv.image_source_eq_target.ge hy
      exact (heq g p).symm ▸ (R.trans Ψ).map_source (hs ▸ mem_univ _)
    · rw [hΘ, hΘ, heq]

/-- **Equivariant smooth retractions.** Let `f : M → V` be an equivariant smooth embedding of a
smooth `G`-manifold into an orthogonal representation of the compact Lie group `G`. Every open
neighbourhood `O` of `f(M)` contains an open `G`-neighbourhood `W` of `f(M)` with an equivariant
smooth map `r : W → M` such that `r(f(x)) = x`. -/
theorem exists_equivariant_retraction (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖)
    {f : M →[G] V} (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) {O : Set V} (hO : IsOpen O)
    (hfO : range f ⊆ O) :
    ∃ W : Opens V, ∃ h : ∀ x, f x ∈ W, (W : Set V) ⊆ O ∧ ∃ hW : ∀ (g : G), ∀ y ∈ W, g • y ∈ W,
      ∃ r : W → M, ContMDiff 𝓘(ℝ, V) IM ∞ r ∧ (∀ x, r ⟨f x, h x⟩ = x) ∧
        ∀ (g : G) (y : W), r ⟨g • y, hW g y y.2⟩ = g • r y := by
  have hF : finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V - finrank ℝ EM))) =
    finrank ℝ V - finrank ℝ EM := finrank_euclideanSpace_fin
  let := embeddingNormalFiberBundle hf hF
  let := embeddingNormalMulAction I hV hf (EuclideanSpace ℝ (Fin (finrank ℝ V - finrank ℝ EM)))
  obtain ⟨W, h1, h2, h3, Φ, h4, h5⟩ :=
    exists_equivariant_diffeomorph_normalBundle I hV hf hF hO hfO
  refine ⟨W, h1, h2, h3, fun y ↦ (Φ.symm y).proj, (contMDiff_proj _).comp Φ.symm.contMDiff,
    fun x ↦ ?_, fun g y ↦ ?_⟩
  · have h6 : Φ.symm ⟨f x, h1 x⟩ = zeroSection _ (fun x ↦ normalSubspace IM f x) x :=
      Φ.symm_apply_eq.2 (Subtype.ext (h5 x).symm)
    exact congrArg TotalSpace.proj h6
  · have h6 : Φ.symm ⟨g • y, h3 g y y.2⟩ = g • Φ.symm y := by
      refine Φ.symm_apply_eq.2 (Subtype.ext ?_)
      exact ((h4 g _).trans (congrArg (fun z : W ↦ g • (z : V)) (Φ.apply_symm_apply y))).symm
    exact congrArg TotalSpace.proj h6

end TopComb
