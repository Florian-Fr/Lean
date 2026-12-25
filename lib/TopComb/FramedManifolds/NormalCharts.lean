module

public import TopComb.FramedManifolds.PointSets
public import TopComb.TransformationGroups.KnotSpaceExamples.NormalOrientation
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Charts and orientations of the bordism

Let `g` be a smooth map between spaces `W` and `F` of finite dimension with a surjective derivative
at `p`. By the implicit function theorem there is an open embedding `e : G × F → W`,
`dim G = dim W - dim F`, with `e(0, 0) = p` and `g(e(v, z)) = g(p) + c(z) z` for a positive function
`c` (`TopComb.FramedManifolds.exists_normalChart`). Hence the fibre of a regular value is a
manifold, and it is orientable, as its normal bundle is trivial
(`TopComb.FramedManifolds.exists_orientation_fibre`).
-/

noncomputable section

open Set Topology Module TauCeti TopologicalSpace OpenPartialHomeomorph
open scoped ContDiff unitInterval

namespace TopComb.FramedManifolds

/-- **Charts from open embeddings**: a space that is covered by open embeddings of `E` is a charted
space modelled on `E`. -/
@[instance_reducible]
def chartedSpaceOfEmbeddings {N E : Type*} [TopologicalSpace N] [TopologicalSpace E] [Nonempty E]
    (h : ∀ a : N, ∃ e : E → N, IsOpenEmbedding e ∧ a ∈ range e) : ChartedSpace E N where
  atlas := range fun a => ((h a).choose_spec.1.toOpenPartialHomeomorph _).symm
  chartAt a := ((h a).choose_spec.1.toOpenPartialHomeomorph _).symm
  mem_chart_source a := by
    rw [symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact (h a).choose_spec.2
  chart_mem_atlas a := mem_range_self a

variable {W F G : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Normal charts of a submersion**: if the derivative of `g : W → F` at `p` is onto, there is an
open embedding `e : G × F → W` into a given neighbourhood of `p` with `e(0, 0) = p` and
`g(e(v, z)) = g(p) + c(z) z`, `c(z) > 0`. -/
theorem exists_normalChart {g : W → F} {p : W} (hg : ContDiffAt ℝ ∞ g p)
    (hs : Function.Surjective (fderiv ℝ g p)) (hd : finrank ℝ G + finrank ℝ F = finrank ℝ W)
    {O : Set W} (hO : O ∈ 𝓝 p) :
    ∃ e : C(G × F, W), IsOpenEmbedding e ∧ e (0, 0) = p ∧ (∀ z, e z ∈ O) ∧
      ∃ c : F → ℝ, Continuous c ∧ (∀ z, 0 < c z) ∧ ∀ z, g (e z) = g p + c z.2 • z.2 := by
  have hf := hg.hasStrictFDerivAt_fderiv (by simp)
  have hf' : (fderiv ℝ g p).range = ⊤ := LinearMap.range_eq_top.2 hs
  let P := hf.implicitToOpenPartialHomeomorph g (fderiv ℝ g p) hf'
  have hPp : P p = (g p, 0) := hf.implicitToOpenPartialHomeomorph_self hf'
  have hpS : p ∈ P.source := hf.mem_implicitToOpenPartialHomeomorph_source hf'
  have hk : finrank ℝ G = finrank ℝ (fderiv ℝ g p).ker := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ g p : W →ₗ[ℝ] F)
    have h₂ : finrank ℝ (LinearMap.range (fderiv ℝ g p : W →ₗ[ℝ] F)) = finrank ℝ F := by
      rw [show LinearMap.range (fderiv ℝ g p : W →ₗ[ℝ] F) = ⊤ from hf', finrank_top]
    have h₃ : finrank ℝ (LinearMap.ker (fderiv ℝ g p : W →ₗ[ℝ] F)) =
      finrank ℝ (fderiv ℝ g p).ker := rfl
    omega
  let L : G ≃L[ℝ] (fderiv ℝ g p).ker := ContinuousLinearEquiv.ofFinrankEq hk
  -- the open set of the points of `G × F` that come from `O`
  let Φ : G × F ≃ₜ F × (fderiv ℝ g p).ker :=
    (Homeomorph.prodComm G F).trans ((Homeomorph.refl F).prodCongr L.toHomeomorph)
  let T : Set (F × (fderiv ℝ g p).ker) := P.target ∩ P.symm ⁻¹' interior O
  have hT : IsOpen T := P.isOpen_inter_preimage_symm isOpen_interior
  have hpT : (g p, 0) ∈ T := by
    rw [← hPp]
    refine ⟨P.map_source hpS, ?_⟩
    change P.symm (P p) ∈ interior O
    rw [P.left_inv hpS]
    exact mem_interior_iff_mem_nhds.2 hO
  have hΦ : Φ (0, g p) = (g p, 0) := Prod.ext rfl (map_zero L)
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 ((hT.preimage Φ.continuous).mem_nhds
    (show Φ (0, g p) ∈ T from hΦ ▸ hpT))
  let β : G × F → G × F := Prod.map (univBall (0 : G) r) (univBall (g p) r)
  have hβ : IsOpenEmbedding β :=
    ((univBall (0 : G) r).isOpenEmbedding (univBall_source _ r)).prodMap
      ((univBall (g p) r).isOpenEmbedding (univBall_source _ r))
  have hβT (z : G × F) : Φ (β z) ∈ T := hrT (by
    rw [← ball_prod_same]
    exact ⟨univBall_target (0 : G) hr ▸ (univBall (0 : G) r).map_source (by simp),
      univBall_target (g p) hr ▸ (univBall (g p) r).map_source (by simp)⟩)
  have hc : Continuous fun z => P.symm (Φ (β z)) :=
    P.symm.continuousOn.comp_continuous (Φ.continuous.comp hβ.continuous) fun z => (hβT z).1
  refine ⟨⟨fun z => P.symm (Φ (β z)), hc⟩, ?_, ?_, fun z => interior_subset (hβT z).2,
    fun z => r * (√(1 + ‖z‖ ^ 2))⁻¹, ?_, fun z => by positivity, fun z => ?_⟩
  · refine .of_continuous_injective_isOpenMap hc (fun z z' h => ?_) fun U hU => ?_
    · exact hβ.injective (Φ.injective (P.symm.injOn (hβT z).1 (hβT z').1 h))
    · have h₁ : IsOpen (Φ '' (β '' U)) := Φ.isOpenMap _ (hβ.isOpenMap _ hU)
      have h₂ := P.symm.isOpen_image_of_subset_source h₁ (by
        rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
        exact (hβT z).1)
      rwa [image_image, image_image] at h₂
  · change P.symm (Φ (univBall (0 : G) r 0, univBall (g p) r 0)) = p
    rw [univBall_apply_zero, univBall_apply_zero, hΦ, ← hPp, P.left_inv hpS]
  · have h (z : F) : √(1 + ‖z‖ ^ 2) ≠ 0 := by positivity
    fun_prop (disch := exact h _)
  · have h₁ : (P (P.symm (Φ (β z)))).1 = g (P.symm (Φ (β z))) :=
      hf.implicitToOpenPartialHomeomorph_fst hf' _
    refine h₁.symm.trans ?_
    rw [P.right_inv (hβT z).1]
    change univBall (g p) r z.2 = _
    rw [univBall_apply_eq _ hr, add_comm]

/-- **Fibres of regular values are orientable manifolds**: let `g` be smooth on an open set `O` of
the space `W`, with a surjective derivative at the points of the fibre `A = O ∩ g⁻¹(y)`. Then `A` is
a manifold of dimension `dim W - dim F` and has an orientation. -/
theorem exists_orientation_fibre {g : W → F} {O : Set W} (hO : IsOpen O) {y : F}
    (hg : ∀ p ∈ O, ContDiffAt ℝ ∞ g p)
    (hs : ∀ p ∈ O, g p = y → Function.Surjective (fderiv ℝ g p)) (hF : 0 < finrank ℝ F)
    (hd : finrank ℝ G + finrank ℝ F = finrank ℝ W) :
    ∃ _ : ChartedSpace G {p | p ∈ O ∧ g p = y},
      Nonempty (HomologicalOrientation {p | p ∈ O ∧ g p = y} G (finrank ℝ G)) := by
  let B : Opens W := ⟨O, hO⟩
  let w : C(B, F) := ⟨fun q => g q - y, by
    refine Continuous.sub (continuous_iff_continuousAt.2 fun q => ?_) continuous_const
    exact (hg q.1 q.2).continuousAt.comp continuousAt_subtype_val⟩
  let A : Set B := {q | g q = y}
  have key (a : A) : ∃ e : C(G × F, B), IsNormalChart w A e ∧ e (0, 0) = a := by
    obtain ⟨e, he, he₀, heO, c, hc, hc₀, hec⟩ := exists_normalChart (G := G) (hg a.1.1 a.1.2)
      (hs a.1.1 a.1.2 a.2) hd (hO.mem_nhds a.1.2)
    have ha : g a.1.1 = y := a.2
    refine ⟨⟨fun z => ⟨e z, heO z⟩, by fun_prop⟩, ⟨?_, fun z => ?_, ?_⟩, Subtype.ext he₀⟩
    · exact .of_comp _ B.isOpenEmbedding' he
    · change g (e z) = y ↔ _
      rw [hec, ha, add_eq_left, smul_eq_zero, or_iff_right (hc₀ _).ne']
    · refine ⟨⟨fun q => (1 - (q.1 : ℝ)) • (c q.2.2 • q.2.2) + (q.1 : ℝ) • q.2.2, by fun_prop⟩,
        fun z => ?_, fun z => ?_, fun t z h => ?_⟩
      · change (1 - ((0 : I) : ℝ)) • (c z.2 • z.2) + ((0 : I) : ℝ) • z.2 = g (e z) - y
        rw [hec, ha]
        simp
      · change (1 - ((1 : I) : ℝ)) • (c z.2 • z.2) + ((1 : I) : ℝ) • z.2 = z.2
        simp
      · change (1 - (t : ℝ)) • (c z.2 • z.2) + (t : ℝ) • z.2 = 0 at h
        rw [smul_smul, ← add_smul, smul_eq_zero] at h
        refine h.resolve_left (ne_of_gt ?_)
        have h₁ := hc₀ z.2
        rcases eq_or_lt_of_le t.2.2 with h₂ | h₂
        · rw [h₂]
          norm_num
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h₂) h₁) t.2.1
  -- the space `W` as a manifold modelled on `G × F`
  have hdW : finrank ℝ W = finrank ℝ (G × F) := by rw [finrank_prod, hd]
  let L := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) hdW
  let : ChartedSpace (G × F) W := L.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  let : ChartedSpace G A := chartedSpaceOfEmbeddings fun a => by
    obtain ⟨e, he, ha⟩ := key a
    exact ⟨he.zeroChart, he.isOpenEmbedding_zeroChart, 0, Subtype.ext ha⟩
  obtain ⟨oW⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := W) (E := G × F)
    (finrank_prod (R := ℝ) (M := G) (M' := F))
  obtain ⟨oA⟩ := nonempty_orientation_of_isNormalChart hF rfl (oW.comap B.isOpenEmbedding') key
  let φ : {p | p ∈ O ∧ g p = y} ≃ₜ A :=
    { toFun p := ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      invFun a := ⟨a.1.1, a.1.2, a.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let : ChartedSpace G {p | p ∈ O ∧ g p = y} := chartedSpaceOfEmbeddings fun a => by
    obtain ⟨e, he, ha⟩ := key (φ a)
    exact ⟨φ.symm ∘ he.zeroChart, φ.symm.isOpenEmbedding.comp he.isOpenEmbedding_zeroChart, 0,
      φ.injective ((φ.apply_symm_apply _).trans (Subtype.ext ha))⟩
  exact ⟨inferInstance, ⟨oA.comap (j := (φ : C(_, A))) φ.isOpenEmbedding⟩⟩

end TopComb.FramedManifolds
