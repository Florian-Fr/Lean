module

public import TopComb.TransformationGroups.SmoothKnots.EmbeddedCharts
public import TopComb.TransformationGroups.SmoothKnots.GramTheta
public import TopComb.TransformationGroups.SmoothKnots.HalfSpaceParam
public import TopComb.TransformationGroups.SmoothSpecial.BoundaryPieces

/-!
# The pull-back of the orbit map of `ℂⁿ`

Let `X` be a smooth manifold with boundary and `s = (s₀, w) : X → ℝ₊ × ℂ` a smooth map. The
`O(n)`-space `M(s) = {(x, z) ∈ X × ℂⁿ | θ(z) = s(x)}` is the pull-back of the orbit map
`θ : ℂⁿ → ℝ₊ × ℂ` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press,
1972, p. 334). If the first component `s₀` vanishes exactly on the boundary of `X` and is regular
there, and if `s` is regular at its zeros, then `M(s)` is a smooth manifold without boundary: the
points of `X × ℂⁿ` at which `X` has a boundary do not contribute a boundary, since `θ₀ ≥ 0`.

* `TopComb.KnotModel n s`: the space `M(s)`;
* `TopComb.IsRegularFamily`: the regularity condition;
* `TopComb.IsRegularFamily.exists_isSmoothlyEmbedded`: the smooth structure of `M(s)`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix Manifold Topology Module

open scoped ContDiff Manifold

namespace TopComb

open Whitney

section Space

variable {X : Type*} (n : ℕ) (s : X → ℝ × ℂ)

/-- **The pull-back `M(s)`** of the orbit map `θ : ℂⁿ → ℝ₊ × ℂ` along `s : X → ℝ × ℂ`. -/
def KnotModel : Type _ := {p : X × FramePair n // gramTheta p.2 = s p.1}

namespace KnotModel

variable {n s}

/-- The inclusion `M(s) → X × ℂⁿ`. -/
def incl (p : KnotModel n s) : X × FramePair n := p.1

/-- The projection `M(s) → X`. -/
def proj (p : KnotModel n s) : X := p.1.1

/-- The coordinates in `ℂⁿ` of the points of `M(s)`. -/
def vec (p : KnotModel n s) : FramePair n := p.1.2

/-- The point `(x, z)` of `M(s)`. -/
def mk (x : X) (z : FramePair n) (h : gramTheta z = s x) : KnotModel n s := ⟨(x, z), h⟩

@[simp] theorem proj_mk {x : X} {z : FramePair n} (h : gramTheta z = s x) :
    (mk x z h : KnotModel n s).proj = x := rfl

@[simp] theorem vec_mk {x : X} {z : FramePair n} (h : gramTheta z = s x) :
    (mk x z h : KnotModel n s).vec = z := rfl

@[simp] theorem incl_mk {x : X} {z : FramePair n} (h : gramTheta z = s x) :
    (mk x z h : KnotModel n s).incl = (x, z) := rfl

theorem incl_eq (p : KnotModel n s) : p.incl = (p.proj, p.vec) := rfl

theorem gramTheta_vec (p : KnotModel n s) : gramTheta p.vec = s p.proj := p.2

@[ext] theorem ext {p q : KnotModel n s} (h : p.proj = q.proj) (h' : p.vec = q.vec) : p = q :=
  Subtype.ext (Prod.ext h h')

/-- `O(n)` acts on `M(s)` through `ℂⁿ`. -/
instance : SMul (orthogonalGroup (Fin n) ℝ) (KnotModel n s) where
  smul g p := mk p.proj (g • p.vec) (by rw [gramTheta_smul, gramTheta_vec])

@[simp] theorem proj_smul (g : orthogonalGroup (Fin n) ℝ) (p : KnotModel n s) :
    (g • p).proj = p.proj := rfl

@[simp] theorem vec_smul (g : orthogonalGroup (Fin n) ℝ) (p : KnotModel n s) :
    (g • p).vec = g • p.vec := rfl

instance : MulAction (orthogonalGroup (Fin n) ℝ) (KnotModel n s) where
  one_smul p := by
    ext1
    · rw [proj_smul]
    · rw [vec_smul, one_smul]
  mul_smul g h p := by
    ext1
    · rw [proj_smul, proj_smul, proj_smul]
    · rw [vec_smul, vec_smul, vec_smul, mul_smul]

variable [TopologicalSpace X]

instance : TopologicalSpace (KnotModel n s) := instTopologicalSpaceSubtype

theorem isEmbedding_incl : IsEmbedding (incl : KnotModel n s → X × FramePair n) :=
  .subtypeVal

theorem continuous_proj : Continuous (proj : KnotModel n s → X) :=
  continuous_fst.comp isEmbedding_incl.continuous

theorem continuous_vec : Continuous (vec : KnotModel n s → FramePair n) :=
  continuous_snd.comp isEmbedding_incl.continuous

theorem isClosed_range_incl (hs : Continuous s) :
    IsClosed (range (incl : KnotModel n s → X × FramePair n)) := by
  have h : range (incl : KnotModel n s → X × FramePair n) =
      {p : X × FramePair n | gramTheta p.2 = s p.1} :=
    Set.ext fun p ↦ ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.2, fun h ↦ ⟨⟨p, h⟩, rfl⟩⟩
  rw [h]
  exact isClosed_eq (contDiff_gramTheta.continuous.comp continuous_snd) (hs.comp continuous_fst)

instance [T2Space X] : T2Space (KnotModel n s) := isEmbedding_incl.t2Space

instance [SecondCountableTopology X] : SecondCountableTopology (KnotModel n s) :=
  isEmbedding_incl.secondCountableTopology

end KnotModel

end Space

/-! ### The smooth structure -/

variable {n m : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] {s : X → ℝ × ℂ}

/-- **The chart of `M(s)` at a point.** Let `χ : S → X` be a parametrization of an open subset of
`X`, let `s ∘ χ` be on `S` near `q₀` the restriction of a smooth map `s'` such that `s'(q) ∈ ℝ₊ × ℂ`
only for `q ∈ S`, and let the equation `θ(z) = s'(q)` be regular at `(q₀, z₀)`. Then `M(s)` has an
embedded chart at `(χ(q₀), z₀)`. -/
theorem KnotModel.exists_isEmbeddedChart {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] {S : Set E₀} (χ : SmoothParam (𝓡∂ (m + 1)) X S)
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (hdim : finrank ℝ K + 3 = finrank ℝ E₀ + 2 * n)
    {q₀ : E₀} (hq₀ : q₀ ∈ S) {U : Set E₀} (hU : IsOpen U) (hq₀U : q₀ ∈ U) {s' : E₀ → ℝ × ℂ}
    (hs' : ContDiffOn ℝ ∞ s' U) (hss' : ∀ q ∈ U, q ∈ S → s (χ.toFun q) = s' q)
    (hS : ∀ q ∈ U, 0 ≤ (s' q).1 → q ∈ S) (p₀ : KnotModel n s) (hp₀ : χ.toFun q₀ = p₀.proj)
    (hreg : ∀ c : ℝ × ℂ, ∃ v N, fderiv ℝ gramTheta p₀.vec N - fderiv ℝ s' q₀ v = c) :
    ∃ c : OpenPartialHomeomorph (KnotModel n s) K, p₀ ∈ c.source ∧
      IsEmbeddedChart ((𝓡∂ (m + 1)).prod 𝓘(ℝ, FramePair n)) KnotModel.incl c := by
  let F : E₀ × FramePair n → ℝ × ℂ := fun p ↦ gramTheta p.2 - s' p.1
  have hF : ContDiffOn ℝ ∞ F (U ×ˢ univ) :=
    (contDiff_gramTheta.comp contDiff_snd).contDiffOn.sub
      (hs'.comp contDiff_fst.contDiffOn fun p hp ↦ hp.1)
  have hUo : IsOpen (U ×ˢ (univ : Set (FramePair n))) := hU.prod isOpen_univ
  have hs1 := (hs'.contDiffAt (hU.mem_nhds hq₀U)).differentiableAt (by simp)
  have hD : ∀ (v : E₀) (N : FramePair n), fderiv ℝ F (q₀, p₀.vec) (v, N) =
      fderiv ℝ gramTheta p₀.vec N - fderiv ℝ s' q₀ v := by
    intro v N
    have h1 : HasFDerivAt F ((fderiv ℝ gramTheta p₀.vec).comp (ContinuousLinearMap.snd ℝ _ _) -
        (fderiv ℝ s' q₀).comp (ContinuousLinearMap.fst ℝ _ _)) (q₀, p₀.vec) := by
      refine HasFDerivAt.sub ?_ ?_
      · exact ((contDiff_gramTheta.differentiable (by simp) p₀.vec).hasFDerivAt).comp
          (q₀, p₀.vec) (ContinuousLinearMap.snd ℝ E₀ (FramePair n)).hasFDerivAt
      · exact hs1.hasFDerivAt.comp (q₀, p₀.vec)
          (ContinuousLinearMap.fst ℝ E₀ (FramePair n)).hasFDerivAt
    rw [h1.fderiv]
    rfl
  obtain ⟨W, e, O, σ, hW, haW, hWU, hO, hσ, hWO, hOW⟩ := exists_regularParam (K := K) hUo
    (show (q₀, p₀.vec) ∈ U ×ˢ univ from ⟨hq₀U, mem_univ _⟩) hF (fun c ↦ by
      obtain ⟨v, N, h⟩ := hreg c
      exact ⟨(v, N), (hD v N).trans h⟩) (by
      rw [finrank_prod, finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_self,
        Complex.finrank_real_complex]
      omega)
  classical
  -- Points of `O` give points of `M(s)`.
  have hmem : ∀ u ∈ O, (σ u).1 ∈ S ∧ gramTheta (σ u).2 = s (χ.toFun (σ u).1) := by
    intro u hu
    obtain ⟨h1, h2, -⟩ := hOW u hu
    have h3 : gramTheta (σ u).2 = s' (σ u).1 := sub_eq_zero.1 h2
    have h4 : (σ u).1 ∈ S := hS _ (hWU h1).1 (h3 ▸ gramTheta_nonneg _)
    exact ⟨h4, by rw [h3, hss' _ (hWU h1).1 h4]⟩
  let A : Set (X × FramePair n) :=
    (χ.toFun '' S) ×ˢ univ ∩ (fun p ↦ (χ.invFun p.1, p.2)) ⁻¹' W
  have hinv : ContMDiffOn ((𝓡∂ (m + 1)).prod 𝓘(ℝ, FramePair n)) 𝓘(ℝ, E₀ × FramePair n) ∞
      (fun p : X × FramePair n ↦ (χ.invFun p.1, p.2)) ((χ.toFun '' S) ×ˢ univ) :=
    (χ.contMDiffOn_invFun.comp (t := χ.toFun '' S) contMDiff_fst.contMDiffOn
      fun p hp ↦ (hp : p ∈ (χ.toFun '' S) ×ˢ univ).1).prodMk_space
      contMDiff_snd.contMDiffOn
  have hA : IsOpen A :=
    hinv.continuousOn.isOpen_inter_preimage (χ.isOpen_image.prod isOpen_univ) hW
  have hzero : ∀ p : KnotModel n s, p.incl ∈ A → F (χ.invFun p.proj, p.vec) = 0 := by
    intro p hp
    have h1 : χ.invFun p.proj ∈ S := χ.invFun_mem hp.1.1
    change gramTheta p.vec - s' (χ.invFun p.proj) = 0
    rw [← hss' (χ.invFun p.proj) (hWU hp.2).1 h1, χ.right_inv (x := p.proj) hp.1.1,
      p.gramTheta_vec, sub_self]
  let back : K → KnotModel n s := fun u ↦
    if h : u ∈ O then KnotModel.mk (χ.toFun (σ u).1) (σ u).2 (hmem u h).2 else p₀
  have hback : ∀ u ∈ O, (back u).incl = (χ.toFun (σ u).1, (σ u).2) := fun u hu ↦ by
    simp only [back, dite_eq_left hu, KnotModel.incl_mk]
  have hbackA : ∀ u ∈ O, (back u).incl ∈ A := by
    intro u hu
    rw [hback u hu]
    refine ⟨⟨mem_image_of_mem _ (hmem u hu).1, mem_univ _⟩, ?_⟩
    change (χ.invFun (χ.toFun (σ u).1), (σ u).2) ∈ W
    rw [χ.left_inv _ (hmem u hu).1]
    exact (hOW u hu).1
  have hsm : ContMDiffOn 𝓘(ℝ, K) ((𝓡∂ (m + 1)).prod 𝓘(ℝ, FramePair n)) ∞
      (fun u ↦ (χ.toFun (σ u).1, (σ u).2)) O := by
    refine ContMDiffOn.prodMk ?_ (contDiff_snd.comp_contDiffOn hσ).contMDiffOn
    exact χ.contMDiffOn_toFun.comp (contDiff_fst.comp_contDiffOn hσ).contMDiffOn
      fun u hu ↦ (hmem u hu).1
  let fwd : X × FramePair n → K := fun p ↦ e (χ.invFun p.1, p.2)
  have hfwd : ContMDiffOn ((𝓡∂ (m + 1)).prod 𝓘(ℝ, FramePair n)) 𝓘(ℝ, K) ∞ fwd A :=
    e.contDiff.contMDiff.comp_contMDiffOn (hinv.mono inter_subset_left)
  let c : OpenPartialHomeomorph (KnotModel n s) K :=
    { toFun := fun p ↦ fwd p.incl
      invFun := back
      source := KnotModel.incl ⁻¹' A
      target := O
      map_source' := fun p hp ↦ (hWO _ hp.2 (hzero p hp)).1
      map_target' := hbackA
      left_inv' := fun p hp ↦ by
        have h1 := hWO _ hp.2 (hzero p hp)
        refine KnotModel.isEmbedding_incl.injective ?_
        rw [hback _ h1.1]
        change (χ.toFun (σ (e (χ.invFun p.proj, p.vec))).1,
          (σ (e (χ.invFun p.proj, p.vec))).2) = (p.proj, p.vec)
        rw [show σ (e (χ.invFun p.proj, p.vec)) = _ from h1.2]
        exact Prod.ext (χ.right_inv hp.1.1) rfl
      right_inv' := fun u hu ↦ by
        rw [hback u hu]
        change e (χ.invFun (χ.toFun (σ u).1), (σ u).2) = u
        rw [χ.left_inv _ (hmem u hu).1]
        exact (hOW u hu).2.2
      open_source := hA.preimage KnotModel.isEmbedding_incl.continuous
      open_target := hO
      continuousOn_toFun := hfwd.continuousOn.comp
        KnotModel.isEmbedding_incl.continuous.continuousOn fun p hp ↦ hp
      continuousOn_invFun := by
        rw [KnotModel.isEmbedding_incl.isInducing.continuousOn_iff]
        exact hsm.continuousOn.congr hback }
  refine ⟨c, ⟨⟨⟨q₀, hq₀, hp₀⟩, mem_univ _⟩, ?_⟩, ⟨hsm.congr hback, A, fwd, hA, hfwd,
    fun p hp ↦ ⟨hp, rfl⟩⟩⟩
  change (χ.invFun p₀.proj, p₀.vec) ∈ W
  rw [← hp₀, χ.left_inv _ hq₀]
  exact haW

variable (m) in
/-- **Regular families.** A smooth map `s = (s₀, w) : X → ℝ₊ × ℂ` on a manifold with boundary such
that `s₀` vanishes exactly on `∂X`, has a nonzero differential there, and such that the differential
of `s` is onto at the zeros of `s`. -/
structure IsRegularFamily (s : X → ℝ × ℂ) : Prop where
  contMDiff : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × ℂ) ∞ s
  nonneg : ∀ x, 0 ≤ (s x).1
  fst_eq_zero_iff : ∀ x, (s x).1 = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x
  regular_fst : ∀ x, (s x).1 = 0 → ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
    (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × ℂ) s x u : ℝ × ℂ).1 ≠ 0
  regular : ∀ x, s x = 0 → ∀ c : ℝ × ℂ, ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
    (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × ℂ) s x u : ℝ × ℂ) = c

namespace IsRegularFamily

variable [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- **The family near a boundary point**: in a parametrization `χ : ℝ₊ × ℝᵐ → X`, `χ(0, 0) = x`, it
extends to a smooth map `s'` on an open set `U ⊆ ℝ × ℝᵐ` whose first component is negative for
negative first coordinate and has a positive derivative in the first coordinate. -/
theorem exists_extension (hs : IsRegularFamily m s)
    (χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace (EuclideanSpace ℝ (Fin m))))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ (U : Set (ℝ × EuclideanSpace ℝ (Fin m))) (s' : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × ℂ),
      IsOpen U ∧ (0, y₀) ∈ U ∧ ContDiffOn ℝ ∞ s' U ∧
      (∀ p ∈ U, p ∈ halfSpace _ → s (χ.toFun p) = s' p) ∧
      (∀ p ∈ U, 0 ≤ (s' p).1 → p ∈ halfSpace _) ∧
      ∀ p ∈ U, 0 < (fderiv ℝ s' p (1, 0)).1 := by
  have hq : ((0 : ℝ), y₀) ∈ halfSpace (EuclideanSpace ℝ (Fin m)) := le_refl (0 : ℝ)
  obtain ⟨U, s', hU, hqU, hs', hss'⟩ := χ.exists_extension hq Filter.univ_mem
    hs.contMDiff.contMDiffOn
  have hzero : ∀ y, ((0 : ℝ), y) ∈ U → (s' (0, y)).1 = 0 := by
    intro y hy
    have h0 : ((0 : ℝ), y) ∈ halfSpace (EuclideanSpace ℝ (Fin m)) := le_refl (0 : ℝ)
    rw [← hss' _ hy h0]
    exact (hs.fst_eq_zero_iff _).2 ((χ.isBoundaryPoint_iff h0).2 rfl)
  have hdiff : ∀ p ∈ U, HasFDerivAt (fun p ↦ (s' p).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (fderiv ℝ s' p)) p := fun p hp ↦
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp p
      ((hs'.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  -- The derivative in the first coordinate is positive at `(0, y₀)`.
  have hpos : 0 < (fderiv ℝ s' (0, y₀) (1, 0)).1 := by
    have h1 : ∀ v : EuclideanSpace ℝ (Fin m), (fderiv ℝ s' (0, y₀) (0, v)).1 = 0 := by
      intro v
      have h2 : HasDerivAt (fun t : ℝ ↦ (s' ((0, y₀) + t • ((0 : ℝ), v))).1)
          (fderiv ℝ s' (0, y₀) (0, v)).1 0 := (hdiff _ hqU).hasLineDerivAt (0, v)
      have h3 : (fun t : ℝ ↦ (s' ((0, y₀) + t • ((0 : ℝ), v))).1) =ᶠ[𝓝 0] fun _ ↦ 0 := by
        have h4 : Continuous fun t : ℝ ↦ ((0 : ℝ), y₀) + t • ((0 : ℝ), v) := by fun_prop
        have h5 := h4.continuousAt (x := 0) |>.preimage_mem_nhds (t := U) (by
          simpa using hU.mem_nhds hqU)
        filter_upwards [h5] with t ht
        have h6 : ((0 : ℝ), y₀) + t • ((0 : ℝ), v) = (0, y₀ + t • v) := by simp
        rw [mem_preimage, h6] at ht
        rw [h6, hzero _ ht]
      exact h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h3)
    have h2 : (fderiv ℝ s' (0, y₀) (1, 0)).1 ≠ 0 := by
      intro h0
      obtain ⟨u, hu⟩ := hs.regular_fst (χ.toFun (0, y₀)) (by rw [hss' _ hqU hq, hzero _ hqU])
      obtain ⟨v, hv⟩ := χ.exists_fderiv_eq hq hU hqU hs' hss' u
      refine hu ?_
      rw [← hv]
      have h3 : v = v.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) + (0, v.2) := by
        ext <;> simp
      rw [h3, map_add, map_smul, Prod.fst_add, h1, Prod.smul_fst, h0, smul_zero, add_zero]
    refine lt_of_le_of_ne ?_ h2.symm
    have h3 : HasDerivAt
        (fun t : ℝ ↦ (s' ((0, y₀) + t • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))))).1)
        (fderiv ℝ s' (0, y₀) (1, 0)).1 0 := (hdiff _ hqU).hasLineDerivAt (1, 0)
    refine ge_of_tendsto (h3.tendsto_slope_zero_right) ?_
    have h4 : Continuous
        fun t : ℝ ↦ ((0 : ℝ), y₀) + t • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) := by
      fun_prop
    have h5 := h4.continuousAt (x := 0) |>.preimage_mem_nhds (t := U) (by
      simpa using hU.mem_nhds hqU)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h5, self_mem_nhdsWithin] with t ht ht0
    have h6 : ((0 : ℝ), y₀) + t • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) = (t, y₀) := by simp
    have ht' : 0 < t := ht0
    rw [mem_preimage, h6] at ht
    rw [zero_add, zero_smul, add_zero, hzero _ hqU, sub_zero, h6,
      ← hss' _ ht (show (0 : ℝ) ≤ t from ht'.le)]
    exact smul_nonneg (inv_nonneg.2 ht'.le) (hs.nonneg _)
  -- It is positive near `(0, y₀)`.
  have hcont : ContinuousOn (fun p ↦ (fderiv ℝ s' p (1, 0)).1) U :=
    continuous_fst.comp_continuousOn
      ((hs'.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
  have hO : IsOpen (U ∩ (fun p ↦ (fderiv ℝ s' p (1, 0)).1) ⁻¹' Ioi 0) :=
    hcont.isOpen_inter_preimage hU isOpen_Ioi
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hO _ ⟨hqU, hpos⟩
  refine ⟨Metric.ball (0, y₀) r, s', Metric.isOpen_ball, Metric.mem_ball_self hr,
    hs'.mono fun p hp ↦ (hrU hp).1, fun p hp ↦ hss' p (hrU hp).1, fun p hp h0 ↦ ?_,
    fun p hp ↦ (hrU hp).2⟩
  by_contra hneg
  have hneg : p.1 < 0 := not_le.1 hneg
  have hseg : ∀ t ∈ Icc p.1 0, (t, p.2) ∈ Metric.ball ((0 : ℝ), y₀) r := by
    intro t ht
    rw [← ball_prod_same] at hp ⊢
    refine ⟨?_, hp.2⟩
    have h1 := hp.1
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_neg hneg] at h1
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonpos ht.2]
    linarith [ht.1]
  have hder : ∀ t ∈ Icc p.1 0, HasDerivAt (fun t : ℝ ↦ (s' (t, p.2)).1)
      (fderiv ℝ s' (t, p.2) (1, 0)).1 t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ (t, p.2)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t p.2)
    exact (hdiff _ (hrU (hseg t ht)).1).comp_hasDerivAt t h1
  have hmono : StrictMonoOn (fun t : ℝ ↦ (s' (t, p.2)).1) (Icc p.1 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc p.1 0 := ⟨ht.1.le, ht.2.le⟩
    rw [(hder t ht').deriv]
    exact (hrU (hseg t ht')).2
  have h1 := hmono (left_mem_Icc.2 hneg.le) (right_mem_Icc.2 hneg.le) hneg
  have h2 : (s' ((0 : ℝ), p.2)).1 = 0 := hzero _ (hrU (hseg 0 (right_mem_Icc.2 hneg.le))).1
  beta_reduce at h1
  rw [h2] at h1
  exact absurd h0 (not_le.2 h1)

/-- **`M(s)` is a smooth manifold without boundary**, smoothly embedded into `X × ℂⁿ`, for every
regular family `s`. Its dimension `d` is `dim X + 2n - 3`. -/
theorem exists_isSmoothlyEmbedded (hs : IsRegularFamily m s) {d : ℕ} (hd : d + 2 = m + 2 * n) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (KnotModel n s),
      IsManifold (𝓡 d) ∞ (KnotModel n s) ∧
        IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin d)) ((𝓡∂ (m + 1)).prod 𝓘(ℝ, FramePair n))
          (KnotModel.incl : KnotModel n s → X × FramePair n) := by
  have hf : ∀ a, finrank ℝ (EuclideanSpace ℝ (Fin a)) = a := fun a ↦ finrank_euclideanSpace_fin
  have hf' : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin m)) = m + 1 := by
    rw [finrank_prod, hf, finrank_self, add_comm]
  have hd1 : finrank ℝ (EuclideanSpace ℝ (Fin d)) + 3 =
      finrank ℝ (ℝ × EuclideanSpace ℝ (Fin m)) + 2 * n := by
    rw [hf, hf']
    omega
  have hd2 : finrank ℝ (EuclideanSpace ℝ (Fin d)) + 3 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) + 2 * n := by
    rw [hf, hf]
    omega
  refine TopComb.exists_isSmoothlyEmbedded KnotModel.isEmbedding_incl.isInducing fun p ↦ ?_
  by_cases hp : (𝓡∂ (m + 1)).IsBoundaryPoint p.proj
  · obtain ⟨χ, -, hχ⟩ := exists_smoothParam_boundary hp Filter.univ_mem
    obtain ⟨U, s', hU, hqU, hs', hss', hneg, hpos⟩ := hs.exists_extension χ 0
    have hq : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈ halfSpace _ := le_refl (0 : ℝ)
    have h0 : (s p.proj).1 = 0 := (hs.fst_eq_zero_iff _).2 hp
    refine KnotModel.exists_isEmbeddedChart χ hd1 hq hU hqU hs' hss' hneg p hχ fun c ↦ ?_
    by_cases hv : p.vec = 0
    · have h1 : s p.proj = 0 := by rw [← p.gramTheta_vec, hv, gramTheta_eq_zero_iff]
      obtain ⟨u, hu⟩ := hs.regular (χ.toFun (0, 0)) (by rw [hχ, h1]) (-c)
      obtain ⟨v, hv⟩ := χ.exists_fderiv_eq hq hU hqU hs' hss' u
      exact ⟨v, 0, by rw [map_zero, hv, hu, zero_sub, neg_neg]⟩
    · let D := fderiv ℝ s' (0, 0)
      let e : ℝ × EuclideanSpace ℝ (Fin m) := (1, 0)
      have he : 0 < (D e).1 := hpos _ hqU
      let v := (-(c.1 / (D e).1)) • e
      obtain ⟨N, hN⟩ := exists_fderiv_gramTheta_snd hv (c.2 + (D v).2)
      refine ⟨v, N, Prod.ext ?_ ?_⟩
      · rw [Prod.fst_sub, fderiv_gramTheta_fst_eq_zero (by rw [p.gramTheta_vec, h0])]
        change 0 - (D v).1 = c.1
        rw [map_smul, Prod.smul_fst, smul_eq_mul, neg_mul, div_mul_cancel₀ _ he.ne', zero_sub,
          neg_neg]
      · rw [Prod.snd_sub, hN]
        exact add_sub_cancel_right _ _
  · have hp' := (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hp
    obtain ⟨χ, -, hχ⟩ := exists_smoothParam_interior hp' Filter.univ_mem
    have h0 : 0 < (gramTheta p.vec).1 := by
      rw [p.gramTheta_vec]
      exact lt_of_le_of_ne (hs.nonneg _) fun h ↦ hp ((hs.fst_eq_zero_iff _).1 h.symm)
    refine KnotModel.exists_isEmbeddedChart χ hd2 (mem_univ 0) isOpen_univ (mem_univ _)
      (s' := s ∘ χ.toFun)
      (contMDiffOn_iff_contDiffOn.1 (hs.contMDiff.comp_contMDiffOn χ.contMDiffOn_toFun))
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ mem_univ _) p hχ fun c ↦ ?_
    obtain ⟨N, hN⟩ := surjective_fderiv_gramTheta h0 c
    exact ⟨0, N, by rw [map_zero, sub_zero, hN]⟩

end IsRegularFamily

end TopComb
