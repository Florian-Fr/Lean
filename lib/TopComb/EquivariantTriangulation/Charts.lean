module

public import TopComb.EquivariantTriangulation.Model
public import TauCeti.Geometry.Manifold.GroupAction.Linearization
public import TauCeti.Geometry.Manifold.ContMDiff.InverseFunctionTheorem
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# Slice data at the points of a manifold with a finite group action

* `exists_sliceDatum_of_chart`: an equivariant chart at a point `x` in which the invariant function
  `f` is affine gives a slice datum with `x` in the interior of its polytope.
* `exists_sliceDatum_of_eventually_const`: there is a slice datum at every point near which `f` is
  constant.
* `exists_sliceDatum_of_mfderiv_surjective`: there is a slice datum at every point at which the
  derivative of `f` is onto. The equivariant linear chart of S. Bochner (*Compact groups of
  differentiable transformations*, Ann. of Math. 46 (1945)) is changed in an invariant direction so
  that `f` becomes affine.
-/

open Set Metric Geometry TauCeti Module Filter Topology
open scoped Manifold ContDiff

namespace TopComb.EquivariantTriangulation

variable {G E X : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [MulAction G X]

/-- A point of a Hausdorff space with a finite group action has an open neighbourhood that is
invariant under the stabiliser, lies in a given neighbourhood, and does not meet its translates by
the other elements of the group. -/
theorem exists_isOpen_slice (hG : ∀ g : G, Continuous fun z : X => g • z) (x : X) {U : Set X}
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ (∀ h ∈ MulAction.stabilizer G x, ∀ z ∈ O, h • z ∈ O) ∧
      ∀ g : G, ∀ z ∈ O, g • z ∈ O → g ∈ MulAction.stabilizer G x := by
  classical
  have hsep : ∀ g : G, ∃ A : Set X, IsOpen A ∧ x ∈ A ∧
      (g ∉ MulAction.stabilizer G x → ∀ z ∈ A, g • z ∉ A) := by
    intro g
    by_cases hg : g ∈ MulAction.stabilizer G x
    · exact ⟨univ, isOpen_univ, mem_univ _, fun h => absurd hg h⟩
    · obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation
        (fun h : x = g • x => hg (MulAction.mem_stabilizer_iff.2 h.symm))
      exact ⟨A ∩ (fun z => g • z) ⁻¹' B, hA.inter (hB.preimage (hG g)), ⟨hxA, hxB⟩,
        fun _ z hz hz' => disjoint_left.1 hAB hz'.1 hz.2⟩
  choose A hA hxA hAg using hsep
  let O₁ : Set X := U ∩ ⋂ g, A g
  have hO₁ : IsOpen O₁ := hU.inter (isOpen_iInter_of_finite hA)
  let O : Set X := ⋂ h ∈ elems (MulAction.stabilizer G x), (fun z => h • z) ⁻¹' O₁
  have hOO₁ : O ⊆ O₁ := fun z hz => by
    simpa using mem_iInter₂.1 hz 1 (mem_elems.2 (Subgroup.one_mem _))
  refine ⟨O, isOpen_biInter_finset fun h _ => hO₁.preimage (hG h), mem_iInter₂.2 fun h hh => ?_,
    fun z hz => (hOO₁ hz).1, fun h hh z hz => mem_iInter₂.2 fun h' hh' => ?_, fun g z hz hgz => ?_⟩
  · have : h • x = x := MulAction.mem_stabilizer_iff.1 (mem_elems.1 hh)
    rw [mem_preimage, this]
    exact ⟨hxU, mem_iInter.2 hxA⟩
  · have := mem_iInter₂.1 hz (h' * h) (mem_elems.2 (Subgroup.mul_mem _ (mem_elems.1 hh') hh))
    simpa [smul_smul] using this
  · by_contra hg
    exact hAg g hg z (mem_iInter.1 (hOO₁ hz).2 g) (mem_iInter.1 (hOO₁ hgz).2 g)

/-- **Slice data from charts.** A smooth chart at `x` that is equivariant for a linear action of the
stabiliser, and in which `f` is affine, gives a slice datum with `x` in the interior of the part of
the manifold that corresponds to the polytope. -/
theorem exists_sliceDatum_of_chart (hG : ∀ g : G, Continuous fun z : X => g • z) {f : X → ℝ} {x : X}
    (σ : G → E →L[ℝ] E) (hσ1 : ∀ y, σ 1 y = y)
    (hσm : ∀ h ∈ MulAction.stabilizer G x, ∀ h' ∈ MulAction.stabilizer G x, ∀ y,
      σ (h * h') y = σ h (σ h' y))
    (e : OpenPartialHomeomorph X E) (hx : x ∈ e.source) (hx0 : e x = 0)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target)
    (heσ : ∀ h ∈ MulAction.stabilizer G x, ∀ z ∈ e.source, h • z ∈ e.source → e (h • z) = σ h (e z))
    (L : E →L[ℝ] ℝ) (b : ℝ) (v : E) (hLσ : ∀ h ∈ MulAction.stabilizer G x, ∀ y, L (σ h y) = L y)
    (hσv : ∀ h ∈ MulAction.stabilizer G x, σ h v = v) (hLv : ∀ y, L y * L v = L y)
    (hf : ∀ z ∈ e.source, f z = L (e z) + b) :
    ∃ S : SliceDatum G E f, x ∈ interior S.cap := by
  classical
  obtain ⟨O, hO, hxO, hOe, hOH, hOg⟩ := exists_isOpen_slice hG x e.open_source hx
  let e' := e.restrOpen O hO
  have hsrc : e'.source = O := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.2 hOe]
  have htgt : e'.target ⊆ e.target := fun y hy => hy.1
  have he'x : (0 : E) ∈ e'.target := by
    rw [← hx0]; exact e'.map_source (by rwa [hsrc])
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e'.open_target 0 he'x
  set H := MulAction.stabilizer G x with hH
  set C : ℝ := 1 + ∑ h, ‖σ h‖ with hC
  have hCpos : 0 < C := by
    have : 0 ≤ ∑ h, ‖σ h‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  obtain ⟨B, hB0, hBs⟩ := exists_mem_interior_convexHull_affineBasis
    (ball_mem_nhds (0 : E) (div_pos hρ hCpos))
  let verts : Finset E := (elems H).biUnion fun h => Finset.univ.image fun i => σ h (B i)
  have hsub : convexHull ℝ (verts : Set E) ⊆ ball 0 ρ := by
    refine convexHull_min (fun y hy => ?_) (convex_ball _ _)
    obtain ⟨h, -, hy⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    have h1 := hBs (subset_convexHull ℝ _ (mem_range_self i))
    rw [mem_ball_zero_iff] at h1 ⊢
    have h2 : ‖σ h‖ < C := by
      have := Finset.single_le_sum (f := fun h => ‖σ h‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ h)
      simp only [hC]; linarith
    calc ‖σ h (B i)‖ ≤ ‖σ h‖ * ‖B i‖ := (σ h).le_opNorm _
      _ ≤ C * ‖B i‖ := by gcongr
      _ < C * (ρ / C) := by gcongr
      _ = ρ := mul_div_cancel₀ _ hCpos.ne'
  have hinv : ∀ h ∈ H, ∀ y ∈ convexHull ℝ (verts : Set E),
      σ h y ∈ convexHull ℝ (verts : Set E) := by
    intro h hh y hy
    have h1 : σ h y ∈ (σ h : E →ₗ[ℝ] E) '' convexHull ℝ (verts : Set E) := ⟨y, hy, rfl⟩
    rw [LinearMap.image_convexHull] at h1
    refine convexHull_mono ?_ h1
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, hk, hz⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hz)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨h * k,
      mem_elems.2 (H.mul_mem hh (mem_elems.1 hk)), Finset.mem_image.2 ⟨i, Finset.mem_univ i, ?_⟩⟩)
    exact hσm h hh k (mem_elems.1 hk) _
  let S : SliceDatum G E f :=
    { H := H
      σ := σ
      e := e'
      smooth_e := he.mono fun z hz => hz.1
      smooth_symm := hes.mono htgt
      σ_one := hσ1
      σ_mul := hσm
      smul_mem := fun h hh z hz => by rw [hsrc] at hz ⊢; exact hOH h hh z hz
      e_smul := fun h hh z hz => by
        rw [hsrc] at hz
        exact heσ h hh z (hOe hz) (hOe (hOH h hh z hz))
      mem_H := fun g z hz hgz => by rw [hsrc] at hz hgz; exact hOg g z hz hgz
      verts := verts
      hull_subset := hsub.trans hball
      σ_mem_hull := hinv
      L := L
      b := b
      v := v
      L_σ := hLσ
      σ_v := hσv
      L_mul := hLv
      height := fun z hz => hf z hz.1 }
  refine ⟨S, mem_interior.2 ⟨e'.source ∩ e' ⁻¹' interior (convexHull ℝ (verts : Set E)), ?_,
    e'.isOpen_inter_preimage isOpen_interior, by rwa [hsrc], ?_⟩⟩
  · rintro z ⟨hz, hzi⟩
    exact ⟨e' z, interior_subset hzi, e'.left_inv hz⟩
  · change e x ∈ interior (convexHull ℝ (verts : Set E))
    rw [hx0]
    refine interior_mono (convexHull_mono ?_) hB0
    rintro _ ⟨i, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨1, mem_elems.2 H.one_mem,
      Finset.mem_image.2 ⟨i, Finset.mem_univ i, hσ1 _⟩⟩)

variable [IsManifold 𝓘(ℝ, E) ∞ X]

omit [T2Space X] in
/-- The equivariant linear chart at a point, for the stabiliser of the point. -/
theorem exists_stabilizer_chart (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z)
    (x : X) :
    ∃ (σ : G → E →L[ℝ] E) (e : OpenPartialHomeomorph X E), (∀ y, σ 1 y = y) ∧
      (∀ h ∈ MulAction.stabilizer G x, ∀ h' ∈ MulAction.stabilizer G x, ∀ y,
        σ (h * h') y = σ h (σ h' y)) ∧ x ∈ e.source ∧ e x = 0 ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target ∧
      ∀ h ∈ MulAction.stabilizer G x, ∀ z ∈ e.source, h • z ∈ e.source ∧ e (h • z) = σ h (e z) := by
  classical
  obtain ⟨σ, e, hx, hx0, he, hes, heσ, -⟩ := exists_equivariant_contMDiff_chart
    (G := MulAction.stabilizer G x) (I := 𝓘(ℝ, E)) (n := ∞) (M := X)
    (fun g => hG g) (by simp) (x := x) (fun g => g.2)
  refine ⟨fun g => if hg : g ∈ MulAction.stabilizer G x then σ ⟨g, hg⟩ else 0, e, fun y => ?_,
    fun h hh h' hh' y => ?_, hx, hx0, he, hes, fun h hh z hz => ?_⟩
  · have h1 : (⟨1, Subgroup.one_mem _⟩ : MulAction.stabilizer G x) = 1 := rfl
    simp only [Subgroup.one_mem, dite_true, h1, map_one]
    rfl
  · have h1 : (⟨h * h', Subgroup.mul_mem _ hh hh'⟩ : MulAction.stabilizer G x) =
      ⟨h, hh⟩ * ⟨h', hh'⟩ := rfl
    simp only [hh, hh', Subgroup.mul_mem _ hh hh', dite_true, h1, map_mul]
    rfl
  · simp only [hh, dite_true]
    exact heσ ⟨h, hh⟩ z hz

/-- There is a slice datum at every point near which `f` is constant. -/
theorem exists_sliceDatum_of_eventually_const
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z) {f : X → ℝ} {x : X}
    (hf : ∀ᶠ z in 𝓝 x, f z = f x) : ∃ S : SliceDatum G E f, x ∈ interior S.cap := by
  obtain ⟨σ, e, hσ1, hσm, hx, hx0, he, hes, heσ⟩ := exists_stabilizer_chart hG x
  obtain ⟨U, hUf, hU, hxU⟩ := eventually_nhds_iff.1 hf
  refine exists_sliceDatum_of_chart (fun g => (hG g).continuous) σ hσ1 hσm (e.restrOpen U hU)
    ⟨hx, hxU⟩ hx0 (he.mono fun z hz => hz.1) (hes.mono fun y hy => hy.1)
    (fun h hh z hz _ => (heσ h hh z hz.1).2) 0 (f x) 0 (fun _ _ _ => rfl)
    (fun h _ => map_zero _) (fun y => by simp) fun z hz => by simpa using hUf z hz.2

/-- **Straightening an invariant function.** There is a slice datum at every point at which the
derivative of the smooth invariant function `f` is onto. -/
theorem exists_sliceDatum_of_mfderiv_surjective
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z) {f : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hfG : ∀ (g : G) (z : X), f (g • z) = f z) {x : X}
    (hx' : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x)) :
    ∃ S : SliceDatum G E f, x ∈ interior S.cap := by
  classical
  obtain ⟨σ, e, hσ1, hσm, hx, hx0, he, hes, heσ⟩ := exists_stabilizer_chart hG x
  set H := MulAction.stabilizer G x with hH
  have h0t : (0 : E) ∈ e.target := by rw [← hx0]; exact e.map_source hx
  let F : E → ℝ := fun y => f (e.symm y)
  have hF : ContDiffOn ℝ ∞ F e.target := (hf.comp_contMDiffOn hes).contDiffOn
  have hFd : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    ((hF.contDiffAt (e.open_target.mem_nhds h0t)).differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ F 0 with hL
  -- the linear action in the target
  have hσt : ∀ h ∈ H, ∀ y ∈ e.target, σ h y ∈ e.target ∧ e.symm (σ h y) = h • e.symm y := by
    intro h hh y hy
    obtain ⟨h1, h2⟩ := heσ h hh _ (e.map_target hy)
    rw [e.right_inv hy] at h2
    exact ⟨h2 ▸ e.map_source h1, by rw [← h2, e.left_inv h1]⟩
  have hFσ : ∀ h ∈ H, ∀ y ∈ e.target, F (σ h y) = F y := fun h hh y hy => by
    simp only [F]; rw [(hσt h hh y hy).2, hfG]
  have hLσ : ∀ h ∈ H, ∀ y, L (σ h y) = L y := by
    intro h hh y
    have h1 : HasFDerivAt (F ∘ σ h) (L.comp (σ h)) 0 := by
      refine HasFDerivAt.comp 0 ?_ (σ h).hasFDerivAt
      rwa [map_zero]
    have h2 : HasFDerivAt (F ∘ σ h) L 0 := hFd.congr_of_eventuallyEq (by
      filter_upwards [e.open_target.mem_nhds h0t] with y hy using hFσ h hh y hy)
    exact congrArg (fun A : E →L[ℝ] ℝ => A y) (h1.unique h2)
  -- the derivative does not vanish
  have hL0 : L ≠ 0 := by
    intro h0
    have h1 : f =ᶠ[𝓝 x] F ∘ e := by
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      simp only [F, Function.comp_apply, e.left_inv hz]
    have he1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e x :=
      (he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have hF1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) F (e x) (0 : E →L[ℝ] ℝ) := by
      rw [hx0, ← h0]; exact hFd.hasMFDerivAt
    have h2 := (hF1.comp x he1.hasMFDerivAt).congr_of_eventuallyEq h1
    rw [h2.mfderiv] at hx'
    obtain ⟨w, hw⟩ := hx' (1 : ℝ)
    exact zero_ne_one (α := ℝ) hw
  obtain ⟨u, hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra h
    exact hL0 (ContinuousLinearMap.ext fun u => not_not.1 fun hu => h ⟨u, hu⟩)
  have hcard : ((elems H).card : ℝ) ≠ 0 := by exact_mod_cast (card_elems_pos H).ne'
  let v : E := ((elems H).card * L u : ℝ)⁻¹ • ∑ h ∈ elems H, σ h u
  have hLv : L v = 1 := by
    simp only [v, map_smul, map_sum]
    rw [Finset.sum_congr rfl fun h hh => hLσ h (mem_elems.1 hh) u, Finset.sum_const,
      nsmul_eq_mul, smul_eq_mul]
    exact inv_mul_cancel₀ (mul_ne_zero hcard hu)
  have hσv : ∀ h ∈ H, σ h v = v := by
    intro h hh
    simp only [v, map_smul, map_sum]
    congr 1
    rw [← sum_elems_mul_left hh fun g => σ g u]
    exact Finset.sum_congr rfl fun g hg => (hσm h hh g (mem_elems.1 hg) u).symm
  -- the change of coordinates
  let A : E → E := fun y => y + (F y - F 0 - L y) • v
  have hA : ContDiffOn ℝ ∞ A e.target :=
    contDiffOn_id.add (((hF.sub contDiffOn_const).sub L.contDiff.contDiffOn).smul contDiffOn_const)
  have hA0 : A 0 = 0 := by simp [A]
  have hAd : HasFDerivAt A (ContinuousLinearMap.id ℝ E) (e x) := by
    rw [hx0]
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).add
      (((hFd.sub_const (F 0)).sub L.hasFDerivAt).smul_const v)
    refine h1.congr_fderiv ?_
    ext y; simp
  obtain ⟨Θ, hΘA, hxΘ, hΘt, hs1, hs2⟩ := exists_contMDiffOn_trans_of_hasFDerivAt he hes hA
    e.open_target (by rwa [hx0]) (by simp) hAd
  have hcoe : ∀ z, (e.trans Θ) z = A (e z) := fun z => by
    rw [OpenPartialHomeomorph.trans_apply, hΘA]
  have hsrc : ∀ z ∈ (e.trans Θ).source, z ∈ e.source := fun z hz => by
    rw [OpenPartialHomeomorph.trans_source] at hz; exact hz.1
  refine exists_sliceDatum_of_chart (fun g => (hG g).continuous) σ hσ1 hσm (e.trans Θ)
    (by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxΘ⟩) (by rw [hcoe, hx0, hA0]) hs1 hs2
    (fun h hh z hz _ => ?_) L (F 0) v hLσ hσv (fun y => by rw [hLv, mul_one]) fun z hz => ?_
  · have hz' := hsrc z hz
    rw [hcoe, hcoe, (heσ h hh z hz').2]
    simp only [A]
    rw [hFσ h hh _ (e.map_source hz'), hLσ h hh, map_add, map_smul, hσv h hh]
  · have hz' := hsrc z hz
    rw [hcoe]
    simp only [A, map_add, map_smul, hLv, F, e.left_inv hz', smul_eq_mul, mul_one]
    ring

end TopComb.EquivariantTriangulation
