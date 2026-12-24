module

public import TopComb.Manifold.TopologicalSurface.Double
public import TopComb.Manifold.OneManifold
public import TauCeti.Topology.JordanCurve.OnePoint
public import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Noncompact surfaces with boundary and without first cohomology

**Theorem** (`TopComb.Surface.nonempty_homeomorph_halfPlane_of_subsingleton_cohomology_one`). A
connected second countable Hausdorff surface `M` that is not compact, has connected nonempty
boundary and satisfies `Ȟ¹(M; ℤ₂) = 0` is homeomorphic to the closed half-plane.

The double of `M` is a surface without boundary and without nontrivial double covers, hence the
plane. The boundary of `M` is a line or a circle. A circle would have a compact side in the plane,
and both sides are homeomorphic to `M`. So `∂M` is a closed line in the plane, and
`TopComb.Surface.nonempty_homeomorph_lowerHalf_of_side` applies: by the Schoenflies theorem for the
Jordan curve that consists of the line and the point at infinity, each closed side of a closed line
in the plane is a half-plane.
-/

@[expose] public section

open Set Topology Function Filter TauCeti

noncomputable section

universe u

namespace TopComb.Surface

/-! ### Closed sides of a line in the plane -/

/-- A nonempty bounded open set off the unit circle whose closure adds only points of the unit
circle is the open unit disc. -/
theorem eq_ball_of_closure_subset {S : Set ℂ} (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hne : S.Nonempty) (h1 : ∀ z ∈ S, ‖z‖ ≠ 1) (h2 : ∀ z ∈ closure S, ‖z‖ ≠ 1 → z ∈ S) :
    S = Metric.ball 0 1 := by
  have hsub : S ⊆ Metric.ball 0 1 := by
    obtain ⟨m, hm, hmax⟩ := hb.isCompact_closure.exists_isMaxOn (hne.mono subset_closure)
      continuous_norm.continuousOn
    have hmax' : ∀ z ∈ closure S, ‖z‖ ≤ ‖m‖ := fun z hz => hmax hz
    have hm1 : ‖m‖ ≤ 1 := by
      by_contra hlt
      push Not at hlt
      have hn := hS.mem_nhds (h2 m hm hlt.ne')
      have hc : Tendsto (fun t : ℝ => (t : ℂ) * m) (𝓝[>] 1) (𝓝 m) := by
        have : Tendsto (fun t : ℝ => (t : ℂ) * m) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * m)) :=
          (Complex.continuous_ofReal.mul continuous_const).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht, ht1⟩ := ((hc.eventually hn).and self_mem_nhdsWithin).exists
      have ht1 : 1 < t := ht1
      have h3 := hmax' _ (subset_closure ht)
      rw [norm_mul, Complex.norm_of_nonneg (by linarith)] at h3
      nlinarith
    exact fun z hz => mem_ball_zero_iff.2
      (lt_of_le_of_ne ((hmax' z (subset_closure hz)).trans hm1) (h1 z hz))
  refine Subset.antisymm hsub ((convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
    hS ?_ fun z hz => h2 z hz.1 (mem_ball_zero_iff.1 hz.2).ne)
  obtain ⟨z, hz⟩ := hne
  exact ⟨z, hsub hz, hz⟩

/-- **The Cayley map.** The closed unit disc without the point `β` of its boundary is homeomorphic
to the closed half-plane. -/
def cayley {β : ℂ} (hβ : ‖β‖ = 1) : {w : ℂ | ‖w‖ ≤ 1 ∧ w ≠ β} ≃ₜ LowerHalf where
  toFun w := ⟨-(Complex.I * ((β + w) / (β - w))), by
    have h1 : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 ≤ 1 := by
      have := Complex.sq_norm (w : ℂ)
      rw [Complex.normSq_apply] at this
      nlinarith [w.2.1, norm_nonneg (w : ℂ)]
    have h2 : β.re ^ 2 + β.im ^ 2 = 1 := by
      have := Complex.sq_norm β
      rw [Complex.normSq_apply, hβ] at this
      nlinarith
    have h3 : 0 ≤ ((β + w) / (β - w)).re := by
      rw [Complex.div_re, ← add_div]
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
      nlinarith
    change (-(Complex.I * ((β + w) / (β - w)))).im ≤ 0
    rw [Complex.neg_im, Complex.I_mul_im]
    linarith⟩
  invFun v := ⟨β * ((v + Complex.I) / (v - Complex.I)), by
    have hv : (v : ℂ).im ≤ 0 := v.2
    have h0 : (v : ℂ) - Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    constructor
    · rw [norm_mul, hβ, one_mul, norm_div, div_le_one (norm_pos_iff.2 h0)]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.I_re,
        Complex.I_im]
      nlinarith
    · intro h
      have hβ0 : β ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ]; exact one_ne_zero)
      have h1 := mul_left_cancel₀ hβ0 (h.trans (mul_one β).symm)
      rw [div_eq_one_iff_eq h0] at h1
      have := congrArg Complex.im h1
      simp at this
      linarith⟩
  left_inv w := by
    have hβ0 : β ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ]; exact one_ne_zero)
    have h1 : β - w ≠ 0 := sub_ne_zero.2 w.2.2.symm
    refine Subtype.ext ?_
    change β * ((-(Complex.I * ((β + w) / (β - w))) + Complex.I) /
      (-(Complex.I * ((β + w) / (β - w))) - Complex.I)) = w
    have h2 : -(Complex.I * ((β + w) / (β - w))) + Complex.I = Complex.I * (-2 * w) / (β - w) := by
      field_simp; ring
    have h3 : -(Complex.I * ((β + w) / (β - w))) - Complex.I = Complex.I * (-2 * β) / (β - w) := by
      field_simp; ring
    rw [h2, h3]
    field_simp
  right_inv v := by
    have hβ0 : β ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ]; exact one_ne_zero)
    have hv : (v : ℂ).im ≤ 0 := v.2
    have h0 : (v : ℂ) - Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    refine Subtype.ext ?_
    change -(Complex.I * ((β + β * ((v + Complex.I) / (v - Complex.I))) /
      (β - β * ((v + Complex.I) / (v - Complex.I))))) = v
    have h2 : β + β * ((v + Complex.I) / (v - Complex.I)) = β * (2 * v) / (v - Complex.I) := by
      field_simp; ring
    have h3 : β - β * ((v + Complex.I) / (v - Complex.I)) =
        β * (-2 * Complex.I) / (v - Complex.I) := by
      field_simp; ring
    rw [h2, h3]
    field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun w => ?_)).neg
    exact sub_ne_zero.2 w.2.2.symm
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun v => fun h => ?_)
    have hv : (v : ℂ).im ≤ 0 := v.2
    have := congrArg Complex.im h
    simp at this
    linarith

/-- **Sides of a line.** Let `f` be a closed embedding of the real line in the plane, and let `K` be
a closed set that contains the line `L = f(ℝ)`, is not the whole plane, and for which `K ∖ L` is
nonempty and open. Then `K` is homeomorphic to the closed half-plane. -/
theorem nonempty_homeomorph_lowerHalf_of_side {f : ℝ → ℂ} (hf : IsClosedEmbedding f) {K : Set ℂ}
    (hK : IsClosed K) (hfK : range f ⊆ K) (ho : IsOpen (K \ range f))
    (hne : (K \ range f).Nonempty) (hq : K ≠ univ) : Nonempty (K ≃ₜ LowerHalf) := by
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem K).1 hq
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl q hq
  have hdist : ∀ z ∈ K, ε ≤ ‖z - q‖ := fun z hz => by
    by_contra hlt
    exact hεK (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 hlt) hz
  let i : ℂ → ℂ := fun z => (z - q)⁻¹
  let g : ℂ → ℂ := fun w => w⁻¹ + q
  have hgi : ∀ z, g (i z) = z := fun z => by simp [g, i]
  have hig : ∀ w, i (g w) = w := fun w => by simp [g, i]
  have hi0 : ∀ z ∈ K, i z ≠ 0 := fun z hz =>
    inv_ne_zero (norm_pos_iff.1 (hε.trans_le (hdist z hz)))
  have hic : ContinuousOn i K := fun z hz =>
    ((continuousAt_id.sub continuousAt_const).inv₀
      (norm_pos_iff.1 (hε.trans_le (hdist z hz)))).continuousWithinAt
  -- the line with the point at infinity
  let b : OnePoint ℝ → ℂ := fun t => t.elim 0 fun t => i (f t)
  have hb : Continuous b := by
    rw [OnePoint.continuous_iff]
    constructor
    · have h1 : Tendsto f (coclosedCompact ℝ) (cocompact ℂ) := by
        rw [coclosedCompact_eq_cocompact]; exact hf.tendsto_cocompact
      have h2 : Tendsto (fun z : ℂ => z - q) (cocompact ℂ) (cocompact ℂ) :=
        (Homeomorph.subRight q).isClosedEmbedding.tendsto_cocompact
      have h3 := (h2.comp h1)
      rw [← Metric.cobounded_eq_cocompact] at h3
      exact tendsto_inv₀_cobounded.comp h3
    · exact hic.comp_continuous hf.continuous fun t => hfK ⟨t, rfl⟩
  have hbi : Injective b := by
    intro s t hst
    induction s using OnePoint.rec with
    | infty =>
      induction t using OnePoint.rec with
      | infty => rfl
      | coe t => exact absurd hst.symm (hi0 _ (hfK ⟨t, rfl⟩))
    | coe s =>
      induction t using OnePoint.rec with
      | infty => exact absurd hst (hi0 _ (hfK ⟨s, rfl⟩))
      | coe t =>
        have h1 : i (f s) = i (f t) := hst
        exact congrArg _ (hf.injective ((hgi _).symm.trans ((congrArg g h1).trans (hgi _))))
  have hJ : IsJordanCurve (range b) := isJordanCurve_iff.2
    ⟨(hb.isClosedEmbedding hbi).isEmbedding.toHomeomorph.symm.trans onePointRealHomeomorphCircle⟩
  have hr : ∀ w, w ∈ range b ↔ w = 0 ∨ ∃ t, w = i (f t) := fun w => by
    constructor
    · rintro ⟨t, rfl⟩
      induction t using OnePoint.rec with
      | infty => exact .inl rfl
      | coe t => exact .inr ⟨t, rfl⟩
    · rintro (rfl | ⟨t, rfl⟩)
      · exact ⟨OnePoint.infty, rfl⟩
      · exact ⟨(t : OnePoint ℝ), rfl⟩
  obtain ⟨E, hE, -, -⟩ := hJ.exists_homeomorph_image_sphere
  have hE' : ∀ w, ‖w‖ = 1 ↔ E w = 0 ∨ ∃ t, E w = i (f t) := fun w => by
    rw [← hr, ← hE, E.injective.mem_set_image, mem_sphere_zero_iff_norm]
  -- the open side is the open disc
  let S : Set ℂ := E ⁻¹' (i '' (K \ range f))
  have hSE : ∀ w, w ∈ S ↔ E w ≠ 0 ∧ g (E w) ∈ K \ range f := fun w => by
    constructor
    · rintro ⟨z, hz, hzw⟩
      rw [← hzw, hgi]
      exact ⟨hi0 z hz.1, hz⟩
    · rintro ⟨-, h⟩
      exact ⟨_, h, hig _⟩
  have hS : S = Metric.ball 0 1 := by
    refine eq_ball_of_closure_subset ?_ ?_ ?_ ?_ ?_
    · refine IsOpen.preimage E.continuous ?_
      refine ho.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (hic.mono sdiff_subset) ?_ rfl
      exact fun x _ y _ hxy => by rw [← hgi x, hxy, hgi]
    · refine ((E.isCompact_preimage.2 (isCompact_closedBall (0 : ℂ) ε⁻¹)).isBounded).subset ?_
      refine preimage_mono ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff, norm_inv]
      exact inv_anti₀ hε (hdist z hz.1)
    · obtain ⟨z, hz⟩ := hne
      exact ⟨E.symm (i z), z, hz, (E.apply_symm_apply _).symm⟩
    · intro w hw hw1
      obtain ⟨h1, h2⟩ := (hSE w).1 hw
      rcases (hE' w).1 hw1 with h | ⟨t, ht⟩
      · exact h1 h
      · rw [ht, hgi] at h2
        exact h2.2 ⟨t, rfl⟩
    · intro w hw hw1
      have h0 : E w ≠ 0 := fun h => hw1 ((hE' w).2 (.inl h))
      have hgc : ContinuousAt (fun w => g (E w)) w :=
        (E.continuous.continuousAt.inv₀ h0).add continuousAt_const
      have h1 : g (E w) ∈ K := by
        refine closure_minimal ?_ hK (mem_closure_image (f := fun w => g (E w)) hgc hw)
        rintro _ ⟨w', hw', rfl⟩
        exact ((hSE w').1 hw').2.1
      refine (hSE w).2 ⟨h0, h1, ?_⟩
      rintro ⟨t, ht⟩
      exact hw1 ((hE' w).2 (.inr ⟨t, by rw [ht, hig]⟩))
  let β : ℂ := E.symm 0
  have hβ : ‖β‖ = 1 := (hE' β).2 (.inl (E.apply_symm_apply 0))
  have hmem : ∀ w, E w ≠ 0 → (‖w‖ ≤ 1 ↔ g (E w) ∈ K) := fun w h0 => by
    constructor
    · intro hw
      rcases hw.eq_or_lt with h1 | h1
      · obtain ⟨t, ht⟩ := ((hE' w).1 h1).resolve_left h0
        rw [ht, hgi]; exact hfK ⟨t, rfl⟩
      · exact ((hSE w).1 (hS.symm.subset (mem_ball_zero_iff.2 h1))).2.1
    · intro hw
      by_cases hwf : g (E w) ∈ range f
      · obtain ⟨t, ht⟩ := hwf
        exact ((hE' w).2 (.inr ⟨t, by rw [ht, hig]⟩)).le
      · exact (mem_ball_zero_iff.1 (hS.subset ((hSE w).2 ⟨h0, hw, hwf⟩))).le
  have hE0 : ∀ w, E w ≠ 0 ↔ w ≠ β := fun w => by
    rw [not_iff_not, ← E.apply_symm_apply 0, E.injective.eq_iff]
  let H : K ≃ₜ {w : ℂ | ‖w‖ ≤ 1 ∧ w ≠ β} :=
    { toFun := fun z => ⟨E.symm (i z), by
        have h1 : E (E.symm (i z)) = i z := E.apply_symm_apply _
        have h2 : E (E.symm (i z)) ≠ 0 := by rw [h1]; exact hi0 z z.2
        exact ⟨(hmem _ h2).2 (by rw [h1, hgi]; exact z.2), (hE0 _).1 h2⟩⟩
      invFun := fun w => ⟨g (E w), (hmem _ ((hE0 _).2 w.2.2)).1 w.2.1⟩
      left_inv := fun z => Subtype.ext (by simp only [E.apply_symm_apply, hgi])
      right_inv := fun w => Subtype.ext (by simp only [hig, E.symm_apply_apply])
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact E.symm.continuous.comp (hic.comp_continuous continuous_subtype_val fun z => z.2)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact ((E.continuous.comp continuous_subtype_val).inv₀ fun w =>
          (hE0 _).2 w.2.2).add continuous_const }
  exact ⟨H.trans (cayley hβ)⟩

/-! ### The theorem -/

variable {M : Type u} [TopologicalSpace M]

/-- **The boundary is a line or a circle** if it is connected. -/
theorem nonempty_homeomorph_manifoldBoundary [T2Space M] [SecondCountableTopology M]
    (h : IsManifoldWithBoundaryOfDim M 1) (hb : IsConnected (manifoldBoundary M 1)) :
    Nonempty (manifoldBoundary M 1 ≃ₜ ℝ) ∨ Nonempty (manifoldBoundary M 1 ≃ₜ Circle) := by
  have := isConnected_iff_connectedSpace.1 hb
  refine OneManifold.nonempty_homeomorph_real_or_circle fun y => ?_
  obtain ⟨k, k1, k2, k3⟩ := exists_boundaryChart h y.2
  let e : ℝ ≃ₜ (k ⁻¹' manifoldBoundary M 1) :=
    { toFun := fun t => ⟨⟨(t : ℂ), by simp⟩, (k3 _).2 (Complex.ofReal_im t)⟩
      invFun := fun w => ((w : LowerHalf) : ℂ).re
      left_inv := fun t => Complex.ofReal_re t
      right_inv := fun w => Subtype.ext (Subtype.ext
        (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans ((k3 _).1 w.2).symm)))
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact Complex.continuous_ofReal
      continuous_invFun := Complex.continuous_re.comp
        (continuous_subtype_val.comp continuous_subtype_val) }
  have hg : IsOpenEmbedding ((manifoldBoundary M 1).restrictPreimage k ∘ e) :=
    (k1.restrictPreimage _).comp e.isOpenEmbedding
  have hy : ((manifoldBoundary M 1).restrictPreimage k ∘ e) 0 = y :=
    Subtype.ext ((congrArg k (Subtype.ext (by simp [e, LowerHalf.zero]))).trans k2)
  refine ⟨(hg.toOpenPartialHomeomorph _).restrOpen (Ioo (-1) 1) isOpen_Ioo, -1, 1, by simp, ?_⟩
  rw [← hy]
  exact OpenPartialHomeomorph.map_source _ (x := (0 : ℝ)) (by simp)

variable [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]

/-- **Recognition of the half-plane by double covers.** A connected second countable Hausdorff
surface with connected nonempty boundary that is not compact and has only trivial double covers is
homeomorphic to the closed half-plane. -/
theorem nonempty_homeomorph_halfPlane_of_trivialDoubleCovers
    (h : IsManifoldWithBoundaryOfDim M 1) (hb : IsConnected (manifoldBoundary M 1))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) :
    Nonempty (M ≃ₜ EuclideanHalfSpace 2) := by
  have hBc := isClosed_manifoldBoundary h
  set B : Set M := manifoldBoundary M 1 with hBdef
  have hl := DoubleAlong.isClosedEmbedding_inl B hBc
  have hr := DoubleAlong.isClosedEmbedding_inr B hBc
  have hcov : ∀ z, z ∈ range (DoubleAlong.inl B) ∨ z ∈ range (DoubleAlong.inr B) := fun z => by
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := DoubleAlong.exists_inl_or_inr B z
    exacts [.inl ⟨x, rfl⟩, .inr ⟨x, rfl⟩]
  have : T2Space (DoubleAlong B) := DoubleAlong.t2Space B hBc
  have : SecondCountableTopology (DoubleAlong B) := DoubleAlong.secondCountableTopology B hBc
  have : NoncompactSpace (DoubleAlong B) := hl.noncompactSpace
  have : ConnectedSpace (DoubleAlong B) := by
    obtain ⟨x, hx⟩ := hb.nonempty
    refine connectedSpace_iff_univ.2 ?_
    have h1 := (isConnected_range hl.continuous).union
      (⟨DoubleAlong.inl B x, ⟨x, rfl⟩, x, (DoubleAlong.inl_coe_eq_inr B ⟨x, hx⟩).symm⟩ :
        (range (DoubleAlong.inl B) ∩ range (DoubleAlong.inr B)).Nonempty)
      (isConnected_range hr.continuous)
    rwa [eq_univ_of_forall (s := range (DoubleAlong.inl B) ∪ range (DoubleAlong.inr B)) hcov]
      at h1
  obtain ⟨w1, w2⟩ := isManifoldWithBoundaryOfDim_double h
  obtain ⟨e⟩ := nonempty_homeomorph_complex_of_trivialDoubleCovers w1 w2
    (Double.trivialDoubleCoversOn hBc hb.isPreconnected hT)
  -- the two sides in the plane
  have ha := e.isClosedEmbedding.comp hl
  have ha' := e.isClosedEmbedding.comp hr
  have hcov' : ∀ z, z ∈ range (e ∘ DoubleAlong.inl B) ∨ z ∈ range (e ∘ DoubleAlong.inr B) :=
    fun z => (hcov (e.symm z)).imp (fun ⟨x, hx⟩ => ⟨x, by simp [hx]⟩) fun ⟨x, hx⟩ =>
      ⟨x, by simp [hx]⟩
  have hdiff : ∀ x, e (DoubleAlong.inl B x) ∈ range (e ∘ DoubleAlong.inr B) ↔ x ∈ B := by
    refine fun x => ⟨?_, fun hx => ⟨x, congrArg e (DoubleAlong.inl_coe_eq_inr B ⟨x, hx⟩).symm⟩⟩
    rintro ⟨y, hy⟩
    exact ((DoubleAlong.inl_eq_inr_iff B).1 (e.injective hy).symm).2
  have hdiff' : ∀ x, e (DoubleAlong.inr B x) ∈ range (e ∘ DoubleAlong.inl B) → x ∈ B := by
    rintro x ⟨y, hy⟩
    exact ((DoubleAlong.inr_eq_inl_iff B).1 (e.injective hy).symm).2
  rcases nonempty_homeomorph_manifoldBoundary h hb with ⟨⟨θ⟩⟩ | ⟨⟨θ⟩⟩
  · -- the boundary is a line
    let f : ℝ → ℂ := fun t => e (DoubleAlong.inl B (θ.symm t))
    have hf : IsClosedEmbedding f :=
      ha.comp (hBc.isClosedEmbedding_subtypeVal.comp θ.symm.isClosedEmbedding)
    have hfr : ∀ x, e (DoubleAlong.inl B x) ∈ range f ↔ x ∈ B := fun x => by
      constructor
      · rintro ⟨t, ht⟩
        rw [← ha.injective ht]; exact (θ.symm t).2
      · intro hx
        exact ⟨θ ⟨x, hx⟩, by simp [f]⟩
    have hopen : range (e ∘ DoubleAlong.inl B) \ range f = (range (e ∘ DoubleAlong.inr B))ᶜ := by
      ext z
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩ hx'
        exact hx ((hfr x).2 ((hdiff x).1 hx'))
      · intro hz
        obtain ⟨x, rfl⟩ := (hcov' z).resolve_right hz
        exact ⟨⟨x, rfl⟩, fun hx => hz ((hdiff x).2 ((hfr x).1 hx))⟩
    -- an interior point
    obtain ⟨p, hp⟩ : ∃ p, p ∉ B := by
      obtain ⟨y, hy⟩ := hb.nonempty
      obtain ⟨k, -, -, k3⟩ := exists_boundaryChart h hy
      refine ⟨k ⟨-Complex.I, by simp⟩, fun hp => ?_⟩
      have := (k3 _).1 hp
      simp at this
    obtain ⟨H⟩ := nonempty_homeomorph_lowerHalf_of_side hf ha.isClosed_range
      (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩) (hopen ▸ ha'.isClosed_range.isOpen_compl)
      ⟨_, ⟨p, rfl⟩, fun hp' => hp ((hfr p).1 hp')⟩
      fun hu => hp (hdiff' p (hu.symm.subset (mem_univ _)))
    exact ⟨(ha.isEmbedding.toHomeomorph.trans H).trans lowerHalfPlane⟩
  · -- the boundary is not a circle
    exfalso
    have : CompactSpace B := θ.symm.compactSpace
    have hL : IsCompact ((e ∘ DoubleAlong.inl B) '' B) :=
      (isCompact_iff_compactSpace.2 this).image ha.continuous
    obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
    have hX : IsPreconnected (Metric.closedBall (0 : ℂ) R)ᶜ :=
      (isPathConnected_compl_closedBall (by simp [Complex.rank_real_complex]) 0
        R).isConnected.isPreconnected
    have key : ∀ {i : M → ℂ}, IsClosedEmbedding i →
        ¬ (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ (range i)ᶜ := fun {i} hi hsub => by
      have h1 : IsCompact (range i) := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
        hi.isClosed_range (compl_subset_compl.1 hsub)
      have h2 := hi.isCompact_preimage h1
      rw [preimage_range] at h2
      exact noncompact_univ M h2
    have hsub : (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ (range (e ∘ DoubleAlong.inl B))ᶜ ∪
        (range (e ∘ DoubleAlong.inr B))ᶜ := fun z hz => by
      by_contra hz'
      rw [mem_union, not_or, notMem_compl_iff, notMem_compl_iff] at hz'
      obtain ⟨⟨x, rfl⟩, hx⟩ := hz'
      exact hz (hR ⟨x, (hdiff x).1 hx, rfl⟩)
    rcases isPreconnected_iff_subset_of_disjoint.1 hX _ _ ha.isClosed_range.isOpen_compl
      ha'.isClosed_range.isOpen_compl hsub (by
        rw [eq_empty_iff_forall_notMem]
        rintro z ⟨-, h1, h2⟩
        exact (hcov' z).elim h1 h2) with h1 | h1
    · exact key ha h1
    · exact key ha' h1

/-- **The half-plane.** A connected second countable Hausdorff surface `M` with connected nonempty
boundary that is not compact and has `Ȟ¹(M; ℤ₂) = 0` is homeomorphic to the closed half-plane (used
in Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.8.5 (p. 208)). -/
theorem nonempty_homeomorph_halfPlane_of_subsingleton_cohomology_one
    (h : IsManifoldWithBoundaryOfDim M 1) (hb : IsConnected (manifoldBoundary M 1))
    (hM : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1)) :
    Nonempty (M ≃ₜ EuclideanHalfSpace 2) := by
  have := h.chartedSpace
  have := Manifold.locallyCompact_of_finiteDimensional (M := M)
    (modelWithCornersEuclideanHalfSpace 2)
  exact nonempty_homeomorph_halfPlane_of_trivialDoubleCovers h hb
    (Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one hM)

end TopComb.Surface
