module

public import TopComb.TransformationGroups.SmoothSpecial.SpecialManifold
public import TopComb.TransformationGroups.SmoothSpecial.HalfSpaceLift

/-!
# The normal form of special `G`-manifolds

Let `M` be a special `G`-manifold and let `φ : M → X` be a smooth orbit map onto a manifold with
boundary (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
Section VI.6, pp. 327-328). Let `x ∈ M` be a point on a singular orbit, with `K = G_x`, and let
`χ : ℝ₊ × ℝᵐ → X` be any parametrization of a small open subset of `X`. Then there is a slice
`σ : ℝⁿ × ℝᵐ → M` with `φ(σ(v, y)) = χ(‖v‖², y)`: the orbit map is `(v, y) ↦ (‖v‖², y)` in suitable
coordinates of `M`, and the coordinates of `X` can be prescribed.

* `TopComb.IsProductSlice.exists_comp_boundary`, `TopComb.IsProductSlice.exists_comp_interior`:
  the change of slices that belongs to a parametrization of `X`;
* `TopComb.IsSpecialOrbitPoint.exists_normalForm`, `TopComb.IsRegularOrbitPoint.exists_normalForm`:
  the normal form.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Module Filter

open scoped ContDiff Manifold

namespace TopComb

open Whitney

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {K : Subgroup G} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [DistribMulAction K V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] {φ : M → X}

namespace IsProductSlice

variable {σ : V × E → M}

omit [ContMDiffSMul I IM ∞ G M] [LieGroup I ∞ G] in
/-- **Changing the slice by an equivariant diffeomorphism.** -/
theorem comp (h : IsProductSlice I IM K σ) {ψ ψ' : V × E → V × E} {O : Set (V × E)}
    (hO : IsOpen O) (hψ : ContDiff ℝ ∞ ψ) (hψ' : ContDiffOn ℝ ∞ ψ' O) (hψO : ∀ q, ψ q ∈ O)
    (hψ'ψ : ∀ q, ψ' (ψ q) = q) (hψψ' : ∀ q ∈ O, ψ (ψ' q) = q)
    (hK : ∀ (k : K) (v : V) (y : E), ψ (k • v, y) = (k • (ψ (v, y)).1, (ψ (v, y)).2)) :
    IsProductSlice I IM K (σ ∘ ψ) where
  contMDiff := h.contMDiff.comp hψ.contMDiff
  smul k v y := by
    rw [comp_apply, hK, h.smul]
    rfl
  inj g q q' hg := by
    obtain ⟨k, hk, hkq⟩ := h.inj g _ _ hg
    refine ⟨k, hk, ?_⟩
    rw [← hK] at hkq
    have h1 := congrArg ψ' hkq
    rwa [hψ'ψ, hψ'ψ] at h1
  exists_section q := by
    obtain ⟨U, hU, s, hs, hsm, hsec⟩ := h.exists_section (ψ q)
    obtain ⟨U', hU'U, hU', hqU'⟩ := mem_nhds_iff.1 hU
    have hO' : IsOpen (U' ∩ (fun p ↦ (s p).2) ⁻¹' O) :=
      (continuous_snd.comp_continuousOn (hsm.continuousOn.mono hU'U)).isOpen_inter_preimage hU' hO
    refine ⟨U' ∩ (fun p ↦ (s p).2) ⁻¹' O, hO'.mem_nhds ⟨hqU', ?_⟩,
      fun p ↦ ((s p).1, ψ' (s p).2), ?_, ?_, fun p hp ↦ ?_⟩
    · change (s (σ (ψ q))).2 ∈ O
      rw [hs]
      exact hψO q
    · beta_reduce
      rw [comp_apply, hs]
      exact Prod.ext rfl (hψ'ψ q)
    · have hsm' := hsm.mono (inter_subset_left.trans hU'U : U' ∩ (fun p ↦ (s p).2) ⁻¹' O ⊆ U)
      exact (contMDiff_fst.comp_contMDiffOn hsm').prodMk
        (hψ'.contMDiffOn.comp (contMDiff_snd.comp_contMDiffOn hsm') fun p hp ↦ hp.2)
    · rw [comp_apply, hψψ' _ hp.2]
      exact hsec p (hU'U hp.1)

/-- The image in the orbit space of a tube is open. -/
theorem isOpen_range (h : IsProductSlice I IM K σ) (hφ : IsOrbitMap G φ) :
    IsOpen (range (φ ∘ σ)) := by
  have h1 := hφ.isOpenQuotientMap.isOpenMap _ (h.isOpen_saturation isOpen_univ)
  convert h1 using 1
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨σ q, ⟨1, q, mem_univ _, one_smul _ _⟩, rfl⟩
  · rintro ⟨_, ⟨g, q, -, rfl⟩, rfl⟩
    exact ⟨q, (hφ.map_smul _ _).symm⟩

/-- **The invariant functions of a slice** are functions on the orbit space whose composites with
the orbit map are smooth. -/
theorem exists_coordinate_of_isOrbitMap (h : IsProductSlice I IM K σ) (hφ : IsOrbitMap G φ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : V × E → F} (hθ : ContDiff ℝ ∞ θ)
    (hθK : ∀ (k : K) (v : V) (y : E), θ (k • v, y) = θ (v, y)) :
    ∃ τ : X → F, ContMDiffOn IM 𝓘(ℝ, F) ∞ (τ ∘ φ) (φ ⁻¹' range (φ ∘ σ)) ∧
      ∀ q, τ (φ (σ q)) = θ q := by
  classical
  have hwell : ∀ q q', φ (σ q) = φ (σ q') → θ q = θ q' := by
    rintro ⟨v, y⟩ ⟨v', y'⟩ hq
    obtain ⟨g, hg⟩ := hφ.exists_smul_eq hq
    obtain ⟨k, -, hk, rfl⟩ := h.snd_eq hg
    rw [← hk, hθK]
  let τ : X → F := fun x ↦ if hx : ∃ q, φ (σ q) = x then θ hx.choose else 0
  have hτ : ∀ q, τ (φ (σ q)) = θ q := fun q ↦ by
    have hx : ∃ q', φ (σ q') = φ (σ q) := ⟨q, rfl⟩
    have h1 : τ (φ (σ q)) = θ hx.choose := by
      simp only [τ]
      rw [dite_eq_left hx]
    rw [h1, hwell _ _ hx.choose_spec]
  refine ⟨τ, fun p hp ↦ ?_, hτ⟩
  obtain ⟨q, hq⟩ := hp
  obtain ⟨g, rfl⟩ := hφ.exists_smul_eq hq.symm
  refine (h.contMDiffAt_of_comp_smul ?_).contMDiffWithinAt
  have h1 : (fun p : G × (V × E) ↦ (τ ∘ φ) (p.1 • σ p.2)) = fun p ↦ θ p.2 := by
    funext p
    rw [comp_apply, hφ.map_smul, hτ]
  rw [h1]
  exact (hθ.contMDiff.comp contMDiff_snd).contMDiffAt

/-- **The invariant functions of a slice are smooth functions on the orbit space.** -/
theorem exists_coordinate (h : IsProductSlice I IM K σ) (hφ : IsSmoothOrbitMap G IM IX φ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {θ : V × E → F} (hθ : ContDiff ℝ ∞ θ)
    (hθK : ∀ (k : K) (v : V) (y : E), θ (k • v, y) = θ (v, y)) :
    ∃ τ : X → F, ContMDiffOn IX 𝓘(ℝ, F) ∞ τ (range (φ ∘ σ)) ∧ ∀ q, τ (φ (σ q)) = θ q := by
  obtain ⟨τ, h1, h2⟩ := h.exists_coordinate_of_isOrbitMap hφ.toIsOrbitMap hθ hθK
  exact ⟨τ, (hφ.contMDiffOn_iff_comp (h.isOpen_range hφ.toIsOrbitMap)).2 h1, h2⟩

/-- **Normal form at interior points.** Let `K` act trivially on `V = 0`. For every parametrization
`χ` by `E` of an open set in the image of the tube there is a slice `σ'` with
`φ(σ'(v, y)) = χ(y)`. -/
theorem exists_comp_interior [Subsingleton V] [FiniteDimensional ℝ E]
    (h : IsProductSlice I IM K σ) (hφ : IsSmoothOrbitMap G IM IX φ)
    (χ : SmoothParam IX X (univ : Set E))
    (hχ : χ.toFun '' univ ⊆ range (φ ∘ σ)) :
    ∃ σ' : V × E → M, IsProductSlice I IM K σ' ∧ (∀ v y, φ (σ' (v, y)) = χ.toFun y) ∧
      ∀ y y', φ (σ (0, y')) = χ.toFun y → σ' (0, y) = σ (0, y') := by
  obtain ⟨τ, hτ, hτσ⟩ := h.exists_coordinate hφ (θ := Prod.snd) contDiff_snd fun k v y ↦ rfl
  have hf : ContDiff ℝ ∞ (τ ∘ χ.toFun) := by
    rw [← contMDiff_iff_contDiff, ← contMDiffOn_univ]
    exact hτ.comp χ.contMDiffOn_toFun fun y hy ↦ hχ (mem_image_of_mem _ hy)
  have hO : IsOpen ((φ ∘ σ) ⁻¹' (χ.toFun '' univ)) :=
    χ.isOpen_image.preimage (hφ.continuous.comp h.contMDiff.continuous)
  have hf' : ContDiffOn ℝ ∞ (χ.invFun ∘ φ ∘ σ) ((φ ∘ σ) ⁻¹' (χ.toFun '' univ)) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 := (hφ.contMDiffOn_iff_comp χ.isOpen_image).1 χ.contMDiffOn_invFun
    exact h1.comp h.contMDiff.contMDiffOn fun q hq ↦ hq
  have hστ : ∀ y, φ (σ (0, τ (χ.toFun y))) = χ.toFun y := fun y ↦ by
    obtain ⟨⟨v, y'⟩, hy'⟩ := hχ (mem_image_of_mem χ.toFun (mem_univ y))
    obtain rfl : v = 0 := Subsingleton.elim _ _
    rw [← hy', comp_apply, hτσ]
  have hτe : ∀ v y', φ (σ (v, y')) = φ (σ (0, y')) := fun v y' ↦ by rw [Subsingleton.elim v 0]
  refine ⟨σ ∘ fun q ↦ (q.1, τ (χ.toFun q.2)), h.comp (ψ' := fun q ↦ (q.1, χ.invFun (φ (σ q)))) hO
    (contDiff_fst.prodMk (hf.comp contDiff_snd)) (contDiff_fst.contDiffOn.prodMk hf')
    (fun q ↦ ?_) (fun q ↦ ?_) (fun q hq ↦ ?_) (fun k v y ↦ rfl), fun v y ↦ ?_, fun y y' hy ↦ ?_⟩
  · refine ⟨q.2, mem_univ _, ?_⟩
    rw [comp_apply, hτe, hστ]
  · refine Prod.ext rfl ?_
    rw [hτe, hστ, χ.left_inv _ (mem_univ _)]
  · refine Prod.ext rfl ?_
    change τ (χ.toFun (χ.invFun ((φ ∘ σ) q))) = q.2
    rw [χ.right_inv hq, comp_apply, hτσ]
  · rw [comp_apply, hτe, hστ]
  · rw [comp_apply, ← hy, hτσ]

/-- **Normal form at boundary points.** Let `K` act on `V` by isometries, transitively on the
spheres. For every parametrization `χ` by `ℝ₊ × E` of an open set in the image of the tube there is
a slice `σ'` with `φ(σ'(v, y)) = χ(‖v‖², y)`. -/
theorem exists_comp_boundary [SMulCommClass ℝ K V] [Nontrivial V] [FiniteDimensional ℝ E]
    (hnorm : ∀ (k : K) (v : V), ‖k • v‖ = ‖v‖) (htrans : ∀ v w : V, ‖v‖ = ‖w‖ → ∃ k : K, k • v = w)
    (h : IsProductSlice I IM K σ) (hφ : IsSmoothOrbitMap G IM IX φ)
    (χ : SmoothParam IX X (halfSpace E)) (hχ : χ.toFun '' halfSpace E ⊆ range (φ ∘ σ)) :
    ∃ σ' : V × E → M, IsProductSlice I IM K σ' ∧
      (∀ v y, φ (σ' (v, y)) = χ.toFun (‖v‖ ^ 2, y)) ∧
      ∀ y y', φ (σ (0, y')) = χ.toFun (0, y) → σ' (0, y) = σ (0, y') := by
  obtain ⟨τ, hτ, hτσ⟩ := h.exists_coordinate hφ (θ := normSqMap) contDiff_normSqMap
    fun k v y ↦ by simp only [normSqMap, hnorm]
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  have hφc : Continuous (φ ∘ σ) := hφ.continuous.comp h.contMDiff.continuous
  -- The orbit of `σ(v, y)` depends on `‖v‖` and `y`.
  have horb : ∀ (v : V) (y : E), φ (σ (√(‖v‖ ^ 2) • e, y)) = φ (σ (v, y)) := fun v y ↦ by
    obtain ⟨k, hk⟩ := htrans v (√(‖v‖ ^ 2) • e) (by
      rw [Real.sqrt_sq (norm_nonneg _), norm_smul, he, mul_one, norm_norm])
    rw [← hk, h.smul, hφ.map_smul]
  let ι : ℝ × E → V × E := fun p ↦ (√p.1 • e, p.2)
  have hι : Continuous ι :=
    ((Real.continuous_sqrt.comp continuous_fst).smul continuous_const).prodMk continuous_snd
  have hιn : ∀ p : ℝ × E, 0 ≤ p.1 → normSqMap (ι p) = p := fun p hp ↦ by
    refine Prod.ext ?_ rfl
    change ‖√p.1 • e‖ ^ 2 = p.1
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]
  have hτι : ∀ p ∈ halfSpace E, φ (σ (ι (τ (χ.toFun p)))) = χ.toFun p := fun p hp ↦ by
    obtain ⟨⟨v, y⟩, hy⟩ := hχ (mem_image_of_mem χ.toFun hp)
    rw [← hy, comp_apply, hτσ]
    exact horb v y
  let f : ℝ × E → ℝ × E := τ ∘ χ.toFun
  let g : ℝ × E → ℝ × E := fun p ↦ χ.invFun (φ (σ (ι p)))
  let U' : Set (ℝ × E) := (fun p ↦ φ (σ (ι p))) ⁻¹' (χ.toFun '' halfSpace E)
  have hU' : IsOpen U' := χ.isOpen_image.preimage (hφc.comp hι)
  have hgθ : g ∘ normSqMap (V := V) = χ.invFun ∘ φ ∘ σ := by
    funext ⟨v, y⟩
    exact congrArg χ.invFun (horb v y)
  have hU'θ : normSqMap (V := V) ⁻¹' U' = (φ ∘ σ) ⁻¹' (χ.toFun '' halfSpace E) := by
    ext ⟨v, y⟩
    change φ (σ (√(‖v‖ ^ 2) • e, y)) ∈ χ.toFun '' halfSpace E ↔
      φ (σ (v, y)) ∈ χ.toFun '' halfSpace E
    rw [horb]
  have hfn : ∀ p ∈ (univ : Set (ℝ × E)), 0 ≤ p.1 → 0 ≤ (f p).1 := fun p _ hp ↦ by
    obtain ⟨⟨v, y⟩, hy⟩ := hχ (mem_image_of_mem χ.toFun (show p ∈ halfSpace E from hp))
    change 0 ≤ (τ (χ.toFun p)).1
    rw [← hy, comp_apply, hτσ]
    exact normSqMap_nonneg _
  have hf : SmoothOnHalf f univ := by
    refine smoothHalf_iff_contDiffOn.2 ?_
    rw [← contMDiffOn_iff_contDiffOn]
    exact hτ.comp χ.contMDiffOn_toFun fun y hy ↦ hχ (mem_image_of_mem _ hy)
  have hg : SmoothOnHalf g U' := by
    rw [smoothOnHalf_iff_contDiffOn_comp (V := V) hU', hgθ, hU'θ, ← contMDiffOn_iff_contDiffOn]
    have h1 := (hφ.contMDiffOn_iff_comp χ.isOpen_image).1 χ.contMDiffOn_invFun
    exact h1.comp h.contMDiff.contMDiffOn fun q hq ↦ hq
  have hfU' : ∀ p ∈ (univ : Set (ℝ × E)), 0 ≤ p.1 → f p ∈ U' := fun p _ hp ↦
    ⟨p, hp, (hτι p hp).symm⟩
  have hgf : ∀ p ∈ (univ : Set (ℝ × E)), 0 ≤ p.1 → g (f p) = p := fun p _ hp ↦ by
    change χ.invFun (φ (σ (ι (τ (χ.toFun p))))) = p
    rw [hτι p hp, χ.left_inv p hp]
  have hfg : ∀ p ∈ U', 0 ≤ p.1 → f (g p) = p := fun p hp hp0 ↦ by
    change τ (χ.toFun (χ.invFun (φ (σ (ι p))))) = p
    rw [χ.right_inv hp, hτσ, hιn p hp0]
  have H : IsHalfInverse f g univ U' := .of_inverse isOpen_univ hU' hf hg hfn
    (fun p hp _ ↦ χ.invFun_mem hp) hfU' (fun p _ _ ↦ mem_univ _) hgf hfg
  have H' : IsHalfInverse g f U' univ := .of_inverse hU' isOpen_univ hg hf
    (fun p hp _ ↦ χ.invFun_mem hp) hfn (fun p _ _ ↦ mem_univ _) hfU' hfg hgf
  have hcov : ∀ q : V × E, normSqMap (liftMap f q) = f (normSqMap q) := fun q ↦
    H.normSqMap_liftMap (mem_univ _)
  have hφσ : ∀ q : V × E, φ (σ (liftMap f q)) = χ.toFun (normSqMap q) := fun q ↦ by
    have h1 := horb (liftMap f q).1 (liftMap f q).2
    change φ (σ (ι (normSqMap (liftMap f q)))) = _ at h1
    rw [hcov] at h1
    exact h1.symm.trans (hτι _ (normSqMap_nonneg q))
  refine ⟨σ ∘ liftMap f, h.comp (ψ' := liftMap g) (hU'.preimage contDiff_normSqMap.continuous)
    ?_ (H'.contDiffOn_liftMap hU' isOpen_univ) (fun q ↦ ?_)
    (fun q ↦ H.liftMap_liftMap (mem_univ _)) (fun q hq ↦ H'.liftMap_liftMap hq)
    fun k v y ↦ ?_, fun v y ↦ hφσ (v, y), fun y y' hy ↦ ?_⟩
  · have h1 := H.contDiffOn_liftMap (V := V) isOpen_univ hU'
    rwa [preimage_univ, contDiffOn_univ] at h1
  · rw [mem_preimage, hcov]
    exact hfU' _ (mem_univ _) (normSqMap_nonneg q)
  · exact liftMap_smul hnorm f k (v, y)
  · have h1 : f (0, y) = (0, y') := by
      change τ (χ.toFun (0, y)) = _
      rw [← hy, hτσ]
      simp [normSqMap]
    rw [comp_apply]
    congr 1
    simp only [liftMap, normSqMap, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, h1, Real.sqrt_zero, zero_smul]

end IsProductSlice

/-! ### Special manifolds -/

section Special

variable [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M]
  {m : ℕ} {x : M}

/-- **Transitive orthogonal representations** are transitive on all spheres. -/
theorem IsSphereTransitive.exists_eq {L : Type*} [Group L] {n : ℕ}
    {ρ : L →* Matrix.orthogonalGroup (Fin n) ℝ} (h : IsSphereTransitive ρ)
    {v w : EuclideanSpace ℝ (Fin n)} (hvw : ‖v‖ = ‖w‖) : ∃ l : L, orthogonalOp ρ l v = w := by
  by_cases hv : v = 0
  · subst hv
    rw [norm_zero, eq_comm, norm_eq_zero] at hvw
    exact ⟨1, by rw [hvw, map_zero]⟩
  · have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    obtain ⟨l, hl⟩ := h (‖v‖⁻¹ • v) (‖v‖⁻¹ • w)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'])
      (by rw [norm_smul, norm_inv, norm_norm, ← hvw, inv_mul_cancel₀ hv'])
    refine ⟨l, ?_⟩
    rw [map_smul] at hl
    exact smul_right_injective _ (inv_ne_zero hv') hl

omit [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M] in
/-- **The normal form for a given slice.** Let `φ : M → X` be a smooth orbit map, and let
`σ₀ : ℝⁿ × ℝᵐ → M` be a slice with `σ₀(0, 0) = x`, where `K` acts on `ℝⁿ` through a transitive
representation `ρ`. The point `φ(x)` has a neighbourhood `W` such that every parametrization
`χ : ℝ₊ × ℝᵐ → X` of an open subset of `W` lifts to a slice `σ : ℝⁿ × ℝᵐ → M` for `ρ` with
`φ(σ(v, y)) = χ(‖v‖², y)`. If `χ(0, y) = φ(x)`, then `σ(0, y) = x`. -/
theorem IsProductSlice.exists_normalForm {K : Subgroup G} {n : ℕ}
    {ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ} (hn : 0 < n) (ht : IsSphereTransitive ρ)
    {σ₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M}
    (hσ₀ : letI := orthogonalDistribMulAction ρ; IsProductSlice I IM K σ₀) (hσ₀x : σ₀ (0, 0) = x)
    (hφ : IsSmoothOrbitMap G IM IX φ) :
    ∃ W : Set X, IsOpen W ∧ φ x ∈ W ∧
        ∀ χ : SmoothParam IX X (halfSpace (EuclideanSpace ℝ (Fin m))),
          χ.toFun '' halfSpace _ ⊆ W →
          letI := orthogonalDistribMulAction ρ
          ∃ σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M,
            IsProductSlice I IM K σ ∧
            (∀ v y, φ (σ (v, y)) = χ.toFun (‖v‖ ^ 2, y)) ∧
            ∀ y, χ.toFun (0, y) = φ x → σ (0, y) = x := by
  let _ := orthogonalDistribMulAction ρ
  have : SMulCommClass ℝ K (EuclideanSpace ℝ (Fin n)) :=
    ⟨fun c l v ↦ (map_smul (orthogonalOp ρ l) c v).symm⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨range (φ ∘ σ₀), hσ₀.isOpen_range hφ.toIsOrbitMap, ⟨(0, 0), congrArg φ hσ₀x⟩,
    fun χ hχ ↦ ?_⟩
  obtain ⟨σ, hσ, hσχ, hσ0⟩ := hσ₀.exists_comp_boundary (fun l v ↦ norm_orthogonalOp_apply ρ l v)
    (fun v w hvw ↦ ht.exists_eq hvw) hφ χ hχ
  refine ⟨σ, hσ, hσχ, fun y hy ↦ ?_⟩
  rw [hσ0 y 0 (by rw [hσ₀x, hy]), hσ₀x]

/-- **The normal form at a special singular point** (Bredon, *Introduction to Compact
Transformation Groups*, Section VI.6, p. 328). Let `φ : M → X` be a smooth orbit map, and let `x` be
a special singular point with `K = G_x` acting on `ℝⁿ` through `ρ`. The point `φ(x)` has a
neighbourhood `W` such that every parametrization `χ : ℝ₊ × ℝᵐ → X` of an open subset of `W` lifts
to a slice `σ : ℝⁿ × ℝᵐ → M` with `φ(σ(v, y)) = χ(‖v‖², y)`. If `χ(0, y) = φ(x)`, then
`σ(0, y) = x`. -/
theorem IsSpecialOrbitPoint.exists_normalForm (hx : IsSpecialOrbitPoint I G IM m x)
    (hφ : IsSmoothOrbitMap G IM IX φ) :
    ∃ (n : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin n) ℝ),
      Continuous ρ ∧ 0 < n ∧ IsSphereTransitive ρ ∧ ∃ W : Set X, IsOpen W ∧ φ x ∈ W ∧
        ∀ χ : SmoothParam IX X (halfSpace (EuclideanSpace ℝ (Fin m))),
          χ.toFun '' halfSpace _ ⊆ W →
          letI := orthogonalDistribMulAction ρ
          ∃ σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M,
            IsProductSlice I IM (stabilizer G x) σ ∧
            (∀ v y, φ (σ (v, y)) = χ.toFun (‖v‖ ^ 2, y)) ∧
            ∀ y, χ.toFun (0, y) = φ x → σ (0, y) = x := by
  obtain ⟨n, ρ, hρ, hn, ht, σ₀, hσ₀, hσ₀x⟩ := hx.exists_isProductSlice
  obtain ⟨W, hW, hxW, h⟩ := hσ₀.exists_normalForm hn ht hσ₀x hφ
  exact ⟨n, ρ, hρ, hn, ht, W, hW, hxW, h⟩

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M]
  [SecondCountableTopology M]

/-- **The normal form at a regular point.** Let `φ : M → X` be a smooth orbit map, and let `x` be a
regular point with `K = G_x`. The point `φ(x)` has a neighbourhood `W` such that every
parametrization `χ : ℝᵐ⁺¹ → X` of an open subset of `W` lifts to a slice `σ`, with trivial action
of `K` on `ℝᵐ⁺¹`, such that `φ(σ(y)) = χ(y)`. If `χ(y) = φ(x)`, then `σ(y) = x`. The slice is given
as a product slice with `V = ℝ⁰`. -/
theorem IsRegularOrbitPoint.exists_normalForm (hx : IsRegularOrbitPoint I G EM m x)
    (hφ : IsSmoothOrbitMap G IM IX φ) :
    ∃ W : Set X, IsOpen W ∧ φ x ∈ W ∧
      ∀ χ : SmoothParam IX X (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        χ.toFun '' univ ⊆ W →
        letI := orthogonalDistribMulAction (1 : stabilizer G x →* Matrix.orthogonalGroup (Fin 0) ℝ)
        ∃ σ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (m + 1)) → M,
          IsProductSlice I IM (stabilizer G x) σ ∧ (∀ v y, φ (σ (v, y)) = χ.toFun y) ∧
          ∀ y, χ.toFun y = φ x → σ (0, y) = x := by
  let _ := orthogonalDistribMulAction (1 : stabilizer G x →* Matrix.orthogonalGroup (Fin 0) ℝ)
  obtain ⟨σ₀, hσ₀, hσ₀x⟩ := hx.exists_isProductSlice (IM := IM)
  refine ⟨range (φ ∘ σ₀), hσ₀.isOpen_range hφ.toIsOrbitMap, ⟨(0, 0), congrArg φ hσ₀x⟩,
    fun χ hχ ↦ ?_⟩
  obtain ⟨σ, hσ, hσχ, hσ0⟩ := hσ₀.exists_comp_interior hφ χ hχ
  refine ⟨σ, hσ, hσχ, fun y hy ↦ ?_⟩
  rw [hσ0 y 0 (by rw [hσ₀x, hy]), hσ₀x]

end Special

end TopComb
