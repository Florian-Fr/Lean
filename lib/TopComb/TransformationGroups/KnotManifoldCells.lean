module

public import TopComb.TransformationGroups.KnotManifoldPairs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Pairs of parallel vectors over a space

Let `w : Z → ℂ` be a map and let `V` be a real inner product space. The space
`TopComb.ParallelPairs w V` consists of the `(z, u, v)`, `u, v ∈ V`, with

  `|u|² + |v|² = |w(z)|`, `|u|² - |v|² = Re w(z)`, `2⟨u, v⟩ = Im w(z)`.

Then `u` and `v` are real multiples of one unit vector. For `V = ℝⁿ` this is the part over the
singular orbits of the `O(n)`-spaces of Section V.10 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972). Let `Q` be the part over the zeros of `w`.

* `TopComb.ParallelPairs.cellMap`: for `𝕜 = ℝ` or `ℂ` and `V = V' × 𝕜` the map
  `(τ, (z, a, b)) ↦ (z, (aτ, s a), (bτ, s b))`, `s = √(1 - |τ|²)`, from `D(V') × P(w, 𝕜)` to
  `P(w, V)` is a relative homeomorphism onto the pair `(P(w, V), P(w, V'))`
  (`TopComb.ParallelPairs.surjective_cellMap`, `TopComb.ParallelPairs.injOn_cellMap`).
* `TopComb.ParallelPairs.isAcyclicPair_prod`: if `(P(w, V'), Q)` and `(P(w, 𝕜), Q)` are acyclic,
  so is `(P(w, V' × 𝕜), Q)`.
* `TopComb.ParallelPairs.isAcyclicPair_of_finrank`: if `(P(w, 𝕜), Q)` is acyclic, so is
  `(P(w, V), Q)` for every real inner product space `V` whose dimension is a positive multiple of
  that of `𝕜`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology TopComb.Cech

namespace TopComb

universe v

variable {Z : Type} [TopologicalSpace Z] (w : C(Z, ℂ))

/-- **Pairs of parallel vectors**: the `(z, u, v)` with `|u|² + |v|² = |w(z)|`,
`|u|² - |v|² = Re w(z)` and `2⟨u, v⟩ = Im w(z)`; the inner product is written in terms of the
norm. -/
def ParallelPairs (V : Type) [NormedAddCommGroup V] : Type :=
  {p : Z × V × V // ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 = ‖w p.1‖ ∧
    ‖p.2.1‖ ^ 2 - ‖p.2.2‖ ^ 2 = (w p.1).re ∧
    ‖p.2.1 + p.2.2‖ ^ 2 - ‖p.2.1‖ ^ 2 - ‖p.2.2‖ ^ 2 = (w p.1).im}

namespace ParallelPairs

variable (V : Type) [NormedAddCommGroup V]

instance : TopologicalSpace (ParallelPairs w V) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance [T2Space Z] : T2Space (ParallelPairs w V) :=
  inferInstanceAs (T2Space (Subtype _))

variable {w V}

theorem isClosedEmbedding_val :
    IsClosedEmbedding (Subtype.val : ParallelPairs w V → Z × V × V) := by
  refine IsClosed.isClosedEmbedding_subtypeVal (s := {p : Z × V × V |
    ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 = ‖w p.1‖ ∧ ‖p.2.1‖ ^ 2 - ‖p.2.2‖ ^ 2 = (w p.1).re ∧
      ‖p.2.1 + p.2.2‖ ^ 2 - ‖p.2.1‖ ^ 2 - ‖p.2.2‖ ^ 2 = (w p.1).im}) ?_
  exact ((isClosed_eq (by fun_prop) (by fun_prop)).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))))

instance [CompactSpace Z] [ProperSpace V] : CompactSpace (ParallelPairs w V) := by
  obtain ⟨C, hC⟩ := (isCompact_range w.continuous.norm).bddAbove
  have hK : IsCompact ((univ : Set Z) ×ˢ
      (closedBall (0 : V) (Real.sqrt C) ×ˢ closedBall (0 : V) (Real.sqrt C))) :=
    isCompact_univ.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine isCompact_univ_iff.1 ((isClosedEmbedding_val.isCompact_preimage hK).of_isClosed_subset
    isClosed_univ fun p _ => ?_)
  have h₁ := p.2.1
  have h₂ : ‖w p.1.1‖ ≤ C := hC ⟨_, rfl⟩
  refine ⟨trivial, mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_),
    mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_)⟩
  · nlinarith [sq_nonneg ‖p.1.2.2‖]
  · nlinarith [sq_nonneg ‖p.1.2.1‖]

variable (w V)

/-- The projection to `Z`. -/
def base (p : ParallelPairs w V) : Z := p.1.1

theorem continuous_base : Continuous (base w V) := continuous_fst.comp continuous_subtype_val

/-- The part of the space of pairs over the zeros of `w`. -/
def zeros : Set (ParallelPairs w V) := {p | w p.1.1 = 0}

theorem isClosed_zeros : IsClosed (zeros w V) :=
  isClosed_eq (w.continuous.comp (continuous_base w V)) continuous_const

variable {w V}

theorem eq_zero_of_mem_zeros {p : ParallelPairs w V} (hp : p ∈ zeros w V) :
    p.1.2.1 = 0 ∧ p.1.2.2 = 0 := by
  have h := p.2.1
  rw [show w p.1.1 = 0 from hp, norm_zero] at h
  constructor <;> refine norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_) <;>
    linarith [sq_nonneg ‖p.1.2.1‖, sq_nonneg ‖p.1.2.2‖]

/-! ### Isometries -/

section Isometry

variable {V' : Type} [NormedAddCommGroup V']

/-- The map of spaces of pairs of an additive map that preserves the norm. -/
def map (f : V →+ V') (hf : ∀ x, ‖f x‖ = ‖x‖) (p : ParallelPairs w V) : ParallelPairs w V' :=
  ⟨(p.1.1, f p.1.2.1, f p.1.2.2), by simpa only [← map_add, hf] using p.2⟩

theorem continuous_map (f : V →+ V') (hf : ∀ x, ‖f x‖ = ‖x‖) (hc : Continuous f) :
    Continuous (map (w := w) f hf) :=
  Continuous.subtype_mk (by fun_prop) _

/-- **Isometric spaces of vectors have homeomorphic spaces of pairs.** -/
def homeomorph [NormedSpace ℝ V] [NormedSpace ℝ V'] (e : V ≃ₗᵢ[ℝ] V') :
    ParallelPairs w V ≃ₜ ParallelPairs w V' where
  toFun := map (e : V →+ V') e.norm_map
  invFun := map (e.symm : V' →+ V) e.symm.norm_map
  left_inv _ := Subtype.ext (Prod.ext rfl
    (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)))
  right_inv _ := Subtype.ext (Prod.ext rfl
    (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)))
  continuous_toFun := continuous_map _ _ e.continuous
  continuous_invFun := continuous_map _ _ e.symm.continuous

end Isometry

/-! ### Parallel vectors -/

/-- **The two vectors are real multiples of one unit vector.** -/
theorem exists_unit [InnerProductSpace ℝ V] [Nontrivial V] (p : ParallelPairs w V) :
    ∃ (e : V) (α β : ℝ), ‖e‖ = 1 ∧ p.1.2.1 = α • e ∧ p.1.2.2 = β • e := by
  obtain ⟨⟨z, u, v⟩, h₁, h₂, h₃⟩ := p
  dsimp only at h₁ h₂ h₃ ⊢
  have key : (‖u + v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 = (2 * (‖u‖ * ‖v‖)) ^ 2 := by
    have h := Complex.sq_norm (w z)
    rw [Complex.normSq_apply, ← h₁, ← h₂, ← h₃] at h
    linear_combination -h
  have hray : SameRay ℝ u v ∨ SameRay ℝ u (-v) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 key with h | h
    · refine Or.inl (sameRay_iff_norm_add.2 ?_)
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      linear_combination h
    · refine Or.inr (sameRay_iff_norm_sub.2 ?_)
      rw [sub_neg_eq_add, norm_neg]
      refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
      rw [sq_abs]
      linear_combination h
  -- a pair on one ray is a pair of multiples of a unit vector
  have unit : ∀ v : V, SameRay ℝ u v → ∃ (e : V) (α β : ℝ), ‖e‖ = 1 ∧ u = α • e ∧ v = β • e := by
    intro v hv
    by_cases hu : u = 0
    · by_cases hv0 : v = 0
      · obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
        exact ⟨e, 0, 0, he, by rw [hu, zero_smul], by rw [hv0, zero_smul]⟩
      · refine ⟨‖v‖⁻¹ • v, 0, ‖v‖, ?_, by rw [hu, zero_smul], ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
        · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), one_smul]
    · have hu' := norm_ne_zero_iff.2 hu
      refine ⟨‖u‖⁻¹ • u, ‖u‖, ‖v‖, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu']
      · rw [smul_smul, mul_inv_cancel₀ hu', one_smul]
      · have h := hv.norm_smul_eq
        rw [smul_comm, ← h, smul_smul, inv_mul_cancel₀ hu', one_smul]
  rcases hray with h | h
  · exact unit v h
  · obtain ⟨e, α, β, he, hu, hv⟩ := unit _ h
    exact ⟨e, α, -β, he, hu, by rw [neg_smul, ← hv, neg_neg]⟩

/-! ### The cell map -/

section Cell

variable {𝕜 : Type} [RCLike 𝕜] {V' : Type} [NormedAddCommGroup V'] [NormedSpace 𝕜 V']

/-- `√(1 - |τ|²)`. -/
def height (τ : closedBall (0 : V') 1) : ℝ := Real.sqrt (1 - ‖(τ : V')‖ ^ 2)

theorem height_sq (τ : closedBall (0 : V') 1) : height τ ^ 2 = 1 - ‖(τ : V')‖ ^ 2 :=
  Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 τ.2)))

theorem height_nonneg (τ : closedBall (0 : V') 1) : 0 ≤ height τ := Real.sqrt_nonneg _

variable (𝕜) in
/-- The vector `a ↦ (aτ, √(1 - |τ|²) a)` of `V' × 𝕜`. -/
def cellVec (τ : closedBall (0 : V') 1) (a : 𝕜) : WithLp 2 (V' × 𝕜) :=
  WithLp.toLp 2 (a • (τ : V'), (height τ : 𝕜) * a)

theorem cellVec_add (τ : closedBall (0 : V') 1) (a b : 𝕜) :
    cellVec 𝕜 τ a + cellVec 𝕜 τ b = cellVec 𝕜 τ (a + b) := by
  simp only [cellVec, ← WithLp.toLp_add, Prod.mk_add_mk, add_smul, mul_add]

theorem norm_cellVec (τ : closedBall (0 : V') 1) (a : 𝕜) : ‖cellVec 𝕜 τ a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖a • (τ : V')‖ ^ 2 + ‖(height τ : 𝕜) * a‖ ^ 2 = _
  rw [norm_smul, norm_mul, RCLike.norm_ofReal, mul_pow, mul_pow, sq_abs, height_sq]
  ring

/-- **The cell map** `(τ, (z, a, b)) ↦ (z, (aτ, s a), (bτ, s b))`, `s = √(1 - |τ|²)`. -/
def cellMap (x : closedBall (0 : V') 1 × ParallelPairs w 𝕜) :
    ParallelPairs w (WithLp 2 (V' × 𝕜)) :=
  ⟨(x.2.1.1, cellVec 𝕜 x.1 x.2.1.2.1, cellVec 𝕜 x.1 x.2.1.2.2), by
    simpa only [cellVec_add, norm_cellVec] using x.2.2⟩

theorem continuous_cellMap :
    Continuous (cellMap (w := w) : closedBall (0 : V') 1 × ParallelPairs w 𝕜 → _) := by
  have h : Continuous fun y : closedBall (0 : V') 1 × 𝕜 => cellVec 𝕜 y.1 y.2 := by
    refine (WithLp.prod_continuous_toLp 2 V' 𝕜).comp ((by fun_prop : Continuous
      fun y : closedBall (0 : V') 1 × 𝕜 => y.2 • (y.1 : V')).prodMk
        (Continuous.mul ?_ (by fun_prop)))
    refine RCLike.continuous_ofReal.comp (Real.continuous_sqrt.comp ?_)
    fun_prop
  have hv : Continuous (Subtype.val : ParallelPairs w 𝕜 → Z × 𝕜 × 𝕜) := continuous_subtype_val
  refine Continuous.subtype_mk ?_ _
  exact (continuous_fst.comp (hv.comp continuous_snd)).prodMk
    ((h.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_snd.comp (hv.comp continuous_snd))))).prodMk
      (h.comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_snd.comp (hv.comp continuous_snd))))))

variable (w V' 𝕜) in
/-- The pairs of vectors of `V' ⊆ V' × 𝕜`. -/
def face : Set (ParallelPairs w (WithLp 2 (V' × 𝕜))) := {p | p.1.2.1.snd = 0 ∧ p.1.2.2.snd = 0}

omit [NormedSpace 𝕜 V'] in
theorem isClosed_face : IsClosed (face w 𝕜 V') := by
  have hv : Continuous (Subtype.val : ParallelPairs w (WithLp 2 (V' × 𝕜)) → _) :=
    continuous_subtype_val
  have h : Continuous (WithLp.snd : WithLp 2 (V' × 𝕜) → 𝕜) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 V' 𝕜)
  exact (isClosed_eq (h.comp (continuous_fst.comp (continuous_snd.comp hv))) continuous_const).inter
    (isClosed_eq (h.comp (continuous_snd.comp (continuous_snd.comp hv))) continuous_const)

omit [NormedSpace 𝕜 V'] in
theorem zeros_subset_face : zeros w (WithLp 2 (V' × 𝕜)) ⊆ face w 𝕜 V' := fun p hp => by
  obtain ⟨h₁, h₂⟩ := eq_zero_of_mem_zeros hp
  exact ⟨by rw [h₁]; rfl, by rw [h₂]; rfl⟩

theorem cellMap_preimage_face : cellMap ⁻¹' face w 𝕜 V' =
    {τ : closedBall (0 : V') 1 | height τ = 0} ×ˢ univ ∪ univ ×ˢ zeros w 𝕜 := by
  ext ⟨τ, p⟩
  have e : (τ, p) ∈ cellMap ⁻¹' face w 𝕜 V' ↔
      (height τ : 𝕜) * p.1.2.1 = 0 ∧ (height τ : 𝕜) * p.1.2.2 = 0 := Iff.rfl
  have e' : (τ, p) ∈ ({τ : closedBall (0 : V') 1 | height τ = 0} ×ˢ univ ∪ univ ×ˢ zeros w 𝕜 :
      Set (closedBall (0 : V') 1 × ParallelPairs w 𝕜)) ↔ height τ = 0 ∨ p ∈ zeros w 𝕜 :=
    or_congr (and_iff_left trivial) (and_iff_right trivial)
  rw [e, e', mul_eq_zero, mul_eq_zero, RCLike.ofReal_eq_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hτ : height τ = 0
    · exact Or.inl hτ
    · refine Or.inr (norm_eq_zero.1 ?_)
      rw [← p.2.1, h.1.resolve_left hτ, h.2.resolve_left hτ]
      simp
  · rcases h with h | h
    · exact ⟨Or.inl h, Or.inl h⟩
    · obtain ⟨h₁, h₂⟩ := eq_zero_of_mem_zeros h
      exact ⟨Or.inr h₁, Or.inr h₂⟩

/-- **The cell map is injective off the preimage of the face.** -/
theorem injOn_cellMap : InjOn (cellMap (w := w) : closedBall (0 : V') 1 × ParallelPairs w 𝕜 → _)
    (cellMap ⁻¹' face w 𝕜 V')ᶜ := by
  rw [cellMap_preimage_face]
  rintro ⟨τ, ⟨⟨z, a, b⟩, h₁, h₂⟩⟩ hx ⟨τ', ⟨⟨z', a', b'⟩, h₁', h₂'⟩⟩ - h
  replace hx : height τ ≠ 0 ∧ w z ≠ 0 :=
    ⟨fun h => hx (Or.inl ⟨h, trivial⟩), fun h => hx (Or.inr ⟨trivial, h⟩)⟩
  have hz : z = z' := congrArg (fun p => p.1.1) h
  subst hz
  have ea : cellVec 𝕜 τ a = cellVec 𝕜 τ' a' := congrArg (fun p => p.1.2.1) h
  have eb : cellVec 𝕜 τ b = cellVec 𝕜 τ' b' := congrArg (fun p => p.1.2.2) h
  have ea₂ : (height τ : 𝕜) * a = (height τ' : 𝕜) * a' := congrArg WithLp.snd ea
  have eb₂ : (height τ : 𝕜) * b = (height τ' : 𝕜) * b' := congrArg WithLp.snd eb
  dsimp only at h₁ h₁'
  have hw : ‖w z‖ ≠ 0 := norm_ne_zero_iff.2 hx.2
  have hh : height τ = height τ' := by
    refine (sq_eq_sq₀ (height_nonneg _) (height_nonneg _)).1 (mul_right_cancel₀ hw ?_)
    have e₁ := congrArg (‖·‖ ^ 2) ea₂
    have e₂ := congrArg (‖·‖ ^ 2) eb₂
    simp only [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs] at e₁ e₂
    conv_lhs => rw [← h₁]
    conv_rhs => rw [← h₁']
    linear_combination e₁ + e₂
  have h0 : (height τ : 𝕜) ≠ 0 := by exact_mod_cast hx.1
  rw [← hh] at ea₂ eb₂
  obtain rfl := mul_left_cancel₀ h0 ea₂
  obtain rfl := mul_left_cancel₀ h0 eb₂
  have ha : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hab
    push Not at hab
    rw [hab.1, hab.2] at h₁
    exact hw (by rw [← h₁]; simp)
  have hτ : τ = τ' := by
    refine Subtype.ext ?_
    rcases ha with ha | ha
    · exact smul_right_injective V' ha (congrArg WithLp.fst ea)
    · exact smul_right_injective V' ha (congrArg WithLp.fst eb)
  rw [hτ]

end Cell

section Acyclic

variable {𝕜 : Type} [RCLike 𝕜] {V' : Type} [NormedAddCommGroup V'] [NormedSpace 𝕜 V']
  [InnerProductSpace ℝ V'] [IsScalarTower ℝ 𝕜 V']

/-- **The cell map is onto.** -/
theorem surjective_cellMap : Function.Surjective
    (cellMap (w := w) : closedBall (0 : V') 1 × ParallelPairs w 𝕜 → _) := fun p => by
  obtain ⟨e, α, β, he, hu, hv⟩ := exists_unit p
  obtain ⟨μ, hμ, hc⟩ : ∃ μ : 𝕜, ‖μ‖ = 1 ∧ (‖e.snd‖ : 𝕜) * μ = e.snd := by
    by_cases h : e.snd = 0
    · exact ⟨1, norm_one, by rw [h, norm_zero, RCLike.ofReal_zero, zero_mul]⟩
    · have h' : (‖e.snd‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      refine ⟨e.snd / ‖e.snd‖, ?_, mul_div_cancel₀ _ h'⟩
      rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.2 h)]
  have hμ0 : μ ≠ 0 := norm_ne_zero_iff.1 (hμ ▸ one_ne_zero)
  have hsq : ‖e.fst‖ ^ 2 + ‖e.snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, he, one_pow]
  have hn : ‖μ⁻¹ • e.fst‖ = ‖e.fst‖ := by rw [norm_smul, norm_inv, hμ, inv_one, one_mul]
  let τ : closedBall (0 : V') 1 := ⟨μ⁻¹ • e.fst, mem_closedBall_zero_iff.2 (by
    rw [hn]
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith [sq_nonneg ‖e.snd‖]))⟩
  have hs : height τ = ‖e.snd‖ := by
    refine (sq_eq_sq₀ (height_nonneg _) (norm_nonneg _)).1 ?_
    rw [height_sq]
    change 1 - ‖μ⁻¹ • e.fst‖ ^ 2 = _
    rw [hn]
    linarith
  have hcell : ∀ γ : ℝ, cellVec 𝕜 τ ((γ : 𝕜) * μ) = γ • e := fun γ => by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · change ((γ : 𝕜) * μ) • μ⁻¹ • e.fst = γ • e.fst
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hμ0, mul_one, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    · change (height τ : 𝕜) * ((γ : 𝕜) * μ) = γ • e.snd
      rw [hs, mul_left_comm, hc, RCLike.real_smul_eq_coe_mul]
  have hu' : cellVec 𝕜 τ ((α : 𝕜) * μ) = p.1.2.1 := (hcell α).trans hu.symm
  have hv' : cellVec 𝕜 τ ((β : 𝕜) * μ) = p.1.2.2 := (hcell β).trans hv.symm
  refine ⟨(τ, ⟨(p.1.1, (α : 𝕜) * μ, (β : 𝕜) * μ), ?_⟩), ?_⟩
  · have h := p.2
    rw [← hu', ← hv', cellVec_add] at h
    simpa only [norm_cellVec] using h
  · exact Subtype.ext (Prod.ext rfl (Prod.ext hu' hv'))

/-- The pairs of vectors of `V'` are the face of the pairs of vectors of `V' × 𝕜`. -/
def faceHomeomorph : ParallelPairs w V' ≃ₜ face w 𝕜 V' where
  toFun p := ⟨⟨(p.1.1, WithLp.toLp 2 (p.1.2.1, 0), WithLp.toLp 2 (p.1.2.2, 0)), by
    simpa only [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, WithLp.norm_toLp_fst] using p.2⟩,
      rfl, rfl⟩
  invFun p := ⟨(p.1.1.1, p.1.1.2.1.fst, p.1.1.2.2.fst), by
    have h := p.1.2
    have hn : ∀ x : WithLp 2 (V' × 𝕜), x.snd = 0 → ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 := fun x hx => by
      rw [WithLp.prod_norm_sq_eq_of_L2, hx, norm_zero, zero_pow two_ne_zero, add_zero]
    rw [hn _ p.2.1, hn _ p.2.2, hn _ (by
      change p.1.1.2.1.snd + p.1.1.2.2.snd = 0
      rw [p.2.1, p.2.2, add_zero])] at h
    exact h⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext
    (WithLp.ofLp_injective 2 (Prod.ext rfl p.2.1.symm))
    (WithLp.ofLp_injective 2 (Prod.ext rfl p.2.2.symm)))))
  continuous_toFun := by
    have hv : Continuous (Subtype.val : ParallelPairs w V' → _) := continuous_subtype_val
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h : Continuous fun x : V' => WithLp.toLp 2 (x, (0 : 𝕜)) :=
      (WithLp.prod_continuous_toLp 2 V' 𝕜).comp (by fun_prop)
    exact (continuous_fst.comp hv).prodMk
      ((h.comp (continuous_fst.comp (continuous_snd.comp hv))).prodMk
        (h.comp (continuous_snd.comp (continuous_snd.comp hv))))
  continuous_invFun := by
    have hv : Continuous fun p : face w 𝕜 V' => p.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have h : Continuous (WithLp.fst : WithLp 2 (V' × 𝕜) → V') :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 V' 𝕜)
    exact Continuous.subtype_mk ((continuous_fst.comp hv).prodMk
      ((h.comp (continuous_fst.comp (continuous_snd.comp hv))).prodMk
        (h.comp (continuous_snd.comp (continuous_snd.comp hv))))) _

variable {R : Type v} [CommRing R] {M : ModuleCat.{v} R} [CompactSpace Z] [T2Space Z]

/-- **Adding a coordinate**: if `(P(w, V'), Q)` and `(P(w, 𝕜), Q)` are acyclic, so is
`(P(w, V' × 𝕜), Q)`. -/
theorem isAcyclicPair_prod [FiniteDimensional ℝ V'] (h : IsAcyclicPair M _ (zeros w 𝕜))
    (h' : IsAcyclicPair M _ (zeros w V')) :
    IsAcyclicPair M _ (zeros w (WithLp 2 (V' × 𝕜))) := by
  have : ProperSpace V' := FiniteDimensional.proper ℝ V'
  have : FiniteDimensional ℝ (WithLp 2 (V' × 𝕜)) :=
    (WithLp.linearEquiv 2 ℝ (V' × 𝕜)).symm.finiteDimensional
  have : ProperSpace (WithLp 2 (V' × 𝕜)) := FiniteDimensional.proper ℝ _
  have : CompactSpace (closedBall (0 : V') 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hh : Continuous (height : closedBall (0 : V') 1 → ℝ) := by
    unfold height
    fun_prop
  refine IsAcyclicPair.trans zeros_subset_face isClosed_face ?_ ?_
  · exact (h.prodPair (isClosed_eq hh continuous_const) (isClosed_zeros w 𝕜)).of_relHomeomorph
      continuous_cellMap surjective_cellMap cellMap_preimage_face
      (cellMap_preimage_face (w := w) (𝕜 := 𝕜) (V' := V') ▸ injOn_cellMap)
  · exact h'.of_homeomorph (faceHomeomorph (𝕜 := 𝕜)) rfl

end Acyclic

section Finrank

open Module

variable (𝕜 : Type) [RCLike 𝕜] {R : Type v} [CommRing R] {M : ModuleCat.{v} R} [CompactSpace Z]
  [T2Space Z]

variable (w) in
theorem exists_isAcyclicPair (h : IsAcyclicPair M _ (zeros w 𝕜)) (m : ℕ) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : NormedSpace 𝕜 V),
      IsScalarTower ℝ 𝕜 V ∧ FiniteDimensional ℝ V ∧ finrank ℝ V = (m + 1) * finrank ℝ 𝕜 ∧
        IsAcyclicPair M _ (zeros w V) := by
  induction m with
  | zero => exact ⟨𝕜, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      by rw [zero_add, one_mul], h⟩
  | succ m ih =>
    obtain ⟨V, _, _, _, _, _, hV, hVa⟩ := ih
    refine ⟨WithLp 2 (V × 𝕜), inferInstance, inferInstance, inferInstance, ?_,
      (WithLp.linearEquiv 2 ℝ (V × 𝕜)).symm.finiteDimensional, ?_, isAcyclicPair_prod h hVa⟩
    · exact ⟨fun a b x => WithLp.ofLp_injective 2 (smul_assoc a b (WithLp.ofLp x))⟩
    · rw [(WithLp.linearEquiv 2 ℝ (V × 𝕜)).finrank_eq, finrank_prod, hV]
      ring

variable {𝕜} in
/-- **Vector spaces over `ℝ` and `ℂ`**: if `(P(w, 𝕜), Q)` is acyclic, `𝕜 = ℝ` or `ℂ`, so is
`(P(w, V), Q)` for every real inner product space `V` of dimension `(m + 1) dim 𝕜`. -/
theorem isAcyclicPair_of_finrank (h : IsAcyclicPair M _ (zeros w 𝕜)) {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
    (hV : finrank ℝ V = (m + 1) * finrank ℝ 𝕜) : IsAcyclicPair M _ (zeros w V) := by
  obtain ⟨V', _, _, _, _, _, hV', hVa⟩ := exists_isAcyclicPair w 𝕜 h m
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos
    (hV ▸ Nat.mul_pos m.succ_pos finrank_pos)
  let e : V' ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ V').repr.trans
    (((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (hV'.trans hV.symm)))).trans
      (stdOrthonormalBasis ℝ V).repr.symm)
  exact hVa.of_homeomorph (homeomorph e) rfl

end Finrank

end ParallelPairs

end TopComb
