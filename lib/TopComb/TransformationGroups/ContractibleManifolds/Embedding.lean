module

public import TopComb.TransformationGroups.ContractibleManifolds.OrthogonalActions

/-!
# Embeddings in orthogonal actions

The last assertion of Corollary V.2.2 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 232. Let `M` be a simply connected action of complementary
dimension `m`, for an orthogonal action `ρ` of `G` on `ℝᵈ⁺¹`, and let `n = m + d + 1` be the
dimension of `M`. If `m + 1 = n - d ≥ 5`, then `M` embeds equivariantly in an orthogonal action on
`Sⁿ⁺¹`.
By Theorem V.2.1 `M` is the model `{(w, x) ∈ ℝᵈ⁺¹ × X | ‖w‖ = φ(x)}` over the orbit space `X`. It is
the subspace `t = 0` of the model `N = {(w, t, x) ∈ ℝᵈ⁺¹ × ℝ × X | ‖(w, t)‖ = φ(x)}` for the
representation `ρ ⊕ 1`. The action on `N` is again an action of complementary dimension on a simply
connected cohomology sphere, of dimension `n + 1`. The fixed point set of `N` is the double of `X`,
a simply connected closed `(m + 1)`-manifold. By the first two assertions of Corollary V.2.2 the
action on `N` is orthogonal.

* `TopComb.JoinModel`: the model `N`.
* `TopComb.JoinModel.isComplementaryAction`: the action on `N`.
* `TopComb.IsComplementaryAction.exists_isEmbedding`: the embedding of `M`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction Module TauCeti Metric

namespace TopComb

/-- Orthogonal coordinates of the representation `ρ ⊕ 1` on `ℝᵏ × ℝ`: a homomorphism
`σ : G → O(k + 1)` and an isometry `L` that carries `ρ ⊕ 1` to `σ`. -/
structure SumCoordinates {G : Type} [Group G] [TopologicalSpace G] {k : ℕ}
    (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ) where
  /-- The homomorphism `ρ ⊕ 1`. -/
  hom : G →* Matrix.orthogonalGroup (Fin (k + 1)) ℝ
  /-- The coordinates. -/
  coord : WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1))
  continuous_hom : Continuous hom
  coord_apply : ∀ g v, coord (WithLp.toLp 2 (orthogonalOp ρ g v.fst, v.snd)) =
    orthogonalOp hom g (coord v)

theorem nonempty_sumCoordinates {G : Type} [Group G] [TopologicalSpace G] {k : ℕ}
    {ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ} (hρ : Continuous ρ) :
    Nonempty (SumCoordinates ρ) := by
  obtain ⟨σ, L, hσ, hL⟩ := exists_orthogonalOp_of_norm_map (N := k + 1)
    (V := WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ))
    (by rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_self]) (orthogonalAddTrivial ρ ℝ) (norm_orthogonalAddTrivial ρ)
    (continuous_orthogonalAddTrivial ρ hρ)
  exact ⟨⟨σ, L, hσ, hL⟩⟩

/-- **The model for `ρ ⊕ 1`** over `X`: the space of the `(w, t, x)` with `‖(w, t)‖ = φ(x)`. -/
abbrev JoinModel {G : Type} [Group G] [TopologicalSpace G] {k : ℕ}
    {ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ} (S : SumCoordinates ρ) {X : Type}
    (φ : X → ℝ) : Type := ComplementaryModel S.hom φ

namespace JoinModel

variable {G : Type} [Group G] [TopologicalSpace G] {k : ℕ}
  {ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ} {S : SumCoordinates ρ} {X : Type} {φ : X → ℝ}

/-- The coordinate `w`. -/
def dir (p : JoinModel S φ) : EuclideanSpace ℝ (Fin k) := (S.coord.symm p.vec).fst

/-- The coordinate `t`. -/
def alt (p : JoinModel S φ) : ℝ := (S.coord.symm p.vec).snd

theorem coord_dir_alt (p : JoinModel S φ) : S.coord (WithLp.toLp 2 (dir p, alt p)) = p.vec :=
  S.coord.apply_symm_apply p.vec

theorem ext_dir_alt {p q : JoinModel S φ} (h₁ : dir p = dir q) (h₂ : alt p = alt q)
    (h₃ : p.base = q.base) : p = q :=
  ComplementaryModel.ext (by rw [← coord_dir_alt p, ← coord_dir_alt q, h₁, h₂]) h₃

theorem symm_coord_smul (g : G) (p : JoinModel S φ) :
    S.coord.symm (g • p).vec = WithLp.toLp 2 (orthogonalOp ρ g (dir p), alt p) := by
  rw [ComplementaryModel.vec_smul, ← coord_dir_alt p, ← S.coord_apply, S.coord.symm_apply_apply]
  rfl

@[simp] theorem dir_smul (g : G) (p : JoinModel S φ) : dir (g • p) = orthogonalOp ρ g (dir p) :=
  congrArg (fun v => v.fst) (symm_coord_smul g p)

@[simp] theorem alt_smul (g : G) (p : JoinModel S φ) : alt (g • p) = alt p :=
  congrArg (fun v => v.snd) (symm_coord_smul g p)

theorem norm_dir_alt (p : JoinModel S φ) : ‖dir p‖ ^ 2 + alt p ^ 2 = φ p.base ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (S.coord.symm p.vec)
  rw [S.coord.symm.norm_map, p.norm_vec, Real.norm_eq_abs, sq_abs] at h
  exact h.symm

variable (S) in
/-- The point `(w, t, x)` of the model. -/
def ofDirAlt (hφ₀ : ∀ x, 0 ≤ φ x) (w : EuclideanSpace ℝ (Fin k)) (t : ℝ) (x : X)
    (h : ‖w‖ ^ 2 + t ^ 2 = φ x ^ 2) : JoinModel S φ :=
  ComplementaryModel.mk (S.coord (WithLp.toLp 2 (w, t))) x (by
    rw [S.coord.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (hφ₀ x), WithLp.prod_norm_sq_eq_of_L2, ← h,
      ← sq_abs t]
    rfl)

section OfDirAlt

variable (hφ₀ : ∀ x, 0 ≤ φ x) (w : EuclideanSpace ℝ (Fin k)) (t : ℝ) (x : X)
  (h : ‖w‖ ^ 2 + t ^ 2 = φ x ^ 2)

@[simp] theorem dir_ofDirAlt : dir (ofDirAlt S hφ₀ w t x h) = w :=
  congrArg (fun v => v.fst) (S.coord.symm_apply_apply (WithLp.toLp 2 (w, t)))

@[simp] theorem alt_ofDirAlt : alt (ofDirAlt S hφ₀ w t x h) = t :=
  congrArg (fun v => v.snd) (S.coord.symm_apply_apply (WithLp.toLp 2 (w, t)))

@[simp] theorem base_ofDirAlt : (ofDirAlt S hφ₀ w t x h).base = x := rfl

end OfDirAlt

variable [TopologicalSpace X]

@[fun_prop] theorem continuous_dir : Continuous (dir : JoinModel S φ → _) :=
  (WithLp.continuous_fst 2 _ _).comp
    (S.coord.symm.continuous.comp ComplementaryModel.continuous_vec)

@[fun_prop] theorem continuous_alt : Continuous (alt : JoinModel S φ → ℝ) :=
  (WithLp.continuous_snd 2 _ _).comp
    (S.coord.symm.continuous.comp ComplementaryModel.continuous_vec)

theorem continuous_ofDirAlt (hφ₀ : ∀ x, 0 ≤ φ x) {P : Type*} [TopologicalSpace P]
    {w : P → EuclideanSpace ℝ (Fin k)} {t : P → ℝ} {x : P → X} (hw : Continuous w)
    (ht : Continuous t) (hx : Continuous x) (h : ∀ p, ‖w p‖ ^ 2 + t p ^ 2 = φ (x p) ^ 2) :
    Continuous fun p => ofDirAlt S hφ₀ (w p) (t p) (x p) (h p) :=
  ComplementaryModel.continuous_mk (S.coord.continuous.comp
    ((WithLp.prod_continuous_toLp 2 _ _).comp (hw.prodMk ht))) hx _

variable (S) in
/-- **The model for `ρ` in the model for `ρ ⊕ 1`**: the points with `t = 0`. -/
theorem exists_isEmbedding (hφ₀ : ∀ x, 0 ≤ φ x) :
    ∃ j : ComplementaryModel ρ φ → JoinModel S φ, IsEmbedding j ∧
      ∀ (g : G) (p : ComplementaryModel ρ φ), j (g • p) = g • j p := by
  have h₀ : ∀ p : ComplementaryModel ρ φ, ‖p.vec‖ ^ 2 + (0 : ℝ) ^ 2 = φ p.base ^ 2 := fun p => by
    rw [p.norm_vec, zero_pow two_ne_zero, add_zero]
  let j : ComplementaryModel ρ φ → JoinModel S φ := fun p => ofDirAlt S hφ₀ p.vec 0 p.base (h₀ p)
  have hj : Continuous j := continuous_ofDirAlt hφ₀ ComplementaryModel.continuous_vec
    continuous_const ComplementaryModel.continuous_base h₀
  refine ⟨j, ?_, fun g p => ext_dir_alt ?_ ?_ ?_⟩
  · refine .of_comp hj (continuous_dir.prodMk ComplementaryModel.continuous_base) ?_
    have h₁ : (fun q : JoinModel S φ => (dir q, q.base)) ∘ j =
        fun p : ComplementaryModel ρ φ => (p.vec, p.base) := by
      funext p
      rw [Function.comp_apply, dir_ofDirAlt, base_ofDirAlt]
    rw [h₁]
    exact IsEmbedding.subtypeVal
  · rw [dir_smul, dir_ofDirAlt, dir_ofDirAlt, ComplementaryModel.vec_smul]
  · rw [alt_smul, alt_ofDirAlt, alt_ofDirAlt]
  · rw [ComplementaryModel.base_smul, base_ofDirAlt, base_ofDirAlt, ComplementaryModel.base_smul]

section Orbits

variable (hρt : ∀ u v : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → ‖v‖ = 1 → ∃ g, orthogonalOp ρ g u = v)
include hρt

omit [TopologicalSpace X] in
/-- The fixed points are the points with `w = 0`. -/
theorem mem_fixedPoints_iff {p : JoinModel S φ} :
    p ∈ fixedPoints G (JoinModel S φ) ↔ dir p = 0 := by
  constructor
  · intro hp
    by_contra h
    obtain ⟨g, hg⟩ := hρt (normScale 1 (dir p)) (normScale 1 (-dir p))
      (norm_normScale zero_le_one fun h₁ => absurd h₁ h)
      (norm_normScale zero_le_one fun h₁ => absurd (neg_eq_zero.1 h₁) h)
    have h₁ : orthogonalOp ρ g (dir p) = dir p := by rw [← dir_smul, hp g]
    rw [orthogonalOp_normScale, h₁] at hg
    have h₂ := congrArg (normScale ‖dir p‖) hg
    rw [normScale_normScale zero_le_one fun h => absurd h one_ne_zero,
      normScale_normScale zero_le_one fun h => absurd h one_ne_zero, normScale_norm, ← norm_neg,
      normScale_norm] at h₂
    have h₃ : (2 : ℝ) • dir p = 0 := by
      rw [two_smul]
      nth_rw 2 [h₂]
      exact add_neg_cancel _
    exact h ((smul_eq_zero.1 h₃).resolve_left two_ne_zero)
  · intro hp g
    exact ext_dir_alt (by rw [dir_smul, hp, map_zero]) (alt_smul g p) rfl

/-- **The fixed point set is the double** of `X`. -/
def fixedPointsHomeomorph (hφ₀ : ∀ x, 0 ≤ φ x) :
    DoubleModel φ ≃ₜ fixedPoints G (JoinModel S φ) :=
  have h₀ : ∀ p : DoubleModel φ,
      ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 + p.height ^ 2 = φ p.base ^ 2 := fun p => by
    rw [norm_zero, zero_pow two_ne_zero, zero_add, ← p.abs_height, sq_abs]
  have h₁ : ∀ p : fixedPoints G (JoinModel S φ), dir p.1 = 0 := fun p =>
    (mem_fixedPoints_iff hρt).1 p.2
  have h₂ : ∀ p : fixedPoints G (JoinModel S φ), |alt p.1| = φ p.1.base := fun p => by
    have h := norm_dir_alt p.1
    rw [h₁, norm_zero, zero_pow two_ne_zero, zero_add, ← sq_abs] at h
    exact (sq_eq_sq₀ (abs_nonneg _) (hφ₀ _)).1 h
  have h₃ : ∀ p : DoubleModel φ, ofDirAlt S hφ₀ 0 p.height p.base (h₀ p) ∈
      fixedPoints G (JoinModel S φ) := fun p =>
    (mem_fixedPoints_iff hρt).2 (dir_ofDirAlt hφ₀ _ _ _ (h₀ p))
  { toFun := fun p => ⟨ofDirAlt S hφ₀ 0 p.height p.base (h₀ p), h₃ p⟩
    invFun := fun p => DoubleModel.ofHeight (alt p.1) p.1.base (h₂ p)
    left_inv := fun p => DoubleModel.ext_height
      ((DoubleModel.height_ofHeight _ _ (h₂ ⟨_, h₃ p⟩)).trans (alt_ofDirAlt hφ₀ _ _ _ (h₀ p))) rfl
    right_inv := fun p => Subtype.ext (ext_dir_alt
      ((dir_ofDirAlt hφ₀ _ _ _ (h₀ (DoubleModel.ofHeight (alt p.1) p.1.base (h₂ p)))).trans
        (h₁ p).symm)
      ((alt_ofDirAlt hφ₀ _ _ _ (h₀ (DoubleModel.ofHeight (alt p.1) p.1.base (h₂ p)))).trans
        (DoubleModel.height_ofHeight _ _ (h₂ p))) rfl)
    continuous_toFun := (continuous_ofDirAlt hφ₀ continuous_const DoubleModel.continuous_height
      ComplementaryModel.continuous_base h₀).subtype_mk h₃
    continuous_invFun := DoubleModel.continuous_ofHeight
      (continuous_alt.comp continuous_subtype_val)
      (ComplementaryModel.continuous_base.comp continuous_subtype_val) h₂ }

/-- **The nonfixed orbits** are equivalent to the unit sphere of `ρ`. -/
theorem exists_orbit_homeomorph [CompactSpace G] {p : JoinModel S φ}
    (hp : p ∉ fixedPoints G (JoinModel S φ)) :
    ∃ e : orbit G p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin k)) 1, ∀ (g : G) (y : orbit G p),
      (e (g • y) : EuclideanSpace ℝ (Fin k)) = orthogonalOp ρ g (e y) := by
  have : ContinuousSMul G (JoinModel S φ) := ComplementaryModel.continuousSMul S.continuous_hom
  have hp₀ : dir p ≠ 0 := fun h => hp ((mem_fixedPoints_iff hρt).2 h)
  have hb : ∀ y : orbit G p, y.1.base = p.base ∧ alt y.1 = alt p ∧ ‖dir y.1‖ = ‖dir p‖ := by
    rintro ⟨_, g, rfl⟩
    exact ⟨rfl, alt_smul g p, by
      change ‖dir (g • p)‖ = _
      rw [dir_smul, norm_orthogonalOp_apply]⟩
  have hv : ∀ y : orbit G p, dir y.1 ≠ 0 := fun y => by
    rw [← norm_ne_zero_iff, (hb y).2.2, norm_ne_zero_iff]
    exact hp₀
  have : CompactSpace (orbit G p) :=
    isCompact_iff_compactSpace.1 (isCompact_range (continuous_id.smul continuous_const))
  let f : orbit G p → sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := fun y =>
    ⟨normScale 1 (dir y.1), mem_sphere_zero_iff_norm.2
      (norm_normScale zero_le_one fun h => absurd h (hv y))⟩
  have hf : Continuous f := (continuous_normScale continuous_const
    (continuous_dir.comp continuous_subtype_val) (fun _ => zero_le_one)
    fun y h => absurd h (hv y)).subtype_mk _
  have hfr : ∀ y : orbit G p, normScale ‖dir p‖ (f y : EuclideanSpace ℝ (Fin k)) = dir y.1 := by
    intro y
    change normScale _ (normScale 1 _) = _
    rw [normScale_normScale zero_le_one fun h => absurd h one_ne_zero, ← (hb y).2.2,
      normScale_norm]
  have hbij : Function.Bijective f := by
    constructor
    · intro y z h
      exact Subtype.ext (ext_dir_alt (by rw [← hfr y, ← hfr z, h])
        ((hb y).2.1.trans (hb z).2.1.symm) ((hb y).1.trans (hb z).1.symm))
    · intro v
      obtain ⟨g, hg⟩ := hρt (normScale 1 (dir p)) v
        (norm_normScale zero_le_one fun h => absurd h hp₀) (mem_sphere_zero_iff_norm.1 v.2)
      refine ⟨⟨g • p, g, rfl⟩, Subtype.ext ?_⟩
      change normScale 1 (dir (g • p)) = v
      rw [dir_smul, ← orthogonalOp_normScale, hg]
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), fun g y => ?_⟩
  change normScale 1 (dir (g • y.1)) = orthogonalOp ρ g (normScale 1 (dir y.1))
  rw [dir_smul, orthogonalOp_normScale]

end Orbits

end JoinModel

/-- **The action on the model for `ρ ⊕ 1`** is an action with fixed point set of complementary
dimension `m + 1` for `ρ`, if `X` is a compact acyclic `(m + 1)`-manifold with boundary `φ⁻¹(0)`. -/
theorem JoinModel.isComplementaryAction {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d m : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ} (S : SumCoordinates ρ)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρt : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
      ∃ g, orthogonalOp ρ g u = v)
    (hX : IsManifoldWithBoundaryOfDim X m) (hXa : Cech.IsAcyclic X) {φ : X → ℝ} (hφ : Continuous φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hB : ∀ x, φ x = 0 ↔ x ∈ manifoldBoundary X m) :
    IsComplementaryAction ρ (m + 1) (JoinModel S φ) := by
  have hc := ComplementaryModel.hasBoundaryCharts_of_isManifoldWithBoundaryOfDim hX hB
  have hn : d + 1 + 1 + m = m + 1 + d + 1 := by omega
  refine ⟨fun p => hn ▸ ComplementaryModel.isLocallyEuclideanAt hφ hφ₀ hc p,
    ComplementaryModel.isLocallySmooth hφ hφ₀ hc hG S.continuous_hom,
    hn ▸ ComplementaryModel.isIntCohomologySphere hφ hφ₀ hX hB hXa,
    fun p hp => JoinModel.exists_orbit_homeomorph hρt hp, ?_⟩
  obtain ⟨x, hx⟩ := hX.nonempty_manifoldBoundary hXa
  let q : DoubleModel φ := DoubleModel.ofHeight 0 x (by rw [abs_zero, (hB x).2 hx])
  let e := JoinModel.fixedPointsHomeomorph (S := S) hρt hφ₀
  exact ⟨e q, (e q).2, (Cech.isLocallyEuclidean_iff.1
    (DoubleModel.isLocallyEuclidean hφ hφ₀ hX hB) q).map e.isOpenEmbedding⟩

/-- **The last assertion of Corollary V.2.2** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary V.2.2, p. 232). A simply connected action of dimension `n = m + d + 1`, with
fixed point set of complementary dimension `m`, embeds equivariantly in an orthogonal action on
`Sⁿ⁺¹`, if `n - d = m + 1 ≥ 5`. -/
theorem IsComplementaryAction.exists_isEmbedding {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d m : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MulAction G M]
    [ContinuousSMul G M] [SimplyConnectedSpace M] (h : IsComplementaryAction ρ m M)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hρ : Continuous ρ) (hm : 5 ≤ m + 1) :
    ∃ σ : G →* Matrix.orthogonalGroup (Fin (m + d + 1 + 1 + 1)) ℝ, Continuous σ ∧
      ∃ j : M → sphere (0 : EuclideanSpace ℝ (Fin (m + d + 1 + 1 + 1))) 1, IsEmbedding j ∧
        ∀ (g : G) (x : M), (j (g • x) : EuclideanSpace ℝ (Fin (m + d + 1 + 1 + 1))) =
          orthogonalOp σ g (j x) := by
  have hm₀ : m ≠ 0 := by omega
  have := hG.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  have : CompactSpace (orbitRel.Quotient G M) := inferInstanceAs (CompactSpace (Quotient _))
  have := h.simplyConnectedSpace_quotient hG
  have hX := (h.isManifoldWithBoundaryOfDim_and_boundary hG hm₀).1
  have hXa := h.isAcyclic_quotient hG hm₀
  have := hX.secondCountableTopology
  have := h.pathConnectedSpace_manifoldBoundary hG hm₀
  have : CompactSpace (manifoldBoundary (orbitRel.Quotient G M) m) :=
    isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  have hρt : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
      ∃ g, orthogonalOp ρ g u = v := fun _ _ => h.exists_orthogonalOp_eq
  obtain ⟨φ, hφ, hφ₀, hB⟩ := hX.exists_boundaryFunction hXa
  obtain ⟨c, hc⟩ := hX.exists_isCollar
  obtain ⟨S⟩ := nonempty_sumCoordinates hρ
  -- the action on `M` is the model for `ρ`
  have := ComplementaryModel.compactSpace (ρ := ρ) hφ
  have := ComplementaryModel.continuousSMul (φ := φ) hρ
  obtain ⟨e, -⟩ := ComplementaryModel.exists_quotientHomeomorph (ρ := ρ) hρt hφ hφ₀
  obtain ⟨F, hF, -⟩ := h.exists_homeomorph hG hm₀
    (ComplementaryModel.isComplementaryAction hG hρ hρt hX hXa hφ hφ₀ hB) e.symm
  -- the action on the model for `ρ ⊕ 1` is orthogonal
  have hN := JoinModel.isComplementaryAction S hG hρt hX hXa hφ hφ₀ hB
  have : CompactSpace (JoinModel S φ) := ComplementaryModel.compactSpace hφ
  have : ContinuousSMul G (JoinModel S φ) := ComplementaryModel.continuousSMul S.continuous_hom
  have : SimplyConnectedSpace (JoinModel S φ) :=
    ComplementaryModel.simplyConnectedSpace hφ hφ₀ hB hc
  have := DoubleModel.simplyConnectedSpace hφ hφ₀ hX hB
  have hNf := (hN.nonempty_fixedPoints_homeomorph_sphere_iff hG hm).2
    (JoinModel.fixedPointsHomeomorph (S := S) hρt hφ₀).symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨σ, hσ, E, hE⟩ := (hN.isOrthogonalAction_iff hG (by omega) (by omega) (by omega) hρ).2 hNf
  obtain ⟨j, hj, hjg⟩ := JoinModel.exists_isEmbedding S hφ₀
  have hn : m + 1 + d + 1 = m + d + 1 + 1 := by omega
  revert σ E
  rw [hn]
  intro σ hσ E hE
  exact ⟨σ, hσ, E ∘ j ∘ F, E.isEmbedding.comp (hj.comp F.isEmbedding), fun g x => by
    simp only [Function.comp_apply, hF, hjg, hE]⟩

end TopComb
