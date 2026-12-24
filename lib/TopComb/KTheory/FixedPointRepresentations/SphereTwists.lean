module

public import TopComb.TransformationGroups.EquivariantJoinMapsFiniteHomotopy
public import TopComb.TransformationGroups.EquivariantJoinMapsFixedDimension
public import TopComb.TransformationGroups.FixedPointRepresentationsProducts

@[expose] public section

/-!
# Actions on a product of two spheres that are linear on the second factor

Let `V` and `F` be Euclidean vector spaces. A twist (`TopComb.SphereTwist`) consists of an
orthogonal representation of the group `G` on `V` and of linear maps `c(g, v) : F → F`, smooth in
`v ∈ V`, which for `v` in the unit sphere `S(V)` are isometries with
`c(g h, v) = c(g, h v) c(h, v)`. It gives the action

`g (v, f) = (g v, c(g, v) f)`

of `G` on `S(V) × S(F)` (`TopComb.SphereTwist.action`).

* `TopComb.SphereTwist.contMDiffSMul`: the action is smooth;
* `TopComb.SphereTwist.trace_mfderiv`: at a fixed point `(v, f)` the trace of `g` on the tangent
  space is the sum of the traces of `g` on `V` and of `c(g, v)` on `F` minus two;
* `TopComb.SphereTwist.exists_homeomorph_fixedPoints`: if `e` and `-e` are the fixed points in
  `S(V)`, then the fixed point set is the disjoint union of the unit spheres of the subspaces of `F`
  which are fixed by all `c(g, e)` and by all `c(g, -e)`.

These statements are used for Exercise VI.8 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (p. 367).
-/

noncomputable section

open Bundle Set Topology Function Metric Module MulAction
open scoped Manifold ContDiff RealInnerProductSpace

namespace TopComb

open KTheory EquivariantVectorBundle

/-! ### Traces on the tangent spaces of a product of two spheres -/

section Trace

/-- **The trace on a subspace**: let `L : T → W` be an injective linear map, let `Q` be an
endomorphism of `W` with `Q L = 0` and `v - Q v ∈ L(T)` for all `v`, and let `A L = L D`. Then
`tr D = tr A - tr (A Q)`. -/
theorem trace_eq_sub_of_comp_eq {K T W : Type*} [Field K] [AddCommGroup T] [Module K T]
    [AddCommGroup W] [Module K W] [FiniteDimensional K T] [FiniteDimensional K W]
    {L : T →ₗ[K] W} (hL : Injective L) {Q A : W →ₗ[K] W} {D : T →ₗ[K] T} (hQ : ∀ t, Q (L t) = 0)
    (hr : ∀ v, ∃ t, L t = v - Q v) (hA : ∀ t, A (L t) = L (D t)) :
    LinearMap.trace K T D = LinearMap.trace K W A - LinearMap.trace K W (A ∘ₗ Q) := by
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hL)
  have hP' : ∀ t, P (L t) = t := fun t => LinearMap.congr_fun hP t
  let P' : W →ₗ[K] T := P ∘ₗ (LinearMap.id - Q)
  have h1 : D = P' ∘ₗ (A ∘ₗ L) := by
    ext t
    change D t = P (A (L t) - Q (A (L t)))
    rw [hA, hQ, sub_zero, hP']
  have h2 : (A ∘ₗ L) ∘ₗ P' = A - A ∘ₗ Q := by
    ext v
    obtain ⟨t, ht⟩ := hr v
    change A (L (P (v - Q v))) = A v - A (Q v)
    rw [← ht, hP', ht, map_sub]
  rw [h1, LinearMap.trace_comp_comm', h2, map_sub]

variable {V F : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {n N : ℕ} [Fact (finrank ℝ V = n + 1)] [Fact (finrank ℝ F = N + 1)]

/-- The tangent space of the unit sphere at `x` is the orthogonal complement of `x`. -/
theorem mfderiv_coe_sphere_complement (x : sphere (0 : V) 1) :
    Injective (fun v : TangentSpace (𝓡 n) x =>
      (show V from mfderiv (𝓡 n) 𝓘(ℝ, V) ((↑) : sphere (0 : V) 1 → V) x v)) ∧
    (∀ v : TangentSpace (𝓡 n) x,
      ⟪(x : V), (show V from mfderiv (𝓡 n) 𝓘(ℝ, V) ((↑) : sphere (0 : V) 1 → V) x v)⟫ = 0) ∧
    ∀ u : V, ∃ v : TangentSpace (𝓡 n) x,
      (show V from mfderiv (𝓡 n) 𝓘(ℝ, V) ((↑) : sphere (0 : V) 1 → V) x v) =
        u - ⟪(x : V), u⟫ • (x : V) := by
  have h (v : TangentSpace (𝓡 n) x) : (show V from mfderiv (𝓡 n) 𝓘(ℝ, V)
      ((↑) : sphere (0 : V) 1 → V) x v) = (TauCeti.sphereTangentEquiv x v : V) :=
    (TauCeti.coe_sphereTangentEquiv_apply x v).symm
  refine ⟨fun v w hvw => ?_, fun v => ?_, fun u => ?_⟩
  · exact (TauCeti.sphereTangentEquiv x).injective
      (Subtype.ext ((h v).symm.trans (hvw.trans (h w))))
  · rw [h]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (TauCeti.sphereTangentEquiv x v).2
  · have hu : u - ⟪(x : V), u⟫ • (x : V) ∈ (ℝ ∙ (x : V))ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere, one_pow, mul_one, sub_self])
    refine ⟨(TauCeti.sphereTangentEquiv x).symm ⟨_, hu⟩, (h _).trans ?_⟩
    rw [LinearIsometryEquiv.apply_symm_apply]

/-- The inclusion of a product of two unit spheres in the product of the vector spaces. -/
def coeSphereProd (p : sphere (0 : V) 1 × sphere (0 : F) 1) : V × F := (p.1, p.2)

theorem contMDiff_coeSphereProd :
    ContMDiff ((𝓡 n).prod (𝓡 N)) 𝓘(ℝ, V × F) ∞ (coeSphereProd (V := V) (F := F)) :=
  (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)

/-- The derivative of the inclusion of `S(V) × S(F)` in `V × F`. -/
theorem mfderiv_coeSphereProd (x : sphere (0 : V) 1 × sphere (0 : F) 1)
    (v : TangentSpace ((𝓡 n).prod (𝓡 N)) x) :
    (show V × F from mfderiv ((𝓡 n).prod (𝓡 N)) 𝓘(ℝ, V × F) coeSphereProd x v) =
      (mfderiv (𝓡 n) 𝓘(ℝ, V) ((↑) : sphere (0 : V) 1 → V) x.1 v.1,
        mfderiv (𝓡 N) 𝓘(ℝ, F) ((↑) : sphere (0 : F) 1 → F) x.2 v.2) := by
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ ((↑) : sphere (0 : V) 1 → V) := contMDiff_coe_sphere
  have hs' : ContMDiff (𝓡 N) 𝓘(ℝ, F) ∞ ((↑) : sphere (0 : F) 1 → F) := contMDiff_coe_sphere
  have hf : MDifferentiableAt ((𝓡 n).prod (𝓡 N)) 𝓘(ℝ, V × F) coeSphereProd x :=
    contMDiff_coeSphereProd.mdifferentiable (by simp) x
  have h1 := (hs.mdifferentiable (by simp) x.1).hasMFDerivAt.comp x
    (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓡 N) x)
  have h2 := (hs'.mdifferentiable (by simp) x.2).hasMFDerivAt.comp x
    (hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓡 N) x)
  have h3 : HasMFDerivAt ((𝓡 n).prod (𝓡 N)) 𝓘(ℝ, V)
      (((↑) : sphere (0 : V) 1 → V) ∘ Prod.fst) x _ :=
    (ContinuousLinearMap.fst ℝ V F).hasMFDerivAt.comp x hf.hasMFDerivAt
  have h4 : HasMFDerivAt ((𝓡 n).prod (𝓡 N)) 𝓘(ℝ, F)
      (((↑) : sphere (0 : F) 1 → F) ∘ Prod.snd) x _ :=
    (ContinuousLinearMap.snd ℝ V F).hasMFDerivAt.comp x hf.hasMFDerivAt
  exact Prod.ext (DFunLike.congr_fun (hasMFDerivAt_unique h3 h1) v)
    (DFunLike.congr_fun (hasMFDerivAt_unique h4 h2) v)

/-- **The trace of the derivative at a fixed point of `S(V) × S(F)`**: let the map `φ` of
`S(V) × S(F)` with `φ(x) = x` be the restriction of a map `Φ` of `V × F` whose derivative `A` at `x`
satisfies `⟨A(x₁, 0), (x₁, 0)⟩ = 1 = ⟨A(0, x₂), (0, x₂)⟩`. Then the trace of the derivative of `φ`
at `x` is `tr A - 2`. -/
theorem trace_mfderiv_sphere_prod {φ : sphere (0 : V) 1 × sphere (0 : F) 1 →
      sphere (0 : V) 1 × sphere (0 : F) 1}
    (hφ : ContMDiff ((𝓡 n).prod (𝓡 N)) ((𝓡 n).prod (𝓡 N)) ∞ φ)
    {x : sphere (0 : V) 1 × sphere (0 : F) 1} (hx : φ x = x) {Φ : V × F → V × F}
    {A : V × F →L[ℝ] V × F} (hΦ : HasFDerivAt Φ A (coeSphereProd x))
    (h : ∀ p, coeSphereProd (φ p) = Φ (coeSphereProd p)) (h₁ : ⟪(x.1 : V), (A (x.1, 0)).1⟫ = 1)
    (h₂ : ⟪(x.2 : F), (A (0, x.2)).2⟫ = 1) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N))
      (show EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) from
          mfderiv ((𝓡 n).prod (𝓡 N)) ((𝓡 n).prod (𝓡 N)) φ x).toLinearMap =
      LinearMap.trace ℝ (V × F) A.toLinearMap - 2 := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ N
  let L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) →L[ℝ] V × F :=
    mfderiv ((𝓡 n).prod (𝓡 N)) 𝓘(ℝ, V × F) coeSphereProd x
  let φ₁ : V × F →ₗ[ℝ] ℝ := (innerₛₗ ℝ (x.1 : V)) ∘ₗ LinearMap.fst ℝ V F
  let φ₂ : V × F →ₗ[ℝ] ℝ := (innerₛₗ ℝ (x.2 : F)) ∘ₗ LinearMap.snd ℝ V F
  let Q : V × F →ₗ[ℝ] V × F := φ₁.smulRight ((x.1 : V), 0) + φ₂.smulRight (0, (x.2 : F))
  have hQ (v : V × F) : Q v = (⟪(x.1 : V), v.1⟫ • (x.1 : V), ⟪(x.2 : F), v.2⟫ • (x.2 : F)) := by
    refine Prod.ext ?_ ?_
    · change _ • (x.1 : V) + _ • (0 : V) = _
      rw [smul_zero, add_zero]; rfl
    · change _ • (0 : F) + _ • (x.2 : F) = _
      rw [smul_zero, zero_add]; rfl
  obtain ⟨hi, ho, hr⟩ := mfderiv_coe_sphere_complement (n := n) x.1
  obtain ⟨hi', ho', hr'⟩ := mfderiv_coe_sphere_complement (n := N) x.2
  have hL := mfderiv_coeSphereProd (n := n) (N := N) x
  have htr : LinearMap.trace ℝ (V × F) (A.toLinearMap ∘ₗ Q) = 2 := by
    have h3 : A.toLinearMap ∘ₗ Q = φ₁.smulRight (A ((x.1 : V), 0)) + φ₂.smulRight (A (0, x.2)) :=
      LinearMap.ext fun v =>
        (map_add A _ _).trans (congrArg₂ (· + ·) (map_smul A _ _) (map_smul A _ _))
    rw [h3, map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight,
      show φ₁ (A (x.1, 0)) = 1 from h₁, show φ₂ (A (0, x.2)) = 1 from h₂]
    norm_num
  rw [← htr]
  refine trace_eq_sub_of_comp_eq (L := L.toLinearMap) (fun v w hvw => ?_) (fun v => ?_)
    (fun v => ?_) fun v => ?_
  · have h3 := (hL v).symm.trans (Eq.trans hvw (hL w))
    exact Prod.ext (hi (congrArg Prod.fst h3)) (hi' (congrArg Prod.snd h3))
  · refine (congrArg Q (hL v)).trans ((hQ _).trans ?_)
    exact Prod.ext ((congrArg (· • (x.1 : V)) (ho v.1)).trans (zero_smul _ _))
      ((congrArg (· • (x.2 : F)) (ho' v.2)).trans (zero_smul _ _))
  · obtain ⟨t, ht⟩ := hr v.1
    obtain ⟨t', ht'⟩ := hr' v.2
    refine ⟨(t, t'), (hL (t, t')).trans ?_⟩
    rw [hQ]
    exact Prod.ext ht ht'
  · -- the chain rule
    have h3 : MDifferentiableAt ((𝓡 n).prod (𝓡 N)) ((𝓡 n).prod (𝓡 N)) φ x :=
      hφ.mdifferentiable (by simp) x
    have h4 (y : sphere (0 : V) 1 × sphere (0 : F) 1) :
        MDifferentiableAt ((𝓡 n).prod (𝓡 N)) 𝓘(ℝ, V × F) coeSphereProd y :=
      contMDiff_coeSphereProd.mdifferentiable (by simp) y
    have h5 : HasMFDerivAt ((𝓡 n).prod (𝓡 N)) 𝓘(ℝ, V × F) (coeSphereProd ∘ φ) x _ :=
      (h4 (φ x)).hasMFDerivAt.comp x h3.hasMFDerivAt
    have h6 : HasMFDerivAt ((𝓡 n).prod (𝓡 N)) 𝓘(ℝ, V × F) (Φ ∘ coeSphereProd) x _ :=
      hΦ.hasMFDerivAt.comp x (h4 x).hasMFDerivAt
    rw [show coeSphereProd ∘ φ = Φ ∘ coeSphereProd from funext h] at h5
    have h7 := DFunLike.congr_fun (hasMFDerivAt_unique h6 h5) v
    exact h7.trans (congrArg (fun y => (show EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) →
      V × F from mfderiv ((𝓡 n).prod (𝓡 N)) 𝓘(ℝ, V × F) coeSphereProd y)
        (mfderiv ((𝓡 n).prod (𝓡 N)) ((𝓡 n).prod (𝓡 N)) φ x v)) hx)

end Trace

/-! ### Twists -/

/-- **A twist** of the group `G` on the Euclidean vector spaces `V` and `F`: an orthogonal
representation `rot` of `G` on `V`, and linear maps `twist g v` of `F`, smooth in `v`, which for
`‖v‖ = 1` are isometries with `twist (g h) v = twist g (h v) ∘ twist h v`. -/
structure SphereTwist (G V F : Type) [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  /-- The representation on the first space. -/
  rot : G →* (V →L[ℝ] V)
  norm_rot : ∀ g v, ‖rot g v‖ = ‖v‖
  /-- The linear maps of the second space. -/
  twist : G → V → (F →L[ℝ] F)
  contDiff_twist : ∀ g, ContDiff ℝ ∞ (twist g)
  norm_twist : ∀ g v f, ‖v‖ = 1 → ‖twist g v f‖ = ‖f‖
  twist_one : ∀ v f, ‖v‖ = 1 → twist 1 v f = f
  twist_mul : ∀ g h v f, ‖v‖ = 1 → twist (g * h) v f = twist g (rot h v) (twist h v f)

namespace SphereTwist

variable {G V F : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (c : SphereTwist G V F)

/-- **The action of a twist** on `S(V) × S(F)`: `g (v, f) = (g v, c(g, v) f)`. -/
@[reducible]
def action : MulAction G (sphere (0 : V) 1 × sphere (0 : F) 1) where
  smul g p := (⟨c.rot g p.1, mem_sphere_zero_iff_norm.2
      ((c.norm_rot g _).trans (norm_eq_of_mem_sphere p.1))⟩,
    ⟨c.twist g p.1 p.2, mem_sphere_zero_iff_norm.2
      ((c.norm_twist g _ _ (norm_eq_of_mem_sphere p.1)).trans (norm_eq_of_mem_sphere p.2))⟩)
  one_smul p := Prod.ext (Subtype.ext (DFunLike.congr_fun (map_one c.rot) (p.1 : V)))
    (Subtype.ext (c.twist_one _ _ (norm_eq_of_mem_sphere p.1)))
  mul_smul g h p := Prod.ext (Subtype.ext (DFunLike.congr_fun (map_mul c.rot g h) (p.1 : V)))
    (Subtype.ext (c.twist_mul g h _ _ (norm_eq_of_mem_sphere p.1)))

theorem coe_smul_fst (g : G) (p : sphere (0 : V) 1 × sphere (0 : F) 1) :
    letI := c.action
    ((g • p).1 : V) = c.rot g p.1 := rfl

theorem coe_smul_snd (g : G) (p : sphere (0 : V) 1 × sphere (0 : F) 1) :
    letI := c.action
    ((g • p).2 : F) = c.twist g p.1 p.2 := rfl

/-- The fixed points of the action of a twist. -/
theorem mem_fixedPoints_iff (p : sphere (0 : V) 1 × sphere (0 : F) 1) :
    letI := c.action
    p ∈ fixedPoints G (sphere (0 : V) 1 × sphere (0 : F) 1) ↔
      (∀ g, c.rot g p.1 = p.1) ∧ ∀ g, c.twist g p.1 p.2 = p.2 :=
  ⟨fun h => ⟨fun g => congrArg (fun q => (q.1 : V)) (h g),
    fun g => congrArg (fun q => (q.2 : F)) (h g)⟩,
    fun h g => Prod.ext (Subtype.ext (h.1 g)) (Subtype.ext (h.2 g))⟩

/-- The map `(v, f) ↦ (g v, c(g, v) f)` of `V × F`. -/
def ambient (g : G) (p : V × F) : V × F := (c.rot g p.1, c.twist g p.1 p.2)

theorem contDiff_ambient (g : G) : ContDiff ℝ ∞ (c.ambient g) :=
  ((c.rot g).contDiff.comp contDiff_fst).prodMk
    (((c.contDiff_twist g).comp contDiff_fst).clm_apply contDiff_snd)

section Smooth

variable {n N : ℕ} [Fact (finrank ℝ V = n + 1)] [Fact (finrank ℝ F = N + 1)]

/-- Each element of the group acts by a smooth map. -/
theorem contMDiff_smul (g : G) :
    letI := c.action
    ContMDiff ((𝓡 n).prod (𝓡 N)) ((𝓡 n).prod (𝓡 N)) ∞
      fun p : sphere (0 : V) 1 × sphere (0 : F) 1 => g • p := by
  let _ := c.action
  have h := (c.contDiff_ambient g).contMDiff.comp (contMDiff_coeSphereProd (n := n) (N := N))
  exact ((contDiff_fst.contMDiff.comp h).codRestrict_sphere fun p => (g • p).1.2).prodMk
    ((contDiff_snd.contMDiff.comp h).codRestrict_sphere fun p => (g • p).2.2)

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G] [LieGroup J ∞ G]

omit [LieGroup J ∞ G] in
/-- **The action of a twist is smooth.** -/
theorem contMDiffSMul :
    letI := c.action
    ContMDiffSMul J ((𝓡 n).prod (𝓡 N)) ∞ G (sphere (0 : V) 1 × sphere (0 : F) 1) := by
  let _ := c.action
  refine ⟨fun p => ((c.contMDiff_smul p.1).comp contMDiff_snd p).congr_of_eventuallyEq ?_⟩
  have h : ∀ᶠ q : G × _ in 𝓝 p, q.1 = p.1 :=
    continuous_fst.continuousAt.eventually (mem_nhds_discrete.2 rfl : {p.1} ∈ 𝓝 p.1)
  exact h.mono fun q hq => by simp [hq]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- **The trace on the tangent space at a fixed point** `(v, f)` of the action of a twist is
`tr (g | V) + tr c(g, v) - 2`. -/
theorem trace_mfderiv (g : G) {p : sphere (0 : V) 1 × sphere (0 : F) 1}
    (hv : c.rot g p.1 = p.1) (hf : c.twist g p.1 p.2 = p.2) :
    letI := c.action
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N))
      (show EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) from mfderiv ((𝓡 n).prod (𝓡 N))
          ((𝓡 n).prod (𝓡 N)) (fun q : sphere (0 : V) 1 × sphere (0 : F) 1 => g • q) p).toLinearMap =
      LinearMap.trace ℝ V (c.rot g).toLinearMap +
        LinearMap.trace ℝ F (c.twist g p.1).toLinearMap - 2 := by
  let _ := c.action
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ N
  let R : V →L[ℝ] V := c.rot g
  let B : V →L[ℝ] F := (fderiv ℝ (c.twist g) p.1).flip p.2
  let A : V × F →L[ℝ] V × F := (R.comp (.fst ℝ V F)).prod
    ((c.twist g p.1).comp (.snd ℝ V F) + B.comp (.fst ℝ V F))
  have hA : HasFDerivAt (c.ambient g) A (coeSphereProd p) := by
    refine (R.hasFDerivAt.comp _ hasFDerivAt_fst).prodMk ?_
    have h1 : HasFDerivAt (fun q : V × F => c.twist g q.1) _ (coeSphereProd p) :=
      ((c.contDiff_twist g).differentiable (by simp) p.1).hasFDerivAt.comp (coeSphereProd p)
        hasFDerivAt_fst
    exact h1.clm_apply hasFDerivAt_snd
  rw [trace_mfderiv_sphere_prod (Φ := c.ambient g) (A := A) (c.contMDiff_smul g)
    (Prod.ext (Subtype.ext hv) (Subtype.ext hf)) hA (fun _ => rfl) ?_ ?_]
  · congr 1
    have h2 : A.toLinearMap = (R.toLinearMap.prodMap (c.twist g p.1).toLinearMap) +
        LinearMap.inr ℝ V F ∘ₗ (B.toLinearMap ∘ₗ LinearMap.fst ℝ V F) := by
      refine LinearMap.ext fun q => Prod.ext ?_ rfl
      exact (add_zero _).symm
    rw [h2, map_add, LinearMap.trace_prodMap', LinearMap.trace_comp_comm', LinearMap.comp_assoc,
      LinearMap.fst_comp_inr, LinearMap.comp_zero, map_zero, add_zero]
  · change ⟪(p.1 : V), c.rot g p.1⟫ = 1
    rw [hv, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  · change ⟪(p.2 : F), c.twist g p.1 p.2 + fderiv ℝ (c.twist g) p.1 0 p.2⟫ = 1
    rw [map_zero, hf, zero_apply, add_zero, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, one_pow]

/-- **The difference of the representations** at the fixed points `(e, f)` and `(e', f')` of the
action of a twist has the character `tr c(g, e) - tr c(g, e')`. -/
theorem traceHom_tangentDifference {p q : sphere (0 : V) 1 × sphere (0 : F) 1}
    (hp : letI := c.action; ∀ g : G, g • p = p) (hq : letI := c.action; ∀ g : G, g • q = q)
    (g : G) :
    letI := c.action
    haveI := c.contMDiffSMul (n := n) (N := N) J
    traceHom g (tangentDifference J ((𝓡 n).prod (𝓡 N)) hp hq) =
      ((LinearMap.trace ℝ F (c.twist g p.1).toLinearMap -
        LinearMap.trace ℝ F (c.twist g q.1).toLinearMap : ℝ) : ℂ) := by
  let _ := c.action
  have := c.contMDiffSMul (n := n) (N := N) J
  have hp' := (c.mem_fixedPoints_iff p).1 hp
  have hq' := (c.mem_fixedPoints_iff q).1 hq
  rw [_root_.TopComb.traceHom_tangentDifference, c.trace_mfderiv g (hp'.1 g) (hp'.2 g),
    c.trace_mfderiv g (hq'.1 g) (hq'.2 g)]
  push_cast
  ring

end Smooth

/-! ### The fixed point set -/

/-- The subspace of the vectors of `F` which are fixed by all maps `c(g, v)`. -/
def fixedSubspace (v : V) : Submodule ℝ F where
  carrier := {f | ∀ g, c.twist g v f = f}
  add_mem' hf hf' g := by rw [map_add, hf g, hf' g]
  zero_mem' g := map_zero _
  smul_mem' r f hf g := by rw [map_smul, hf g]

/-- **The difference of the dimensions** of the subspaces of `F` which are fixed over two fixed
points `v`, `v'` of `S(V)`, in terms of the characters. -/
theorem card_mul_finrank_sub [Fintype G] [FiniteDimensional ℝ F] {v v' : V} (hv : ‖v‖ = 1)
    (hv' : ‖v'‖ = 1) (h : ∀ g, c.rot g v = v) (h' : ∀ g, c.rot g v' = v') :
    ∑ g, (LinearMap.trace ℝ F (c.twist g v).toLinearMap -
      LinearMap.trace ℝ F (c.twist g v').toLinearMap) =
        (Nat.card G : ℝ) * (finrank ℝ (c.fixedSubspace v) - finrank ℝ (c.fixedSubspace v')) := by
  have key {v : V} (hv : ‖v‖ = 1) (h : ∀ g, c.rot g v = v) :
      ∑ g, LinearMap.trace ℝ F (c.twist g v).toLinearMap =
        (Nat.card G : ℝ) * finrank ℝ (c.fixedSubspace v) := by
    let ρ : Representation ℝ G F :=
      { toFun := fun g => (c.twist g v).toLinearMap
        map_one' := LinearMap.ext fun f => c.twist_one v f hv
        map_mul' := fun g g' => LinearMap.ext fun f => (c.twist_mul g g' v f hv).trans
          (by rw [h g']; rfl) }
    exact sum_trace_eq_card_mul_finrank ρ
  rw [Finset.sum_sub_distrib, key hv h, key hv' h', mul_sub]

/-- **The fixed point set** of the action of a twist: if `e` and `-e` are the only fixed points of
the unit sphere `S(V)`, then the fixed point set in `S(V) × S(F)` is the disjoint union of two
spheres `S^a` and `S^b`, where `a + 1` and `b + 1` are the dimensions of the subspaces of `F` which
are fixed over `e` and over `-e`; the first sphere lies over `e` and the second one over `-e`. -/
theorem exists_homeomorph_fixedPoints [FiniteDimensional ℝ F] {e : V} (he : ‖e‖ = 1)
    (h : ∀ v, ‖v‖ = 1 → ((∀ g, c.rot g v = v) ↔ v = e ∨ v = -e)) {a b : ℕ}
    (ha : finrank ℝ (c.fixedSubspace e) = a + 1)
    (hb : finrank ℝ (c.fixedSubspace (-e)) = b + 1) :
    letI := c.action
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1 ⊕
      sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1 ≃ₜ
        fixedPoints G (sphere (0 : V) 1 × sphere (0 : F) 1),
      (∀ z, ((Φ (.inl z)).1.1 : V) = e) ∧ ∀ z, ((Φ (.inr z)).1.1 : V) = -e := by
  let _ := c.action
  have he' : ‖-e‖ = 1 := (norm_neg e).trans he
  -- the sphere over a fixed point
  let L {v : V} {d : ℕ} (hd : finrank ℝ (c.fixedSubspace v) = d + 1) :
      EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] c.fixedSubspace v :=
    ((stdOrthonormalBasis ℝ (c.fixedSubspace v)).reindex (finCongr hd)).repr.symm
  let j {v : V} {d : ℕ} (hv : ‖v‖ = 1) (hv' : v = e ∨ v = -e)
      (hd : finrank ℝ (c.fixedSubspace v) = d + 1)
      (z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
      fixedPoints G (sphere (0 : V) 1 × sphere (0 : F) 1) :=
    ⟨(⟨v, mem_sphere_zero_iff_norm.2 hv⟩, ⟨(L hd z : F), mem_sphere_zero_iff_norm.2
      (((L hd).norm_map _).trans (norm_eq_of_mem_sphere z))⟩),
        (c.mem_fixedPoints_iff _).2 ⟨(h v hv).2 hv', (L hd z).2⟩⟩
  have hjc {v : V} {d : ℕ} (hv : ‖v‖ = 1) (hv' : v = e ∨ v = -e)
      (hd : finrank ℝ (c.fixedSubspace v) = d + 1) : Continuous (j hv hv' hd) :=
    (continuous_const.prodMk ((continuous_subtype_val.comp ((L hd).continuous.comp
      continuous_subtype_val)).subtype_mk _)).subtype_mk _
  have hji {v : V} {d : ℕ} (hv : ‖v‖ = 1) (hv' : v = e ∨ v = -e)
      (hd : finrank ℝ (c.fixedSubspace v) = d + 1) : Injective (j hv hv' hd) := fun z w hzw =>
    Subtype.ext ((L hd).injective (Subtype.ext (congrArg (fun q => (q.1.2 : F)) hzw)))
  have hjs {v : V} {d : ℕ} (hv : ‖v‖ = 1) (hv' : v = e ∨ v = -e)
      (hd : finrank ℝ (c.fixedSubspace v) = d + 1)
      (q : fixedPoints G (sphere (0 : V) 1 × sphere (0 : F) 1)) (hq : (q.1.1 : V) = v) :
      ∃ z, j hv hv' hd z = q := by
    have hf : (q.1.2 : F) ∈ c.fixedSubspace v := fun g =>
      hq ▸ ((c.mem_fixedPoints_iff q.1).1 q.2).2 g
    refine ⟨⟨(L hd).symm ⟨q.1.2, hf⟩, mem_sphere_zero_iff_norm.2
      (((L hd).symm.norm_map _).trans (norm_eq_of_mem_sphere q.1.2))⟩, ?_⟩
    refine Subtype.ext (Prod.ext (Subtype.ext hq.symm) (Subtype.ext ?_))
    exact congrArg (fun w : c.fixedSubspace v => (w : F))
      ((L hd).apply_symm_apply ⟨q.1.2, hf⟩)
  let f := Sum.elim (j he (.inl rfl) ha) (j he' (.inr rfl) hb)
  have hf : Bijective f := by
    refine ⟨(hji he (.inl rfl) ha).sumElim (hji he' (.inr rfl) hb) fun z w hzw => ?_, fun q => ?_⟩
    · have h1 : e = -e := congrArg (fun q => (q.1.1 : V)) hzw
      have h2 : e = 0 := (smul_eq_zero.1 (show (2 : ℝ) • e = 0 by
        rw [two_smul]
        nth_rewrite 2 [h1]
        exact add_neg_cancel e)).resolve_left two_ne_zero
      rw [h2, norm_zero] at he
      exact zero_ne_one he
    · rcases (h _ (norm_eq_of_mem_sphere q.1.1)).1 ((c.mem_fixedPoints_iff q.1).1 q.2).1 with
        h1 | h1
      · obtain ⟨z, hz⟩ := hjs he (.inl rfl) ha q h1
        exact ⟨.inl z, hz⟩
      · obtain ⟨z, hz⟩ := hjs he' (.inr rfl) hb q h1
        exact ⟨.inr z, hz⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((hjc he (.inl rfl) ha).sumElim (hjc he' (.inr rfl) hb)), fun _ => rfl, fun _ => rfl⟩

end SphereTwist
end TopComb
