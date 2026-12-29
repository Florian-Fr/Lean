module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Generic forms have nondegenerate zeros on subspaces

Let `𝕜` be `ℝ` or `ℂ`, let `X` be a Euclidean or Hermitian space of finite dimension `n`, and let
`E` be a finite-dimensional space of `C¹` functions `X → Y` which is closed under composition with
linear maps of `X`, for example the space of all tuples of forms of given degrees. We consider the
subspaces `V ⊆ X` of dimension `k` on which a function `F ∈ E` vanishes. Such a subspace is
*nondegenerate* for `F` if every linear map `h : V → X` with `DF(y)(h y) = 0` for all `y ∈ V` takes
values in `V`. (So the linear map from `Hom(V, X/V)` to the functions on `V` given by `h ↦ (y ↦
DF(y)(h y))` is injective.)

* `SymRestr.isOpen_dense_forall_isNondegenerateOn`: if the functions of `E` which vanish on `V` have
  the codimension `k(n-k)` in `E` for every `V` of dimension `k`, then the functions `F ∈ E` for
  which all subspaces `V` of dimension `k` with `F|_V = 0` are nondegenerate form an open dense set.

The proof describes the subspaces `V` near a given one as graphs of linear maps `h : V₀ → W₀`. The
pairs `(V, F)` with `F|_V = 0` are then parametrized by the pairs `(h, G)` with `G|_{V₀} = 0`, a
space of the dimension of `E`, and the degenerate pairs are the critical points of the projection
to `E`. So the set of all `F` with a degenerate `V` has measure zero. It is closed because the
orthonormal frames form a compact set.
-/

@[expose] public section

noncomputable section

open Module Topology Set MeasureTheory

namespace SymRestr

variable {𝕜 E X Y : Type*} [RCLike 𝕜]

/-- The subspace `V` is **nondegenerate** for `F : X → Y`: every linear map `h : V → X` with
`DF(y)(h y) = 0` for all `y ∈ V` takes values in `V`. -/
def IsNondegenerateOn [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] (F : X → Y) (V : Submodule 𝕜 X) : Prop :=
  ∀ h : V →ₗ[𝕜] X, (∀ y : V, fderiv 𝕜 F y (h y) = 0) → ∀ y, h y ∈ V

section Algebra

variable [AddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The linear map `ev : E → (X → Y)` identifies `E` with a space of `C¹` functions which is closed
under composition with linear maps of `X`. -/
structure IsFormSystem (ev : E →ₗ[𝕜] X → Y) : Prop where
  injective : Function.Injective ev
  contDiff : ∀ f, ContDiff 𝕜 1 (ev f)
  exists_comp : ∀ f (A : X →L[𝕜] X), ∃ g, ∀ x, ev g x = ev f (A x)

/-- The space of all `f ∈ E` which vanish on `V`. -/
def vanishing (ev : E →ₗ[𝕜] X → Y) (V : Submodule 𝕜 X) : Submodule 𝕜 E where
  carrier := {f | ∀ y ∈ V, ev f y = 0}
  add_mem' ha hb y hy := by simp [ha y hy, hb y hy]
  zero_mem' y _ := by simp
  smul_mem' c f hf y hy := by simp [hf y hy]

theorem mem_vanishing {ev : E →ₗ[𝕜] X → Y} {V : Submodule 𝕜 X} {f : E} :
    f ∈ vanishing ev V ↔ ∀ y ∈ V, ev f y = 0 := Iff.rfl

omit [NormedAddCommGroup X] [NormedSpace 𝕜 X] in
/-- Finitely many evaluations determine the elements of `E`, and there is a linear map which
computes them from these values. -/
theorem exists_finset_leftInverse [FiniteDimensional 𝕜 E] {ev : E →ₗ[𝕜] X → Y}
    (h : Function.Injective ev) :
    ∃ (s : Finset X) (L : (s → Y) →ₗ[𝕜] E), ∀ f, L (fun x ↦ ev f x) = f := by
  classical
  let N (s : Finset X) : Submodule 𝕜 E :=
    LinearMap.ker (LinearMap.pi fun x : s ↦ (LinearMap.proj (x : X)) ∘ₗ ev : E →ₗ[𝕜] s → Y)
  have hN (s : Finset X) (f : E) : f ∈ N s ↔ ∀ x ∈ s, ev f x = 0 := by
    simp only [N, LinearMap.mem_ker, funext_iff, Subtype.forall]
    rfl
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule 𝕜 E))
    (range N) (range_nonempty N)
  have h0 : N s = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦ h ((funext fun x ↦ ?_ : ev f = 0).trans
      (map_zero ev).symm)
    have hle : N (insert x s) ≤ N s := fun g hg ↦
      (hN _ _).2 fun y hy ↦ (hN _ _).1 hg y (Finset.mem_insert_of_mem hy)
    have h1 : f ∈ N (insert x s) := by
      rwa [(hle.lt_or_eq).resolve_left (hs _ ⟨_, rfl⟩)]
    exact (hN _ _).1 h1 x (Finset.mem_insert_self x s)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ h0
  exact ⟨s, L, fun f ↦ LinearMap.congr_fun hL f⟩

/-- Finitely many subspaces contain a complement of every subspace. -/
theorem exists_finite_isCompl [FiniteDimensional 𝕜 X] :
    ∃ 𝒲 : Set (Submodule 𝕜 X), 𝒲.Finite ∧ ∀ V, ∃ W ∈ 𝒲, IsCompl V W := by
  let b := finBasis 𝕜 X
  refine ⟨range fun T : Set (Fin (finrank 𝕜 X)) ↦ Submodule.span 𝕜 (b '' T), finite_range _,
    fun V ↦ ?_⟩
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' 𝕜 (V.mkQ ∘ b)
  refine ⟨_, ⟨range a, rfl⟩, IsCompl.symm ⟨?_, ?_⟩⟩
  · have h := Submodule.range_ker_disjoint (v := b ∘ a) (f := V.mkQ) hli
    rwa [Submodule.ker_mkQ, range_comp] at h
  · change Codisjoint (Submodule.span 𝕜 (b '' range a)) V
    rw [codisjoint_iff, sup_comm, ← Submodule.comap_map_mkQ, Submodule.map_span, ← range_comp,
      ← range_comp]
    have h : Submodule.span 𝕜 (range (V.mkQ ∘ b)) = ⊤ := by
      rw [range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_mkQ]
    exact (congrArg (Submodule.comap V.mkQ) (hspan.trans h)).trans (Submodule.comap_top _)

/-- A subspace `V` with the complement `W₀` is the graph of a linear map `V₀ → W₀`, for every
complement `V₀` of `W₀`. -/
theorem exists_graph {V V₀ W₀ : Submodule 𝕜 X} (h₀ : IsCompl V₀ W₀) (h : IsCompl V W₀) :
    ∃ h : V₀ →ₗ[𝕜] W₀, ∀ y, y ∈ V ↔ ∃ x : V₀, (x : X) + h x = y := by
  refine ⟨(W₀.projectionOnto V₀ h₀.symm) ∘ₗ (V.projection W₀ h) ∘ₗ V₀.subtype, fun y ↦ ?_⟩
  have key (x : V₀) : (x : X) + W₀.projection V₀ h₀.symm (V.projection W₀ h x) =
      V.projection W₀ h x := by
    have h1 : (x : X) - V.projection W₀ h x ∈ W₀ := by
      rw [← Submodule.projection_apply_eq_zero_iff h, map_sub, sub_eq_zero]
      exact (Submodule.projection_apply_of_mem_left h (Submodule.projection_apply_mem h _)).symm
    have h2 := Submodule.projection_apply_of_mem_left h₀.symm h1
    rw [map_sub, Submodule.projection_apply_of_mem_right h₀.symm x.2, zero_sub] at h2
    linear_combination (norm := module) -h2
  constructor
  · intro hy
    refine ⟨V₀.projectionOnto W₀ h₀ y, (key _).trans ?_⟩
    have h1 : V₀.projection W₀ h₀ y - y ∈ W₀ := by
      rw [← Submodule.projection_apply_eq_zero_iff h₀, map_sub, sub_eq_zero]
      exact Submodule.projection_apply_of_mem_left h₀ (Submodule.projection_apply_mem h₀ _)
    have h2 := (Submodule.projection_apply_eq_zero_iff h).2 h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2.trans (Submodule.projection_apply_of_mem_left h hy)
  · rintro ⟨x, rfl⟩
    refine (key x).symm ▸ Submodule.projection_apply_mem h _

end Algebra

section Analysis

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
  {ev : E →ₗ[𝕜] X → Y}

/-- The evaluation at a point as a continuous linear map. -/
def evalCLM (ev : E →ₗ[𝕜] X → Y) (x : X) : E →L[𝕜] Y :=
  ((LinearMap.proj x : (X → Y) →ₗ[𝕜] Y) ∘ₗ ev).toContinuousLinearMap

omit [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] in
@[simp] theorem evalCLM_apply (x : X) (f : E) : evalCLM ev x f = ev f x := rfl

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] in
/-- The value `f(x)` is a `C¹` function of the pair `(f, x)`. -/
theorem IsFormSystem.contDiff_uncurry (h : IsFormSystem ev) :
    ContDiff 𝕜 1 fun p : E × X ↦ ev p.1 p.2 := by
  let b := finBasis 𝕜 E
  have h1 (p : E × X) : ev p.1 p.2 = ∑ i, b.equivFunL p.1 i • ev (b i) p.2 := by
    conv_lhs => rw [← b.sum_repr p.1]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    rfl
  simp_rw [h1]
  refine ContDiff.sum fun i _ ↦ ContDiff.smul ?_ ((h.contDiff _).comp contDiff_snd)
  exact ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) i).contDiff.comp
    b.equivFunL.contDiff).comp contDiff_fst

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] in
/-- The derivative `Df(x)(v)` is a continuous function of `(f, x, v)`. -/
theorem IsFormSystem.continuous_fderiv (h : IsFormSystem ev) :
    Continuous fun p : E × X × X ↦ fderiv 𝕜 (ev p.1) p.2.1 p.2.2 := by
  have h1 (p : E × X × X) : fderiv 𝕜 (ev p.1) p.2.1 p.2.2 =
      fderiv 𝕜 (fun q : E × X ↦ ev q.1 q.2) (p.1, p.2.1) (0, p.2.2) := by
    have h2 := (h.contDiff_uncurry.differentiable one_ne_zero (p.1, p.2.1)).hasFDerivAt
    have h3 := h2.comp p.2.1 (hasFDerivAt_prodMk_right p.1 p.2.1)
    exact DFunLike.congr_fun h3.fderiv p.2.2
  simp_rw [h1]
  exact ((h.contDiff_uncurry.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply
    (by fun_prop)

omit [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] in
/-- A map into `E` is differentiable if its values at all points are. -/
theorem differentiable_of_eval {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (h : Function.Injective ev) {Φ : Z → E} (hΦ : ∀ x, Differentiable 𝕜 fun z ↦ ev (Φ z) x) :
    Differentiable 𝕜 Φ := by
  obtain ⟨s, L, hL⟩ := exists_finset_leftInverse h
  have h1 : Φ = fun z ↦ L.toContinuousLinearMap fun x : s ↦ ev (Φ z) x :=
    funext fun z ↦ (hL (Φ z)).symm
  rw [h1]
  exact L.toContinuousLinearMap.differentiable.comp (differentiable_pi.2 fun x ↦ hΦ x)

omit [FiniteDimensional 𝕜 X] in
/-- For `f ∈ E` and a linear map `B`, the function `x ↦ Df(x)(B x)` is in `E`. -/
theorem IsFormSystem.exists_fderiv (h : IsFormSystem ev) (f : E) (B : X →L[𝕜] X) :
    ∃ g, ∀ x, ev g x = fderiv 𝕜 (ev f) x (B x) := by
  choose c hc using fun s : 𝕜 ↦ h.exists_comp f (.id 𝕜 X + s • B)
  have h1 (x : X) : HasDerivAt (fun s ↦ ev (c s) x) (fderiv 𝕜 (ev f) x (B x)) 0 := by
    have h2 : HasDerivAt (fun s : 𝕜 ↦ x + s • B x) (B x) 0 := by
      simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const (B x)).const_add x
    have h3 : HasFDerivAt (ev f) (fderiv 𝕜 (ev f) x) (x + (0 : 𝕜) • B x) := by
      simpa using ((h.contDiff f).differentiable one_ne_zero x).hasFDerivAt
    refine (h3.comp_hasDerivAt 0 h2).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    simp [hc]
  have h2 : Differentiable 𝕜 c := differentiable_of_eval h.injective fun x s ↦ by
    have h3 : Differentiable 𝕜 fun s : 𝕜 ↦ ev f (x + s • B x) :=
      ((h.contDiff f).differentiable one_ne_zero).comp (by fun_prop)
    refine (h3 s).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    simp [hc]
  exact ⟨deriv c 0, fun x ↦
    ((evalCLM ev x).hasFDerivAt.comp_hasDerivAt 0 (h2 0).hasDerivAt).unique (h1 x)⟩

/-- The nilpotent endomorphism of `X = V₀ ⊕ W₀` given by a linear map `V₀ → W₀`. -/
def shift {V₀ W₀ : Submodule 𝕜 X} (h₀ : IsCompl V₀ W₀) : (V₀ →ₗ[𝕜] W₀) →ₗ[𝕜] X →L[𝕜] X where
  toFun h := (W₀.subtype ∘ₗ h ∘ₗ V₀.projectionOnto W₀ h₀).toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_apply {V₀ W₀ : Submodule 𝕜 X} (h₀ : IsCompl V₀ W₀) (h : V₀ →ₗ[𝕜] W₀) (x : X) :
    shift h₀ h x = h (V₀.projectionOnto W₀ h₀ x) := rfl

theorem shift_apply_right {V₀ W₀ : Submodule 𝕜 X} (h₀ : IsCompl V₀ W₀) (h : V₀ →ₗ[𝕜] W₀) {x : X}
    (hx : x ∈ W₀) : shift h₀ h x = 0 := by
  rw [shift_apply, Submodule.projectionOnto_apply_of_mem_right h₀ hx, map_zero]
  rfl

theorem shift_shift {V₀ W₀ : Submodule 𝕜 X} (h₀ : IsCompl V₀ W₀) (h h' : V₀ →ₗ[𝕜] W₀) (x : X) :
    shift h₀ h (shift h₀ h' x) = 0 := shift_apply_right h₀ h (h' _).2

theorem shift_apply_left {V₀ W₀ : Submodule 𝕜 X} (h₀ : IsCompl V₀ W₀) (h : V₀ →ₗ[𝕜] W₀) (x : V₀) :
    shift h₀ h x = h x := by
  rw [shift_apply, Submodule.projectionOnto_apply_left]

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] in
/-- If `F` vanishes on `V`, its derivative at the points of `V` vanishes on `V`. -/
theorem fderiv_apply_eq_zero_of_mem {F : X → Y} (hF : Differentiable 𝕜 F) {V : Submodule 𝕜 X}
    (h : ∀ y ∈ V, F y = 0) {y v : X} (hy : y ∈ V) (hv : v ∈ V) : fderiv 𝕜 F y v = 0 := by
  have h2 : HasDerivAt (fun s : 𝕜 ↦ y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const v).const_add y
  have h3 : HasFDerivAt F (fderiv 𝕜 F y) (y + (0 : 𝕜) • v) := by
    simpa using (hF y).hasFDerivAt
  exact (h3.comp_hasDerivAt 0 h2).unique ((hasDerivAt_const (0 : 𝕜) (0 : Y)).congr_of_eventuallyEq
    (.of_forall fun s ↦ h _ (V.add_mem hy (V.smul_mem s hv))))

/-- **The chart of the subspaces with a given complement `W₀`.** The functions `f ∈ E` with a
degenerate zero `V` which is a complement of `W₀` are critical values of a differentiable map
`E → E`. -/
theorem IsFormSystem.exists_chart (H : IsFormSystem ev) {V₀ W₀ : Submodule 𝕜 X}
    (h₀ : IsCompl V₀ W₀)
    (hdim : finrank 𝕜 (vanishing ev V₀) + finrank 𝕜 V₀ * finrank 𝕜 W₀ = finrank 𝕜 E) :
    ∃ Ψ : E → E, Differentiable 𝕜 Ψ ∧ ∀ (f : E) (V : Submodule 𝕜 X), IsCompl V W₀ →
      (∀ y ∈ V, ev f y = 0) → ¬IsNondegenerateOn (𝕜 := 𝕜) (ev f) V →
        ∃ p, Ψ p = f ∧ ∃ q ≠ 0, fderiv 𝕜 Ψ p q = 0 := by
  have hdiff (f : E) : Differentiable 𝕜 (ev f) := (H.contDiff f).differentiable one_ne_zero
  let θ : E ≃ₗ[𝕜] vanishing ev V₀ × (V₀ →ₗ[𝕜] W₀) := .ofFinrankEq _ _ (by
    rw [finrank_prod, finrank_linearMap, hdim])
  choose Φ hΦ using fun p : vanishing ev V₀ × (V₀ →ₗ[𝕜] W₀) ↦
    H.exists_comp p.1 (.id 𝕜 X - shift h₀ p.2)
  have hd : Differentiable 𝕜 (Φ ∘ θ) := differentiable_of_eval H.injective fun x ↦ by
    have h1 : (fun z ↦ ev ((Φ ∘ θ) z) x) = (fun p : E × X ↦ ev p.1 p.2) ∘ fun z ↦
        (((Submodule.subtype _ ∘ₗ LinearMap.fst 𝕜 _ _) ∘ₗ θ.toLinearMap).toContinuousLinearMap z,
          x - (LinearMap.applyₗ x ∘ₗ ContinuousLinearMap.coeLM 𝕜 ∘ₗ shift h₀ ∘ₗ
            LinearMap.snd 𝕜 _ _ ∘ₗ θ.toLinearMap).toContinuousLinearMap z) :=
      funext fun z ↦ hΦ _ x
    rw [h1]
    exact (H.contDiff_uncurry.differentiable one_ne_zero).comp (by fun_prop)
  refine ⟨Φ ∘ θ, hd, fun f V hV hf hn ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_graph h₀ hV
  -- the function `g = f ∘ (1 + h)`
  obtain ⟨g, hg⟩ := H.exists_comp f (.id 𝕜 X + shift h₀ h)
  have hgV : g ∈ vanishing ev V₀ := fun y hy ↦ by
    rw [hg]
    exact hf _ ((hh _).2 ⟨⟨y, hy⟩, by simp [shift_apply_left h₀ h ⟨y, hy⟩]⟩)
  have hΦf : Φ (⟨g, hgV⟩, h) = f := H.injective (funext fun y ↦ by
    rw [hΦ, hg]
    simp [shift_shift])
  refine ⟨θ.symm (⟨g, hgV⟩, h), by simpa using hΦf, ?_⟩
  -- a tangent vector
  simp only [IsNondegenerateOn, not_forall] at hn
  obtain ⟨u, hu, ⟨y₀, hy₀⟩, hy₀'⟩ := hn
  let γ : V₀ →ₗ[𝕜] V := (V₀.subtype + W₀.subtype ∘ₗ h).codRestrict V fun x ↦ (hh _).2 ⟨x, rfl⟩
  have hγ (x : V₀) : (γ x : X) = x + h x := rfl
  let h' : V₀ →ₗ[𝕜] W₀ := (W₀.projectionOnto V hV.symm) ∘ₗ u ∘ₗ γ
  have hh' (x : V₀) : (h' x : X) = u (γ x) - V.projection W₀ hV (u (γ x)) :=
    Submodule.projection_eq_self_sub_projection hV _
  have hh0 : h' ≠ 0 := by
    rintro h1
    obtain ⟨x, hx⟩ := (hh y₀).1 hy₀
    have h2 := hh' x
    have h3 : γ x = ⟨y₀, hy₀⟩ := Subtype.ext hx
    rw [h1, h3, LinearMap.zero_apply, Submodule.coe_zero, eq_comm, sub_eq_zero] at h2
    exact hy₀' (h2 ▸ Submodule.projection_apply_mem hV _)
  have hgd (x : V₀) : fderiv 𝕜 (ev g) x (h' x) = 0 := by
    have h1 : ev g = ev f ∘ (.id 𝕜 X + shift h₀ h : X →L[𝕜] X) := funext (hg ·)
    rw [h1, fderiv_comp _ (hdiff f _) (ContinuousLinearMap.differentiableAt _),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
    have h2 : (.id 𝕜 X + shift h₀ h : X →L[𝕜] X) (h' x) = h' x := by
      simp [shift_apply_right h₀ h (h' x).2]
    have h3 : (.id 𝕜 X + shift h₀ h : X →L[𝕜] X) x = γ x := by
      simp [shift_apply_left h₀ h x, hγ]
    rw [h2, h3, hh', map_sub, hu, fderiv_apply_eq_zero_of_mem (hdiff f) hf (γ x).2
      (Submodule.projection_apply_mem hV _), sub_zero]
  obtain ⟨g', hg'⟩ := H.exists_fderiv g (shift h₀ h')
  have hgV' : g' ∈ vanishing ev V₀ := fun y hy ↦ by
    rw [hg', shift_apply_left h₀ h' ⟨y, hy⟩]
    exact hgd ⟨y, hy⟩
  refine ⟨θ.symm (⟨g', hgV'⟩, h'), fun h1 ↦ hh0 ?_, ?_⟩
  · simpa using congrArg Prod.snd ((LinearEquiv.symm_apply_eq _).1 h1)
  set p := θ.symm (⟨g, hgV⟩, h)
  set q := θ.symm (⟨g', hgV'⟩, h')
  refine H.injective (funext fun y ↦ ?_)
  have h1 : HasDerivAt (fun s : 𝕜 ↦ p + s • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const q).const_add p
  have h2 : HasFDerivAt (Φ ∘ θ) (fderiv 𝕜 (Φ ∘ θ) p) (p + (0 : 𝕜) • q) := by
    simpa using (hd p).hasFDerivAt
  have h3 := (evalCLM ev y).hasFDerivAt.comp_hasDerivAt 0 (h2.comp_hasDerivAt 0 h1)
  refine h3.unique ?_
  let x := y - shift h₀ h y
  let v := shift h₀ h' y
  have hv : shift h₀ h' x = v := by simp [x, v, shift_shift]
  have h4 (s : 𝕜) : ev ((Φ ∘ θ) (p + s • q)) y = ev g (x - s • v) + s • ev g' (x - s • v) := by
    simp only [Function.comp_apply, hΦ, map_add, map_smul, p, q, LinearEquiv.apply_symm_apply]
    simp [x, v, sub_sub]
  have h5 : HasDerivAt (fun s : 𝕜 ↦ x - s • v) (-v) 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const v).const_sub x
  have h6 (f : E) : HasDerivAt (fun s : 𝕜 ↦ ev f (x - s • v)) (fderiv 𝕜 (ev f) x (-v)) 0 := by
    have h7 : HasFDerivAt (ev f) (fderiv 𝕜 (ev f) x) (x - (0 : 𝕜) • v) := by
      simpa using (hdiff f x).hasFDerivAt
    exact h7.comp_hasDerivAt 0 h5
  have h7 := (h6 g).add ((hasDerivAt_id (0 : 𝕜)).smul (h6 g'))
  refine (h7.congr_of_eventuallyEq (.of_forall fun s ↦ h4 s)).congr_deriv ?_
  simp [hg', hv]

/-- The functions `f ∈ E` for which all zeros `V` of dimension `k` are nondegenerate are dense. -/
theorem IsFormSystem.dense_forall_isNondegenerateOn (H : IsFormSystem ev) {k : ℕ}
    (hdim : ∀ V : Submodule 𝕜 X, finrank 𝕜 V = k →
      finrank 𝕜 (vanishing ev V) + k * (finrank 𝕜 X - k) = finrank 𝕜 E) :
    Dense {f : E | ∀ V : Submodule 𝕜 X, finrank 𝕜 V = k → (∀ y ∈ V, ev f y = 0) →
      IsNondegenerateOn (𝕜 := 𝕜) (ev f) V} := by
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have : FiniteDimensional ℝ E := Module.Finite.trans 𝕜 E
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨𝒲, h𝒲, hV𝒲⟩ := exists_finite_isCompl (𝕜 := 𝕜) (X := X)
  have h1 (W : Submodule 𝕜 X) : ∃ N : Set E, Measure.addHaar N = 0 ∧
      ∀ f (V : Submodule 𝕜 X), finrank 𝕜 V = k → IsCompl V W → (∀ y ∈ V, ev f y = 0) →
        ¬IsNondegenerateOn (𝕜 := 𝕜) (ev f) V → f ∈ N := by
    by_cases hW : ∃ V : Submodule 𝕜 X, finrank 𝕜 V = k ∧ IsCompl V W
    swap
    · exact ⟨∅, measure_empty, fun f V hV hVW ↦ (hW ⟨V, hV, hVW⟩).elim⟩
    obtain ⟨V₀, hV₀, h₀⟩ := hW
    have h2 : finrank 𝕜 W = finrank 𝕜 X - k := by
      have := Submodule.finrank_add_eq_of_isCompl h₀
      omega
    obtain ⟨Ψ, hΨ, h3⟩ := H.exists_chart h₀ (by rw [hV₀, h2, hdim V₀ hV₀])
    refine ⟨Ψ '' {p | ((fderiv 𝕜 Ψ p).restrictScalars ℝ).det = 0},
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar
        (fun p _ ↦ ((hΨ p).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) fun p hp ↦ hp, ?_⟩
    intro f V _ hVW hf hn
    obtain ⟨p, hp, q, hq, hpq⟩ := h3 f V hVW hf hn
    exact ⟨p, LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun h ↦
      hq ((Submodule.eq_bot_iff _).1 h q hpq), hp⟩
  choose N hN hfN using h1
  have h2 : Measure.addHaar (⋃ W ∈ 𝒲, N W) = 0 :=
    (measure_biUnion_null_iff h𝒲.countable).2 fun W _ ↦ hN W
  refine Measure.dense_of_ae (μ := Measure.addHaar) (measure_mono_null (fun f hf ↦ ?_) h2)
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hf
  obtain ⟨V, hV, hfV, hn⟩ := hf
  obtain ⟨W, hW, hVW⟩ := hV𝒲 V
  exact mem_biUnion hW (hfN W f V hV hVW hfV hn)

end Analysis

section Frames

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
  {ev : E →ₗ[𝕜] X → Y}

/-- The pairs of an orthonormal frame `z₁, …, z_k` and vectors `u₁, …, u_k` orthogonal to all `z_i`,
with the largest norm equal to `1`. -/
def framePairs (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] (k : ℕ) :
    Set ((Fin k → X) × (Fin k → X)) :=
  {p | Orthonormal 𝕜 p.1 ∧ (∀ i j, inner 𝕜 (p.1 i) (p.2 j) = 0) ∧ ‖p.2‖ = 1}

theorem isCompact_framePairs (k : ℕ) : IsCompact (framePairs 𝕜 X k) := by
  have : ProperSpace X := FiniteDimensional.proper_rclike 𝕜 X
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h : framePairs 𝕜 X k =
        (⋂ i, ⋂ j, {p | inner 𝕜 (p.1 i) (p.1 j) = if i = j then (1 : 𝕜) else 0}) ∩
          ((⋂ i, ⋂ j, {p | inner 𝕜 (p.1 i) (p.2 j) = (0 : 𝕜)}) ∩ {p | ‖p.2‖ = 1}) := by
      ext p; simp [framePairs, orthonormal_iff_ite]
    rw [h]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun p hp ↦ ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (hp.1.1 i).le) hp.2.2.le

omit [FiniteDimensional 𝕜 Y] in
/-- **Degenerate zeros in terms of orthonormal frames.** -/
theorem exists_not_isNondegenerateOn_iff {F : X → Y} (hF : Differentiable 𝕜 F) {k : ℕ} :
    (∃ V : Submodule 𝕜 X, finrank 𝕜 V = k ∧ (∀ y ∈ V, F y = 0) ∧
      ¬IsNondegenerateOn (𝕜 := 𝕜) F V) ↔
    ∃ p ∈ framePairs 𝕜 X k, ∀ t : Fin k → 𝕜, F (∑ j, t j • p.1 j) = 0 ∧
      fderiv 𝕜 F (∑ j, t j • p.1 j) (∑ j, t j • p.2 j) = 0 := by
  constructor
  · rintro ⟨V, rfl, hV, hn⟩
    simp only [IsNondegenerateOn, not_forall] at hn
    obtain ⟨h, hh, y₀, hy₀⟩ := hn
    let b := stdOrthonormalBasis 𝕜 V
    let u₀ : V →ₗ[𝕜] X := Vᗮ.subtype ∘ₗ Vᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ h
    have hu₀ (y : V) : u₀ y = h y - V.starProjection (h y) := by
      exact Submodule.starProjection_orthogonal_val ..
    have hne : (fun j ↦ u₀ (b j)) ≠ 0 := fun h0 ↦ hy₀ <| by
      have h1 : u₀ = 0 := b.toBasis.ext fun j ↦ by simpa using congrFun h0 j
      have h2 := hu₀ y₀
      rw [h1, LinearMap.zero_apply, eq_comm, sub_eq_zero] at h2
      rw [h2]
      exact Submodule.starProjection_apply_mem _ _
    let c : 𝕜 := ((‖fun j ↦ u₀ (b j)‖⁻¹ : ℝ) : 𝕜)
    refine ⟨(fun j ↦ (b j : X), c • fun j ↦ u₀ (b j)), ⟨?_, fun i j ↦ ?_, ?_⟩, fun t ↦ ?_⟩
    · exact b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
    · change inner 𝕜 (b i : X) (c • u₀ (b j)) = 0
      rw [inner_smul_right, (Submodule.mem_orthogonal V (u₀ (b j))).1
        (Vᗮ.orthogonalProjectionOnto _).2 _ (b i).2, mul_zero]
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
    · have h1 : ∑ j, t j • (b j : X) = (∑ j, t j • b j : V) := by simp
      have h2 : ∑ j, t j • (c • fun j ↦ u₀ (b j)) j = c • u₀ (∑ j, t j • b j) := by
        simp [Finset.smul_sum, smul_comm c]
      rw [h1, h2]
      refine ⟨hV _ (Subtype.prop _), ?_⟩
      rw [map_smul, hu₀, map_sub, hh, fderiv_apply_eq_zero_of_mem hF hV (Subtype.prop _)
        (Submodule.starProjection_apply_mem _ _), sub_zero, smul_zero]
  · rintro ⟨⟨z, u⟩, ⟨hz, hzu, hu⟩, h⟩
    replace hz : Orthonormal 𝕜 z := hz
    let b := Basis.span hz.linearIndependent
    have hb (j : Fin k) : (b j : X) = z j := congrArg Subtype.val (Basis.span_apply _ j)
    let ψ := b.constr 𝕜 u
    have hψ (y : Submodule.span 𝕜 (range z)) :
        ∃ t : Fin k → 𝕜, (y : X) = ∑ j, t j • z j ∧ ψ y = ∑ j, t j • u j :=
      ⟨b.repr y, (congrArg Subtype.val (b.sum_repr y).symm).trans (by simp [b]),
        b.constr_apply_fintype ..⟩
    refine ⟨Submodule.span 𝕜 (range z), ?_, fun y hy ↦ ?_, fun hn ↦ ?_⟩
    · rw [finrank_span_eq_card hz.linearIndependent, Fintype.card_fin]
    · obtain ⟨t, ht, -⟩ := hψ ⟨y, hy⟩
      exact (congrArg F ht).trans (h t).1
    · have h1 := hn ψ fun y ↦ by
        obtain ⟨t, ht, ht'⟩ := hψ y
        rw [ht, ht']
        exact (h t).2
      have h2 (j : Fin k) : u j = 0 := by
        have h3 := h1 (b j)
        rw [b.constr_basis] at h3
        have h4 : u j ∈ (Submodule.span 𝕜 (range z))ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro v hv
          obtain ⟨t, ht, -⟩ := hψ ⟨v, hv⟩
          change v = _ at ht
          rw [ht, sum_inner, Finset.sum_eq_zero]
          intro i _
          rw [inner_smul_left, hzu, mul_zero]
        exact Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _ h3 h4
      rw [show u = 0 from funext h2, norm_zero] at hu
      exact zero_ne_one hu

omit [FiniteDimensional 𝕜 Y] in
/-- The functions `f ∈ E` for which all zeros `V` of dimension `k` are nondegenerate form an open
set. -/
theorem IsFormSystem.isOpen_forall_isNondegenerateOn (H : IsFormSystem ev) (k : ℕ) :
    IsOpen {f : E | ∀ V : Submodule 𝕜 X, finrank 𝕜 V = k → (∀ y ∈ V, ev f y = 0) →
      IsNondegenerateOn (𝕜 := 𝕜) (ev f) V} := by
  have h1 : {f : E | ∀ V : Submodule 𝕜 X, finrank 𝕜 V = k → (∀ y ∈ V, ev f y = 0) →
      IsNondegenerateOn (𝕜 := 𝕜) (ev f) V}ᶜ =
      Prod.fst '' {q : E × framePairs 𝕜 X k | ∀ t : Fin k → 𝕜,
        ev q.1 (∑ j, t j • q.2.1.1 j) = 0 ∧
          fderiv 𝕜 (ev q.1) (∑ j, t j • q.2.1.1 j) (∑ j, t j • q.2.1.2 j) = 0} := by
    ext f
    have h2 := exists_not_isNondegenerateOn_iff (k := k)
      ((H.contDiff f).differentiable one_ne_zero)
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, exists_prop] at h2 ⊢
    rw [h2]
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨(f, ⟨p, hp⟩), h, rfl⟩
    · rintro ⟨⟨_, ⟨p, hp⟩⟩, h, rfl⟩
      exact ⟨p, hp, h⟩
  rw [← isClosed_compl_iff, h1]
  have : CompactSpace (framePairs 𝕜 X k) := isCompact_iff_compactSpace.1 (isCompact_framePairs k)
  refine isClosedMap_fst_of_compactSpace _ ?_
  simp only [ofPred_forall, ofPred_and]
  refine isClosed_iInter fun t ↦ IsClosed.inter ?_ ?_
  · exact isClosed_eq (H.contDiff_uncurry.continuous.comp
      (f := fun q : E × framePairs 𝕜 X k ↦ (q.1, ∑ j, t j • q.2.1.1 j)) (by fun_prop))
      continuous_const
  · exact isClosed_eq (H.continuous_fderiv.comp (f := fun q : E × framePairs 𝕜 X k ↦
      (q.1, ∑ j, t j • q.2.1.1 j, ∑ j, t j • q.2.1.2 j)) (by fun_prop))
      continuous_const

end Frames

/-- **Generic functions have only nondegenerate zeros.** Let `E` be a finite-dimensional space of
`C¹` functions `X → Y` closed under composition with linear maps of `X`, and suppose that for every
subspace `V ⊆ X` of dimension `k` the functions of `E` which vanish on `V` form a subspace of
codimension `k(n-k)`, `n = dim X`. Then the functions `f ∈ E` for which all subspaces `V` of
dimension `k` with `f|_V = 0` are nondegenerate form an open dense set. -/
theorem isOpen_dense_forall_isNondegenerateOn [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    {ev : E →ₗ[𝕜] X → Y} (H : IsFormSystem ev) {k : ℕ}
    (hdim : ∀ V : Submodule 𝕜 X, finrank 𝕜 V = k →
      finrank 𝕜 (vanishing ev V) + k * (finrank 𝕜 X - k) = finrank 𝕜 E) :
    IsOpen {f : E | ∀ V : Submodule 𝕜 X, finrank 𝕜 V = k → (∀ y ∈ V, ev f y = 0) →
      IsNondegenerateOn (𝕜 := 𝕜) (ev f) V} ∧
    Dense {f : E | ∀ V : Submodule 𝕜 X, finrank 𝕜 V = k → (∀ y ∈ V, ev f y = 0) →
      IsNondegenerateOn (𝕜 := 𝕜) (ev f) V} := by
  let e : E ≃L[𝕜] (Fin (finrank 𝕜 E) → 𝕜) := (finBasis 𝕜 E).equivFunL
  let ev' : (Fin (finrank 𝕜 E) → 𝕜) →ₗ[𝕜] X → Y := ev ∘ₗ e.symm.toLinearMap
  have hev (f : E) : ev' (e f) = ev f := congrArg ev (e.symm_apply_apply f)
  have H' : IsFormSystem ev' :=
    { injective := H.injective.comp e.symm.injective
      contDiff := fun f ↦ H.contDiff _
      exists_comp := fun f A ↦ by
        obtain ⟨g, hg⟩ := H.exists_comp (e.symm f) A
        exact ⟨e g, fun x ↦ (congrFun (hev g) x).trans (hg x)⟩ }
  have hdim' (V : Submodule 𝕜 X) (hV : finrank 𝕜 V = k) :
      finrank 𝕜 (vanishing ev' V) + k * (finrank 𝕜 X - k) =
        finrank 𝕜 (Fin (finrank 𝕜 E) → 𝕜) := by
    have h1 : vanishing ev' V = (vanishing ev V).map (e : E →ₗ[𝕜] _) := by
      ext f
      constructor
      · exact fun hf ↦ ⟨e.symm f, hf, e.apply_symm_apply f⟩
      · rintro ⟨g, hg, rfl⟩
        intro y hy
        exact (congrFun (hev g) y).trans (hg y hy)
    rw [h1, finrank_fin_fun]
    exact (congrArg (· + _) (LinearEquiv.finrank_map_eq e.toLinearEquiv _)).trans (hdim V hV)
  have h := H'.isOpen_forall_isNondegenerateOn k
  have h' := H'.dense_forall_isNondegenerateOn hdim'
  have h2 : {f : E | ∀ V : Submodule 𝕜 X, finrank 𝕜 V = k → (∀ y ∈ V, ev f y = 0) →
      IsNondegenerateOn (𝕜 := 𝕜) (ev f) V} = e ⁻¹' {f | ∀ V : Submodule 𝕜 X, finrank 𝕜 V = k →
        (∀ y ∈ V, ev' f y = 0) → IsNondegenerateOn (𝕜 := 𝕜) (ev' f) V} := by
    ext f
    simp only [mem_ofPred_eq, mem_preimage, hev]
  rw [h2]
  exact ⟨h.preimage e.continuous, h'.preimage e.toHomeomorph.isOpenMap⟩

end SymRestr
