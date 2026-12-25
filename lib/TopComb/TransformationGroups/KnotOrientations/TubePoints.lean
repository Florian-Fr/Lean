module

public import TopComb.TransformationGroups.KnotOrientations.TubeFrames
public import TopComb.TransformationGroups.KnotOrientations.Orientable
public import TopComb.TransformationGroups.SmoothKnots.BaseTubeChange

/-!
# Orientations of an `O(n)`-knot manifold and its tubes

Let `φ : M → X` be the orbit map of an `O(n)`-knot manifold over the pair `(X, Σ)`.

* `TopComb.KnotTubePoint`: a point of `M^G` with a tube at it and a frame of `M^G`, and the frames
  of `M`, `M^G` and `X` that it gives;
* `TopComb.KnotTubePoint.isFixedFrame_totalFrame`, `isFixedFrame_fixedFrame`,
  `isFixedFrame_orbitFrame`: these frames are bases of the tangent spaces;
* `TopComb.KnotTubePoint.continuousAt_totalFrame`, `continuousAt_fixedFrame`,
  `continuousAt_orbitFrame`: they depend continuously on the point.
-/

@[expose] public section

noncomputable section

open Set Filter Function Matrix MulAction Manifold Topology Module Bundle

open scoped ContDiff Manifold

namespace TopComb

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  [IsManifold I 1 A] {T : A → A} {m : ℕ}

/-- Two frames of the fixed set have the same sign if and only if they are on the same side. -/
theorem FixedOrientation.positive_iff_positive_iff [NeZero m] (o : FixedOrientation I T m)
    {x x' : A} (hx : x = x') {b : Fin m → TangentSpace I x} {b' : Fin m → TangentSpace I x'}
    (hTx : T x = x) (hb : IsFixedFrame I T x b) (hb' : IsFixedFrame I T x' b') :
    (o.Positive x b ↔ o.Positive x' b') ↔ SameSide (E := E) b b' := by
  subst hx
  by_cases h : o.Positive x b'
  · rw [iff_true_right h, h.iff_sameSide]
    rfl
  · have h1 := (o.positive_flipFrame_iff hTx hb').2 h
    rw [iff_false_right h]
    by_cases h2 : o.Positive x b
    · refine iff_of_false (fun h3 ↦ h3 h2) fun h3 ↦ h ?_
      exact (h2.iff_sameSide b').2 (SameSide.symm h3)
    · refine iff_of_true h2 ?_
      by_contra h3
      refine h2 ((h1.iff_sameSide b).2 (SameSide.symm ?_))
      exact (sameSide_flipFrame_iff hb'.1 hb.1 (hb'.mem_span hb)).2 fun h4 ↦ h3 h4.symm

/-- **Local frames of a manifold**: a field of bases of the tangent spaces that is continuous at a
given point and has a given value there. -/
theorem exists_frame_continuousAt {y₀ : A} {b : Fin m → TangentSpace I y₀}
    (hb : LinearIndependent (M := E) ℝ b) :
    ∃ c : ∀ y : A, Fin m → TangentSpace I y, c y₀ = b ∧
      (∀ y, LinearIndependent (M := E) ℝ (c y)) ∧
      ∀ i, ContinuousAt (fun y ↦ (⟨y, c y i⟩ : TangentBundle I A)) y₀ := by
  classical
  let e := trivializationAt E (TangentSpace I : A → Type _) y₀
  have h0 : y₀ ∈ e.baseSet := mem_baseSet_trivializationAt E _ _
  let B : Fin m → E := fun i ↦ e.linearEquivAt ℝ y₀ h0 (b i)
  have hB : LinearIndependent ℝ B :=
    LinearIndependent.map' hb (e.linearEquivAt ℝ y₀ h0).toLinearMap (LinearEquiv.ker _)
  refine ⟨fun y i ↦ if y ∈ e.baseSet then e.symm y (B i) else (B i : E), ?_, fun y ↦ ?_,
    fun i ↦ ?_⟩
  · funext i
    exact (ite_eq_left h0).trans ((e.linearEquivAt ℝ y₀ h0).symm_apply_apply (b i))
  · by_cases hy : y ∈ e.baseSet
    · simp only [hy]
      exact hB.map' (e.linearEquivAt ℝ y hy).symm.toLinearMap (LinearEquiv.ker _)
    · simp only [hy]
      exact hB
  · rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, (continuousAt_const (y := B i)).congr ?_⟩
    filter_upwards [e.open_baseSet.mem_nhds h0] with y hy
    have h1 := congrArg (fun w : TangentSpace I y ↦ (e ⟨y, w⟩).2)
      (ite_eq_left hy : (if y ∈ e.baseSet then e.symm y (B i) else (B i : E)) = e.symm y (B i))
    refine Eq.trans ?_ h1.symm
    rw [e.apply_mk_symm hy]

/-- Vector fields `(w, v(y))` along `y ↦ (a, y)` in a product with a vector space. -/
theorem continuousAt_tangent_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a w : V)
    {v : ∀ y : A, TangentSpace I y} {y₀ : A}
    (hv : ContinuousAt (fun y ↦ (⟨y, v y⟩ : TangentBundle I A)) y₀) :
    ContinuousAt (fun y ↦ (⟨(a, y), ((w, (v y : E)) : V × E)⟩ :
      TangentBundle (𝓘(ℝ, V).prod I) (V × A))) y₀ :=
  (contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓘(ℝ, V)) (M := V) (I' := I)
    (M' := A)).continuous.continuousAt.comp (f := fun y ↦
      ((⟨a, w⟩, ⟨y, v y⟩) : TangentBundle 𝓘(ℝ, V) V × TangentBundle I A))
        (continuousAt_const.prodMk hv)

/-- The frames `(u, c(y))` along `y ↦ (a, y)`. -/
theorem continuousAt_joinFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V)
    {l : ℕ} (u : Fin l → V) {c : ∀ y : A, Fin m → TangentSpace I y} {y₀ : A}
    (hc : ∀ i, ContinuousAt (fun y ↦ (⟨y, c y i⟩ : TangentBundle I A)) y₀) (i : Fin (l + m)) :
    ContinuousAt (fun y ↦ (⟨(a, y), joinFrame (F := E) u (c y) i⟩ :
      TangentBundle (𝓘(ℝ, V).prod I) (V × A))) y₀ := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simpa [joinFrame] using continuousAt_tangent_slice (I := I) a (u i) (v := fun _ ↦ (0 : E))
      (continuousAt_zero_field continuousAt_id)
  · simpa [joinFrame] using continuousAt_tangent_slice (I := I) a 0 (hc i)

end General

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} {φ : M → X}

theorem framePair_eq_zero_of_neg {z : FramePair n}
    (h : (-1 : orthogonalGroup (Fin n) ℝ) • z = z) : z = 0 := by
  have h2 : (-1 : orthogonalGroup (Fin n) ℝ) • z = -z := by
    refine Prod.ext ?_ ?_ <;>
    · ext i
      change ((-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ _) i = _
      simp [Matrix.neg_mulVec]
  have h3 : (2 : ℝ) • z = 0 := by
    rw [two_smul]
    nth_rw 1 [← h, h2]
    exact neg_add_cancel z
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

variable (n Z φ) in
/-- **A frame of the fixed point set in a tube.** The data are a tube `(τ, κ)` of the orbit map
`φ : M → X`, a point `y` of `N ≅ M^G`, and a basis `c` of the tangent space of `N` at `y`. -/
structure KnotTubePoint where
  /-- The manifold `N`, diffeomorphic to `M^G`. -/
  Base : Type
  [topologicalSpace : TopologicalSpace Base]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin k)) Base]
  [isManifold : IsManifold (𝓡 k) ∞ Base]
  /-- The tube of `M^G` in `M`. -/
  tube : FramePair n × Base → M
  /-- The tube of `Σ` in `X`. -/
  baseTube : (ℝ × ℂ) × Base → X
  isKnotTube : IsKnotTube Z φ tube baseTube
  /-- The point of `N`. -/
  pt : Base
  /-- The basis of the tangent space of `N`. -/
  frame : Fin k → TangentSpace (𝓡 k) pt
  linearIndependent : LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ frame

namespace KnotTubePoint

attribute [instance] topologicalSpace chartedSpace isManifold

variable (t : KnotTubePoint n Z φ)

/-- The fixed point `τ(0, y)` of `M`. -/
def point : M := t.tube (0, t.pt)

/-- The point `κ(0, y)` of `Σ`. -/
def basePoint : X := t.baseTube (0, t.pt)

/-- The frame `(e₁, i e₁, …, eₙ, i eₙ, c)` of `M`. -/
def totalFrame : Fin (2 * n + k) → TangentSpace (𝓡 (2 * n + k)) t.point :=
  tubeFrame t.tube t.pt t.frame

/-- The frame `c` of `M^G`. -/
def fixedFrame : Fin k → TangentSpace (𝓡 (2 * n + k)) t.point :=
  zeroFrame t.tube t.pt t.frame

/-- The frame `(∂/∂p₀, 1, i, c)` of `X`. -/
def orbitFrame : Fin (3 + k) → TangentSpace (𝓡∂ (k + 2 + 1)) t.basePoint :=
  baseFrame t.baseTube t.pt t.frame

/-- The same tube with another point and another basis. -/
def move (y : t.Base) (c : Fin k → TangentSpace (𝓡 k) y)
    (hc : LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ c) : KnotTubePoint n Z φ :=
  { t with pt := y, frame := c, linearIndependent := hc }

theorem isFixedFrame_totalFrame :
    IsFixedFrame (𝓡 (2 * n + k)) (id : M → M) t.point t.totalFrame := by
  refine (isFixedFrame_id_iff finrank_euclideanSpace_fin).2 ?_
  exact (linearIndependent_joinFrame linearIndependent_complexFrame t.linearIndependent).map'
    (mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) t.tube (0, t.pt) :
      FramePair n × EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + k))).toLinearMap
    (LinearMap.ker_eq_bot.2 (t.isKnotTube.injective_mfderiv t.pt))

theorem isFixedFrame_orbitFrame :
    IsFixedFrame (𝓡∂ (k + 2 + 1)) (id : X → X) t.basePoint t.orbitFrame := by
  refine (isFixedFrame_id_iff (by rw [finrank_euclideanSpace_fin]; omega)).2 ?_
  exact (linearIndependent_joinFrame linearIndependent_baseVec t.linearIndependent).map'
    (mfderivWithin (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓡∂ (k + 2 + 1)) t.baseTube {p | 0 ≤ p.1.1} (0, t.pt) :
      (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 2 + 1))).toLinearMap
    (LinearMap.ker_eq_bot.2 (t.isKnotTube.injective_mfderivWithin t.pt))

/-- The map `x ↦ (-1) x` is smooth near `M^G`. -/
theorem mdifferentiableAt_neg (q : FramePair n × t.Base) :
    MDifferentiableAt (𝓡 (2 * n + k)) (𝓡 (2 * n + k))
      (fun x : M ↦ (-1 : orthogonalGroup (Fin n) ℝ) • x) (t.tube q) := by
  have h := t.isKnotTube
  have : Nonempty (FramePair n × t.Base) := ⟨q⟩
  obtain ⟨τi, hττ, hτi⟩ := h.isLocalDiffeomorph.exists_leftInverse h.injective
  have hr : range t.tube ∈ 𝓝 (t.tube q) := h.isLocalDiffeomorph.isOpen_range.mem_nhds ⟨_, rfl⟩
  have h1 : MDifferentiableAt (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) (fun x ↦ t.tube
      ((-1 : orthogonalGroup (Fin n) ℝ) • (τi x).1, (τi x).2)) (t.tube q) :=
    MDifferentiableAt.comp (t.tube q)
      ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((mdifferentiableAt_smul_prod (k := k) (-1 : orthogonalGroup (Fin n) ℝ) _).comp (t.tube q)
        ((hτi.contMDiffAt hr).mdifferentiableAt (by simp)))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hr] with x hx
  obtain ⟨q, rfl⟩ := hx
  rw [hττ, h.map_smul]

/-- The frames `(0, c)` are the frames of the fixed set of `(z, u) ↦ (-z, u)`. -/
theorem _root_.TopComb.isFixedFrame_slice {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] {y : N} {c : Fin k → TangentSpace (𝓡 k) y}
    (hc : LinearIndependent (M := EuclideanSpace ℝ (Fin k)) ℝ c) :
    IsFixedFrame (𝓘(ℝ, FramePair n).prod (𝓡 k)) (fun q : FramePair n × N ↦
      ((-1 : orthogonalGroup (Fin n) ℝ) • q.1, q.2)) (0, y)
      fun i ↦ ((0 : FramePair n), (c i : EuclideanSpace ℝ (Fin k))) := by
  have h1 : Submodule.span ℝ (range (c : Fin k → EuclideanSpace ℝ (Fin k))) = ⊤ :=
    hc.span_eq_top_of_card_eq_finrank' (by simp)
  have h2 : Submodule.span ℝ (range fun i ↦ ((0 : FramePair n),
      (c i : EuclideanSpace ℝ (Fin k)))) = LinearMap.range (LinearMap.inr ℝ _ _) := by
    rw [LinearMap.range_eq_map, ← h1, Submodule.map_span, ← range_comp]
    rfl
  refine ⟨hc.map' (LinearMap.inr ℝ (FramePair n) _)
    (LinearMap.ker_eq_bot.2 LinearMap.inr_injective), fun v ↦ ?_⟩
  have h4 := mfderiv_smul_prod (-1 : orthogonalGroup (Fin n) ℝ) y v
  refine (SetLike.ext_iff.1 h2 v).trans ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    exact h4.trans (Prod.ext (smul_zero _) rfl)
  · replace hv := h4.symm.trans hv
    exact ⟨v.2, Prod.ext (framePair_eq_zero_of_neg (congrArg Prod.fst hv)).symm rfl⟩

theorem isFixedFrame_fixedFrame : IsFixedFrame (𝓡 (2 * n + k))
    (fun x : M ↦ (-1 : orthogonalGroup (Fin n) ℝ) • x) t.point t.fixedFrame :=
  (isFixedFrame_map_iff (t.isKnotTube.isLocalDiffeomorph (0, t.pt))
    (mdifferentiableAt_smul_prod _ _) (t.mdifferentiableAt_neg _) (by simp)
    (.of_forall fun _ ↦ t.isKnotTube.map_smul _ _ _)).2 (isFixedFrame_slice t.linearIndependent)

theorem neg_smul_point : (-1 : orthogonalGroup (Fin n) ℝ) • t.point = t.point := by
  rw [point, ← t.isKnotTube.map_smul, smul_zero]

theorem map_point : φ t.point = t.basePoint := by
  rw [point, t.isKnotTube.proj_eq, gramTheta_eq_zero_iff.2 rfl]
  rfl

variable {t} in
theorem basePoint_eq {t' : KnotTubePoint n Z φ} (h : t.point = t'.point) :
    t.basePoint = t'.basePoint :=
  t.map_point.symm.trans ((congrArg φ h).trans t'.map_point)

variable [IsManifold (𝓡 (2 * n + k)) ∞ M]

theorem continuousAt_totalFrame {c : ∀ y : t.Base, Fin k → TangentSpace (𝓡 k) y}
    (hc : ∀ i, ContinuousAt (fun y ↦ (⟨y, c y i⟩ : TangentBundle (𝓡 k) t.Base)) t.pt)
    (i : Fin (2 * n + k)) : ContinuousAt (fun y ↦ (⟨t.tube (0, y), tubeFrame t.tube y (c y) i⟩ :
      TangentBundle (𝓡 (2 * n + k)) M)) t.pt :=
  ((t.isKnotTube.isLocalDiffeomorph.contMDiff.continuous_tangentMap (by simp)).continuousAt).comp
    (continuousAt_joinFrame (I := 𝓡 k) (0 : FramePair n) (complexFrame n) hc i)

theorem continuousAt_fixedFrame {c : ∀ y : t.Base, Fin k → TangentSpace (𝓡 k) y}
    (hc : ∀ i, ContinuousAt (fun y ↦ (⟨y, c y i⟩ : TangentBundle (𝓡 k) t.Base)) t.pt)
    (i : Fin k) : ContinuousAt (fun y ↦ (⟨t.tube (0, y), zeroFrame t.tube y (c y) i⟩ :
      TangentBundle (𝓡 (2 * n + k)) M)) t.pt :=
  ((t.isKnotTube.isLocalDiffeomorph.contMDiff.continuous_tangentMap (by simp)).continuousAt).comp
    (continuousAt_tangent_slice (I := 𝓡 k) (0 : FramePair n) 0 (hc i))

omit [IsManifold (𝓡 (2 * n + k)) ∞ M] in
theorem continuousAt_orbitFrame [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
    {c : ∀ y : t.Base, Fin k → TangentSpace (𝓡 k) y}
    (hc : ∀ i, ContinuousAt (fun y ↦ (⟨y, c y i⟩ : TangentBundle (𝓡 k) t.Base)) t.pt)
    (i : Fin (3 + k)) : ContinuousAt (fun y ↦ (⟨t.baseTube (0, y), baseFrame t.baseTube y (c y) i⟩ :
      TangentBundle (𝓡∂ (k + 2 + 1)) X)) t.pt := by
  have h1 := (t.isKnotTube.contMDiffOn_base.continuousOn_tangentMapWithin (by simp)
    uniqueMDiffOn_base)
    ⟨(0, t.pt), joinFrame (F := EuclideanSpace ℝ (Fin k)) baseVec (c t.pt) i⟩ (le_refl (0 : ℝ))
  exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨continuousAt_joinFrame (I := 𝓡 k) (0 : ℝ × ℂ) baseVec hc i,
      .of_forall fun y ↦ (le_refl (0 : ℝ))⟩)

end KnotTubePoint

end TopComb
