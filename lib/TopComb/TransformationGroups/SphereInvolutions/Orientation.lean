module

public import TopComb.TransformationGroups.SphereInvolutions.Frames
public import TopComb.Smooth.HaarAverage

/-!
# Orientations of fixed point sets

The fixed point set of a smooth involution `T` of a manifold `M` is a submanifold whose tangent
space at `x` is the space of the tangent vectors of `M` at `x` that are fixed by the differential of
`T`. An orientation of the fixed point set, regarded as a manifold of dimension `k`, is a choice
of positively oriented bases (frames) of these spaces that depends continuously on `x`
(`TopComb.FixedOrientation`). For `T = id` it is an orientation of `M`.

* `TopComb.FixedOrientation`, `TopComb.FixedOrientation.reverse`: orientations of the fixed set and
  the opposite orientation;
* `TopComb.FixedOrientation.positive_iff_of_preconnected`: a continuous family of frames, with a
  connected parameter space, has a constant sign;
* `TopComb.FixedOrientation.eq_of_isPreconnected`: orientations of a connected fixed set that agree
  at a point are equal.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module Bundle

open scoped Manifold ContDiff

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

/-- **Frames of the fixed set.** The vectors `b` form a basis of the space of the tangent vectors at
`x` that are fixed by the differential of `T`, for a fixed point `x` of `T`. -/
def IsFixedFrame (T : M → M) (x : M) (b : Fin k → TangentSpace I x) : Prop :=
  LinearIndependent ℝ b ∧
    ∀ v : TangentSpace I x, v ∈ Submodule.span ℝ (range b) ↔ (mfderiv I I T x v : E) = (v : E)

/-- The family `P` of sets of frames is given near `x` by frames `V y` of the fixed set of `T` that
are continuous at `x`: at the fixed points `y` near `x` the frames in `P y` are the frames that
define the same orientation as `V y`. -/
def OrientsNear [IsManifold I 1 M] (T : M → M)
    (P : ∀ x : M, (Fin k → TangentSpace I x) → Prop) (x : M) : Prop :=
  ∃ V : ∀ y : M, Fin k → TangentSpace I y,
    (∀ i, ContinuousAt (fun y => (⟨y, V y i⟩ : TangentBundle I M)) x) ∧
      ∀ᶠ y in 𝓝 x, T y = y → IsFixedFrame I T y (V y) ∧ ∀ b, P y b ↔ SameSide b (V y)

/-- **Orientations of the fixed point set** of `T : M → M`, as a manifold of dimension `k`: a set of
positive frames of the tangent space of the fixed set at each of its points, which consists of all
frames with one of the two orientations and depends continuously on the point. -/
structure FixedOrientation [IsManifold I 1 M] (T : M → M) (k : ℕ) where
  /-- The positive frames at a point. -/
  Positive : ∀ x : M, (Fin k → TangentSpace I x) → Prop
  apply_eq_of_positive : ∀ {x b}, Positive x b → T x = x
  orientsNear : ∀ x, T x = x → OrientsNear I T Positive x

variable {I} [IsManifold I 1 M]

omit [IsManifold I 1 M] in
theorem IsFixedFrame.of_sameSide {T : M → M} {x : M} {b b' : Fin k → TangentSpace I x}
    (h : SameSide b b') (hb : IsFixedFrame I T x b') : IsFixedFrame I T x b :=
  ⟨h.linearIndependent hb.1, fun v => by rw [h.span_eq]; exact hb.2 v⟩

omit [IsManifold I 1 M] in
theorem IsFixedFrame.mem_span {T : M → M} {x : M} {b b' : Fin k → TangentSpace I x}
    (hb : IsFixedFrame I T x b) (hb' : IsFixedFrame I T x b') (i : Fin k) :
    b i ∈ Submodule.span ℝ (range b') :=
  (hb'.2 _).2 ((hb.2 _).1 (Submodule.subset_span ⟨i, rfl⟩))

namespace FixedOrientation

variable {T : M → M} (o : FixedOrientation I T k)

@[ext] theorem ext {o o' : FixedOrientation I T k}
    (h : ∀ x, T x = x → ∀ b, o.Positive x b ↔ o'.Positive x b) : o = o' := by
  have : o.Positive = o'.Positive := funext fun x => funext fun b => propext <| by
    by_cases hx : T x = x
    · exact h x hx b
    · exact iff_of_false (fun h => hx (o.apply_eq_of_positive h))
        fun h => hx (o'.apply_eq_of_positive h)
  cases o
  cases o'
  congr

theorem exists_frame {x : M} (hx : T x = x) :
    ∃ V : Fin k → TangentSpace I x, IsFixedFrame I T x V ∧
      ∀ b, o.Positive x b ↔ SameSide b V := by
  obtain ⟨V, -, hV⟩ := o.orientsNear x hx
  exact ⟨V x, hV.self_of_nhds hx⟩

theorem exists_positive {x : M} (hx : T x = x) : ∃ b, o.Positive x b := by
  obtain ⟨V, -, hV⟩ := o.exists_frame hx
  exact ⟨V, (hV V).2 (.refl _)⟩

variable {o}

theorem Positive.isFixedFrame {x : M} {b : Fin k → TangentSpace I x} (h : o.Positive x b) :
    IsFixedFrame I T x b := by
  obtain ⟨V, hV, h'⟩ := o.exists_frame (o.apply_eq_of_positive h)
  exact .of_sameSide ((h' b).1 h) hV

/-- The positive frames are the frames on the side of a given positive frame. -/
theorem Positive.iff_sameSide {x : M} {b : Fin k → TangentSpace I x} (h : o.Positive x b)
    (b' : Fin k → TangentSpace I x) : o.Positive x b' ↔ SameSide b' b := by
  obtain ⟨V, -, h'⟩ := o.exists_frame (o.apply_eq_of_positive h)
  rw [h']
  exact ⟨fun h1 => h1.trans ((h' b).1 h).symm, fun h1 => h1.trans ((h' b).1 h)⟩

theorem Positive.congr_point {x y : M} {b : Fin k → TangentSpace I x} (h : o.Positive x b)
    (hxy : x = y) {c : Fin k → TangentSpace I y} (hc : ∀ i, (c i : E) = b i) : o.Positive y c := by
  subst hxy
  rwa [show c = b from funext hc]

/-- Exactly one of a frame and the frame with the opposite first vector is positive. -/
theorem positive_flipFrame_iff [NeZero k] {x : M} (hx : T x = x) {b : Fin k → TangentSpace I x}
    (hb : IsFixedFrame I T x b) : o.Positive x (flipFrame b) ↔ ¬o.Positive x b := by
  obtain ⟨V, hV, h'⟩ := o.exists_frame hx
  rw [h', h']
  exact sameSide_flipFrame_iff hb.1 hV.1 (hb.mem_span hV)

end FixedOrientation

omit [IsManifold I 1 M] in
theorem IsFixedFrame.flipFrame [NeZero k] {T : M → M} {x : M} {b : Fin k → TangentSpace I x}
    (hb : IsFixedFrame I T x b) : IsFixedFrame I T x (flipFrame b) :=
  ⟨linearIndependent_flipFrame hb.1, fun v => by rw [span_flipFrame]; exact hb.2 v⟩

section Coordinates

variable {Z : Type*} [TopologicalSpace Z] {γ : Z → M} {b b' : ∀ z, Fin k → TangentSpace I (γ z)}

/-- **Continuous frames along a map.** Let `b z`, `b' z` be families of tangent vectors at `γ z`,
continuous at `z₀`, linearly independent at `z₀`, with `b z` in the span of `b' z` for `z` near
`z₀`. Whether they are on the same side does not change near `z₀`. -/
theorem eventually_sameSide_iff_of_continuousAt [FiniteDimensional ℝ E] {z₀ : Z}
    (hb : ∀ i, ContinuousAt (fun z => (⟨γ z, b z i⟩ : TangentBundle I M)) z₀)
    (hb' : ∀ i, ContinuousAt (fun z => (⟨γ z, b' z i⟩ : TangentBundle I M)) z₀)
    (hγ : ContinuousAt γ z₀) (hli : LinearIndependent ℝ (b z₀))
    (hli' : LinearIndependent ℝ (b' z₀))
    (hs : ∀ᶠ z in 𝓝 z₀, ∀ i, b z i ∈ Submodule.span ℝ (range (b' z))) :
    ∀ᶠ z in 𝓝 z₀, (SameSide (b z) (b' z) ↔ SameSide (b z₀) (b' z₀)) := by
  set e := trivializationAt E (TangentSpace I : M → Type _) (γ z₀) with he
  have hU : ∀ᶠ z in 𝓝 z₀, γ z ∈ e.baseSet :=
    hγ.preimage_mem_nhds (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ _))
  have hmem := hU.self_of_nhds
  have hL : ∀ z (hz : γ z ∈ e.baseSet), Function.Injective (e.linearEquivAt ℝ (γ z) hz) :=
    fun z hz => (e.linearEquivAt ℝ (γ z) hz).injective
  have hlim : ∀ {c : ∀ z, Fin k → TangentSpace I (γ z)},
      (∀ i, ContinuousAt (fun z => (⟨γ z, c z i⟩ : TangentBundle I M)) z₀) → ∀ i,
      Tendsto (fun z => (e ⟨γ z, c z i⟩).2) (𝓝 z₀) (𝓝 (e ⟨γ z₀, c z₀ i⟩).2) := fun hc i =>
    ((FiberBundle.continuousAt_totalSpace E _).1 (hc i)).2
  have hspan : ∀ z (hz : γ z ∈ e.baseSet), (∀ i, b z i ∈ Submodule.span ℝ (range (b' z))) → ∀ i,
      (e ⟨γ z, b z i⟩).2 ∈ Submodule.span ℝ (range fun j => (e ⟨γ z, b' z j⟩).2) :=
    fun z hz h i => by
      have := Submodule.mem_map_of_mem (f := (e.linearEquivAt ℝ (γ z) hz).toLinearMap) (h i)
      rwa [Submodule.map_span, ← range_comp] at this
  have key := eventually_sameSide_iff (V := fun z i => (e ⟨γ z, b z i⟩).2)
    (V' := fun z i => (e ⟨γ z, b' z i⟩).2)
    (hli.map' (e.linearEquivAt ℝ (γ z₀) hmem).toLinearMap (LinearEquiv.ker _))
    (hli'.map' (e.linearEquivAt ℝ (γ z₀) hmem).toLinearMap (LinearEquiv.ker _))
    (hspan z₀ hmem hs.self_of_nhds) (hlim hb) (hlim hb')
    (by filter_upwards [hU, hs] with z hz hz' using hspan z hz hz')
  filter_upwards [hU, key] with z hz h
  rw [← sameSide_map_iff (hL z hz), ← sameSide_map_iff (hL z₀ hmem)]
  exact h

end Coordinates

namespace FixedOrientation

variable {T : M → M}

/-- The sign of a continuous family of frames along a map is locally constant. -/
theorem eventually_positive_iff [FiniteDimensional ℝ E] (o : FixedOrientation I T k)
    {Z : Type*} [TopologicalSpace Z] {γ : Z → M} {b : ∀ z, Fin k → TangentSpace I (γ z)} {z₀ : Z}
    (hγ : ContinuousAt γ z₀)
    (hb : ∀ i, ContinuousAt (fun z => (⟨γ z, b z i⟩ : TangentBundle I M)) z₀)
    (hT : ∀ᶠ z in 𝓝 z₀, T (γ z) = γ z ∧ IsFixedFrame I T (γ z) (b z)) :
    ∀ᶠ z in 𝓝 z₀, (o.Positive (γ z) (b z) ↔ o.Positive (γ z₀) (b z₀)) := by
  obtain ⟨hz₀, hf₀⟩ := hT.self_of_nhds
  obtain ⟨V, hV, h⟩ := o.orientsNear _ hz₀
  have h1 := h.self_of_nhds hz₀
  have h' := hγ.eventually h
  have := eventually_sameSide_iff_of_continuousAt (b' := fun z => V (γ z)) hb
    (fun i => (hV i).comp hγ) hγ hf₀.1 h1.1.1 (by
      filter_upwards [hT, h'] with z hz hz'
      exact hz.2.mem_span (hz' hz.1).1)
  filter_upwards [this, hT, h'] with z hz1 hz2 hz3
  rw [(hz3 hz2.1).2, h1.2, hz1]

/-- **The sign of a continuous family of frames is constant** if the parameter space is
connected. -/
theorem positive_iff_of_preconnected [FiniteDimensional ℝ E] (o : FixedOrientation I T k)
    {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {γ : Z → M}
    {b : ∀ z, Fin k → TangentSpace I (γ z)} (hγ : Continuous γ)
    (hb : ∀ i, Continuous fun z => (⟨γ z, b z i⟩ : TangentBundle I M))
    (hT : ∀ z, T (γ z) = γ z) (hf : ∀ z, IsFixedFrame I T (γ z) (b z)) (z z' : Z) :
    o.Positive (γ z) (b z) ↔ o.Positive (γ z') (b z') := by
  have h : IsLocallyConstant fun z => o.Positive (γ z) (b z) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z₀ => by
      filter_upwards [o.eventually_positive_iff hγ.continuousAt (fun i => (hb i).continuousAt)
        (.of_forall fun z => ⟨hT z, hf z⟩)] with z hz using propext hz
  exact iff_of_eq (h.apply_eq_of_preconnectedSpace z z')

/-- **Orientations of a connected fixed set that agree at a point are equal.** -/
theorem eq_of_isPreconnected [FiniteDimensional ℝ E] {o o' : FixedOrientation I T k}
    (hF : IsPreconnected {x | T x = x}) {x : M} {b : Fin k → TangentSpace I x}
    (h : o.Positive x b) (h' : o'.Positive x b) : o = o' := by
  have hx := o.apply_eq_of_positive h
  -- Whether the orientations agree at a point is locally constant.
  let S : {x | T x = x} → Prop := fun y => ∀ c, o.Positive y.1 c ↔ o'.Positive y.1 c
  have hS : IsLocallyConstant S := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    obtain ⟨V, hV, h1⟩ := o.orientsNear y.1 y.2
    obtain ⟨V', hV', h2⟩ := o'.orientsNear y.1 y.2
    have key : ∀ᶠ z in 𝓝 y.1, T z = z → (SameSide (V z) (V' z) ↔ SameSide (V y.1) (V' y.1)) := by
      have := eventually_sameSide_iff_of_continuousAt (Z := {x | T x = x}) (γ := Subtype.val)
        (z₀ := y) (b := fun z => V z.1) (b' := fun z => V' z.1)
        (fun i => (hV i).comp (f := Subtype.val) continuous_subtype_val.continuousAt)
        (fun i => (hV' i).comp (f := Subtype.val) continuous_subtype_val.continuousAt)
        continuous_subtype_val.continuousAt (h1.self_of_nhds y.2).1.1 (h2.self_of_nhds y.2).1.1
        (by
          filter_upwards [continuous_subtype_val.continuousAt.eventually h1,
            continuous_subtype_val.continuousAt.eventually h2] with z hz hz'
          exact (hz z.2).1.mem_span (hz' z.2).1)
      rw [nhds_subtype_eq_comap, eventually_comap] at this
      filter_upwards [this] with z hz hTz using hz ⟨z, hTz⟩ rfl
    have hiff : ∀ᶠ z in 𝓝 y.1, T z = z →
        ((∀ c, o.Positive z c ↔ o'.Positive z c) ↔ SameSide (V z) (V' z)) := by
      filter_upwards [h1, h2] with z hz hz' hTz
      refine ⟨fun h => ((hz' hTz).2 _).1 ((h _).1 (((hz hTz).2 _).2 (.refl _))), fun h c => ?_⟩
      rw [(hz hTz).2, (hz' hTz).2]
      exact ⟨fun h1 => h1.trans h, fun h1 => h1.trans h.symm⟩
    have h0 := hiff.self_of_nhds y.2
    filter_upwards [continuous_subtype_val.continuousAt.eventually key,
      continuous_subtype_val.continuousAt.eventually hiff] with z hz hz'
    exact propext (((hz' z.2).trans (hz z.2)).trans h0.symm)
  have : PreconnectedSpace {x | T x = x} := isPreconnected_iff_preconnectedSpace.1 hF
  refine ext fun y hy c => ?_
  have h0 : S ⟨x, hx⟩ := fun c => by rw [h.iff_sameSide, h'.iff_sameSide]
  exact (iff_of_eq (hS.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩)).2 h0 c

/-- The family of the opposite frames of a local orientation is a local orientation. -/
theorem _root_.TopComb.OrientsNear.reverse [NeZero k] {T : M → M}
    {P : ∀ x : M, (Fin k → TangentSpace I x) → Prop} {x : M} (hP : OrientsNear I T P x) :
    OrientsNear I T (fun y b => P y (flipFrame b)) x := by
  obtain ⟨V, hV, h⟩ := hP
  refine ⟨fun y => flipFrame (V y), fun i => ?_, ?_⟩
  · by_cases hi : i = 0
    · have := hV i
      simp only [flipFrame, hi, ite_true] at this ⊢
      rw [FiberBundle.continuousAt_totalSpace] at this ⊢
      refine ⟨this.1, (this.2.neg).congr ?_⟩
      set e := trivializationAt E (TangentSpace I : M → Type _) x
      filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x)] with y hy
      exact ((e.linearEquivAt ℝ y hy).map_neg _).symm
    · simpa only [flipFrame, hi, ite_false] using hV i
  · filter_upwards [h] with y hy hTy
    obtain ⟨h1, h2⟩ := hy hTy
    refine ⟨h1.flipFrame, fun b => ?_⟩
    rw [h2]
    have key : ∀ {c c' : Fin k → TangentSpace I y}, SameSide c c' →
        SameSide (flipFrame c) (flipFrame c') := by
      rintro c c' ⟨A, hA, h⟩
      refine ⟨flipMatrix k * A * flipMatrix k, ?_, fun i => ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul, det_flipMatrix]
        linarith
      · rw [flipFrame_eq_sum, ← sum_mul_smul]
        simp only [← flipFrame_eq_sum, flipFrame_flipFrame]
        rw [← sum_mul_smul]
        simp only [← h]
        exact flipFrame_eq_sum c i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := key h
      rwa [flipFrame_flipFrame] at this
    · have := key h
      rwa [flipFrame_flipFrame] at this

/-- **The opposite orientation.** -/
def reverse [NeZero k] (o : FixedOrientation I T k) : FixedOrientation I T k where
  Positive x b := o.Positive x (flipFrame b)
  apply_eq_of_positive h := o.apply_eq_of_positive h
  orientsNear x hx := (o.orientsNear x hx).reverse

@[simp] theorem reverse_positive [NeZero k] (o : FixedOrientation I T k) (x : M)
    (b : Fin k → TangentSpace I x) : o.reverse.Positive x b ↔ o.Positive x (flipFrame b) := Iff.rfl

end FixedOrientation

end TopComb
