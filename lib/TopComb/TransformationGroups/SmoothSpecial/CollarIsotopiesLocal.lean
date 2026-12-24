module

public import TopComb.TransformationGroups.SmoothSpecial.OrbitManifold

/-!
# Local lifts of isotopies of collars

Let `φ : M → X` be a smooth orbit map of a special `G`-manifold, and let
`F_t : ℝ₊ × B → X` be a smooth family of diffeomorphisms onto open subsets of `X` that is constant
on `0 × B`. Near every point `(t, p)` with `φ(p) = F_t(s, b)` there is a smooth family of curves
`r ↦ λ(t, p, r)` in `M` with `λ(t, p, 0) = p` and `φ(λ(t, p, r)) = F_{t + r}(s, b)`, which is
constant for `s = 0`. This is the local part of the proof of G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, Theorem VI.6.1 (pp. 328-330): near a singular orbit
the orbit map is `(v, y) ↦ (‖v‖², y)`, and a diffeomorphism of the half-space lifts.

* `TopComb.IsCollarMotion`: smooth families of diffeomorphisms of `ℝ₊ × B` onto open subsets;
* `TopComb.IsCollarMotion.hasLocalLift`: the local lifts.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Module Filter

open scoped ContDiff Manifold

namespace TopComb

open Whitney

variable {m : ℕ} {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]

/-- The points `(t, F_t(s, b))` with `s ≥ 0`. -/
def collarTrace (F : ℝ × (ℝ × B) → X) : Set (ℝ × X) :=
  (fun p : ℝ × (ℝ × B) ↦ (p.1, F p)) '' {p | 0 ≤ p.2.1}

variable (IB) in
/-- **Motions of a collar.** The maps `F_t : ℝ₊ × B → X` form a smooth family of diffeomorphisms
onto open subsets of `X`: the map `(t, s, b) ↦ (t, F_t(s, b))` is a diffeomorphism onto an open
subset of `ℝ × X`, with inverse `(t, x) ↦ (t, F'(t, x))`. The family is constant on `0 × B`. The
values of `F` at points with `s < 0`, and of `F'` off the image, play no role. -/
structure IsCollarMotion (F : ℝ × (ℝ × B) → X) (F' : ℝ × X → ℝ × B) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IB)) (𝓡∂ (m + 1)) ∞ F {p | 0 ≤ p.2.1}
  isOpen : IsOpen (collarTrace F)
  smooth_inv : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) (𝓘(ℝ, ℝ).prod IB) ∞ F' (collarTrace F)
  left_inv : ∀ p : ℝ × (ℝ × B), 0 ≤ p.2.1 → F' (p.1, F p) = p.2
  const : ∀ t b, F (t, (0, b)) = F (0, (0, b))

/-- **Motions in coordinates.** The map `(s, y, t) ↦ (c(F_t(s, β(y))), t)`, where `β` parametrizes
a subset of `B`, and `c` are coordinates of `X`. -/
def motionCoord (F : ℝ × (ℝ × B) → X) (c : X → ℝ × EuclideanSpace ℝ (Fin m))
    (β : EuclideanSpace ℝ (Fin m) → B) (p : ℝ × (EuclideanSpace ℝ (Fin m) × ℝ)) :
    ℝ × (EuclideanSpace ℝ (Fin m) × ℝ) :=
  ((c (F (p.2.2, (max p.1 0, β p.2.1)))).1, ((c (F (p.2.2, (max p.1 0, β p.2.1)))).2, p.2.2))

/-- A smooth motion is smooth in coordinates, on an open set. -/
theorem isOpen_and_smoothOnHalf_motionCoord [IB.Boundaryless] [IsManifold IB ∞ B]
    {F : ℝ × (ℝ × B) → X}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IB)) (𝓡∂ (m + 1)) ∞ F {p | 0 ≤ p.2.1})
    {S : Set (ℝ × EuclideanSpace ℝ (Fin m))} (χ : SmoothParam (𝓡∂ (m + 1)) X S) (b₀ : B) :
    IsOpen ({p | p.2.1 ∈ (extChartAt IB b₀).target} ∩
      (fun p : ℝ × (EuclideanSpace ℝ (Fin m) × ℝ) ↦
        F (p.2.2, (max p.1 0, (extChartAt IB b₀).symm p.2.1))) ⁻¹' (χ.toFun '' S)) ∧
    SmoothOnHalf (motionCoord F χ.invFun (extChartAt IB b₀).symm)
      ({p | p.2.1 ∈ (extChartAt IB b₀).target} ∩ (fun p : ℝ × (EuclideanSpace ℝ (Fin m) × ℝ) ↦
        F (p.2.2, (max p.1 0, (extChartAt IB b₀).symm p.2.1))) ⁻¹' (χ.toFun '' S)) := by
  set β := extChartAt IB b₀
  let E := EuclideanSpace ℝ (Fin m)
  let x : ℝ × (E × ℝ) → X := fun p ↦ F (p.2.2, (max p.1 0, β.symm p.2.1))
  have hmax {s : ℝ} (hs : 0 ≤ s) : max s 0 = s := max_eq_left hs
  have hU : IsOpen ({p | p.2.1 ∈ β.target} ∩ x ⁻¹' (χ.toFun '' S)) := by
    refine ContinuousOn.isOpen_inter_preimage ?_ ((isOpen_extChartAt_target b₀).preimage
      (by fun_prop)) χ.isOpen_image
    refine hF.continuousOn.comp (Continuous.continuousOn (by fun_prop) |>.prodMk
      ((Continuous.continuousOn (by fun_prop)).prodMk
        ((continuousOn_extChartAt_symm b₀).comp (Continuous.continuousOn (by fun_prop))
          fun p hp ↦ hp))) fun p _ ↦ ?_
    exact le_max_right p.1 0
  refine ⟨hU, smoothOnHalf_of_contDiffOn_sq hU ?_⟩
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × (E × ℝ)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IB)) ∞
      (fun q : ℝ × (E × ℝ) ↦ (q.2.2, (q.1 ^ 2, β.symm q.2.1))) 
      (sqMap ⁻¹' ({p | p.2.1 ∈ β.target} ∩ x ⁻¹' (χ.toFun '' S))) := by
    refine ContMDiffOn.prodMk (ContDiff.contMDiff (by fun_prop)).contMDiffOn
      (ContMDiffOn.prodMk (ContDiff.contMDiff (by fun_prop)).contMDiffOn ?_)
    exact (contMDiffOn_extChartAt_symm b₀).comp (ContDiff.contMDiff (f := fun q : ℝ × (E × ℝ) ↦
      q.2.1) (by fun_prop)).contMDiffOn fun q hq ↦ hq.1
  have h2 := χ.contMDiffOn_invFun.comp (hF.comp h1 fun q _ ↦ sq_nonneg q.1)
    fun q hq ↦ by
      have h3 := hq.2
      simp only [mem_preimage, x, sqMap, hmax (sq_nonneg q.1)] at h3
      exact h3
  have h4 := contMDiffOn_iff_contDiffOn.1 h2
  refine ((contDiff_fst.comp_contDiffOn h4).prodMk ((contDiff_snd.comp_contDiffOn h4).prodMk
    (contDiff_snd.comp contDiff_snd).contDiffOn)).congr fun q _ ↦ ?_
  simp only [motionCoord, hmax (sq_nonneg q.1), comp_apply]

namespace IsCollarMotion

variable {F : ℝ × (ℝ × B) → X} {F' : ℝ × X → ℝ × B}

theorem inv_nonneg (h : IsCollarMotion IB F F') {p : ℝ × X} (hp : p ∈ collarTrace F) :
    0 ≤ (F' p).1 := by
  obtain ⟨q, hq, rfl⟩ := hp
  rw [h.left_inv q hq]
  exact hq

theorem right_inv (h : IsCollarMotion IB F F') {t : ℝ} {x : X} (hp : (t, x) ∈ collarTrace F) :
    F (t, F' (t, x)) = x := by
  obtain ⟨q, hq, hqp⟩ := hp
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hqp
  change F (q.1, F' (q.1, F q)) = F q
  rw [h.left_inv q hq]

/-- The motion of a point with coordinates `(s, b)` at time `t`. -/
theorem contMDiffOn_move (h : IsCollarMotion IB F F') :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))).prod 𝓘(ℝ, ℝ)) (𝓡∂ (m + 1)) ∞
      (fun q : (ℝ × X) × ℝ ↦ F (q.1.1 + q.2, F' q.1)) (collarTrace F ×ˢ univ) := by
  refine h.smooth.comp (t := {p : ℝ × (ℝ × B) | 0 ≤ p.2.1}) (ContMDiffOn.prodMk ?_
    (h.smooth_inv.comp contMDiffOn_fst fun q hq ↦ hq.1)) fun q hq ↦ h.inv_nonneg hq.1
  exact ((contMDiff_fst.comp contMDiff_fst).add contMDiff_snd).contMDiffOn

/-- **A motion of a collar in coordinates at the boundary.** Let `χ` be a parametrization of an open
subset of `X` by `ℝ₊ × ℝᵐ`, and let `β` be a chart of `B`. In these coordinates the motion is a
diffeomorphism `f` between open subsets of `ℝ₊ × (ℝᵐ × ℝ)`, where the last coordinate is the time.
-/
theorem exists_isHalfInverse [IB.Boundaryless] [IsManifold IB ∞ B] (h : IsCollarMotion IB F F')
    (χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace (EuclideanSpace ℝ (Fin m)))) (b₀ : B) :
    ∃ (f g : ℝ × (EuclideanSpace ℝ (Fin m) × ℝ) → ℝ × (EuclideanSpace ℝ (Fin m) × ℝ))
      (U U' : Set (ℝ × (EuclideanSpace ℝ (Fin m) × ℝ))), IsOpen U ∧ IsOpen U' ∧
      IsHalfInverse f g U U' ∧ IsHalfInverse g f U' U ∧
      (∀ s y t, 0 ≤ s → ((s, (y, t)) ∈ U' ↔ (t, χ.toFun (s, y)) ∈ collarTrace F ∧
        (F' (t, χ.toFun (s, y))).2 ∈ (extChartAt IB b₀).source)) ∧
      (∀ s y t, 0 ≤ s → g (s, (y, t)) = ((F' (t, χ.toFun (s, y))).1,
        (extChartAt IB b₀ (F' (t, χ.toFun (s, y))).2, t))) ∧
      ∀ s y t, (s, (y, t)) ∈ U → 0 ≤ s →
        χ.toFun ((f (s, (y, t))).1, (f (s, (y, t))).2.1) =
          F (t, (s, (extChartAt IB b₀).symm y)) ∧ (f (s, (y, t))).2.2 = t := by
  set β := extChartAt IB b₀
  let E := EuclideanSpace ℝ (Fin m)
  let x : ℝ × (E × ℝ) → X := fun p ↦ F (p.2.2, (max p.1 0, β.symm p.2.1))
  let x' : ℝ × (E × ℝ) → ℝ × X := fun p ↦ (p.2.2, χ.toFun (max p.1 0, p.2.1))
  let f : ℝ × (E × ℝ) → ℝ × (E × ℝ) := motionCoord F χ.invFun β.symm
  let g : ℝ × (E × ℝ) → ℝ × (E × ℝ) := fun p ↦ ((F' (x' p)).1, (β (F' (x' p)).2, p.2.2))
  let U : Set (ℝ × (E × ℝ)) := {p | p.2.1 ∈ β.target} ∩ x ⁻¹' (χ.toFun '' halfSpace E)
  let U' : Set (ℝ × (E × ℝ)) := x' ⁻¹' collarTrace F ∩ (fun p ↦ (F' (x' p)).2) ⁻¹' β.source
  have hmax {s : ℝ} (hs : 0 ≤ s) : max s 0 = s := max_eq_left hs
  obtain ⟨hU, hf⟩ := isOpen_and_smoothOnHalf_motionCoord h.smooth χ b₀
  have hx' : Continuous x' := by
    refine Continuous.prodMk (by fun_prop) (χ.contMDiffOn_toFun.continuousOn.comp_continuous
      (by fun_prop) fun p ↦ ?_)
    exact le_max_right p.1 0
  have hU' : IsOpen U' := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (h.isOpen.preimage hx')
      (isOpen_extChartAt_source b₀)
    exact continuous_snd.comp_continuousOn
      (h.smooth_inv.continuousOn.comp hx'.continuousOn fun p hp ↦ hp)
  have hg : SmoothOnHalf g U' := by
    refine smoothOnHalf_of_contDiffOn_sq hU' ?_
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × (E × ℝ)) (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ∞
        (fun q : ℝ × (E × ℝ) ↦ (q.2.2, χ.toFun (q.1 ^ 2, q.2.1))) (sqMap ⁻¹' U') := by
      refine ContMDiffOn.prodMk (ContDiff.contMDiff (by fun_prop)).contMDiffOn ?_
      exact χ.contMDiffOn_toFun.comp (ContDiff.contMDiff (f := fun q : ℝ × (E × ℝ) ↦
        (q.1 ^ 2, q.2.1)) (by fun_prop)).contMDiffOn fun q _ ↦ sq_nonneg q.1
    have hx'q (q : ℝ × (E × ℝ)) : x' (sqMap q) = (q.2.2, χ.toFun (q.1 ^ 2, q.2.1)) := by
      simp only [x', sqMap, hmax (sq_nonneg q.1)]
    have h2 := h.smooth_inv.comp h1 fun q hq ↦ by
      rw [mem_preimage, ← hx'q]
      exact hq.1
    have h4 := contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn h2)
    have h5 := contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := IB) (x := b₀)).comp
      (contMDiff_snd.comp_contMDiffOn h2) fun q hq ↦ by
        have h3 := hq.2
        rw [mem_preimage, hx'q, extChartAt_source] at h3
        exact h3)
    refine (h4.prodMk (h5.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)).congr fun q _ ↦ ?_
    change ((F' (x' (sqMap q))).1, (β (F' (x' (sqMap q))).2, q.2.2)) = _
    rw [hx'q]
    rfl
  have hfn : ∀ p ∈ U, 0 ≤ p.1 → 0 ≤ (f p).1 := fun p hp _ ↦ χ.invFun_mem hp.2
  have hgn : ∀ p ∈ U', 0 ≤ p.1 → 0 ≤ (g p).1 := fun p hp _ ↦ h.inv_nonneg hp.1
  have hx'f : ∀ p ∈ U, 0 ≤ p.1 → x' (f p) = (p.2.2, x p) ∧
      F' (x' (f p)) = (p.1, β.symm p.2.1) := fun p hp hp0 ↦ by
    have h1 : x' (f p) = (p.2.2, x p) := by
      refine Prod.ext rfl ?_
      change χ.toFun (max (χ.invFun (x p)).1 0, (χ.invFun (x p)).2) = _
      rw [hmax (χ.invFun_mem hp.2)]
      exact χ.right_inv hp.2
    refine ⟨h1, ?_⟩
    rw [h1]
    refine (h.left_inv (p.2.2, (max p.1 0, β.symm p.2.1)) (le_max_right p.1 0)).trans ?_
    rw [hmax hp0]
  have hxg : ∀ p ∈ U', 0 ≤ p.1 → x (g p) = χ.toFun (p.1, p.2.1) := fun p hp hp0 ↦ by
    change F (p.2.2, (max (F' (x' p)).1 0, β.symm (β (F' (x' p)).2))) = _
    rw [hmax (h.inv_nonneg hp.1), β.left_inv hp.2]
    refine (h.right_inv hp.1).trans ?_
    rw [hmax hp0]
  have hfU : ∀ p ∈ U, 0 ≤ p.1 → f p ∈ U' := fun p hp hp0 ↦ by
    obtain ⟨h1, h2⟩ := hx'f p hp hp0
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, h1]
      exact ⟨(p.2.2, (max p.1 0, β.symm p.2.1)), le_max_right p.1 0, rfl⟩
    · rw [mem_preimage, h2]
      exact β.map_target hp.1
  have hgU : ∀ p ∈ U', 0 ≤ p.1 → g p ∈ U := fun p hp hp0 ↦ by
    refine ⟨β.map_source hp.2, ?_⟩
    rw [mem_preimage, hxg p hp hp0]
    exact mem_image_of_mem _ hp0
  have hgf : ∀ p ∈ U, 0 ≤ p.1 → g (f p) = p := fun p hp hp0 ↦ by
    change ((F' (x' (f p))).1, (β (F' (x' (f p))).2, p.2.2)) = p
    rw [(hx'f p hp hp0).2, β.right_inv hp.1]
  have hfg : ∀ p ∈ U', 0 ≤ p.1 → f (g p) = p := fun p hp hp0 ↦ by
    change ((χ.invFun (x (g p))).1, ((χ.invFun (x (g p))).2, p.2.2)) = p
    rw [hxg p hp hp0, χ.left_inv (p.1, p.2.1) hp0]
  refine ⟨f, g, U, U', hU, hU', .of_inverse hU hU' hf hg hfn hgn hfU hgU hgf hfg,
    .of_inverse hU' hU hg hf hgn hfn hgU hfU hfg hgf, fun s y t hs ↦ ?_, fun s y t hs ↦ ?_,
    fun s y t hp hs ↦ ⟨?_, rfl⟩⟩
  · simp only [U', x', mem_inter_iff, mem_preimage, hmax hs]
  · simp only [g, x', hmax hs]
  · refine (χ.right_inv hp.2).trans ?_
    simp only [x, hmax hs]

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {K : Subgroup G} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [DistribMulAction K V] {φ : M → X}

variable (IM F F' φ) in
/-- **Local lifts** of the motion `F` near the point `(t₀, p₀)`. -/
def HasLocalLift (u₀ : ℝ × M) : Prop :=
  ∃ O : Set ((ℝ × M) × ℝ), IsOpen O ∧ (u₀, 0) ∈ O ∧ ∃ l : (ℝ × M) × ℝ → M,
    ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℝ)) IM ∞ l O ∧ ∀ u r, (u, r) ∈ O →
      l (u, 0) = u.2 ∧ φ (l (u, r)) = F (u.1 + r, F' (u.1, φ u.2)) ∧
        ((F' (u.1, φ u.2)).1 = 0 → l (u, r) = u.2)

/-- **Local lifts at interior points.** -/
theorem hasLocalLift_interior [Subsingleton V] (h : IsCollarMotion IB F F')
    (hφ : ContMDiff IM (𝓡∂ (m + 1)) ∞ φ) (hφG : ∀ (g : G) p, φ (g • p) = φ p)
    {σ : V × EuclideanSpace ℝ (Fin (m + 1)) → M} (hσ : IsProductSlice I IM K σ)
    (χ : SmoothParam (𝓡∂ (m + 1)) X (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hσχ : ∀ v y, φ (σ (v, y)) = χ.toFun y) (g₀ : G) (q₀ : V × EuclideanSpace ℝ (Fin (m + 1)))
    {t₀ : ℝ} (ht₀ : (t₀, φ (g₀ • σ q₀)) ∈ collarTrace F) :
    HasLocalLift F F' IM φ (t₀, g₀ • σ q₀) := by
  obtain ⟨U, hU, hp₀, a, q, ha₀, hq₀, ha, hq, haq⟩ := hσ.exists_lift g₀ q₀
  -- The points `(t, p)` over the collar, with `p` in the domain of the coordinates.
  let O₁ : Set (ℝ × M) := {u | u.2 ∈ U ∧ (u.1, φ u.2) ∈ collarTrace F}
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ∞
      (fun u : ℝ × M ↦ (u.1, φ u.2)) := contMDiff_fst.prodMk (hφ.comp contMDiff_snd)
  have hO₁ : IsOpen O₁ := (hU.preimage continuous_snd).inter (h.isOpen.preimage hφ'.continuous)
  let e : (ℝ × M) × ℝ → X := fun w ↦ F (w.1.1 + w.2, F' (w.1.1, φ w.1.2))
  have he : ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℝ)) (𝓡∂ (m + 1)) ∞ e (O₁ ×ˢ univ) :=
    h.contMDiffOn_move.comp (f := fun w : (ℝ × M) × ℝ ↦ ((w.1.1, φ w.1.2), w.2))
      ((hφ'.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun w hw ↦ ⟨hw.1.2, trivial⟩
  have hO := he.continuousOn.isOpen_inter_preimage (hO₁.prod isOpen_univ) χ.isOpen_image
  have hpt (u : ℝ × M) (hu : u ∈ O₁) : e (u, 0) = φ u.2 := by
    change F (u.1 + 0, F' (u.1, φ u.2)) = _
    rw [add_zero, h.right_inv hu.2]
  have hφq (p : M) (hp : p ∈ U) : φ p = χ.toFun (q p).2 := by
    conv_lhs => rw [← haq p hp]
    rw [hφG, ← hσχ (q p).1]
  refine ⟨_, hO, ⟨⟨⟨hp₀, ht₀⟩, trivial⟩, ?_⟩, fun w ↦ a w.1.2 • σ (0, χ.invFun (e w)), ?_,
    fun u r hur ↦ ?_⟩
  · rw [mem_preimage, hpt _ ⟨hp₀, ht₀⟩, hφq _ hp₀]
    exact mem_image_of_mem _ (mem_univ _)
  · have h1 := χ.contMDiffOn_invFun.comp (he.mono inter_subset_left) fun w hw ↦ hw.2
    have h2 : ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℝ)) IM ∞
        (fun w ↦ σ ((0 : V), χ.invFun (e w))) (O₁ ×ˢ univ ∩ e ⁻¹' (χ.toFun '' univ)) :=
      hσ.contMDiff.comp_contMDiffOn ((contDiff_const.prodMk contDiff_id).contMDiff.comp_contMDiffOn
        (g := fun y ↦ ((0 : V), y)) h1)
    have h3 : ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℝ)) I ∞ (fun w : (ℝ × M) × ℝ ↦ a w.1.2)
        (O₁ ×ˢ univ ∩ e ⁻¹' (χ.toFun '' univ)) :=
      ha.comp (contMDiff_snd.comp contMDiff_fst).contMDiffOn fun w hw ↦ hw.1.1.1
    exact (contMDiff_smul (I := I) (I' := IM) (n := ∞)).comp_contMDiffOn (h3.prodMk h2)
  · have hu : u ∈ O₁ := hur.1.1
    have h0 : a u.2 • σ (0, χ.invFun (e (u, 0))) = u.2 := by
      rw [hpt u hu, hφq _ hu.1, χ.left_inv _ (mem_univ _), Subsingleton.elim 0 (q u.2).1]
      exact haq _ hu.1
    refine ⟨h0, ?_, fun hs ↦ ?_⟩
    · change φ (a u.2 • σ (0, χ.invFun (e (u, r)))) = e (u, r)
      rw [hφG, hσχ, χ.right_inv hur.2]
    · refine Eq.trans ?_ h0
      have h1 : e (u, r) = e (u, 0) := by
        change F (u.1 + r, F' (u.1, φ u.2)) = F (u.1 + 0, F' (u.1, φ u.2))
        rw [show F' (u.1, φ u.2) = (0, (F' (u.1, φ u.2)).2) from Prod.ext hs rfl]
        exact (h.const _ _).trans (h.const _ _).symm
      change a u.2 • σ (0, χ.invFun (e (u, r))) = _
      rw [h1]

/-- **Local lifts at boundary points.** The slice has the form `φ(σ(v, y)) = χ(‖v‖², y)`, and the
motion is a diffeomorphism of the half-space, which lifts to `(v, y)`. -/
theorem hasLocalLift_boundary [IB.Boundaryless] [IsManifold IB ∞ B]
    (h : IsCollarMotion IB F F') (hφG : ∀ (g : G) p, φ (g • p) = φ p)
    {σ : V × EuclideanSpace ℝ (Fin m) → M} (hσ : IsProductSlice I IM K σ)
    (χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace (EuclideanSpace ℝ (Fin m))))
    (hσχ : ∀ v y, φ (σ (v, y)) = χ.toFun (‖v‖ ^ 2, y)) (g₀ : G)
    (q₀ : V × EuclideanSpace ℝ (Fin m)) {t₀ : ℝ} (ht₀ : (t₀, φ (g₀ • σ q₀)) ∈ collarTrace F) :
    HasLocalLift F F' IM φ (t₀, g₀ • σ q₀) := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨O₀, hO₀, hp₀, a, q, ha₀, hq₀, ha, hq, haq⟩ := hσ.exists_lift g₀ q₀
  obtain ⟨f, g, U, U', hU, hU', hfg, hgf, hmem, hg, hf⟩ :=
    h.exists_isHalfInverse χ (F' (t₀, φ (g₀ • σ q₀))).2
  have hφq (p : M) (hp : p ∈ O₀) : φ p = χ.toFun (‖(q p).1‖ ^ 2, (q p).2) := by
    conv_lhs => rw [← haq p hp]
    rw [hφG, ← hσχ]
  -- The coordinates `(v, (y, t))` of `(t, p)`, and the coordinates that belong to the collar.
  let c : ℝ × M → V × (E × ℝ) := fun u ↦ ((q u.2).1, ((q u.2).2, u.1))
  let w : ℝ × M → V × (E × ℝ) := fun u ↦ liftMap g (c u)
  let O₁ : Set (ℝ × M) := {u | u.2 ∈ O₀} ∩ c ⁻¹' (normSqMap ⁻¹' U')
  have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V × (E × ℝ)) ∞ c {u | u.2 ∈ O₀} := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V × E) ∞ (fun u : ℝ × M ↦ q u.2) {u | u.2 ∈ O₀} :=
      hq.comp contMDiffOn_snd fun u hu ↦ hu
    exact (contDiff_fst.contMDiff.comp_contMDiffOn h1).prodMk_space
      ((contDiff_snd.contMDiff.comp_contMDiffOn h1).prodMk_space contMDiffOn_fst)
  have hO₁ : IsOpen O₁ := hc.continuousOn.isOpen_inter_preimage (hO₀.preimage continuous_snd)
    (hU'.preimage contDiff_normSqMap.continuous)
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V × (E × ℝ)) ∞ w O₁ :=
    (hgf.contDiffOn_liftMap hU' hU).contMDiffOn.comp (hc.mono inter_subset_left) fun u hu ↦ hu.2
  let s : (ℝ × M) × ℝ → V × (E × ℝ) := fun z ↦
    ((w z.1).1, ((w z.1).2.1, (w z.1).2.2 + z.2))
  have hs : ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V × (E × ℝ)) ∞ s (O₁ ×ˢ univ) := by
    have h1 : ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V × (E × ℝ)) ∞
        (fun z : (ℝ × M) × ℝ ↦ w z.1) (O₁ ×ˢ univ) := hw.comp contMDiffOn_fst fun z hz ↦ hz.1
    have h2 : ContDiff ℝ ∞ fun z : (V × (E × ℝ)) × ℝ ↦ (z.1.1, (z.1.2.1, z.1.2.2 + z.2)) := by
      fun_prop
    exact h2.contMDiff.comp_contMDiffOn (h1.prodMk_space contMDiffOn_snd)
  have hO := hs.continuousOn.isOpen_inter_preimage (hO₁.prod isOpen_univ)
    (hU.preimage contDiff_normSqMap.continuous)
  -- The coordinates of the point of the collar below `(t, p)`.
  have hwn (u : ℝ × M) (hu : u ∈ O₁) : normSqMap (w u) = ((F' (u.1, φ u.2)).1,
      (extChartAt IB (F' (t₀, φ (g₀ • σ q₀))).2 (F' (u.1, φ u.2)).2, u.1)) := by
    refine (hgf.normSqMap_liftMap hu.2).trans ((hg _ _ _ (sq_nonneg _)).trans ?_)
    rw [hφq _ hu.1]
  have hs0 (u : ℝ × M) (hu : u ∈ O₁) : s (u, 0) = w u := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact add_zero _
  have hfs0 (u : ℝ × M) (hu : u ∈ O₁) : liftMap f (s (u, 0)) = c u := by
    rw [hs0 u hu]
    exact hgf.liftMap_liftMap hu.2
  have hu₀ : (t₀, g₀ • σ q₀) ∈ O₁ := by
    refine ⟨hp₀, (hmem _ _ _ (sq_nonneg _)).2 ?_⟩
    change (t₀, χ.toFun (‖(q (g₀ • σ q₀)).1‖ ^ 2, (q (g₀ • σ q₀)).2)) ∈ _ ∧
      (F' (t₀, χ.toFun (‖(q (g₀ • σ q₀)).1‖ ^ 2, (q (g₀ • σ q₀)).2))).2 ∈ _
    rw [← hφq _ hp₀]
    exact ⟨ht₀, mem_extChartAt_source _⟩
  have hsn (u : ℝ × M) (hu : u ∈ O₁) (r : ℝ) (hur : normSqMap (s (u, r)) ∈ U) :
      χ.toFun (‖(liftMap f (s (u, r))).1‖ ^ 2, (liftMap f (s (u, r))).2.1) =
        F (u.1 + r, F' (u.1, φ u.2)) := by
    have h1 := hwn u hu
    have h2 : normSqMap (s (u, r)) = ((F' (u.1, φ u.2)).1,
        (extChartAt IB (F' (t₀, φ (g₀ • σ q₀))).2 (F' (u.1, φ u.2)).2, u.1 + r)) := by
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h4
      exact Prod.ext h3 (Prod.ext h4 (congrArg (· + r) h5))
    have h3 := hfg.normSqMap_liftMap hur
    have h4 := ((hmem _ _ _ (sq_nonneg _)).1 hu.2)
    change (u.1, χ.toFun (‖(q u.2).1‖ ^ 2, (q u.2).2)) ∈ _ ∧
      (F' (u.1, χ.toFun (‖(q u.2).1‖ ^ 2, (q u.2).2))).2 ∈ _ at h4
    rw [← hφq _ hu.1] at h4
    rw [h2] at hur h3
    have h5 := (hf _ _ _ hur (h.inv_nonneg h4.1)).1
    rw [← h3, (extChartAt IB _).left_inv h4.2] at h5
    exact h5
  refine ⟨_, hO, ⟨⟨hu₀, trivial⟩, ?_⟩,
    fun z ↦ a z.1.2 • σ ((liftMap f (s z)).1, (liftMap f (s z)).2.1), ?_, fun u r hur ↦ ?_⟩
  · rw [mem_preimage, mem_preimage, hs0 _ hu₀]
    exact (hgf.normSqMap_liftMap hu₀.2).symm ▸ hgf.mapsTo _ hu₀.2 (normSqMap_nonneg _)
  · have h1 := (hfg.contDiffOn_liftMap (V := V) hU hU').contMDiffOn.comp (hs.mono inter_subset_left)
      fun z hz ↦ hz.2
    have h2 : ContDiff ℝ ∞ fun z : V × (E × ℝ) ↦ (z.1, z.2.1) := by fun_prop
    have h3 : ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℝ)) I ∞ (fun z : (ℝ × M) × ℝ ↦ a z.1.2)
        (O₁ ×ˢ univ ∩ s ⁻¹' (normSqMap ⁻¹' U)) :=
      ha.comp (contMDiff_snd.comp contMDiff_fst).contMDiffOn fun z hz ↦ hz.1.1.1
    exact (contMDiff_smul (I := I) (I' := IM) (n := ∞)).comp_contMDiffOn
      (h3.prodMk ((hσ.contMDiff.comp h2.contMDiff).comp_contMDiffOn h1))
  · have hu : u ∈ O₁ := hur.1.1
    have h0 : a u.2 • σ ((liftMap f (s (u, 0))).1, (liftMap f (s (u, 0))).2.1) = u.2 := by
      rw [hfs0 u hu]
      exact haq _ hu.1
    refine ⟨h0, ?_, fun hs' ↦ ?_⟩
    · change φ (a u.2 • σ ((liftMap f (s (u, r))).1, (liftMap f (s (u, r))).2.1)) = _
      rw [hφG, hσχ, hsn u hu r hur.2]
    · refine Eq.trans ?_ h0
      have h1 : (w u).1 = 0 := by
        have h2 := congrArg Prod.fst (hwn u hu)
        rw [hs'] at h2
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
      have h2 (r : ℝ) : (liftMap f (s (u, r))).1 = 0 := by
        simp only [liftMap, s, h1, norm_zero, smul_zero]
      have hur0 : normSqMap (s (u, 0)) ∈ U := by
        rw [hs0 u hu]
        exact (hgf.normSqMap_liftMap hu.2).symm ▸ hgf.mapsTo _ hu.2 (normSqMap_nonneg _)
      have h3 : F (u.1 + r, F' (u.1, φ u.2)) = F (u.1 + 0, F' (u.1, φ u.2)) := by
        rw [show F' (u.1, φ u.2) = (0, (F' (u.1, φ u.2)).2) from Prod.ext hs' rfl]
        exact (h.const _ _).trans (h.const _ _).symm
      rw [← hsn u hu r hur.2, ← hsn u hu 0 hur0, h2, h2] at h3
      have h4 : (‖(0 : V)‖ ^ 2, (liftMap f (s (u, r))).2.1) =
          (‖(0 : V)‖ ^ 2, (liftMap f (s (u, 0))).2.1) := 
          χ.injOn (mem_halfSpace.2 (sq_nonneg _)) (mem_halfSpace.2 (sq_nonneg _)) h3
      change a u.2 • σ ((liftMap f (s (u, r))).1, (liftMap f (s (u, r))).2.1) = _
      rw [h2, h2, show (liftMap f (s (u, r))).2.1 = _ from congrArg Prod.snd h4]

variable [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [SecondCountableTopology M]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] [IB.Boundaryless] [IsManifold IB ∞ B]

/-- **Local lifts of a motion of a collar** to a special `G`-manifold. -/
theorem hasLocalLift (h : IsCollarMotion IB F F') (hM : IsSpecialManifold I G IM M m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) {t : ℝ} {p : M}
    (hp : (t, φ p) ∈ collarTrace F) : HasLocalLift F F' IM φ (t, p) := by
  rcases hM p with hx | hx
  · obtain ⟨W, hW, hxW, hWχ⟩ := hx.exists_normalForm hφ
    obtain ⟨χ, hχW, hχ0⟩ := exists_smoothParam_interior (hx.isInteriorPoint hφ) (hW.mem_nhds hxW)
    let _ := orthogonalDistribMulAction (1 : stabilizer G p →* Matrix.orthogonalGroup (Fin 0) ℝ)
    obtain ⟨σ, hσ, hσχ, hσx⟩ := hWχ χ hχW
    have h1 : p = (1 : G) • σ (0, 0) := by rw [one_smul, hσx 0 hχ0]
    rw [h1] at hp ⊢
    exact h.hasLocalLift_interior hφ.contMDiff hφ.map_smul hσ χ hσχ 1 (0, 0) hp
  · obtain ⟨n, ρ, hρ, hn, ht, W, hW, hxW, hWχ⟩ := hx.exists_normalForm hφ
    obtain ⟨χ, hχW, hχ0⟩ := exists_smoothParam_boundary (hx.isBoundaryPoint hφ) (hW.mem_nhds hxW)
    let _ := orthogonalDistribMulAction ρ
    obtain ⟨σ, hσ, hσχ, hσx⟩ := hWχ χ hχW
    have h1 : p = (1 : G) • σ (0, 0) := by rw [one_smul, hσx 0 hχ0]
    rw [h1] at hp ⊢
    exact h.hasLocalLift_boundary hφ.map_smul hσ χ hσχ 1 (0, 0) hp

end IsCollarMotion

end TopComb
