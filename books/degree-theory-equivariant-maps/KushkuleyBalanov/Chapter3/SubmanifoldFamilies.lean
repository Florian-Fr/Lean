module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Chapter 3, Remark 3.4. Finite families of submanifolds

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 60. For a
smooth action of a finite group on a compact manifold with the union `M'` of the nonprincipal
orbits, Lemma 3.6 gives a function `f ≥ 0` with the zero set `M'` and without critical points in
`f⁻¹((0, c])`, and Lemma A gives a closed neighbourhood `U` of `M'` such that `U \ M'` is foliated
by curves from `∂U` to `M'`; see `lemma_3_6` and `lemma_A`. Remark 3.4 mentions a form of Lemma A
without group action, for the union of a finite family of submanifolds. This module shows that such
a form needs a condition on the intersections of the submanifolds; the fixed sets of the subgroups
of a finite group have clean intersections.

* `remark_3_4_example`: there are two smoothly embedded circles in the torus such that for their
  union `N` neither the function of Lemma 3.6 nor the foliation of Lemma A exists. The first circle
  is `S¹ × 1`, and the second one is the graph of a function which is equal to `1` exactly at the
  points `e^{i / (n + 1)}` and `1`.

The two circles bound discs which are arbitrarily close to the point `(1, 1)`. A function as above
has a maximum in each of these discs, with values tending to zero. A curve in the complement of `N`
from a point of such a disc does not leave the disc. See `exists_isLocalMax_of_components` and
`false_of_components`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff

namespace KushkuleyBalanov.SubmanifoldFamilies

/-! ### Small components of the complement of a closed set -/

section Components

variable {X : Type*} [TopologicalSpace X] {N : Set X} {p : X} {K L : ℕ → Set X}

/-- Let the complement of `N` contain nonempty open sets `L n` which together with points of `N`
form compact sets `K n`, and let the sets `K n` converge to the point `p` of `N`. A continuous
function `f ≥ 0` with zero set `N` has local maxima with arbitrarily small positive values. -/
theorem exists_isLocalMax_of_components (hp : p ∈ N) (hK : ∀ n, IsCompact (K n))
    (hL : ∀ n, IsOpen (L n)) (hne : ∀ n, (L n).Nonempty) (hLK : ∀ n, L n = K n \ N)
    (hlim : ∀ W ∈ 𝓝 p, ∃ n, K n ⊆ W) {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (hz : ∀ x, f x = 0 ↔ x ∈ N) {c : ℝ} (hc : 0 < c) :
    ∃ x, 0 < f x ∧ f x < c ∧ IsLocalMax f x := by
  obtain ⟨n, hn⟩ := hlim {x | f x < c} ((isOpen_lt hf continuous_const).mem_nhds
    (((hz p).mpr hp).trans_lt hc))
  obtain ⟨y, hy⟩ := hne n
  have hy' : y ∈ K n \ N := hLK n ▸ hy
  obtain ⟨x, hx, hmax⟩ := (hK n).exists_isMaxOn ⟨y, hy'.1⟩ hf.continuousOn
  have hpos : 0 < f x :=
    ((h0 y).lt_of_ne' fun h => hy'.2 ((hz y).mp h)).trans_le (hmax hy'.1)
  have hxL : x ∈ L n := hLK n ▸ ⟨hx, fun h => hpos.ne' ((hz x).mpr h)⟩
  refine ⟨x, hpos, hn hx, ?_⟩
  filter_upwards [(hL n).mem_nhds hxL] with z hz'
  exact hmax (hLK n ▸ hz' : z ∈ K n \ N).1

/-- In the situation of `exists_isLocalMax_of_components` there is no neighbourhood `U` of `N` such
that each point of `U \ N` lies on a curve in `U \ N` which starts in the frontier of `U`. -/
theorem false_of_components (hp : p ∈ N) (hK : ∀ n, IsClosed (K n))
    (hL : ∀ n, IsOpen (L n)) (hne : ∀ n, (L n).Nonempty) (hLK : ∀ n, L n = K n \ N)
    (hlim : ∀ W ∈ 𝓝 p, ∃ n, K n ⊆ W) {U : Set X} (hU : N ⊆ interior U) {γ : X → ℝ → X}
    (hγ : ∀ x ∈ frontier U, ContinuousOn (γ x) (Ioc 0 1)) (h1 : ∀ x ∈ frontier U, γ x 1 = x)
    (hs : SurjOn (fun q : X × ℝ => γ q.1 q.2) (frontier U ×ˢ Ioc 0 1) (U \ N))
    (hm : MapsTo (fun q : X × ℝ => γ q.1 q.2) (frontier U ×ˢ Ioc 0 1) (U \ N)) : False := by
  obtain ⟨n, hn⟩ := hlim (interior U) (isOpen_interior.mem_nhds (hU hp))
  obtain ⟨y, hy⟩ := hne n
  have hy' : y ∈ K n \ N := hLK n ▸ hy
  obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hs ⟨interior_subset (hn hy'.1), hy'.2⟩
  -- the curve does not leave the component
  have hc : IsPreconnected (γ x '' Icc t 1) := isPreconnected_Icc.image _
    ((hγ x hx).mono fun s hs => ⟨ht.1.trans_le hs.1, hs.2⟩)
  have hsub : γ x '' Icc t 1 ⊆ L n := by
    refine hc.subset_left_of_subset_union (hL n) ((hK n).isOpen_compl) ?_ ?_ ?_
    · exact disjoint_left.mpr fun z hz h => h (hLK n ▸ hz : z ∈ K n \ N).1
    · rintro _ ⟨s, hs', rfl⟩
      by_cases h : γ x s ∈ K n
      · exact Or.inl (hLK n ▸ ⟨h, (hm (x := (x, s)) ⟨hx, ht.1.trans_le hs'.1, hs'.2⟩).2⟩)
      · exact Or.inr h
    · exact ⟨_, ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩, hy⟩
  have hx1 : x ∈ L n := by
    have h := hsub ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩
    rwa [h1 x hx] at h
  exact hx.2 (hn (hLK n ▸ hx1 : x ∈ K n \ N).1)

end Components

/-- The differential of a function vanishes at a local maximum. -/
theorem mfderiv_eq_zero_of_isLocalMax {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℝ} {x : M} (h : IsLocalMax f x) : mfderiv I 𝓘(ℝ) f x = 0 := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ) f x
  · have hc : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
      have := (continuousAt_extChartAt_symm (I := I) x).tendsto
      rwa [extChartAt_to_inv] at this
    have hl : IsLocalMax (writtenInExtChartAt I 𝓘(ℝ) x f) (extChartAt I x x) := by
      filter_upwards [hc.eventually h] with z hz
      simpa [writtenInExtChartAt, extChartAt_to_inv] using hz
    rw [hf.mfderiv, I.range_eq_univ, fderivWithin_univ]
    exact hl.fderiv_eq_zero
  · exact mfderiv_zero_of_not_mdifferentiableAt hf

/-! ### Two circles in the torus -/

/-- The parameters `0` and `1 / (n + 1)` of the common points. -/
def params : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))

/-- The common points of the two circles, in the first circle. -/
def points : Set Circle := Circle.exp '' params

theorem isClosed_points : IsClosed points :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range.image
    Circle.exp.continuous).isClosed

theorem params_subset : params ⊆ Icc 0 1 := by
  rintro _ (rfl | ⟨n, rfl⟩)
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨by positivity, by rw [div_le_one (by positivity)]; simp⟩

theorem injOn_exp : InjOn Circle.exp (Icc 0 1) :=
  Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three])

/-- The points between two consecutive common points. -/
theorem exp_notMem_points {n : ℕ} {θ : ℝ} (hθ : θ ∈ Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    Circle.exp θ ∉ points := by
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
  rintro ⟨s, hs, h⟩
  obtain rfl := injOn_exp (params_subset hs) ⟨(h2.trans hθ.1).le, hθ.2.le.trans h1⟩ h
  rcases hs with rfl | ⟨m, rfl⟩
  · exact lt_asymm h2 hθ.1
  · have h3 := (one_div_lt_one_div (by positivity) (by positivity)).mp hθ.1
    have h4 := (one_div_lt_one_div (by positivity) (by positivity)).mp hθ.2
    have h5 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < n + 1)
    have h6 : n < m := by exact_mod_cast (by linarith : (n : ℝ) < m)
    omega

/-- A smooth function on the circle with values in `[0, 1]` which vanishes at the common points. -/
theorem exists_height : ∃ h : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ h ∧ (∀ z, h z ∈ Icc (0 : ℝ) 1) ∧
    ∀ z, h z = 0 ↔ z ∈ points := by
  obtain ⟨h, h₁, h₂, h₃, -⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (𝓡 1)
    (n := (⊤ : ℕ∞)) isClosed_points isClosed_empty (disjoint_empty _)
  exact ⟨h, h₁, fun z => h₂ ⟨z, rfl⟩, fun z => (h₃ z).symm⟩

/-- The graph of a smooth function between circles is a smoothly embedded circle in the torus. -/
theorem isSmoothEmbedding_graph {g : Circle → Circle} (hg : ContMDiff (𝓡 1) (𝓡 1) ∞ g) :
    IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ fun z => (z, g z) := by
  have hc : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ fun z => (z, g z) := contMDiff_id.prodMk hg
  exact ⟨hc.isImmersion_of_leftInverse (by simp) (g := Prod.fst)
      (fun _ => contMDiff_fst.mdifferentiableAt (n := ∞) (by simp)) fun _ => rfl,
    isEmbedding_graph hg.continuous⟩

section Torus

variable {h : Circle → ℝ}

/-- The disc between the two circles over the arc from `e^{i / (n + 2)}` to `e^{i / (n + 1)}`, with
its boundary. -/
def disc (h : Circle → ℝ) (n : ℕ) : Set (Circle × Circle) :=
  (fun q : ℝ × ℝ => (Circle.exp q.1, Circle.exp (q.2 * h (Circle.exp q.1)))) ''
    (Icc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) ×ˢ Icc 0 1)

/-- The interior of the disc. -/
def openDisc (h : Circle → ℝ) (n : ℕ) : Set (Circle × Circle) :=
  Prod.map Circle.exp Circle.exp '' {q : ℝ × ℝ | q.1 ∈ Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) ∧
    q.2 ∈ Ioo 0 (h (Circle.exp q.1))}

/-- The union of the two circles. -/
def circles (h : Circle → ℝ) : Set (Circle × Circle) :=
  range (fun z : Circle => (z, (1 : Circle))) ∪ range fun z => (z, Circle.exp (h z))

theorem isCompact_disc (hh : Continuous h) (n : ℕ) : IsCompact (disc h n) :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

theorem isOpen_openDisc (hh : Continuous h) (n : ℕ) : IsOpen (openDisc h n) := by
  refine (isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap) _ ?_
  exact (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop)))

theorem openDisc_eq (h01 : ∀ z, h z ∈ Icc (0 : ℝ) 1) (hz : ∀ z, h z = 0 ↔ z ∈ points) (n : ℕ) :
    openDisc h n = disc h n \ circles h := by
  ext ⟨z, w⟩
  constructor
  · rintro ⟨⟨θ, s⟩, ⟨hθ, hs⟩, hq⟩
    obtain ⟨rfl, rfl⟩ : Circle.exp θ = z ∧ Circle.exp s = w := Prod.mk.inj hq
    have hp : 0 < h (Circle.exp θ) := hs.1.trans hs.2
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans (h01 _).2⟩
    refine ⟨⟨(θ, s / h (Circle.exp θ)), ⟨Ioo_subset_Icc_self hθ, div_nonneg hs.1.le hp.le,
      (div_le_one hp).mpr hs.2.le⟩, ?_⟩, ?_⟩
    · change (Circle.exp θ, Circle.exp (s / h (Circle.exp θ) * h (Circle.exp θ))) = _
      rw [div_mul_cancel₀ _ hp.ne']
    · rintro (⟨z', h'⟩ | ⟨z', h'⟩)
      · have h₂ : (1 : Circle) = Circle.exp s := congrArg Prod.snd h'
        rw [← Circle.exp_zero] at h₂
        exact hs.1.ne (injOn_exp ⟨le_rfl, zero_le_one⟩ hs1 h₂)
      · obtain ⟨rfl, h₂⟩ := Prod.mk.inj h'
        exact hs.2.ne' (injOn_exp (h01 _) hs1 h₂)
  · rintro ⟨⟨⟨θ, t⟩, ⟨hθ, ht⟩, hq⟩, hN⟩
    obtain ⟨rfl, rfl⟩ : Circle.exp θ = z ∧ Circle.exp (t * h (Circle.exp θ)) = w := Prod.mk.inj hq
    have hpos : 0 < h (Circle.exp θ) := (h01 _).1.lt_of_ne' fun h0 =>
      hN (Or.inl ⟨Circle.exp θ, by simp [h0]⟩)
    have ht0 : 0 < t := ht.1.lt_of_ne' fun h0 =>
      hN (Or.inl ⟨Circle.exp θ, by simp [show t = 0 from h0]⟩)
    have ht1 : t < 1 := ht.2.lt_of_ne fun h1 =>
      hN (Or.inr ⟨Circle.exp θ, by simp [show t = 1 from h1]⟩)
    have hne : Circle.exp θ ∉ points := fun h' => hpos.ne' ((hz _).mpr h')
    refine ⟨(θ, t * h (Circle.exp θ)), ⟨⟨hθ.1.lt_of_ne ?_, hθ.2.lt_of_ne ?_⟩, mul_pos ht0 hpos,
      mul_lt_of_lt_one_left hpos ht1⟩, rfl⟩
    · rintro rfl
      exact hne ⟨_, Or.inr ⟨n + 1, by push_cast; ring⟩, rfl⟩
    · rintro rfl
      exact hne ⟨_, Or.inr ⟨n, rfl⟩, rfl⟩

theorem openDisc_nonempty (h01 : ∀ z, h z ∈ Icc (0 : ℝ) 1) (hz : ∀ z, h z = 0 ↔ z ∈ points)
    (n : ℕ) : (openDisc h n).Nonempty := by
  obtain ⟨θ, hθ⟩ : (Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))).Nonempty :=
    nonempty_Ioo.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hpos : 0 < h (Circle.exp θ) :=
    (h01 _).1.lt_of_ne' fun h0 => exp_notMem_points hθ ((hz _).mp h0)
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr hpos
  exact ⟨_, (θ, s), ⟨hθ, hs⟩, rfl⟩

theorem disc_subset (hh : Continuous h) (h1 : h 1 = 0) {W : Set (Circle × Circle)}
    (hW : W ∈ 𝓝 ((1, 1) : Circle × Circle)) : ∃ n, disc h n ⊆ W := by
  let F : ℝ × ℝ → Circle × Circle :=
    fun q => (Circle.exp q.1, Circle.exp (q.2 * h (Circle.exp q.1)))
  have hF : Continuous F := by fun_prop
  -- the inverse image contains a neighbourhood of `0 × [0, 1]`
  have hsub : ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ F ⁻¹' interior W := by
    rintro ⟨θ, t⟩ ⟨rfl, -⟩
    change (Circle.exp 0, Circle.exp (t * h (Circle.exp 0))) ∈ interior W
    rw [Circle.exp_zero, h1, mul_zero, Circle.exp_zero]
    exact mem_interior_iff_mem_nhds.mpr hW
  obtain ⟨A, B, hA, -, h0, hB, hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_interior.preimage hF) hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA 0 (h0 rfl)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n, ?_⟩
  rintro _ ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩
  refine interior_subset (hAB (a := (θ, t)) ⟨hball ?_, hB ht⟩)
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (h2.le.trans hθ.1)]
  exact hθ.2.trans_lt hn

end Torus

/-- **An example for Remark 3.4** (p. 60). There are two smoothly embedded circles in the torus such
that for their union `N` the statements of Lemma 3.6 and of Lemma A do not hold.

1. Each continuous function `f ≥ 0` with zero set `N` has local maxima with arbitrarily small
   positive values. They are critical points, so that no number `c > 0` has the property (b) of
   Lemma 3.6, see `InvariantFoliation` and `lemma_3_6` for the statements on group actions.
2. There is no neighbourhood `U` of `N` with curves `γ(x, t)`, `x ∈ ∂U`, `0 < t ≤ 1`, in `U \ N`
   which begin with `γ(x, 1) = x` and pass through all points of `U \ N`.

So the form of these lemmas for finite families of submanifolds needs a condition on the
intersections. -/
theorem remark_3_4_example : ∃ i₁ i₂ : Circle → Circle × Circle,
    IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ i₁ ∧
    IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ i₂ ∧
    (∀ f : Circle × Circle → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∀ x, f x = 0 ↔ x ∈ range i₁ ∪ range i₂) → ∀ c > 0, ∃ x, 0 < f x ∧ f x < c ∧
        IsLocalMax f x ∧ mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ) f x = 0) ∧
    ¬ ∃ (U : Set (Circle × Circle)) (γ : Circle × Circle → ℝ → Circle × Circle),
      range i₁ ∪ range i₂ ⊆ interior U ∧
      (∀ x ∈ frontier U, ContinuousOn (γ x) (Ioc 0 1)) ∧ (∀ x ∈ frontier U, γ x 1 = x) ∧
      BijOn (fun q : (Circle × Circle) × ℝ => γ q.1 q.2) (frontier U ×ˢ Ioc 0 1)
        (U \ (range i₁ ∪ range i₂)) := by
  obtain ⟨h, hs, h01, hz⟩ := exists_height
  have hh := hs.continuous
  have h1 : h 1 = 0 := (hz 1).mpr ⟨0, Or.inl rfl, Circle.exp_zero⟩
  have hp : ((1, 1) : Circle × Circle) ∈ circles h := Or.inl ⟨1, rfl⟩
  refine ⟨fun z => (z, 1), fun z => (z, Circle.exp (h z)), isSmoothEmbedding_graph contMDiff_const,
    isSmoothEmbedding_graph (contMDiff_circleExp.comp hs), fun f hf h0 hN c hc => ?_, ?_⟩
  · obtain ⟨x, h₁, h₂, h₃⟩ := exists_isLocalMax_of_components hp (isCompact_disc hh)
      (isOpen_openDisc hh) (openDisc_nonempty h01 hz) (openDisc_eq h01 hz)
      (fun W hW => disc_subset hh h1 hW) hf h0 hN hc
    exact ⟨x, h₁, h₂, h₃, mfderiv_eq_zero_of_isLocalMax h₃⟩
  · rintro ⟨U, γ, hU, hγ, h₁, hb⟩
    exact false_of_components hp (fun n => (isCompact_disc hh n).isClosed)
      (isOpen_openDisc hh) (openDisc_nonempty h01 hz) (openDisc_eq h01 hz)
      (fun W hW => disc_subset hh h1 hW) hU hγ h₁ hb.surjOn hb.mapsTo

end KushkuleyBalanov.SubmanifoldFamilies
