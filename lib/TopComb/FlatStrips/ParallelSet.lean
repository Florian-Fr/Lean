module

public import TopComb.FlatStrips.Strip

/-!
# The union of the lines parallel to a given line

Let `X` be a CAT(0) space and `γ` a line in `X`. The **parallel set** `parallelSet γ` is the union
of the lines `l` such that the distance of `γ t` and `l t` is bounded.

* `isGeodConvex_parallelSet`: the parallel set is convex.
* `isClosed_parallelSet`: it is closed if `X` is complete.
* `parallelSetSplitting`: it is isometric to `ℝ × Z` with the Euclidean product metric, where
  `Z = CrossSection γ` is the set of the points of the parallel set whose nearest point on `γ` is
  `γ 0`; `Z` is again a CAT(0) space (`isCATZeroSpace_crossSection`), complete if `X` is complete.
* `nonempty_isometryEquiv_of_union`: the same for a union of some of these lines.
* `exists_isometryEquiv_prod_of_parallelSet_eq_univ`: if every point of `X` is on a line parallel to
  `γ`, then `X` is isometric to `ℝ × Z`.

This is the product decomposition, Theorem 9.2.31 in D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry* (2001), and Theorem II.2.14 in M. Bridson, A. Haefliger, *Metric Spaces of
Non-Positive Curvature* (1999).
-/

@[expose] public section

open Set TauCeti Filter TopComb.LengthSpaces TopComb.SplittingTheorem
open scoped Topology

universe u

namespace TopComb.FlatStrips

variable {X : Type*} [MetricSpace X] {γ l l' : ℝ → X}

/-- The union of the lines `l` for which the distance of `γ t` and `l t` is bounded. -/
def parallelSet (γ : ℝ → X) : Set X :=
  {p | ∃ l : ℝ → X, Isometry l ∧ (∃ C, ∀ t, dist (γ t) (l t) ≤ C) ∧ p ∈ range l}

/-- The line `l` is parallel to `γ` and parametrized such that `γ t` is the point of `γ` nearest to
`l t`. -/
structure IsAlignedWith (l γ : ℝ → X) : Prop where
  /-- `l` is a line. -/
  isometry : Isometry l
  /-- The distances are those of two parallel lines in the Euclidean plane. -/
  dist_sq_base (s t : ℝ) : dist (γ s) (l t) ^ 2 = (s - t) ^ 2 + dist (γ 0) (l 0) ^ 2

theorem IsAlignedWith.refl (hγ : Isometry γ) : IsAlignedWith γ γ :=
  ⟨hγ, fun s t => by rw [hγ.dist_eq, Real.dist_eq, sq_abs, dist_self]; ring⟩

theorem IsAlignedWith.dist_apply (h : IsAlignedWith l γ) (t : ℝ) :
    dist (γ t) (l t) = dist (γ 0) (l 0) :=
  (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by rw [h.dist_sq_base]; ring)

theorem IsAlignedWith.footParam_apply (h : IsAlignedWith l γ) (t : ℝ) : footParam γ (l t) = t :=
  footParam_eq (c := dist (γ 0) (l 0) ^ 2) fun s => by rw [dist_comm, h.dist_sq_base]

theorem IsAlignedWith.apply_mem (h : IsAlignedWith l γ) (t : ℝ) : l t ∈ parallelSet γ :=
  ⟨l, h.isometry, ⟨_, fun t => (h.dist_apply t).le⟩, t, rfl⟩

variable [IsCATZeroSpace X]

/-- Every point of the parallel set is on an aligned line. -/
theorem exists_isAlignedWith (hγ : Isometry γ) {p : X} (hp : p ∈ parallelSet γ) :
    ∃ l, IsAlignedWith l γ ∧ l (footParam γ p) = p := by
  obtain ⟨l, hl, hb, t, rfl⟩ := hp
  obtain ⟨a, c, -, h⟩ := exists_dist_sq_eq_of_bounded hγ hl hb
  have h1 : footParam γ (l t) = t + a := footParam_eq (c := c) fun s => by rw [dist_comm, h]
  refine ⟨fun t => l (t + -a), ⟨hl.comp (IsometryEquiv.addRight (-a)).isometry, fun s t => ?_⟩, ?_⟩
  · rw [h, h]
    ring
  · exact congrArg l (by rw [h1, add_neg_cancel_right])

/-- **The distances between points of two lines parallel to `γ`** are those of two parallel lines in
the Euclidean plane, without a shift of the parameters. -/
theorem IsAlignedWith.dist_sq (hl : IsAlignedWith l γ) (hl' : IsAlignedWith l' γ) (s t : ℝ) :
    dist (l s) (l' t) ^ 2 = (s - t) ^ 2 + dist (l 0) (l' 0) ^ 2 := by
  obtain ⟨a, c, hc, h⟩ := exists_dist_sq_eq_of_bounded hl.isometry hl'.isometry
    ⟨dist (γ 0) (l 0) + dist (γ 0) (l' 0), fun t => by
      rw [← hl.dist_apply t, ← hl'.dist_apply t]
      exact dist_triangle_left _ _ _⟩
  -- A path through `γ 0` shows that there is no shift.
  have key {ε : ℝ} (hε : 0 < ε) : |a| ≤ 2 * ε := by
    obtain ⟨T, hT⟩ := exists_le_add_of_sq_le (dist (γ 0) (l 0) ^ 2) hε
    obtain ⟨T', hT'⟩ := exists_le_add_of_sq_le (dist (γ 0) (l' 0) ^ 2) hε
    set r := max T T'
    have h1 (δ : ℝ) (hδ : δ ^ 2 = 1) : |δ * r - (-(δ * r) + a)| ≤ (r + ε) + (r + ε) := by
      have e1 := hT r (le_max_left _ _) (dist (γ 0) (l (δ * r))) (by
        rw [hl.dist_sq_base]
        linear_combination r ^ 2 * hδ)
      have e2 := hT' r (le_max_right _ _) (dist (γ 0) (l' (-(δ * r)))) (by
        rw [hl'.dist_sq_base]
        linear_combination r ^ 2 * hδ)
      refine (abs_le_of_sq_le_sq ?_ dist_nonneg).trans
        ((dist_triangle_left (l (δ * r)) (l' (-(δ * r))) (γ 0)).trans (add_le_add e1 e2))
      rw [h]
      linarith
    have h2 := (le_abs_self _).trans (h1 1 (by norm_num))
    have h3 := (neg_le_abs _).trans (h1 (-1) (by norm_num))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have ha : a = 0 := abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => by
    linarith [key (half_pos hε)])
  rw [h, h, ha]
  ring

theorem IsAlignedWith.dist_apply_le (hl : IsAlignedWith l γ) (hl' : IsAlignedWith l' γ)
    (r s t : ℝ) :
    dist (l r) (l' r) ≤ dist (l s) (l' t) := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  rw [hl.dist_sq hl', hl.dist_sq hl' s t]
  linarith [sq_nonneg (s - t)]

/-- Two aligned lines with a common point are equal. -/
theorem IsAlignedWith.eq_of_apply_eq (hl : IsAlignedWith l γ) (hl' : IsAlignedWith l' γ) {s t : ℝ}
    (h : l s = l' t) : l = l' := funext fun r =>
  dist_le_zero.1 ((hl.dist_apply_le hl' r s t).trans_eq (by rw [h, dist_self]))

/-! ### Convexity and closedness -/

/-- **The union of the lines parallel to a line in a CAT(0) space is convex.** -/
theorem isGeodConvex_parallelSet (hγ : Isometry γ) : IsGeodConvex (parallelSet γ) := by
  intro p hp q hq m hm
  obtain ⟨l, hl, hlp⟩ := exists_isAlignedWith hγ hp
  obtain ⟨l', hl', hlq⟩ := exists_isAlignedWith hγ hq
  have hw : 0 ≤ dist (l 0) (l' 0) := dist_nonneg
  obtain ⟨Φ, hΦ, hconv, h0, h1⟩ := exists_flatStrip_of_dist_sq hw hl.isometry hl'.isometry
    (hl.dist_sq hl')
  obtain ⟨z, rfl⟩ := hconv ⟨_, (h0 _).trans hlp⟩ ⟨_, (h1 _).trans hlq⟩ hm
  refine ⟨fun t => Φ (WithLp.toLp 2 (t, z.snd)), hΦ.comp (isometry_toLp_mk_right z.snd),
    ⟨dist (γ 0) (l 0) + dist (⟨0, left_mem_Icc.2 hw⟩ : Icc 0 (dist (l 0) (l' 0))) z.snd,
      fun t => ?_⟩, z.fst, rfl⟩
  refine (dist_triangle _ (l t) _).trans (add_le_add (hl.dist_apply t).le ?_)
  rw [← h0 t, hΦ.dist_eq]
  exact ((isometry_toLp_mk_left (Y := Icc 0 (dist (l 0) (l' 0))) t).dist_eq
    ⟨0, left_mem_Icc.2 hw⟩ z.snd).le

/-- The parallel set of a line in a complete CAT(0) space is closed. -/
theorem isClosed_parallelSet [CompleteSpace X] (hγ : Isometry γ) : IsClosed (parallelSet γ) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨q, hq, hqp⟩ := mem_closure_iff_seq_limit.1 hp
  choose l hl hlq using fun n => exists_isAlignedWith hγ (hq n)
  have hd (n m : ℕ) (t : ℝ) : dist (l n t) (l m t) ≤ dist (q n) (q m) := by
    have := (hl n).dist_apply_le (hl m) t (footParam γ (q n)) (footParam γ (q m))
    rwa [hlq, hlq] at this
  have hcau (t : ℝ) : CauchySeq fun n => l n t := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hqp.cauchySeq ε hε
    exact ⟨N, fun n hn m hm => (hd n m t).trans_lt (hN n hn m hm)⟩
  choose L hL using fun t => cauchySeq_tendsto_of_complete (hcau t)
  refine ⟨L, Isometry.of_dist_eq fun s t => ?_, ⟨dist (γ 0) (L 0), fun t => ?_⟩, footParam γ p, ?_⟩
  · refine tendsto_nhds_unique ((hL s).dist (hL t)) (tendsto_const_nhds.congr fun n => ?_)
    exact ((hl n).isometry.dist_eq s t).symm
  · refine (tendsto_nhds_unique (tendsto_const_nhds.dist (hL t))
      ((tendsto_const_nhds.dist (hL 0)).congr fun n => ?_)).le
    exact ((hl n).dist_apply t).symm
  · refine tendsto_nhds_unique (hL _) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
      (g := fun n => dist (footParam γ p) (footParam γ (q n)) + dist (q n) p)
      (fun _ => dist_nonneg) (fun n => ?_) ?_))
    · refine (dist_triangle _ (q n) p).trans (add_le_add (le_of_eq ?_) le_rfl)
      conv_lhs => rw [← hlq n]
      rw [(hl n).isometry.dist_eq]
    · have h1 := (tendsto_const_nhds (x := footParam γ p)).dist
        (((continuous_footParam γ).tendsto p).comp hqp)
      rw [dist_self] at h1
      simpa using h1.add (tendsto_iff_dist_tendsto_zero.1 hqp)

/-! ### The product decomposition -/

/-- The points of the parallel set of `γ` whose nearest point on `γ` is `γ 0`. -/
def CrossSection (γ : ℝ → X) : Type _ := {x : X // x ∈ parallelSet γ ∧ footParam γ x = 0}

instance : MetricSpace (CrossSection γ) :=
  inferInstanceAs (MetricSpace {x : X // x ∈ parallelSet γ ∧ footParam γ x = 0})

/-- The aligned line through a point of the parallel set. -/
noncomputable def alignedLine (hγ : Isometry γ) (p : parallelSet γ) : ℝ → X :=
  (exists_isAlignedWith hγ p.2).choose

theorem isAlignedWith_alignedLine (hγ : Isometry γ) (p : parallelSet γ) :
    IsAlignedWith (alignedLine hγ p) γ := (exists_isAlignedWith hγ p.2).choose_spec.1

@[simp]
theorem alignedLine_footParam (hγ : Isometry γ) (p : parallelSet γ) :
    alignedLine hγ p (footParam γ p.1) = p.1 := (exists_isAlignedWith hγ p.2).choose_spec.2

theorem IsAlignedWith.eq_alignedLine (hγ : Isometry γ) (hl : IsAlignedWith l γ) {p : parallelSet γ}
    {t : ℝ} (h : l t = p) : alignedLine hγ p = l :=
  (isAlignedWith_alignedLine hγ _).eq_of_apply_eq hl ((alignedLine_footParam hγ p).trans h.symm)

private theorem alignedLine_zero (hγ : Isometry γ) (y : CrossSection γ) :
    alignedLine hγ ⟨y.1, y.2.1⟩ 0 = y.1 :=
  (congrArg (alignedLine hγ ⟨y.1, y.2.1⟩) y.2.2.symm).trans (alignedLine_footParam hγ ⟨y.1, y.2.1⟩)

/-- **The product decomposition** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Theorem 9.2.31): the union of the lines parallel to a line `γ` in a CAT(0) space is isometric
to the product `ℝ × CrossSection γ` with the Euclidean product metric. The isometry takes `(t, y)`
to the point with parameter `t` on the line through `y` parallel to `γ`. -/
noncomputable def parallelSetSplitting (hγ : Isometry γ) :
    WithLp 2 (ℝ × CrossSection γ) ≃ᵢ parallelSet γ where
  toFun x := ⟨alignedLine hγ ⟨x.snd.1, x.snd.2.1⟩ x.fst,
    (isAlignedWith_alignedLine hγ _).apply_mem _⟩
  invFun p := WithLp.toLp 2 (footParam γ p.1, ⟨alignedLine hγ p 0,
    (isAlignedWith_alignedLine hγ p).apply_mem 0,
    (isAlignedWith_alignedLine hγ p).footParam_apply 0⟩)
  left_inv x := by
    have hl := isAlignedWith_alignedLine hγ ⟨x.snd.1, x.snd.2.1⟩
    refine WithLp.ofLp_injective 2 (Prod.ext (hl.footParam_apply _) (Subtype.ext ?_))
    exact (congrFun (hl.eq_alignedLine hγ (t := x.fst) rfl) 0).trans (alignedLine_zero hγ x.snd)
  right_inv p := Subtype.ext ((congrFun ((isAlignedWith_alignedLine hγ p).eq_alignedLine hγ
    (t := 0) rfl) _).trans (alignedLine_footParam hγ p))
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [Subtype.dist_eq, (isAlignedWith_alignedLine hγ _).dist_sq (isAlignedWith_alignedLine hγ _),
      prod_dist_sq, alignedLine_zero, alignedLine_zero, Real.dist_eq, sq_abs]
    rfl

/-- The point `γ 0` of the cross section. -/
def CrossSection.base (hγ : Isometry γ) : CrossSection γ :=
  ⟨γ 0, (IsAlignedWith.refl hγ).apply_mem 0, SplittingTheorem.footParam_apply hγ 0⟩

/-- The line `γ` corresponds to the line `ℝ × {γ 0}`. -/
theorem parallelSetSplitting_base (hγ : Isometry γ) (t : ℝ) :
    (parallelSetSplitting hγ (WithLp.toLp 2 (t, CrossSection.base hγ))).1 = γ t :=
  congrFun ((IsAlignedWith.refl hγ).eq_alignedLine hγ (t := 0) rfl) t

/-- The parallel set of a line in a CAT(0) space is a CAT(0) space. -/
theorem isCATZeroSpace_parallelSet (hγ : Isometry γ) : IsCATZeroSpace (parallelSet γ) :=
  have := isGeodesicSpace_of_isGeodConvex (isGeodConvex_parallelSet hγ)
  .of_isometry isometry_subtype_coe

/-- The cross section of the parallel set of a line in a CAT(0) space is a CAT(0) space. -/
theorem isCATZeroSpace_crossSection (hγ : Isometry γ) : IsCATZeroSpace (CrossSection γ) := by
  have := isCATZeroSpace_parallelSet hγ
  have := IsGeodesicSpace.of_isometryEquiv (parallelSetSplitting hγ).symm
  have : IsGeodesicSpace (CrossSection γ) := isGeodesicSpace_of_prod (A := ℝ)
  exact .of_isometry ((parallelSetSplitting hγ).isometry.comp (isometry_toLp_mk_left 0))

/-- The cross section is complete if the space is complete. -/
theorem completeSpace_crossSection [CompleteSpace X] (hγ : Isometry γ) :
    CompleteSpace (CrossSection γ) :=
  ((isClosed_parallelSet hγ).inter
    (isClosed_eq (continuous_footParam γ) continuous_const)).completeSpace_coe

/-- **The product decomposition of a union of parallel lines** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Theorem 9.2.31): let `S` be a union of lines parallel to the line
`γ` in a CAT(0) space, not necessarily of all of them. Then `S` is isometric to `ℝ × Z` for a metric
space `Z`, where `Z` can be chosen as the set of the points of `S` whose nearest point on `γ` is `γ
0`. -/
theorem nonempty_isometryEquiv_of_union (hγ : Isometry γ) {S : Set X}
    (hS : ∀ p ∈ S, ∃ l : ℝ → X, Isometry l ∧ (∃ C, ∀ t, dist (γ t) (l t) ≤ C) ∧ p ∈ range l ∧
      range l ⊆ S) :
    Nonempty (S ≃ᵢ WithLp 2 (ℝ × {x : X // x ∈ S ∧ footParam γ x = 0})) := by
  have hSγ {p : X} (hp : p ∈ S) : p ∈ parallelSet γ := by
    obtain ⟨l, hl, hb, hpl, -⟩ := hS p hp
    exact ⟨l, hl, hb, hpl⟩
  -- The aligned line through a point of `S` is contained in `S`.
  have hmem (p : X) (hp : p ∈ S) (t : ℝ) : alignedLine hγ ⟨p, hSγ hp⟩ t ∈ S := by
    obtain ⟨l, hl, hb, ⟨r, hr⟩, hlS⟩ := hS p hp
    obtain ⟨a, c, -, h⟩ := exists_dist_sq_eq_of_bounded hγ hl hb
    have h1 : IsAlignedWith (fun t => l (t + -a)) γ :=
      ⟨hl.comp (IsometryEquiv.addRight (-a)).isometry, fun s t => by rw [h, h]; ring⟩
    rw [h1.eq_alignedLine hγ (p := ⟨p, hSγ hp⟩) (t := r + a)
      ((congrArg l (add_neg_cancel_right r a)).trans hr)]
    exact hlS ⟨_, rfl⟩
  let f (x : WithLp 2 (ℝ × {x : X // x ∈ S ∧ footParam γ x = 0})) : S :=
    ⟨alignedLine hγ ⟨x.snd.1, hSγ x.snd.2.1⟩ x.fst, hmem _ x.snd.2.1 _⟩
  have hf : Isometry f := Isometry.of_dist_eq fun x y =>
    (parallelSetSplitting hγ).isometry.dist_eq
      (WithLp.toLp 2 (x.fst, ⟨x.snd.1, hSγ x.snd.2.1, x.snd.2.2⟩))
      (WithLp.toLp 2 (y.fst, ⟨y.snd.1, hSγ y.snd.2.1, y.snd.2.2⟩))
  refine ⟨(IsometryEquiv.mk (Equiv.ofBijective f ⟨hf.injective, fun p => ?_⟩) hf).symm⟩
  refine ⟨WithLp.toLp 2 (footParam γ p.1, ⟨alignedLine hγ ⟨p.1, hSγ p.2⟩ 0, hmem _ p.2 0,
    (isAlignedWith_alignedLine hγ _).footParam_apply 0⟩), Subtype.ext ?_⟩
  exact (congrArg Subtype.val ((parallelSetSplitting hγ).apply_symm_apply ⟨p.1, hSγ p.2⟩) :)

/-- **The splitting theorem for CAT(0) spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 9.2.31, second part): if every point of a complete CAT(0) space `X`
is on a line parallel to the line `γ`, then `X` is isometric to the product `ℝ × Z` with the
Euclidean product metric, where `Z` is a complete CAT(0) space, such that `γ` corresponds to a line
`ℝ × {z}`. -/
theorem exists_isometryEquiv_prod_of_parallelSet_eq_univ {X : Type u} [MetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] {γ : ℝ → X} (hγ : Isometry γ) (h : parallelSet γ = univ) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : IsCATZeroSpace Z)
      (e : X ≃ᵢ WithLp 2 (ℝ × Z)) (z : Z), ∀ t, e (γ t) = WithLp.toLp 2 (t, z) := by
  let e : X ≃ᵢ parallelSet γ :=
    { toFun := fun x => ⟨x, h ▸ mem_univ x⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := fun _ _ => rfl }
  refine ⟨CrossSection γ, inferInstance, completeSpace_crossSection hγ,
    isCATZeroSpace_crossSection hγ,
    e.trans (parallelSetSplitting hγ).symm, CrossSection.base hγ, fun t => ?_⟩
  change (parallelSetSplitting hγ).symm (e (γ t)) = _
  rw [IsometryEquiv.symm_apply_eq]
  exact Subtype.ext (parallelSetSplitting_base hγ t).symm

end TopComb.FlatStrips
