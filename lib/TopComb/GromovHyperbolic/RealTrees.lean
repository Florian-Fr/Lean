module

public import TopComb.GromovHyperbolic.ThinTriangles
public import TopComb.GromovHyperbolic.TreeEmbedding
public import TopComb.LengthSpaces.Geodesics
public import Mathlib.Topology.UnitInterval

/-!
# Characterizations of real trees

In a `0`-hyperbolic metric space a point `p` between `x` and `y` separates `x` from `y`: every
connected set that contains `x` and `y` contains `p` (`mem_of_isPreconnected`). It follows that a
connected subset of a real tree contains the segments between its points. The embedding of a
`0`-hyperbolic space into a real tree then shows that every *connected* `0`-hyperbolic metric space
is a real tree (`isRealTree_iff_preconnectedSpace`), without completeness; in particular
`0`-hyperbolic length spaces are real trees (`isRealTree_of_isLengthSpace`).

A topological space is called a *topological tree* here if any two different points are the ends of
exactly one arc (`IsTopologicalTree`).

## Main results

* `IsRealTree.isTopologicalTree`: real trees are topological trees.
* `isRealTree_iff_isTopologicalTree`: a geodesic metric space is a real tree if and only if it is a
  topological tree.
-/

@[expose] public section

open Set Metric TauCeti Topology

namespace TopComb.GromovHyperbolic

section Separation

variable {X : Type*} [MetricSpace X] {x y p : X} {S A : Set X}

/-- **A point between `x` and `y` separates them** in a `0`-hyperbolic space: every connected set
that contains `x` and `y` contains `p`. -/
theorem mem_of_isPreconnected (h : IsGromovHyperbolicWith 0 X) (hS : IsPreconnected S)
    (hx : x ∈ S) (hy : y ∈ S) (hp : dist x p + dist p y = dist x y) : p ∈ S := by
  by_contra hpS
  -- The points on the side of `x`, and the other points different from `p`.
  have hU : IsOpen {u | 0 < gromovProduct p x u} :=
    isOpen_lt continuous_const (continuous_gromovProduct_right p x)
  have hV : IsOpen {u | u ≠ p ∧ gromovProduct p x u ≤ 0} := by
    refine Metric.isOpen_iff.2 fun u hu ↦ ⟨dist u p, dist_pos.2 hu.1, fun u' hu' ↦ ⟨?_, ?_⟩⟩
    · rintro rfl
      exact lt_irrefl _ ((dist_comm u u').trans_lt hu')
    · have h1 := h.le_gromovProduct p x u' u
      rw [sub_zero] at h1
      rcases min_le_iff.1 (h1.trans hu.2) with h2 | h2
      · exact h2
      · rw [gromovProduct_eq] at h2
        rw [mem_ball] at hu'
        linarith [dist_triangle p u' u, dist_comm u p]
  have hcover : S ⊆ {u | 0 < gromovProduct p x u} ∪ {u | u ≠ p ∧ gromovProduct p x u ≤ 0} := by
    intro u hu
    rcases lt_or_ge 0 (gromovProduct p x u) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨fun h ↦ hpS (h ▸ hu), h'⟩
  obtain ⟨u, -, hu1, hu2⟩ := hS _ _ hU hV hcover
    ⟨x, hx, by
      rw [mem_ofPred_eq, gromovProduct_self]
      exact dist_pos.2 fun h ↦ hpS (h ▸ hx)⟩
    ⟨y, hy, fun h ↦ hpS (h ▸ hy), by
      rw [gromovProduct_eq, dist_comm p x, hp, sub_self, zero_div]⟩
  exact hu2.2.not_gt hu1

/-- In a `0`-hyperbolic space a connected set contains the segments between its points. -/
theorem IsSegment.subset_of_isPreconnected (hA : IsSegment A x y) (h : IsGromovHyperbolicWith 0 X)
    (hS : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S) : A ⊆ S :=
  fun _ hp ↦ mem_of_isPreconnected h hS hx hy (hA.dist_add_dist hp)

/-- In a `0`-hyperbolic space there is at most one segment between two points. -/
theorem IsSegment.eq_of_isGromovHyperbolicWith_zero (hA : IsSegment A x y) (hS : IsSegment S x y)
    (h : IsGromovHyperbolicWith 0 X) : A = S :=
  Subset.antisymm (hA.subset_of_isPreconnected h hS.isPreconnected hS.left_mem hS.right_mem)
    (hS.subset_of_isPreconnected h hA.isPreconnected hA.left_mem hA.right_mem)

/-- The preimage of a segment under an isometric embedding whose image contains the segment. -/
theorem IsSegment.preimage {Y : Type*} [MetricSpace Y] {f : X → Y} (hf : Isometry f) {S : Set Y}
    (h : IsSegment S (f x) (f y)) (hS : S ⊆ range f) : IsSegment (f ⁻¹' S) x y := by
  rw [isSegment_iff] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun p hp q hq ↦ ?_, fun p hp ↦ ?_, h3, h4, fun r hr ↦ ?_⟩
  · simpa only [hf.dist_eq] using h1 _ hp _ hq
  · simpa only [hf.dist_eq] using h2 _ hp
  · obtain ⟨p, hp, hpr⟩ := h5 r (by rwa [hf.dist_eq])
    obtain ⟨p, rfl⟩ := hS hp
    exact ⟨p, hp, by rwa [hf.dist_eq] at hpr⟩

/-- **A connected `0`-hyperbolic metric space is geodesic.** -/
theorem isGeodesicSpace_of_preconnectedSpace [PreconnectedSpace X]
    (h : IsGromovHyperbolicWith 0 X) : IsGeodesicSpace X := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨T, _, f, hT, hf, -⟩ := exists_isometry_isRealTree h x
  have := hT.isGeodesicSpace
  obtain ⟨S, hS⟩ := exists_isSegment (f x) (f y)
  obtain ⟨γ, hγ, -⟩ := hS.preimage hf (hS.subset_of_isPreconnected hT.isGromovHyperbolicWith
    (isPreconnected_range hf.continuous) (mem_range_self x) (mem_range_self y))
  exact ⟨γ, hγ⟩

variable (X) in
/-- **A metric space is a real tree if and only if it is connected and `0`-hyperbolic.** -/
theorem isRealTree_iff_preconnectedSpace :
    IsRealTree X ↔ PreconnectedSpace X ∧ IsGromovHyperbolicWith 0 X := by
  refine ⟨fun h ↦ ⟨⟨?_⟩, h.2⟩, fun ⟨_, h⟩ ↦ ⟨isGeodesicSpace_of_preconnectedSpace h, h⟩⟩
  have := h.isGeodesicSpace
  refine isPreconnected_of_forall_pair fun x _ y _ ↦ ?_
  obtain ⟨S, hS⟩ := exists_isSegment x y
  exact ⟨S, subset_univ S, hS.left_mem, hS.right_mem, hS.isPreconnected⟩

/-- **A `0`-hyperbolic length space is a real tree.** The space need not be complete. -/
theorem isRealTree_of_isLengthSpace [IsLengthSpace X] (h : IsGromovHyperbolicWith 0 X) :
    IsRealTree X := by
  refine (isRealTree_iff_preconnectedSpace X).2 ⟨?_, h⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · infer_instance
  · have := IsLengthSpace.pathConnectedSpace (X := X)
    infer_instance

/-- A connected subset of a real tree is a real tree. -/
theorem IsRealTree.subtype (h : IsRealTree X) (hS : IsPreconnected S) : IsRealTree S :=
  (isRealTree_iff_preconnectedSpace S).2
    ⟨isPreconnected_iff_preconnectedSpace.1 hS, h.isGromovHyperbolicWith.subtype (· ∈ S)⟩

end Separation

/-! ### Topological trees -/

section TopologicalTree

/-- The set `A` is an **arc** with ends `x` and `y`: the image of an embedding of the unit interval
that sends `0` to `x` and `1` to `y`. -/
def IsArc {X : Type*} [TopologicalSpace X] (A : Set X) (x y : X) : Prop :=
  ∃ γ : unitInterval → X, IsEmbedding γ ∧ γ 0 = x ∧ γ 1 = y ∧ range γ = A

/-- A **topological tree**: any two different points are the ends of exactly one arc. -/
def IsTopologicalTree (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃! A : Set X, IsArc A x y

variable {X : Type*} [MetricSpace X] {x y z : X} {S T A : Set X}

/-- Two segments from `x` to `z` and from `z` to `y` that meet only in `z` form an arc. -/
theorem IsSegment.isArc_union (hS : IsSegment S x z) (hT : IsSegment T z y) (hST : S ∩ T = {z})
    (hxy : x ≠ y) : IsArc (S ∪ T) x y := by
  obtain ⟨γ, hγ, rfl⟩ := hS
  obtain ⟨σ, hσ, rfl⟩ := hT
  set d := dist x z
  set e := dist z y
  have hd : 0 ≤ d := dist_nonneg
  have he : 0 ≤ e := dist_nonneg
  have hde : 0 < d + e := (dist_pos.2 hxy).trans_le (dist_triangle x z y)
  -- Both segments are parametrized by arc length.
  set γ' : ℝ → X := fun t ↦ γ (t / d) with hγ'
  set σ' : ℝ → X := fun t ↦ σ ((t - d) / e) with hσ'
  have hI {s r : ℝ} (hs : s ∈ Icc 0 r) : s / r ∈ Icc (0 : ℝ) 1 := by
    rcases (hs.1.trans hs.2).eq_or_lt with h | h
    · rw [← h, div_zero]; exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg hs.1 h.le, (div_le_one h).2 hs.2⟩
  have h1 : LengthSpaces.IsShortestOn γ' (Icc 0 d) := hγ.isShortestOn
  have h2 : LengthSpaces.IsShortestOn σ' (Icc d (d + e)) := fun u hu v hv ↦ by
    have := hσ.isShortestOn (u - d) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (v - d)
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    simpa using this
  have hγ1 {t : ℝ} (ht : t ∈ Icc 0 d) : γ' t ∈ γ '' Icc 0 1 := ⟨_, hI ht, rfl⟩
  have hσ1 {t : ℝ} (ht : t ∈ Icc d (d + e)) : σ' t ∈ σ '' Icc 0 1 :=
    ⟨_, hI ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  have hγd : γ' d = z := by
    simp only [hγ']
    rcases hd.eq_or_lt with h | h
    · rw [← h, div_zero, hγ.source]
      exact dist_eq_zero.1 h.symm
    · rw [div_self h.ne', hγ.target]
  have hσd : σ' d = z := by simp [hσ', hσ.source]
  set f : ℝ → X := fun t ↦ if t ≤ d then γ' t else σ' t with hf
  have hf1 : EqOn f γ' (Icc 0 d) := fun t ht ↦ ite_eq_left ht.2
  have hf2 : EqOn f σ' (Icc d (d + e)) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with h | h
    · simp only [hf, ← h, le_refl, ite_true, hγd, hσd]
    · exact ite_eq_right h.not_ge
  have hIcc : Icc 0 d ∪ Icc d (d + e) = Icc 0 (d + e) :=
    Icc_union_Icc_eq_Icc hd (le_add_of_nonneg_right he)
  have hcont : ContinuousOn f (Icc 0 (d + e)) := by
    rw [← hIcc]
    exact ((h1.isLocalGeodesicOn.continuousOn).congr hf1).union_of_isClosed
      ((h2.isLocalGeodesicOn.continuousOn).congr hf2) isClosed_Icc isClosed_Icc
  -- A point of both segments is `z`, which is attained only at the parameter `d`.
  have hcross {s t : ℝ} (hs : s ∈ Icc 0 d) (ht : t ∈ Icc d (d + e)) (hst : γ' s = σ' t) :
      s = t := by
    have hz : γ' s = z := by
      have : γ' s ∈ γ '' Icc 0 1 ∩ σ '' Icc 0 1 := ⟨hγ1 hs, hst ▸ hσ1 ht⟩
      rwa [hST] at this
    have h3 := h1 s hs d ⟨hd, le_rfl⟩
    have h4 := h2 t ht d ⟨le_rfl, le_add_of_nonneg_right he⟩
    rw [hz, hγd, dist_self] at h3
    rw [← hst, hz, hσd, dist_self] at h4
    linarith [abs_eq_zero.1 h3.symm, abs_eq_zero.1 h4.symm]
  have hinj : InjOn f (Icc 0 (d + e)) := by
    have key {g : ℝ → X} {s : Set ℝ} (hg : LengthSpaces.IsShortestOn g s) : InjOn g s :=
      fun u hu v hv huv ↦ by
        have := hg u hu v hv
        rw [huv, dist_self] at this
        exact sub_eq_zero.1 (abs_eq_zero.1 this.symm)
    rw [← hIcc]
    rintro s (hs | hs) t (ht | ht) hst
    · rw [hf1 hs, hf1 ht] at hst
      exact key h1 hs ht hst
    · rw [hf1 hs, hf2 ht] at hst
      exact hcross hs ht hst
    · rw [hf2 hs, hf1 ht] at hst
      exact (hcross ht hs hst.symm).symm
    · rw [hf2 hs, hf2 ht] at hst
      exact key h2 hs ht hst
  have hJ (t : unitInterval) : (t : ℝ) * (d + e) ∈ Icc 0 (d + e) :=
    ⟨mul_nonneg t.2.1 hde.le, mul_le_of_le_one_left hde.le t.2.2⟩
  refine ⟨fun t ↦ f (t * (d + e)), (Continuous.isClosedEmbedding ?_ ?_).isEmbedding, ?_, ?_, ?_⟩
  · exact hcont.comp_continuous (by fun_prop) hJ
  · intro s t hst
    exact Subtype.ext (mul_right_cancel₀ hde.ne' (hinj (hJ s) (hJ t) hst))
  · simp only [Set.Icc.coe_zero, zero_mul]
    rw [hf1 ⟨le_rfl, hd⟩]
    simp only [hγ', zero_div, hγ.source]
  · simp only [Set.Icc.coe_one, one_mul]
    rw [hf2 ⟨le_add_of_nonneg_right he, le_rfl⟩]
    simp only [hσ', add_sub_cancel_left]
    rcases he.eq_or_lt with h | h
    · rw [← h, div_zero, hσ.source]
      exact dist_eq_zero.1 h.symm
    · rw [div_self h.ne', hσ.target]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      have hJt := hJ t
      rw [← hIcc] at hJt
      change f _ ∈ _
      rcases hJt with ht | ht
      · rw [hf1 ht]
        exact Or.inl (hγ1 ht)
      · rw [hf2 ht]
        exact Or.inr (hσ1 ht)
    · have key {t : ℝ} (ht : t ∈ Icc 0 (d + e)) :
          f t ∈ range fun t : unitInterval ↦ f (t * (d + e)) :=
        ⟨⟨t / (d + e), hI ht⟩, by simp only [div_mul_cancel₀ _ hde.ne']⟩
      rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · have ht' : t * d ∈ Icc 0 d := ⟨mul_nonneg ht.1 hd, mul_le_of_le_one_left hd ht.2⟩
        have h5 := key (hIcc.subset (Or.inl ht'))
        rw [hf1 ht'] at h5
        convert h5 using 1
        simp only [hγ']
        rcases hd.eq_or_lt with h | h
        · have := hγ.dist_eq t ht (t * d / d) (hI ht')
          rwa [show dist x z = 0 from h.symm, mul_zero, dist_eq_zero] at this
        · rw [mul_div_cancel_right₀ _ h.ne']
      · have ht' : t * e + d ∈ Icc d (d + e) :=
          ⟨by linarith [mul_nonneg ht.1 he], by linarith [mul_le_of_le_one_left he ht.2]⟩
        have h5 := key (hIcc.subset (Or.inr ht'))
        rw [hf2 ht'] at h5
        convert h5 using 1
        simp only [hσ', add_sub_cancel_right]
        rcases he.eq_or_lt with h | h
        · have := hσ.dist_eq t ht (t * e / e)
            (hI ⟨mul_nonneg ht.1 he, mul_le_of_le_one_left he ht.2⟩)
          rwa [show dist z y = 0 from h.symm, mul_zero, dist_eq_zero] at this
        · rw [mul_div_cancel_right₀ _ h.ne']

/-- A segment between different points is an arc. -/
theorem IsSegment.isArc (hS : IsSegment S x y) (hxy : x ≠ y) : IsArc S x y := by
  have := hS.isArc_union (isSegment_singleton y)
    (inter_eq_right.2 (singleton_subset_iff.2 hS.right_mem)) hxy
  rwa [union_singleton, insert_eq_of_mem hS.right_mem] at this

/-- An arc contains no smaller connected set with both ends. -/
theorem IsArc.eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {A S : Set X} {x y : X}
    (hA : IsArc A x y) (hS : IsPreconnected S) (hSA : S ⊆ A) (hx : x ∈ S) (hy : y ∈ S) :
    S = A := by
  obtain ⟨γ, hγ, rfl, rfl, rfl⟩ := hA
  refine Subset.antisymm hSA ?_
  have h1 : IsPreconnected (γ ⁻¹' S) := by
    rw [← hγ.isInducing.isPreconnected_image, image_preimage_eq_of_subset hSA]
    exact hS
  rintro _ ⟨t, rfl⟩
  exact h1.ordConnected.out hx hy ⟨t.2.1, t.2.2⟩

/-- **A real tree is a topological tree**: the only arc between two points is the segment. -/
theorem IsRealTree.isTopologicalTree (h : IsRealTree X) : IsTopologicalTree X := by
  intro x y hxy
  have := h.isGeodesicSpace
  obtain ⟨S, hS⟩ := exists_isSegment x y
  refine ⟨S, hS.isArc hxy, fun A hA ↦ ?_⟩
  have hA' := hA
  obtain ⟨γ, hγ, rfl, rfl, rfl⟩ := hA'
  exact (hA.eq_of_isPreconnected hS.isPreconnected (hS.subset_of_isPreconnected
    h.isGromovHyperbolicWith (isPreconnected_range hγ.continuous) (mem_range_self _)
    (mem_range_self _)) hS.left_mem hS.right_mem).symm

variable (X) in
/-- **A geodesic metric space is a real tree if and only if it is a topological tree.** So the
spaces in which any two points are joined by a shortest path and by no other arc are
`0`-hyperbolic. -/
theorem isRealTree_iff_isTopologicalTree [IsGeodesicSpace X] :
    IsRealTree X ↔ IsTopologicalTree X := by
  refine ⟨fun h ↦ h.isTopologicalTree, fun h ↦ ⟨inferInstance, ?_⟩⟩
  rw [← mul_zero (3 : ℝ)]
  refine HasThinTriangles.isGromovHyperbolicWith ⟨le_rfl, fun a b c A B C hA hB hC p hp ↦ ?_⟩
  suffices p ∈ B ∪ C from ⟨p, this, (dist_self p).le⟩
  by_cases hbc : b = c
  · subst hbc
    have := hA.dist_add_dist hp
    rw [dist_self] at this
    rw [← dist_eq_zero.1 (le_antisymm (by linarith [dist_nonneg (x := p) (y := b)]) dist_nonneg :
      dist b p = 0)]
    exact Or.inr hC.right_mem
  -- Go from `b` along `C` to the first point `m` of `B`, and then along `B` to `c`.
  obtain ⟨m, hm, hmin⟩ := (hC.isCompact.inter hB.isCompact).exists_isMinOn
    ⟨a, hC.left_mem, hB.left_mem⟩
    (continuous_const.dist continuous_id : Continuous (dist b)).continuousOn
  obtain ⟨B₁, B₂, _, hB₂, hB₁₂⟩ := hB.exists_subsegments hm.2
  have hB₂' : B₂ ⊆ B := hB₁₂ ▸ subset_union_right
  have hC₁ := hC.symm.sep_le hm.1
  have hinter : {q ∈ C | dist b q ≤ dist b m} ∩ B₂ = {m} := by
    refine Subset.antisymm (fun q hq ↦ ?_) (singleton_subset_iff.2 ⟨hC₁.right_mem, hB₂.left_mem⟩)
    have h1 : dist b m ≤ dist b q := hmin ⟨hq.1.1, hB₂' hq.2⟩
    have h2 := hC.symm.dist_eq hq.1.1 hm.1
    rw [le_antisymm hq.1.2 h1, sub_self, abs_zero] at h2
    exact dist_eq_zero.1 h2
  have := (h hbc).unique (hA.isArc hbc) (hC₁.isArc_union hB₂ hinter hbc)
  rw [this] at hp
  exact hp.elim (fun h ↦ Or.inr h.1) fun h ↦ Or.inl (hB₂' h)

end TopologicalTree

end TopComb.GromovHyperbolic
