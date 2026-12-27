module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Data.Set.Card
public import TopComb.Arrangement.FaceCounts.SetArrangements

/-!
# Polygons, edges and vertices of a planar diagram

A subdivision of the plane into polygons can be described by a function `c` on the plane, for
example by the function that assigns to a point the set of the lowest triangles above it. The
function is constant in the interiors of the polygons. Close to an inner point of an edge it is
constant in the direction of the edge. The other points are the vertices. The definitions make
sense for every function on a normed space.

## Main definitions

* `TopComb.PlanarDiagram.ConstantAlong c x d`: close to `x`, the function `c` is constant on the
  parallels to `d`.
* `TopComb.PlanarDiagram.vertices c`: the points without such a direction.
* `TopComb.PlanarDiagram.interiors c`: the points close to which `c` is constant.
* `TopComb.PlanarDiagram.faces c`: the vertices, the edges and the interiors of the polygons, that
  is, the connected components of the set of the vertices, of the set of the points close to which
  `c` is constant, and of the set of the other points.

## Main results

* `TopComb.PlanarDiagram.exists_add_smul_mem_face`: a face contains a segment in a direction in
  which the function is constant.
* `TopComb.PlanarDiagram.ncard_range_le`: a function on the line that is locally constant except
  at `k` points has at most `2 k + 1` values.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.5.
-/

@[expose] public section

open Filter Topology

namespace TopComb.PlanarDiagram

variable {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : V → α} {x d a : V}

/-- Close to the point `x`, the function `c` is constant on the parallels to the vector `d`. -/
def ConstantAlong (c : V → α) (x d : V) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ s : ℝ, y + s • d ∈ U → c (y + s • d) = c y

/-- **The vertices of the diagram** of the function `c`: the points `x` such that `c` is not
constant close to `x` in any direction. -/
def vertices (c : V → α) : Set V := {x | ∀ d, d ≠ 0 → ¬ ConstantAlong c x d}

/-- **The interiors of the polygons** of the diagram of the function `c`: the points close to which
`c` is constant. -/
def interiors (c : V → α) : Set V := {x | ∀ᶠ y in 𝓝 x, c y = c x}

/-- The set of the vertices and the set of the points in the interiors of the polygons. -/
def strata (c : V → α) (b : Bool) : Set V := if b then vertices c else interiors c

/-- **The faces of the diagram** of the function `c`: the connected components of the set of the
vertices, of the set of the points close to which `c` is constant, and of the set of the remaining
points. In the plane these are the vertices, the interiors of the polygons and the edges without
their ends. -/
noncomputable def faces (c : V → α) : Set (Set V) := SetArrangement.faces (strata c)

/-- The face of the diagram that contains the point `x`. -/
noncomputable def face (c : V → α) (x : V) : Set V := SetArrangement.face (strata c) x

theorem mem_membershipClass_iff {y : V} : y ∈ SetArrangement.membershipClass (strata c) x ↔
    (y ∈ vertices c ↔ x ∈ vertices c) ∧ (y ∈ interiors c ↔ x ∈ interiors c) := by
  simp [SetArrangement.membershipClass, strata, and_comm]

/-- Points in a connected set of points of the same kind lie in one face. -/
theorem face_eq_of_isPreconnected {C : Set V} (hC : IsPreconnected C) {y : V} (hx : x ∈ C)
    (hy : y ∈ C) (h : ∀ z ∈ C, (z ∈ vertices c ↔ x ∈ vertices c) ∧
      (z ∈ interiors c ↔ x ∈ interiors c)) : face c y = face c x :=
  SetArrangement.face_eq (SetArrangement.subset_face hC hx
    (fun z hz => mem_membershipClass_iff.2 (h z hz)) hy)

omit [NormedSpace ℝ V] in
private theorem tendsto_add_neg (x a : V) : Tendsto (fun y => y + -a) (𝓝 (x + a)) (𝓝 x) := by
  have h : Continuous fun y : V => y + -a := continuous_id.add continuous_const
  have := h.tendsto (x + a)
  rwa [add_neg_cancel_right] at this

private theorem ConstantAlong.translate (h : ∀ᶠ y in 𝓝 x, c (y + a) = c y)
    (hd : ConstantAlong c x d) : ConstantAlong c (x + a) d := by
  obtain ⟨U, hU, hUd⟩ := hd
  have h1 := tendsto_add_neg x a
  refine ⟨(fun y => y + -a) ⁻¹' (U ∩ {y | c (y + a) = c y}), h1 (inter_mem hU h), ?_⟩
  rintro y ⟨hy, hya⟩ s ⟨hy', hya'⟩
  simp only [Set.mem_ofPred_eq, neg_add_cancel_right] at hya hya'
  have h2 : y + s • d + -a = y + -a + s • d := by abel
  rw [hya', hya, h2]
  exact hUd _ hy s (h2 ▸ hy')

omit [NormedSpace ℝ V] in
private theorem interiors_translate (h : ∀ᶠ y in 𝓝 x, c (y + a) = c y) (hx : x ∈ interiors c) :
    x + a ∈ interiors c := by
  have h1 := tendsto_add_neg x a
  have h2 := h1.eventually (h.and hx)
  simp only [neg_add_cancel_right] at h2
  exact h2.mono fun y hy => hy.1.trans (hy.2.trans h.self_of_nhds.symm)

/-- If `c` is invariant under a translation close to `x`, then `x` and its image are of the same
kind. -/
theorem mem_iff_of_translate (h : ∀ᶠ y in 𝓝 x, c (y + a) = c y) :
    (x + a ∈ vertices c ↔ x ∈ vertices c) ∧ (x + a ∈ interiors c ↔ x ∈ interiors c) := by
  have h1 := tendsto_add_neg x a
  have h' : ∀ᶠ y in 𝓝 (x + a), c (y + -a) = c y :=
    (h1.eventually h).mono fun y hy => by simpa using hy.symm
  refine ⟨⟨fun hx d hd h2 => hx d hd (h2.translate h), fun hx d hd h2 => hx d hd ?_⟩,
    fun hx => ?_, interiors_translate h⟩
  · simpa using h2.translate h'
  · simpa using interiors_translate h' hx

theorem ConstantAlong.smul (h : ConstantAlong c x d) (r : ℝ) : ConstantAlong c x (r • d) := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨U, hU, fun y hy s => ?_⟩
  rw [smul_smul]
  exact h y hy (s * r)

/-- A face contains a segment in a direction in which the function is constant. -/
theorem exists_add_smul_mem_face (h : ConstantAlong c x d) :
    ∃ r > 0, ∀ s : ℝ, |s| < r → face c (x + s • d) = face c x := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 hU
  have hd : 0 < ‖d‖ + 1 := by positivity
  have key : ∀ s : ℝ, |s| < R / 2 / (‖d‖ + 1) → ∀ᶠ y in 𝓝 x, c (y + s • d) = c y := by
    intro s hs
    have h1 : ‖s • d‖ < R / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      rw [lt_div_iff₀ hd] at hs
      nlinarith [norm_nonneg d, abs_nonneg s]
    filter_upwards [Metric.ball_mem_nhds x (half_pos hR)] with y hy
    refine h y (hRU (Metric.ball_subset_ball (half_le_self hR.le) hy)) s (hRU ?_)
    rw [mem_ball_iff_norm] at hy ⊢
    calc ‖y + s • d - x‖ = ‖(y - x) + s • d‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖s • d‖ := norm_add_le _ _
      _ < R := by linarith
  refine ⟨R / 2 / (‖d‖ + 1), by positivity, fun s hs => ?_⟩
  have hcont : Continuous fun s : ℝ => x + s • d :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine face_eq_of_isPreconnected (C := (fun s : ℝ => x + s • d) ''
    Set.Ioo (-(R / 2 / (‖d‖ + 1))) (R / 2 / (‖d‖ + 1)))
    (isPreconnected_Ioo.image _ hcont.continuousOn) ⟨0, ?_, by simp⟩ ⟨s, abs_lt.1 hs, rfl⟩ ?_
  · exact ⟨neg_lt_zero.2 (by positivity), by positivity⟩
  · rintro _ ⟨s', hs', rfl⟩
    exact mem_iff_of_translate (key s' (abs_lt.2 hs'))

theorem constantAlong_of_mem_interiors (h : x ∈ interiors c) (d : V) : ConstantAlong c x d :=
  ⟨_, h, fun _ hy _ hy' => Eq.trans hy' (Eq.symm hy)⟩

/-! ### Locally constant functions on the line -/

/-- A function that is locally constant on an interval is constant there. -/
theorem eq_of_forall_eventually_eq {β : Type*} {g : ℝ → β} {s t : ℝ} (hst : s ≤ t)
    (h : ∀ u ∈ Set.Icc s t, ∀ᶠ v in 𝓝 u, g v = g u) : g s = g t := by
  let _ : TopologicalSpace β := ⊥
  have : DiscreteTopology β := ⟨rfl⟩
  refine isPreconnected_Icc.constant (s := Set.Icc s t) (f := g) (fun u hu => ?_)
    (Set.left_mem_Icc.2 hst) (Set.right_mem_Icc.2 hst)
  exact ContinuousAt.continuousWithinAt (tendsto_nhds_of_eventually_eq (h u hu))

/-- **Values of a function that is locally constant except at `k` points**: there are at most
`2 k + 1` values. -/
theorem ncard_range_le {β : Type*} {g : ℝ → β} {B : Set ℝ} (hB : B.Finite)
    (h : ∀ t, t ∉ B → ∀ᶠ s in 𝓝 t, g s = g t) :
    (Set.range g).Finite ∧ (Set.range g).ncard ≤ 2 * B.ncard + 1 := by
  classical
  set T := hB.toFinset with hT
  let pred : ℝ → WithBot ℝ := fun t => (T.filter (· < t)).max
  have hpred : ∀ s t, s ∉ B → t ∉ B → s ≤ t → pred s = pred t → g s = g t := by
    intro s t hs ht hst hp
    refine eq_of_forall_eventually_eq hst fun u hu => h u fun huB => ?_
    have h1 : s < u := hu.1.lt_of_ne fun h => hs (h ▸ huB)
    have h2 : u < t := hu.2.lt_of_ne fun h => ht (h ▸ huB)
    have h3 : (u : WithBot ℝ) ≤ pred t :=
      Finset.le_max (Finset.mem_filter.2 ⟨hB.mem_toFinset.2 huB, h2⟩)
    rw [← hp] at h3
    have h4 : pred s < (u : WithBot ℝ) := by
      rcases (T.filter (· < s)).eq_empty_or_nonempty with h4 | h4
      · exact (Finset.max_eq_bot.2 h4).trans_lt (WithBot.bot_lt_coe u)
      · obtain ⟨b, hb⟩ := Finset.max_of_nonempty h4
        exact hb.trans_lt (WithBot.coe_lt_coe.2
          ((Finset.mem_filter.1 (Finset.mem_of_max hb)).2.trans h1))
    exact (h3.trans_lt h4).false
  let W : Set (ℝ ⊕ WithBot ℝ) := Sum.inl '' B ∪ Sum.inr '' insert ⊥ ((↑) '' B)
  have hWfin : W.Finite := (hB.image _).union (((hB.image _).insert _).image _)
  have hWcard : W.ncard ≤ 2 * B.ncard + 1 := by
    have h1 : W.ncard ≤ (Sum.inl '' B : Set (ℝ ⊕ WithBot ℝ)).ncard +
      (Sum.inr '' insert ⊥ ((↑) '' B) : Set (ℝ ⊕ WithBot ℝ)).ncard := Set.ncard_union_le _ _
    have h2 := Set.ncard_image_le (f := (Sum.inl : ℝ → ℝ ⊕ WithBot ℝ)) hB
    have h3 := Set.ncard_image_le (f := (Sum.inr : WithBot ℝ → ℝ ⊕ WithBot ℝ))
      ((hB.image ((↑) : ℝ → WithBot ℝ)).insert ⊥)
    have h4 := Set.ncard_insert_le (⊥ : WithBot ℝ) ((↑) '' B)
    have h5 := Set.ncard_image_le (f := ((↑) : ℝ → WithBot ℝ)) hB
    omega
  let code : ℝ → ℝ ⊕ WithBot ℝ := fun t => if t ∈ B then Sum.inl t else Sum.inr (pred t)
  have hcode : ∀ t, code t ∈ W := by
    intro t
    by_cases ht : t ∈ B
    · simp only [code, ite_eq_left ht]
      exact Or.inl ⟨t, ht, rfl⟩
    · simp only [code, ite_eq_right ht]
      refine Or.inr ⟨_, ?_, rfl⟩
      rcases (T.filter (· < t)).eq_empty_or_nonempty with h1 | h1
      · exact Or.inl (Finset.max_eq_bot.2 h1)
      · obtain ⟨b, hb⟩ := Finset.max_of_nonempty h1
        exact Or.inr ⟨b, hB.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_of_max hb)).1,
          hb.symm⟩
  have hinj : ∀ s t, code s = code t → g s = g t := by
    intro s t hst
    by_cases hs : s ∈ B <;> by_cases ht : t ∈ B <;>
      simp only [code, hs, ht, ite_true, ite_false, reduceCtorEq, Sum.inl.injEq,
        Sum.inr.injEq] at hst
    · rw [hst]
    · rcases le_total s t with h1 | h1
      · exact hpred s t hs ht h1 hst
      · exact (hpred t s ht hs h1 hst.symm).symm
  choose! r hr using fun v (hv : v ∈ Set.range g) => hv
  have hmaps : ∀ v ∈ Set.range g, code (r v) ∈ W := fun v _ => hcode _
  have hinj' : Set.InjOn (fun v => code (r v)) (Set.range g) := fun v hv v' hv' h => by
    rw [← hr v hv, ← hr v' hv']
    exact hinj _ _ h
  exact ⟨Set.Finite.of_injOn hmaps hinj' hWfin,
    (Set.ncard_le_ncard_of_injOn _ hmaps hinj' hWfin).trans hWcard⟩

end TopComb.PlanarDiagram
