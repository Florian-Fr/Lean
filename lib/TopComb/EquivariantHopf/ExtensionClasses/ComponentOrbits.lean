module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Orbits of path components of the complement of a union of strata

Let a group `W` act on a space `M` and preserve a subset `B`. We study when points of `M ∖ B` in the
same path component of `M` can be joined in `M ∖ B` after a translation by an element of `W`.
Suppose that every point of `B` has a chart `e : E → M` around it and a linear subspace `F ⊆ E` with
`e(F) ⊆ B` such that one of the following conditions holds: `F = E`, or `F` has codimension at least
two, or `F` is a hyperplane and an element of `W` maps the points `e(p)` on one side of `F` to
points `e(q)` on the other side. If the condition is satisfied near the points `e(p)` with `p ∉ F`,
then it is satisfied near all points of the chart.

* `TopComb.IsLocallyTransitive`: the local condition.
* `TopComb.IsLocallyTransitive.of_isPreconnected`: from local to global statements.
* `TopComb.IsLocallyTransitive.of_chart`: the step for a chart.
* `TopComb.exists_joinedIn_of_isLocallyTransitive`: the global statement.
-/

@[expose] public section

open Set Filter Topology Module

namespace TopComb

variable (W : Type*) {M : Type*} [Group W] [TopologicalSpace M] [MulAction W M]

/-- The points `x` and `y` can be joined in `M ∖ B` after a translation by an element of `W`. -/
def JoinedUpTo (B : Set M) (x y : M) : Prop :=
  ∃ w : W, JoinedIn Bᶜ (w • x) y

/-- **Local transitivity on the components of `M ∖ B` at a point `z`**: a neighbourhood of `z` is
contained in `B`, or it is contained in the closure of `M ∖ B` and any two points of the
neighbourhood outside `B` can be joined in `M ∖ B` after a translation by an element of `W`. -/
def IsLocallyTransitive (B : Set M) (z : M) : Prop :=
  (∀ᶠ y in 𝓝 z, y ∈ B) ∨ ((∀ᶠ y in 𝓝 z, y ∈ closure Bᶜ) ∧
    ∃ V ∈ 𝓝 z, ∀ x ∈ V \ B, ∀ y ∈ V \ B, JoinedUpTo W B x y)

variable {W} {B : Set M}

theorem JoinedUpTo.refl {x : M} (hx : x ∉ B) : JoinedUpTo W B x x :=
  ⟨1, by rw [one_smul]; exact .refl hx⟩

variable [ContinuousConstSMul W M] (hB : ∀ (w : W), ∀ x ∈ B, w • x ∈ B)

include hB

omit [TopologicalSpace M] [ContinuousConstSMul W M] in
theorem smul_notMem (w : W) {x : M} (hx : x ∉ B) : w • x ∉ B := fun h ↦ hx (by
  have := hB w⁻¹ _ h
  rwa [inv_smul_smul] at this)

theorem JoinedIn.const_smul_compl {x y : M} (h : JoinedIn Bᶜ x y) (w : W) :
    JoinedIn Bᶜ (w • x) (w • y) :=
  (h.map (f := fun z ↦ w • z) (continuous_const_smul w).continuousOn).mono (by
    rintro _ ⟨z, hz, rfl⟩
    exact smul_notMem hB w hz)

theorem JoinedUpTo.symm {x y : M} (h : JoinedUpTo W B x y) : JoinedUpTo W B y x := by
  obtain ⟨w, h⟩ := h
  refine ⟨w⁻¹, ?_⟩
  have := JoinedIn.const_smul_compl hB h.symm w⁻¹
  rwa [inv_smul_smul] at this

theorem JoinedUpTo.trans {x y z : M} (h : JoinedUpTo W B x y) (h' : JoinedUpTo W B y z) :
    JoinedUpTo W B x z := by
  obtain ⟨w, h⟩ := h
  obtain ⟨w', h'⟩ := h'
  refine ⟨w' * w, ?_⟩
  rw [mul_smul]
  exact (JoinedIn.const_smul_compl hB h w').trans h'

/-- **From local to global transitivity.** If the local condition holds at all points of a
preconnected set `S`, then `S ⊆ B`, or `S` is contained in the closure of `M ∖ B` and any two points
of `S ∖ B` can be joined in `M ∖ B` after a translation. -/
theorem IsLocallyTransitive.of_isPreconnected {S : Set M} (hS : IsPreconnected S)
    (h : ∀ z ∈ S, IsLocallyTransitive W B z) :
    S ⊆ B ∨ (S ⊆ closure Bᶜ ∧ ∀ x ∈ S \ B, ∀ y ∈ S \ B, JoinedUpTo W B x y) := by
  have hne {z : M} (h1 : ∀ᶠ y in 𝓝 z, y ∈ closure Bᶜ) {p : M → Prop} (h2 : ∀ᶠ y in 𝓝 z, p y) :
      ∃ y ∉ B, p y := by
    obtain ⟨y, hy, hyB⟩ := mem_closure_iff_nhds.1 h1.self_of_nhds _ h2
    exact ⟨y, hyB, hy⟩
  by_cases hSB : S ⊆ B
  · exact .inl hSB
  right
  have hcl : ∀ z ∈ S, ∀ᶠ y in 𝓝 z, y ∈ closure Bᶜ := by
    intro z hzS
    by_contra hz
    obtain ⟨x, hxS, hx⟩ := not_subset.1 hSB
    obtain ⟨a, -, ha1, ha2⟩ := hS {z | ∀ᶠ y in 𝓝 z, y ∈ B} {z | ∀ᶠ y in 𝓝 z, y ∈ closure Bᶜ}
      isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds
      (fun a ha ↦ (h a ha).imp id And.left)
      ⟨z, hzS, (h z hzS).resolve_right fun h' ↦ hz h'.1⟩
      ⟨x, hxS, ((h x hxS).resolve_left fun h' ↦ hx h'.self_of_nhds).1⟩
    obtain ⟨y, hy, hy'⟩ := hne ha2 ha1
    exact hy hy'
  refine ⟨fun z hz ↦ (hcl z hz).self_of_nhds, fun x hx y hy ↦ ?_⟩
  by_contra hxy
  have hloc : ∀ z ∈ S, ∃ V ∈ 𝓝 z, ∀ x ∈ V \ B, ∀ y ∈ V \ B, JoinedUpTo W B x y := fun z hz ↦ by
    rcases h z hz with h' | h'
    · obtain ⟨a, ha, ha'⟩ := hne (hcl z hz) h'
      exact absurd ha' ha
    · exact h'.2
  obtain ⟨a, haS, ha1, ha2⟩ := hS {z | ∀ᶠ y in 𝓝 z, y ∉ B → JoinedUpTo W B x y}
    {z | ∀ᶠ y in 𝓝 z, y ∉ B → ¬JoinedUpTo W B x y}
    isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds (fun z hz ↦ by
      obtain ⟨V, hV, hVB⟩ := hloc z hz
      by_cases hz : ∃ a ∈ V \ B, JoinedUpTo W B x a
      · obtain ⟨a, ha, hxa⟩ := hz
        left
        filter_upwards [hV] with y hy hyB
        exact hxa.trans hB (hVB a ha y ⟨hy, hyB⟩)
      · right
        filter_upwards [hV] with y hy hyB hxy
        exact hz ⟨y, ⟨hy, hyB⟩, hxy⟩)
    (by
      obtain ⟨V, hV, hVB⟩ := hloc x hx.1
      refine ⟨x, hx.1, ?_⟩
      filter_upwards [hV] with a ha haB
      exact hVB x ⟨mem_of_mem_nhds hV, hx.2⟩ a ⟨ha, haB⟩)
    (by
      obtain ⟨V, hV, hVB⟩ := hloc y hy.1
      refine ⟨y, hy.1, ?_⟩
      filter_upwards [hV] with a ha haB hxa
      exact hxy (hxa.trans hB (hVB a ⟨ha, haB⟩ y ⟨mem_of_mem_nhds hV, hy.2⟩)))
  obtain ⟨b, hb, hb1, hb2⟩ := hne (hcl a haS) (ha1.and ha2)
  exact hb2 hb (hb1 hb)

omit [ContinuousConstSMul W M] hB in
/-- The local condition holds at the points outside a closed set. -/
theorem IsLocallyTransitive.of_notMem [LocallyPathConnectedSpace M] (hBc : IsClosed B) {z : M}
    (hz : z ∉ B) : IsLocallyTransitive W B z := by
  right
  obtain ⟨V, ⟨hV, hVp⟩, hVB⟩ := (path_connected_basis z).mem_iff.1 (hBc.isOpen_compl.mem_nhds hz)
  refine ⟨by filter_upwards [hBc.isOpen_compl.mem_nhds hz] with y hy using subset_closure hy,
    V, hV, fun x hx y hy ↦ ⟨1, ?_⟩⟩
  rw [one_smul]
  exact (hVp.joinedIn x hx.1 y hy.1).mono hVB

/-- **Transitivity on the components.** If the local condition holds at all points of `M`, then two
points of `M ∖ B` in the same path component of `M` can be joined in `M ∖ B` after a translation. -/
theorem exists_joinedIn_of_isLocallyTransitive (h : ∀ z, IsLocallyTransitive W B z) {x y : M}
    (hx : x ∉ B) (hy : y ∉ B) (hxy : Joined x y) : ∃ w : W, JoinedIn Bᶜ (w • x) y := by
  have hS : IsPreconnected (range hxy.somePath) := isPreconnected_range hxy.somePath.continuous
  have hxS : x ∈ range hxy.somePath := ⟨0, hxy.somePath.source⟩
  have hyS : y ∈ range hxy.somePath := ⟨1, hxy.somePath.target⟩
  rcases IsLocallyTransitive.of_isPreconnected hB hS fun z _ ↦ h z with h' | h'
  · exact absurd (h' hxS) hx
  · exact h'.2 x ⟨hxS, hx⟩ y ⟨hyS, hy⟩

/-- **The step for a chart.** Let `e : E → M` be an open embedding of a finite-dimensional real
vector space and `F` a linear subspace with `e(F) ⊆ B`. Suppose that `F = E`, or that `F` has
codimension at least two, or that `F` is the kernel of a linear form `φ` and some `w ∈ W` maps the
points `e(p)` with `φ(p) > 0` to points `e(q)` with `φ(q) < 0`. If the local condition holds at the
points `e(p)` with `p ∉ F`, it holds at the points of the chart. -/
theorem IsLocallyTransitive.of_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E → M} (he : IsOpenEmbedding e) {F : Submodule ℝ E}
    (hF : ∀ a ∈ F, e a ∈ B)
    (hcases : F = ⊤ ∨ finrank ℝ F + 2 ≤ finrank ℝ E ∨ ∃ φ : E →L[ℝ] ℝ, φ ≠ 0 ∧
      LinearMap.ker φ.toLinearMap = F ∧ ∃ w : W, ∀ p, 0 < φ p → ∃ q, φ q < 0 ∧ e q = w • e p)
    (hloc : ∀ p ∉ F, IsLocallyTransitive W B (e p)) (p : E) : IsLocallyTransitive W B (e p) := by
  by_cases hFt : F = ⊤
  · left
    filter_upwards [he.isOpen_range.mem_nhds ⟨p, rfl⟩]
    rintro _ ⟨a, rfl⟩
    exact hF a (hFt ▸ Submodule.mem_top)
  -- it is enough to treat the image of the complement of `F`
  suffices h : e '' (F : Set E)ᶜ ⊆ B ∨ (e '' (F : Set E)ᶜ ⊆ closure Bᶜ ∧
      ∀ x ∈ e '' (F : Set E)ᶜ \ B, ∀ y ∈ e '' (F : Set E)ᶜ \ B, JoinedUpTo W B x y) by
    have hN := he.isOpen_range.mem_nhds ⟨p, rfl⟩
    refine h.imp (fun h ↦ ?_) fun ⟨h1, h2⟩ ↦ ⟨?_, range e, hN, ?_⟩
    · filter_upwards [hN]
      rintro _ ⟨a, rfl⟩
      by_cases ha : a ∈ F
      · exact hF a ha
      · exact h ⟨a, ha, rfl⟩
    · filter_upwards [hN]
      rintro _ ⟨a, rfl⟩
      have hd : Dense (F : Set E)ᶜ := by
        rw [← interior_eq_empty_iff_dense_compl]
        by_contra hi
        exact hFt (F.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.2 hi))
      exact closure_minimal h1 isClosed_closure
        (image_closure_subset_closure_image he.continuous ⟨a, hd a, rfl⟩)
    · rintro _ ⟨⟨a, rfl⟩, ha⟩ _ ⟨⟨b, rfl⟩, hb⟩
      exact h2 _ ⟨⟨a, fun h ↦ ha (hF a h), rfl⟩, ha⟩ _ ⟨⟨b, fun h ↦ hb (hF b h), rfl⟩, hb⟩
  rcases hcases with h | h | ⟨φ, hφ, hφF, w, hw⟩
  · exact absurd h hFt
  · have hc : IsConnected ((F : Set E)ᶜ) := by
      refine isConnected_compl_of_one_lt_codim ?_
      have := Submodule.finrank_quotient_add_finrank F
      rw [← Module.finrank_eq_rank]
      exact_mod_cast (by omega : 1 < finrank ℝ (E ⧸ F))
    refine IsLocallyTransitive.of_isPreconnected hB
      (hc.isPreconnected.image e he.continuous.continuousOn) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hloc a ha
  · have hmem (a : E) : a ∉ F ↔ φ a ≠ 0 := by rw [← hφF]; rfl
    have hp : IsPreconnected (e '' {a | 0 < φ a}) :=
      ((convex_halfSpace_gt φ.toLinearMap.isLinear 0).isPreconnected).image e
        he.continuous.continuousOn
    have hn : IsPreconnected (e '' {a | φ a < 0}) :=
      ((convex_halfSpace_lt φ.toLinearMap.isLinear 0).isPreconnected).image e
        he.continuous.continuousOn
    have hu : e '' (F : Set E)ᶜ = e '' {a | 0 < φ a} ∪ e '' {a | φ a < 0} := by
      rw [← image_union]
      congr 1
      ext a
      exact (hmem a).trans (ne_iff_lt_or_gt.trans or_comm)
    have hp' := IsLocallyTransitive.of_isPreconnected hB hp (by
      rintro _ ⟨a, ha, rfl⟩
      exact hloc a ((hmem a).2 (ne_of_gt ha)))
    have hn' := IsLocallyTransitive.of_isPreconnected hB hn (by
      rintro _ ⟨a, ha, rfl⟩
      exact hloc a ((hmem a).2 (ne_of_lt ha)))
    obtain ⟨a₀, ha₀⟩ : ∃ a, 0 < φ a := by
      obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hφ
      rcases lt_or_gt_of_ne ha with h | h
      · exact ⟨-a, by rw [map_neg]; exact neg_pos.2 h⟩
      · exact ⟨a, h⟩
    have hmove {x : M} (hx : x ∈ e '' {a | 0 < φ a}) : w • x ∈ e '' {a | φ a < 0} := by
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨q, hq, hqa⟩ := hw a ha
      exact ⟨q, hq, hqa⟩
    have hex {S : Set E} (hS : IsOpen S) {a : E} (ha : a ∈ S) (h : e '' S ⊆ closure Bᶜ) :
        ∃ x ∈ e '' S, x ∉ B := by
      obtain ⟨x, hx, hxB⟩ := mem_closure_iff_nhds.1 (h ⟨a, ha, rfl⟩) _
        ((he.isOpenMap _ hS).mem_nhds ⟨a, ha, rfl⟩)
      exact ⟨x, hx, hxB⟩
    rw [hu]
    rcases hp' with hp' | ⟨hp1, hp2⟩
    · rcases hn' with hn' | ⟨hn1, -⟩
      · exact .inl (union_subset hp' hn')
      · -- the translate of the positive side is an open subset of `B` on the negative side
        exfalso
        have hO : IsOpen ((w • ·) '' (e '' {a | 0 < φ a}) : Set M) :=
          isOpenMap_smul w _ (he.isOpenMap _ (isOpen_lt continuous_const φ.continuous))
        have hx : w • e a₀ ∈ (w • ·) '' (e '' {a | 0 < φ a}) := ⟨_, ⟨a₀, ha₀, rfl⟩, rfl⟩
        obtain ⟨_, ⟨y, hy, rfl⟩, hyB⟩ := mem_closure_iff_nhds.1
          (hn1 (hmove ⟨a₀, ha₀, rfl⟩)) _ (hO.mem_nhds hx)
        exact hyB (hB w y (hp' hy))
    · obtain ⟨x, hx, hxB⟩ := hex (isOpen_lt continuous_const φ.continuous) ha₀ hp1
      have hwx := smul_notMem hB w hxB
      rcases hn' with hn' | ⟨hn1, hn2⟩
      · exact absurd (hn' (hmove hx)) hwx
      · have hxw : JoinedUpTo W B x (w • x) := ⟨w, .refl hwx⟩
        have key : ∀ y ∈ (e '' {a | 0 < φ a} ∪ e '' {a | φ a < 0}) \ B, JoinedUpTo W B x y := by
          rintro y ⟨hy | hy, hyB⟩
          · exact hp2 x ⟨hx, hxB⟩ y ⟨hy, hyB⟩
          · exact hxw.trans hB (hn2 _ ⟨hmove hx, hwx⟩ y ⟨hy, hyB⟩)
        exact .inr ⟨union_subset hp1 hn1, fun y hy z hz ↦ ((key y hy).symm hB).trans hB (key z hz)⟩

end TopComb
