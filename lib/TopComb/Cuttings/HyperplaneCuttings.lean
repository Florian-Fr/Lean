module

public import TopComb.Cuttings.BottomVertexScheme
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-!
# Cuttings for families of hyperplanes

A **generalized simplex** in a space of dimension `d` is an intersection of `d + 1` closed
half-spaces; in the plane this is a generalized triangle. It may be unbounded, and the half-spaces
may be repeated. A **`1/r`-cutting** for a finite family of `n` hyperplanes is a finite family of
generalized simplices with interior points that covers the space, such that the interior of each
member is met by at most `n / r` of the hyperplanes. The hyperplanes are given with an index set, so
that repeated hyperplanes are counted with their multiplicities. That the members have disjoint
interiors is a separate condition.

## Main definitions

* `IsGeneralizedSimplex X`: intersections of `d + 1` closed half-spaces.
* `IsCutting H V r 𝒞`: `𝒞` is a `1/r`-cutting for the family `H i`, `i ∈ V`.

## Main results

* `interior_setOf_nonneg`: the interior of a polyhedron.
* `IsGeneralizedSimplex.encard_extremePoints_le`: **a generalized simplex has at most `d + 1`
  vertices**, and `IsCutting.ncard_vertices_le`: a cutting with `t` members has at most `(d + 1) t`
  vertices.
* `forall_nonneg_or_forall_nonpos`: a hyperplane that does not meet the interior of a convex set
  leaves this set on one side.
* `mem_extremePoints_of_two_lines`: **in the plane two different lines through a point of `Δ` that
  do not meet the interior of `Δ` only pass through a vertex of `Δ`**.
* `IsCutting.exists_sides`: for a cutting with `t` members there are at most `(d + 1) t`
  hyperplanes, the sides, such that every connected set that avoids them lies in the interior of one
  member.
* `IsCutting.exists_sides_of_lt_card`: a connected set that meets more than `n / r` of the
  hyperplanes meets one of the sides.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 4.5, 4.6, 6.5 and 10.6.
-/

noncomputable section

open Module Filter Topology

namespace TopComb.Cuttings

open AffineArrangement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A generalized simplex**: an intersection of `d + 1` closed half-spaces in a space of
dimension `d`. In the plane these are the generalized triangles. The whole space and the empty set
are allowed, since the forms may be constant. -/
def IsGeneralizedSimplex (X : Set E) : Prop :=
  ∃ g : Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ, X = {x | ∀ i, 0 ≤ g i x}

/-- **A `1/r`-cutting** for the finite family `H i`, `i ∈ V`, of hyperplanes: a finite family of
generalized simplices with interior points that covers the space, such that the interior of each
member is met by at most `|V| / r` of the sets `H i`. -/
structure IsCutting {ι : Type*} (H : ι → Set E) (V : Finset ι) (r : ℝ) (𝒞 : Finset (Set E)) :
    Prop where
  /-- The members are generalized simplices. -/
  isGeneralizedSimplex : ∀ Δ ∈ 𝒞, IsGeneralizedSimplex Δ
  /-- The members have interior points. -/
  interior_nonempty : ∀ Δ ∈ 𝒞, (interior Δ).Nonempty
  /-- The members cover the space. -/
  exists_mem : ∀ x, ∃ Δ ∈ 𝒞, x ∈ Δ
  /-- The interior of each member is met by at most `|V| / r` of the sets. -/
  card_le : ∀ Δ ∈ 𝒞, ((meetingInterior H V Δ).card : ℝ) ≤ V.card / r

/-! ### Polyhedra -/

section Polyhedra

variable {κ : Type*} {g : κ → E →ᵃ[ℝ] ℝ}

theorem convex_setOf_nonneg (g : κ → E →ᵃ[ℝ] ℝ) : Convex ℝ {x | ∀ i, 0 ≤ g i x} := by
  intro x hx y hy s t hs ht hst i
  rw [Convex.combo_affine_apply hst]
  exact add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i))

theorem convex_setOf_pos (g : κ → E →ᵃ[ℝ] ℝ) : Convex ℝ {x | ∀ i, 0 < g i x} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy s t hs ht hst i
  rw [Convex.combo_affine_apply hst]
  exact add_pos (mul_pos hs (hx i)) (mul_pos ht (hy i))

/-- A form that vanishes at `x`, but not everywhere, has positive and negative values at points
`x + t • u` for all small `t > 0`. -/
theorem exists_linear_pos {g : E →ᵃ[ℝ] ℝ} (hg : ∃ x, g x ≠ 0) {x : E} (hx : g x = 0) :
    ∃ u, 0 < g.linear u := by
  obtain ⟨y, hy⟩ := hg
  have h1 : g.linear (y - x) = g y := by rw [linear_sub, hx, sub_zero]
  rcases lt_or_gt_of_ne hy with h | h
  · exact ⟨-(y - x), by rw [map_neg, h1]; linarith⟩
  · exact ⟨y - x, by rwa [h1]⟩

variable [FiniteDimensional ℝ E]

theorem isClosed_setOf_nonneg (g : κ → E →ᵃ[ℝ] ℝ) : IsClosed {x | ∀ i, 0 ≤ g i x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (g i).continuous_of_finiteDimensional

theorem isOpen_setOf_pos [Finite κ] (g : κ → E →ᵃ[ℝ] ℝ) : IsOpen {x | ∀ i, 0 < g i x} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (g i).continuous_of_finiteDimensional

/-- **The interior of a polyhedron** is given by the strict inequalities, if no form vanishes
everywhere. -/
theorem interior_setOf_nonneg [Finite κ] (hg : ∀ i, ∃ x, g i x ≠ 0) :
    interior {x | ∀ i, 0 ≤ g i x} = {x | ∀ i, 0 < g i x} := by
  refine Set.Subset.antisymm (fun x hx i => ?_)
    (interior_maximal (fun x hx i => (hx i).le) (isOpen_setOf_pos g))
  refine (interior_subset hx i).lt_of_ne fun h0 => ?_
  obtain ⟨u, hu⟩ := exists_linear_pos (hg i) h0.symm
  have hc : Continuous fun t : ℝ => x + t • -u := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • -u ∈ {x | ∀ i, 0 ≤ g i x} := by
    refine nhdsWithin_le_nhds (hc.tendsto 0 |>.eventually_mem ?_)
    simpa using mem_interior_iff_mem_nhds.1 hx
  obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 := ht i
  have ht0 : 0 < t := ht0
  rw [map_add_smul, ← h0, map_neg] at h2
  nlinarith

/-- A hyperplane that does not meet the interior of a convex set leaves the set on one side. -/
theorem forall_nonneg_or_forall_nonpos {X : Set E} (hX : Convex ℝ X) (hi : (interior X).Nonempty)
    {g : E →ᵃ[ℝ] ℝ} (hg : ∀ x ∈ interior X, g x ≠ 0) :
    (∀ x ∈ X, 0 ≤ g x) ∨ ∀ x ∈ X, g x ≤ 0 := by
  have hc := g.continuous_of_finiteDimensional
  have hsub : X ⊆ closure (interior X) := by
    rw [hX.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  have h1 : (∀ x ∈ interior X, 0 < g x) ∨ ∀ x ∈ interior X, g x < 0 := by
    by_contra! h
    obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := h
    obtain ⟨z, hz, hz0⟩ := hX.interior.isPreconnected.intermediate_value hx hy hc.continuousOn
      ⟨hx0, hy0⟩
    exact hg z hz hz0
  rcases h1 with h | h
  · left
    exact fun x hx => closure_minimal (s := interior X) (t := {x | 0 ≤ g x})
      (fun x hx => (h x hx).le) (isClosed_le continuous_const hc) (hsub hx)
  · right
    exact fun x hx => closure_minimal (s := interior X) (t := {x | g x ≤ 0})
      (fun x hx => (h x hx).le) (isClosed_le hc continuous_const) (hsub hx)

omit [FiniteDimensional ℝ E] in
/-- **Active inequalities at a vertex**: a point at which the same inequalities are equations is
the vertex itself. -/
theorem eq_of_mem_extremePoints [Finite κ] {x y : E}
    (hx : x ∈ {x | ∀ i, 0 ≤ g i x}.extremePoints ℝ) (h : ∀ i, g i x = 0 → g i y = 0) : x = y := by
  by_contra hne
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ g i (x + t • (y - x)) ∧
      0 ≤ g i (x + t • -(y - x)) := by
    refine eventually_all.2 fun i => ?_
    by_cases h0 : g i x = 0
    · refine .of_forall fun t => ?_
      rw [map_add_smul, map_add_smul, map_neg, linear_sub, h i h0, h0]
      simp
    · have h1 : 0 < g i x := (hx.1 i).lt_of_ne' h0
      have h2 : ∀ u : E, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ g i (x + t • u) := fun u => by
        have h3 : Continuous fun t : ℝ => g i x + t * (g i).linear u := by fun_prop
        have h4 := h3.tendsto 0
        simp only [zero_mul, add_zero] at h4
        refine ((h4.mono_left nhdsWithin_le_nhds).eventually_const_lt h1).mono fun t ht => ?_
        rw [map_add_smul]
        exact ht.le
      exact (h2 _).and (h2 _)
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  have h1 := (mem_extremePoints.1 hx).2 _ (fun i => (ht i).1) _ (fun i => (ht i).2)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have h2 := h1.1
  rw [add_eq_left, smul_eq_zero, sub_eq_zero] at h2
  exact h2.elim ht0.ne' fun h => hne h.symm

/-- **In the plane two different lines** through a point `p` of a convex set `X` that do not meet
the interior of `X` only pass through a vertex of `X`. The lines are given as the zero sets of
affine forms. -/
theorem mem_extremePoints_of_two_lines (hd : finrank ℝ E = 2) {X : Set E} (hX : Convex ℝ X)
    (hi : (interior X).Nonempty) {g g' : E →ᵃ[ℝ] ℝ} (hg : ∀ x ∈ interior X, g x ≠ 0)
    (hg' : ∀ x ∈ interior X, g' x ≠ 0) (hne : {x | g x = 0} ≠ {x | g' x = 0}) {p : E} (hp : p ∈ X)
    (h0 : g p = 0) (h0' : g' p = 0) : p ∈ X.extremePoints ℝ := by
  obtain ⟨z, hz⟩ := hi
  -- a line through `p` contains every segment in `X` through `p`
  have key : ∀ g : E →ᵃ[ℝ] ℝ, (∀ x ∈ interior X, g x ≠ 0) → g p = 0 → ∀ a ∈ X, ∀ b ∈ X,
      p ∈ openSegment ℝ a b → g a = 0 ∧ g b = 0 := by
    rintro g hg h0 a ha b hb ⟨s, t, hs, ht, hst, rfl⟩
    rw [Convex.combo_affine_apply hst, smul_eq_mul, smul_eq_mul] at h0
    rcases forall_nonneg_or_forall_nonpos hX ⟨z, hz⟩ hg with h | h
    · have h1 := mul_nonneg hs.le (h a ha)
      have h2 := mul_nonneg ht.le (h b hb)
      exact ⟨(mul_eq_zero.1 (by linarith : s * g a = 0)).resolve_left hs.ne',
        (mul_eq_zero.1 (by linarith : t * g b = 0)).resolve_left ht.ne'⟩
    · have h1 := mul_nonneg hs.le (neg_nonneg.2 (h a ha))
      have h2 := mul_nonneg ht.le (neg_nonneg.2 (h b hb))
      exact ⟨(mul_eq_zero.1 (by linarith : s * g a = 0)).resolve_left hs.ne',
        (mul_eq_zero.1 (by linarith : t * g b = 0)).resolve_left ht.ne'⟩
  rw [mem_extremePoints]
  refine ⟨hp, fun a ha b hb hab => ?_⟩
  obtain ⟨h1, h2⟩ := key g hg h0 a ha b hb hab
  obtain ⟨h1', h2'⟩ := key g' hg' h0' a ha b hb hab
  suffices h : ∀ a, g a = 0 → g' a = 0 → a = p from ⟨h a h1 h1', h b h2 h2'⟩
  intro a h1 h1'
  by_contra hap
  -- the kernels of both linear parts are spanned by `a - p`
  have hap' : a - p ≠ 0 := sub_ne_zero.2 hap
  have hker : ∀ g : E →ᵃ[ℝ] ℝ, (∀ x ∈ interior X, g x ≠ 0) → g p = 0 → g a = 0 →
      LinearMap.ker g.linear = Submodule.span ℝ {a - p} := by
    intro g hg h0 h1
    have h3 : g.linear ≠ 0 := fun h3 => hg z hz (by
      have h4 := linear_sub g z p
      rw [h3, h0, sub_zero] at h4
      exact h4.symm)
    refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, linear_sub, h1, h0, sub_zero]
    · rw [finrank_span_singleton hap']
      have h4 := LinearMap.finrank_range_add_finrank_ker g.linear
      have h5 : 0 < finrank ℝ (LinearMap.range g.linear) := by
        have : Nontrivial (LinearMap.range g.linear) := by
          rwa [Submodule.nontrivial_iff_ne_bot, Ne, LinearMap.range_eq_bot]
        exact finrank_pos
      omega
  refine hne ?_
  have h3 := (hker g hg h0 h1).trans (hker g' hg' h0' h1').symm
  ext x
  have h4 := congrArg (fun S : Submodule ℝ E => x - p ∈ S) h3
  simp only [LinearMap.mem_ker, linear_sub, h0, h0', sub_zero, eq_iff_iff] at h4
  exact h4

end Polyhedra

/-! ### Generalized simplices -/

namespace IsGeneralizedSimplex

theorem univ : IsGeneralizedSimplex (Set.univ : Set E) :=
  ⟨fun _ => 0, by simp⟩

/-- Simplices are generalized simplices. -/
theorem of_affineBasis (b : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E) :
    IsGeneralizedSimplex (convexHull ℝ (Set.range b)) :=
  ⟨b.coord, b.convexHull_eq_nonneg_coord⟩

variable {X : Set E}

theorem convex (h : IsGeneralizedSimplex X) : Convex ℝ X := by
  obtain ⟨g, rfl⟩ := h
  exact convex_setOf_nonneg g

variable [FiniteDimensional ℝ E]

theorem isClosed (h : IsGeneralizedSimplex X) : IsClosed X := by
  obtain ⟨g, rfl⟩ := h
  exact isClosed_setOf_nonneg g

/-- A generalized simplex with interior points can be described by forms that do not vanish
everywhere, and the interior is given by the strict inequalities. -/
theorem exists_interior_eq (h : IsGeneralizedSimplex X) :
    ∃ g : Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ, (∀ i, ∃ x, g i x ≠ 0) ∧
      X = {x | ∀ i, 0 ≤ g i x} ∧ interior X = {x | ∀ i, 0 < g i x} := by
  classical
  obtain ⟨g, rfl⟩ := h
  let g' : Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ := fun i =>
    if ∃ x, g i x ≠ 0 then g i else AffineMap.const ℝ E 1
  have h1 : ∀ i, ∃ x, g' i x ≠ 0 := fun i => by
    by_cases h : ∃ x, g i x ≠ 0
    · simp [g', h]
    · exact ⟨0, by simp [g', h]⟩
  have h2 : {x | ∀ i, 0 ≤ g i x} = {x | ∀ i, 0 ≤ g' i x} := by
    ext x
    refine forall_congr' fun i => ?_
    by_cases h : ∃ x, g i x ≠ 0
    · simp [g', h]
    · push Not at h
      simp [g', h]
  exact ⟨g', h1, h2, h2 ▸ interior_setOf_nonneg h1⟩

/-- **A generalized simplex has at most `d + 1` vertices.** -/
theorem encard_extremePoints_le (h : IsGeneralizedSimplex X) :
    (X.extremePoints ℝ).encard ≤ finrank ℝ E + 1 := by
  classical
  obtain ⟨g, rfl⟩ := h
  -- at least `d` inequalities are equations at a vertex
  have h1 : ∀ x ∈ {x | ∀ i, 0 ≤ g i x}.extremePoints ℝ,
      finrank ℝ E ≤ (Finset.univ.filter fun i => g i x = 0).card := by
    intro x hx
    by_contra! hlt
    let s := Finset.univ.filter fun i => g i x = 0
    let L : E →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun i => (g i).linear
    have h2 : LinearMap.ker L ≠ ⊥ := by
      refine LinearMap.ker_ne_bot_of_finrank_lt ?_
      simpa using hlt
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    refine hu0 ?_
    have h3 := eq_of_mem_extremePoints hx (y := x + u) fun i hi => by
      have h4 : (g i).linear u = 0 :=
        congrFun (LinearMap.mem_ker.1 hu) ⟨i, Finset.mem_filter_univ i |>.2 hi⟩
      have h5 := map_add_smul (g i) x u 1
      rw [one_smul, h4, hi, mul_zero, add_zero] at h5
      exact h5
    exact left_eq_add.1 h3
  -- a vertex is determined by an inequality that is strict
  have h2 : ∀ x : E, ∃ i, x ∈ {x | ∀ i, 0 ≤ g i x}.extremePoints ℝ → ∀ j ≠ i, g j x = 0 := by
    intro x
    by_cases hx : ∃ i, g i x ≠ 0
    · obtain ⟨i, hi⟩ := hx
      refine ⟨i, fun hx j hj => ?_⟩
      by_contra hj0
      have h3 := h1 x hx
      have h4 : (Finset.univ.filter fun i => g i x = 0) ⊆ (Finset.univ.erase i).erase j := by
        intro k hk
        have hk := (Finset.mem_filter_univ k).1 hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hj0 (h ▸ hk), fun h => hi (h ▸ hk)⟩
      have h5 := Finset.card_le_card h4
      rw [Finset.card_erase_of_mem (by simp [hj]), Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin] at h5
      have h6 : 0 < finrank ℝ E := by
        by_contra! h0
        exact hj (Fin.ext (by have := i.2; have := j.2; omega))
      omega
    · push Not at hx
      exact ⟨0, fun _ j _ => hx j⟩
  choose c hc using h2
  have h3 : Set.InjOn c ({x | ∀ i, 0 ≤ g i x}.extremePoints ℝ) := by
    intro x hx y hy hxy
    by_cases h0 : g (c x) y = 0
    · refine eq_of_mem_extremePoints hx fun i _ => ?_
      by_cases hi : i = c x
      · rw [hi, h0]
      · exact hc y hy i (hxy ▸ hi)
    · refine (eq_of_mem_extremePoints hy fun i hi => ?_).symm
      exact hc x hx i fun h => h0 (h ▸ hi)
  calc _ = (c '' _).encard := h3.encard_image.symm
    _ ≤ (Set.univ : Set (Fin (finrank ℝ E + 1))).encard := Set.encard_le_encard (Set.subset_univ _)
    _ = _ := by simp

end IsGeneralizedSimplex

/-! ### Cuttings -/

namespace IsCutting

variable {ι : Type*} {H : ι → Set E} {V : Finset ι} {r : ℝ} {𝒞 : Finset (Set E)}

/-- For `r ≤ 1` the whole space is a cutting with one member. -/
theorem singleton_univ (H : ι → Set E) (V : Finset ι) (h0 : 0 < r) (hr : r ≤ 1) :
    IsCutting H V r {Set.univ} where
  isGeneralizedSimplex Δ hΔ := by
    rw [Finset.mem_singleton.1 hΔ]
    exact .univ
  interior_nonempty Δ hΔ := by
    rw [Finset.mem_singleton.1 hΔ, interior_univ]
    exact Set.univ_nonempty
  exists_mem x := ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ x⟩
  card_le Δ _ := by
    have h1 : (meetingInterior H V Δ).card ≤ V.card :=
      Finset.card_le_card fun i hi => (mem_meetingInterior.1 hi).1
    exact (Nat.cast_le.2 h1).trans (le_div_self (Nat.cast_nonneg _) h0 hr)

/-- A cutting for `H i`, `i ∈ V`, remains a cutting if `r` is replaced by a smaller number. -/
theorem mono (h : IsCutting H V r 𝒞) {r' : ℝ} (h0 : 0 < r') (hr : r' ≤ r) :
    IsCutting H V r' 𝒞 :=
  ⟨h.1, h.2, h.3, fun Δ hΔ => (h.4 Δ hΔ).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) h0 hr)⟩

variable [FiniteDimensional ℝ E]

/-- **The number of vertices** of the members of a cutting with `t` members is at most
`(d + 1) t`. -/
theorem ncard_vertices_le (h : IsCutting H V r 𝒞) :
    (⋃ Δ ∈ 𝒞, Set.extremePoints ℝ Δ).Finite ∧
      (⋃ Δ ∈ 𝒞, Set.extremePoints ℝ Δ).ncard ≤ (finrank ℝ E + 1) * 𝒞.card := by
  have h1 : ∀ Δ ∈ 𝒞, (Set.extremePoints ℝ Δ).Finite ∧
      (Set.extremePoints ℝ Δ).ncard ≤ finrank ℝ E + 1 := fun Δ hΔ => by
    rw [← Set.encard_le_coe_iff_finite_ncard_le]
    exact_mod_cast (h.1 Δ hΔ).encard_extremePoints_le
  refine ⟨𝒞.finite_toSet.biUnion fun Δ hΔ => (h1 Δ hΔ).1, ?_⟩
  calc _ ≤ ∑ Δ ∈ 𝒞, (Set.extremePoints ℝ Δ).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _Δ ∈ 𝒞, (finrank ℝ E + 1) := Finset.sum_le_sum fun Δ hΔ => (h1 Δ hΔ).2
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The sides of a cutting**: for a cutting with `t` members there are at most `(d + 1) t`
hyperplanes, such that every connected set that avoids them is contained in the interior of one
member. In particular, a point outside of these hyperplanes lies in the interior of a member. -/
theorem exists_sides (h : IsCutting H V r 𝒞) : ∃ s : Finset (E →ᵃ[ℝ] ℝ),
    s.card ≤ (finrank ℝ E + 1) * 𝒞.card ∧ (∀ g ∈ s, ∃ x, g x ≠ 0) ∧
      ∀ C : Set E, IsPreconnected C → C.Nonempty → (∀ g ∈ s, ∀ x ∈ C, g x ≠ 0) →
        ∃ Δ ∈ 𝒞, C ⊆ interior Δ := by
  classical
  choose g hg hX hint using fun Δ : 𝒞 => (h.1 Δ.1 Δ.2).exists_interior_eq
  refine ⟨𝒞.attach.biUnion fun Δ => Finset.univ.image (g Δ), ?_, ?_, ?_⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ (finrank ℝ E + 1) fun Δ _ => ?_).trans_eq ?_
    · exact Finset.card_image_le.trans_eq (by simp)
    · rw [Finset.card_attach, mul_comm]
  · intro f hf
    obtain ⟨Δ, -, hf⟩ := Finset.mem_biUnion.1 hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
    exact hg Δ i
  · rintro C hC ⟨x, hx⟩ h1
    obtain ⟨Δ, hΔ, hxΔ⟩ := h.exists_mem x
    refine ⟨Δ, hΔ, fun y hy => ?_⟩
    have hxΔ : x ∈ {x | ∀ i, 0 ≤ g ⟨Δ, hΔ⟩ i x} := (hX ⟨Δ, hΔ⟩) ▸ hxΔ
    rw [hint ⟨Δ, hΔ⟩]
    intro i
    have h2 : ∀ z ∈ C, g ⟨Δ, hΔ⟩ i z ≠ 0 := h1 _ (Finset.mem_biUnion.2
      ⟨⟨Δ, hΔ⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    by_contra! h3
    obtain ⟨z, hz, hz0⟩ := hC.intermediate_value hy hx
      (g ⟨Δ, hΔ⟩ i).continuous_of_finiteDimensional.continuousOn ⟨h3, hxΔ i⟩
    exact h2 z hz hz0

/-- **A connected set that meets many hyperplanes meets a side**: for a `1/r`-cutting with `t`
members there are at most `(d + 1) t` hyperplanes, such that every connected set that meets more
than `|V| / r` of the sets `H i`, `i ∈ V`, meets one of these hyperplanes. -/
theorem exists_sides_of_lt_card (h : IsCutting H V r 𝒞) : ∃ s : Finset (E →ᵃ[ℝ] ℝ),
    s.card ≤ (finrank ℝ E + 1) * 𝒞.card ∧ (∀ g ∈ s, ∃ x, g x ≠ 0) ∧
      ∀ C : Set E, IsPreconnected C → ∀ I ⊆ V, (∀ i ∈ I, (H i ∩ C).Nonempty) →
        (V.card / r : ℝ) < I.card → ∃ g ∈ s, ∃ x ∈ C, g x = 0 := by
  classical
  obtain ⟨s, h1, h2, h3⟩ := h.exists_sides
  refine ⟨s, h1, h2, fun C hC I hI hIC hlt => ?_⟩
  have key : ∀ Δ ∈ 𝒞, ¬C ⊆ interior Δ := fun Δ hΔ hsub => by
    refine absurd (h.card_le Δ hΔ) (not_le.2 (hlt.trans_le (Nat.cast_le.2 ?_)))
    exact Finset.card_le_card fun i hi => mem_meetingInterior.2
      ⟨hI hi, (hIC i hi).mono (Set.inter_subset_inter_right _ hsub)⟩
  by_contra! hcon
  rcases C.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨Δ, hΔ, -⟩ := h.exists_mem 0
    exact key Δ hΔ (Set.empty_subset _)
  · obtain ⟨Δ, hΔ, hsub⟩ := h3 C hC hne hcon
    exact key Δ hΔ hsub

end IsCutting

end TopComb.Cuttings
