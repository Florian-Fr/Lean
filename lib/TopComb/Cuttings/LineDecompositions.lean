module

public import TopComb.Cuttings.LinesTouchingLevels

@[expose] public section

/-!
# The vertical decomposition of an arrangement of lines

For a finite set `S` of lines vertical segments are drawn from each vertex of the arrangement
upwards and downwards until they meet another line, or to infinity. The closures of the components
of the rest of the plane are generalized trapezoids. They are the regions for the system of all
levels of the arrangement, since the union of the levels is the union of the lines, and the vertices
of the arrangement are the turns of the levels.

## Main definitions

* `lineUnion l S`, `lineVertices l S`: the union and the vertices of the lines `l i`, `i ∈ S`.
* `lineDecomposition l S`: **the vertical decomposition of the lines**.

## Main results

* `exists_eq_trapezoid_of_mem_lineDecomposition`: **the regions are trapezoids** whose lower and
  upper sides lie on lines of `S`, and whose vertical sides contain vertices on these lines.
* `ncard_lineDecomposition_le`: **at most `3 C(s, 2) + s + 1` trapezoids** for `s` lines.
* `exists_mem_lineDecomposition`, `pairwiseDisjoint_lineDecomposition`: the trapezoids cover the
  plane and have disjoint interiors.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 156–158.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets

namespace TopComb.Cuttings

variable {ι : Type*} {l : ι → ℝ × ℝ} {S : Finset ι}

/-- The union of the lines `l i`, `i ∈ S`. -/
def lineUnion (l : ι → ℝ × ℝ) (S : Finset ι) : Set (ℝ × ℝ) :=
  {p | ∃ i ∈ S, lineHeight (l i) p.1 = p.2}

/-- The vertices of the arrangement of the lines `l i`, `i ∈ S`: the common points of two different
lines. -/
def lineVertices (l : ι → ℝ × ℝ) (S : Finset ι) : Set (ℝ × ℝ) :=
  {p | ∃ i ∈ S, ∃ j ∈ S, l i ≠ l j ∧ lineHeight (l i) p.1 = p.2 ∧ lineHeight (l j) p.1 = p.2}

/-- **The vertical decomposition of the arrangement** of the lines `l i`, `i ∈ S`: the closures of
the components of the complement of the lines and of the vertical segments that are drawn from the
vertices upwards and downwards to the next line, or to infinity. -/
def lineDecomposition (l : ι → ℝ × ℝ) (S : Finset ι) : Set (Set (ℝ × ℝ)) :=
  verticalDecomposition (lineUnion l S) (lineVertices l S)

/-- **The system of all levels** of finitely many lines. -/
def levelChains [Fintype ι] (l : ι → ℝ × ℝ) : ChainSystem where
  m := Fintype.card ι
  φ := lineLevel l
  N := turns l
  mono _ _ hij hj := lineLevel_mono hij hj
  continuous _ hi := continuous_lineLevel hi
  exists_line _ _ _ hx := by
    rwa [mem_turns, not_not] at hx

theorem carrier_levelChains [Fintype ι] (l : ι → ℝ × ℝ) :
    (levelChains l).carrier = lineUnion l Finset.univ := by
  ext p
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨i, hi⟩ := exists_lineHeight_eq_lineLevel (l := l) hk p.1
    exact ⟨i, Finset.mem_univ i, hi.trans h⟩
  · rintro ⟨i, -, h⟩
    obtain ⟨k, hk, hk'⟩ := exists_lineLevel_eq l i p.1
    exact ⟨k, hk, hk'.trans h⟩

/-- **The vertices of the arrangement are the turns of the levels.** The lowest level through a
vertex turns there. -/
theorem vertices_levelChains [Fintype ι] (l : ι → ℝ × ℝ) :
    (levelChains l).vertices = lineVertices l Finset.univ := by
  classical
  ext p
  constructor
  · rintro ⟨k, hk, hx, h⟩
    obtain ⟨i, j, -, -, h1, h2, h3⟩ := exists_sides l hk p.1
    exact ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, h3.1 (mem_turns_iff_mem_turnSet.1 hx),
      h1.trans h, h2.trans h⟩
  · rintro ⟨i, -, j, -, hij, hi, hj⟩
    -- the lowest level through the point
    have h1 : (Finset.univ.filter fun m => lineHeight (l m) p.1 < p.2).card <
        (Finset.univ.filter fun m => lineHeight (l m) p.1 ≤ p.2).card := by
      refine Finset.card_lt_card ⟨Finset.monotone_filter_right _ fun m _ hm => le_of_lt hm,
        fun h => ?_⟩
      have h2 := h (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi.le⟩)
      exact (Finset.mem_filter.1 h2).2.ne hi
    set k := (Finset.univ.filter fun m => lineHeight (l m) p.1 < p.2).card with hkdef
    have hk : k < Fintype.card ι := h1.trans_le (Finset.card_le_univ _)
    have hkp : lineLevel l k p.1 = p.2 := (lineLevel_eq_iff hk).2 ⟨hkdef.ge, h1⟩
    refine ⟨k, hk, mem_turns.2 ?_, hkp⟩
    rintro ⟨ℓ, hℓ⟩
    -- close to the point the level lies below each line through the point
    have key : ∀ i, lineHeight (l i) p.1 = p.2 → ℓ = l i := by
      intro i hi
      have h2 : ∀ᶠ z in 𝓝 p.1, ∀ m, lineHeight (l m) p.1 < p.2 →
          lineHeight (l m) z < lineHeight (l i) z := eventually_all.2 fun m => by
        by_cases hm : lineHeight (l m) p.1 < p.2
        · filter_upwards [(continuous_lineHeight (l m)).continuousAt.eventually_lt
            (continuous_lineHeight (l i)).continuousAt (hm.trans_eq hi.symm)] with z hz _ using hz
        · exact .of_forall fun _ h => absurd h hm
      have h3 : ∀ᶠ z in 𝓝 p.1, lineHeight ℓ z ≤ lineHeight (l i) z := by
        filter_upwards [h2, hℓ] with z hz hz'
        rw [← hz', lineLevel_le_iff hk]
        have h4 : i ∉ Finset.univ.filter fun m => lineHeight (l m) p.1 < p.2 := by
          simp [hi]
        rw [← Nat.succ_le_iff, hkdef, Nat.succ_eq_add_one, ← Finset.card_insert_of_notMem h4]
        refine Finset.card_le_card fun m hm => ?_
        rw [Finset.mem_filter_univ]
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact le_rfl
        · exact (hz m (Finset.mem_filter.1 hm).2).le
      have h4 : lineHeight ℓ p.1 = lineHeight (l i) p.1 := by
        rw [← hℓ.self_of_nhds, hkp, hi]
      by_contra hne
      obtain ⟨z, h5, h6⟩ := ((h3.filter_mono (nhdsWithin_le_nhds (s := Iio p.1))).and
        (eventually_mem_nhdsWithin)).exists
      obtain ⟨w, h7, h8⟩ := ((h3.filter_mono (nhdsWithin_le_nhds (s := Ioi p.1))).and
        (eventually_mem_nhdsWithin)).exists
      have h6 : z < p.1 := h6
      have h8 : p.1 < w := h8
      have h9 := fst_ne_of_lineHeight_eq hne h4
      simp only [lineHeight] at h4 h5 h7
      rcases lt_or_gt_of_ne h9 with h10 | h10 <;> nlinarith
    exact hij ((key i hi).symm.trans (key j hj))

/-- The vertical decomposition of lines is the decomposition for the system of the levels. -/
theorem lineDecomposition_univ [Fintype ι] (l : ι → ℝ × ℝ) :
    lineDecomposition l Finset.univ = (levelChains l).decomposition := by
  rw [ChainSystem.decomposition, carrier_levelChains, vertices_levelChains, lineDecomposition]

theorem lineDecomposition_eq (l : ι → ℝ × ℝ) (S : Finset ι) :
    lineDecomposition l S = (levelChains fun i : S => l i).decomposition := by
  rw [← lineDecomposition_univ, lineDecomposition, lineDecomposition]
  congr 1
  · ext p
    simp [lineUnion]
  · ext p
    constructor
    · rintro ⟨i, hi, j, hj, h⟩
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, ⟨j, hj⟩, Finset.mem_univ _, h⟩
    · rintro ⟨i, -, j, -, h⟩
      exact ⟨i, i.2, j, j.2, h⟩

theorem finite_lineDecomposition (l : ι → ℝ × ℝ) (S : Finset ι) :
    (lineDecomposition l S).Finite := by
  rw [lineDecomposition_eq]
  exact ChainSystem.finite_decomposition _

/-- **The trapezoids cover the plane.** -/
theorem exists_mem_lineDecomposition (l : ι → ℝ × ℝ) (S : Finset ι) (p : ℝ × ℝ) :
    ∃ Δ ∈ lineDecomposition l S, p ∈ Δ := by
  rw [lineDecomposition_eq]
  exact ChainSystem.exists_mem_decomposition _ p

/-- **Different trapezoids have disjoint interiors.** -/
theorem pairwiseDisjoint_lineDecomposition (l : ι → ℝ × ℝ) (S : Finset ι) :
    (lineDecomposition l S).PairwiseDisjoint interior := by
  rw [lineDecomposition_eq]
  exact ChainSystem.pairwiseDisjoint_decomposition _

/-! ### The description of the trapezoids -/

/-- **The data of a trapezoid** `Δ` in the vertical decomposition of the lines `l i`, `i ∈ S`: the
abscissas `L`, `R` of the vertical sides and the lines `g`, `h` of the lower and the upper side.
Each of them may be missing. -/
structure IsTrapezoidOf (l : ι → ℝ × ℝ) (S : Finset ι) (Δ : Set (ℝ × ℝ)) (L R : Option ℝ)
    (g h : Option ι) : Prop where
  /-- The lower side lies on a line of `S`. -/
  mem_lower : ∀ i ∈ g, i ∈ S
  /-- The upper side lies on a line of `S`. -/
  mem_upper : ∀ i ∈ h, i ∈ S
  /-- The region is the trapezoid with the given sides. -/
  eq_trapezoid : Δ = trapezoid L R (g.map l) (h.map l)
  /-- The open trapezoid is not empty. -/
  nonempty : (openTrapezoid L R (g.map l) (h.map l)).Nonempty
  /-- Between the vertical sides the lower side lies strictly below the upper side. -/
  lt : ∀ i ∈ g, ∀ j ∈ h, ∀ x ∈ ChainSystem.between L R, lineHeight (l i) x < lineHeight (l j) x
  /-- A vertical side contains a vertex on the line of the lower or the upper side. -/
  exists_vertex : ∀ c, (c ∈ L ∨ c ∈ R) → ∃ i, (i ∈ g ∨ i ∈ h) ∧ ∃ j ∈ S, l i ≠ l j ∧
    lineHeight (l i) c = lineHeight (l j) c
  /-- The lines of `S` do not meet the interior. -/
  notMem_interior : ∀ i ∈ S, ∀ p ∈ openTrapezoid L R (g.map l) (h.map l),
    lineHeight (l i) p.1 ≠ p.2

/-- An end of the interval `between L R` is a limit of points of the interval. -/
theorem mem_closure_between {L R : Option ℝ} {x₀ c : ℝ} (hx₀ : x₀ ∈ ChainSystem.between L R)
    (hc : c ∈ L ∨ c ∈ R) : c ∈ closure (ChainSystem.between L R) := by
  rcases hc with hc | hc
  · have h1 := hx₀.1 c hc
    have h2 : Ioo c x₀ ⊆ ChainSystem.between L R := fun x hx =>
      ⟨fun a ha => Option.mem_unique hc ha ▸ hx.1, fun a ha => hx.2.trans (hx₀.2 a ha)⟩
    refine closure_mono h2 ?_
    rw [closure_Ioo h1.ne]
    exact left_mem_Icc.2 h1.le
  · have h1 := hx₀.2 c hc
    have h2 : Ioo x₀ c ⊆ ChainSystem.between L R := fun x hx =>
      ⟨fun a ha => (hx₀.1 a ha).trans hx.1, fun a ha => Option.mem_unique hc ha ▸ hx.2⟩
    refine closure_mono h2 ?_
    rw [closure_Ioo h1.ne]
    exact right_mem_Icc.2 h1.le

/-- **The regions of the vertical decomposition of lines are generalized trapezoids.** -/
theorem exists_eq_trapezoid_of_mem_lineDecomposition {Δ : Set (ℝ × ℝ)}
    (hΔ : Δ ∈ lineDecomposition l S) : ∃ L R g h, IsTrapezoidOf l S Δ L R g h := by
  classical
  rw [lineDecomposition_eq] at hΔ
  set C := levelChains fun i : S => l i with hC
  have hm : C.m = Fintype.card S := rfl
  obtain ⟨s, hs, L, R, g, h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    ChainSystem.exists_eq_trapezoid hΔ
  obtain ⟨p₀, hp₀⟩ := h3
  have hx₀ : p₀.1 ∈ ChainSystem.between L R := ⟨hp₀.1, hp₀.2.1⟩
  have hstrip := h4 p₀ (h2 ▸ hp₀)
  -- the lines of the lower and the upper side
  have hline : ∀ k < C.m, ∀ ℓ, p₀.1 ∉ C.N k → C.φ k =ᶠ[𝓝 p₀.1] lineHeight ℓ → ∃ i ∈ S, l i = ℓ := by
    intro k hk ℓ hN hℓ
    obtain ⟨i, hi⟩ := exists_eventuallyEq_of_notMem_turns (l := fun i : S => l i) hk hN
    exact ⟨i, i.2, eq_of_lineHeight_eventuallyEq (hi.symm.trans hℓ)⟩
  obtain ⟨g', hg', rfl⟩ : ∃ g' : Option ι, (∀ i ∈ g', i ∈ S) ∧ g = g'.map l := by
    cases g with
    | none => exact ⟨none, by simp, rfl⟩
    | some ℓ =>
      have h12 : s ≠ 0 := fun h0 => by simpa using h8.2 h0
      obtain ⟨i, hi, rfl⟩ := hline (s - 1) (by omega) ℓ (fun h => h7 _ hx₀ (by
        simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h12)] using
          ChainSystem.mem_cuts_succ (C := C) (by omega) h)) (h10 ℓ rfl (s - 1) (by omega) _ hx₀)
      exact ⟨some i, by simpa using hi, rfl⟩
  obtain ⟨h', hh', rfl⟩ : ∃ h' : Option ι, (∀ i ∈ h', i ∈ S) ∧ h = h'.map l := by
    cases h with
    | none => exact ⟨none, by simp, rfl⟩
    | some ℓ =>
      have h12 : s ≠ C.m := fun h0 => by simpa using h9.2 h0
      obtain ⟨i, hi, rfl⟩ := hline s (by omega) ℓ (fun h => h7 _ hx₀
        (ChainSystem.mem_cuts_of_lt (by omega) h)) (h11 ℓ rfl _ hx₀)
      exact ⟨some i, by simpa using hi, rfl⟩
  have hV : C.vertices = lineVertices (fun i : S => l i) Finset.univ := vertices_levelChains _
  -- the chains and the lines agree up to the vertical sides
  have hlow : ∀ i ∈ g', ∀ j, j + 1 = s → ∀ x ∈ closure (ChainSystem.between L R),
      C.φ j x = lineHeight (l i) x := fun i hi j hj x hx =>
    EqOn.closure (fun z hz => (h10 (l i) (Option.mem_map_of_mem l hi) j hj z hz).self_of_nhds)
      (C.continuous j (by omega)) (continuous_lineHeight _) hx
  have hup : ∀ i ∈ h', ∀ x ∈ closure (ChainSystem.between L R),
      C.φ s x = lineHeight (l i) x := fun i hi x hx => by
    have h12 : s ≠ C.m := fun h0 => by
      have h13 := h9.2 h0
      rw [Option.map_eq_none_iff] at h13
      simp [h13] at hi
    exact EqOn.closure (fun z hz => (h11 (l i) (Option.mem_map_of_mem l hi) z hz).self_of_nhds)
      (C.continuous s (by omega)) (continuous_lineHeight _) hx
  have hgs : ∀ i ∈ g', ∃ j, j + 1 = s := fun i hi => by
    refine ⟨s - 1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)⟩
    have h13 := h8.2 h0
    rw [Option.map_eq_none_iff] at h13
    simp [h13] at hi
  refine ⟨L, R, g', h', hg', hh', h1, ⟨p₀, hp₀⟩, ?_, ?_, ?_⟩
  · intro i hi j hj x hx
    obtain ⟨a, ha⟩ := hgs i hi
    have h12 := hlow i hi a ha x (subset_closure hx)
    have h13 := hup j hj x (subset_closure hx)
    have hsm : s < C.m := hs.lt_of_ne fun h0 => by
      have h13 := h9.2 h0
      rw [Option.map_eq_none_iff] at h13
      simp [h13] at hj
    have h14 : C.φ a x ≤ C.φ s x := C.mono a s (by omega) hsm x
    rw [h12, h13] at h14
    refine h14.lt_of_ne fun h15 => h7 x hx ?_
    -- a common point is a vertex
    have h16 : l i ≠ l j := fun h => by
      have h17 := hp₀.2.2.1 (l i) (Option.mem_map_of_mem l hi)
      have h18 := hp₀.2.2.2 (l j) (Option.mem_map_of_mem l hj)
      rw [h] at h17
      exact lt_asymm h17 h18
    have h17 : (x, lineHeight (l i) x) ∈ C.vertices := by
      rw [hV]
      exact ⟨⟨i, hg' i hi⟩, Finset.mem_univ _, ⟨j, hh' j hj⟩, Finset.mem_univ _, h16, rfl, h15.symm⟩
    obtain ⟨k, hk, h18, h19⟩ := h17
    exact ChainSystem.mem_cuts.2 ⟨k, hk, h18, .inl ⟨a, ha, h19.trans h12.symm⟩⟩
  · intro c hc
    have h12 : c ∈ C.cuts s := hc.elim (h5 c) (h6 c)
    have h13 := mem_closure_between hx₀ hc
    obtain ⟨k, hk, hck, h14⟩ := ChainSystem.mem_cuts.1 h12
    have h15 : (c, C.φ k c) ∈ C.vertices := ⟨k, hk, hck, rfl⟩
    rw [hV] at h15
    obtain ⟨a, -, b, -, hab, ha, hb⟩ := h15
    -- the line of the side through the vertex
    have key : ∀ i, (i ∈ g' ∨ i ∈ h') → C.φ k c = lineHeight (l i) c → ∃ i, (i ∈ g' ∨ i ∈ h') ∧
        ∃ j ∈ S, l i ≠ l j ∧ lineHeight (l i) c = lineHeight (l j) c := by
      intro i hi h16
      by_cases h17 : l i = l a
      · exact ⟨i, hi, b, b.2, h17 ▸ hab, h16.symm.trans hb.symm⟩
      · exact ⟨i, hi, a, a.2, h17, h16.symm.trans ha.symm⟩
    rcases h14 with ⟨j, hj, h14⟩ | ⟨hsm, h14⟩
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 fun h0 : g' = none => by
        have := h8.1 (by rw [h0]; rfl)
        omega
      exact key i (.inl hi) (h14.trans (hlow i hi j hj c h13))
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 fun h0 : h' = none =>
        hsm.ne (h9.1 (by rw [h0]; rfl))
      exact key i (.inr hi) (h14.trans (hup i hi c h13))
  · intro i hi p hp h12
    have h13 := (h4 p (h2 ▸ hp)).notMem_carrier hs
    rw [hC, carrier_levelChains] at h13
    exact h13 ⟨⟨i, hi⟩, Finset.mem_univ _, h12⟩

/-! ### The number of trapezoids -/

private theorem sum_card_cuts_le [Fintype ι] (hl : Function.Injective l) :
    2 * ∑ s ∈ Finset.range (Fintype.card ι + 1), ((levelChains l).cuts s).card ≤
      3 * (Fintype.card ι * (Fintype.card ι - 1)) := by
  classical
  -- the vertices, with the lines through them
  let V : Finset (ℝ × ℝ) := ((Finset.range (Fintype.card ι)).biUnion fun k =>
    (turns l k).image fun x => (x, lineLevel l k x))
  let D : ℝ × ℝ → Finset ι := fun v => Finset.univ.filter fun i => lineHeight (l i) v.1 = v.2
  let A : ℝ × ℝ → ℕ := fun v => (Finset.univ.filter fun i => lineHeight (l i) v.1 < v.2).card
  let B : ℝ × ℝ → ℕ := fun v => (Finset.univ.filter fun i => lineHeight (l i) v.1 ≤ v.2).card
  have hAB : ∀ v, B v = A v + (D v).card := fun v => by
    have h : (Finset.univ.filter fun i => lineHeight (l i) v.1 ≤ v.2) =
        (Finset.univ.filter fun i => lineHeight (l i) v.1 < v.2) ∪ D v := by
      ext i
      simp only [Finset.mem_filter_univ, Finset.mem_union, le_iff_lt_or_eq, D]
    simp only [A, B]
    rw [h, Finset.card_union_of_disjoint]
    · rw [Finset.disjoint_left]
      intro i hi hi'
      exact (Finset.mem_filter.1 hi).2.ne (Finset.mem_filter.1 hi').2
  have hV : ∀ v ∈ V, 2 ≤ (D v).card := by
    intro v hv
    obtain ⟨k, hk, hv⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨i, j, -, -, h1, h2, h3⟩ := exists_sides l (Finset.mem_range.1 hk) x
    have h4 := h3.1 (mem_turns_iff_mem_turnSet.1 hx)
    refine Finset.one_lt_card.2 ⟨i, ?_, j, ?_, fun h => h4 (congrArg l h)⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h1⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ j, h2⟩
  -- a cut belongs to a vertex and to one of the strips next to it
  have h1 : ∑ s ∈ Finset.range (Fintype.card ι + 1), ((levelChains l).cuts s).card ≤
      ∑ v ∈ V, ((D v).card + 1) := by
    have h2 : ∀ s c, s ≤ Fintype.card ι → c ∈ (levelChains l).cuts s →
        ∃ y, (c, y) ∈ V ∧ s ∈ Finset.Icc (A (c, y)) (B (c, y)) := by
      intro s c hs hc
      obtain ⟨k, hk, hck, h3⟩ := ChainSystem.mem_cuts.1 hc
      refine ⟨lineLevel l k c, Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk,
        Finset.mem_image_of_mem _ hck⟩, ?_⟩
      rcases h3 with ⟨j, rfl, h3⟩ | ⟨hs', h3⟩
      · have hj : j < Fintype.card ι := hs
        have h4 := (lineLevel_eq_iff (l := l) hj).1 h3.symm
        exact Finset.mem_Icc.2 ⟨h4.1.trans (Nat.le_succ j), h4.2⟩
      · have h4 := (lineLevel_eq_iff (l := l) hs').1 h3.symm
        exact Finset.mem_Icc.2 ⟨h4.1, h4.2.le⟩
    choose! y hy hy' using h2
    have h3 : ∑ v ∈ V, ((D v).card + 1) = (V.sigma fun v => Finset.Icc (A v) (B v)).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Nat.card_Icc, hAB]
      omega
    rw [h3, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => ⟨(p.2, y p.1 p.2), p.1⟩) ?_ ?_
    · rintro ⟨s, c⟩ hp
      obtain ⟨hs, hc⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      have hs := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
      exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hy s c hs hc, hy' s c hs hc⟩)
    · rintro ⟨s, c⟩ - ⟨s', c'⟩ - h
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
      obtain ⟨⟨rfl, -⟩, rfl⟩ := h
      rfl
  -- two lines determine the vertex
  have h2 : ∑ v ∈ V, (D v).card * ((D v).card - 1) ≤ Fintype.card ι * (Fintype.card ι - 1) := by
    have h3 : ∀ s : Finset ι, s.card * (s.card - 1) = s.offDiag.card := fun s => by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    rw [← Finset.card_univ, h3]
    simp only [h3]
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun p hp => ?_
      obtain ⟨v, -, hp⟩ := Finset.mem_biUnion.1 hp
      exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
        (Finset.mem_offDiag.1 hp).2.2⟩
    · intro v _ w _ hvw
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨i, j⟩ hp hp'
      obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.1 hp
      obtain ⟨hi', hj', -⟩ := Finset.mem_offDiag.1 hp'
      have hi := (Finset.mem_filter.1 hi).2
      have hj := (Finset.mem_filter.1 hj).2
      have hi' := (Finset.mem_filter.1 hi').2
      have hj' := (Finset.mem_filter.1 hj').2
      have h4 : v.1 = w.1 := eq_of_lineHeight_eq (fun h => hij (hl h)) (hi.trans hj.symm)
        (hi'.trans hj'.symm)
      exact hvw (Prod.ext h4 (by rw [← hi, ← hi', h4]))
  have h3 : ∀ v ∈ V, 2 * ((D v).card + 1) ≤ 3 * ((D v).card * ((D v).card - 1)) := fun v hv => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hV v hv)
    rw [hm, show 2 + m - 1 = m + 1 by omega]
    nlinarith
  have h4 := Finset.sum_le_sum h3
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h4
  omega

/-- **The number of the trapezoids** (J. Matoušek, *Lectures on Discrete Geometry*, condition (C3)
on p. 158): the vertical decomposition of `s` different lines has at most `3 C(s, 2) + s + 1`
trapezoids. -/
theorem ncard_lineDecomposition_le (hl : Set.InjOn l S) :
    (lineDecomposition l S).ncard ≤ 3 * S.card.choose 2 + S.card + 1 := by
  rw [lineDecomposition_eq]
  have h1 := sum_card_cuts_le (l := fun i : S => l i) fun i j h => Subtype.ext (hl i.2 j.2 h)
  have h2 := (levelChains fun i : S => l i).ncard_decomposition_le
  rw [Fintype.card_coe] at h1
  change _ ≤ ∑ s ∈ Finset.range (Fintype.card S + 1), _ at h2
  rw [Fintype.card_coe, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one] at h2
  have h3 : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  omega

end TopComb.Cuttings
