module

public import TopComb.LineTransversals.Disks
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.Between

/-!
# Tight triples and three piercing lines

Three sets `A, B, C` in the plane form a tight triple if the convex hulls of `A ∪ B`, `A ∪ C` and
`B ∪ C` have a common point. This holds if some line meets all three sets.

## Main results

* `exists_piercedByLines_three`: let `F₁, …, F₆` be families of compact connected sets in the plane
  such that any three sets from three different families form a tight triple. Then one of the
  families is pierced by three lines.
* `exists_piercedByLines_three_of_finite`: for finite families the sets need not be compact.
* `exists_piercedByLinesThrough_three`: for finite families one of the lines can be prescribed to
  contain a given point outside the convex hull of all the sets.
* `piercedByLines_three_of_hasPropertyT`: a family of compact connected sets with the property
  `T(3)` is pierced by three lines.
* `exists_line_meets_third_of_hasPropertyT`: for a finite family of connected sets with the property
  `T(3)` some line meets at least a third of the members.

The results are those of D. McGinnis and S. Zerbib, *Line transversals in families of connected sets
the plane*, arXiv:2103.05565.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace TopComb.LineTransversals

open TopComb.FairDivision

/-- Three sets in the plane form a **tight triple** if the convex hulls of the three pairwise unions
have a common point. -/
def IsTightTriple (A B C : Set Plane) : Prop :=
  (convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∪ C)).Nonempty

theorem IsTightTriple.mono {A B C A' B' C' : Set Plane} (h : IsTightTriple A B C) (hA : A ⊆ A')
    (hB : B ⊆ B') (hC : C ⊆ C') : IsTightTriple A' B' C' :=
  Set.Nonempty.mono (inter_subset_inter (inter_subset_inter
    (convexHull_mono (union_subset_union hA hB)) (convexHull_mono (union_subset_union hA hC)))
    (convexHull_mono (union_subset_union hB hC))) h

theorem IsTightTriple.swap₁₂ {A B C : Set Plane} (h : IsTightTriple A B C) :
    IsTightTriple B A C := by
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨p, ⟨union_comm A B ▸ h1, h3⟩, h2⟩

theorem IsTightTriple.swap₂₃ {A B C : Set Plane} (h : IsTightTriple A B C) :
    IsTightTriple A C B := by
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨p, ⟨h2, h1⟩, union_comm B C ▸ h3⟩

/-- A triple with a repeated nonempty member is tight. -/
theorem isTightTriple_self_left {A C : Set Plane} (hA : A.Nonempty) : IsTightTriple A A C := by
  obtain ⟨p, hp⟩ := hA
  exact ⟨p, ⟨subset_convexHull ℝ _ (Or.inl hp), subset_convexHull ℝ _ (Or.inl hp)⟩,
    subset_convexHull ℝ _ (Or.inl hp)⟩

/-- Three sets with a line transversal form a tight triple. -/
theorem HasLineTransversal.isTightTriple {A B C : Set Plane}
    (h : HasLineTransversal {A, B, C}) : IsTightTriple A B C := by
  -- if `b` lies between `a` and `c`, then `b` is a common point of the three convex hulls
  have key : ∀ {A B C : Set Plane} {a b c : Plane}, a ∈ A → b ∈ B → c ∈ C → b ∈ segment ℝ a c →
      IsTightTriple A B C := by
    intro A B C a b c ha hb hc hbs
    exact ⟨b, ⟨subset_convexHull ℝ _ (Or.inr hb), segment_subset_convexHull (Or.inl ha)
      (Or.inr hc) hbs⟩, subset_convexHull ℝ _ (Or.inl hb)⟩
  obtain ⟨u, c, hu, h⟩ := h
  obtain ⟨p₁, h₁, e₁⟩ := h A (by simp)
  obtain ⟨p₂, h₂, e₂⟩ := h B (by simp)
  obtain ⟨p₃, h₃, e₃⟩ := h C (by simp)
  have hcol : Collinear ℝ {p₁, p₂, p₃} := by
    rw [collinear_iff_of_mem (p₀ := p₁) (by simp)]
    refine ⟨!₂[-u 1, u 0], ?_⟩
    have hu' : 0 < u 0 ^ 2 + u 1 ^ 2 := by
      by_contra! h0
      refine hu ?_
      ext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hp : ∀ p : Plane, ⟪u, p⟫ = c → ∃ r : ℝ, p = r • !₂[-u 1, u 0] +ᵥ p₁ := by
      intro p hp
      have h0 : u 0 * (p 0 - p₁ 0) + u 1 * (p 1 - p₁ 1) = 0 := by
        have h1 : ⟪u, p - p₁⟫ = 0 := by rw [inner_sub_right, hp, e₁, sub_self]
        simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using h1
      refine ⟨(u 0 * (p 1 - p₁ 1) - u 1 * (p 0 - p₁ 0)) / (u 0 ^ 2 + u 1 ^ 2), ?_⟩
      ext i
      fin_cases i
      · simp
        field_simp
        linear_combination u 0 * h0
      · simp
        field_simp
        linear_combination u 1 * h0
    simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨hp p₁ e₁, hp p₂ e₂, hp p₃ e₃⟩
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h <;> rw [← mem_segment_iff_wbtw] at h
  · exact key h₁ h₂ h₃ h
  · exact (key h₂ h₃ h₁ h).swap₂₃.swap₁₂
  · exact (key h₃ h₁ h₂ h).swap₁₂.swap₂₃

/-- A tight triple of finitely many sets stays tight if the sets are replaced by their
intersections with a suitable finite set. -/
theorem exists_finite_forall_isTightTriple_inter {U : Set (Set Plane)} (hU : U.Finite) :
    ∃ T : Set Plane, T.Finite ∧ ∀ A ∈ U, ∀ B ∈ U, ∀ C ∈ U, IsTightTriple A B C →
      IsTightTriple (A ∩ T) (B ∩ T) (C ∩ T) := by
  have key : ∀ q : Set Plane × Set Plane × Set Plane, ∃ T : Set Plane, T.Finite ∧
      (IsTightTriple q.1 q.2.1 q.2.2 → IsTightTriple (q.1 ∩ T) (q.2.1 ∩ T) (q.2.2 ∩ T)) := by
    rintro ⟨A, B, C⟩
    by_cases h : IsTightTriple A B C
    · obtain ⟨p, ⟨h1, h2⟩, h3⟩ := h
      rw [convexHull_eq_union_convexHull_finite_subsets] at h1 h2 h3
      obtain ⟨t₁, ht₁, h1⟩ := mem_iUnion₂.1 h1
      obtain ⟨t₂, ht₂, h2⟩ := mem_iUnion₂.1 h2
      obtain ⟨t₃, ht₃, h3⟩ := mem_iUnion₂.1 h3
      refine ⟨t₁ ∪ t₂ ∪ t₃, by simp, fun _ => ⟨p, ⟨convexHull_mono ?_ h1, convexHull_mono ?_ h2⟩,
        convexHull_mono ?_ h3⟩⟩ <;> rw [← union_inter_distrib_right]
      · exact subset_inter ht₁ fun y hy => Or.inl (Or.inl hy)
      · exact subset_inter ht₂ fun y hy => Or.inl (Or.inr hy)
      · exact subset_inter ht₃ fun y hy => Or.inr hy
    · exact ⟨∅, finite_empty, fun h' => absurd h' h⟩
  choose T hT h using key
  refine ⟨⋃ q ∈ U ×ˢ U ×ˢ U, T q, (hU.prod (hU.prod hU)).biUnion fun q _ => hT q,
    fun A hA B hB C hC hABC => ?_⟩
  have hsub : T (A, B, C) ⊆ ⋃ q ∈ U ×ˢ U ×ˢ U, T q :=
    subset_biUnion_of_mem (u := T) (show (A, B, C) ∈ U ×ˢ U ×ˢ U from ⟨hA, hB, hC⟩)
  exact (h (A, B, C) hABC).mono (inter_subset_inter_right _ hsub)
    (inter_subset_inter_right _ hsub) (inter_subset_inter_right _ hsub)

/-- The sets in the regions `0, 2, 4` and the sets in the regions `1, 3, 5` do not both form a tight
triple. -/
theorem not_isTightTriple_regions {c : Plane} {r φ : ℝ} {x : Fin (5 + 1) → ℝ}
    (hx : x ∈ simplex (Fin (5 + 1))) {S : Fin (5 + 1) → Set Plane}
    (hS : ∀ i, S i ⊆ region c r φ 3 x i) (h₀ : IsTightTriple (S 0) (S 2) (S 4))
    (h₁ : IsTightTriple (S 1) (S 3) (S 5)) : False := by
  have hadd : ∀ k p, lineFun c r φ 3 x (k + 3) p = -lineFun c r φ 3 x k p := fun k p =>
    lineFun_add (by norm_num) c r φ hx k p
  have r₀ : ∀ p ∈ S 0, 0 < lineFun c r φ 3 x 0 p ∧ lineFun c r φ 3 x 1 p < 0 := fun p hp => hS 0 hp
  have r₁ : ∀ p ∈ S 1, 0 < lineFun c r φ 3 x 1 p ∧ lineFun c r φ 3 x 2 p < 0 := fun p hp => hS 1 hp
  have r₂ : ∀ p ∈ S 2, 0 < lineFun c r φ 3 x 2 p ∧ 0 < lineFun c r φ 3 x 0 p := fun p hp => by
    have h : 0 < lineFun c r φ 3 x 2 p ∧ lineFun c r φ 3 x (0 + 3) p < 0 := hS 2 hp
    rwa [hadd, neg_lt_zero] at h
  have r₃ : ∀ p ∈ S 3, lineFun c r φ 3 x 0 p < 0 ∧ 0 < lineFun c r φ 3 x 1 p := fun p hp => by
    have h : 0 < lineFun c r φ 3 x (0 + 3) p ∧ lineFun c r φ 3 x (1 + 3) p < 0 := hS 3 hp
    rwa [hadd, hadd, neg_lt_zero, neg_pos] at h
  have r₄ : ∀ p ∈ S 4, lineFun c r φ 3 x 1 p < 0 ∧ 0 < lineFun c r φ 3 x 2 p := fun p hp => by
    have h : 0 < lineFun c r φ 3 x (1 + 3) p ∧ lineFun c r φ 3 x (2 + 3) p < 0 := hS 4 hp
    rwa [hadd, hadd, neg_lt_zero, neg_pos] at h
  have r₅ : ∀ p ∈ S 5, lineFun c r φ 3 x 2 p < 0 ∧ lineFun c r φ 3 x 0 p < 0 := fun p hp => by
    have h : 0 < lineFun c r φ 3 x (2 + 3) p ∧ lineFun c r φ 3 x (0 + 3 + 3) p < 0 := hS 5 hp
    rwa [hadd, hadd, hadd, neg_neg, neg_pos] at h
  have hmono := monotone_arcAngle φ hx
  have h6 : arcAngle φ x (3 + 3) = arcAngle φ x 0 + 2 * Real.pi := arcAngle_add_period φ hx 0
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := h₀
  obtain ⟨q, ⟨q1, q2⟩, q3⟩ := h₁
  refine not_alternating_signs (c := c) (r := r) (p := p) (q := q)
    (s₁ := arcAngle φ x 0) (t₁ := arcAngle φ x (0 + 3)) (s₂ := arcAngle φ x 1)
    (t₂ := arcAngle φ x (1 + 3)) (s₃ := arcAngle φ x 2) (t₃ := arcAngle φ x (2 + 3))
    (add_le_add (hmono (by norm_num)) (hmono (by norm_num)))
    (add_le_add (hmono (by norm_num)) (hmono (by norm_num))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : arcAngle φ x 2 ≤ arcAngle φ x (0 + 3) := hmono (by norm_num)
    have h2 : arcAngle φ x (2 + 3) ≤ arcAngle φ x (3 + 3) := hmono (by norm_num)
    linarith
  · exact convexHull_min (union_subset (fun y hy => (r₀ y hy).1) fun y hy => (r₂ y hy).2)
      (convex_chordFun_pos ..) p1
  · exact convexHull_min (union_subset (fun y hy => (r₀ y hy).2) fun y hy => (r₄ y hy).1)
      (convex_chordFun_neg ..) p2
  · exact convexHull_min (union_subset (fun y hy => (r₂ y hy).1) fun y hy => (r₄ y hy).2)
      (convex_chordFun_pos ..) p3
  · exact convexHull_min (union_subset (fun y hy => (r₃ y hy).1) fun y hy => (r₅ y hy).2)
      (convex_chordFun_neg ..) q3
  · exact convexHull_min (union_subset (fun y hy => (r₁ y hy).1) fun y hy => (r₃ y hy).2)
      (convex_chordFun_pos ..) q1
  · exact convexHull_min (union_subset (fun y hy => (r₁ y hy).2) fun y hy => (r₅ y hy).1)
      (convex_chordFun_neg ..) q2

/-- The hypothesis for increasing triples of indices gives it for all triples of distinct
indices. -/
theorem isTightTriple_of_ne {ι : Type*} [LinearOrder ι] {F : ι → Set (Set Plane)}
    (h : ∀ i j k, i < j → j < k → ∀ A ∈ F i, ∀ B ∈ F j, ∀ C ∈ F k, IsTightTriple A B C)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {A B C : Set Plane} (hA : A ∈ F i)
    (hB : B ∈ F j) (hC : C ∈ F k) : IsTightTriple A B C := by
  rcases hij.lt_or_gt with h1 | h1 <;> rcases hik.lt_or_gt with h2 | h2 <;>
    rcases hjk.lt_or_gt with h3 | h3
  · exact h i j k h1 h3 A hA B hB C hC
  · exact (h i k j h2 h3 A hA C hC B hB).swap₂₃
  · exact absurd (h1.trans h3) h2.not_gt
  · exact (h k i j h2 h1 C hC A hA B hB).swap₁₂.swap₂₃
  · exact (h j i k h1 h2 B hB A hA C hC).swap₁₂
  · exact absurd (h2.trans h3) h1.not_gt
  · exact (h j k i h3 h2 B hB C hC A hA).swap₂₃.swap₁₂
  · exact (h k j i h3 h1 C hC B hB A hA).swap₂₃.swap₁₂.swap₂₃

/-- For six finite families of connected sets with tight triples there is a finite set `T` such that
one of the families is pierced by three lines, one of which contains a point `q`, for every point
`q` outside the convex hull of the points of `T` in the sets of the families. -/
theorem exists_finite_forall_piercedByLinesThrough_three (F : Fin 6 → Set (Set Plane))
    (hfin : ∀ i, (F i).Finite) (hconn : ∀ i, ∀ S ∈ F i, IsConnected S)
    (htight : ∀ i j k, i < j → j < k → ∀ A ∈ F i, ∀ B ∈ F j, ∀ C ∈ F k, IsTightTriple A B C) :
    ∃ T : Set Plane, T.Finite ∧ ∀ q ∉ convexHull ℝ ((⋃ i, ⋃₀ F i) ∩ T),
      ∃ i, PiercedByLinesThrough q 3 (F i) := by
  have hU : (⋃ i, F i).Finite := finite_iUnion hfin
  have hmem : ∀ {i S}, S ∈ F i → S ∈ ⋃ i, F i := fun {i S} hS => mem_iUnion.2 ⟨i, hS⟩
  obtain ⟨T₁, hT₁, h₁⟩ := exists_finite_forall_inter_nonempty hU fun S hS => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hS
    exact (hconn i S hi).nonempty
  obtain ⟨T₂, hT₂, h₂⟩ := exists_finite_forall_isTightTriple_inter hU
  refine ⟨T₁ ∪ T₂, hT₁.union hT₂, fun q hq => ?_⟩
  rcases exists_piercedByLinesThrough_or_regions_inter (d := 5) (m := 3) (by norm_num) F hconn
    (hT₁.union hT₂) (fun i S hS => (h₁ S (hmem hS)).mono
      (inter_subset_inter_right S subset_union_left)) hq with h | ⟨c, r, φ, x, hx, τ, h⟩
  · exact h
  choose S hS hreg using h
  have key : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → IsTightTriple (convexHull ℝ (S i ∩ (T₁ ∪ T₂)))
      (convexHull ℝ (S j ∩ (T₁ ∪ T₂))) (convexHull ℝ (S k ∩ (T₁ ∪ T₂))) := by
    intro i j k hij hik hjk
    have hs : ∀ A : Set Plane, A ∩ T₂ ⊆ convexHull ℝ (A ∩ (T₁ ∪ T₂)) := fun A =>
      (inter_subset_inter_right A subset_union_right).trans (subset_convexHull ℝ _)
    exact (h₂ _ (hmem (hS i)) _ (hmem (hS j)) _ (hmem (hS k)) (isTightTriple_of_ne htight
      (τ.injective.ne hij) (τ.injective.ne hik) (τ.injective.ne hjk) (hS i) (hS j) (hS k))).mono
        (hs _) (hs _) (hs _)
  exact (not_isTightTriple_regions hx (S := fun i => convexHull ℝ (S i ∩ (T₁ ∪ T₂))) hreg
    (key 0 2 4 (by decide) (by decide) (by decide))
    (key 1 3 5 (by decide) (by decide) (by decide))).elim

/-- Let `F₁, …, F₆` be finite families of connected sets in the plane such that any three sets from
three different families form a tight triple. For every point `q` outside the convex hull of the
union of all the sets, one of the families is pierced by three lines, one of which contains `q`. The
remark after Theorem 1.1 in arXiv:2103.05565. -/
theorem exists_piercedByLinesThrough_three (F : Fin 6 → Set (Set Plane))
    (hfin : ∀ i, (F i).Finite) (hconn : ∀ i, ∀ S ∈ F i, IsConnected S)
    (htight : ∀ i j k, i < j → j < k → ∀ A ∈ F i, ∀ B ∈ F j, ∀ C ∈ F k, IsTightTriple A B C)
    {q : Plane} (hq : q ∉ convexHull ℝ (⋃ i, ⋃₀ F i)) :
    ∃ i, PiercedByLinesThrough q 3 (F i) := by
  obtain ⟨T, -, h⟩ := exists_finite_forall_piercedByLinesThrough_three F hfin hconn htight
  exact h q fun h' => hq (convexHull_mono inter_subset_left h')

/-- Let `F₁, …, F₆` be finite families of connected sets in the plane, not necessarily compact, such
that any three sets from three different families form a tight triple. Then one of the families is
pierced by three lines. The last remark of arXiv:2103.05565. -/
theorem exists_piercedByLines_three_of_finite (F : Fin 6 → Set (Set Plane))
    (hfin : ∀ i, (F i).Finite) (hconn : ∀ i, ∀ S ∈ F i, IsConnected S)
    (htight : ∀ i j k, i < j → j < k → ∀ A ∈ F i, ∀ B ∈ F j, ∀ C ∈ F k, IsTightTriple A B C) :
    ∃ i, PiercedByLines 3 (F i) := by
  obtain ⟨T, hT, h⟩ := exists_finite_forall_piercedByLinesThrough_three F hfin hconn htight
  obtain ⟨q, hq⟩ := exists_notMem_convexHull_of_finite
    (hT.subset (inter_subset_right (s := ⋃ i, ⋃₀ F i)))
  obtain ⟨i, hi⟩ := h q hq
  exact ⟨i, hi.piercedByLines⟩

/-- **Six families with tight triples.** Let `F₁, …, F₆` be families of compact connected sets in
the plane such that any three sets from three different families form a tight triple. Then one of
the families is pierced by three lines. Theorem 1.1 of arXiv:2103.05565. -/
theorem exists_piercedByLines_three (F : Fin 6 → Set (Set Plane))
    (hcpt : ∀ i, ∀ S ∈ F i, IsCompact S) (hconn : ∀ i, ∀ S ∈ F i, IsConnected S)
    (htight : ∀ i j k, i < j → j < k → ∀ A ∈ F i, ∀ B ∈ F j, ∀ C ∈ F k, IsTightTriple A B C) :
    ∃ i, PiercedByLines 3 (F i) :=
  exists_piercedByLines_of_finite_subfamilies hcpt fun G hGF hG =>
    exists_piercedByLines_three_of_finite G hG (fun i S hS => hconn i S (hGF i hS))
      fun i j k hij hjk A hA B hB C hC =>
        htight i j k hij hjk A (hGF i hA) B (hGF j hB) C (hGF k hC)

/-! ### One family -/

/-- In a family with the property `T(3)` any three members form a tight triple. -/
theorem HasPropertyT.isTightTriple {F : Set (Set Plane)} (h : HasPropertyT 3 F) {A B C : Set Plane}
    (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) : IsTightTriple A B C :=
  (h {A, B, C} (by simp [insert_subset_iff, hA, hB, hC]) (by
    have h1 := encard_insert_le {B, C} A
    have h2 := encard_insert_le {C} B
    rw [encard_singleton] at h2
    exact h1.trans ((add_le_add_left h2 1).trans (by norm_num)))).isTightTriple

/-- Tight triples of distinct members of a family of nonempty sets give tight triples for all
triples of members. -/
theorem isTightTriple_of_pairwise_ne {F : Set (Set Plane)} (hne : ∀ S ∈ F, S.Nonempty)
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C → IsTightTriple A B C)
    {A B C : Set Plane} (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) : IsTightTriple A B C := by
  by_cases h1 : A = B
  · subst h1
    exact isTightTriple_self_left (hne A hA)
  by_cases h2 : A = C
  · subst h2
    exact (isTightTriple_self_left (hne A hA)).swap₂₃
  by_cases h3 : B = C
  · subst h3
    exact (isTightTriple_self_left (hne B hB)).swap₂₃.swap₁₂
  exact h A hA B hB C hC h1 h2 h3

/-- A family of compact connected sets in the plane in which any three sets form a tight triple is
pierced by three lines. Theorem 1.1 of arXiv:2103.05565 for six equal families. -/
theorem piercedByLines_three_of_isTightTriple {F : Set (Set Plane)} (hcpt : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S)
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C → IsTightTriple A B C) :
    PiercedByLines 3 F := by
  obtain ⟨-, h⟩ := exists_piercedByLines_three (fun _ => F) (fun _ => hcpt) (fun _ => hconn)
    fun _ _ _ _ _ A hA B hB C hC =>
      isTightTriple_of_pairwise_ne (fun S hS => (hconn S hS).nonempty) h hA hB hC
  exact h

/-- **Three lines for the property `T(3)`.** A family of compact connected sets in the plane in
which every three members have a line transversal is pierced by three lines. This answers a question
of J. Eckhoff (1993); see arXiv:2103.05565, Section 1. -/
theorem piercedByLines_three_of_hasPropertyT {F : Set (Set Plane)} (hcpt : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S) (h : HasPropertyT 3 F) : PiercedByLines 3 F :=
  piercedByLines_three_of_isTightTriple hcpt hconn fun _ hA _ hB _ hC _ _ _ =>
    h.isTightTriple hA hB hC

/-- For a finite family of connected sets in the plane in which any three sets form a tight triple,
some line meets at least a third of the members. This improves the constant `1/8` of A. Holmsen; see
arXiv:2103.05565, Section 1. -/
theorem exists_line_meets_third_of_isTightTriple {F : Set (Set Plane)} (hfin : F.Finite)
    (hconn : ∀ S ∈ F, IsConnected S)
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C → IsTightTriple A B C) :
    ∃ (u : Plane) (c : ℝ), u ≠ 0 ∧ F.ncard ≤ 3 * {S | S ∈ F ∧ ∃ p ∈ S, ⟪u, p⟫ = c}.ncard := by
  obtain ⟨-, h⟩ := exists_piercedByLines_three_of_finite (fun _ => F) (fun _ => hfin)
    (fun _ => hconn) fun _ _ _ _ _ A hA B hB C hC =>
      isTightTriple_of_pairwise_ne (fun S hS => (hconn S hS).nonempty) h hA hB hC
  exact h.exists_line_meets (by norm_num) hfin

/-- For a finite family of connected sets in the plane with the property `T(3)`, some line meets at
least a third of the members. This is the bound `α(3) ≥ 1/3` of A. Holmsen; see arXiv:2103.05565,
Section 1. -/
theorem exists_line_meets_third_of_hasPropertyT {F : Set (Set Plane)} (hfin : F.Finite)
    (hconn : ∀ S ∈ F, IsConnected S) (h : HasPropertyT 3 F) :
    ∃ (u : Plane) (c : ℝ), u ≠ 0 ∧ F.ncard ≤ 3 * {S | S ∈ F ∧ ∃ p ∈ S, ⟪u, p⟫ = c}.ncard :=
  exists_line_meets_third_of_isTightTriple hfin hconn fun _ hA _ hB _ hC _ _ _ =>
    h.isTightTriple hA hB hC

end TopComb.LineTransversals
