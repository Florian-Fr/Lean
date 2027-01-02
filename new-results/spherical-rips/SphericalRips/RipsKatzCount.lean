import SphericalRips.RipsKatzEuler
import SphericalRips.RipsSepMW4
import TopComb.Polytope.Surjective

/-!
# Katz's count of tight pairs on `S²`, from Katz's tiling lemma

Katz, *Diameter-extremal subsets of spheres*, Discrete Comput. Geom. **4** (1989) 117–137,
Theorem 1: a pointwise extremal set `Y ⊂ S²` with `n` points and diameter `d < 2π/3` has exactly
`2n - 2` pairs at distance `d`. For positively stressed sets (the manuscript's setting,
§`sec:s2stat`) the diameter is `arccos (-a)` with `a < 1/2`. The manuscript's argument (§`sec:s2stat`) shows that
these sets are pointwise extremal in Katz's sense.

Katz proves Theorem 1 from his Lemma 3.2: the polygons `H_y` tile `S²`. Here `H_y` is the
spherical convex hull of the points of `Y` at distance `d` from `y`, i.e. the radial projection of
the face `F_y = conv T(y)` of `conv Y`. Euler's formula then gives the count.

This module states Katz's Lemma 3.2 as the named proposition `KatzTiling`, with a statement that a
later proof can discharge verbatim. It then proves everything else unconditionally:

Unconditional results:
* `isFacet_tightFace`: every `F_x` is a facet of the polytope `conv S`, of dimension three.
* `IsStressedSet.sum_card_tightNbrs_add_four_le`: **the easy half of Katz's count**, at most
  `2q - 2` tight pairs (`∑ |T(x)| ≤ 4q - 4`). It follows from Euler's formula, since the `F_x` are
  `q` distinct facets.

Results given `KatzTiling`:
* `polarBody_eq_convexHull`: `{w | ∀ x ∈ S, -a ≤ ⟪x, w⟫} = conv S`, the polar-body identity
  (`conv S` is anti-self-polar; Katz's remark after Theorem 1).
* `exists_eq_tightFace_of_isFacet`: the facets of `conv S` are exactly the `F_x`.
* `IsStressedSet.sum_card_tightNbrs_eq`: **Katz's count** `∑ |T(x)| = 4q - 4`, the Katz clause
  of `HasKatzAreaTiling`.
* `card_tightPairs_eq`: the count for ordered tight pairs, i.e. `2q - 2` tight pairs.
* `hasKatzAreaTiling_iff`: `HasKatzAreaTiling` reduces to its area clause.
-/

noncomputable section

open Finset Real
open Convex TopComb.Polytopes
open scoped RealInnerProductSpace

namespace SphericalRips

variable {S : Finset (Eu 3)} {a : ℝ}

/-! ## The named proposition -/

/-- **Named proposition: Katz's tiling lemma** (Katz, *Diameter-extremal subsets of spheres*,
Discrete Comput. Geom. **4** (1989) 117–137, Lemma 3.2, the key step of his Theorem 1).

Let `S ⊂ S²` be a positively stressed set at pair bound `-a` with `a < 1/2`, i.e. diameter
`< 2π/3`. Every such set is pointwise extremal in Katz's sense (manuscript, §`sec:s2stat`). Then the
polar polygons tile the sphere. In the form used here: every vector `c` lies in the cone over one of
the faces `F_x = conv T(x)`. Equivalently, the radial projections `P_x` of the `F_x`, which are
Katz's polygons `H_x`, cover `S²`. (Their interiors are disjoint because the `F_x` are distinct
facets of `conv S`; that part is not needed here.)

This is a result of another author, used only as an explicit hypothesis, never as an axiom. The
statement is meant to be discharged later by a theorem with exactly this statement. -/
def KatzTiling : Prop :=
  ∀ (S : Finset (Eu 3)) (a : ℝ), a < 1 / 2 → IsStressedSet S a →
    ∀ c : Eu 3, ∃ x ∈ S, ∃ t : ℝ, 0 ≤ t ∧ ∃ f ∈ tightFace S a x, c = t • f

/-! ## The polytope `conv S` and its faces `F_x` -/

theorem isPolytope_convexHull (S : Finset (Eu 3)) : IsPolytope (convexHull ℝ (S : Set (Eu 3))) :=
  ⟨S, rfl⟩

theorem IsStressedSet.tightFace_eq' (hS : IsStressedSet S a) {x : Eu 3} (hx : x ∈ S) :
    tightFace S a x = {w | w ∈ convexHull ℝ (S : Set (Eu 3)) ∧ ⟪x, w⟫ = -a} :=
  tightFace_eq hS.2.1 hS.2.2.1 (by linarith [hS.alpha_pos]) hx

theorem IsStressedSet.polarBody_of_mem (hS : IsStressedSet S a) {w : Eu 3}
    (hw : w ∈ convexHull ℝ (S : Set (Eu 3))) : w ∈ polarBody S a :=
  convexHull_subset_polarBody hS.2.1 hS.2.2.1 (by linarith [hS.alpha_pos]) hw

/-- `F_x` is a face of `conv S`, exposed by `-⟪x, ·⟫`. -/
theorem IsStressedSet.isFace_tightFace (hS : IsStressedSet S a) {x : Eu 3} (hx : x ∈ S) :
    IsFace (convexHull ℝ (S : Set (Eu 3))) (tightFace S a x) := by
  intro _
  refine ⟨-(innerSL ℝ x), ?_⟩
  rw [hS.tightFace_eq' hx]
  ext y
  change (y ∈ convexHull ℝ (S : Set (Eu 3)) ∧ ⟪x, y⟫ = -a) ↔
    (y ∈ convexHull ℝ (S : Set (Eu 3)) ∧ ∀ z ∈ convexHull ℝ (S : Set (Eu 3)), -⟪x, z⟫ ≤ -⟪x, y⟫)
  simp only [neg_le_neg_iff]
  constructor
  · rintro ⟨hy, hxy⟩
    exact ⟨hy, fun z hz => hxy ▸ hS.polarBody_of_mem hz x hx⟩
  · rintro ⟨hy, h⟩
    have hc : (-a) • x ∈ convexHull ℝ (S : Set (Eu 3)) :=
      tightFace_subset_convexHull (hS.neg_smul_mem_tightFace hx)
    have h1 := h _ hc
    rw [inner_smul_right, inner_self_eq_one_of_mem hS.2.1 hx, mul_one] at h1
    exact ⟨hy, le_antisymm h1 (hS.polarBody_of_mem hy x hx)⟩

/-- Three distinct points of `T(x)`. -/
theorem IsStressedSet.exists_three_tightNbrs (hS : IsStressedSet S a) (ha : a < 1 / 2) {x : Eu 3}
    (hx : x ∈ S) : ∃ y₁ ∈ tightNbrs S a x, ∃ y₂ ∈ tightNbrs S a x, ∃ y₃ ∈ tightNbrs S a x,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ := by
  obtain ⟨y₁, y₂, y₃, h1, h2, h3, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.1 (hS.three_le_card_tightNbrs ha hx)
  exact ⟨y₁, h1, y₂, h2, y₃, h3, h12, h13, h23⟩

/-- Differences of three distinct unit vectors are linearly independent. -/
theorem linearIndependent_sub_of_unit {w₁ w₂ w₃ : Eu 3} (h₁ : ‖w₁‖ = 1) (h₂ : ‖w₂‖ = 1)
    (h₃ : ‖w₃‖ = 1) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) :
    LinearIndependent ℝ ![w₂ - w₁, w₃ - w₁] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero] at hst
    rcases smul_eq_zero.1 hst with h | h
    · exact ⟨h, rfl⟩
    · exact absurd (sub_eq_zero.1 h).symm h12
  · exfalso
    have e : w₃ - w₁ = (-s / t) • (w₂ - w₁) := by
      have : t • (w₃ - w₁) = (-s) • (w₂ - w₁) := by
        rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hst
      rw [div_eq_mul_inv, mul_comm, mul_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rcases eq_or_eq_of_sub_eq_smul h₁ h₂ h₃ h12 e with h | h
    · exact h13 h.symm
    · exact h23 h.symm

theorem finrank_orthogonal_singleton {x : Eu 3} (hx : x ≠ 0) :
    Module.finrank ℝ (ℝ ∙ x)ᗮ = 2 := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
  rw [finrank_span_singleton hx, finrank_euclideanSpace_fin] at h
  omega

/-- **`F_x` has dimension two.** -/
theorem IsStressedSet.affineDim_tightFace (hS : IsStressedSet S a) (ha : a < 1 / 2) {x : Eu 3}
    (hx : x ∈ S) : affineDim (tightFace S a x) = 2 := by
  have hunit := hS.2.1
  have hx0 : x ≠ 0 := fun h => by
    have := hunit x hx; rw [h, norm_zero] at this; exact zero_ne_one this
  refine le_antisymm ?_ ?_
  · rw [affineDim_def, ← finrank_orthogonal_singleton hx0]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    intro v hv
    obtain ⟨w, hw, w', hw', rfl⟩ := Set.mem_vsub.1 hv
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
      inner_sub_right, inner_eq_of_mem_tightFace hw, inner_eq_of_mem_tightFace hw', sub_self]
  · obtain ⟨y₁, h1, y₂, h2, y₃, h3, h12, h13, h23⟩ := hS.exists_three_tightNbrs ha hx
    have hu (y) (hy : y ∈ tightNbrs S a x) : ‖y‖ = 1 := hunit y (mem_tightNbrs.1 hy).1
    have hli := linearIndependent_sub_of_unit (hu y₁ h1) (hu y₂ h2) (hu y₃ h3) h12 h13 h23
    have hmem (y) (hy : y ∈ tightNbrs S a x) : y ∈ tightFace S a x :=
      subset_convexHull ℝ _ (by exact_mod_cast hy)
    rw [affineDim_def]
    have hle : Submodule.span ℝ (Set.range ![y₂ - y₁, y₃ - y₁]) ≤
        vectorSpan ℝ (tightFace S a x) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact vsub_mem_vectorSpan ℝ (hmem y₂ h2) (hmem y₁ h1)
      · exact vsub_mem_vectorSpan ℝ (hmem y₃ h3) (hmem y₁ h1)
    have := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at this

/-- **`conv S` has dimension three.** -/
theorem IsStressedSet.affineDim_convexHull (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    affineDim (convexHull ℝ (S : Set (Eu 3))) = 3 := by
  have hunit := hS.2.1
  have ha0 := hS.alpha_pos
  obtain ⟨x, hx⟩ := hS.1
  obtain ⟨y₁, h1, y₂, h2, y₃, h3, h12, h13, h23⟩ := hS.exists_three_tightNbrs ha hx
  refine le_antisymm ?_ ?_
  · rw [affineDim_def]
    exact (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace_fin])
  have hmemS (y) (hy : y ∈ tightNbrs S a x) : y ∈ convexHull ℝ (S : Set (Eu 3)) :=
    subset_convexHull ℝ _ (by exact_mod_cast (mem_tightNbrs.1 hy).1)
  have hxP : x ∈ convexHull ℝ (S : Set (Eu 3)) := subset_convexHull ℝ _ (by exact_mod_cast hx)
  have hu (y) (hy : y ∈ tightNbrs S a x) : ‖y‖ = 1 := hunit y (mem_tightNbrs.1 hy).1
  have hin (y) (hy : y ∈ tightNbrs S a x) : ⟪x, y⟫ = -a := (mem_tightNbrs.1 hy).2.2
  have hxx := inner_self_eq_one_of_mem hunit hx
  have hli2 := linearIndependent_sub_of_unit (hu y₁ h1) (hu y₂ h2) (hu y₃ h3) h12 h13 h23
  have hli : LinearIndependent ℝ ![y₂ - y₁, y₃ - y₁, x - y₁] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
    have e : ⟪x, g 0 • (y₂ - y₁) + g 1 • (y₃ - y₁) + g 2 • (x - y₁)⟫ = g 2 * (1 + a) := by
      simp only [inner_add_right, inner_smul_right, inner_sub_right, hin y₁ h1, hin y₂ h2,
        hin y₃ h3, hxx]
      ring
    rw [hg, inner_zero_right] at e
    have hg2 : g 2 = 0 := by
      rcases mul_eq_zero.1 e.symm with h | h
      · exact h
      · linarith
    rw [hg2, zero_smul, add_zero] at hg
    have := (LinearIndependent.pair_iff.1 hli2) (g 0) (g 1) hg
    intro i
    fin_cases i
    · exact this.1
    · exact this.2
    · exact hg2
  rw [affineDim_def]
  have hle : Submodule.span ℝ (Set.range ![y₂ - y₁, y₃ - y₁, x - y₁]) ≤
      vectorSpan ℝ (convexHull ℝ (S : Set (Eu 3))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact vsub_mem_vectorSpan ℝ (hmemS y₂ h2) (hmemS y₁ h1)
    · exact vsub_mem_vectorSpan ℝ (hmemS y₃ h3) (hmemS y₁ h1)
    · exact vsub_mem_vectorSpan ℝ hxP (hmemS y₁ h1)
  have := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at this

/-- **Every `F_x` is a facet of `conv S`.** -/
theorem IsStressedSet.isFacet_tightFace (hS : IsStressedSet S a) (ha : a < 1 / 2) {x : Eu 3}
    (hx : x ∈ S) : IsFacet (convexHull ℝ (S : Set (Eu 3))) (tightFace S a x) := by
  refine ⟨hS.isFace_tightFace hx, ⟨_, hS.neg_smul_mem_tightFace hx⟩, fun h => ?_, ?_⟩
  · have := hS.affineDim_tightFace ha hx
    rw [h, hS.affineDim_convexHull ha] at this
    exact absurd this (by norm_num)
  · rw [hS.affineDim_tightFace ha hx, hS.affineDim_convexHull ha]

open Classical in
/-- The vertices of `conv S` on `F_x` are the tight neighbours of `x`. -/
theorem IsStressedSet.filter_mem_tightFace (hS : IsStressedSet S a) {x : Eu 3} (hx : x ∈ S) :
    (S.filter fun v => v ∈ tightFace S a x) = tightNbrs S a x := by
  rw [tightNbrs_eq_filter hS.2.1 (by linarith [hS.alpha_pos]) hx]
  refine filter_congr fun v hv => ?_
  rw [hS.tightFace_eq' hx]
  exact ⟨fun h => h.2, fun h => ⟨subset_convexHull ℝ _ (by exact_mod_cast hv), h⟩⟩

/-- Distinct points have distinct faces `F_x`. -/
theorem IsStressedSet.tightFace_injOn (hS : IsStressedSet S a) (ha : a < 1 / 2) {x y : Eu 3}
    (hx : x ∈ S) (hy : y ∈ S) (h : tightFace S a x = tightFace S a y) : x = y := by
  by_contra hne
  have e : tightNbrs S a x = tightNbrs S a y := by
    rw [← hS.filter_mem_tightFace hx, ← hS.filter_mem_tightFace hy, h]
  have h1 := card_inter_tightNbrs_le_two hS.2.1 hS.alpha_pos.ne' hne
  rw [e, inter_self] at h1
  have h2 := hS.three_le_card_tightNbrs ha hy
  omega

/-! ## Facets in the face lattice -/

theorem IsStressedSet.grade_eq_three_iff (hS : IsStressedSet S a) (ha : a < 1 / 2)
    [Fact (IsPolytope (convexHull ℝ (S : Set (Eu 3))))]
    (G : FaceLattice (convexHull ℝ (S : Set (Eu 3)))) :
    grade ℕ G = 3 ↔ IsFacet (convexHull ℝ (S : Set (Eu 3))) G.1 := by
  rw [grade_faceLattice]
  constructor
  · intro h
    have hne : G.1.Nonempty := by
      by_contra h'
      rw [Set.not_nonempty_iff_eq_empty] at h'
      rw [h', faceRank_empty] at h
      exact absurd h (by norm_num)
    rw [faceRank_of_nonempty hne] at h
    refine ⟨G.2, hne, fun e => ?_, by rw [hS.affineDim_convexHull ha]; omega⟩
    rw [e, hS.affineDim_convexHull ha] at h
    omega
  · rintro ⟨-, hne, -, hd⟩
    rw [faceRank_of_nonempty hne, hS.affineDim_convexHull ha] at *
    omega

open Classical in
/-- Every facet of `conv S` has at least three vertices. -/
theorem IsStressedSet.three_le_card_filter_facet (hS : IsStressedSet S a) (ha : a < 1 / 2)
    {G : Set (Eu 3)} (hG : IsFacet (convexHull ℝ (S : Set (Eu 3))) G) :
    3 ≤ (S.filter fun v => v ∈ G).card := by
  classical
  have hP := isPolytope_convexHull S
  have hGeq := IsFace.eq_convexHull_extremePoints hP hG.1
  rw [extremePoints_convexHull hS.2.1] at hGeq
  have hset : (S : Set (Eu 3)) ∩ G = ((S.filter fun v => v ∈ G : Finset (Eu 3)) : Set (Eu 3)) := by
    ext v; simp
  rw [hset] at hGeq
  have hd := hG.2.2.2
  rw [hS.affineDim_convexHull ha] at hd
  by_contra hlt
  have hlt := not_le.1 hlt
  set T := S.filter fun v => v ∈ G
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [card_eq_zero.1 h0, coe_empty, convexHull_empty] at hGeq
    exact Set.not_nonempty_empty (hGeq ▸ hG.2.1)
  · obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, by omega⟩
    have h1 := finrank_vectorSpan_image_finset_le ℝ (id : Eu 3 → Eu 3) T hn
    rw [image_id] at h1
    have h2 : affineDim G = Module.finrank ℝ (vectorSpan ℝ (T : Set (Eu 3))) := by
      rw [affineDim_eq_finrank_direction_affineSpan, hGeq, affineSpan_convexHull,
        direction_affineSpan]
    omega

/-! ## The easy half of Katz's count -/

open Classical in
/-- The sum of `|V ∩ F| - 2` over the facets of `conv S`, as a sum over the points of `S` plus
the facets that are not of the form `F_x`. -/
theorem IsStressedSet.sum_facets_eq (hS : IsStressedSet S a) (ha : a < 1 / 2)
    [Fact (IsPolytope (convexHull ℝ (S : Set (Eu 3))))]
    [Fintype (FaceLattice (convexHull ℝ (S : Set (Eu 3))))] :
    ∑ G ∈ univ.filter (fun G : FaceLattice (convexHull ℝ (S : Set (Eu 3))) => grade ℕ G = 3),
        (((S.filter fun v => v ∈ G.1).card : ℤ) - 2) = 2 * S.card - 4 :=
  sum_facet_vertices_sub_two (hS.affineDim_convexHull ha) S (extremePoints_convexHull hS.2.1)

/-- The face `F_x` as an element of the face lattice. -/
def tightFaceL (hS : IsStressedSet S a) {x : Eu 3} (hx : x ∈ S) :
    FaceLattice (convexHull ℝ (S : Set (Eu 3))) :=
  ⟨tightFace S a x, hS.isFace_tightFace hx⟩

open Classical in
theorem IsStressedSet.sum_tight_eq_sum_image (hS : IsStressedSet S a) (ha : a < 1 / 2)
    [Fact (IsPolytope (convexHull ℝ (S : Set (Eu 3))))]
    [Fintype (FaceLattice (convexHull ℝ (S : Set (Eu 3))))] :
    ∑ x ∈ S, (((tightNbrs S a x).card : ℤ) - 2) =
      ∑ G ∈ S.attach.image (fun x => tightFaceL hS x.2),
        (((S.filter fun v => v ∈ G.1).card : ℤ) - 2) := by
  rw [sum_image (fun x _ y _ h => Subtype.ext (hS.tightFace_injOn ha x.2 y.2
    (congrArg Subtype.val h)))]
  rw [← sum_attach S (fun x => (((tightNbrs S a x).card : ℤ) - 2))]
  refine sum_congr rfl fun x _ => ?_
  rw [tightFaceL, hS.filter_mem_tightFace x.2]

open Classical in
theorem IsStressedSet.image_subset_facets (hS : IsStressedSet S a) (ha : a < 1 / 2)
    [Fact (IsPolytope (convexHull ℝ (S : Set (Eu 3))))]
    [Fintype (FaceLattice (convexHull ℝ (S : Set (Eu 3))))] :
    S.attach.image (fun x => tightFaceL hS x.2) ⊆
      univ.filter (fun G : FaceLattice (convexHull ℝ (S : Set (Eu 3))) => grade ℕ G = 3) := by
  intro G hG
  obtain ⟨x, -, rfl⟩ := mem_image.1 hG
  exact mem_filter.2 ⟨mem_univ _, (hS.grade_eq_three_iff ha _).2 (hS.isFacet_tightFace ha x.2)⟩

/-- **The easy half of Katz's count**: a positively stressed set of `q` points on `S²` at
`a < 1/2` has at most `2q - 2` tight pairs, i.e. `∑ |T(x)| ≤ 4q - 4`. -/
theorem IsStressedSet.sum_card_tightNbrs_add_four_le (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    ∑ x ∈ S, (tightNbrs S a x).card + 4 ≤ 4 * S.card := by
  classical
  have : Fact (IsPolytope (convexHull ℝ (S : Set (Eu 3)))) := ⟨isPolytope_convexHull S⟩
  have : Fintype (FaceLattice (convexHull ℝ (S : Set (Eu 3)))) := Fintype.ofFinite _
  have h1 := hS.sum_facets_eq ha
  have h2 := hS.sum_tight_eq_sum_image ha
  have h3 : ∑ G ∈ S.attach.image (fun x => tightFaceL hS x.2),
        (((S.filter fun v => v ∈ G.1).card : ℤ) - 2) ≤
      ∑ G ∈ univ.filter (fun G : FaceLattice (convexHull ℝ (S : Set (Eu 3))) => grade ℕ G = 3),
        (((S.filter fun v => v ∈ G.1).card : ℤ) - 2) := by
    refine sum_le_sum_of_subset_of_nonneg (hS.image_subset_facets ha) fun G hG _ => ?_
    have := hS.three_le_card_filter_facet ha ((hS.grade_eq_three_iff ha G).1 (mem_filter.1 hG).2)
    have : (3 : ℤ) ≤ (S.filter fun v => v ∈ G.1).card := by exact_mod_cast this
    linarith
  rw [← h2, h1, sum_sub_distrib, sum_const, nsmul_eq_mul] at h3
  have h4 : ((∑ x ∈ S, (tightNbrs S a x).card : ℕ) : ℤ) + 4 ≤ 4 * S.card := by
    push_cast; linarith
  exact_mod_cast h4

/-! ## Consequences of Katz's tiling -/

/-- **The polar-body identity** (Katz's remark after Theorem 1: `conv S` is anti-self-polar),
given `KatzTiling`: `{w | ∀ x ∈ S, -a ≤ ⟪x, w⟫} = conv S`. -/
theorem polarBody_eq_convexHull (hK : KatzTiling) (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    polarBody S a = convexHull ℝ (S : Set (Eu 3)) := by
  refine Set.Subset.antisymm (fun w hw => ?_) fun w hw => hS.polarBody_of_mem hw
  obtain ⟨x, hx, t, ht, f, hf, rfl⟩ := hK S a ha hS w
  have ha0 := hS.alpha_pos
  have h1 := hw x hx
  rw [inner_smul_right, inner_eq_of_mem_tightFace hf] at h1
  have ht1 : t ≤ 1 := by nlinarith
  have hfP := tightFace_subset_convexHull hf
  have h0 := hS.zero_mem_convexHull (by linarith)
  have := convex_convexHull ℝ (S : Set (Eu 3)) hfP h0 ht (by linarith : 0 ≤ 1 - t)
    (by ring : t + (1 - t) = 1)
  rwa [smul_zero, add_zero] at this

/-- A face containing an interior point is the whole set. -/
theorem eq_of_isFace_of_mem_interior {P G : Set (Eu 3)} (hG : IsFace P G) {w : Eu 3}
    (hwG : w ∈ G) (hw : w ∈ interior P) : G = P := by
  obtain ⟨l, hl⟩ := hG ⟨w, hwG⟩
  by_cases hl0 : l = 0
  · rw [hl, hl0]
    ext y
    exact ⟨fun h => h.1, fun h => ⟨h, fun z _ => le_of_eq (by simp)⟩⟩
  · exfalso
    obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
      by_contra h
      push Not at h
      exact hl0 (ContinuousLinearMap.ext h)
    obtain ⟨u, hu⟩ : ∃ u, 0 < l u := by
      rcases lt_or_gt_of_ne hv with h | h
      · exact ⟨-v, by rw [map_neg]; linarith⟩
      · exact ⟨v, h⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
    have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact lt_irrefl 0 hu
    set ε := r / (2 * ‖u‖)
    have hε : 0 < ε := div_pos hr (by positivity)
    have hmem : w + ε • u ∈ P := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
      have : ε * ‖u‖ = r / 2 := by
        simp only [ε]; field_simp
      linarith))
    have hwmax := (hl ▸ hwG : w ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x}).2 _ hmem
    rw [map_add, map_smul, smul_eq_mul] at hwmax
    nlinarith

/-- **Given `KatzTiling`, the facets of `conv S` are exactly the faces `F_x`.** -/
theorem exists_eq_tightFace_of_isFacet (hK : KatzTiling) (hS : IsStressedSet S a)
    (ha : a < 1 / 2) {G : Set (Eu 3)} (hG : IsFacet (convexHull ℝ (S : Set (Eu 3))) G) :
    ∃ x ∈ S, G = tightFace S a x := by
  classical
  have : Fact (IsPolytope (convexHull ℝ (S : Set (Eu 3)))) := ⟨isPolytope_convexHull S⟩
  set P := convexHull ℝ (S : Set (Eu 3))
  have hGconv : Convex ℝ G := ((isPolytope_convexHull S).of_isFace hG.1).convex
  obtain ⟨w, hw⟩ := hG.2.1.intrinsicInterior hGconv
  have hwG : w ∈ G := intrinsicInterior_subset hw
  have hwP : w ∈ P := hG.1.subset hwG
  -- `w` lies on some plane `⟪x, ·⟫ = -a`
  obtain ⟨x, hx, hxw⟩ : ∃ x ∈ S, ⟪x, w⟫ = -a := by
    by_contra hno
    push Not at hno
    have hopen : IsOpen {v : Eu 3 | ∀ x ∈ S, -a < ⟪x, v⟫} := by
      have : {v : Eu 3 | ∀ x ∈ S, -a < ⟪x, v⟫} = ⋂ x ∈ S, {v | -a < ⟪x, v⟫} := by ext; simp
      rw [this]
      exact isOpen_biInter_finset fun x _ =>
        isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have hsub : {v : Eu 3 | ∀ x ∈ S, -a < ⟪x, v⟫} ⊆ P := fun v hv =>
      (polarBody_eq_convexHull hK hS ha).subset fun x hx => (hv x hx).le
    have hwint : w ∈ interior P := interior_maximal hsub hopen fun x hx =>
      lt_of_le_of_ne (hS.polarBody_of_mem hwP x hx) (Ne.symm (hno x hx))
    exact hG.2.2.1 (eq_of_isFace_of_mem_interior hG.1 hwG hwint)
  have hwF : w ∈ tightFace S a x := by rw [hS.tightFace_eq' hx]; exact ⟨hwP, hxw⟩
  have hsub : G ⊆ tightFace S a x :=
    TopComb.Polytope.subset_of_isFace_of_mem_intrinsicInterior (hS.isFace_tightFace hx) hG.1.subset
      hwF hw
  refine ⟨x, hx, ?_⟩
  by_contra hne
  have hlt : (⟨G, hG.1⟩ : FaceLattice P) < tightFaceL hS hx :=
    lt_of_le_of_ne hsub fun h => hne (congrArg Subtype.val h)
  have := grade_strictMono (𝕆 := ℕ) hlt
  rw [(hS.grade_eq_three_iff ha _).2 hG, (hS.grade_eq_three_iff ha _).2
    (hS.isFacet_tightFace ha hx)] at this
  exact lt_irrefl _ this

/-- **Katz's count** (Theorem 1 of Katz 1989), given `KatzTiling`: the tight degrees of a
positively stressed set of `q` points on `S²` at `a < 1/2` sum to `4q - 4`. -/
theorem IsStressedSet.sum_card_tightNbrs_eq (hK : KatzTiling) (hS : IsStressedSet S a)
    (ha : a < 1 / 2) : ∑ x ∈ S, (tightNbrs S a x).card = 4 * S.card - 4 := by
  classical
  have : Fact (IsPolytope (convexHull ℝ (S : Set (Eu 3)))) := ⟨isPolytope_convexHull S⟩
  have : Fintype (FaceLattice (convexHull ℝ (S : Set (Eu 3)))) := Fintype.ofFinite _
  have h1 := hS.sum_facets_eq ha
  have h2 := hS.sum_tight_eq_sum_image ha
  have himg : S.attach.image (fun x => tightFaceL hS x.2) =
      univ.filter (fun G : FaceLattice (convexHull ℝ (S : Set (Eu 3))) => grade ℕ G = 3) := by
    refine Subset.antisymm (hS.image_subset_facets ha) fun G hG => ?_
    obtain ⟨x, hx, hGx⟩ := exists_eq_tightFace_of_isFacet hK hS ha
      ((hS.grade_eq_three_iff ha G).1 (mem_filter.1 hG).2)
    exact mem_image.2 ⟨⟨x, hx⟩, mem_attach _ _, Subtype.ext hGx.symm⟩
  rw [himg, h1, sum_sub_distrib, sum_const, nsmul_eq_mul] at h2
  have h4 : ((∑ x ∈ S, (tightNbrs S a x).card : ℕ) : ℤ) = 4 * S.card - 4 := by
    push_cast; linarith
  have h5 : 4 ≤ 4 * S.card := by
    obtain ⟨x, hx⟩ := hS.1
    have := card_pos.2 ⟨x, hx⟩
    omega
  omega

/-- The count for ordered tight pairs: there are `4q - 4` ordered, i.e. `2q - 2` unordered, tight
pairs (Katz's Theorem 1), given `KatzTiling`. -/
theorem IsStressedSet.card_tightPairs_eq (hK : KatzTiling) (hS : IsStressedSet S a)
    (ha : a < 1 / 2) :
    ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ⟪p.1, p.2⟫ = -a).card = 4 * S.card - 4 := by
  rw [← hS.sum_card_tightNbrs_eq hK ha, card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter]
  congr 1
  ext y
  rw [mem_filter, mem_tightNbrs]
  exact ⟨fun ⟨hy, hne, h⟩ => ⟨hy, Ne.symm hne, h⟩, fun ⟨hy, hne, h⟩ => ⟨hy, Ne.symm hne, h⟩⟩

/-- **`HasKatzAreaTiling` reduces to its area clause**, given `KatzTiling`. -/
theorem hasKatzAreaTiling_iff (hK : KatzTiling) :
    HasKatzAreaTiling ↔ ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 →
      IsStressedSet S a →
        ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π := by
  constructor
  · intro h S a h13 h12 hS
    exact (h S a h13 h12 hS).2
  · intro h S a h13 h12 hS
    exact ⟨hS.sum_card_tightNbrs_eq hK h12, h S a h13 h12 hS⟩

end SphericalRips
