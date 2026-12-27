module

public import Mathlib.Analysis.Convex.Independent
public import TopComb.KSets.HalvingGraph
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.Card
import TopComb.KSets.Interleaving
import TopComb.KSets.RayCrossings

/-!
# Halving edges of points in convex position

Let `n = 2 m` points in the plane be in general position and in convex position. Then there are
exactly `m` halving edges, each point lies on one of them, and any two of them cross.

There is a line through the point `p i` with all other points on one side. By the interleaving lemma
one halving edge at `p i` leads to this side. If two halving edges did not cross, then the ends of
one of them, with the points beyond it, would lie on one side of the other one, and this side would
contain too many points.

## Main results

* `TopComb.KSets.ncard_neighborSet_halvingGraph_of_convexIndependent`: **each point lies on exactly
  one halving edge**.
* `TopComb.KSets.two_mul_ncard_halvingFacets_of_convexIndependent`: **there are `n / 2` halving
  edges**.
* `TopComb.KSets.openSegment_inter_nonempty_of_convexIndependent`: **any two halving edges cross**.
* `TopComb.KSets.ncard_crossingPairs_halvingGraph_of_convexIndependent`: the number of crossings in
  the drawing with segments is `C(n / 2, 2)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.4.
-/

public section

open Module Finset EuclideanSpace TopComb.Incidences

namespace TopComb.KSets

variable {ι : Type*}

/-- **A supporting line that contains one point**: for finitely many points in convex position there
is an affine form that vanishes at the point `p i` and is positive at all other points. -/
theorem exists_form_pos_of_convexIndependent [Finite ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ι → E} (hc : ConvexIndependent ℝ p) (i : ι) :
    ∃ h : E →ᵃ[ℝ] ℝ, h (p i) = 0 ∧ ∀ j ≠ i, 0 < h (p j) := by
  have h1 : p i ∉ convexHull ℝ (p '' {j | j ≠ i}) := fun h => hc _ i h rfl
  obtain ⟨f, u, hu, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (((Set.toFinite {j | j ≠ i}).image p).isClosed_convexHull ℝ) h1
  refine ⟨(f : E →ₗ[ℝ] ℝ).toAffineMap - AffineMap.const ℝ E (f (p i)), by simp, fun j hj => ?_⟩
  have h3 := h2 _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
  simpa using hu.trans h3

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable [Finite ι] [DecidableEq ι] {p : ι → ℝ²}

/-- **In convex position each point lies on exactly one halving edge**, for an even number of points
in general position in the plane. -/
theorem ncard_neighborSet_halvingGraph_of_convexIndependent (hp : InGeneralPosition p)
    (hc : ConvexIndependent ℝ p) (hn : Even (Nat.card ι)) (i : ι) :
    ((halvingGraph p).neighborSet i).ncard = 1 := by
  obtain ⟨h, h0, h1⟩ := exists_form_pos_of_convexIndependent hc i
  have h2 : {j | h (p j) < 0} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun j hj => by
    rcases eq_or_ne j i with rfl | hji
    exacts [(h0 ▸ hj : (0 : ℝ) < 0).false, lt_asymm hj (h1 j hji)]
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
    by_contra! h3
    have : Subsingleton ι := ⟨fun a b => (h3 a).trans (h3 b).symm⟩
    have h4 : Nat.card ι = 1 := Nat.card_eq_one_iff_unique.2 ⟨this, ⟨i⟩⟩
    rw [h4] at hn
    exact Nat.not_even_one hn
  have h3 := ncard_adj_pos_eq_add_one hp hn h0 (fun j hj => (h1 j hj).ne') (by
    rw [h2, Set.ncard_empty]
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨j, h1 j hj⟩)
  have h4 : {j | (halvingGraph p).Adj i j ∧ h (p j) < 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun j hj => by
      have : j ∈ {j | h (p j) < 0} := hj.2
      rw [h2] at this
      exact this
  rw [h4, Set.ncard_empty, zero_add] at h3
  rw [← h3]
  congr 1
  ext j
  exact ⟨fun h5 => ⟨h5, h1 j (SimpleGraph.Adj.ne (G := halvingGraph p) h5).symm⟩, fun h5 => h5.1⟩

/-- **In convex position there are `n / 2` halving edges**, for an even number `n` of points in
general position in the plane. -/
theorem two_mul_ncard_halvingFacets_of_convexIndependent (hp : InGeneralPosition p)
    (hc : ConvexIndependent ℝ p) (hn : Even (Nat.card ι)) :
    2 * (halvingFacets p).ncard = Nat.card ι := by
  classical
  have := Fintype.ofFinite ι
  rw [← ncard_edgeSet_halvingGraph, Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges, Nat.card_eq_fintype_card, ← card_univ,
    card_eq_sum_ones]
  refine sum_congr rfl fun i _ => ?_
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ncard_neighborSet_halvingGraph_of_convexIndependent hp hc hn i

/-! ### Crossings -/

/-- The form `f` is an equation of the line through `p i` and `p j`. -/
private def IsLine (p : ι → ℝ²) (f : ℝ² →ᵃ[ℝ] ℝ) (i j : ι) : Prop :=
  f.linear ≠ 0 ∧ (∀ l ∈ ({i, j} : Finset ι), f (p l) = 0) ∧
    ∀ x, f x = 0 → ∃ s t : ℝ, s + t = 1 ∧ s • p i + t • p j = x

omit [Finite ι] in
private theorem exists_isLine (hp : InGeneralPosition p) {i j : ι} (hij : i ≠ j) :
    ∃ f, IsLine p f i j := by
  obtain ⟨f, κ, h1, h2, -, -, -, h3⟩ := exists_simplexForms two_pos hp (card_pair hij)
  refine ⟨f, h1, h2, fun x hx => ⟨κ i x, κ j x, ?_⟩⟩
  have h4 := h3 x hx
  rwa [sum_pair hij, sum_pair hij] at h4

omit [Finite ι] in
private theorem IsLine.neg {f : ℝ² →ᵃ[ℝ] ℝ} {i j : ι} (h : IsLine p f i j) : IsLine p (-f) i j :=
  ⟨by simpa using h.1, fun l hl => by simp [h.2.1 l hl], fun x hx => h.2.2 x (by simpa using hx)⟩

omit [Finite ι] [DecidableEq ι] in
/-- If the line through `p i` and `p j` separates `p k` from `p l` and meets their segment in the
combination `s p i + t p j`, then `t > 0`. -/
private theorem pos_of_mem_openSegment (hc : ConvexIndependent ℝ p) {i j k l : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hil : i ≠ l) {s t : ℝ} (hst : s + t = 1)
    (h : s • p i + t • p j ∈ openSegment ℝ (p k) (p l)) : 0 < t := by
  by_contra! ht
  have hs : 0 < s := by linarith
  have h1 : p i ∈ convexHull ℝ (p '' {j, k, l}) := by
    have h2 : p i = s⁻¹ • (s • p i + t • p j) + (-t * s⁻¹) • p j := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      module
    rw [h2]
    refine convex_convexHull ℝ _ ?_ (subset_convexHull ℝ _
      (Set.mem_image_of_mem p (by simp : j ∈ ({j, k, l} : Set ι)))) (by positivity)
      (mul_nonneg (neg_nonneg.2 ht) (by positivity)) ?_
    · exact segment_subset_convexHull (𝕜 := ℝ)
        (Set.mem_image_of_mem p (by simp : k ∈ ({j, k, l} : Set ι)))
        (Set.mem_image_of_mem p (by simp : l ∈ ({j, k, l} : Set ι)))
        (openSegment_subset_segment ℝ _ _ h)
    · field_simp
      linarith
  rcases hc _ i h1 with h2 | h2 | h2
  exacts [hij h2, hik h2, hil h2]

omit [Finite ι] in
/-- If a line through two points of a set in convex position separates two other points, then the
two segments cross. -/
private theorem inter_nonempty_of_mul_neg (hc : ConvexIndependent ℝ p) {f : ℝ² →ᵃ[ℝ] ℝ}
    {i j k l : ι} (hf : IsLine p f i j) (hij : i ≠ j) (h : f (p k) * f (p l) < 0) :
    (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty := by
  have hi : f (p i) = 0 := hf.2.1 i (by simp)
  have hj : f (p j) = 0 := hf.2.1 j (by simp)
  have hk : f (p k) ≠ 0 := fun h0 => by simp [h0] at h
  have hl : f (p l) ≠ 0 := fun h0 => by simp [h0] at h
  have hne : ∀ {a b : ι}, f (p a) = 0 → f (p b) ≠ 0 → a ≠ b := fun ha hb h => hb (h ▸ ha)
  obtain ⟨a, b, ha, hb, hab, h0⟩ : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      a * f (p k) + b * f (p l) = 0 := by
    have hd : f (p l) - f (p k) ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 h0] at h
      exact absurd h (mul_self_nonneg _).not_gt
    refine ⟨f (p l) / (f (p l) - f (p k)), -f (p k) / (f (p l) - f (p k)), ?_, ?_, ?_, ?_⟩
    · rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [div_pos_of_neg_of_neg h2 (by linarith), div_pos h2 (by linarith)]
    · rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [div_pos_of_neg_of_neg (by linarith) (by linarith),
        div_pos (by linarith) (by linarith)]
    · field_simp
      ring
    · field_simp
      ring
  have h1 : f (a • p k + b • p l) = 0 := by
    rw [Convex.combo_affine_apply hab]
    simpa using h0
  obtain ⟨s, t, hst, h2⟩ := hf.2.2 _ h1
  have h3 : a • p k + b • p l ∈ openSegment ℝ (p k) (p l) := ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨_, ⟨s, t, ?_, ?_, hst, h2⟩, h3⟩
  · refine pos_of_mem_openSegment hc hij.symm (hne hj hk) (hne hj hl) (s := t) (by linarith) ?_
    rwa [add_comm, h2]
  · refine pos_of_mem_openSegment hc hij (hne hi hk) (hne hi hl) hst ?_
    rwa [h2]

/-- The ends of a halving edge do not lie on one side of another halving edge without a common
end. -/
private theorem not_pos_and_pos (hp : InGeneralPosition p) (hc : ConvexIndependent ℝ p)
    {f g : ℝ² →ᵃ[ℝ] ℝ} {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hf : IsLine p f i j)
    (hg : IsLine p g k l) (h : {i, j} ∈ halvingFacets p) (h' : {k, l} ∈ halvingFacets p)
    (hk : 0 < f (p k)) (hl : f (p l) ≠ 0) (hi : 0 < g (p i)) (hj : 0 < g (p j)) : False := by
  have hpos : ∀ z ∈ openSegment ℝ (p i) (p j), 0 < g z := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    rw [Convex.combo_affine_apply hab]
    exact add_pos (mul_pos ha hi) (mul_pos hb hj)
  have hgk : g (p k) = 0 := hg.2.1 k (by simp)
  have hgl : g (p l) = 0 := hg.2.1 l (by simp)
  rcases hl.lt_or_gt with hl | hl
  · obtain ⟨z, h1, ⟨a, b, -, -, hab, rfl⟩⟩ :=
      inter_nonempty_of_mul_neg hc hf hij (mul_neg_of_pos_of_neg hk hl)
    have h2 := hpos _ h1
    rw [Convex.combo_affine_apply hab, hgk, hgl] at h2
    simp at h2
  -- the points beyond the first edge lie on the same side of the second edge as its ends
  have h1 : ∀ x, f (p x) < 0 → 0 < g (p x) := fun x hx => by
    obtain ⟨z, h1, ⟨a, b, -, hb, hab, rfl⟩⟩ :=
      inter_nonempty_of_mul_neg hc hf hij (mul_neg_of_pos_of_neg hk hx)
    have h2 := hpos _ h1
    rw [Convex.combo_affine_apply hab, hgk, smul_zero, zero_add, smul_eq_mul] at h2
    by_contra! h3
    rcases h3.lt_or_eq with h4 | h4
    · nlinarith
    · rw [h4, mul_zero] at h2
      exact h2.false
  have hcf := (mem_halvingFacets_iff_of_form hp (card_pair hij) hf.1 hf.2.1).1 h
  have hcg := (mem_halvingFacets_iff_of_form hp (card_pair hkl) hg.1 hg.2.1).1 h'
  have hnf := ncard_pos_add_ncard_neg hp (card_pair hij) hf.1 hf.2.1
  have hng := ncard_pos_add_ncard_neg hp (card_pair hkl) hg.1 hg.2.1
  have h2 : ({x | f (p x) < 0} ∪ {i, j} : Set ι) ⊆ {x | 0 < g (p x)} := by
    rintro x (hx | rfl | rfl)
    exacts [h1 x hx, hi, hj]
  have h3 : Disjoint ({x | f (p x) < 0} : Set ι) {i, j} := by
    refine Set.disjoint_right.2 ?_
    rintro x (rfl | rfl) hx
    · exact (hf.2.1 x (by simp) ▸ hx : (0 : ℝ) < 0).false
    · exact (hf.2.1 x (by simp) ▸ hx : (0 : ℝ) < 0).false
  have h4 := Set.ncard_le_ncard h2 (Set.toFinite _)
  rw [Set.ncard_union_eq h3 (Set.toFinite _) (Set.toFinite _), Set.ncard_pair hij] at h4
  omega

/-- **In convex position any two halving edges cross**, for an even number of points in general
position in the plane. -/
theorem openSegment_inter_nonempty_of_convexIndependent (hp : InGeneralPosition p)
    (hc : ConvexIndependent ℝ p) {i j k l : ι} (h : (halvingGraph p).Adj i j)
    (h' : (halvingGraph p).Adj k l) (hne : s(i, j) ≠ s(k, l)) :
    (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty := by
  have hn : Even (Nat.card ι) := by
    obtain ⟨m, hm⟩ := exists_of_mem_halvingFacets hp h.2
    exact ⟨m + 1, by omega⟩
  -- the edges have no common end
  have huniq : ∀ {a b c : ι}, (halvingGraph p).Adj a b → (halvingGraph p).Adj a c → b = c := by
    intro a b c h1 h2
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.1
      (ncard_neighborSet_halvingGraph_of_convexIndependent hp hc hn a)
    have h3 : b ∈ ({x} : Set ι) := hx ▸ h1
    have h4 : c ∈ ({x} : Set ι) := hx ▸ h2
    exact h3.trans h4.symm
  have hik : i ≠ k := by
    rintro rfl
    exact hne (by rw [huniq h h'])
  have hil : i ≠ l := by
    rintro rfl
    exact hne (by rw [huniq h h'.symm]; exact Sym2.eq_swap)
  have hjk : j ≠ k := by
    rintro rfl
    exact hne (by rw [huniq h.symm h']; exact Sym2.eq_swap)
  have hjl : j ≠ l := by
    rintro rfl
    exact hne (by rw [huniq h.symm h'.symm])
  obtain ⟨f, hf⟩ := exists_isLine hp h.1
  obtain ⟨g, hg⟩ := exists_isLine hp h'.1
  have hf0 : ∀ x, x ≠ i → x ≠ j → f (p x) ≠ 0 := fun x h1 h2 h3 => by
    simpa [h1, h2] using (apply_eq_zero_iff hp (card_pair h.1) hf.1 hf.2.1).1 h3
  have hg0 : ∀ x, x ≠ k → x ≠ l → g (p x) ≠ 0 := fun x h1 h2 h3 => by
    simpa [h1, h2] using (apply_eq_zero_iff hp (card_pair h'.1) hg.1 hg.2.1).1 h3
  have hk := hf0 k hik.symm hjk.symm
  have hl := hf0 l hil.symm hjl.symm
  have hi := hg0 i hik hil
  have hj := hg0 j hjk hjl
  -- the signs of the forms can be chosen
  have key : ∀ {f g : ℝ² →ᵃ[ℝ] ℝ}, IsLine p f i j → IsLine p g k l → f (p k) ≠ 0 →
      f (p l) ≠ 0 → 0 < g (p i) → 0 < g (p j) → False := by
    intro f g hf hg hk hl hi hj
    rcases hk.lt_or_gt with h1 | h1
    · exact not_pos_and_pos hp hc h.1 h'.1 hf.neg hg h.2 h'.2 (by simpa using h1)
        (by simpa using hl) hi hj
    · exact not_pos_and_pos hp hc h.1 h'.1 hf hg h.2 h'.2 h1 hl hi hj
  have h1 : g (p i) * g (p j) < 0 := by
    rcases hi.lt_or_gt with h1 | h1 <;> rcases hj.lt_or_gt with h2 | h2
    · exact (key hf hg.neg hk hl (by simpa using h1) (by simpa using h2)).elim
    · exact mul_neg_of_neg_of_pos h1 h2
    · exact mul_neg_of_pos_of_neg h1 h2
    · exact (key hf hg hk hl h1 h2).elim
  rw [Set.inter_comm]
  exact inter_nonempty_of_mul_neg hc hg h'.1 h1

/-- **The number of crossings in convex position**: the drawing of the graph of halving edges with
segments has `C(m, 2)` pairs of edges that cross, for `n = 2 m` points in general position and in
convex position in the plane. -/
theorem ncard_crossingPairs_halvingGraph_of_convexIndependent (hp : InGeneralPosition p)
    (hc : ConvexIndependent ℝ p) {m : ℕ} (hn : Nat.card ι = 2 * m) :
    (segmentDrawing (halvingGraph p) p (hp.injective two_pos)
      (avoidsVertices_of_inGeneralPosition hp _)).crossingPairs.ncard = m.choose 2 := by
  classical
  have := Fintype.ofFinite ι
  have h1 : (segmentDrawing (halvingGraph p) p (hp.injective two_pos)
      (avoidsVertices_of_inGeneralPosition hp _)).crossingPairs =
        {e | ¬ e.IsDiag} := by
    ext e
    induction e using Sym2.ind with | _ e e' => ?_
    rw [CrossingDrawing.mk_mem_crossingPairs]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨e, he⟩ := e
    obtain ⟨e', he'⟩ := e'
    induction e using Sym2.ind with | _ i j => ?_
    induction e' using Sym2.ind with | _ k l => ?_
    rw [interior_segmentDrawing rfl, interior_segmentDrawing rfl]
    exact openSegment_inter_nonempty_of_convexIndependent hp hc he he'
      fun h1 => h (Subtype.ext h1)
  have h2 : (halvingGraph p).edgeSet.ncard = m := by
    have := two_mul_ncard_halvingFacets_of_convexIndependent hp hc ⟨m, by omega⟩
    rw [ncard_edgeSet_halvingGraph]
    omega
  rw [h1, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h3 := Sym2.card_subtype_not_diag (α := (halvingGraph p).edgeSet)
  rw [← Nat.card_eq_fintype_card (α := (halvingGraph p).edgeSet), Nat.card_coe_set_eq, h2] at h3
  rw [← h3]
  exact Fintype.card_congr (Equiv.refl _)

end TopComb.KSets
