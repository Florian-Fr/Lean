module

public import TopComb.Polytopes.Dissections
public import TopComb.SubwordComplexes.BallsAndSpheres
public import TopComb.SubwordComplexes.CrossingWords

/-!
# Multitriangulations of a convex polygon

Consider the convex polygon with the vertices `0, …, n - 1`. A diagonal `(a, b)` is *`k`-relevant*
if there are at least `k` vertices on both sides of it, that is, `a + k < b` and `b + k < a + n`.
The other diagonals do not occur in a set of `k + 1` pairwise crossing diagonals. The complex
`multitriangulationComplex k n` has as faces the nonempty sets of `k`-relevant diagonals without
`k + 1` pairwise crossing ones. Its facets are the `k`-triangulations; for `k = 1` they are the
triangulations.

* `TopComb.multitriangulationComplex_eq_subwordComplex`: **this complex is a subword complex** for
  the longest element of the symmetric group of `n - 2 k` elements. The word has a letter for every
  `k`-relevant diagonal, in lexicographic order; the letter of `(a, b)` is the transposition of
  `b - a - k - 1` and `b - a - k`. This is due to C. Stump, and in the language of pseudoline
  arrangements to V. Pilaud and M. Pocchiola.
* `TopComb.isCombinatorialSphere_multitriangulationComplex`,
  `TopComb.nonempty_homeomorph_sphere_multitriangulationComplex`: **it is a sphere of dimension
  `k (n - 2 k - 1) - 1`**, for `k ≥ 1` and `n ≥ 2 k + 2` (J. Jonsson).
* `TopComb.isVertexDecomposable_multitriangulationComplex`: it is vertex decomposable.
* `TopComb.map_mem_multitriangulationComplex_one_iff`: for `k = 1` it is the complex of the
  dissections of the polygon, the boundary complex of the dual of the associahedron; see
  `TopComb.Polytopes.dissectionComplex` and `TopComb.Polytopes.tightSystem_associahedron`.

## References

* C. Ceballos, J.-P. Labbé, C. Stump, *Subword complexes, cluster complexes, and generalized
  multi-associahedra*, arXiv:1108.1776.
* J. Jonsson, *Generalized triangulations and diagonal-free subsets of stack polyominoes*,
  J. Combin. Theory Ser. A 112 (2005), 117–142.
* V. Pilaud, M. Pocchiola, *Multitriangulations, pseudotriangulations and primitive sorting
  networks*, arXiv:1009.5344.
* C. Stump, *A new perspective on k-triangulations*, arXiv:1009.4101.
-/

@[expose] public section

open Finset TauCeti PreAbstractSimplicialComplex

namespace TopComb

open Multitriangulation SubwordComplex Polytopes

/-! ### The complex -/

/-- The `k`-relevant diagonals of the polygon with the vertices `0, …, n - 1`, in lexicographic
order: the pairs `(a, b)` with `a + k < b < n` and `b + k < a + n`. -/
def relevantDiagonals (k n : ℕ) : Finset (ℕ ×ₗ ℕ) :=
  ((range n ×ˢ range n).filter fun x => x.1 + k < x.2 ∧ x.2 + k < x.1 + n).map
    toLex.toEmbedding

theorem mem_relevantDiagonals {k n : ℕ} {x : ℕ ×ₗ ℕ} : x ∈ relevantDiagonals k n ↔
    (ofLex x).1 + k < (ofLex x).2 ∧ (ofLex x).2 < n ∧ (ofLex x).2 + k < (ofLex x).1 + n := by
  rw [relevantDiagonals, mem_map_equiv, mem_filter, mem_product, mem_range, mem_range]
  change ((ofLex x).1 < n ∧ (ofLex x).2 < n) ∧ (ofLex x).1 + k < (ofLex x).2 ∧
    (ofLex x).2 + k < (ofLex x).1 + n ↔ _
  omega

/-- The diagonals in `G` are pairwise crossing. -/
def PairwiseCrossing (G : Finset (ℕ ×ₗ ℕ)) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, x ≠ y → Crosses (ofLex x) (ofLex y) ∨ Crosses (ofLex y) (ofLex x)

/-- **The complex of the sets of diagonals without `k + 1` pairwise crossing ones** in the convex
polygon with `n` vertices. The vertices of the complex are the `k`-relevant diagonals. -/
def multitriangulationComplex (k n : ℕ) : PreAbstractSimplicialComplex (ℕ ×ₗ ℕ) where
  faces := {F | F.Nonempty ∧ F ⊆ relevantDiagonals k n ∧
    ∀ G ⊆ F, PairwiseCrossing G → G.card ≤ k}
  isRelLowerSet_faces := fun _ hF => ⟨hF.1, fun _ hG hne => ⟨hne, hG.trans hF.2.1, fun H hH =>
    hF.2.2 H (hH.trans hG)⟩⟩

theorem mem_multitriangulationComplex {k n : ℕ} {F : Finset (ℕ ×ₗ ℕ)} :
    F ∈ multitriangulationComplex k n ↔ F.Nonempty ∧ F ⊆ relevantDiagonals k n ∧
      ∀ G ⊆ F, PairwiseCrossing G → G.card ≤ k := Iff.rfl

/-! ### Crossing diagonals and chains -/

theorem PairwiseCrossing.mono {G H : Finset (ℕ ×ₗ ℕ)} (h : PairwiseCrossing G) (hH : H ⊆ G) :
    PairwiseCrossing H := fun x hx y hy => h x (hH hx) y (hH hy)

/-- Pairwise crossing diagonals outside of `T` give a chain. -/
theorem PairwiseCrossing.hasChain {T G : Finset (ℕ ×ₗ ℕ)} {c a b : ℕ} (hG : PairwiseCrossing G)
    (h : ∀ x ∈ G, x ∉ T ∧ (ofLex x).1 < a ∧ c ≤ (ofLex x).2 ∧ (ofLex x).2 < b) :
    HasChain T c G.card a b := by
  induction hn : G.card generalizing G a b with
  | zero => trivial
  | succ n ih =>
    obtain ⟨z, hz, hmax⟩ := exists_max_image G (fun x => (ofLex x).1) (card_pos.1 (by omega))
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h z hz
    refine ⟨(ofLex z).1, (ofLex z).2, h₂, h₄, h₃, h₁, ih (hG.mono (erase_subset z G))
      (fun x hx => ?_) (by rw [card_erase_of_mem hz, hn]; rfl)⟩
    obtain ⟨hxz, hx⟩ := mem_erase.1 hx
    obtain ⟨h₅, -, h₆, -⟩ := h x hx
    have h₇ := hmax x hx
    rcases hG x hx z hz hxz with ⟨h₈, -, h₉⟩ | ⟨h₈, -, -⟩
    · exact ⟨h₅, h₈, h₆, h₉⟩
    · omega

/-- A chain outside of `T` gives pairwise crossing diagonals; a long chain consists of diagonals
that are not too short and not too long. -/
theorem _root_.TopComb.Multitriangulation.HasChain.exists_pairwiseCrossing
    {T : Finset (ℕ ×ₗ ℕ)} {c t a b : ℕ} (h : HasChain T c t a b) (hac : a ≤ c) :
    ∃ G : Finset (ℕ ×ₗ ℕ), G.card = t ∧ PairwiseCrossing G ∧ ∀ x ∈ G, x ∉ T ∧
      (ofLex x).1 < a ∧ c ≤ (ofLex x).2 ∧ (ofLex x).2 < b ∧
        (ofLex x).1 + c + t ≤ a + (ofLex x).2 ∧ (ofLex x).2 + t ≤ b + (ofLex x).1 := by
  induction t generalizing a b with
  | zero => exact ⟨∅, rfl, by simp [PairwiseCrossing], by simp⟩
  | succ t ih =>
    obtain ⟨x, y, hx, hy, hc, hT, h⟩ := h
    obtain ⟨G, hG, hG', hG''⟩ := ih h (by omega)
    have hbound : t ≤ x ∧ c + t ≤ y := by
      rcases t.eq_zero_or_pos with rfl | ht
      · omega
      · have := h.le ht
        omega
    have hnot : toLex (x, y) ∉ G := fun h => (hG'' _ h).2.1.false
    refine ⟨insert (toLex (x, y)) G, by rw [card_insert_of_notMem hnot, hG], ?_, ?_⟩
    · have key : ∀ z ∈ G, Crosses (ofLex z) (x, y) := fun z hz => by
        have := hG'' z hz
        exact ⟨this.2.1, by dsimp only; omega, this.2.2.2.1⟩
      intro z hz z' hz' hne
      rcases mem_insert.1 hz with rfl | hz <;> rcases mem_insert.1 hz' with rfl | hz'
      · exact absurd rfl hne
      · exact Or.inr (key z' hz')
      · exact Or.inl (key z hz)
      · exact hG' z hz z' hz' hne
    · intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · refine ⟨hT, ?_⟩
        simp only [ofLex_toLex]
        omega
      · have := hG'' z hz
        exact ⟨this.1, by omega⟩

/-! ### The subword complex -/

variable {k r : ℕ}

theorem isAdmissible_of_mem {x : ℕ ×ₗ ℕ} (hx : x ∈ relevantDiagonals k (2 * k + r + 2)) :
    IsAdmissible k r x ∧ (ofLex x).2 < 2 * k + r + 2 := by
  have := mem_relevantDiagonals.1 hx
  exact ⟨⟨this.1, by omega⟩, this.2.1⟩

/-- **The criterion for sets without `k + 1` crossing diagonals**: a set `F` of `k`-relevant
diagonals has this property if and only if the Demazure product of the word of the other
`k`-relevant diagonals is the longest element. -/
theorem demazure_sdiff_eq_revPerm_iff {F : Finset (ℕ ×ₗ ℕ)} :
    demazure k r (relevantDiagonals k (2 * k + r + 2) \ F) = Fin.revPerm ↔
      ∀ G ⊆ F ∩ relevantDiagonals k (2 * k + r + 2), PairwiseCrossing G → G.card ≤ k := by
  rw [demazure_eq_revPerm_iff fun x hx => isAdmissible_of_mem (mem_sdiff.1 hx).1]
  constructor
  · intro h G hG hG'
    by_contra! hcard
    obtain ⟨H, hH, hH'⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hcard)
    obtain ⟨z, hz, hmax⟩ := exists_max_image H (fun x => (ofLex x).1) (card_pos.1 (by omega))
    have hHr : ∀ x ∈ H, x ∈ F ∧ x ∈ relevantDiagonals k (2 * k + r + 2) := fun x hx =>
      mem_inter.1 (hG (hH hx))
    refine h ((ofLex z).1 + 1) ?_
    rw [show k + 1 = H.card from hH'.symm]
    refine (hG'.mono hH).hasChain fun x hx => ⟨fun h' => (mem_sdiff.1 h').2 (hHr x hx).1,
      Nat.lt_succ_of_le (hmax x hx), ?_, (mem_relevantDiagonals.1 (hHr x hx).2).2.1⟩
    by_cases hxz : x = z
    · have := mem_relevantDiagonals.1 (hHr z hz).2
      rw [hxz]
      omega
    · have h₁ := hmax x hx
      rcases hG' x (hH hx) z (hH hz) hxz with ⟨-, h₂, -⟩ | ⟨h₂, -, -⟩ <;> omega
  · intro h c hc
    obtain ⟨G, hG, hG', hG''⟩ := hc.exists_pairwiseCrossing le_rfl
    refine absurd (h G (fun x hx => ?_) hG') (by omega)
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hG'' x hx
    have h₇ : x ∈ relevantDiagonals k (2 * k + r + 2) :=
      mem_relevantDiagonals.2 ⟨by omega, h₄, by omega⟩
    refine mem_inter.2 ⟨by_contra fun h₈ => h₁ (mem_sdiff.2 ⟨h₇, h₈⟩), h₇⟩

/-- The pairs that are reversed by the longest element. -/
theorem length_revPerm (m : ℕ) : (permCoxeterSystem m).length (Fin.revPerm : Equiv.Perm (Fin m)) =
    (univ.filter fun p : Fin m × Fin m => p.1 < p.2).card := by
  rw [permCoxeterSystem_length_eq_card_inversion]
  refine congrArg card (filter_congr fun p _ => ?_)
  rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev, and_self_iff]

/-- The permutation `i ↦ m - 1 - i` is the only one of maximal length. -/
theorem eq_revPerm_of_length_le {m : ℕ} {w : Equiv.Perm (Fin m)}
    (h : (permCoxeterSystem m).length (Fin.revPerm : Equiv.Perm (Fin m)) ≤
      (permCoxeterSystem m).length w) : w = Fin.revPerm := by
  rw [length_revPerm, permCoxeterSystem_length_eq_card_inversion] at h
  have h₁ := eq_of_subset_of_card_le
    (fun p hp => mem_filter.2 ⟨mem_univ p, (mem_filter.1 hp).2.1⟩) h
  have h₂ : StrictAnti w := fun i j hij =>
    (mem_filter.1 (h₁.symm ▸ mem_filter.2 ⟨mem_univ (i, j), hij⟩ : (i, j) ∈ univ.filter
      fun p : Fin m × Fin m => p.1 < p.2 ∧ w p.2 < w p.1)).2.2
  have h₃ : StrictMono fun i : Fin m => w i.rev := fun i j hij => h₂ (Fin.rev_lt_rev.2 hij)
  exact eq_revPerm_of_le fun i => (h₃.le_apply (x := i.rev)).trans_eq (by rw [Fin.rev_rev])

/-- **The complex of the sets of diagonals without `k + 1` crossing ones is a subword complex**: the
word consists of the letters of the `k`-relevant diagonals of the polygon with `2 k + r + 2`
vertices, and the element is the longest element of the symmetric group of `r + 2` elements
(C. Stump, *A new perspective on k-triangulations*, arXiv:1009.4101). -/
theorem multitriangulationComplex_eq_subwordComplex (k r : ℕ) :
    multitriangulationComplex k (2 * k + r + 2) = subwordComplex (permCoxeterSystem (r + 2))
      (letter k r) (relevantDiagonals k (2 * k + r + 2)) Fin.revPerm := by
  refine SetLike.ext fun F => ?_
  rw [mem_multitriangulationComplex, mem_subwordComplex_iff]
  refine and_congr_right' (and_congr_right fun hF => ?_)
  have h : (permCoxeterSystem (r + 2)).BruhatLE Fin.revPerm
      ((permCoxeterSystem (r + 2)).demazureProd (subword (letter k r)
        (relevantDiagonals k (2 * k + r + 2) \ F))) ↔
      demazure k r (relevantDiagonals k (2 * k + r + 2) \ F) = Fin.revPerm :=
    ⟨fun h => eq_revPerm_of_length_le h.length_le, fun h => by
      rw [← h]
      exact CoxeterSystem.bruhatLE_refl _ _⟩
  rw [h, demazure_sdiff_eq_revPerm_iff, inter_eq_left.2 hF]

/-! ### The number of the diagonals -/

/-- The number of the `k`-relevant diagonals. -/
theorem card_relevantDiagonals (k r : ℕ) : (relevantDiagonals k (2 * k + r + 2)).card =
    (permCoxeterSystem (r + 2)).length (Fin.revPerm : Equiv.Perm (Fin (r + 2))) +
      k * (r + 1) := by
  rw [length_revPerm, ← card_filter_add_card_filter_not fun x : ℕ ×ₗ ℕ => (ofLex x).1 < k,
    add_comm]
  congr 1
  · refine (card_nbij (fun p : Fin (r + 2) × Fin (r + 2) => toLex ((p.1 : ℕ) + k, p.2 + 2 * k))
      ?_ ?_ ?_).symm
    · intro p hp
      have h : (p.1 : ℕ) < p.2 := (mem_filter.1 hp).2
      refine mem_filter.2 ⟨mem_relevantDiagonals.2 ?_, ?_⟩
      · simp only [ofLex_toLex]
        omega
      · simp only [ofLex_toLex]
        omega
    · intro p _ p' _ h
      have h' : ((p.1 : ℕ) + k, (p.2 : ℕ) + 2 * k) = ((p'.1 : ℕ) + k, (p'.2 : ℕ) + 2 * k) :=
        toLex.injective h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro x hx
      obtain ⟨hx, hx'⟩ := mem_filter.1 hx
      obtain ⟨h₁, h₂, h₃⟩ := mem_relevantDiagonals.1 hx
      refine ⟨(⟨(ofLex x).1 - k, by omega⟩, ⟨(ofLex x).2 - 2 * k, by omega⟩),
        mem_filter.2 ⟨mem_univ _, Fin.lt_def.2 (by dsimp only; omega)⟩, ?_⟩
      exact ofLex.injective (Prod.ext (by change (ofLex x).1 - k + k = _; omega)
        (by change (ofLex x).2 - 2 * k + 2 * k = _; omega))
  · rw [← card_range k, ← card_range (r + 1), ← card_product, card_range]
    refine (card_nbij (fun p : ℕ × ℕ => toLex (p.1, p.1 + k + p.2 + 1)) ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨h₁, h₂⟩ := mem_product.1 hp
      rw [mem_range] at h₁ h₂
      refine mem_filter.2 ⟨mem_relevantDiagonals.2 ?_, h₁⟩
      simp only [ofLex_toLex]
      omega
    · intro p _ p' _ h
      have h' : (p.1, p.1 + k + p.2 + 1) = (p'.1, p'.1 + k + p'.2 + 1) := toLex.injective h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
      exact Prod.ext h₁ (by omega)
    · intro x hx
      obtain ⟨hx, hx'⟩ := mem_filter.1 hx
      obtain ⟨h₁, h₂, h₃⟩ := mem_relevantDiagonals.1 hx
      refine ⟨((ofLex x).1, (ofLex x).2 - (ofLex x).1 - k - 1), mem_product.2
        ⟨mem_range.2 hx', mem_range.2 (by omega)⟩, ?_⟩
      exact ofLex.injective (Prod.ext rfl (by
        change (ofLex x).1 + k + ((ofLex x).2 - (ofLex x).1 - k - 1) + 1 = _; omega))

/-! ### The sphere -/

theorem demazure_relevantDiagonals (k r : ℕ) :
    demazure k r (relevantDiagonals k (2 * k + r + 2)) = Fin.revPerm := by
  have h := (demazure_sdiff_eq_revPerm_iff (k := k) (r := r) (F := ∅)).2 fun G hG _ => by
    rw [empty_inter, subset_empty] at hG
    rw [hG, card_empty]
    exact Nat.zero_le k
  rwa [sdiff_empty] at h

variable {n : ℕ}

/-- The complex of the sets of diagonals without `k + 1` pairwise crossing ones is vertex
decomposable. -/
theorem isVertexDecomposable_multitriangulationComplex (hn : 2 * k + 2 ≤ n) :
    IsVertexDecomposable (multitriangulationComplex k n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 * k + 2 + r = 2 * k + r + 2 by omega, multitriangulationComplex_eq_subwordComplex]
  exact isVertexDecomposable_subwordComplex

/-- **The complex of the multitriangulations is a sphere.** Let `k ≥ 1` and `n ≥ 2 k + 2`. The
complex of the sets of `k`-relevant diagonals of the convex polygon with `n` vertices that do not
contain `k + 1` pairwise crossing diagonals is a combinatorial sphere of dimension
`k (n - 2 k - 1) - 1` (J. Jonsson; the proof by subword complexes is due to C. Stump, *A new
perspective on k-triangulations*, arXiv:1009.4101). -/
theorem isCombinatorialSphere_multitriangulationComplex (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    (multitriangulationComplex k n).IsCombinatorialSphere (k * (n - 2 * k - 1) - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 * k + 2 + r = 2 * k + r + 2 by omega, multitriangulationComplex_eq_subwordComplex,
    show 2 * k + r + 2 - 2 * k - 1 = r + 1 by omega]
  have h : 0 < k * (r + 1) := Nat.mul_pos hk r.succ_pos
  refine isCombinatorialSphere_subwordComplex ?_ (demazure_relevantDiagonals k r)
  rw [card_relevantDiagonals]
  omega

/-- **The space of the complex of the multitriangulations** is homeomorphic to the sphere of
dimension `k (n - 2 k - 1) - 1`. -/
theorem nonempty_homeomorph_sphere_multitriangulationComplex (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    Nonempty (Nerve.Poly (multitriangulationComplex k n) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k * (n - 2 * k - 1)))) 1) := by
  have h : k * (n - 2 * k - 1) - 1 + 1 = k * (n - 2 * k - 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hk (by omega))
  rw [← h]
  exact (isCombinatorialSphere_multitriangulationComplex hk hn).nonempty_homeomorph_sphere
    (A := (⊤ : AbstractSimplicialComplex (ℕ ×ₗ ℕ))) (PreAbstractSimplicialComplex.le_top _)

/-- **The number of the diagonals of a `k`-triangulation** is `k (n - 2 k - 1)`, and every face is
contained in such a set. -/
theorem isPure_multitriangulationComplex (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    IsPure (multitriangulationComplex k n) (k * (n - 2 * k - 1) - 1) :=
  (isCombinatorialSphere_multitriangulationComplex hk hn).isPure

/-! ### Triangulations -/

/-- The diagonals of the convex polygon with `n` vertices as pairs in lexicographic order. -/
def diagonalEmbedding (n : ℕ) : Diagonal n ↪ ℕ ×ₗ ℕ :=
  (Function.Embedding.subtype _).trans toLex.toEmbedding

/-- **Triangulations and the associahedron.** For `k = 1` the complex consists of the dissections of
the polygon. By `TopComb.Polytopes.tightSystem_associahedron` the dissections correspond to the
faces of the associahedron with the opposite order. -/
theorem map_mem_multitriangulationComplex_one_iff {N : Finset (Diagonal n)} :
    N.map (diagonalEmbedding n) ∈ multitriangulationComplex 1 n ↔ N ∈ dissectionComplex n := by
  rw [mem_multitriangulationComplex, mem_dissectionComplex, map_nonempty]
  refine and_congr_right' ⟨fun h p hp q hq hpq => ?_, fun h => ⟨fun x hx => ?_, fun G hG hG' => ?_⟩⟩
  · have h₁ := h.2 {diagonalEmbedding n p, diagonalEmbedding n q} (by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_map_of_mem _ hp, mem_map_of_mem _ hq⟩) (by
        intro x hx y hy hne
        rw [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [absurd rfl hne, Or.inl hpq, Or.inr hpq, absurd rfl hne])
    rw [card_pair fun e => by
      rw [(diagonalEmbedding n).injective e] at hpq
      exact hpq.1.false] at h₁
    omega
  · obtain ⟨p, -, rfl⟩ := mem_map.1 hx
    obtain ⟨⟨a, b⟩, h₁, h₂, h₃⟩ := p
    refine mem_relevantDiagonals.2 ?_
    change a + 1 < b ∧ b < n ∧ b + 1 < a + n
    simp only [ne_eq, Prod.mk.injEq, not_and] at h₁ h₂ h₃
    omega
  · refine card_le_one.2 fun x hx y hy => by_contra fun hne => ?_
    obtain ⟨p, hp, rfl⟩ := mem_map.1 (hG hx)
    obtain ⟨q, hq, rfl⟩ := mem_map.1 (hG hy)
    exact (hG' _ hx _ hy hne).elim (h p hp q hq) (h q hq p hp)

/-- The vertices of the complex for `k = 1` are the diagonals of the polygon. -/
theorem mem_range_diagonalEmbedding {x : ℕ ×ₗ ℕ} :
    x ∈ Set.range (diagonalEmbedding n) ↔ x ∈ relevantDiagonals 1 n := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ((map_mem_multitriangulationComplex_one_iff (N := {p})).2
      ((dissectionComplex n).singleton_mem p)).2.1 (mem_map_of_mem _ (mem_singleton_self p))
  · intro hx
    obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective x
    have h := mem_relevantDiagonals.1 hx
    simp only [ofLex_toLex] at h
    refine ⟨⟨(a, b), by dsimp only; omega, h.2.1, fun e => ?_⟩, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    omega

end TopComb
