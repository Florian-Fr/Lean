module

public import TopComb.Kneser.CubicalSphereCount
public import TopComb.Morse.ProductCells

/-!
# The cubical Kneser complex

The cubical Kneser complex `cubicalKneserComplex n k` is a subcomplex of the cube `[0, 1]ⁿ`. It is a
complex of products of simplices with factors indexed by `Fin n` and vertex set `Bool`: a cell `η`
is a face of the cube, given by the set `η i ⊆ {false, true}` for each coordinate `i`. The
coordinate `i` is fixed if `η i` has only one element. A face belongs to the complex if at least `k`
coordinates are fixed to `true` and at least `k` coordinates are fixed to `false`.

* `cubicalKneserIso`: the poset of cells is dual to the poset `KneserPair n k` of pairs of disjoint
  subsets of `Fin n` with at least `k` elements; a cell corresponds to the pair of the sets of the
  coordinates fixed to `true` and to `false`.
* `dim_add_card_add_card`: the dimension of a cell is the number of coordinates that are not fixed.
  `dim_le_of_mem_cubicalKneserComplex`, `exists_dim_eq`: for `n ≥ 2k` the complex has dimension
  `n - 2k`. `isMax_iff`, `isMin_iff`: the maximal cells and the vertices.
* `KneserPair.iccIso`: the intervals of the poset are Boolean lattices.
* `KneserPair.sphereCount n k`: the number of critical cells of the matching of
  `TopComb.Kneser.CubicalMatching` other than the critical vertex; `KneserPair.sphereCount_eq_sum`
  is a formula for it.
  `nonempty_homotopyEquiv_sphereBouquet_cubicalKneserComplex`: for `n ≥ 2k ≥ 2` the space of the
  complex is homotopy equivalent to a wedge of `sphereCount n k` spheres of dimension `n - 2k`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 17.3.4 and Definition
  17.29, pp. 305–306.
-/

@[expose] public section

open Finset OrderDual
open scoped ContinuousMap

namespace TopComb

open ProductComplex

variable {n k : ℕ}

/-! ### The complex -/

/-- The coordinates `i` that are fixed to `b` in the face `η` of the cube: `η i = {b}`. -/
def fixedCoords (b : Bool) (η : Fin n → NonemptyFinset Bool) : Finset (Fin n) :=
  univ.filter fun i => (!b) ∉ (η i).1

theorem mem_fixedCoords {b : Bool} {η : Fin n → NonemptyFinset Bool} {i : Fin n} :
    i ∈ fixedCoords b η ↔ (!b) ∉ (η i).1 := by simp [fixedCoords]

theorem mem_fixedCoords_iff_eq {b : Bool} {η : Fin n → NonemptyFinset Bool} {i : Fin n} :
    i ∈ fixedCoords b η ↔ η i = NonemptyFinset.single b := by
  rw [mem_fixedCoords, Subtype.ext_iff, NonemptyFinset.coe_single]
  have h := (η i).2
  generalize (η i).1 = S at h ⊢
  revert b S
  decide

/-- A face of a cell has more fixed coordinates. -/
theorem fixedCoords_antitone (b : Bool) :
    Antitone (fixedCoords b : (Fin n → NonemptyFinset Bool) → Finset (Fin n)) :=
  fun _ _ h i hi => mem_fixedCoords.mpr fun hc => mem_fixedCoords.mp hi (h i hc)

theorem disjoint_fixedCoords (η : Fin n → NonemptyFinset Bool) :
    Disjoint (fixedCoords true η) (fixedCoords false η) := disjoint_left.mpr fun i h h' => by
  rw [mem_fixedCoords_iff_eq] at h h'
  exact absurd (NonemptyFinset.single_injective (h.symm.trans h')) (by decide)

variable (n k) in
/-- **The cubical Kneser complex**, as a subcomplex of the cube: the faces with at least `k`
coordinates fixed to `true` and at least `k` coordinates fixed to `false`. -/
def cubicalKneserComplex : ProductComplex (Fin n) Bool where
  carrier := {η | k ≤ #(fixedCoords true η) ∧ k ≤ #(fixedCoords false η)}
  lower' _ _ h hη := ⟨hη.1.trans (card_le_card (fixedCoords_antitone true h)),
    hη.2.trans (card_le_card (fixedCoords_antitone false h))⟩

theorem mem_cubicalKneserComplex {η : Fin n → NonemptyFinset Bool} :
    η ∈ cubicalKneserComplex n k ↔
      k ≤ #(fixedCoords true η) ∧ k ≤ #(fixedCoords false η) := Iff.rfl

/-- The pair of the sets of the coordinates fixed to `true` and to `false`. -/
def toKneserPair (η : cubicalKneserComplex n k) : KneserPair n k :=
  ⟨(fixedCoords true η.1, fixedCoords false η.1), η.2.1, η.2.2, disjoint_fixedCoords η.1⟩

/-- The face of the cube with the coordinates in `A` fixed to `true` and those in `B` to `false`. -/
def cubeFace (A B : Finset (Fin n)) (h : Disjoint A B) (i : Fin n) : NonemptyFinset Bool :=
  ⟨univ.filter fun b => if b then i ∉ B else i ∉ A, by
    by_cases hi : i ∈ A
    · exact ⟨true, mem_filter.mpr ⟨mem_univ _, disjoint_left.mp h hi⟩⟩
    · exact ⟨false, mem_filter.mpr ⟨mem_univ _, hi⟩⟩⟩

@[simp] theorem fixedCoords_true_cubeFace {A B : Finset (Fin n)} (h : Disjoint A B) :
    fixedCoords true (cubeFace A B h) = A := by
  ext i
  simp [mem_fixedCoords, cubeFace]

@[simp] theorem fixedCoords_false_cubeFace {A B : Finset (Fin n)} (h : Disjoint A B) :
    fixedCoords false (cubeFace A B h) = B := by
  ext i
  simp [mem_fixedCoords, cubeFace]

/-- The faces of the cube are ordered by the reverse inclusion of the sets of fixed coordinates. -/
theorem le_iff_fixedCoords {η θ : Fin n → NonemptyFinset Bool} :
    η ≤ θ ↔ fixedCoords true θ ⊆ fixedCoords true η ∧
      fixedCoords false θ ⊆ fixedCoords false η := by
  refine ⟨fun h => ⟨fixedCoords_antitone _ h, fixedCoords_antitone _ h⟩, fun h i b hb => ?_⟩
  by_contra hc
  cases b with
  | false => exact mem_fixedCoords.mp (h.1 (mem_fixedCoords.mpr hc)) hb
  | true => exact mem_fixedCoords.mp (h.2 (mem_fixedCoords.mpr hc)) hb

variable (n k) in
/-- **The poset of the cells of the cubical Kneser complex** is the dual of the poset of the pairs
of disjoint subsets of `Fin n` with at least `k` elements. -/
def cubicalKneserIso : cubicalKneserComplex n k ≃o (KneserPair n k)ᵒᵈ where
  toFun η := toDual (toKneserPair η)
  invFun p := ⟨cubeFace (ofDual p).1.1 (ofDual p).1.2 (ofDual p).2.2.2, by
    rw [mem_cubicalKneserComplex, fixedCoords_true_cubeFace, fixedCoords_false_cubeFace]
    exact ⟨(ofDual p).2.1, (ofDual p).2.2.1⟩⟩
  left_inv η := by
    have h := disjoint_fixedCoords η.1
    exact Subtype.ext <| le_antisymm
      (le_iff_fixedCoords.mpr
        ⟨(fixedCoords_true_cubeFace h).ge, (fixedCoords_false_cubeFace h).ge⟩)
      (le_iff_fixedCoords.mpr
        ⟨(fixedCoords_true_cubeFace h).le, (fixedCoords_false_cubeFace h).le⟩)
  right_inv p := congrArg toDual <| Subtype.ext <|
    Prod.ext (fixedCoords_true_cubeFace (ofDual p).2.2.2)
      (fixedCoords_false_cubeFace (ofDual p).2.2.2)
  map_rel_iff' := le_iff_fixedCoords.symm

@[simp] theorem ofDual_cubicalKneserIso (η : cubicalKneserComplex n k) :
    (ofDual (cubicalKneserIso n k η)).1 = (fixedCoords true η.1, fixedCoords false η.1) := rfl

/-! ### Dimension -/

/-- **The dimension** of a face of the cube is the number of the coordinates that are not fixed. -/
theorem dim_add_card_add_card (η : Fin n → NonemptyFinset Bool) :
    dim η + #(fixedCoords true η) + #(fixedCoords false η) = n := by
  rw [dim, fixedCoords, fixedCoords, card_filter, card_filter, ← sum_add_distrib,
    ← sum_add_distrib]
  refine (sum_congr rfl fun i _ => ?_).trans (Fin.sum_const n 1 |>.trans (by simp))
  have h := (η i).2
  generalize (η i).1 = S at h ⊢
  revert S
  decide

/-- The dimension of the cubical Kneser complex is at most `n - 2k`. -/
theorem dim_le_of_mem_cubicalKneserComplex {η : Fin n → NonemptyFinset Bool}
    (h : η ∈ cubicalKneserComplex n k) : dim η ≤ n - 2 * k := by
  have := dim_add_card_add_card η
  have := h.1
  have := h.2
  omega

/-- **The maximal cells**: a cell is maximal if and only if exactly `k` coordinates are fixed to
`true` and exactly `k` coordinates are fixed to `false`. -/
theorem isMax_iff {η : cubicalKneserComplex n k} :
    IsMax η ↔ #(fixedCoords true η.1) = k ∧ #(fixedCoords false η.1) = k := by
  constructor
  · intro h
    obtain ⟨A, hA, hA'⟩ := exists_subset_card_eq η.2.1
    obtain ⟨B, hB, hB'⟩ := exists_subset_card_eq η.2.2
    have hAB : Disjoint A B := (disjoint_fixedCoords η.1).mono hA hB
    have hθ : cubeFace A B hAB ∈ cubicalKneserComplex n k := by
      rw [mem_cubicalKneserComplex, fixedCoords_true_cubeFace, fixedCoords_false_cubeFace]
      exact ⟨hA'.ge, hB'.ge⟩
    have hle : η ≤ ⟨_, hθ⟩ := le_iff_fixedCoords.mpr
      ⟨(fixedCoords_true_cubeFace hAB).trans_subset hA,
        (fixedCoords_false_cubeFace hAB).trans_subset hB⟩
    have h' := le_iff_fixedCoords.mp (h hle)
    rw [fixedCoords_true_cubeFace, fixedCoords_false_cubeFace] at h'
    exact ⟨le_antisymm ((card_le_card h'.1).trans hA'.le) η.2.1,
      le_antisymm ((card_le_card h'.2).trans hB'.le) η.2.2⟩
  · intro h θ hθ
    have h' := le_iff_fixedCoords.mp hθ
    refine le_iff_fixedCoords.mpr ⟨?_, ?_⟩
    · exact (eq_of_subset_of_card_le h'.1 (h.1.trans_le θ.2.1)).ge
    · exact (eq_of_subset_of_card_le h'.2 (h.2.trans_le θ.2.2)).ge

/-- All maximal cells have dimension `n - 2k`. -/
theorem dim_eq_of_isMax {η : cubicalKneserComplex n k} (h : IsMax η) : dim η.1 = n - 2 * k := by
  have := dim_add_card_add_card η.1
  have := isMax_iff.mp h
  omega

/-- For `n ≥ 2k` the dimension `n - 2k` occurs. -/
theorem exists_dim_eq (h : 2 * k ≤ n) : ∃ η : cubicalKneserComplex n k, dim η.1 = n - 2 * k := by
  obtain ⟨η, hη⟩ := (Set.toFinite (Set.univ : Set (cubicalKneserComplex n k))).exists_maximal
    ⟨(cubicalKneserIso n k).symm (toDual (KneserPair.base h)), trivial⟩
  exact ⟨η, dim_eq_of_isMax fun θ hθ => hη.2 trivial hθ⟩

/-- **The vertices**: a cell is minimal if and only if all coordinates are fixed, that is, if it
corresponds to a pair `(S, Sᶜ)`. -/
theorem isMin_iff {η : cubicalKneserComplex n k} :
    IsMin η ↔ fixedCoords false η.1 = (fixedCoords true η.1)ᶜ := by
  have key : IsMin η ↔ dim η.1 = 0 := by
    rw [ProductComplex.isMin_iff, dim_eq_zero_iff]
  have h := dim_add_card_add_card η.1
  have hsub : fixedCoords false η.1 ⊆ (fixedCoords true η.1)ᶜ := fun i hi =>
    mem_compl.mpr (disjoint_right.mp (disjoint_fixedCoords η.1) hi)
  have hc := card_compl (fixedCoords true η.1)
  rw [Fintype.card_fin] at hc
  rw [key]
  constructor
  · exact fun h₀ => eq_of_subset_of_card_le hsub (by omega)
  · intro e
    rw [e, hc] at h
    have := card_le_univ (fixedCoords true η.1)
    rw [Fintype.card_fin] at this
    omega

/-- The vertices of the cubical Kneser complex correspond to the subsets of `Fin n` with between `k`
and `n - k` elements. -/
theorem vertexCell_mem_cubicalKneserComplex {φ : Fin n → Bool} :
    vertexCell φ ∈ cubicalKneserComplex n k ↔
      k ≤ #(univ.filter fun i => φ i = true) ∧ #(univ.filter fun i => φ i = true) ≤ n - k := by
  have h (b : Bool) : fixedCoords b (vertexCell φ) = univ.filter fun i => φ i = b := by
    ext i
    rw [mem_fixedCoords_iff_eq, vertexCell_apply, mem_filter]
    exact ⟨fun e => ⟨mem_univ i, NonemptyFinset.single_injective e⟩, fun e => by rw [e.2]⟩
  rw [mem_cubicalKneserComplex, h, h]
  have h₂ := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => φ i = true
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h₂
  omega

/-! ### Intervals -/

namespace KneserPair

/-- **The intervals of the poset of pairs are Boolean lattices.** For `p = (A, B) ≤ q = (A', B')`
the interval `[p, q]` is isomorphic to the poset of the subsets of `(A' ∪ B') ∖ (A ∪ B)`. -/
def iccIso {p q : KneserPair n k} (h : p ≤ q) :
    Set.Icc p q ≃o Set.Iic ((q.1.1 ∪ q.1.2) \ (p.1.1 ∪ p.1.2)) where
  toFun r := ⟨(r.1.1.1 ∪ r.1.1.2) \ (p.1.1 ∪ p.1.2),
    sdiff_subset_sdiff (union_subset_union r.2.2.1 r.2.2.2) le_rfl⟩
  invFun T := ⟨⟨(p.1.1 ∪ T.1 ∩ q.1.1, p.1.2 ∪ T.1 ∩ q.1.2),
      p.2.1.trans (card_le_card subset_union_left),
      p.2.2.1.trans (card_le_card subset_union_left),
      q.2.2.2.mono (union_subset h.1 inter_subset_right) (union_subset h.2 inter_subset_right)⟩,
    ⟨subset_union_left, subset_union_left⟩,
    union_subset h.1 inter_subset_right, union_subset h.2 inter_subset_right⟩
  left_inv r := by
    have h₁ := r.2.1.1
    have h₂ := r.2.1.2
    have h₃ := r.2.2.1
    have h₄ := r.2.2.2
    have hq := disjoint_left.mp q.2.2.2
    refine Subtype.ext (Subtype.ext (Prod.ext (Finset.ext fun i => ?_) (Finset.ext fun i => ?_)))
    all_goals
      have h₁ := @h₁ i
      have h₂ := @h₂ i
      have h₃ := @h₃ i
      have h₄ := @h₄ i
      have hq := @hq i
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
  right_inv T := by
    have hT := T.2
    have hq := disjoint_left.mp q.2.2.2
    refine Subtype.ext (Finset.ext fun i => ?_)
    have hT := @hT i
    simp only [mem_union, mem_sdiff] at hT
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  map_rel_iff' := by
    intro r s
    constructor
    · intro hrs
      have hrs : (r.1.1.1 ∪ r.1.1.2) \ (p.1.1 ∪ p.1.2) ⊆
        (s.1.1.1 ∪ s.1.1.2) \ (p.1.1 ∪ p.1.2) := hrs
      have hq := disjoint_left.mp q.2.2.2
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      all_goals
        have h₁ : i ∈ r.1.1.1 → i ∈ q.1.1 := fun h => r.2.2.1 h
        have h₂ : i ∈ r.1.1.2 → i ∈ q.1.2 := fun h => r.2.2.2 h
        have h₃ : i ∈ s.1.1.1 → i ∈ q.1.1 := fun h => s.2.2.1 h
        have h₄ : i ∈ s.1.1.2 → i ∈ q.1.2 := fun h => s.2.2.2 h
        have h₅ : i ∈ p.1.1 → i ∈ s.1.1.1 := fun h => s.2.1.1 h
        have h₆ : i ∈ p.1.2 → i ∈ s.1.1.2 := fun h => s.2.1.2 h
        have hq := @hq i
        have hrs := @hrs i
        simp only [mem_union, mem_sdiff] at hrs
        tauto
    · exact fun hrs => sdiff_subset_sdiff (union_subset_union hrs.1 hrs.2) le_rfl

/-! ### The homotopy type -/

variable (n k) in
/-- The number of the critical cells of the matching other than the critical vertex: the number of
the pairs `(A, B)` of disjoint `k`-element subsets of `Fin n` such that the largest element `m ∉ B`
belongs to `A` and the largest element `t < m` with `t ∉ A` exists and belongs to `B`. -/
def sphereCount : ℕ := Fintype.card {p : KneserPair n k // IsCriticalPair p}

/-- A formula for the number of the spheres. -/
theorem sphereCount_eq_sum (hk : 1 ≤ k) (h : 2 * k ≤ n) : sphereCount n k =
    ∑ m ∈ Ico k n, m.choose (k - 1) * (m - k).choose (n - 2 * k) := card_isCriticalPair hk h

end KneserPair

open KneserPair

variable (n k) in
/-- **The matching on the cells of the cubical Kneser complex.** -/
noncomputable def cubicalKneserMatching : PosetMatching (cubicalKneserComplex n k) :=
  (matching n k).comap (cubicalKneserIso n k).toOrderEmbedding

theorem isAcyclic_cubicalKneserMatching (hk : 1 ≤ k) : (cubicalKneserMatching n k).IsAcyclic :=
  (isAcyclic_matching hk).comap _

/-- The critical cells of the matching are the vertex that corresponds to the pair
`({0, …, k - 1}, {k, …, n - 1})` and the cells that correspond to the critical pairs. -/
theorem mem_critical_cubicalKneserMatching (hk : 1 ≤ k) (h : 2 * k ≤ n)
    {η : cubicalKneserComplex n k} : η ∈ (cubicalKneserMatching n k).critical ↔
      toKneserPair η = base h ∨ IsCriticalPair (toKneserPair η) :=
  (PosetMatching.mem_critical_comap_orderIso _).trans (mem_critical_matching hk h)

/-- All critical cells other than the critical vertex have dimension `n - 2k`. -/
theorem dim_of_isCriticalPair {η : cubicalKneserComplex n k}
    (h : IsCriticalPair (toKneserPair η)) : dim η.1 = n - 2 * k :=
  dim_eq_of_isMax (isMax_iff.mpr ⟨h.1, h.2.1⟩)

/-- The critical vertex has dimension `0`. -/
theorem dim_of_eq_base (h : 2 * k ≤ n) {η : cubicalKneserComplex n k}
    (hη : toKneserPair η = base h) : dim η.1 = 0 := by
  have h₀ := dim_add_card_add_card η.1
  have h₁ : #(fixedCoords true η.1) = k := (congrArg (fun p => #p.1.1) hη).trans (card_base_fst h)
  have h₂ : #(fixedCoords false η.1) = n - k :=
    (congrArg (fun p => #p.1.2) hη).trans (card_base_snd h)
  omega

/-- **The homotopy type of the cubical Kneser complex.** For `n ≥ 2k ≥ 2` it is a wedge of
`sphereCount n k` spheres of dimension `n - 2k`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_cubicalKneserComplex (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    Nonempty ((cubicalKneserComplex n k).pointSet ≃ₕ
      TopCat.sphereBouquet (sphereCount n k) (n - 2 * k)) := by
  let v := (cubicalKneserIso n k).symm (toDual (base h))
  have hv : toKneserPair v = base h :=
    congrArg ofDual ((cubicalKneserIso n k).apply_symm_apply (toDual (base h)))
  have hv' (η : cubicalKneserComplex n k) : η = v ↔ toKneserPair η = base h := by
    refine ⟨fun e => e ▸ hv, fun e => (cubicalKneserIso n k).injective ?_⟩
    exact congrArg toDual (e.trans hv.symm)
  obtain ⟨f⟩ := nonempty_homotopyEquiv_sphereBouquet (isAcyclic_cubicalKneserMatching hk)
    ((mem_critical_cubicalKneserMatching hk h).mpr (Or.inl hv)) (dim_of_eq_base h hv) (n - 2 * k)
    fun η hη hne => dim_of_isCriticalPair
      (((mem_critical_cubicalKneserMatching hk h).mp hη).resolve_left fun e => hne ((hv' η).mpr e))
  have hcard : Nat.card {η // η ∈ (cubicalKneserMatching n k).critical ∧ η ≠ v} =
      sphereCount n k := by
    rw [sphereCount, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (((cubicalKneserIso n k).toEquiv.trans ofDual).subtypeEquiv fun η => ?_)
    change _ ↔ IsCriticalPair (toKneserPair η)
    rw [mem_critical_cubicalKneserMatching hk h, ne_eq, hv']
    constructor
    · exact fun hη => hη.1.resolve_left hη.2
    · exact fun hη => ⟨Or.inr hη, fun e => not_isCriticalPair_base hk h (e ▸ hη)⟩
  rw [hcard] at f
  exact ⟨f⟩

end TopComb
