module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Greedoids

A *greedoid* on a set `E` is a family of finite subsets of `E`, called *feasible*, such that the
empty set is feasible (G1), every nonempty feasible set `A` has an element `x` for which `A ∖ {x}`
is feasible (G2), and for feasible sets `A` and `B` with `|A| > |B|` there is an `x ∈ A ∖ B` such
that `B ∪ {x}` is feasible (G3). It is an *interval greedoid* if for feasible sets `A ⊂ B ⊂ C` and
`x ∉ C` such that `A ∪ {x}` and `C ∪ {x}` are feasible also `B ∪ {x}` is feasible (G4).

* `TopComb.Greedoids.Greedoid`, `TopComb.Greedoids.Greedoid.IsInterval`: the definitions.
* `TopComb.Greedoids.Greedoid.IsBase`, `TopComb.Greedoids.Greedoid.rank`: bases, which are the
  maximal feasible sets, and the rank; all bases have the same cardinality (`IsBase.card_eq`).
* `TopComb.Greedoids.Greedoid.IsKConnected`: `k`-connected greedoids.
* `TopComb.Greedoids.Greedoid.contract`: the contraction of a feasible set.
* `TopComb.Greedoids.Greedoid.IsInterval.union`: in an interval greedoid the union of two feasible
  sets that are contained in a feasible set is feasible.
* `TopComb.Greedoids.ofMatroid`: the independent sets of a matroid form an interval greedoid, which
  is `k`-connected for all `k`; `TopComb.Greedoids.exists_ofMatroid_eq_iff`: the greedoids of
  matroids are those in which subsets of feasible sets are feasible.

## References

* B. Korte, L. Lovász, R. Schrader, *Greedoids*, Springer, 1991.
* A. Björner, B. Korte, L. Lovász, *Homotopy properties of greedoids*, Adv. in Appl. Math. 6 (1985),
  447–494.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6.
-/

@[expose] public section

open Finset

namespace TopComb.Greedoids

variable {E : Type*} [DecidableEq E]

/-- **Greedoids**, by the axioms (G1), (G2) and (G3) for the family of feasible sets. -/
structure Greedoid (E : Type*) [DecidableEq E] where
  /-- The feasible sets. -/
  Feasible : Finset E → Prop
  /-- (G1) The empty set is feasible. -/
  feasible_empty : Feasible ∅
  /-- (G2) Every nonempty feasible set has an element whose removal gives a feasible set. -/
  exists_erase : ∀ ⦃A⦄, Feasible A → A.Nonempty → ∃ x ∈ A, Feasible (A.erase x)
  /-- (G3) The exchange property. -/
  exists_insert : ∀ ⦃A B⦄, Feasible A → Feasible B → B.card < A.card →
    ∃ x ∈ A, x ∉ B ∧ Feasible (insert x B)

namespace Greedoid

variable (F : Greedoid E) {A B C : Finset E} {x : E} {k r : ℕ}

@[ext]
theorem ext {F F' : Greedoid E} (h : ∀ A, F.Feasible A ↔ F'.Feasible A) : F = F' := by
  obtain ⟨f, _, _, _⟩ := F
  obtain ⟨f', _, _, _⟩ := F'
  obtain rfl : f = f' := funext fun A => propext (h A)
  rfl

/-- (G4) **Interval greedoids.** -/
def IsInterval : Prop :=
  ∀ ⦃A B C x⦄, F.Feasible A → F.Feasible B → F.Feasible C → A ⊂ B → B ⊂ C → x ∉ C →
    F.Feasible (insert x A) → F.Feasible (insert x C) → F.Feasible (insert x B)

/-- The **bases** of a greedoid are its maximal feasible sets. -/
def IsBase (B : Finset E) : Prop := Maximal F.Feasible B

/-- The **rank** of a greedoid is the largest cardinality of a feasible set. -/
noncomputable def rank : ℕ := sSup {n | ∃ A, F.Feasible A ∧ A.card = n}

/-- **`k`-connected greedoids**: for every feasible set `A` there is a feasible set `B ⊇ A` with
`min (k, r - |A|)` further elements, where `r` is the rank, such that all sets between `A` and `B`
are feasible. -/
def IsKConnected (k : ℕ) : Prop :=
  ∀ ⦃A⦄, F.Feasible A → ∃ B, F.Feasible B ∧ A ⊆ B ∧ (B \ A).card = min k (F.rank - A.card) ∧
    ∀ C, A ⊆ C → C ⊆ B → F.Feasible C

variable {F}

theorem IsBase.feasible (h : F.IsBase B) : F.Feasible B := h.prop

/-- (G4) for sets that may coincide. -/
theorem IsInterval.insert_feasible (h : F.IsInterval) (hA : F.Feasible A) (hB : F.Feasible B)
    (hC : F.Feasible C) (hAB : A ⊆ B) (hBC : B ⊆ C) (hx : x ∉ C) (hAx : F.Feasible (insert x A))
    (hCx : F.Feasible (insert x C)) : F.Feasible (insert x B) := by
  rcases hAB.eq_or_ssubset with rfl | hAB
  · exact hAx
  rcases hBC.eq_or_ssubset with rfl | hBC
  · exact hCx
  · exact h hA hB hC hAB hBC hx hAx hCx

/-- A feasible set `B` can be enlarged by elements of a larger feasible set `A`, up to every
cardinality that is at most the cardinality of `A`. -/
theorem exists_superset (hA : F.Feasible A) (hB : F.Feasible B) {n : ℕ} (hBn : B.card ≤ n)
    (hn : n ≤ A.card) : ∃ C, F.Feasible C ∧ B ⊆ C ∧ C ⊆ B ∪ A ∧ C.card = n := by
  induction n, hBn using Nat.le_induction with
  | base => exact ⟨B, hB, Subset.rfl, subset_union_left, rfl⟩
  | succ n hBn ih =>
    obtain ⟨C, hC, hBC, hCA, hCn⟩ := ih (by omega)
    obtain ⟨x, hx, hxC, h⟩ := F.exists_insert hA hC (by omega)
    exact ⟨insert x C, h, hBC.trans (subset_insert _ _),
      insert_subset (mem_union_right _ hx) hCA, by rw [card_insert_of_notMem hxC, hCn]⟩

section Rank

variable [Finite E]

theorem card_le_rank (hA : F.Feasible A) : A.card ≤ F.rank := by
  have := Fintype.ofFinite E
  exact le_csSup ⟨Fintype.card E, by rintro _ ⟨A, -, rfl⟩; exact A.card_le_univ⟩ ⟨A, hA, rfl⟩

variable (F) in
theorem exists_card_eq_rank : ∃ A, F.Feasible A ∧ A.card = F.rank := by
  have := Fintype.ofFinite E
  exact Nat.sSup_mem (s := {n | ∃ A, F.Feasible A ∧ A.card = n}) ⟨0, ∅, F.feasible_empty, rfl⟩
    ⟨Fintype.card E, by rintro _ ⟨A, -, rfl⟩; exact A.card_le_univ⟩

/-- The bases are the feasible sets whose cardinality is the rank. -/
theorem isBase_iff : F.IsBase B ↔ F.Feasible B ∧ B.card = F.rank := by
  constructor
  · intro h
    refine ⟨h.feasible, (card_le_rank h.feasible).eq_of_not_lt fun hlt => ?_⟩
    obtain ⟨A, hA, hAr⟩ := F.exists_card_eq_rank
    obtain ⟨x, -, hx, h'⟩ := F.exists_insert hA h.feasible (hAr ▸ hlt)
    exact hx (h.le_of_ge h' (subset_insert _ _) (mem_insert_self x B))
  · rintro ⟨h, hB⟩
    exact ⟨h, fun A hA hBA => (eq_of_subset_of_card_le hBA (hB ▸ card_le_rank hA)).ge⟩

theorem IsBase.card (h : F.IsBase B) : B.card = F.rank := (isBase_iff.1 h).2

/-- **All bases have the same cardinality.** -/
theorem IsBase.card_eq (h : F.IsBase B) (h' : F.IsBase A) : B.card = A.card :=
  h.card.trans h'.card.symm

/-- Every feasible set is contained in a base, and the further elements can be taken from any given
base. -/
theorem exists_isBase_superset (hA : F.Feasible A) (hB : F.IsBase B) :
    ∃ B', F.IsBase B' ∧ A ⊆ B' ∧ B' ⊆ A ∪ B := by
  obtain ⟨C, hC, h1, h2, h3⟩ := exists_superset hB.feasible hA (hB.card ▸ card_le_rank hA) le_rfl
  exact ⟨C, isBase_iff.2 ⟨hC, h3.trans hB.card⟩, h1, h2⟩

variable (F) in
theorem exists_isBase : ∃ B, F.IsBase B := by
  obtain ⟨A, hA, hAr⟩ := F.exists_card_eq_rank
  exact ⟨A, isBase_iff.2 ⟨hA, hAr⟩⟩

theorem rank_eq (hB : F.Feasible B) (h : ∀ A, F.Feasible A → A.card ≤ B.card) :
    F.rank = B.card := by
  obtain ⟨A, hA, hAr⟩ := F.exists_card_eq_rank
  exact le_antisymm (hAr ▸ h A hA) (card_le_rank hB)

omit [Finite E] in
/-- A `k`-connected greedoid is `j`-connected for `j ≤ k`. -/
theorem IsKConnected.mono {j : ℕ} (h : F.IsKConnected k) (hjk : j ≤ k) : F.IsKConnected j := by
  intro A hA
  obtain ⟨B, hB, hAB, hBA, hC⟩ := h hA
  obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq (s := B \ A) (n := min j (F.rank - A.card))
    (by omega)
  have hDA : A ∪ D ⊆ B := union_subset hAB (hD.trans sdiff_subset)
  refine ⟨A ∪ D, hC _ subset_union_left hDA, subset_union_left, ?_, fun C h1 h2 =>
    hC C h1 (h2.trans hDA)⟩
  rw [union_sdiff_left, sdiff_eq_self_of_disjoint, hDc]
  exact disjoint_of_subset_left hD sdiff_disjoint

end Rank

/-! ### Unions in interval greedoids -/

/-- A nonempty feasible set `A ⊋ B` contains a feasible set with one element less that contains the
feasible set `B`. -/
theorem exists_erase_superset (hA : F.Feasible A) (hB : F.Feasible B) (hBA : B ⊂ A) :
    ∃ x ∈ A, x ∉ B ∧ F.Feasible (A.erase x) := by
  have h := card_lt_card hBA
  obtain ⟨C, hC, h1, h2, h3⟩ := exists_superset hA hB (n := A.card - 1) (by omega) (by omega)
  rw [union_eq_right.2 hBA.subset] at h2
  obtain ⟨x, hxA, hxC⟩ := exists_of_ssubset (h2.ssubset_of_ne fun h => by subst h; omega)
  refine ⟨x, hxA, fun hx => hxC (h1 hx), ?_⟩
  have h4 : C = A.erase x := eq_of_subset_of_card_le
    (fun y hy => mem_erase.2 ⟨fun h => hxC (h ▸ hy), h2 hy⟩) (by rw [card_erase_of_mem hxA]; omega)
  exact h4 ▸ hC

/-- On the way from a feasible set `B` to a larger feasible set `C` every element `x` of `C ∖ B` is
added at some step. -/
theorem exists_insert_between (hB : F.Feasible B) (hC : F.Feasible C) (hBC : B ⊆ C) (hx : x ∈ C)
    (hxB : x ∉ B) : ∃ D, F.Feasible D ∧ B ⊆ D ∧ x ∉ D ∧ F.Feasible (insert x D) := by
  induction hn : C.card - B.card generalizing B with
  | zero =>
    exact absurd (eq_of_subset_of_card_le hBC (by omega) ▸ hx) hxB
  | succ n ih =>
    obtain ⟨y, hy, hyB, h⟩ := F.exists_insert hC hB (by omega)
    by_cases hxy : x = y
    · exact ⟨B, hB, Subset.rfl, hxB, hxy ▸ h⟩
    · obtain ⟨D, hD, h1, h2, h3⟩ := ih h (insert_subset hy hBC)
        (fun h' => (mem_insert.1 h').elim hxy hxB) (by rw [card_insert_of_notMem hyB]; omega)
      exact ⟨D, hD, (subset_insert _ _).trans h1, h2, h3⟩

/-- **Unions in interval greedoids**: if two feasible sets are contained in a feasible set, then
their union is feasible. -/
theorem IsInterval.union (h : F.IsInterval) (hA : F.Feasible A) (hB : F.Feasible B)
    (hC : F.Feasible C) (hAC : A ⊆ C) (hBC : B ⊆ C) : F.Feasible (A ∪ B) := by
  induction hn : A.card generalizing A with
  | zero => rwa [card_eq_zero.1 hn, empty_union]
  | succ n ih =>
    obtain ⟨x, hx, hxA⟩ := F.exists_erase hA (card_pos.1 (by omega))
    have h1 := ih hxA ((erase_subset _ _).trans hAC) (by rw [card_erase_of_mem hx]; omega)
    have h2 : insert x (A.erase x ∪ B) = A ∪ B := by rw [← insert_union, insert_erase hx]
    by_cases hxB : x ∈ A.erase x ∪ B
    · rwa [← h2, insert_eq_of_mem hxB]
    · obtain ⟨D, hD, h3, h4, h5⟩ := exists_insert_between h1 hC
        (union_subset ((erase_subset _ _).trans hAC) hBC) (hAC hx) hxB
      rw [← h2]
      exact h.insert_feasible hxA h1 hD subset_union_left h3 h4 (by rwa [insert_erase hx]) h5

/-- A set of elements whose singletons are feasible is feasible if it is contained in a feasible
set. -/
theorem IsInterval.feasible_of_forall_singleton (h : F.IsInterval) (hC : F.Feasible C)
    (hAC : A ⊆ C) (hA : ∀ x ∈ A, F.Feasible {x}) : F.Feasible A := by
  induction A using Finset.induction_on with
  | empty => exact F.feasible_empty
  | insert x A _ ih =>
    rw [insert_eq]
    exact h.union (hA x (mem_insert_self _ _)) (ih ((subset_insert _ _).trans hAC) fun y hy =>
      hA y (mem_insert_of_mem hy)) hC (singleton_subset_iff.2 (hAC (mem_insert_self _ _)))
      ((subset_insert _ _).trans hAC)

/-- A nonempty feasible set contains a feasible set with one element. -/
theorem exists_singleton (hA : F.Feasible A) (hne : A.Nonempty) : ∃ x ∈ A, F.Feasible {x} := by
  obtain ⟨x, hx, -, h⟩ := F.exists_insert hA F.feasible_empty (by simpa using hne.card_pos)
  exact ⟨x, hx, by simpa using h⟩

/-! ### Contractions -/

/-- **The contraction** of a feasible set `A`: its feasible sets are the sets `X` disjoint from `A`
for which `A ∪ X` is feasible. -/
def contract (F : Greedoid E) (A : Finset E) (hA : F.Feasible A) : Greedoid E where
  Feasible X := Disjoint A X ∧ F.Feasible (A ∪ X)
  feasible_empty := ⟨disjoint_empty_right _, by rwa [union_empty]⟩
  exists_erase X hX hne := by
    obtain ⟨x, hx, hxA, h⟩ := exists_erase_superset hX.2 hA
      (Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun h => hne.ne_empty
        ((disjoint_of_le_iff_left_eq_bot (h ▸ subset_union_right)).1 hX.1.symm)⟩)
    refine ⟨x, (mem_union.1 hx).resolve_left hxA, disjoint_of_subset_right (erase_subset _ _) hX.1,
      ?_⟩
    rwa [erase_union_distrib, erase_eq_of_notMem hxA] at h
  exists_insert X Y hX hY hlt := by
    obtain ⟨x, hx, hxY, h⟩ := F.exists_insert hX.2 hY.2
      (by rw [card_union_of_disjoint hX.1, card_union_of_disjoint hY.1]; omega)
    rw [mem_union, not_or] at hxY
    refine ⟨x, (mem_union.1 hx).resolve_left hxY.1, hxY.2, disjoint_insert_right.2 ⟨hxY.1, hY.1⟩,
      ?_⟩
    rwa [union_insert]

theorem contract_feasible_iff {hA : F.Feasible A} {X : Finset E} :
    (F.contract A hA).Feasible X ↔ Disjoint A X ∧ F.Feasible (A ∪ X) := Iff.rfl

theorem contract_feasible_sdiff (hA : F.Feasible A) (hB : F.Feasible B) (hAB : A ⊆ B) :
    (F.contract A hA).Feasible (B \ A) :=
  ⟨disjoint_sdiff, by rwa [union_sdiff_of_subset hAB]⟩

/-- Contractions of interval greedoids are interval greedoids. -/
theorem IsInterval.contract (h : F.IsInterval) (hA : F.Feasible A) :
    (F.contract A hA).IsInterval := by
  intro X Y Z x hX hY hZ hXY hYZ hx hxX hxZ
  have hxA : x ∉ A := (disjoint_insert_right.1 hxX.1).1
  refine ⟨disjoint_insert_right.2 ⟨hxA, hY.1⟩, ?_⟩
  rw [union_insert]
  refine h.insert_feasible hX.2 hY.2 hZ.2 (union_subset_union_right hXY.subset)
    (union_subset_union_right hYZ.subset) (by simp [hx, hxA]) ?_ ?_
  · rw [← union_insert]
    exact hxX.2
  · rw [← union_insert]
    exact hxZ.2

section Rank

variable [Finite E]

/-- The rank of a contraction. -/
theorem rank_contract (hA : F.Feasible A) :
    (F.contract A hA).rank = F.rank - A.card := by
  obtain ⟨B, hB, hAB, -⟩ := exists_isBase_superset hA F.exists_isBase.choose_spec
  rw [rank_eq (contract_feasible_sdiff hA hB.feasible hAB), card_sdiff_of_subset hAB, hB.card]
  intro X hX
  have := card_le_rank hX.2
  rw [card_union_of_disjoint hX.1] at this
  rw [card_sdiff_of_subset hAB, hB.card]
  omega

/-- Contractions of `k`-connected greedoids are `k`-connected. -/
theorem IsKConnected.contract (h : F.IsKConnected k) (hA : F.Feasible A) :
    (F.contract A hA).IsKConnected k := by
  intro X hX
  obtain ⟨B, hB, h1, h2, h3⟩ := h hX.2
  have hAB : A ⊆ B := subset_union_left.trans h1
  have hXB : X ⊆ B \ A := subset_sdiff.2 ⟨subset_union_right.trans h1, hX.1.symm⟩
  refine ⟨B \ A, contract_feasible_sdiff hA hB hAB, hXB, ?_, fun C hC hC' => ?_⟩
  · rw [rank_contract, sdiff_sdiff_left, h2, card_union_of_disjoint hX.1]
    congr 1
    omega
  · exact ⟨disjoint_of_subset_right hC' disjoint_sdiff, h3 _ (union_subset_union_right hC)
      (union_subset hAB (hC'.trans sdiff_subset))⟩

/-- The bases of a contraction. -/
theorem contract_isBase_iff (hA : F.Feasible A) :
    (F.contract A hA).IsBase B ↔ Disjoint A B ∧ F.IsBase (A ∪ B) := by
  rw [isBase_iff, isBase_iff, rank_contract, contract_feasible_iff, and_assoc]
  refine and_congr_right fun h => and_congr_right fun h' => ?_
  have := card_le_rank hA
  rw [card_union_of_disjoint h]
  omega

end Rank

end Greedoid

/-! ### Matroids -/

section Matroid

variable (M : Matroid E) {k : ℕ}

/-- **The greedoid of a matroid**: the feasible sets are the finite independent sets. -/
def ofMatroid : Greedoid E where
  Feasible A := M.Indep (A : Set E)
  feasible_empty := by simp
  exists_erase A hA := fun ⟨x, hx⟩ => ⟨x, hx, hA.subset (coe_subset.2 (erase_subset _ _))⟩
  exists_insert A B hA hB h := by
    obtain ⟨x, hx, h'⟩ := hB.augment hA (by simpa using h)
    exact ⟨x, hx.1, hx.2, by rwa [coe_insert]⟩

theorem ofMatroid_feasible_iff {A : Finset E} :
    (ofMatroid M).Feasible A ↔ M.Indep (A : Set E) := Iff.rfl

/-- Matroids are interval greedoids. -/
theorem isInterval_ofMatroid : (ofMatroid M).IsInterval := by
  intro A B C x _ _ _ _ hBC _ _ h
  exact h.subset (coe_subset.2 (insert_subset_insert _ hBC.subset))

/-- **Matroids are `k`-connected greedoids** for every `k`, in particular for their rank. -/
theorem isKConnected_ofMatroid [Finite E] : (ofMatroid M).IsKConnected k := by
  refine Greedoid.IsKConnected.mono (k := max k (ofMatroid M).rank) ?_ (le_max_left _ _)
  intro A hA
  obtain ⟨B, hB, hAB, -⟩ :=
    Greedoid.exists_isBase_superset hA (ofMatroid M).exists_isBase.choose_spec
  refine ⟨B, hB.feasible, hAB, ?_, fun C _ hC => hB.feasible.subset (coe_subset.2 hC)⟩
  rw [card_sdiff_of_subset hAB, hB.card]
  omega

/-- The bases of the greedoid are the bases of the matroid. -/
theorem ofMatroid_isBase_iff [Finite E] {B : Finset E} :
    (ofMatroid M).IsBase B ↔ M.IsBase (B : Set E) := by
  rw [Matroid.isBase_iff_maximal_indep]
  constructor
  · refine fun h => ⟨h.prop, fun I hI hBI => ?_⟩
    have := h.le_of_ge (y := I.toFinite.toFinset) (by simpa [ofMatroid_feasible_iff] using hI)
      (by intro x hx; simpa using hBI hx)
    intro x hx
    exact this (by simpa using hx)
  · exact fun h => ⟨h.prop, fun I hI hBI => coe_subset.1 (h.le_of_ge hI (coe_subset.2 hBI))⟩

/-- **Matroids among greedoids**: the feasible sets of a greedoid are the independent sets of a
matroid if and only if every subset of a feasible set is feasible. -/
theorem exists_ofMatroid_eq_iff {F : Greedoid E} :
    (∃ M, ofMatroid M = F) ↔ ∀ A B, F.Feasible B → A ⊆ B → F.Feasible A := by
  constructor
  · rintro ⟨M, rfl⟩ A B hB hAB
    exact hB.subset (coe_subset.2 hAB)
  · intro h
    refine ⟨(IndepMatroid.ofFinset Set.univ F.Feasible F.feasible_empty
      (fun I J hJ hIJ => h I J hJ hIJ)
      (fun I J hI hJ hIJ => F.exists_insert hJ hI hIJ) fun _ _ => Set.subset_univ _).matroid, ?_⟩
    ext A
    rw [ofMatroid_feasible_iff, IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]

end Matroid

end TopComb.Greedoids
