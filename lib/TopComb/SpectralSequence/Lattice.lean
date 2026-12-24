module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TopComb.SpectralSequence.CellHomology
public import TopComb.SpectralSequence.PivotPoset

/-!
# Inequalities for the Betti numbers of lattices

Let `P` be a finite lattice, and let `x` be an element of `P` with `x ≠ ⊥` and `x ≠ ⊤`. The elements
of the open interval `(⊥, ⊤)` that are not greater than or equal to `x` are a lower set `J`. The
pivot filtration of the order complex of `(⊥, ⊤)` for `J` and a strictly monotone function on `J`
compares the reduced Betti numbers `β_k(⊥, ⊤)` of the open interval with the reduced Betti numbers
`β_{k-1}(⊥, y)` for the elements `y ≠ ⊤` with `y ⊔ x = ⊤`.

* `TopComb.intervalBetti`: the reduced Betti numbers `β_d(u, v)`, `d ∈ ℤ`, of the open interval
  `(u, v)`.
* `TopComb.finrank_homology_interval`: the comparison of these numbers with the dimensions of the
  homology groups.
* `TopComb.latticePivot`: the pivot function of `x`.
* `TopComb.finrank_latticePage_pos`, `TopComb.finrank_latticePage_zero`: the ranks of the entries of
  the first page.
* `TopComb.diagonalRank_latticePage`: the sums of these ranks over the diagonals.
* `TopComb.intervalBetti_le_sum`:
  `β_d(⊥, ⊤) ≤ ∑ β_{d-1}(⊥, y)`.
* `TopComb.sum_sub_le_intervalBetti_sub`:
  `∑ (β_{d-1}(⊥, y) - β_{d-2}(⊥, y) - β_d(⊥, y)) ≤ β_d(⊥, ⊤) - β_{d-1}(⊥, ⊤) - β_{d+1}(⊥, ⊤)`.
* `TopComb.intervalBetti_eq_sum`: equality in the first inequality if all numbers `β_{d-2}(⊥, y)`
  and `β_d(⊥, y)` vanish.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 16.7.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

universe u v w

namespace TopComb

open GluingData AcyclicCat SpectralSequence

/-- The category `P ∖ S` for a set `S` of elements of a poset is the poset of the elements outside
`S`. -/
def deletionEquiv {P : Type u} [PartialOrder P] (S : Set P) :
    Deletion P S ≌ {a : P // a ∉ S} where
  functor :=
    { obj := fun a ↦ ⟨a.obj, a.property⟩
      map := fun g ↦ homOfLE (leOfHom g.hom) }
  inverse :=
    { obj := fun a ↦ ⟨a.1, a.2⟩
      map := fun g ↦ ObjectProperty.homMk (homOfLE (leOfHom g)) }
  unitIso := NatIso.ofComponents (fun a ↦ Iso.refl _) fun _ ↦
    ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ Subsingleton.elim _ _

section Betti

variable (k : Type w) [Field k]

/-- **The reduced Betti numbers of open intervals**: the dimension of the reduced cohomology
`H̃^d(Δ((u, v)); k)` of the order complex of the open interval `(u, v)` of a poset, for `d ∈ ℤ`. For
the empty interval this is `1` for `d = -1` and `0` for `d ≠ -1`. -/
def intervalBetti {P : Type u} [PartialOrder P] (u v : P) (d : ℤ) : ℕ :=
  finrank k (augCellCohomology k k (nerve (Set.Ioo u v)) d)

variable {P : Type u} [PartialOrder P]

theorem intervalBetti_of_lt (u v : P) {d : ℤ} (hd : d < -1) : intervalBetti k u v d = 0 :=
  have := subsingleton_augCellCohomology_of_lt k k (nerve (Set.Ioo u v)) hd
  finrank_zero_of_subsingleton

theorem intervalBetti_of_isEmpty (u v : P) [h : IsEmpty (Set.Ioo u v)] (d : ℤ) :
    intervalBetti k u v d = if d = -1 then 1 else 0 := by
  have : IsEmpty ((nerve (Set.Ioo u v)) _⦋0⦌) := ⟨fun s ↦ h.elim (s.obj 0)⟩
  split_ifs with hd
  · subst hd
    exact (augCellCohomologyNegOneEquiv k k (nerve (Set.Ioo u v))).finrank_eq.trans
      (finrank_self k)
  · have := subsingleton_augCellCohomology_of_isEmpty k k (nerve (Set.Ioo u v)) hd
    exact finrank_zero_of_subsingleton

/-- **Betti numbers and homology.** For a nonempty open interval `(u, v)` with finitely many
elements the dimension of `H_n(Δ((u, v)); k)` is `β_n(u, v)` for `n ≥ 1`, and `β_0(u, v) + 1` for
`n = 0`. -/
theorem finrank_homology_interval (k : Type u) [Field k] (u v : P) [Finite (Set.Ioo u v)]
    [h : Nonempty (Set.Ioo u v)] (n : ℕ) :
    finrank k ((nerve (Set.Ioo u v)).homology (ModuleCat.of k k) n : ModuleCat.{u} k) =
      intervalBetti k u v n + if n = 0 then 1 else 0 := by
  have := finite_nerve_of_isAcyclicCat (Set.Ioo u v)
  have : Nonempty ((nerve (Set.Ioo u v)) _⦋0⦌) := h.map ComposableArrows.mk₀
  rw [← finrank_cellCochains_homology, ← (cellCohomologyNatEquiv k _ n).finrank_eq,
    finrank_cellCohomology_eq, intervalBetti]
  simp only [Nat.cast_eq_zero]

end Betti

section Lattice

variable (k : Type w) [Field k] {P : Type u} [Lattice P] [BoundedOrder P] (x : P)

/-- The elements of the open interval `(⊥, ⊤)` that are not greater than or equal to `x`. -/
def notAbove : LowerSet (Set.Ioo (⊥ : P) ⊤) where
  carrier := {a | ¬ x ≤ a.1}
  lower' _ _ hba ha hb := ha (hb.trans hba)

/-- The function on the elements that are not greater than or equal to `x`: the number of the
elements less than or equal to `a`. -/
def notAboveRank (a : ↥(notAbove x : Set (Set.Ioo (⊥ : P) ⊤))) : ℕ := Nat.card (Set.Iic a.1)

variable [Finite P]

theorem strictMono_notAboveRank : StrictMono (notAboveRank x) := fun _ b h ↦
  Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.2 h) (Set.toFinite (Set.Iic b.1))

theorem notAboveRank_pos (a : ↥(notAbove x : Set (Set.Ioo (⊥ : P) ⊤))) : 0 < notAboveRank x a :=
  have : Nonempty (Set.Iic a.1) := ⟨⟨a.1, le_rfl⟩⟩
  Nat.card_pos

/-- **The pivot function of an element `x` of a finite lattice** on the open interval `(⊥, ⊤)`. -/
def latticePivot : PivotFunction (Set.Ioo (⊥ : P) ⊤) :=
  posetPivot (notAbove x) (notAboveRank x) (strictMono_notAboveRank x)

theorem latticePivot_weight_le (a : Set.Ioo (⊥ : P) ⊤) :
    (latticePivot x).weight a ≤ Nat.card (Set.Ioo (⊥ : P) ⊤) := by
  by_cases ha : a ∈ (notAbove x : Set (Set.Ioo (⊥ : P) ⊤))
  · exact (posetPivot_weight (strictMono_notAboveRank x) ⟨a, ha⟩).trans_le
      (Finite.card_subtype_le _)
  · exact (posetPivot_weight_of_notMem (strictMono_notAboveRank x) ha).trans_le (Nat.zero_le _)

/-- The first page of the spectral sequence of the pivot filtration of `Δ((⊥, ⊤))`. -/
abbrev latticePage : GradedObject (ℤ × ℤ) (ModuleCat.{max u w} k) :=
  ((cellFiltration k k (latticePivot x).filtration).spectralSequence.page 1).X

omit [Finite P] in
/-- The links of the pivot filtration: the join of the order complexes of `(⊥, a)` and
`{b | a < b, x ≤ b}` has the reduced cohomology of `(⊥, a)` if `a ⊔ x = ⊤`, and otherwise it is a
cone. -/
theorem finrank_latticeLink (a : ↥(notAbove x : Set (Set.Ioo (⊥ : P) ⊤))) (d : ℤ)
    [Decidable (a.1.1 ⊔ x = ⊤)] :
    finrank k (augCellCohomology k k (join (nerve (Set.Iio a.1))
      (nerve {b : Set.Ioo (⊥ : P) ⊤ // a.1 < b ∧ b ∉ notAbove x})) d) =
        if a.1.1 ⊔ x = ⊤ then intervalBetti k ⊥ a.1.1 d else 0 := by
  split_ifs with h
  · have : IsEmpty {b : Set.Ioo (⊥ : P) ⊤ // a.1 < b ∧ b ∉ notAbove x} := ⟨fun b ↦
      b.1.2.2.ne (top_le_iff.1 (h.symm.le.trans (sup_le b.2.1.le (not_not.1 b.2.2))))⟩
    have e : Set.Iio a.1 ≃o Set.Ioo (⊥ : P) a.1.1 :=
      { toFun := fun b ↦ ⟨b.1.1, b.1.2.1, b.2⟩
        invFun := fun b ↦ ⟨⟨b.1, b.2.1, b.2.2.trans a.1.2.2⟩, b.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (augCellCohomologyEquivOfIso k k
      (nerveIsoOfEquivalence e.equivalence.symm ≪≫ (joinNerveEmptyIso _ _).symm) d).finrank_eq
  · have hlt : a.1.1 < a.1.1 ⊔ x := lt_of_le_of_ne le_sup_left fun e ↦
      a.2 (le_sup_right.trans e.symm.le)
    have := subsingleton_augCellCohomology_join k k (C := Set.Iio a.1)
      (D := {b : Set.Ioo (⊥ : P) ⊤ // a.1 < b ∧ b ∉ notAbove x})
      ⟨⟨a.1.1 ⊔ x, a.1.2.1.trans hlt, lt_top_iff_ne_top.2 h⟩, hlt, not_not.2 le_sup_right⟩
      (fun b ↦ sup_le b.2.1.le (not_not.1 b.2.2)) d
    exact finrank_zero_of_subsingleton

/-- The reduced cohomology of the join of the order complexes of two finite posets is finitely
generated. -/
theorem finite_augCellCohomology_join {C D : Type u} [PartialOrder C] [PartialOrder D]
    [Finite C] [Finite D] (d : ℤ) :
    Module.Finite k (augCellCohomology k k (join (nerve C) (nerve D)) d) := by
  have : Finite (C ⊕ₗ D) := inferInstanceAs (Finite (C ⊕ D))
  have := finite_nerve_of_isAcyclicCat (C ⊕ₗ D)
  have := finite_augCellCohomology k (nerve (C ⊕ₗ D)) d
  have : (joinToSumLex C D).IsEquivalence := inferInstance
  exact Module.Finite.equiv (augCellCohomologyEquivOfIso k k ((nerveJoinIso C D).symm ≪≫
    nerveIsoOfEquivalence (joinToSumLex C D).asEquivalence) d)

/-- **The columns `p ≥ 1` of the first page.** The dimension of `E₁^{p,q}` is the sum of the numbers
`β_{p+q-1}(⊥, a)` over the elements `a` with the value `p` and `a ⊔ x = ⊤`. -/
theorem finrank_latticePage_pos [DecidableEq P]
    [Fintype ↥(notAbove x : Set (Set.Ioo (⊥ : P) ⊤))] {p : ℤ} (hp : 0 < p) (q : ℤ) :
    finrank k (latticePage k x (p, q)) =
      ∑ a : ↥(notAbove x : Set (Set.Ioo (⊥ : P) ⊤)) with (notAboveRank x a : ℤ) = p,
        if a.1.1 ⊔ x = ⊤ then intervalBetti k ⊥ a.1.1 (p + q - 1) else 0 := by
  refine (posetPageOneEquiv (strictMono_notAboveRank x) (notAboveRank_pos x) k k hp
    q).finrank_eq.trans ?_
  have (a : ↥(notAbove x : Set (Set.Ioo (⊥ : P) ⊤))) :
      Module.Finite k (augCellCohomology k k (join (nerve (Set.Iio a.1))
        (nerve {b : Set.Ioo (⊥ : P) ⊤ // a.1 < b ∧ b ∉ notAbove x})) (p + q - 1)) :=
    finite_augCellCohomology_join k _
  rw [finrank_pi_fintype, Finset.sum_congr rfl fun a _ ↦ finrank_latticeLink k x a.1 _]
  exact (Finset.sum_subtype (Finset.univ.filter fun a ↦ (notAboveRank x a : ℤ) = p)
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    fun a : ↥(notAbove x : Set (Set.Ioo (⊥ : P) ⊤)) ↦
      if a.1.1 ⊔ x = ⊤ then intervalBetti k ⊥ a.1.1 (p + q - 1) else 0).symm

/-- **The column `p = 0` of the first page** is the cohomology of a cone: the dimension of
`E₁^{0,q}` is `1` for `q = 0` and `0` for `q ≠ 0`. -/
theorem finrank_latticePage_zero (h₀ : x ≠ ⊥) (h₁ : x ≠ ⊤) (q : ℤ) :
    finrank k (latticePage k x (0, q)) = if q = 0 then 1 else 0 := by
  by_cases hq : q < 0
  · have := subsingleton_cellPage_of_neg k k (latticePivot x).filtration 1 zero_le_one
      (i := (0, q)) (by simpa using hq)
    rw [ite_eq_right hq.ne]
    exact finrank_zero_of_subsingleton
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hq)
  let X : Set.Ioo (⊥ : P) ⊤ := ⟨x, bot_lt_iff_ne_bot.2 h₀, lt_top_iff_ne_top.2 h₁⟩
  have hsupp : (latticePivot x).support = (notAbove x : Set (Set.Ioo (⊥ : P) ⊤)) :=
    posetPivot_support (strictMono_notAboveRank x) (notAboveRank_pos x)
  have hX : X ∉ (latticePivot x).support := hsupp ▸ not_not.2 (le_refl x)
  let D := Deletion (Set.Ioo (⊥ : P) ⊤) (latticePivot x).support
  have : Finite D := Finite.of_injective (fun a : D ↦ a.obj) fun _ _ h ↦
    ObjectProperty.FullSubcategory.ext h
  have (a b : D) : Finite (a ⟶ b) := Finite.of_injective (fun f ↦ f.hom) fun _ _ h ↦
    ObjectProperty.hom_ext _ h
  have := finite_nerve_of_isAcyclicCat D
  have : Nonempty ((nerve D) _⦋0⦌) := ⟨ComposableArrows.mk₀ ⟨X, hX⟩⟩
  have := subsingleton_augCellCohomology_of_comparable k k
    (Q := {a // a ∉ (latticePivot x).support}) ⟨X, hX⟩ (fun a ↦ .inr (by
      by_contra h
      exact a.2 (hsupp.symm.subset h))) q
  have : Subsingleton (augCellCohomology k k (nerve D) q) :=
    (augCellCohomologyEquivOfIso k k
      (nerveIsoOfEquivalence (deletionEquiv _)) q).symm.injective.subsingleton
  refine ((latticePivot x).pageOneZeroEquiv k k n hn).finrank_eq.trans ?_
  refine (cellCohomologyNatEquiv k (nerve D) n).finrank_eq.symm.trans ?_
  rw [← hn, finrank_cellCohomology_eq, finrank_zero_of_subsingleton, zero_add]

theorem latticePivot_filtration_eq_bot : (latticePivot x).filtration (0 - 1) = ⊥ :=
  (latticePivot x).filtration_eq_bot (by norm_num)

theorem latticePivot_filtration_eq_top :
    (latticePivot x).filtration (Nat.card (Set.Ioo (⊥ : P) ⊤)) = ⊤ :=
  (latticePivot x).filtration_eq_top (latticePivot_weight_le x)

end Lattice

section Inequalities

variable (k : Type w) [Field k] {P : Type u} [Lattice P] [BoundedOrder P] [Fintype P]
  [DecidableEq P] {x : P} (h₀ : x ≠ ⊥) (h₁ : x ≠ ⊤)

include h₀ h₁

/-- **The diagonals of the first page**: the sum of the dimensions of the entries `E₁^{p,q}` with
`p + q = d` is the sum of the numbers `β_{d-1}(⊥, y)` over the elements `y ≠ ⊤` with `y ⊔ x = ⊤`,
plus `1` for `d = 0`. -/
theorem diagonalRank_latticePage (d : ℤ) : diagonalRank (latticePage k x) d =
    (∑ y : P with y ≠ ⊤ ∧ y ⊔ x = ⊤, intervalBetti k ⊥ y (d - 1)) + if d = 0 then 1 else 0 := by
  have := Fintype.ofFinite ↥(notAbove x : Set (Set.Ioo (⊥ : P) ⊤))
  set t : ℤ := ((Nat.card (Set.Ioo (⊥ : P) ⊤) : ℕ) : ℤ) with ht
  have hF := isFiniteBetween_cellFiltration k k (latticePivot_filtration_eq_bot x)
    (latticePivot_filtration_eq_top x)
  rw [diagonalRank_eq_sum (a := 0) (b := t) fun p q hp ↦ hF.subsingleton_page 1 zero_le_one hp q]
  have hIcc : Finset.Icc 0 t = insert 0 (Finset.Icc 1 t) := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_insert]
    lia
  rw [hIcc, Finset.sum_insert (by simp), finrank_latticePage_zero k x h₀ h₁, sub_zero, add_comm]
  congr 1
  rw [Finset.sum_congr rfl fun p hp ↦ (finrank_latticePage_pos k x
    (show 0 < p by have := (Finset.mem_Icc.1 hp).1; lia) (d - p)).trans (Finset.sum_congr rfl
      fun a _ ↦ by rw [add_sub_cancel])]
  have hmaps (a : ↥(notAbove x : Set (Set.Ioo (⊥ : P) ⊤))) (_ : a ∈ Finset.univ) :
      (notAboveRank x a : ℤ) ∈ Finset.Icc 1 t := Finset.mem_Icc.2
    ⟨by have := notAboveRank_pos x a; lia, Nat.cast_le.2 (Finite.card_subtype_le _)⟩
  rw [Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_filter _ _).symm.trans ?_
  refine Finset.sum_bij (fun a _ ↦ a.1.1) (fun a ha ↦ ?_) (fun a _ b _ h ↦ ?_) (fun y hy ↦ ?_)
    fun _ _ ↦ rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.1.2.2.ne, (Finset.mem_filter.1 ha).2⟩
  · exact Subtype.ext (Subtype.ext h)
  · obtain ⟨-, hy₁, hy₂⟩ := Finset.mem_filter.1 hy
    refine ⟨⟨⟨y, bot_lt_iff_ne_bot.2 ?_, lt_top_iff_ne_top.2 hy₁⟩, ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hy₂⟩, rfl⟩
    · rintro rfl
      exact h₁ (bot_sup_eq x ▸ hy₂)
    · exact fun h ↦ hy₁ ((sup_eq_left.2 h).symm.trans hy₂)

omit [DecidableEq P] in
theorem finrank_cellCohomology_interval (d : ℤ) :
    finrank k (cellCohomology k (nerve (Set.Ioo (⊥ : P) ⊤)) d) =
      intervalBetti k (⊥ : P) ⊤ d + if d = 0 then 1 else 0 :=
  have := finite_nerve_of_isAcyclicCat (Set.Ioo (⊥ : P) ⊤)
  have : Nonempty ((nerve (Set.Ioo (⊥ : P) ⊤)) _⦋0⦌) :=
    ⟨ComposableArrows.mk₀ ⟨x, bot_lt_iff_ne_bot.2 h₀, lt_top_iff_ne_top.2 h₁⟩⟩
  finrank_cellCohomology_eq k _ d

/-- **Betti numbers of lattices**: let `x ≠ ⊥, ⊤` be an element of a finite lattice. For all `d ∈ ℤ`
the number `β_d(⊥, ⊤)` is at most the sum of the numbers `β_{d-1}(⊥, y)` over the elements `y ≠ ⊤`
with `y ⊔ x = ⊤`. -/
theorem intervalBetti_le_sum (d : ℤ) : intervalBetti k (⊥ : P) ⊤ d ≤
    ∑ y : P with y ≠ ⊤ ∧ y ⊔ x = ⊤, intervalBetti k ⊥ y (d - 1) := by
  have := finite_nerve_of_isAcyclicCat (Set.Ioo (⊥ : P) ⊤)
  have h := (cellConvergence k (latticePivot_filtration_eq_bot x)
    (latticePivot_filtration_eq_top x)).finrank_le 1 zero_le_one
      (finite_cellPage k _ 1 zero_le_one) d
  have h' := diagonalRank_latticePage k h₀ h₁ d
  have h'' := finrank_cellCohomology_interval k h₀ h₁ d
  lia

/-- **Betti numbers of lattices**: let `x ≠ ⊥, ⊤` be an element of a finite lattice. For all `d ∈ ℤ`
the sum of the numbers `β_{d-1}(⊥, y) - β_{d-2}(⊥, y) - β_d(⊥, y)` over the elements `y ≠ ⊤` with
`y ⊔ x = ⊤` is at most `β_d(⊥, ⊤) - β_{d-1}(⊥, ⊤) - β_{d+1}(⊥, ⊤)`. -/
theorem sum_sub_le_intervalBetti_sub (d : ℤ) :
    ∑ y : P with y ≠ ⊤ ∧ y ⊔ x = ⊤, ((intervalBetti k ⊥ y (d - 1) : ℤ) -
      intervalBetti k ⊥ y (d - 2) - intervalBetti k ⊥ y d) ≤
        (intervalBetti k (⊥ : P) ⊤ d : ℤ) - intervalBetti k (⊥ : P) ⊤ (d - 1) -
          intervalBetti k (⊥ : P) ⊤ (d + 1) := by
  have := finite_nerve_of_isAcyclicCat (Set.Ioo (⊥ : P) ⊤)
  have h := (cellConvergence k (latticePivot_filtration_eq_bot x)
    (latticePivot_filtration_eq_top x)).le_finrank_sub 1 zero_le_one
      (finite_cellPage k _ 1 zero_le_one) d
  have h' := diagonalRank_latticePage k h₀ h₁
  have h'' := finrank_cellCohomology_interval k h₀ h₁
  have e₀ := h' d
  have e₁ := h' (d - 1)
  have e₂ := h' (d + 1)
  rw [show d - 1 - 1 = d - 2 by ring] at e₁
  rw [add_sub_cancel_right] at e₂
  rw [h'', h'', h''] at h
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    ← Nat.cast_sum]
  lia

/-- **Betti numbers of lattices**: let `x ≠ ⊥, ⊤` be an element of a finite lattice. If
`β_{d-2}(⊥, y) = β_d(⊥, y) = 0` for all `y ≠ ⊤` with `y ⊔ x = ⊤`, then `β_d(⊥, ⊤)` is the sum of the
numbers `β_{d-1}(⊥, y)` over these elements. -/
theorem intervalBetti_eq_sum (d : ℤ) (h : ∀ y : P, y ≠ ⊤ → y ⊔ x = ⊤ →
      intervalBetti k ⊥ y (d - 2) = 0 ∧ intervalBetti k ⊥ y d = 0) :
    intervalBetti k (⊥ : P) ⊤ d =
      ∑ y : P with y ≠ ⊤ ∧ y ⊔ x = ⊤, intervalBetti k ⊥ y (d - 1) := by
  refine (intervalBetti_le_sum k h₀ h₁ d).antisymm ?_
  have h' := sum_sub_le_intervalBetti_sub k h₀ h₁ d
  rw [Finset.sum_congr rfl (g := fun y ↦ (intervalBetti k ⊥ y (d - 1) : ℤ)) fun y hy ↦ by
    obtain ⟨-, hy₁, hy₂⟩ := Finset.mem_filter.1 hy
    rw [(h y hy₁ hy₂).1, (h y hy₁ hy₂).2, Nat.cast_zero, sub_zero, sub_zero], ← Nat.cast_sum] at h'
  lia

end Inequalities

end TopComb
