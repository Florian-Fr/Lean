module

public import TopComb.Shelling.PosetLabeling
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Max
import TopComb.Morse.Wedge

/-!
# The EL-labeling of the Boolean lattice

Let `α` be a finite linearly ordered set. In the lattice of all subsets of `α` a covering relation
`A ⋖ B` is labelled by the element of `B ∖ A` (`TopComb.IsElementLabeling`).

## Main results

* `TopComb.IsElementLabeling.isELLabeling`: this is an EL-labeling.
* `TopComb.IsElementLabeling.existsUnique_isWeaklyDecreasing`: there is exactly one maximal chain
  with weakly decreasing labels between any two sets `A ⊆ B`.
* `TopComb.nonempty_homotopyEquiv_sphere_properSubset`: so the order complex of the poset of the
  subsets of `α` different from `∅` and `α` is homotopy equivalent to a sphere of dimension
  `|α| - 2`.

The rank selections are treated in `TopComb.Shelling.SelectionLabeling`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Example 12.10 (1), p. 218.
-/

@[expose] public section

open CategoryTheory TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb

open AcyclicCat ArrowChain

variable {α : Type u} [LinearOrder α]

/-- The label of a covering relation `A ⋖ B` of finite sets is the element of `B ∖ A`. -/
def IsElementLabeling (ℓ : Finset α → Finset α → α) : Prop := ∀ ⦃A B⦄, A ⋖ B → ℓ A B ∈ B \ A

/-- If `α` is not empty, the covering relations of finite sets can be labelled by the elements that
are added. -/
theorem exists_isElementLabeling (α : Type u) [LinearOrder α] [Nonempty α] :
    ∃ ℓ : Finset α → Finset α → α, IsElementLabeling ℓ := by
  have h : ∀ A B : Finset α, ∃ e, A ⋖ B → e ∈ B \ A := fun A B => by
    by_cases h : A ⋖ B
    · obtain ⟨e, he⟩ := Finset.sdiff_nonempty.mpr h.lt.not_ge
      exact ⟨e, fun _ => he⟩
    · exact ⟨Classical.arbitrary α, fun h' => (h h').elim⟩
  choose ℓ hℓ using h
  exact ⟨ℓ, hℓ⟩

namespace IsElementLabeling

variable {ℓ : Finset α → Finset α → α} (hℓ : IsElementLabeling ℓ) {A B : Finset α}

include hℓ

theorem apply_insert {e : α} (he : e ∉ A) : ℓ A (insert e A) = e := by
  have h := Finset.mem_sdiff.mp (hℓ (Finset.covBy_iff_exists_insert.mpr ⟨e, he, rfl⟩))
  exact (Finset.mem_insert.mp h.1).resolve_right h.2

/-- A covering relation adds its label. -/
theorem eq_insert (h : A ⋖ B) : ℓ A B ∉ A ∧ B = insert (ℓ A B) A := by
  obtain ⟨e, he, rfl⟩ := Finset.covBy_iff_exists_insert.mp h
  rw [hℓ.apply_insert he]
  exact ⟨he, rfl⟩

/-- The labels of a maximal chain from `A` to `B` are the elements of `B ∖ A`. -/
theorem mem_labels_iff {c : ArrowChain A B} (hc : c.IsSaturated) {e : α} :
    e ∈ c.labels (edgeLabeling ℓ) ↔ e ∈ B ∧ e ∉ A := by
  induction c with
  | nil => simp
  | @cons A A' B f hf c ih =>
    obtain ⟨h₁, h₂⟩ := hℓ.eq_insert ((indecomposable_iff_covBy f).mp hc.1)
    have hB : A' ⊆ B := c.le
    rw [labels_cons, List.mem_cons, ih hc.2, edgeLabeling_apply]
    generalize ℓ A A' = a at h₁ h₂
    subst h₂
    rw [Finset.mem_insert, not_or]
    constructor
    · rintro (rfl | h)
      exacts [⟨hB (Finset.mem_insert_self _ _), h₁⟩, ⟨h.1, h.2.2⟩]
    · exact fun h => or_iff_not_imp_left.mpr fun h' => ⟨h.1, h', h.2⟩

/-- **The labeling of the Boolean lattice by the added elements is an EL-labeling.** -/
theorem isELLabeling [Finite α] : IsELLabeling (edgeLabeling ℓ) := by
  have := Fintype.ofFinite α
  refine isELLabeling_of_first_step fun A B hAB => ?_
  have hne : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr hAB.not_ge
  -- the first step adds the least element
  obtain ⟨he, hmin⟩ := Finset.isLeast_min' _ hne
  generalize (B \ A).min' hne = e at he hmin
  have he' := Finset.mem_sdiff.mp he
  refine ⟨insert e A, Finset.covBy_iff_exists_insert.mpr ⟨e, he'.2, rfl⟩,
    Finset.insert_subset he'.1 hAB.le, fun D hD hDB => ?_, fun D hD hDB hne => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := Finset.covBy_iff_exists_insert.mp hD
    rw [hℓ.apply_insert he'.2, hℓ.apply_insert hf]
    rw [Finset.mem_insert, not_or] at hf
    exact lt_of_le_of_ne (hmin (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
      ⟨hDB (Finset.mem_insert_self _ _), hf.2⟩))) (Ne.symm hf.1)
  · obtain ⟨f, hf, rfl⟩ := Finset.covBy_iff_exists_insert.mp hD
    rw [hℓ.apply_insert he'.2, hℓ.apply_insert hf]
    have hef : e < f := lt_of_le_of_ne (hmin (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
      ⟨hDB (Finset.mem_insert_self _ _), hf⟩))) (by rintro rfl; exact hne rfl)
    exact ⟨hef, fun d hd => ⟨e, (hℓ.mem_labels_iff hd).mpr ⟨he'.1, fun h =>
      (Finset.mem_insert.mp h).elim hef.ne he'.2⟩, hef.not_gt⟩⟩

/-- **The weakly decreasing chain.** Between any two sets `A ⊆ B` there is exactly one maximal chain
with weakly decreasing labels: the elements of `B ∖ A` are added in decreasing order. -/
theorem existsUnique_isWeaklyDecreasing [Finite α] (h : A ⊆ B) : ∃! c : ArrowChain A B,
    c.IsSaturated ∧ IsWeaklyDecreasing (edgeLabeling ℓ) c := by
  have := Fintype.ofFinite α
  induction A using WellFoundedGT.induction with
  | ind A ih =>
    rcases h.eq_or_ssubset with rfl | hAB
    · exact ⟨.nil A, ⟨trivial, List.isChain_nil⟩, fun d _ => d.eq_nil⟩
    have hne : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr hAB.not_ge
    obtain ⟨he, hmax⟩ := Finset.isGreatest_max' _ hne
    generalize (B \ A).max' hne = e at he hmax
    have he' := Finset.mem_sdiff.mp he
    have hcov : A ⋖ insert e A := Finset.covBy_iff_exists_insert.mpr ⟨e, he'.2, rfl⟩
    obtain ⟨c, ⟨hc, hd⟩, hu⟩ := ih (insert e A) hcov.lt (Finset.insert_subset he'.1 hAB.le)
    refine ⟨covCons hcov c, ⟨(isSaturated_covCons _ _).mpr hc, ?_⟩, ?_⟩
    · rw [IsWeaklyDecreasing, labels_covCons, hℓ.apply_insert he'.2, List.isChain_cons]
      refine ⟨fun f hf => ?_, hd⟩
      have hf := (hℓ.mem_labels_iff hc).mp (List.mem_of_mem_head? hf)
      exact not_lt.mpr (hmax (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
        ⟨hf.1, fun h => hf.2 (Finset.mem_insert_of_mem h)⟩)))
    · rintro d ⟨hds, hdd⟩
      obtain ⟨D, hD, d, rfl, hds'⟩ := exists_eq_covCons hds hAB.ne
      obtain ⟨f, hf, rfl⟩ := Finset.covBy_iff_exists_insert.mp hD
      rw [IsWeaklyDecreasing, labels_covCons, hℓ.apply_insert hf] at hdd
      obtain rfl : e = f := by
        by_contra hef
        refine hef ((hmax (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨d.le (Finset.mem_insert_self _ _), hf⟩))).antisymm' ?_)
        have hdd' : List.Pairwise (fun a b => b ≤ a) (f :: d.labels (edgeLabeling ℓ)) :=
          List.isChain_iff_pairwise.mp (hdd.imp fun _ _ => not_lt.mp)
        exact List.rel_of_pairwise_cons hdd' ((hℓ.mem_labels_iff hds').mpr ⟨he'.1, fun h =>
          (Finset.mem_insert.mp h).elim hef he'.2⟩)
      rw [hu d ⟨hds', hdd.tail⟩]

end IsElementLabeling

omit [LinearOrder α] in
/-- The number of steps of a maximal chain from `A` to `B`. -/
theorem length_add_card {A B : Finset α} {c : ArrowChain A B} (hc : c.IsSaturated) :
    c.length + A.card = B.card := by
  induction c with
  | nil => exact Nat.zero_add _
  | cons f hf c ih =>
    have h := Order.succ_eq_of_covBy (((indecomposable_iff_covBy f).mp hc.1).card_finset)
    rw [length_cons, ← ih hc.2, ← h, Order.succ_eq_add_one]
    omega

/-- **The proper part of the Boolean lattice.** Let `α` be a finite set with at least two elements.
The order complex of the poset of the subsets of `α` different from `∅` and `α` is homotopy
equivalent to a sphere of dimension `|α| - 2`. This follows from the EL-labeling, which has one
weakly decreasing maximal chain. -/
theorem nonempty_homotopyEquiv_sphere_properSubset (α : Type u) [LinearOrder α] [Fintype α]
    [Nontrivial α] : Nonempty (Nerve.Poly (orderComplex {S : Finset α //
      S ≠ ⊥ ∧ S ≠ ⊤}).toPreAbstractSimplicialComplex ≃ₕ
        TopCat.sphere.{u} (Fintype.card α - 2)) := by
  obtain ⟨ℓ, hℓ⟩ := exists_isElementLabeling α
  have hEL := hℓ.isELLabeling
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have : Nonempty {S : Finset α // S ≠ ⊥ ∧ S ≠ ⊤} := ⟨{a}, Finset.singleton_ne_empty a, fun h =>
    hab (Finset.mem_singleton.mp (h ▸ Finset.mem_univ b : b ∈ ({a} : Finset α))).symm⟩
  obtain ⟨c, ⟨hc, hc'⟩, hu⟩ := hℓ.existsUnique_isWeaklyDecreasing
    (bot_le : (⊥ : Finset α) ≤ ⊤)
  let _ : Unique {c : SaturatedChain (⊥ : Finset α) ⊤ // IsMediocre (edgeLabeling ℓ) c.1} :=
    { default := ⟨⟨c, hc⟩, (hEL.isMediocre_iff hc).mpr hc'⟩
      uniq := fun d => Subtype.ext (Subtype.ext
        (hu d.1.1 ⟨d.1.2, (hEL.isMediocre_iff d.1.2).mp d.2⟩)) }
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_sphereWedge_orderComplex
    (ι := OrderEmbedding.subtype fun S : Finset α => S ≠ ⊥ ∧ S ≠ ⊤) exists_eq_subtype_iff
    hEL.hasImprovements
  have hd : (fun c : {c : SaturatedChain (⊥ : Finset α) ⊤ // IsMediocre (edgeLabeling ℓ) c.1} =>
      c.1.1.length - 2) = fun _ => Fintype.card α - 2 := funext fun c =>
    congrArg (· - 2) (length_add_card c.1.2)
  rw [hd] at φ
  obtain ⟨ψ⟩ := nonempty_homeomorph_sphereWedge_of_unique.{u}
    {c : SaturatedChain (⊥ : Finset α) ⊤ // IsMediocre (edgeLabeling ℓ) c.1} (Fintype.card α - 2)
  exact ⟨φ.trans ψ.symm.toHomotopyEquiv⟩

end TopComb
