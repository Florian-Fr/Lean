module

public import TopComb.Shelling.PosetLabeling
import Mathlib.Data.Fintype.Powerset

/-!
# Examples for lexicographic shellability

* `TopComb.PrefixExample`: a poset with a labeling for which the comparison of two maximal chains is
  not the comparison of the parts in which they differ, because the label sequence of one part is a
  prefix of that of the other part.
* `TopComb.TwoVeesHat`: the poset `P̂` for a poset `P` whose order complex has two components of
  dimension `1`. If each covering relation is labelled by itself, and different labels are
  incomparable, the LEX-condition and the prefix condition hold, but the order complex of `P` is not
  shellable (`TopComb.TwoVeesHat.not_isNonpureShellable`). So for labels in a partially ordered set
  the comparability of the chains (`TopComb.AcyclicCat.IsLexTotal`) is needed for
  `TopComb.isLexLabeling_iff_isShelling_chainFace` and for the transition to integer labels.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Figure 12.1, p. 217, and
  Remark 12.12, p. 219.
-/

@[expose] public section

open CategoryTheory TauCeti.SetLike TauCeti.AbstractSimplicialComplex

universe w v u

namespace TopComb

open AcyclicCat ArrowChain

/-- If all maximal simplices of a complex with a shelling have at least two vertices, the complex is
connected: a function on the vertices that is constant on each simplex takes only one value on the
vertices of the maximal simplices. -/
theorem FaceLabeling.IsShelling.apply_eq_of_two_le_card {P : Type*} {V : Type*} [PartialOrder P]
    {L : FaceLabeling P V} {I : Type*} [LinearOrder I] [WellFoundedLT I] {F : I → P}
    (hF : L.IsShelling F) (h₂ : ∀ j, 2 ≤ (L.vert (F j)).card) {X : Type*} {f : V → X}
    (hf : ∀ j, ∀ x ∈ L.vert (F j), ∀ y ∈ L.vert (F j), f x = f y) {i j : I} {x y : V}
    (hx : x ∈ L.vert (F i)) (hy : y ∈ L.vert (F j)) : f x = f y := by
  classical
  have h₃ := (isShelling_iff_exists_opposite.mp hF).2.2.1
  -- it suffices to compare with the first simplex
  suffices H : ∀ (j₀ : I), (∀ i, j₀ ≤ i) → ∀ j, ∀ x ∈ L.vert (F j₀), ∀ y ∈ L.vert (F j),
      f x = f y by
    obtain ⟨j₀, h₀⟩ : ∃ j₀ : I, ∀ i, j₀ ≤ i :=
      ⟨wellFounded_lt.min Set.univ ⟨i, trivial⟩, fun i =>
        not_lt.mp (wellFounded_lt.not_lt_min Set.univ (x := i) trivial)⟩
    obtain ⟨z, hz⟩ := L.vert_nonempty (F j₀)
    exact (H j₀ h₀ i z hz x hx).symm.trans (H j₀ h₀ j z hz y hy)
  intro j₀ h₀ j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro x hx y hy
    rcases (h₀ j).eq_or_lt with rfl | hlt
    · exact hf _ x hx y hy
    · obtain ⟨k, hk, z, hz, ho⟩ := h₃ hlt
      obtain ⟨w, hw, hwz⟩ := Finset.exists_mem_ne (h₂ j) z
      exact (ih k hk x hx w (ho.mem_vert hw hwz)).trans (hf j w hw y hy)

/-! ### Label sequences that are prefixes -/

/-- The poset of the sets `x = ∅`, `p = {0}`, `q = {0, 1}`, `r = {2}`, `y = {0, 1, 2}` and
`t = {0, 1, 2, 3}`. Its maximal chains are `x < p < q < y < t` and `x < r < y < t`. -/
abbrev PrefixExample : Type :=
  {s : Finset (Fin 4) // s ∈ ({∅, {0}, {0, 1}, {2}, {0, 1, 2}, {0, 1, 2, 3}} : Finset _)}

namespace PrefixExample

private instance : DecidableLT PrefixExample := fun x y => inferInstanceAs (Decidable (x.1 ⊂ y.1))

private instance (x y : PrefixExample) : Decidable (x ⋖ y) :=
  inferInstanceAs (Decidable (x < y ∧ ∀ ⦃c⦄, x < c → ¬ c < y))

/-- The labels: `2` for the covering relation `y ⋖ t`, and `1` for all others. -/
def label (a _ : PrefixExample) : ℤ := if a.1 = {0, 1, 2} then 2 else 1

/-- **Chains that differ only in one interval.** For `c = x < p < q < y` and `d = x < r < y`, and
the last step `y < t`, the label sequence `1, 1, 1, 2` of `c, t` lexicographically precedes the
label sequence `1, 1, 2` of `d, t`. In the interval `[x, y]` the label sequence `1, 1` of `d` is a
prefix of the label sequence `1, 1, 1` of `c`; so neither chain precedes the other one there, and in
the dictionary order `d` comes before `c`. -/
theorem exists_chains : ∃ (x y t : PrefixExample) (c d : ArrowChain x y) (e : ArrowChain y t),
    (c.IsSaturated ∧ d.IsSaturated ∧ e.IsSaturated) ∧
    (c.labels (edgeLabeling label) = [1, 1, 1] ∧ d.labels (edgeLabeling label) = [1, 1] ∧
      e.labels (edgeLabeling label) = [2]) ∧
    LexPrec ((c ++ e).labels (edgeLabeling label)) ((d ++ e).labels (edgeLabeling label)) ∧
    ¬ LexPrec (c.labels (edgeLabeling label)) (d.labels (edgeLabeling label)) ∧
    ¬ LexPrec (d.labels (edgeLabeling label)) (c.labels (edgeLabeling label)) ∧
    d.labels (edgeLabeling label) < c.labels (edgeLabeling label) := by
  let x : PrefixExample := ⟨∅, by decide⟩
  let p : PrefixExample := ⟨{0}, by decide⟩
  let q : PrefixExample := ⟨{0, 1}, by decide⟩
  let r : PrefixExample := ⟨{2}, by decide⟩
  let y : PrefixExample := ⟨{0, 1, 2}, by decide⟩
  let t : PrefixExample := ⟨{0, 1, 2, 3}, by decide⟩
  have h₁ : x ⋖ p := by decide
  have h₂ : p ⋖ q := by decide
  have h₃ : q ⋖ y := by decide
  have h₄ : x ⋖ r := by decide
  have h₅ : r ⋖ y := by decide
  have h₆ : y ⋖ t := by decide
  have hc : (covCons h₁ (covCons h₂ (covCons h₃ (.nil y)))).labels (edgeLabeling label) =
      [1, 1, 1] := by
    simp only [labels_covCons, labels_nil]
    decide
  have hd : (covCons h₄ (covCons h₅ (.nil y))).labels (edgeLabeling label) = [1, 1] := by
    simp only [labels_covCons, labels_nil]
    decide
  have he : (covCons h₆ (.nil t)).labels (edgeLabeling label) = [2] := by
    simp only [labels_covCons, labels_nil]
    decide
  refine ⟨x, y, t, _, _, _, ⟨?_, ?_, ?_⟩, ⟨hc, hd, he⟩, ?_, ?_, ?_, ?_⟩
  · simp only [isSaturated_covCons, isSaturated_nil]
  · simp only [isSaturated_covCons, isSaturated_nil]
  · simp only [isSaturated_covCons, isSaturated_nil]
  · rw [labels_append, labels_append, hc, hd, he]
    simp
  · rw [hc, hd]
    simp
  · rw [hc, hd]
    simp
  · rw [hc, hd]
    decide

end PrefixExample

/-! ### Labels in a poset without comparability -/

/-- The sets `{0}`, `{1}`, `{0, 1}` and `{2}`, `{3}`, `{2, 3}`, together with the least element `∅`
and the greatest element `{0, 1, 2, 3}`. -/
abbrev TwoVeesHat : Type :=
  {s : Finset (Fin 4) // s ∈ ({∅, {0}, {1}, {0, 1}, {2}, {3}, {2, 3}, Finset.univ} : Finset _)}

namespace TwoVeesHat

instance : BoundedOrder TwoVeesHat where
  bot := ⟨∅, by decide⟩
  bot_le x := Finset.empty_subset x.1
  top := ⟨Finset.univ, by decide⟩
  le_top x := Finset.subset_univ x.1

private instance : DecidableLT TwoVeesHat := fun x y => inferInstanceAs (Decidable (x.1 ⊂ y.1))

private instance (x y : TwoVeesHat) : Decidable (x ⋖ y) :=
  inferInstanceAs (Decidable (x < y ∧ ∀ ⦃c⦄, x < c → ¬ c < y))

/-- Every covering relation is labelled by itself, and different labels are incomparable: the labels
are the subsets with one element of the set of all pairs, ordered by inclusion. -/
def label (x y : TwoVeesHat) : Finset (TwoVeesHat × TwoVeesHat) := {(x, y)}

theorem not_lexPrec {x y z w : TwoVeesHat} (c : ArrowChain x y) (d : ArrowChain z w) :
    ¬ LexPrec (c.labels (edgeLabeling label)) (d.labels (edgeLabeling label)) := by
  intro h
  obtain ⟨u, a, b, l, m, hab, hc, hd⟩ := lexPrec_iff_exists.mp h
  have hmem : ∀ {x y : TwoVeesHat} (c : ArrowChain x y) (a),
      a ∈ c.labels (edgeLabeling label) → a.card = 1 := by
    intro x y c a ha
    induction c with
    | nil => exact (List.not_mem_nil ha).elim
    | cons f hf c ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      exacts [Finset.card_singleton _, ih ha]
  have := Finset.card_lt_card hab
  rw [hmem c a (by simp [hc]), hmem d b (by simp [hd])] at this
  exact lt_irrefl _ this

/-- The LEX-condition and the prefix condition hold for the labels in the poset. -/
theorem lexCondition_and_prefixCondition :
    LexCondition (edgeLabeling label) ∧ PrefixCondition (edgeLabeling label) := by
  constructor
  · intro x y z t p q r hxy hyz hzt hp hq hr h₁ _
    -- in the interval `[x, z]` there is another maximal chain
    have key : ∀ x y z : TwoVeesHat, (x < y ∧ y < z ∧ z < ⊤) →
        ∃ y', y' ≠ y ∧ x ⋖ y' ∧ y' ⋖ z := by decide
    have hz : z < ⊤ := (lt_of_le_of_ne r.le hzt).trans_le le_top
    obtain ⟨y', hy', hx, hz⟩ := key x y z
      ⟨lt_of_le_of_ne p.le hxy, lt_of_le_of_ne q.le hyz, hz⟩
    refine (not_lexPrec _ _ (h₁ (covCons hx (covCons hz (.nil z))) ?_ (Subsingleton.elim _ _)
      fun h => ?_)).elim
    · simp only [isSaturated_covCons, isSaturated_nil]
    · have hy : y ∈ (p ++ q).objs := by
        rw [objs_append]
        exact List.mem_append_left _ (mem_objs_of_ne hxy p)
      rw [← h] at hy
      simp only [objs_covCons, objs_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
      exact hy.elim (fun h => hy' h.symm) hyz
  · refine prefixCondition_of_injective fun x y y' _ _ h => ?_
    exact (Prod.mk.inj (Finset.singleton_injective h)).2

/-- The order complex of the proper part, the disjoint union of two posets with three elements, is
not shellable. -/
theorem not_isNonpureShellable : ¬ IsNonpureShellable
    (orderComplex {x : TwoVeesHat // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex := by
  intro h
  obtain ⟨n, F, hF⟩ := isNonpureShellable_iff_isShellable.mp h
  let f : {x : TwoVeesHat // x ≠ ⊥ ∧ x ≠ ⊤} → Prop := fun x => 0 ∈ x.1.1 ∨ 1 ∈ x.1.1
  -- `f` is constant on chains, but not on all elements
  have hf : ∀ x y : {x : TwoVeesHat // x ≠ ⊥ ∧ x ≠ ⊤}, x ≤ y → (f x ↔ f y) := by
    have : ∀ x y : TwoVeesHat, (x ≠ ⊥ ∧ x ≠ ⊤) → (y ≠ ⊥ ∧ y ≠ ⊤) → x.1 ⊆ y.1 →
        ((0 ∈ x.1 ∨ 1 ∈ x.1) ↔ (0 ∈ y.1 ∨ 1 ∈ y.1)) := by decide
    exact fun x y => this x.1 y.1 x.2 y.2
  have hnb : ∀ x : {x : TwoVeesHat // x ≠ ⊥ ∧ x ≠ ⊤}, ∃ y, y ≠ x ∧ (x ≤ y ∨ y ≤ x) := by
    have : ∀ x : TwoVeesHat, (x ≠ ⊥ ∧ x ≠ ⊤) → ∃ y, (y ≠ ⊥ ∧ y ≠ ⊤) ∧ y ≠ x ∧
        (x.1 ⊆ y.1 ∨ y.1 ⊆ x.1) := by decide
    intro x
    obtain ⟨y, hy, hne, h⟩ := this x.1 x.2
    exact ⟨⟨y, hy⟩, fun h => hne (congrArg Subtype.val h), h⟩
  have hchain : ∀ j, IsChain (· ≤ ·) ((F j).1 : Set {x : TwoVeesHat // x ≠ ⊥ ∧ x ≠ ⊤}) :=
    fun j => (mem_orderComplex_iff.mp (F j).2).2
  have hcard : ∀ j, 2 ≤ (F j).1.card := by
    intro j
    by_contra hlt
    obtain ⟨x, hx⟩ := (mem_orderComplex_iff.mp (F j).2).1
    have hFx : (F j).1 = {x} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => ?_⟩
      by_contra hne
      exact hlt (Finset.one_lt_card.mpr ⟨y, hy, x, hx, hne⟩)
    obtain ⟨y, hne, hy⟩ := hnb x
    let σ : Face (orderComplex {x : TwoVeesHat // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex :=
      ⟨{x, y}, mem_orderComplex_iff.mpr ⟨⟨x, by simp⟩, by
        rw [Finset.coe_pair]
        exact (IsChain.singleton.insert fun z hz _ => by
          rw [Set.mem_singleton_iff.mp hz]
          exact hy)⟩⟩
    have hle : F j ≤ σ := by
      change (F j).1 ⊆ {x, y}
      rw [hFx]
      simp
    have h' := (hF.isMax_iff.mpr ⟨j, rfl⟩ : IsMax (F j)) hle
    have hy' : y ∈ (F j).1 := h' (by simp [σ])
    rw [hFx] at hy'
    exact hne (Finset.mem_singleton.mp hy')
  have hconst : ∀ x y : {x : TwoVeesHat // x ≠ ⊥ ∧ x ≠ ⊤}, f x = f y := by
    intro x y
    have hv : ∀ x : {x : TwoVeesHat // x ≠ ⊥ ∧ x ≠ ⊤}, ∃ j, x ∈ (F j).1 := by
      intro x
      obtain ⟨j, hj⟩ := hF.exists_le ⟨{x}, mem_orderComplex_iff.mpr ⟨⟨x, by simp⟩, by simp⟩⟩
      exact ⟨j, hj (Finset.mem_singleton_self x)⟩
    obtain ⟨i, hi⟩ := hv x
    obtain ⟨j, hj⟩ := hv y
    refine hF.apply_eq_of_two_le_card hcard (fun j x hx y hy => propext ?_) hi hj
    rcases (hchain j).total hx hy with h | h
    exacts [hf x y h, (hf y x h).symm]
  have h₀ : ((⟨{0}, by decide⟩ : TwoVeesHat) ≠ ⊥ ∧ (⟨{0}, by decide⟩ : TwoVeesHat) ≠ ⊤) := by decide
  have h₂ : ((⟨{2}, by decide⟩ : TwoVeesHat) ≠ ⊥ ∧ (⟨{2}, by decide⟩ : TwoVeesHat) ≠ ⊤) := by decide
  have := hconst ⟨_, h₀⟩ ⟨_, h₂⟩
  simp [f] at this

/-- No labeling of the covering relations, with labels in any poset, satisfies the LEX-condition
such that any two maximal chains of an interval are comparable. In particular there is no
LEX-labeling with integers as labels. -/
theorem not_isLexLabeling {Λ : Type w} [Preorder Λ] (ℓ : ArrowLabeling TwoVeesHat Λ) :
    ¬ IsLexLabeling ℓ := fun h => by
  have : Nonempty {x : TwoVeesHat // x ≠ ⊥ ∧ x ≠ ⊤} := ⟨⟨⟨{0}, by decide⟩, by decide⟩⟩
  exact not_isNonpureShellable (isNonpureShellable_orderComplex_of_hasImprovements
    (ι := OrderEmbedding.subtype _) exists_eq_subtype_iff h.hasImprovements)

end TwoVeesHat

end TopComb
