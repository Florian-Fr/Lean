module

public import TopComb.InitialScaffold.Minimal
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card

/-!
# Candidates for initial scaffolds in a product of chains

Every nonminimal object of an initial scaffold of an order-convex subset of `ℕᵈ` is
a join of two minima. In at most three dimensions, one component of its open downset
lowers just one coordinate. Its minimum and that coordinate suffice to recover the
object. This gives a counting argument for Theorem 3.10 of arXiv:2601.00209.
-/

@[expose] public section

open CategoryTheory Finset

namespace TopComb.InitialScaffold

theorem connected_iff_components {Q : Type*} [PartialOrder Q] {q : Q} :
    IsConnected (Set.Iio q) ↔ Nonempty (Set.Iio q) ∧
      ∀ x y : Set.Iio q, component x = component y := by
  constructor
  · intro h
    exact ⟨h.is_nonempty, fun x y => Quotient.sound' (isPreconnected_zigzag x y)⟩
  · rintro ⟨hne, he⟩
    apply IsConnected.of_constant_of_preserves_morphisms
    intro α f hf x y
    exact eq_of_component_eq f (fun h => hf (homOfLE h)) (he x y)

theorem exists_separated {Q : Type*} [PartialOrder Q] {q : Q}
    (h : ¬ IsConnected (Set.Iio q)) (hm : ¬ IsMin q) :
    ∃ x y : Set.Iio q, component x ≠ component y := by
  obtain ⟨x, hx⟩ := not_isMin_iff.mp hm
  by_contra! ha
  exact h (connected_iff_components.mpr ⟨⟨x, hx⟩, ha⟩)

namespace Grid

/-- Lattice of `d`-tuples, ordered coordinatewise. -/
abbrev Point (d : ℕ) := Fin d → ℕ

variable {d : ℕ} {Q : Set (Point d)} {q : Q}

/-- Lemma 3.12 of arXiv:2601.00209, Dickson's lemma for a full subposet. -/
theorem finite_minima (Q : Set (Point d)) :
    {m | Minimal (· ∈ Q) m}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro a ha b hb e h
  exact e (le_antisymm h (hb.2 ha.1 h))

/-- The list of births, as a finite set. -/
noncomputable def minima (Q : Set (Point d)) : Finset (Point d) :=
  (finite_minima Q).toFinset

theorem mem_minima {m : Point d} : m ∈ minima Q ↔ Minimal (· ∈ Q) m :=
  (finite_minima Q).mem_toFinset

theorem mem_minima_iff (q : Q) : q.val ∈ minima Q ↔ IsMin q := by
  rw [mem_minima]
  exact ⟨fun h p hp => h.2 p.property hp, fun h => ⟨q.property, fun y hy => @h ⟨y, hy⟩⟩⟩

theorem component_shared (hQ : Q.OrdConnected) {x y : Set.Iio q} {i : Fin d}
    (hx : x.val.val i < q.val i) (hy : y.val.val i < q.val i) :
    component x = component y := by
  have hl : x.val.val ⊔ y.val.val < q.val :=
    Pi.lt_def.mpr ⟨sup_le x.property.le y.property.le, i, max_lt hx hy⟩
  let z : Set.Iio q :=
    ⟨⟨_, hQ.out x.val.property q.property ⟨le_sup_left, hl.le⟩⟩, hl⟩
  exact (component_eq_of_le (x := x) (y := z) (show x.val.val ≤ x.val.val ⊔ y.val.val from
    le_sup_left)).trans
    (component_eq_of_le (x := y) (y := z) (show y.val.val ≤ x.val.val ⊔ y.val.val from
      le_sup_right)).symm

theorem exists_deficit (x : Set.Iio q) : ∃ i : Fin d, x.val.val i < q.val i :=
  (Pi.lt_def.mp (show x.val.val < q.val from x.property)).2

/-- All joins of pairs of minima, including the diagonal. -/
def joins (M : Finset (Point d)) : Finset (Point d) :=
  (M ×ˢ M).image fun e => e.1 ⊔ e.2

theorem card_joins (M : Finset (Point d)) : #(joins M) ≤ #M * #M :=
  card_image_le.trans_eq (card_product _ _)

theorem mem_joins (hQ : Q.OrdConnected) (h : ¬ IsConnected (Set.Iio q)) :
    q.val ∈ joins (minima Q) := by
  by_cases hm : IsMin q
  · have ht := (mem_minima_iff q).mpr hm
    exact mem_image.mpr ⟨(q.val, q.val), mem_product.mpr ⟨ht, ht⟩, sup_idem _⟩
  obtain ⟨a, b, he⟩ := exists_separated h hm
  obtain ⟨x, hx, hxa⟩ := exists_min_in_component (component a)
  obtain ⟨y, hy, hyb⟩ := exists_min_in_component (component b)
  refine mem_image.mpr ⟨(x.val.val, y.val.val), mem_product.mpr
    ⟨(mem_minima_iff _).mpr hx, (mem_minima_iff _).mpr hy⟩, ?_⟩
  change x.val.val ⊔ y.val.val = q.val
  apply (sup_le (show x.val.val ≤ q.val from x.property.le) y.property.le).eq_of_not_lt
  intro hl
  obtain ⟨i, hi⟩ := (Pi.lt_def.mp hl).2
  obtain ⟨hx', hy'⟩ := max_lt_iff.mp hi
  exact he (hxa.symm.trans ((component_shared hQ hx' hy').trans hyb))

/-- Directions lowered by some member of a component. -/
noncomputable def directions (A : Components q) : Finset (Fin d) := by
  classical
  exact univ.filter fun i => ∃ x : Set.Iio q, component x = A ∧ x.val.val i < q.val i

theorem mem_directions {i : Fin d} {A : Components q} :
    i ∈ directions A ↔ ∃ x : Set.Iio q, component x = A ∧ x.val.val i < q.val i := by
  classical
  simp [directions]

theorem disjoint_directions (hQ : Q.OrdConnected) {A B : Components q} (hne : A ≠ B) :
    Disjoint (directions A) (directions B) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨x, hx, hx'⟩ := mem_directions.mp hi
  obtain ⟨y, hy, hy'⟩ := mem_directions.mp hj
  exact hne (hx.symm.trans ((component_shared hQ hx' hy').trans hy))

theorem exists_thin (hQ : Q.OrdConnected) (hd : d ≤ 3)
    (h : ¬ IsConnected (Set.Iio q)) (hm : ¬ IsMin q) :
    ∃ x y : Set.Iio q, component x ≠ component y ∧ #(directions (component x)) ≤ 1 := by
  obtain ⟨x, y, he⟩ := exists_separated h hm
  have hs := card_le_univ (directions (component x) ∪ directions (component y))
  rw [card_union_of_disjoint (disjoint_directions hQ he), Fintype.card_fin] at hs
  by_cases hx : #(directions (component x)) ≤ 1
  · exact ⟨x, y, he, hx⟩
  · exact ⟨y, x, he.symm, by omega⟩

/-- Other births weakly below a given birth after dropping coordinate `i`. -/
def peers (M : Finset (Point d)) (m : Point d) (i : Fin d) : Finset (Point d) :=
  M.filter fun b => b ≠ m ∧ ∀ j, j ≠ i → b j ≤ m j

/-- Raise coordinate `i` to the first level where the projection of a different
birth is weakly below the given one. Leave the point unchanged if there is no peer. -/
def raiseAxis (M : Finset (Point d)) (m : Point d) (i : Fin d) : Point d :=
  if h : (peers M m i).Nonempty then
    Function.update m i ((peers M m i).inf' h fun b => b i)
  else m

/-- A linear list of candidates for dimensions at most three. -/
def axial (M : Finset (Point d)) : Finset (Point d) :=
  M ∪ (M ×ˢ (univ : Finset (Fin d))).image fun e => raiseAxis M e.1 e.2

theorem card_axial (M : Finset (Point d)) : #(axial M) ≤ #M + #M * d := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans_eq ?_) _)
  rw [card_product, card_univ, Fintype.card_fin]

theorem mem_axial (hQ : Q.OrdConnected) (hd : d ≤ 3)
    (h : ¬ IsConnected (Set.Iio q)) : q.val ∈ axial (minima Q) := by
  by_cases hm : IsMin q
  · exact mem_union_left _ ((mem_minima_iff q).mpr hm)
  obtain ⟨x, y, he, hs⟩ := exists_thin hQ hd h hm
  obtain ⟨m, hmin, hmx⟩ := exists_min_in_component (component x)
  obtain ⟨a, ha, hay⟩ := exists_min_in_component (component y)
  obtain ⟨i, hi⟩ := exists_deficit m
  have hi' : i ∈ directions (component x) := mem_directions.mpr ⟨m, hmx, hi⟩
  have thin (z : Set.Iio q) (hz : z.val.val i < q.val i) (j : Fin d) (hj : j ≠ i) :
      z.val.val j = q.val j := by
    have hzx := (component_shared hQ hz hi).trans hmx
    exact (show z.val.val ≤ q.val from z.property.le) j |>.eq_of_not_lt fun hl =>
      hj (card_le_one_iff.mp hs (mem_directions.mpr ⟨z, hzx, hl⟩) hi')
  have ha' : a.val.val ∈ peers (minima Q) m.val.val i := by
    refine mem_filter.mpr ⟨(mem_minima_iff _).mpr ha, ?_, fun j hj => ?_⟩
    · intro e
      have e' : m = a := Subtype.ext (Subtype.ext e.symm)
      exact he (hmx.symm.trans ((congrArg component e').trans hay))
    · rw [thin m hi j hj]
      exact (show a.val.val ≤ q.val from a.property.le) j
  refine mem_union_right _ (mem_image.mpr ⟨(m.val.val, i),
    mem_product.mpr ⟨(mem_minima_iff _).mpr hmin, mem_univ _⟩, ?_⟩)
  change raiseAxis _ m.val.val i = _
  rw [raiseAxis, dite_eq_left (show (peers (minima Q) m.val.val i).Nonempty from ⟨_, ha'⟩)]
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    have hai := (show a.val.val ≤ q.val from a.property.le) i
    refine le_antisymm ((inf'_le (fun b => b i) ha').trans hai) ?_
    apply le_inf'
    intro b hb
    obtain ⟨hb', hbm, hbl⟩ := mem_filter.mp hb
    by_contra! hbi
    have hbq : b < q.val := by
      refine Pi.lt_def.mpr ⟨fun j => ?_, i, hbi⟩
      by_cases hj : j = i
      · exact hj ▸ hbi.le
      · exact (hbl j hj).trans ((show m.val.val ≤ q.val from m.property.le) j)
    let z : Set.Iio q := ⟨⟨b, (mem_minima.mp hb').1⟩, hbq⟩
    have hcomp : m.val ≤ z.val ∨ z.val ≤ m.val := by
      rcases le_total (m.val.val i) (b i) with hl | hl
      · left
        intro j
        by_cases hj : j = i
        · exact hj ▸ hl
        · exact le_of_eq ((thin m hi j hj).trans (thin z hbi j hj).symm)
      · right
        intro j
        by_cases hj : j = i
        · exact hj ▸ hl
        · exact hbl j hj
    rcases hcomp with hl | hl
    · exact hbm ((mem_minima.mp hb').2 (m.val.property) hl |>.antisymm hl)
    · exact hbm (congrArg Subtype.val (hmin.eq_of_le hl))
  · rw [Function.update_of_ne hj, thin m hi j hj]

end Grid

end TopComb.InitialScaffold
