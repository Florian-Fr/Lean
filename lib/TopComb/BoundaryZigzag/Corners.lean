module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Minimal

/-!
# The corners of an interval in the integer grid

For Definition 3.5 of arXiv:2111.15058, the lower zigzag alternates minima and joins
of consecutive minima. Connectedness ensures that these joins exist in the interval.
The minima below any point form a consecutive block. Applying the same argument to
the dual order gives the upper zigzag.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace TopComb.BoundaryZigzag

/-- A finite interval in the integer grid, Definition 2.1 of arXiv:2111.15058.
Categorical connectedness means nonemptiness and connectivity by comparabilities. -/
structure Interval where
  /-- Grid points in the interval. -/
  carrier : Set (ℤ × ℤ)
  finite : carrier.Finite
  convex : carrier.OrdConnected
  connected : CategoryTheory.IsConnected carrier

attribute [instance] Interval.connected

instance (I : Interval) : Finite I.carrier := I.finite

/-- Coordinates for either the lower or upper zigzag. Bounded pairs have joins. -/
structure Grid (P : Type) [PartialOrder P] where
  /-- Coordinate used to order the minimal points. -/
  x : P → ℤ
  /-- The other coordinate. -/
  y : P → ℤ
  le_iff : ∀ {a b}, a ≤ b ↔ x a ≤ x b ∧ y a ≤ y b
  connected : CategoryTheory.IsConnected P
  joins : ∀ {a b c : P}, a ≤ c → b ≤ c →
    ∃ z, a ≤ z ∧ b ≤ z ∧ ∀ w, a ≤ w → b ≤ w → z ≤ w

/-- The coordinates for the lower zigzag. -/
def Interval.lower (I : Interval) : Grid I.carrier where
  x a := a.1.1
  y a := a.1.2
  le_iff := Iff.rfl
  connected := I.connected
  joins {a b c} ha hb := by
    have hh : a.val ⊔ b.val ∈ I.carrier :=
      I.convex.out a.property c.property ⟨le_sup_left, sup_le ha hb⟩
    exact ⟨⟨_, hh⟩, (show a.val ≤ a.val ⊔ b.val from le_sup_left),
      (show b.val ≤ a.val ⊔ b.val from le_sup_right), fun w hu hv ↦
      (show a.val ⊔ b.val ≤ w.val from sup_le hu hv)⟩

/-- In the dual grid, sorting by increasing `-y` sorts maximal points by increasing `x`. -/
def Interval.upper (I : Interval) : Grid (I.carrier : Type)ᵒᵈ where
  x a := -(OrderDual.ofDual a).1.2
  y a := -(OrderDual.ofDual a).1.1
  le_iff := by
    intro a b
    rw [Int.neg_le_neg_iff, Int.neg_le_neg_iff, and_comm]
    rfl
  connected := by
    apply CategoryTheory.IsConnected.of_constant_of_preserves_morphisms
    intro α f h a b
    exact constant_of_preserves_morphisms (fun z : I.carrier ↦ f (OrderDual.toDual z))
      (fun _ _ g ↦ (h (homOfLE (leOfHom g))).symm) (OrderDual.ofDual a) (OrderDual.ofDual b)
  joins {a b c} ha hb := by
    let a' := OrderDual.ofDual a
    let b' := OrderDual.ofDual b
    have hh : a'.val ⊓ b'.val ∈ I.carrier :=
      I.convex.out (OrderDual.ofDual c).property a'.property ⟨le_inf ha hb, inf_le_left⟩
    exact ⟨OrderDual.toDual (⟨_, hh⟩ : I.carrier),
      (show a'.val ⊓ b'.val ≤ a'.val from inf_le_left),
      (show a'.val ⊓ b'.val ≤ b'.val from inf_le_right),
      fun w hu hv ↦ (show (OrderDual.ofDual w).val ≤ a'.val ⊓ b'.val from le_inf hu hv)⟩

namespace Grid

variable {P : Type} [PartialOrder P] (G : Grid P)

/-- A minimal point, ordered by the first coordinate as in Remark 3.4(ii)
of arXiv:2111.15058. -/
@[ext] structure Corner (G : Grid P) where
  /-- The point in the grid. -/
  val : P
  minimal : IsMin val

variable {G} in
theorem y_antitone {a b : G.Corner} (h : G.x a.val ≤ G.x b.val) :
    G.y b.val ≤ G.y a.val := by
  by_contra! h'
  exact h'.not_ge (G.le_iff.mp (b.minimal (G.le_iff.mpr ⟨h, h'.le⟩))).2

instance : LinearOrder G.Corner :=
  LinearOrder.lift' (fun a ↦ G.x a.val) fun _ b h ↦
    Corner.ext (b.minimal.eq_of_le (G.le_iff.mpr ⟨h.le, y_antitone h.ge⟩))

/-- One pair of consecutive minimal points. -/
@[ext] structure Gap where
  /-- The earlier minimal point. -/
  left : G.Corner
  /-- The next minimal point. -/
  right : G.Corner
  adjacent : left ⋖ right

theorem between {a b c : G.Corner} {p : P} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a.val ≤ p) (hc : c.val ≤ p) : b.val ≤ p :=
  G.le_iff.mpr ⟨le_trans (show G.x b.val ≤ G.x c.val from hbc) (G.le_iff.mp hc).1,
    le_trans (y_antitone hab) (G.le_iff.mp ha).2⟩

variable [Finite P]

instance : Finite G.Corner := Finite.of_injective Corner.val (fun _ _ ↦ Corner.ext)

instance : Finite G.Gap :=
  Finite.of_injective (fun d : G.Gap ↦ (d.left, d.right)) fun _ _ h ↦
    Gap.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem exists_corner_le (p : P) : ∃ a : G.Corner, a.val ≤ p := by
  obtain ⟨a, ha, h⟩ := (Set.toFinite (Set.Iic p)).exists_minimal ⟨p, le_rfl⟩
  exact ⟨⟨a, fun _ he ↦ h (he.trans ha) he⟩, ha⟩

instance : Nonempty G.Corner :=
  (G.exists_corner_le G.connected.is_nonempty.some).nonempty

/-- The leftmost corner. -/
def first : G.Corner :=
  (Set.finite_univ.exists_minimal Set.univ_nonempty).choose

theorem first_le (a : G.Corner) : G.first ≤ a :=
  (Set.finite_univ.exists_minimal Set.univ_nonempty).choose_spec.le (Set.mem_univ _)

theorem first_x_le (p : P) : G.x G.first.val ≤ G.x p := by
  obtain ⟨a, ha⟩ := G.exists_corner_le p
  exact le_trans (show G.x G.first.val ≤ G.x a.val from G.first_le a) (G.le_iff.mp ha).1

/-- Consecutive minima have a common upper bound. Otherwise the points lying above
some minimum to the left of the gap would form a separate connected component. -/
theorem common_upper (d : G.Gap) : ∃ p, d.left.val ≤ p ∧ d.right.val ≤ p := by
  by_contra h
  let L (p : P) := ∃ a : G.Corner, a ≤ d.left ∧ a.val ≤ p
  have hc : ∀ p q, p ≤ q → L p = L q := by
    intro p q hpq
    apply propext
    constructor
    · rintro ⟨a, ha, hap⟩
      exact ⟨a, ha, hap.trans hpq⟩
    · rintro ⟨a, ha, haq⟩
      obtain ⟨b, hb⟩ := G.exists_corner_le p
      by_cases hbl : b ≤ d.left
      · exact ⟨b, hbl, hb⟩
      · have hrb : d.right ≤ b := le_of_not_gt (hbl ∘ d.adjacent.le_of_lt)
        exact (h ⟨q, G.between ha (lt_of_not_ge hbl).le haq (hb.trans hpq),
          G.between (ha.trans d.adjacent.le) hrb haq (hb.trans hpq)⟩).elim
  let hd := G.connected
  have he := constant_of_preserves_morphisms L (fun p q f ↦ hc p q (leOfHom f))
    d.left.val d.right.val
  obtain ⟨a, ha, har⟩ := he.mp (show L d.left.val from ⟨d.left, le_rfl, le_rfl⟩)
  exact d.adjacent.lt.not_ge ((Corner.ext (d.right.minimal.eq_of_le har)) ▸ ha)

variable {G}

theorem Gap.exists_peak (d : G.Gap) :
    ∃ z, d.left.val ≤ z ∧ d.right.val ≤ z ∧
      ∀ w, d.left.val ≤ w → d.right.val ≤ w → z ≤ w := by
  obtain ⟨_, ha, hb⟩ := G.common_upper d
  exact G.joins ha hb

/-- The join between consecutive minima, or the meet in the dual application. -/
def Gap.peak (d : G.Gap) : P := d.exists_peak.choose

theorem Gap.left_le (d : G.Gap) : d.left.val ≤ d.peak := d.exists_peak.choose_spec.1

theorem Gap.right_le (d : G.Gap) : d.right.val ≤ d.peak := d.exists_peak.choose_spec.2.1

theorem Gap.peak_le (d : G.Gap) {p : P} (h : d.left.val ≤ p) (h' : d.right.val ≤ p) :
    d.peak ≤ p := d.exists_peak.choose_spec.2.2 p h h'

/-- A value on a consecutive block of corners is constant if it agrees across every
gap in that block. -/
theorem eq_of_adjacent {A : Type*} (D : G.Corner → Prop)
    (hc : ∀ {a b c}, a ≤ b → b ≤ c → D a → D c → D b)
    (f : ∀ a, D a → A)
    (h : ∀ d : G.Gap, ∀ ha hb, f d.left ha = f d.right hb)
    (a b : G.Corner) (ha : D a) (hb : D b) : f a ha = f b hb := by
  let _ := Fintype.ofFinite G.Corner
  let _ := Fintype.toLocallyFiniteOrder (α := G.Corner)
  have aux : ∀ a b, a ≤ b → ∀ ha hb, f a ha = f b hb := by
    intro a b hab
    rw [le_iff_reflTransGen_covBy] at hab
    induction hab with
    | refl => intros; rfl
    | @tail c b hac hcb ih =>
      intro ha hb
      have hd : D c := hc (le_iff_reflTransGen_covBy.mpr hac) hcb.le ha hb
      exact (ih ha hd).trans (h ⟨c, b, hcb⟩ hd hb)
  exact (le_total a b).elim (fun hab ↦ aux a b hab ha hb)
    fun hba ↦ (aux b a hba hb ha).symm

/-- The lower fence computation of Proposition 3.2 of arXiv:2111.15058 uses just the
gaps whose peaks lie under the given point. -/
theorem eq_below {A : Type*} (p : P) (f : ∀ a : G.Corner, a.val ≤ p → A)
    (h : ∀ d : G.Gap, ∀ hp : d.peak ≤ p,
      f d.left (d.left_le.trans hp) = f d.right (d.right_le.trans hp))
    (a b : G.Corner) (ha : a.val ≤ p) (hb : b.val ≤ p) : f a ha = f b hb :=
  eq_of_adjacent (fun c : G.Corner ↦ c.val ≤ p) (fun h h' ↦ G.between h h') f
    (fun d hl hr ↦ h d (d.peak_le hl hr)) a b ha hb

end Grid

/-- The first minimum lies below the first maximum, Remark 3.4(ii) of arXiv:2111.15058. -/
theorem Interval.first_le (I : Interval) :
    I.lower.first.val ≤ OrderDual.ofDual I.upper.first.val :=
  ⟨I.lower.first_x_le _, Int.neg_le_neg_iff.mp (I.upper.first_x_le _)⟩

end TopComb.BoundaryZigzag
