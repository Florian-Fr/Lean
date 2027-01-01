module

public import TopComb.ScaffoldBounds.Grid
public import TopComb.ScaffoldBounds.Search

/-!
# Representing a scaffold by rows

A row consists of a target and the strict sources chosen for that target. The identity
arrows are implicit. It suffices to consider a finite list of candidates covering the
points whose open downsets are disconnected.
-/

@[expose] public section

open CategoryTheory Finset

namespace TopComb.InitialScaffold

variable {α Q : Type*} [PartialOrder Q] {e : Q → α} {q : Q} {S : Finset α}

/-- A choice of one minimum in each component below `q`. -/
structure Sources (e : Q → α) (q : Q) (S : Finset α) : Prop where
  sound : ∀ a ∈ S, ∃ x : Set.Iio q, e x.val = a ∧ IsMin x.val
  reps : ∀ A : Components q, ∃! x : Set.Iio q, component x = A ∧ e x.val ∈ S

theorem Sources.one_iff (h : Sources e q S) (he_inj : Function.Injective e) :
    #S = 1 ↔ IsConnected (Set.Iio q) := by
  rw [connected_iff_components, card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨x, -, -⟩ := h.sound a (ha ▸ mem_singleton_self a)
    refine ⟨⟨x⟩, ?_⟩
    intro z w
    obtain ⟨u, hu, hu'⟩ := (h.reps (component z)).exists
    obtain ⟨v, hv, hv'⟩ := (h.reps (component w)).exists
    have he : e u.val = e v.val := (mem_singleton.mp (ha ▸ hu')).trans
      (mem_singleton.mp (ha ▸ hv')).symm
    exact hu.symm.trans ((congrArg component (Subtype.ext (he_inj he))).trans hv)
  · rintro ⟨⟨x⟩, hx⟩
    obtain ⟨z, hz, hu⟩ := h.reps (component x)
    refine ⟨e z.val, eq_singleton_iff_unique_mem.mpr ⟨hz.2, ?_⟩⟩
    intro a ha
    obtain ⟨y, hy, -⟩ := h.sound _ ha
    exact hy.symm.trans (congrArg (fun b : Set.Iio q => e b.val) (hu y ⟨hx y x, hy ▸ ha⟩))

/-- Output format. Every row specifies the strict predecessors in the scaffold. -/
abbrev Rows (α : Type*) := Finset (α × Finset α)

/-- The output is exactly the rows of an initial scaffold in the given encoding. -/
def Reports (e : Q → α) (out : Rows α) : Prop :=
  ∃ P : Subposet Q, IsScaffold P ∧ ∀ a S, (a, S) ∈ out ↔
    ∃ y : Q, e y = a ∧ y ∈ P.obj ∧
      ∀ b, b ∈ S ↔ ∃ x : Q, e x = b ∧ x < y ∧ P.hom x y

variable [DecidableEq α]

/-- Keep the candidates whose rows have size other than one. -/
def assemble (C : Finset α) (r : α → Finset α) : Rows α :=
  (C.filter fun a => #(r a) ≠ 1).image fun a => (a, r a)

theorem assemble_correct (he : Function.Injective e) (C : Finset α) (r : α → Finset α)
    (hc : ∀ a ∈ C, ∃ y : Q, e y = a)
    (hcover : ∀ y : Q, ¬ IsConnected (Set.Iio y) → e y ∈ C)
    (hr : ∀ y : Q, e y ∈ C → Sources e y (r (e y))) : Reports e (assemble C r) := by
  let P : Subposet Q := {
    obj := {y | ¬ IsConnected (Set.Iio y)}
    hom := fun x y => ¬ IsConnected (Set.Iio y) ∧ (x = y ∨ x < y ∧ e x ∈ r (e y))
    source := by
      rintro x y ⟨hy, rfl | ⟨-, hx⟩⟩
      · exact hy
      obtain ⟨z, hz, hm⟩ := (hr y (hcover y hy)).sound _ hx
      exact disconnected_of_isMin (he hz ▸ hm)
    target := fun h => h.1
    le := by
      rintro x y ⟨-, rfl | ⟨h, -⟩⟩
      · exact le_rfl
      · exact h.le
    refl := fun h => ⟨h, Or.inl rfl⟩
    trans := by
      rintro x y z h ⟨hz, rfl | ⟨hy, hy'⟩⟩
      · exact h
      obtain ⟨u, hu, hm⟩ := (hr z (hcover z hz)).sound _ hy'
      rcases h.2 with rfl | ⟨hl, -⟩
      · exact ⟨hz, Or.inr ⟨hy, hy'⟩⟩
      · exact (isMin_iff_forall_not_lt.mp (show IsMin y from he hu ▸ hm) x hl).elim
  }
  refine ⟨P, ⟨fun _ => Iff.rfl, ?_⟩, ?_⟩
  · intro y hy A
    obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := (hr y (hcover y hy)).reps A
    refine ⟨x, ⟨hx, hy, Or.inr ⟨x.property, hx'⟩⟩, ?_⟩
    rintro z ⟨hz, -, h⟩
    exact hu z ⟨hz, (h.resolve_left z.property.ne).2⟩
  · intro a T
    constructor
    · intro h
      obtain ⟨b, hb, hbt⟩ := mem_image.mp h
      obtain ⟨hb, hn⟩ := mem_filter.mp hb
      obtain ⟨y, rfl⟩ := hc b hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbt
      have hy : y ∈ P.obj := fun h => hn (((hr _ hb).one_iff he).mpr h)
      refine ⟨y, rfl, hy, fun b => ⟨fun hm => ?_, ?_⟩⟩
      · obtain ⟨x, hx, -⟩ := (hr y hb).sound _ hm
        exact ⟨x.val, hx, x.property, hy, Or.inr ⟨x.property, hx ▸ hm⟩⟩
      · rintro ⟨x, rfl, hxy, -, h⟩
        exact (h.resolve_left hxy.ne).2
    · rintro ⟨y, rfl, hy, ht⟩
      have hb := hcover y hy
      have et : r (e y) = T := by
        ext b
        rw [ht]
        constructor
        · intro hm
          obtain ⟨x, hx, -⟩ := (hr y hb).sound _ hm
          exact ⟨x.val, hx, x.property, hy, Or.inr ⟨x.property, hx ▸ hm⟩⟩
        · rintro ⟨x, rfl, hxy, -, h⟩
          exact (h.resolve_left hxy.ne).2
      exact mem_image.mpr ⟨e y,
        mem_filter.mpr ⟨hb, fun h => hy (((hr y hb).one_iff he).mp h)⟩,
        Prod.ext rfl et⟩

theorem Sources.of_selected {ι : Type*} {V R : Finset ι} {L : List ι}
    {tag : ι → Option (Components q)} {point : ι → α} (he : Function.Injective e)
    (h : Search.Selected tag V L R)
    (hs : ∀ i ∈ V, i ∈ L → ∃ x : Set.Iio q, e x.val = point i ∧ IsMin x.val ∧
      tag i = some (component x))
    (hc : ∀ A : Components q, ∃ i ∈ V, i ∈ L ∧ tag i = some A) :
    Sources e q (R.image point) := by
  have pick (i) (hi : i ∈ R) := hs i (h.mem i hi).1 (h.mem i hi).2
  constructor
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨x, hx, hmin, -⟩ := pick i hi
    exact ⟨x, hx, hmin⟩
  · intro A
    obtain ⟨i, hiv, hil, hi⟩ := hc A
    obtain ⟨j, hj, hji⟩ := h.cover _ hil hiv
    obtain ⟨x, hx, -, hjx⟩ := pick j hj
    refine ⟨x, ⟨Option.some.inj (hjx.symm.trans (hji.trans hi)), mem_image.mpr
      ⟨j, hj, hx.symm⟩⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    obtain ⟨k, hk, hky⟩ := mem_image.mp hy'
    obtain ⟨z, hz, -, hkz⟩ := pick k hk
    have ezy : z = y := Subtype.ext (he (hz.trans hky))
    have ekj : k = j := h.unique hk hj (hkz.trans
      ((congrArg some ((congrArg component ezy).trans hy)).trans (hji.trans hi).symm))
    exact Subtype.ext (he (hky.symm.trans ((congrArg point ekj).trans hx.symm)))

end TopComb.InitialScaffold
