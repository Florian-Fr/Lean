module

public import GHSpheres.KatzCharts
public import TopComb.Index.FlagComplex

@[expose] public section

/-!
# The graph of compatible tetrahedra

An edge means that all eight vertices together satisfy the strict diameter
bound. The antipodal map preserves the relation and sends each tetrahedron
to an incompatible one.
-/

noncomputable section
namespace GHSpheres.Katz

open TopComb Finset
open scoped RealInnerProductSpace Classical Pointwise

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {q : ℝ}

theorem points_unit (u : Unordered q) (x : E) (hx : x ∈ points u) : ‖x‖ = 1 := by
  obtain ⟨v, rfl⟩ := forget_surjective u
  rw [points_forget] at hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact v.property.1 i

theorem points_zero (u : Unordered q) :
    (0 : E) ∈ convexHull ℝ (points u : Set E) := by
  obtain ⟨v, rfl⟩ := forget_surjective u
  simpa [points_forget] using v.property.2.2

theorem points_nonempty (u : Unordered q) : (points u).Nonempty := by
  obtain ⟨v, rfl⟩ := forget_surjective u
  exact univ_nonempty.image _

theorem points_card (hb : q < cutoff) (u : Unordered q) : (points u).card = 4 := by
  obtain ⟨v, rfl⟩ := forget_surjective u
  exact (v.property.base hb).card

def reflectOrdered (u : Ordered q) : Ordered q := by
  refine ⟨fun i => -u.val i, fun i => by simp [u.property.1 i], ?_, ?_⟩
  · intro i j
    rw [inner_neg_left, inner_neg_right, neg_neg]
    exact u.property.2.1 i j
  · have he : Set.range (fun i => -u.val i) = -Set.range u.val := by
      ext a
      simp [neg_eq_iff_eq_neg]
    rw [he, convexHull_neg, Set.mem_neg, neg_zero]
    exact u.property.2.2

/-- The antipodal map on unordered tetrahedra. -/
def opposite : Unordered q → Unordered q :=
  Quotient.map (sa := orderRel q) (sb := orderRel q) reflectOrdered (by
    rintro u v ⟨e, he⟩
    exact ⟨e, funext fun i => congrArg Neg.neg (congrFun he i)⟩)

private theorem opposite_forget (u : Ordered q) :
    opposite (forget u) = forget (reflectOrdered u) := rfl

theorem opposite_involutive : Function.Involutive (opposite (q := q)) := by
  intro u
  obtain ⟨v, rfl⟩ := forget_surjective u
  rw [opposite_forget, opposite_forget]
  exact congrArg forget (Subtype.ext (funext fun i => neg_neg (v.val i)))

theorem points_opposite (u : Unordered q) (a : E) :
    a ∈ points (opposite u) ↔ -a ∈ points u := by
  obtain ⟨v, rfl⟩ := forget_surjective u
  rw [opposite_forget, points_forget, points_forget]
  simp [reflectOrdered, neg_eq_iff_eq_neg]

/-- The compatibility graph on the unordered space, with antipodal symmetry. -/
def compatGraph (q : ℝ) (hb : q < cutoff) : FlagComplex.Data (Unordered q) where
  R := Compatible
  s := ⟨opposite, opposite, opposite_involutive, opposite_involutive⟩
  ss := opposite_involutive
  symm _ _ := Compatible.symm
  swap := by
    intro u v
    change Compatible (opposite u) v ↔ Compatible u (opposite v)
    constructor
    · intro h a ha b hb
      rw [points_opposite] at hb
      have he := h (-a) (by simpa [points_opposite]) (-b) hb
      simpa using he
    · intro h a ha b hb
      rw [points_opposite] at ha
      have he := h (-a) ha (-b) (by simpa [points_opposite])
      simpa using he
  noPair := by
    intro u h
    obtain ⟨x, hx⟩ := points_nonempty u
    have he := h x hx (-x) ((points_opposite u _).mpr (by simpa))
    rw [inner_neg_right, real_inner_self_eq_norm_sq, points_unit u x hx, one_pow] at he
    linarith [cutoff_lt_half]

theorem compatRefl (q : ℝ) (hb : q < cutoff) : FlagComplex.Refl (compatGraph q hb) :=
  compatible_self

end GHSpheres.Katz
