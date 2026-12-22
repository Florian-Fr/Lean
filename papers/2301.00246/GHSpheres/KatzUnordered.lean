module

public import GHSpheres.KatzShape

@[expose] public section

/-!
# Forgetting the order of spherical tetrahedra

For Remark 5.7 of arXiv:2301.00246, take the quotient topology by the relabeling
action. Forgetting the order is open. Below the upper angular threshold all four
vertices are distinct, so their set determines the orbit.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped Classical

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Perm" => Equiv.Perm (Fin 4)

/-- The orbit relation under relabeling. -/
def orderRel (q : ℝ) : Setoid (Ordered q) where
  r v w := ∃ e : Perm, w.val = v.val ∘ e
  iseqv := by
    constructor
    · exact fun v => ⟨1, rfl⟩
    · rintro v w ⟨e, he⟩
      exact ⟨e.symm, by rw [he]; ext i; simp⟩
    · rintro v w z ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e * f, by rw [hf, he]; rfl⟩

/-- Unordered spherical tetrahedra with the quotient topology. -/
abbrev Unordered (q : ℝ) := Quotient (orderRel q)

variable {q : ℝ}

/-- Forget the labels on the four vertices. -/
def forget (v : Ordered q) : Unordered q := Quotient.mk (orderRel q) v

theorem forget_eq (v w : Ordered q) :
    forget v = forget w ↔ ∃ e : Perm, w.val = v.val ∘ e :=
  Quotient.eq

theorem isQuotientMap_forget : Topology.IsQuotientMap (forget (q := q)) :=
  isQuotientMap_quotient_mk'

theorem continuous_forget : Continuous (forget (q := q)) := isQuotientMap_forget.continuous

theorem forget_surjective : Function.Surjective (forget (q := q)) :=
  isQuotientMap_forget.surjective

theorem reorder_range (v : Fin 4 → E) (e : Perm) :
    Set.range (v ∘ e) = Set.range v := by
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]

/-- The set of vertices of the tetrahedron. -/
def points : Unordered q → Finset E :=
  Quotient.lift (s := orderRel q) (fun v => univ.image v.val) (by
    rintro v w ⟨e, he⟩
    apply Finset.coe_injective
    simp [he]
    exact (reorder_range v.val e).symm)

theorem points_forget (v : Ordered q) : points (forget v) = univ.image v.val := rfl

theorem points_injective (hcut : q < cutoff) : Function.Injective (points (q := q)) := by
  intro x y
  obtain ⟨v, rfl⟩ := forget_surjective x
  obtain ⟨w, rfl⟩ := forget_surjective y
  rw [points_forget, points_forget, forget_eq]
  intro h
  have he (i : Fin 4) : ∃ j, v.val j = w.val i := by
    have hm : w.val i ∈ univ.image v.val := by rw [h]; exact mem_image_of_mem _ (mem_univ _)
    simpa using hm
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j hij
    exact w.property.injective hcut ((hf i).symm.trans ((congrArg v.val hij).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), funext fun i => (hf i).symm⟩

/-- Reorder the vertices by a permutation. -/
def reorder (e : Perm) (v : Ordered q) : Ordered q :=
  ⟨v.val ∘ e, fun i => v.property.1 (e i), fun i j => v.property.2.1 (e i) (e j),
    by rw [reorder_range]; exact v.property.2.2⟩

theorem continuous_reorder (e : Perm) : Continuous (reorder (q := q) e) := by
  have h : Continuous fun v : Ordered q => v.val ∘ e :=
    continuous_pi fun i => (continuous_apply (e i)).comp continuous_subtype_val
  exact h.subtype_mk _

theorem isOpenMap_forget : IsOpenMap (forget (q := q)) := by
  intro U hU
  apply isQuotientMap_forget.isCoinducing.isOpen_preimage.mp
  have he : forget ⁻¹' (forget '' U) = ⋃ e : Perm, reorder e ⁻¹' U := by
    ext v
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨e, he⟩ := (forget_eq v w).mp h.symm
      have hwe : w = reorder e v := Subtype.ext he
      exact ⟨e, show reorder e v ∈ U by rwa [← hwe]⟩
    · rintro ⟨e, he⟩
      exact ⟨reorder e v, he, ((forget_eq _ _).mpr ⟨e, rfl⟩).symm⟩
  rw [he]
  exact isOpen_iUnion fun e => hU.preimage (continuous_reorder e)

end GHSpheres.Katz
