module

public import TopComb.InitialScaffold.Basic
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Connected lower sections of an initial scaffold

The inclusion of a scaffold is initial. In the induction on the ambient order, a function
constant along relations of the lower section induces a function on points of the ambient
open downset. Its value at a point is determined by any scaffold object below that point.
-/

@[expose] public section

open CategoryTheory

namespace TopComb.InitialScaffold

universe u v

variable {Q : Type u} [PartialOrder Q]

namespace Subposet

variable (P : Subposet Q)

/-- The intersection of `P` with the closed downset of `q`, ordered as in `P`. -/
abbrev down (q : Q) := {x : P.Obj // x.val ≤ q}

/-- Proposition 2.17 of arXiv:2601.00209. A subposet inclusion is initial precisely when
its intersection with each closed downset is connected. -/
theorem initial_iff : P.inclusion.Initial ↔ ∀ q : Q, IsConnected (P.down q) := by
  have aux (q : Q) : IsConnected (CostructuredArrow P.inclusion q) ↔ IsConnected (P.down q) := by
    let toDown (x : CostructuredArrow P.inclusion q) : P.down q := ⟨x.left, x.hom.le⟩
    let fromDown (x : P.down q) : CostructuredArrow P.inclusion q :=
      CostructuredArrow.mk (Y := x.val) (homOfLE x.property)
    constructor
    · intro h
      have : Nonempty (P.down q) := h.is_nonempty.map toDown
      apply IsConnected.of_constant_of_preserves_morphisms
      intro α f hf x y
      exact constant_of_preserves_morphisms (f ∘ toDown)
        (fun _ _ g => hf (homOfLE (leOfHom (CommaMorphism.left g))))
        (fromDown x) (fromDown y)
    · intro h
      have : Nonempty (CostructuredArrow P.inclusion q) := h.is_nonempty.map fromDown
      apply IsConnected.of_constant_of_preserves_morphisms
      intro α f hf x y
      have eq {a b : CostructuredArrow P.inclusion q} (hab : a.left ≤ b.left) : f a = f b :=
        hf (CostructuredArrow.homMk (homOfLE hab) (Subsingleton.elim _ _))
      calc
        f x = f (fromDown (toDown x)) := eq le_rfl
        _ = f (fromDown (toDown y)) :=
          constant_of_preserves_morphisms (f ∘ fromDown)
            (fun _ _ g => eq g.le) (toDown x) (toDown y)
        _ = f y := eq le_rfl
  exact ⟨fun h q => (aux q).mp (h.out q), fun h => ⟨fun q => (aux q).mpr (h q)⟩⟩

end Subposet

/-- A function constant on comparable pairs is constant on each component. -/
theorem eq_of_component_eq {q : Q} {α : Type v} (f : Set.Iio q → α)
    (hf : ∀ {x y}, x ≤ y → f x = f y) {x y : Set.Iio q} (h : component x = component y) :
    f x = f y := by
  have hz : Zigzag x y := Quotient.exact' h
  clear h
  induction hz with
  | refl => rfl
  | tail _ step ih =>
    refine ih.trans ?_
    rcases step with g | g
    · exact hf g.some.le
    · exact (hf g.some.le).symm

namespace IsScaffold

variable {P : Subposet Q} (h : IsScaffold P)

include h in
theorem nonempty_down [WellFoundedLT Q] (q : Q) : Nonempty (P.down q) := by
  obtain ⟨p, hp, hpq⟩ := exists_min_le q
  exact ⟨⟨⟨p, (h.objects p).mpr (disconnected_of_isMin hp)⟩, hpq⟩⟩

/-- Two scaffold objects in the same component of the open downset receive the same
value under any function on the closed lower section constant along scaffold relations. -/
theorem eq_of_same_component {q : Q} (ih : ∀ r < q, IsConnected (P.down r))
    {α : Type v} (f : P.down q → α) (hf : ∀ {x y}, x ≤ y → f x = f y)
    {x y : P.down q} (hx : x.val.val < q) (hy : y.val.val < q)
    (hxy : component ⟨x.val.val, hx⟩ = component ⟨y.val.val, hy⟩) : f x = f y := by
  let i (r : Set.Iio q) (a : P.down r.val) : P.down q :=
    ⟨a.val, a.property.trans (le_of_lt r.property)⟩
  let a (r : Set.Iio q) := (ih r.val r.property).is_nonempty.some
  let g (r : Set.Iio q) := f (i r (a r))
  have aux (r : Set.Iio q) (z : P.down q) (hz : z.val.val ≤ r.val) : f z = g r := by
    have := ih r.val r.property
    exact constant_of_preserves_morphisms (f ∘ i r) (fun _ _ k => hf k.le)
      ⟨z.val, hz⟩ (a r)
  have hg {r s : Set.Iio q} (hrs : r ≤ s) : g r = g s :=
    aux s (i r (a r)) ((a r).property.trans hrs)
  exact (aux ⟨_, hx⟩ x le_rfl).trans
    ((eq_of_component_eq g hg hxy).trans (aux ⟨_, hy⟩ y le_rfl).symm)

include h in
/-- Initiality in Theorem 3.5(ii) of arXiv:2601.00209. -/
theorem initial [WellFoundedLT Q] : P.inclusion.Initial := by
  apply P.initial_iff.mpr
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    have := h.nonempty_down q
    apply IsConnected.of_constant_of_preserves_morphisms
    intro α f hf
    have hf' {x y : P.down q} (hxy : x ≤ y) : f x = f y := hf (homOfLE hxy)
    by_cases hq : q ∈ P.obj
    · let t : P.down q := ⟨⟨q, hq⟩, le_rfl⟩
      have ht (x : P.down q) : f x = f t := by
        rcases x.property.eq_or_lt with e | hx
        · exact hf' (le_of_eq (Subtype.ext (Subposet.Obj.ext e)))
        obtain ⟨m, hm, hm'⟩ :=
          (h.relations q hq (component ⟨x.val.val, hx⟩)).exists
        let y : P.down q := ⟨⟨m.val, P.source hm'⟩, le_of_lt m.property⟩
        exact (eq_of_same_component ih f hf' (y := y) hx m.property hm.symm).trans
          (hf' hm')
      exact fun x y => (ht x).trans (ht y).symm
    · have hc : IsConnected (Set.Iio q) := by
        by_contra hn
        exact hq ((h.objects q).mpr hn)
      have lt (x : P.down q) : x.val.val < q :=
        x.property.lt_of_ne (fun e => hq (e ▸ x.val.mem))
      intro x y
      exact eq_of_same_component ih f hf' (lt x) (lt y)
        (Quotient.sound' (isPreconnected_zigzag _ _))

end IsScaffold

end TopComb.InitialScaffold
