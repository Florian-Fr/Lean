module

public import TopComb.InitialScaffold.Basic
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Objects and relations forced by initiality

For a functor to a poset, initiality forces the image to meet each component of each
open downset. If the point above the downset is in the image, then some image arrow
runs to that point from each component. These facts hold without well-foundedness.
-/

@[expose] public section

open CategoryTheory

namespace TopComb.InitialScaffold

universe u v w

variable {Q : Type u} [PartialOrder Q] {C : Type v} [Category.{w} C] (F : C ⥤ Q)

/-- The image of a functor injective on objects, as in Definition 4.1 and Lemma 4.2 of
arXiv:2601.00209. Injectivity on objects makes image relations closed under composition. -/
def image (hi : Function.Injective F.obj) : Subposet Q where
  obj := Set.range F.obj
  hom p q := ∃ f : Arrow C, F.obj f.left = p ∧ F.obj f.right = q
  source := by
    rintro p q ⟨f, rfl, _⟩
    exact ⟨_, rfl⟩
  target := by
    rintro p q ⟨f, _, rfl⟩
    exact ⟨_, rfl⟩
  le := by
    rintro p q ⟨f, rfl, rfl⟩
    exact (F.map f.hom).le
  refl := by
    rintro _ ⟨x, rfl⟩
    exact ⟨Arrow.mk (𝟙 x), rfl, rfl⟩
  trans := by
    rintro p q r ⟨f, hp, hq⟩ ⟨g, hq', hr⟩
    have e := hi (hq.trans hq'.symm)
    exact ⟨Arrow.mk (f.hom ≫ eqToHom e ≫ g.hom), hp, hr⟩

variable [F.Initial]

theorem exists_below {q : Q} (a : Set.Iio q) :
    ∃ x : CostructuredArrow F q, F.obj x.left ≤ a.val := by
  obtain ⟨x⟩ := (Functor.Initial.out (F := F) a.val).is_nonempty
  exact ⟨CostructuredArrow.mk (Y := x.left) (homOfLE (x.hom.le.trans (le_of_lt a.property))),
    x.hom.le⟩

/-- Proposition 4.4(i) of arXiv:2601.00209. Each point with disconnected open downset
lies in the image of every initial functor, even for a poset without well-foundedness. -/
theorem mem_range_of_disconnected {q : Q} (hq : ¬ IsConnected (Set.Iio q)) :
    q ∈ Set.range F.obj := by
  by_contra hn
  let i (x : CostructuredArrow F q) : Set.Iio q :=
    ⟨F.obj x.left, x.hom.le.lt_of_ne (fun e => hn ⟨x.left, e⟩)⟩
  have : Nonempty (Set.Iio q) := (Functor.Initial.out (F := F) q).is_nonempty.map i
  apply hq
  apply IsConnected.of_constant_of_preserves_morphisms
  intro α f hf a b
  obtain ⟨x, hx⟩ := exists_below F a
  obtain ⟨y, hy⟩ := exists_below F b
  have h {s t : CostructuredArrow F q} (g : s ⟶ t) : f (i s) = f (i t) :=
    hf (homOfLE (F.map g.left).le)
  calc
    f a = f (i x) := (hf (homOfLE hx)).symm
    _ = f (i y) := constant_of_preserves_morphisms (f ∘ i) (fun _ _ g => h g) x y
    _ = f b := hf (homOfLE hy)

/-- An initial functor has an arrow over some relation from each component below an
image point to that point. This is the first relation in the descent of Proposition 4.4(ii)
of arXiv:2601.00209. -/
theorem exists_arrow_from_component {q : Q} (hq : q ∈ Set.range F.obj) (A : Components q) :
    ∃ f : Arrow C, F.obj f.right = q ∧
      ∃ h : F.obj f.left < q, component ⟨F.obj f.left, h⟩ = A := by
  by_contra hn
  let inA (x : CostructuredArrow F q) :=
    ∃ h : F.obj x.left < q, component ⟨F.obj x.left, h⟩ = A
  have stable {x y : CostructuredArrow F q} (g : x ⟶ y) : inA x ↔ inA y := by
    have hxy := (F.map g.left).le
    constructor
    · rintro ⟨hx, h⟩
      have hy := y.hom.le.lt_of_ne (fun e => hn ⟨Arrow.mk g.left, e, hx, h⟩)
      refine ⟨hy, ?_⟩
      exact (component_eq_of_le (x := ⟨_, hx⟩) hxy).symm.trans h
    · rintro ⟨hy, h⟩
      refine ⟨lt_of_le_of_lt hxy hy, ?_⟩
      exact (component_eq_of_le (y := ⟨_, hy⟩) hxy).trans h
  obtain ⟨a, ha⟩ := Quotient.exists_rep A
  obtain ⟨x, hx⟩ := exists_below F a
  have hx' : inA x :=
    ⟨lt_of_le_of_lt hx a.property, (component_eq_of_le (y := a) hx).trans ha⟩
  obtain ⟨c, hc⟩ := hq
  let y : CostructuredArrow F q := CostructuredArrow.mk (Y := c) (homOfLE (le_of_eq hc))
  have hy : inA y :=
    (constant_of_preserves_morphisms inA (fun _ _ g => propext (stable g)) x y).mp hx'
  obtain ⟨hlt, _⟩ := hy
  exact (ne_of_lt hlt) hc

end TopComb.InitialScaffold
