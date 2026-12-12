module

public import Trapezoid.Defs
public import TopComb.Index.Products.Hopf

@[expose] public section

/-! # Hopf's zero theorem for maps odd in both sphere factors

Lemma 6 and Corollary 7, from Hopf's theorem in the library (`TopComb.hopf`,
`TopComb.hopf_conf₂`, `lib/TopComb/Index/Products/Hopf.lean`), a corollary of the Borsuk–Ulam
theorem for products of spheres. -/

noncomputable section
namespace Trapezoid

open TopComb (DisjointBits Conf₂)
open TopComb.Examples

/-- An odd map from Sᵐ to ℝᵐ has a zero in every dimension, including zero. -/
theorem oddSphere_zero {m : ℕ} (F : C(Sphere m, E m)) (ho : ∀ x, F (-x) = -F x) :
    ∃ x, F x = 0 :=
  TopComb.oddSphere_zero F ho

/-- **Lemma 6 (Hopf).** If m and q share no binary digit 1, every continuous
map Sᵐ × Sᑫ → ℝᵐ⁺ᑫ that is odd in each variable has a zero. -/
theorem hopf {m q : ℕ} (hbits : DisjointBits m q) (F : Sphere m × Sphere q → E (m+q))
    (hF : Continuous F) (hl : ∀ x y, F (-x,y) = -F (x,y)) (hr : ∀ x y, F (x,-y) = -F (x,y)) :
    ∃ z, F z = 0 :=
  TopComb.hopf hbits F hF hl hr

/-- The ordered configuration space of two distinct points. -/
abbrev F₂ (X : Type*) := Conf₂ X

/-- The involution of the ordered configuration space. -/
def swap {X : Type*} (p : F₂ X) : F₂ X := ⟨p.val.swap, p.property.symm⟩

/-- **Corollary 7.** Restriction along an equivariant sphere map in the ordered
configuration space suffices. An equivariant embedding in particular supplies
such a continuous map. -/
theorem cor7 {X : Type*} [TopologicalSpace X] {m q : ℕ} (hbits : DisjointBits m q)
    (e : Sphere m → F₂ X) (he : Continuous e) (hswap : ∀ x, e (-x) = swap (e x))
    (F : F₂ X × Sphere q → E (m+q)) (hF : Continuous F)
    (hl : ∀ a y, F (swap a,y) = -F (a,y)) (hr : ∀ a y, F (a,-y) = -F (a,y)) :
    ∃ z, F z = 0 :=
  TopComb.hopf_conf₂ hbits e he hswap F hF hl hr

end Trapezoid
