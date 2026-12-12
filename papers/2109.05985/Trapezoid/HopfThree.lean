module

public import Trapezoid.Hopf

@[expose] public section

/-! # The three-factor Hopf zero theorem

From the library's `TopComb.hopf3` (`lib/TopComb/Index/Products/Hopf.lean`). -/

noncomputable section
namespace Trapezoid

open TopComb (DisjointBits)
open TopComb.Examples

/-- **Three-factor Hopf lemma.** If the dimensions have pairwise disjoint binary
supports, a continuous map to Euclidean space of the sum of their dimensions that
is odd in each sphere argument has a zero. This includes zero-dimensional spheres. -/
theorem hopf3 {m p q : ℕ} (hmp : DisjointBits m p) (hmq : DisjointBits m q)
    (hpq : DisjointBits p q) (F : Sphere m × Sphere p × Sphere q → E (m+p+q)) (hF : Continuous F)
    (h₁ : ∀ x y z, F (-x,y,z) = -F (x,y,z)) (h₂ : ∀ x y z, F (x,-y,z) = -F (x,y,z))
    (h₃ : ∀ x y z, F (x,y,-z) = -F (x,y,z)) : ∃ w, F w = 0 :=
  TopComb.hopf3 hmp hmq hpq F hF h₁ h₂ h₃

end Trapezoid
