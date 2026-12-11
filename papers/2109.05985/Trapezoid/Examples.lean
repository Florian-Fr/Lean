module

public import Trapezoid.Main

@[expose] public section

/-! # The numerical instances of the two dimension bounds -/

namespace Trapezoid
open TauCeti

/-- Corollary 2 in source dimension 2. -/
theorem cor2_two (f : E 2 → E 5) (hf : Continuous f) (hi : Function.Injective f) :
    InscribesTrapezoid f ∨ ThreeCollinear f :=
  thm1 (by decide) (by rw [radonHurwitz_two]) f hf hi

/-- Corollary 2 in source dimension 4. -/
theorem cor2_four (f : E 4 → E 11) (hf : Continuous f) (hi : Function.Injective f) :
    InscribesTrapezoid f ∨ ThreeCollinear f :=
  thm1 (by decide) (by rw [radonHurwitz_four]) f hf hi

/-- Corollary 2 in source dimension 8. -/
theorem cor2_eight (f : E 8 → E 23) (hf : Continuous f) (hi : Function.Injective f) :
    InscribesTrapezoid f ∨ ThreeCollinear f :=
  thm1 (by decide) (by rw [radonHurwitz_eight]) f hf hi

/-- Corollary 2 in all three numerical dimensions. -/
theorem cor2 :
    (∀ f : E 2 → E 5, Continuous f → Function.Injective f →
      InscribesTrapezoid f ∨ ThreeCollinear f) ∧
    (∀ f : E 4 → E 11, Continuous f → Function.Injective f →
      InscribesTrapezoid f ∨ ThreeCollinear f) ∧
    (∀ f : E 8 → E 23, Continuous f → Function.Injective f →
      InscribesTrapezoid f ∨ ThreeCollinear f) :=
  ⟨cor2_two,cor2_four,cor2_eight⟩

/-- Corollary 4. In dimension 16, the least power of two above the
Hurwitz–Radon number 9 is 16, giving target dimension 47. -/
theorem cor4 (f : E 16 → E 47) (hf : Continuous f) (hi : Function.Injective f) :
    InscribesTrapezoid f ∨ ThreeCollinear f :=
  thm3 (by decide) (by rw [radonHurwitz_sixteen]; decide) f hf hi

end Trapezoid
