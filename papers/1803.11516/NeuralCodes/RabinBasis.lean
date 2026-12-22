module

public import NeuralCodes.RabinMaps

/-!
# The gluing words as a basis after abelianization

In an abelian group the conjugations disappear and the commutators are trivial.
The two families of relations then determine the two sides separately. Each side
recovers its extra letters directly and its original letters by removing a common
factor.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {A G : Type} [CommGroup G]

private theorem remove_conjugation (x y : G) : x⁻¹ * y * x = y := by
  rw [mul_comm _ y, mul_assoc, inv_mul_cancel, mul_one]

private def weight (v : L A → G) (b : Bool) : B A → G
  | none => v (b, none)
  | some none => v (b, some none)
  | some (some i) => v (b, some (some i)) * v (b, some none)

private theorem evaluate (d : L A → ℕ) (w : FreeGroup A) (v : L A → G)
    (b : Bool) (a : B A) :
    FreeGroup.lift v (joinRel d w (b, a)) =
      if b then (weight v b a)⁻¹ else weight v b a := by
  rw [joinRel, map_mul, map_inv, map_glue, map_glue, glue, glue,
    remove_conjugation, remove_conjugation]
  cases b <;> rcases a with _ | (_ | i) <;>
    simp [turn, body, weight, side]

/-- Recover the generator values from prescribed values of the gluing words. -/
def recover (u : L A → G) (l : L A) : G :=
  let y := fun a => if l.1 then (u (l.1, a))⁻¹ else u (l.1, a)
  match l.2 with
  | none => y none
  | some none => y (some none)
  | some (some i) => y (some (some i)) * (y (some none))⁻¹

/-- Extension along the gluing words and its explicit inverse for an abelian target. -/
def basisEquiv (d : L A → ℕ) (w : FreeGroup A) : (L A → G) ≃ (L A → G) where
  toFun v l := FreeGroup.lift v (joinRel d w l)
  invFun := recover
  left_inv v := by
    funext l
    rcases l with ⟨(_ | _), (_ | (_ | i))⟩ <;> simp [recover, evaluate, weight]
  right_inv u := by
    funext l
    rcases l with ⟨(_ | _), (_ | (_ | i))⟩ <;> simp [evaluate, weight, recover]

/-- Every assignment of values to the gluing words in an abelian group extends to
a unique assignment to the presentation generators. -/
theorem basis (d : L A → ℕ) (w : FreeGroup A) :
    Function.Bijective (fun v : L A → G => fun l : L A => FreeGroup.lift v (joinRel d w l)) :=
  (basisEquiv (G := G) d w).bijective

end NeuralCodes.Rabin
