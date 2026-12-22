module

public import TopComb.GroupTheory.ExteriorTrace
public import TauCeti.RepresentationTheory.Character.Charpoly
public import TauCeti.RepresentationTheory.RepresentationRing.Injective
public import TauCeti.RepresentationTheory.RepresentationRing.Restriction

/-!
# The signed exterior polynomial of a representation

We work over any field. Its evaluation at one is the alternating sum of
exterior powers. A character evaluated at an element of the monoid takes
the polynomial to the reverse characteristic polynomial at that element.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory Limits Module
open scoped Polynomial

namespace TopComb.ExteriorCharacters

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Signed generating polynomial, truncated after degree `n`. -/
def signed (n : ℕ) (a : ℕ → A) : A[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.C ((-1) ^ i * a i) * Polynomial.X ^ i

theorem signed_map (f : A →+* B) (n : ℕ) (a : ℕ → A) :
    (signed n a).map f = signed n (fun i => f (a i)) := by
  simp only [signed, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    map_mul, map_pow, map_neg, map_one]

theorem signed_one (n : ℕ) (a : ℕ → A) :
    (signed n a).eval 1 = ∑ i ∈ Finset.range (n + 1), (-1) ^ i * a i := by
  simp [signed, Polynomial.eval_finsetSum]

variable {k G : Type*} [Field k] [Monoid G]

/-- Exterior power as a finite-dimensional representation. -/
def power (V : FDRep k G) (i : ℕ) : FDRep k G :=
  FDRep.of (Representation.exteriorPower V.ρ i)

/-- Evaluation of the character homomorphism at a single element. -/
def atElement (k : Type*) [Field k] (g : G) : repRing k G →+* k :=
  (Pi.evalRingHom (fun _ : G => k) g).comp (repRingCharacter k G)

@[simp] theorem atElement_of (g : G) (V : FDRep k G) :
    atElement k g (SplitK0.of V) = V.character g :=
  congrFun (repRingCharacter_of V) g

/-- The polynomial `∑ᵢ (−1)ⁱ [Λⁱ V] tⁱ` in the representation ring. -/
def poly (V : FDRep k G) : (repRing k G)[X] :=
  signed (finrank k V.V) fun i => SplitK0.of (power V i)

/-- The class traditionally denoted by `λ_{−1}(V)`. -/
def lambda (V : FDRep k G) : repRing k G := (poly V).eval 1

theorem lambda_eq (V : FDRep k G) :
    lambda V = ∑ i ∈ Finset.range (finrank k V.V + 1), (-1)^i * SplitK0.of (power V i) :=
  signed_one _ _

theorem character_power (V : FDRep k G) (g : G) (i : ℕ) :
    (-1)^i * (power V i).character g = (V.ρ g).charpoly.reverse.coeff i := by
  change (-1)^i * LinearMap.trace k _ ((Representation.exteriorPower V.ρ i) g) = _
  rw [Representation.exteriorPower_apply, coeff_reverse]

/-- Coefficientwise evaluation by a character. -/
theorem character_poly (V : FDRep k G) (g : G) :
    (poly V).map (atElement k g) = (V.ρ g).charpoly.reverse := by
  have h : (V.ρ g).charpoly.reverse.natDegree < finrank k V.V + 1 :=
    Nat.lt_succ_of_le ((Polynomial.reverse_natDegree_le _).trans
      (LinearMap.charpoly_natDegree _).le)
  rw [poly, signed_map]
  unfold signed
  simp only [atElement_of, character_power]
  exact (Polynomial.as_sum_range_C_mul_X_pow' _ h).symm

/-- The determinant formula for the character of the alternating sum. -/
theorem character_lambda (V : FDRep k G) (g : G) :
    repRingCharacter k G (lambda V) g = LinearMap.det (1 - V.ρ g) := by
  change atElement k g ((poly V).eval 1) = _
  rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, map_one,
    character_poly, eval_reverse, one_smul]

theorem character_lambda_ne_zero (V : FDRep k G) (g : G) :
    repRingCharacter k G (lambda V) g ≠ 0 ↔ ∀ v : V.V, V.ρ g v = v → v = 0 := by
  rw [character_lambda, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff,
    LinearMap.ker_eq_bot']
  simp only [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm (a := V.ρ g _)]

/-- Equality of characters in characteristic zero determines all characteristic polynomials. -/
theorem reverse_eq_of_character [CharZero k] {V W : FDRep k G} (h : V.character = W.character)
    (g : G) : (V.ρ g).charpoly.reverse = (W.ρ g).charpoly.reverse := by
  have hd := congrFun h 1
  rw [FDRep.char_one, FDRep.char_one] at hd
  exact congrArg _ (Representation.charpoly_eq_of_character_pow_eq
    (ρ := V.ρ) (σ := W.ρ) (g := g) (h := g) (Nat.cast_injective (R := k) hd)
      (fun j _ _ => congrFun h (g ^ j)))

theorem reverse_add [CharZero k] {U V W : FDRep k G} (h : U.character = V.character + W.character)
    (g : G) :
    (U.ρ g).charpoly.reverse = (V.ρ g).charpoly.reverse * (W.ρ g).charpoly.reverse := by
  have hc : U.character = (FDRep.of (Representation.prod V.ρ W.ρ)).character := by
    ext x
    rw [h, Pi.add_apply]
    exact (Representation.char_prod V.ρ W.ρ x).symm
  rw [reverse_eq_of_character hc]
  change ((V.ρ g).prodMap (W.ρ g)).charpoly.reverse = _
  rw [LinearMap.charpoly_prodMap, Polynomial.reverse_mul]
  rw [(LinearMap.charpoly_monic _).leadingCoeff, (LinearMap.charpoly_monic _).leadingCoeff]
  simp

/-- Multiplicativity after character evaluation, for arbitrary monoids. -/
theorem character_poly_biprod [CharZero k] (V W : FDRep k G) (g : G) :
    (poly (V ⊞ W)).map (atElement k g) =
      (poly V).map (atElement k g) * (poly W).map (atElement k g) := by
  simp only [character_poly]
  exact reverse_add (FDRep.char_biprod V W) g

end TopComb.ExteriorCharacters
