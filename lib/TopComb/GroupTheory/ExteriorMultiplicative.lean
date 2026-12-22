module

public import TopComb.GroupTheory.ExteriorContinuous

/-!
# Exterior sums on a direct sum

The signed exterior polynomial is multiplicative on direct sums. Character
detection gives equality in the ring of continuous representations of a
compact group, and also in the ordinary representation ring of a finite
group over any characteristic-zero field.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory Limits Module
open scoped Polynomial

namespace TopComb.ExteriorCharacters

section Algebraic

variable {k G H : Type*} [Field k] [Monoid G] [Monoid H]

/-- Exterior powers commute with restriction. -/
theorem restrict_power (φ : H →* G) (V : FDRep k G) (i : ℕ) :
    repRingRes k φ (SplitK0.of (power V i)) =
      SplitK0.of (power ((Action.res (FGModuleCat k) φ).obj V) i) := by
  rw [repRingRes_of]
  apply SplitK0.of_congr
  refine LinearEquiv.toFDRepIso (LinearEquiv.refl k _) ?_
  intro g v
  change (Representation.exteriorPower V.ρ i (φ g)) v =
    (Representation.exteriorPower (FDRep.ρ ((Action.res (FGModuleCat k) φ).obj V)) i g) v
  rw [Representation.exteriorPower_apply, Representation.exteriorPower_apply]
  rfl

/-- The signed exterior polynomial is natural under restriction. -/
theorem restrict_poly (φ : H →* G) (V : FDRep k G) :
    (poly V).map (repRingRes k φ) = poly ((Action.res (FGModuleCat k) φ).obj V) := by
  simp only [poly, signed_map, restrict_power]
  rfl

theorem restrict_lambda (φ : H →* G) (V : FDRep k G) :
    repRingRes k φ (lambda V) = lambda ((Action.res (FGModuleCat k) φ).obj V) := by
  rw [lambda, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, map_one,
    restrict_poly, lambda]

end Algebraic

section Finite

variable {k G : Type*} [Field k] [CharZero k] [Group G] [Finite G]

theorem poly_biprod (V W : FDRep k G) : poly (V ⊞ W) = poly V * poly W := by
  ext i
  apply repRingCharacter_injective
  ext g
  change atElement k g _ = atElement k g _
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_mul, character_poly_biprod]

/-- Multiplicativity in the ordinary representation ring for a finite group. -/
theorem lambda_biprod (V W : FDRep k G) : lambda (V ⊞ W) = lambda V * lambda W := by
  rw [lambda, poly_biprod, Polynomial.eval_mul, lambda, lambda]

end Finite

section Compact

variable {k G : Type*} [RCLike k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- Evaluation of the character at an element of the group, as a ring homomorphism. -/
def evalAt (k : Type*) [RCLike k] (g : G) : contRepRing k G →+* k :=
  (atElement k g).comp (contRepRingToRepRing k G)

omit [CompactSpace G] [IsTopologicalGroup G] in
theorem evalAt_contPoly (V : ContFDRep k G) (g : G) :
    (contPoly V).map (evalAt k g) = (V.obj.ρ g).charpoly.reverse := by
  rw [evalAt, ← Polynomial.map_map, forget_contPoly, character_poly]

theorem poly_ext {p q : (contRepRing k G)[X]}
    (h : ∀ g : G, p.map (evalAt k g) = q.map (evalAt k g)) : p = q := by
  ext i
  apply character_injective
  ext g
  change evalAt k g (p.coeff i) = evalAt k g (q.coeff i)
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, h]

theorem contPoly_congr {V W : ContFDRep k G} (e : V ≅ W) : contPoly V = contPoly W := by
  apply poly_ext
  intro g
  rw [evalAt_contPoly, evalAt_contPoly]
  apply reverse_eq_of_character
  rw [← character_of, ← character_of, SplitK0.of_congr e]

/-- Multiplicativity of the signed exterior polynomial. -/
theorem contPoly_biprod (V W : ContFDRep k G) :
    contPoly (V ⊞ W) = contPoly V * contPoly W := by
  apply poly_ext
  intro g
  rw [Polynomial.map_mul, evalAt_contPoly, evalAt_contPoly, evalAt_contPoly]
  exact reverse_add (character_biprod V W) g

/-- Tom Dieck II (5.5) in the continuous representation ring. -/
theorem contLambda_biprod (V W : ContFDRep k G) :
    contLambda (V ⊞ W) = contLambda V * contLambda W := by
  rw [contLambda, contPoly_biprod, Polynomial.eval_mul, contLambda, contLambda]

/-- Every coefficient, including those above the dimension. -/
theorem contPoly_coeff (V : ContFDRep k G) (i : ℕ) :
    (contPoly V).coeff i = (-1)^i * SplitK0.of (contPower V i) := by
  apply character_injective
  ext g
  change evalAt k g ((contPoly V).coeff i) = _
  rw [← Polynomial.coeff_map, evalAt_contPoly, map_mul, map_pow, map_neg, map_one, character_of]
  exact (character_power V.obj g i).symm

end Compact

end TopComb.ExteriorCharacters
