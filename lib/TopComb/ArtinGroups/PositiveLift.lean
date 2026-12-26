module

public import TopComb.Arrangement.Deligne.ArtinGroup

/-!
# The positive lift of a Coxeter group

Let `(W, S)` be a Coxeter system. By Matsumoto's theorem the product in the Artin group along a
reduced word of an element `w` of `W` does not depend on the word. This defines a map from `W` to
the Artin group which is a section of the homomorphism to `W`. It is not a homomorphism, but it is
multiplicative on the products `u v` with `ℓ (u v) = ℓ u + ℓ v`. The images are also called
*simple braids* or permutation braids.

## Main definitions

* `posLift cs w`: the positive lift of `w`.

## Main results

* `posLift_mul`, `toCoxeterGroup_posLift`;
* `toArtin_gmk_geod`: the minimal galleries from `X` to `Y` give the lift of `X⁻¹ Y`.

## References

* E. Brieskorn, K. Saito, *Artin-Gruppen und Coxeter-Gruppen*, Invent. Math. 17 (1972), 245–271.
-/

@[expose] public section

open TauCeti

namespace TopComb.ArtinGroups

open Gallery

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **The positive lift** of an element `w` of the Coxeter group: the product of the generators of
the Artin group along a reduced word of `w`. -/
noncomputable def posLift (w : W) : ArtinGroup M :=
  Chambers.reducedProd cs (ArtinGroup.gen M) (ArtinGroup.prod_map_gen_braidWord M) w

theorem posLift_wordProd {ω : List B} (hω : cs.IsReduced ω) :
    posLift cs (cs.wordProd ω) = (ω.map (ArtinGroup.gen M)).prod :=
  Chambers.reducedProd_wordProd cs _ _ hω

@[simp] theorem posLift_one : posLift cs 1 = 1 := Chambers.reducedProd_one ..

@[simp] theorem posLift_simple (i : B) : posLift cs (cs.simple i) = ArtinGroup.gen M i :=
  Chambers.reducedProd_simple ..

theorem posLift_mul {u v : W} (h : cs.length (u * v) = cs.length u + cs.length v) :
    posLift cs (u * v) = posLift cs u * posLift cs v := Chambers.reducedProd_mul cs _ _ h

theorem toCoxeterGroup_prod_gen (ω : List B) :
    ArtinGroup.toCoxeterGroup cs (ω.map (ArtinGroup.gen M)).prod = cs.wordProd ω := by
  induction ω with
  | nil => simp
  | cons i ω ih => simp [ih, cs.wordProd_cons]

@[simp] theorem toCoxeterGroup_posLift (w : W) :
    ArtinGroup.toCoxeterGroup cs (posLift cs w) = w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [posLift_wordProd cs hω, toCoxeterGroup_prod_gen]

theorem posLift_injective : Function.Injective (posLift cs) :=
  Function.LeftInverse.injective (toCoxeterGroup_posLift cs)

theorem exponentSum_prod_gen (ω : List B) :
    ArtinGroup.exponentSum M (ω.map (ArtinGroup.gen M)).prod =
      Multiplicative.ofAdd (ω.length : ℤ) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, ArtinGroup.exponentSum_gen, ← ofAdd_add,
      List.length_cons, Nat.cast_succ, add_comm]

/-- The exponent sum of the lift is the length. -/
@[simp] theorem exponentSum_posLift (w : W) :
    ArtinGroup.exponentSum M (posLift cs w) = Multiplicative.ofAdd (cs.length w : ℤ) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [posLift_wordProd cs hω, exponentSum_prod_gen, hω.eq]

/-- The class of the minimal galleries from `X` to `Y` is the lift of `X⁻¹ Y`. -/
theorem toArtin_gmk_geod (X Y : Chambers cs) :
    Chambers.toArtin cs (gmk (geod X Y)) = posLift cs (X.elt⁻¹ * Y.elt) := by
  rw [Chambers.toArtin, Chambers.galEval_gmk, Chambers.eval_geod]
  rfl

end TopComb.ArtinGroups
