module

public import TopComb.BurnsideRing.PowerOperations.GradedRing

/-!
# The `Π`-symmetric powers of `G`-sets

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (2.20), p. 246, for finite groups. For a
subgroup `Π` of the symmetric group `S_r` and a `G`-set `X` let `X^r/Π` be the orbit set of the
permutation action of `Π` on `X^r`, with the diagonal action of `G`.

* `PermutationPower Π X = X^r/Π`, and `(S_r/Π × X^r)/S_r ≅ X^r/Π` (`permutationPowerEquiv`).
* `BurnsideRing.permutationPower Π : A(G) → A(G)`, `[X] ↦ [X^r/Π]` (`permutationPower_classOf`), the
  action of `[S_r/Π] ∈ A(S_r)`. It is polynomial, and the only polynomial map with these values on
  `G`-sets (`permutationPower_unique`). It is in general not additive
  (`permutationPower_not_additive`).
-/

@[expose] public section

noncomputable section

open MulAction Equiv

namespace TopComb

section Sets

variable {r : ℕ} (Q : Subgroup (Perm (Fin r))) (X : Type*)

/-- The orbit relation of the permutation action of `Q ≤ S_r` on `X^r`. -/
def permutationPowerSetoid : Setoid (Fin r → X) where
  r z z' := ∃ k ∈ Q, ∀ i, z' (k i) = z i
  iseqv :=
    { refl := fun _ => ⟨1, Q.one_mem, fun _ => rfl⟩
      symm := fun {z z'} ⟨k, hk, h⟩ => ⟨k⁻¹, Q.inv_mem hk, fun i => by
        rw [← h (k⁻¹ i)]
        exact congrArg z' (k.apply_symm_apply i)⟩
      trans := fun ⟨k, hk, h⟩ ⟨l, hl, h'⟩ => ⟨l * k, Q.mul_mem hl hk, fun i =>
        (h' (k i)).trans (h i)⟩ }

/-- The `Q`-symmetric power `X^r/Q`, for a subgroup `Q` of `S_r`. -/
def PermutationPower : Type _ := Quotient (permutationPowerSetoid Q X)

namespace PermutationPower

variable {Q X}

/-- The orbit of `z ∈ X^r`. -/
def mk (z : Fin r → X) : PermutationPower Q X := Quotient.mk (permutationPowerSetoid Q X) z

/-- Every element of `X^r/Q` is the orbit of some `z ∈ X^r`. -/
lemma mk_surjective : Function.Surjective (mk : (Fin r → X) → PermutationPower Q X) :=
  Quotient.mk_surjective

/-- Two points of `X^r` have the same orbit if and only if a permutation in `Q` carries one to the
other. -/
lemma mk_eq_mk {z z' : Fin r → X} : (mk z : PermutationPower Q X) = mk z' ↔
    ∃ k ∈ Q, ∀ i, z' (k i) = z i :=
  Quotient.eq (r := permutationPowerSetoid Q X)

instance [Finite X] : Finite (PermutationPower Q X) :=
  inferInstanceAs (Finite (Quotient (permutationPowerSetoid Q X)))

variable {G : Type*} [Group G] [MulAction G X]

/-- `G` acts diagonally on `X^r/Q`. -/
instance : MulAction G (PermutationPower Q X) where
  smul g := Quotient.map (fun z => g • z) fun _ _ ⟨k, hk, h⟩ =>
    ⟨k, hk, fun i => congrArg (g • ·) (h i)⟩
  one_smul y := by
    obtain ⟨z, rfl⟩ := mk_surjective y
    exact congrArg mk (one_smul G z)
  mul_smul g h y := by
    obtain ⟨z, rfl⟩ := mk_surjective y
    exact congrArg mk (mul_smul g h z)

/-- `G` acts on orbits through representatives. -/
lemma smul_mk (g : G) (z : Fin r → X) : g • (mk z : PermutationPower Q X) = mk (g • z) := rfl

end PermutationPower

/-- `(S_r/Q × X^r)/S_r ≅ X^r/Q`. -/
def permutationPowerEquiv {G : Type*} [Group G] [MulAction G X] :
    GSetEquiv G (PowerQuotient (MonoidHom.id (Perm (Fin r))) (Perm (Fin r) ⧸ Q) X)
      (PermutationPower Q X) :=
  GSetEquiv.ofSameFibres
    (fun z : Fin r → X => PowerQuotient.mk ((1 : Perm (Fin r)) : Perm (Fin r) ⧸ Q) z)
    PermutationPower.mk
    (fun y => by
      obtain ⟨m, z, rfl⟩ := PowerQuotient.mk_surjective y
      induction m using QuotientGroup.induction_on with | H σ => ?_
      refine ⟨z ∘ σ, PowerQuotient.mk_eq_mk.2 ⟨σ, ?_, fun _ => rfl⟩⟩
      change (σ : Perm (Fin r) ⧸ Q) = ((σ * 1 : Perm (Fin r)) : Perm (Fin r) ⧸ Q)
      rw [mul_one])
    PermutationPower.mk_surjective (fun g z => ⟨g • z, rfl, rfl⟩)
    (fun z z' => by
      refine PowerQuotient.mk_eq_mk.trans (Iff.trans (exists_congr fun k => ?_)
        PermutationPower.mk_eq_mk.symm)
      refine and_congr ?_ Iff.rfl
      change ((1 : Perm (Fin r)) : Perm (Fin r) ⧸ Q) = ((k * 1 : Perm (Fin r)) : Perm (Fin r) ⧸ Q)
        ↔ k ∈ Q
      rw [QuotientGroup.eq, inv_one, one_mul, mul_one])

end Sets

namespace BurnsideRing

variable {G : Type*} [Group G] [Finite G] {r : ℕ} (Q : Subgroup (Perm (Fin r)))

/-- **The `Q`-symmetric power** `A(G) → A(G)`, `[X] ↦ [X^r/Q]` (tom Dieck IV (2.20)): the action of
the element `[S_r/Q]` of `A(S_r)`. -/
def permutationPower (b : BurnsideRing G) : BurnsideRing G :=
  symmetricAction (r := r) b (classOf (Perm (Fin r) ⧸ Q))

/-- `permutationPower Q [X] = [X^r/Q]`. -/
theorem permutationPower_classOf (X : Type*) [MulAction G X] [Finite X] :
    permutationPower Q (classOf X : BurnsideRing G) = classOf (PermutationPower Q X) := by
  rw [permutationPower, symmetricAction_classOf]
  exact classOf_congr (permutationPowerEquiv Q X)

/-- The `Q`-symmetric power is a polynomial map. -/
theorem isPolynomialMap_permutationPower :
    IsPolynomialMap (permutationPower Q : BurnsideRing G → BurnsideRing G) :=
  isPolynomialMap_symmetricAction _

/-- The `Q`-symmetric power is the only polynomial map with `[X] ↦ [X^r/Q]`. -/
theorem permutationPower_unique {F : BurnsideRing G → BurnsideRing G} (hF : IsPolynomialMap F)
    (h : ∀ a : OrbitType G → ℕ, F (classOf (realization a)) =
      classOf (PermutationPower Q (realization a))) : F = permutationPower Q :=
  hF.ext (isPolynomialMap_permutationPower Q) fun a => by rw [h, permutationPower_classOf]

/-- The symmetric powers are in general not additive: for `r = 2` and the trivial subgroup, the map
is `b ↦ b²`. -/
theorem permutationPower_not_additive :
    permutationPower (⊥ : Subgroup (Perm (Fin 2))) (1 + 1 : BurnsideRing G) ≠
      permutationPower (⊥ : Subgroup (Perm (Fin 2))) (1 : BurnsideRing G) +
        permutationPower (⊥ : Subgroup (Perm (Fin 2))) (1 : BurnsideRing G) := by
  have h : ∀ b : BurnsideRing G, permutationPower (⊥ : Subgroup (Perm (Fin 2))) b = b ^ 2 := by
    intro b
    rw [permutationPower, ← symmetricAction_classOf_perm]
    refine congrArg _ (classOf_congr ⟨QuotientGroup.quotientBot.toEquiv, fun g s => ?_⟩)
    induction s using QuotientGroup.induction_on with | H a => rfl
  rw [h, h]
  intro h'
  have := congrArg (mark ⊥) h'
  simp only [map_pow, map_add, map_one] at this
  norm_num at this

end BurnsideRing

end TopComb
