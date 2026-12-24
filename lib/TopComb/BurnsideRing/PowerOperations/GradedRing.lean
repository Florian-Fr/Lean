module

public import TopComb.BurnsideRing.PowerOperations.Faithful
public import Mathlib.Algebra.DirectSum.Ring

/-!
# The graded ring `⨁ A(S_r)` of operations on Burnside rings

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (2.21), pp. 246–247, for finite groups.
Let `A = ⨁_{r ≥ 0} A(S_r)`, `S_r` the symmetric group of `{0, …, r - 1}`.

* `A` is a commutative graded ring with the product `a ∘ b` (`juxtapose`), instance
  `DirectSum.GCommRing`; the unit is `1 ∈ A(S_0)`.
* `symmetricOperation b : A →+* A(G)`, `a ↦ a · b`, for `b ∈ A(G)`; it is a ring homomorphism:
  `(a₁ ∘ a₂) · b = (a₁ · b)(a₂ · b)`.
* `plethysmHom c : A →+* A`, `a ↦ a * c`, for `c ∈ A(S_t)`; it is a ring homomorphism:
  `(a + b) * c = a * c + b * c`, `(a ∘ b) * c = (a * c) ∘ (b * c)`. Moreover
  `(a * b) * c = a * (b * c)` (`plethysmHom_plethysmHom`) and `(a * b) · x = a · (b · x)`
  (`symmetricOperation_plethysmHom`).
* The element `1 ∈ A(S_1)` is the unit for `*` (`plethysmHom_one`, `plethysm_one_left`). For
  `1 ∈ A(S_0)` the element `a * 1` lies in `A(S_0)` for every `a` (`plethysmHom_one_zero_mem`).
-/

@[expose] public section

noncomputable section

open MulAction Equiv DirectSum

namespace TopComb

/-! ### The free orbit gives the powers -/

/-- `(S_r × X^r)/S_r ≅ X^r`. -/
def powerQuotientRegularEquiv {G : Type*} [Group G] (r : ℕ) (X : Type*) [MulAction G X] :
    GSetEquiv G (PowerQuotient (MonoidHom.id (Perm (Fin r))) (Perm (Fin r)) X) (Fin r → X) :=
  GSetEquiv.ofSameFibres (fun p : Perm (Fin r) × (Fin r → X) => PowerQuotient.mk p.1 p.2)
    (fun p => p.2 ∘ p.1)
    (fun y => by
      obtain ⟨m, z, rfl⟩ := PowerQuotient.mk_surjective y
      exact ⟨(m, z), rfl⟩)
    (fun z => ⟨(1, z), rfl⟩)
    (fun g p => ⟨(p.1, g • p.2), rfl, rfl⟩)
    (fun p q => by
      refine PowerQuotient.mk_eq_mk.trans ⟨?_, fun h => ?_⟩
      · rintro ⟨k, h1, h2⟩
        funext i
        have := h2 (p.1 i)
        dsimp only [Function.comp_apply]
        rw [← this, h1]
        rfl
      · refine ⟨q.1 * p.1⁻¹, by simp, fun i => ?_⟩
        have := congrFun h (p.1.symm i)
        dsimp only [Function.comp_apply] at this
        rw [Equiv.apply_symm_apply] at this
        exact this.symm)

namespace BurnsideRing

section Values

variable {G : Type*} [Group G] [Finite G]

/-- `[X^r] = [X]^r`, for the diagonal action. -/
theorem classOf_fin_fun (r : ℕ) (X : Type*) [MulAction G X] [Finite X] :
    (classOf (Fin r → X) : BurnsideRing G) = classOf X ^ r := by
  refine ext_mark fun H => ?_
  rw [map_pow, mark_classOf, mark_classOf, ← Nat.cast_pow]
  have e : fixedPointsSet H (Fin r → X) ≃ (Fin r → fixedPointsSet H X) :=
    { toFun := fun z i => ⟨z.1 i, fun g hg => congrFun (z.2 g hg) i⟩
      invFun := fun z => ⟨fun i => (z i).1, fun g hg => funext fun i => (z i).2 g hg⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- The free orbit `[S_r] ∈ A(S_r)` gives the `r`-th power: `[S_r] · b = b^r`. -/
theorem symmetricAction_classOf_perm (r : ℕ) (b : BurnsideRing G) :
    symmetricAction b (classOf (Perm (Fin r)) : BurnsideRing (Perm (Fin r))) = b ^ r := by
  refine congrFun ((isPolynomialMap_symmetricAction _).ext (isPolynomialMap_id.pow r)
    fun d => ?_) b
  rw [symmetricAction_classOf, ← classOf_fin_fun]
  exact classOf_congr (powerQuotientRegularEquiv r _)

/-- `1 · b = 1` for `1 ∈ A(S_0)`. -/
theorem symmetricAction_one_zero (b : BurnsideRing G) :
    symmetricAction b (1 : BurnsideRing (Perm (Fin 0))) = 1 := by
  rw [← classOf_unique (Perm (Fin 0)), symmetricAction_classOf_perm, pow_zero]

/-- `1 · b = b` for `1 ∈ A(S_1)`. -/
theorem symmetricAction_one_one (b : BurnsideRing G) :
    symmetricAction b (1 : BurnsideRing (Perm (Fin 1))) = b := by
  rw [← classOf_unique (Perm (Fin 1)), symmetricAction_classOf_perm, pow_one]

end Values

/-! ### The graded ring -/

/-- The groups `A(S_r)`, `r ≥ 0`, as a family indexed by `ℕ`. -/
abbrev SymmetricFamily (r : ℕ) : Type := BurnsideRing (Perm (Fin r))

/-- Elements of `A(S_n)` and `A(S_m)`, `n = m`, with the same operations agree. -/
theorem gradedMonoid_ext {n m : ℕ} (hnm : n = m) {a : BurnsideRing (Perm (Fin n))}
    {a' : BurnsideRing (Perm (Fin m))}
    (h : ∀ (G : Type) [Group G] [Finite G] (b : BurnsideRing G),
      symmetricAction b a = symmetricAction b a') :
    GradedMonoid.mk (A := SymmetricFamily) n a = GradedMonoid.mk m a' := by
  subst hnm
  rw [ext_symmetricAction h]

instance : GradedMonoid.GOne SymmetricFamily where
  one := (1 : BurnsideRing (Perm (Fin 0)))

instance : GradedMonoid.GMul SymmetricFamily where
  mul a b := juxtapose a b

/-- **`⨁ A(S_r)` is a commutative graded ring** with the product `a ∘ b` (tom Dieck IV (2.21)). -/
instance symmetricGCommRing : DirectSum.GCommRing SymmetricFamily where
  mul_zero a := map_zero (juxtapose a)
  zero_mul {i j} b := by
    change juxtapose (0 : BurnsideRing (Perm (Fin i))) b = 0
    rw [map_zero, AddMonoidHom.zero_apply]
  mul_add a b c := map_add (juxtapose a) b c
  add_mul a b c := by
    change juxtapose (a + b) c = juxtapose a c + juxtapose b c
    rw [map_add, AddMonoidHom.add_apply]
  one_mul a := gradedMonoid_ext (zero_add _) fun G _ _ b =>
    (symmetricAction_juxtapose 1 a.2 b).trans
      ((congrArg (· * symmetricAction b a.2) (symmetricAction_one_zero b)).trans (one_mul _))
  mul_one a := gradedMonoid_ext (add_zero _) fun G _ _ b =>
    (symmetricAction_juxtapose a.2 1 b).trans
      ((congrArg (symmetricAction b a.2 * ·) (symmetricAction_one_zero b)).trans (mul_one _))
  mul_assoc a b c := gradedMonoid_ext (add_assoc _ _ _) fun G _ _ x =>
    (symmetricAction_juxtapose (juxtapose a.2 b.2) c.2 x).trans
      (((congrArg (· * symmetricAction x c.2) (symmetricAction_juxtapose a.2 b.2 x)).trans
        (mul_assoc _ _ _)).trans
          ((congrArg (symmetricAction x a.2 * ·) (symmetricAction_juxtapose b.2 c.2 x)).symm.trans
            (symmetricAction_juxtapose a.2 (juxtapose b.2 c.2) x).symm))
  mul_comm a b := gradedMonoid_ext (add_comm _ _) fun G _ _ x =>
    (symmetricAction_juxtapose a.2 b.2 x).trans
      ((mul_comm _ _).trans (symmetricAction_juxtapose b.2 a.2 x).symm)
  natCast n := (n : BurnsideRing (Perm (Fin 0)))
  natCast_zero := Nat.cast_zero
  natCast_succ n := Nat.cast_succ n
  intCast n := (n : BurnsideRing (Perm (Fin 0)))
  intCast_ofNat n := Int.cast_natCast n
  intCast_negSucc_ofNat n := Int.cast_negSucc n

/-- The graded ring `A = ⨁_{r ≥ 0} A(S_r)` of tom Dieck IV (2.21). -/
abbrev SymmetricBurnsideRing : Type := ⨁ r : ℕ, SymmetricFamily r

namespace SymmetricBurnsideRing

/-- The inclusion `A(S_r) → A`. -/
abbrev of (r : ℕ) : BurnsideRing (Perm (Fin r)) →+ SymmetricBurnsideRing :=
  DirectSum.of SymmetricFamily r

/-- The product of homogeneous elements is `∘`. -/
theorem of_mul_of {r t : ℕ} (a : BurnsideRing (Perm (Fin r))) (b : BurnsideRing (Perm (Fin t))) :
    of r a * of t b = of (r + t) (juxtapose a b) :=
  DirectSum.of_mul_of (A := SymmetricFamily) a b

/-- The unit of `A` is `1 ∈ A(S_0)`. -/
theorem one_eq : (1 : SymmetricBurnsideRing) = of 0 1 := rfl

/-- Elements of `A(S_n)` and `A(S_m)`, `n = m`, with the same operations have the same image in
`A`. -/
lemma of_eq_of {n m : ℕ} (hnm : n = m) {a : BurnsideRing (Perm (Fin n))}
    {a' : BurnsideRing (Perm (Fin m))}
    (h : ∀ (G : Type) [Group G] [Finite G] (b : BurnsideRing G),
      symmetricAction b a = symmetricAction b a') : of n a = of m a' :=
  DirectSum.of_eq_of_gradedMonoid_eq (gradedMonoid_ext hnm h)

section Operation

variable {G : Type*} [Group G] [Finite G]

/-- The operation `a ↦ a · b` of `A = ⨁ A(S_r)` on an element `b ∈ A(G)`, a ring homomorphism. -/
def symmetricOperation (b : BurnsideRing G) : SymmetricBurnsideRing →+* BurnsideRing G :=
  DirectSum.toSemiring (fun _ => symmetricAction b) (symmetricAction_one_zero b)
    fun a a' => symmetricAction_juxtapose a a' b

/-- On `A(S_r)` the operation `a ↦ a · b` is the one defined by `(M × X^r)/S_r`. -/
@[simp]
theorem symmetricOperation_of (b : BurnsideRing G) (r : ℕ) (a : BurnsideRing (Perm (Fin r))) :
    symmetricOperation b (of r a) = symmetricAction b a :=
  DirectSum.toSemiring_of _ _ _ _ _

end Operation

variable {t s : ℕ}

/-- The map `a ↦ a * c` of `A = ⨁ A(S_r)`, `c ∈ A(S_t)`, a ring homomorphism. -/
def plethysmHom (c : BurnsideRing (Perm (Fin t))) :
    SymmetricBurnsideRing →+* SymmetricBurnsideRing :=
  DirectSum.toSemiring (fun r => (of (r * t)).comp (plethysm c))
    (of_eq_of (zero_mul t) fun G _ _ b => by
      rw [symmetricAction_plethysm]
      exact (symmetricAction_one_zero _).trans (symmetricAction_one_zero b).symm)
    fun {i j} a a' => by
      refine Eq.trans ?_ (of_mul_of (plethysm c a) (plethysm c a')).symm
      refine of_eq_of (add_mul i j t) fun G _ _ b => ?_
      rw [symmetricAction_plethysm, symmetricAction_juxtapose, symmetricAction_plethysm,
        symmetricAction_plethysm]
      exact symmetricAction_juxtapose a a' _

/-- On `A(S_r)` the map `a ↦ a * c` is the one defined by `S_{rt} ×_{S_t ≀ S_r} (X × Y^r)`. -/
@[simp]
theorem plethysmHom_of (c : BurnsideRing (Perm (Fin t))) (r : ℕ)
    (a : BurnsideRing (Perm (Fin r))) :
    plethysmHom c (of r a) = of (r * t) (plethysm c a) :=
  DirectSum.toSemiring_of _ _ _ _ _

/-- `(a * b) · x = a · (b · x)`. -/
theorem symmetricOperation_plethysmHom {G : Type*} [Group G] [Finite G] (x : BurnsideRing G)
    (b : BurnsideRing (Perm (Fin s))) (a : SymmetricBurnsideRing) :
    symmetricOperation x (plethysmHom b a) = symmetricOperation (symmetricAction x b) a := by
  refine congrFun (congrArg DFunLike.coe (DirectSum.ringHom_ext
    (f := (symmetricOperation x).comp (plethysmHom b)) (g := symmetricOperation _)
    fun r a => ?_)) a
  rw [RingHom.comp_apply]
  refine (congrArg _ (plethysmHom_of b r a)).trans ((symmetricOperation_of _ _ _).trans
    ((symmetricAction_plethysm a b x).trans (symmetricOperation_of _ _ _).symm))

/-- `(a * b) * c = a * (b * c)`. -/
theorem plethysmHom_plethysmHom (c : BurnsideRing (Perm (Fin t)))
    (b : BurnsideRing (Perm (Fin s))) (a : SymmetricBurnsideRing) :
    plethysmHom c (plethysmHom b a) = plethysmHom (plethysm c b) a := by
  refine congrFun (congrArg DFunLike.coe (DirectSum.ringHom_ext
    (f := (plethysmHom c).comp (plethysmHom b)) (g := plethysmHom _) fun r a => ?_)) a
  rw [RingHom.comp_apply]
  refine (congrArg _ (plethysmHom_of b r a)).trans ((plethysmHom_of _ _ _).trans
    (Eq.trans ?_ (plethysmHom_of _ _ _).symm))
  refine of_eq_of (mul_assoc r s t) fun G _ _ x => ?_
  rw [symmetricAction_plethysm, symmetricAction_plethysm, symmetricAction_plethysm,
    symmetricAction_plethysm]

/-- `a * 1 = a` for `1 ∈ A(S_1)`. -/
theorem plethysmHom_one (a : SymmetricBurnsideRing) :
    plethysmHom (1 : BurnsideRing (Perm (Fin 1))) a = a := by
  refine congrFun (congrArg DFunLike.coe (DirectSum.ringHom_ext
    (f := plethysmHom (1 : BurnsideRing (Perm (Fin 1)))) (g := RingHom.id _) fun r a => ?_)) a
  refine (plethysmHom_of _ _ _).trans (of_eq_of (mul_one r) fun G _ _ x => ?_)
  rw [symmetricAction_plethysm, symmetricAction_one_one]

/-- `1 * c = c` for `1 ∈ A(S_1)`. -/
theorem plethysm_one_left (c : BurnsideRing (Perm (Fin t))) :
    of (1 * t) (plethysm c (1 : BurnsideRing (Perm (Fin 1)))) = of t c :=
  of_eq_of (one_mul t) fun G _ _ x => by
    rw [symmetricAction_plethysm, symmetricAction_one_one]

/-- For `1 ∈ A(S_0)` the element `a * 1` lies in `A(S_0)`, for every `a`. -/
theorem plethysmHom_one_zero_mem (a : SymmetricBurnsideRing) :
    plethysmHom (1 : BurnsideRing (Perm (Fin 0))) a ∈ (of 0).range := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of r a =>
    have h : ∀ (m : ℕ) (_ : m = 0) (x : BurnsideRing (Perm (Fin m))), of m x ∈ (of 0).range := by
      rintro _ rfl x
      exact ⟨x, rfl⟩
    rw [plethysmHom_of (1 : BurnsideRing (Perm (Fin 0))) r a]
    exact h _ (mul_zero r) _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- With `1 ∈ A(S_0)`, `a * 1` differs from `a` for `a = 1 ∈ A(S_1)`. -/
theorem plethysmHom_one_zero_ne :
    plethysmHom (1 : BurnsideRing (Perm (Fin 0))) (of 1 1) ≠ of 1 1 := by
  intro h
  obtain ⟨b, hb⟩ := plethysmHom_one_zero_mem (of 1 1)
  rw [h] at hb
  have h1 := congrArg (fun x : SymmetricBurnsideRing => x 1) hb
  simp only [of, DirectSum.of_eq_same] at h1
  rw [DirectSum.of_eq_of_ne _ _ _ (by decide)] at h1
  have := congrArg (mark ⊥) h1
  rw [map_zero, map_one] at this
  exact zero_ne_one this

end SymmetricBurnsideRing

end BurnsideRing

end TopComb
