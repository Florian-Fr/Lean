module

public import TopComb.BurnsideRing.PowerOperations.PermutationPowers

/-!
# Chapter IV, Section 2: symmetric powers and operations on the Burnside ring (finite groups)

T. tom Dieck, *Transformation Groups*, IV (2.19)–(2.21), pp. 245–247, for a finite group `G`. As in
`Section2.lean`, `A(G)` is the Burnside ring of finite `G`-sets, and finite `G`-sets take the place
of compact `G`-ENRs. `S_r` is the symmetric group of `{0, …, r - 1}`.

* `(M × X^r)/S_r` is `PowerQuotient (MonoidHom.id S_r) M X`, the quotient of `M × X^r` by
  `σ (m, z) = (σ m, z ∘ σ⁻¹)`, with `G` acting on `X^r` diagonally.
* The assignment `X ↦ X^r` is not additive. A map between Burnside rings is called polynomial
  (`BurnsideRing.IsPolynomialMap`) if its composites with all `φ_H` are polynomials in additive maps
  `A(G) → ℤ`. A polynomial map is determined by its values on the classes of `G`-sets, and in this
  sense the maps below are induced by the given assignments.
* `A = ⨁_{r ≥ 0} A(S_r)` is `BurnsideRing.SymmetricBurnsideRing`, with the product `∘`;
  `a * c` is `plethysmHom c a`, and `a · b` is `symmetricOperation b a`.
-/

@[expose] public section

open MulAction Equiv TopComb TopComb.BurnsideRing
open TopComb.BurnsideRing.SymmetricBurnsideRing

namespace TomDieck

variable {G : Type*} [Group G] [Finite G]

/-- **IV(2.19), Proposition** for finite `G`: `(M, X) ↦ (M × X^r)/S_r` induces a map
`A(S_r) × A(G) → A(G)`. It is additive in the first variable, polynomial in the second one, and it
is the only map with these properties and the given values on sets. -/
theorem proposition_IV_2_19 (r : ℕ) :
    ∃ f : BurnsideRing (Perm (Fin r)) → BurnsideRing G → BurnsideRing G,
      (∀ (M : Type*) [MulAction (Perm (Fin r)) M] [Finite M] (X : Type*) [MulAction G X]
        [Finite X], f (classOf M) (classOf X) =
          classOf (PowerQuotient (MonoidHom.id (Perm (Fin r))) M X)) ∧
      (∀ a a' b, f (a + a') b = f a b + f a' b) ∧ (∀ a, IsPolynomialMap (f a)) ∧
      ∀ f' : BurnsideRing (Perm (Fin r)) → BurnsideRing G → BurnsideRing G,
        (∀ (c : OrbitType (Perm (Fin r)) → ℕ) (d : OrbitType G → ℕ),
          f' (classOf (realization c)) (classOf (realization d)) = classOf (PowerQuotient
            (MonoidHom.id (Perm (Fin r))) (realization c) (realization d))) →
        (∀ a a' b, f' (a + a') b = f' a b + f' a' b) → (∀ a, IsPolynomialMap (f' a)) → f' = f :=
  ⟨powerQuotient (MonoidHom.id _), fun M _ _ X _ _ => powerQuotient_classOf _ M X,
    powerQuotient_add _, isPolynomialMap_powerQuotient _,
    fun f' h h1 h2 => powerQuotient_unique _ f' h1 h2 h⟩

/-- **IV(2.19)**, the construction of the proof (pp. 245–246): the map is the composite
`q ∘ m ∘ (p × w)`, where `p : A(S_r) → A(S_r × G)` is the restriction along the projection,
`w : A(G) → A(S_r × G)` sends `[X]` to `[X^r]`, `m` is the product, and
`q : A(S_r × G) → A(G)` sends `[T]` to `[T/S_r]`. -/
theorem proposition_IV_2_19_composition (r : ℕ) :
    ∃ (w : BurnsideRing G → BurnsideRing (Perm (Fin r) × G))
      (q : BurnsideRing (Perm (Fin r) × G) →+ BurnsideRing G),
      (∀ (X : Type*) [MulAction G X] [Finite X], w (classOf X) = classOf
        (ResGSet (diagWreath (G := G) (MonoidHom.id (Perm (Fin r)))) (Fin r → X))) ∧
      (∀ (T : Type*) [MulAction (Perm (Fin r) × G) T] [Finite T],
        q (classOf T) = classOf (FirstOrbits (Perm (Fin r)) G T)) ∧
      ∀ (a : BurnsideRing (Perm (Fin r))) (b : BurnsideRing G),
        symmetricAction b a = q (res (MonoidHom.fst (Perm (Fin r)) G) a * w b) :=
  ⟨fun b => res (diagWreath (G := G) (MonoidHom.id (Perm (Fin r)))) (wreathPower (Fin r) b),
    alongHom (MonoidHom.snd (Perm (Fin r)) G),
    fun X _ _ => (congrArg _ (wreathPower_classOf (Fin r) X)).trans (res_classOf _ _),
    fun T _ _ => alongHom_snd_classOf T, fun a b => by rw [symmetricAction_apply, powerQuotient]⟩

/-- **IV(2.20), Proposition** for finite `G`: for a subgroup `Π ≤ S_r`, `X ↦ X^r/Π` induces a map
`A(G) → A(G)`, the only polynomial map with these values on `G`-sets. It is `b ↦ [S_r/Π] · b`. -/
theorem proposition_IV_2_20 {r : ℕ} (Q : Subgroup (Perm (Fin r))) :
    ∃ f : BurnsideRing G → BurnsideRing G,
      (∀ (X : Type*) [MulAction G X] [Finite X],
        f (classOf X) = classOf (PermutationPower Q X)) ∧
      (∀ b, f b = symmetricAction (r := r) b (classOf (Perm (Fin r) ⧸ Q))) ∧
      IsPolynomialMap f ∧
      ∀ f' : BurnsideRing G → BurnsideRing G, IsPolynomialMap f' →
        (∀ d : OrbitType G → ℕ, f' (classOf (realization d)) =
          classOf (PermutationPower Q (realization d))) →
        f' = f :=
  ⟨permutationPower Q, fun X _ _ => permutationPower_classOf Q X, fun _ => rfl,
    isPolynomialMap_permutationPower Q, fun _ h1 h2 => permutationPower_unique Q h1 h2⟩

/-- The map of (2.20) is in general not additive. -/
theorem remark_IV_2_20 : ∃ (Q : Subgroup (Perm (Fin 2))) (b b' : BurnsideRing G),
    permutationPower Q (b + b') ≠ permutationPower Q b + permutationPower Q b' :=
  ⟨⊥, 1, 1, permutationPower_not_additive⟩

/-- **IV(2.21), Proposition**, first map: `(X, Y) ↦ X ∘ Y = S_{r+t} ×_{S_r × S_t} (X × Y)` induces a
biadditive map `A(S_r) × A(S_t) → A(S_{r+t})`. -/
theorem proposition_IV_2_21_circ (r t : ℕ) :
    ∃! f : BurnsideRing (Perm (Fin r)) →+ BurnsideRing (Perm (Fin t)) →+
      BurnsideRing (Perm (Fin (r + t))),
      ∀ (X Y : Type) [MulAction (Perm (Fin r)) X] [Finite X] [MulAction (Perm (Fin t)) Y]
        [Finite Y], f (classOf X) (classOf Y) = classOf (Juxtaposition r t X Y) := by
  refine ⟨juxtapose, fun X Y _ _ _ _ => juxtapose_classOf X Y, fun f hf => ?_⟩
  refine AddMonoidHom.ext fun a => AddMonoidHom.ext fun b => ?_
  induction a using induction_classOf with
  | hsub x y hx hy => rw [map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hx, hy]
  | h m =>
    induction b using induction_classOf with
    | hsub x y hx hy => rw [map_sub, map_sub, hx, hy]
    | h n => rw [hf, juxtapose_classOf]

/-- **IV(2.21), Proposition**, second map: `(X, Y) ↦ X ⊛ Y = S_{rt} ×_{S_t ≀ S_r} (X × Y^r)` induces
a map `A(S_r) × A(S_t) → A(S_{rt})`, additive in the first and polynomial in the second variable. -/
theorem proposition_IV_2_21_star (r t : ℕ) :
    ∃! f : BurnsideRing (Perm (Fin t)) →
      (BurnsideRing (Perm (Fin r)) →+ BurnsideRing (Perm (Fin (r * t)))),
      (∀ a, IsPolynomialMap fun b => f b a) ∧
      ∀ (X Y : Type) [MulAction (Perm (Fin r)) X] [Finite X] [MulAction (Perm (Fin t)) Y]
        [Finite Y], f (classOf Y) (classOf X) = classOf (Plethysm r t X Y) := by
  refine ⟨plethysm, ⟨isPolynomialMap_plethysm, fun X Y _ _ _ _ => plethysm_classOf X Y⟩,
    fun f hf => ?_⟩
  refine funext fun b => AddMonoidHom.ext fun a => ?_
  induction a using induction_classOf with
  | hsub x y hx hy => rw [map_sub, map_sub, hx, hy]
  | h m =>
    refine congrFun ((hf.1 _).ext (isPolynomialMap_plethysm _) fun d => ?_) b
    rw [hf.2, plethysm_classOf]

/-- **IV(2.21)**, the ring structure: `A = ⨁ A(S_r)` is a commutative graded ring; the product of
`a ∈ A(S_r)` and `b ∈ A(S_t)` is `a ∘ b ∈ A(S_{r+t})`, and the unit is `1 ∈ A(S_0)`. -/
theorem proposition_IV_2_21_ring :
    ∃ R : CommRing SymmetricBurnsideRing, R.toRing.toAddCommGroup =
        (inferInstance : AddCommGroup (DirectSum ℕ SymmetricFamily)) ∧
      R.one = of 0 1 ∧
      ∀ (r t : ℕ) (a : BurnsideRing (Perm (Fin r))) (b : BurnsideRing (Perm (Fin t))),
        R.mul (of r a) (of t b) = of (r + t) (juxtapose a b) :=
  ⟨inferInstance, rfl, rfl, fun _ _ => of_mul_of⟩

/-- **IV(2.21)**, the identities for `∘` and `*`, for `a, b ∈ A`, `d ∈ A(S_s)` and `c ∈ A(S_t)`:
`(a + b) * c = a * c + b * c`, `(a ∘ b) * c = (a * c) ∘ (b * c)`, `(a * d) * c = a * (d * c)`, and
`a * 1 = a` for `1 ∈ A(S_1)`. -/
theorem proposition_IV_2_21_identities {s t : ℕ} (a b : SymmetricBurnsideRing)
    (d : BurnsideRing (Perm (Fin s))) (c : BurnsideRing (Perm (Fin t))) :
    plethysmHom c (a + b) = plethysmHom c a + plethysmHom c b ∧
    plethysmHom c (a * b) = plethysmHom c a * plethysmHom c b ∧
    plethysmHom c (plethysmHom d a) = plethysmHom (plethysm c d) a ∧
    plethysmHom (1 : BurnsideRing (Perm (Fin 1))) a = a :=
  ⟨map_add _ _ _, map_mul _ _ _, plethysmHom_plethysmHom c d a, plethysmHom_one a⟩

/-- **IV(2.21)**, the unit for `*`: for `1 ∈ A(S_0)`, `b * 1` lies in `A(S_0)` for all `b`, and
`b * 1 ≠ b` for the element `b = 1` of `A(S_1)`. -/
theorem remark_IV_2_21_unit :
    (∀ b, plethysmHom (1 : BurnsideRing (Perm (Fin 0))) b ∈ (of 0).range) ∧
    plethysmHom (1 : BurnsideRing (Perm (Fin 0))) (of 1 1) ≠ of 1 1 :=
  ⟨plethysmHom_one_zero_mem, plethysmHom_one_zero_ne⟩

/-- **IV(2.21)**, the operations on `A(G)`: `(a₁ ∘ a₂) · b = (a₁ · b)(a₂ · b)` for `a₁, a₂ ∈ A`,
`b ∈ A(G)`, and `(a₁ * a₂) · b = a₁ · (a₂ · b)` for `a₁ ∈ A`, `a₂ ∈ A(S_s)`. -/
theorem proposition_IV_2_21_operations {s : ℕ} (b : BurnsideRing G) (a₁ a₂ : SymmetricBurnsideRing)
    (d : BurnsideRing (Perm (Fin s))) :
    symmetricOperation b (a₁ * a₂) = symmetricOperation b a₁ * symmetricOperation b a₂ ∧
    symmetricOperation b (plethysmHom d a₁) = symmetricOperation (symmetricAction b d) a₁ :=
  ⟨map_mul _ _ _, symmetricOperation_plethysmHom b d a₁⟩

/-- **IV(2.21)**: an element of `A(S_r)` is determined by the operations which it defines on the
Burnside rings of the finite groups. -/
theorem remark_IV_2_21_faithful {r : ℕ} {a a' : BurnsideRing (Perm (Fin r))}
    (h : ∀ (H : Type) [Group H] [Finite H] (b : BurnsideRing H),
      symmetricAction b a = symmetricAction b a') : a = a' :=
  ext_symmetricAction h

end TomDieck
