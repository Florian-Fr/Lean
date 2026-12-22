module

public import TopComb.BurnsideRing.Functoriality
public import TopComb.BurnsideRing.Induction
public import TopComb.BurnsideRing.MultiplicativeInduction
public import TopComb.BurnsideRing.QuotientNormal

/-!
# Chapter IV, Section 2: the Burnside ring (finite groups)

T. tom Dieck, *Transformation Groups*, IV §2, pp. 240–248, for finite groups `G`. The book
defines `A(G)` for compact Lie groups through Euler characteristics `χ(X^H)` of finite
`G`-complexes; for finite `G` it is the ring of I(2.18) (p. 241, after (2.2)), and the statements
below are the finite-group forms with finite `G`-sets in place of `G`-complexes: `χ(X^H) = |X^H|`
and `χ_c(X_(H)/G)` is the number of orbits of type `(H)`.
-/

@[expose] public section

open MulAction TopComb TopComb.BurnsideRing

namespace TomDieck

variable {G : Type*} [Group G] [Finite G]

/-- **IV(2.1)** for finite `G`: `X ↦ χ(X^H) = |X^H|` induces a ring homomorphism
`φ_H : A(G) → ℤ`. -/
theorem display_IV_2_1 (H : Subgroup G) :
    ∃ φ : BurnsideRing G →+* ℤ, ∀ (S : Type*) [MulAction G S] [Finite S],
      φ (classOf S) = Nat.card (fixedPointsSet H S) :=
  ⟨mark H, fun S _ _ => mark_classOf H S⟩

/-- **IV(2.2)** for finite `G`: additively, `A(G)` is free on the `[G/H]`, `(H) ∈ Φ(G)` (all
conjugacy classes, `G` being finite), and `[X] = Σ_{(H)} n_(H)(X) [G/H]`, `n_(H)(X)` the number
of orbits of `X` of type `(H)` (the finite form of `χ_c(X_(H)/G)`). -/
theorem proposition_IV_2_2 :
    (∃ b : Module.Basis (OrbitType G) ℤ (BurnsideRing G),
      ∀ H : Subgroup G, b (OrbitType.mk H) = classOf (G ⧸ H)) ∧
    ∀ (S : Type*) [MulAction G S] [Finite S] [Fintype (OrbitType G)],
      (classOf S : BurnsideRing G) = ∑ o : OrbitType G,
        (Nat.card {ω : orbitRel.Quotient G S // OrbitType.mk (stabilizer G ω.out) = o} : ℤ) •
          classOf (G ⧸ o.out) := by
  refine ⟨⟨basis, basis_apply_mk⟩, fun S _ _ _ => ?_⟩
  conv_lhs => rw [← sum_coeff_smul_orbitClass (classOf S)]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [coeff_classOf_apply, classOf_quotient, OrbitType.mk_out]

/-- **IV(2.5)** (Schwänzl) for finite `G`: the multiplication table of the basis `[G/H]` has
non-negative coefficients: in `[G/H][G/K] = Σ n_L [G/L]` all `n_L ≥ 0`. -/
theorem proposition_IV_2_5 (H K L : Subgroup G) :
    0 ≤ coeff (classOf (G ⧸ H) * classOf (G ⧸ K) : BurnsideRing G) (OrbitType.mk L) := by
  rw [classOf_quotient, classOf_quotient]
  exact coeff_orbitClass_mul_orbitClass_nonneg _ _ _

/-- **IV(2.12)** for finite groups: a homomorphism `α : G₁ → G₂` induces the ring homomorphism
`α^* : A(G₂) → A(G₁)`, `[X] ↦ [res_α X]`. -/
theorem display_IV_2_12 {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (α : G₁ →* G₂) :
    ∃ f : BurnsideRing G₂ →+* BurnsideRing G₁, ∀ (S : Type*) [MulAction G₂ S] [Finite S],
      f (classOf S) = classOf (ResGSet α S) :=
  ⟨res α, fun S _ _ => res_classOf α S⟩

/-- **IV(2.13)** for finite `G`: `X ↦ X^H`, viewed as a `WH`-set, induces a ring homomorphism
`φ^H : A(G) → A(WH)`. -/
theorem display_IV_2_13 (H : Subgroup G) :
    ∃ f : BurnsideRing G →+* BurnsideRing H.WeylGroup, ∀ (S : Type*) [MulAction G S] [Finite S],
      f (classOf S) = classOf (WeylFixed H S) :=
  ⟨fixedPointHom H, fun S _ _ => fixedPointHom_classOf H S⟩

/-- **IV(2.14)** for finite groups: for a subgroup `H ≤ G`, `X ↦ G ×_H X` induces an additive
homomorphism `e^G_H : A(H) → A(G)`, with
`φ_K(e^G_H x) = Σ_{gH ∈ (G/H)^K} φ_{g⁻¹Kg}(x)`. -/
theorem proposition_IV_2_14 (H : Subgroup G) :
    ∃ e : BurnsideRing H →+ BurnsideRing G,
      (∀ (X : Type*) [MulAction H X] [Finite X], e (classOf X) = classOf (IndGSet H X)) ∧
      ∀ K x, mark K (e x) = indMark H K x :=
  ⟨ind H, fun X _ _ => ind_classOf H X, mark_ind H⟩

/-- **IV(2.16) Proposition** for finite `G` (every subgroup `K` has finite index): the
multiplicative induction `X ↦ Hom_K(G, X)` (I (4.10)) induces a map `m^G_K : A(K) → A(G)` which
preserves products, with `φ_H(m x) = Π_{KgH} φ_{K ∩ gHg⁻¹}(x)` (the product over the `K`-orbits of
`G/H`, `K ∩ gHg⁻¹` the stabilizer of `gH` in `K`). -/
theorem proposition_IV_2_16 (K : Subgroup G) :
    ∃ m : BurnsideRing K → BurnsideRing G,
      (∀ (X : Type*) [MulAction K X] [Finite X], m (classOf X) = classOf (MulInd K X)) ∧
      (∀ x y, m (x * y) = m x * m y) ∧ m 1 = 1 ∧
      ∀ (H : Subgroup G) (x : BurnsideRing K),
        mark H (m x) = ∏ᶠ ω : orbitRel.Quotient K (G ⧸ H), mark (stabilizer K ω.out) x := by
  refine ⟨mulInd K, fun X _ _ => mulInd_classOf X, mulInd_mul, mulInd_one, fun H x => ?_⟩
  let _ := Fintype.ofFinite (orbitRel.Quotient K (G ⧸ H))
  rw [mark_mulInd, finprod_eq_prod_of_fintype]
  rfl

/-- **IV(2.18) Proposition** for finite `G`: for a normal subgroup `L`, `X ↦ X/L` induces an
additive map `A(G) → A(G/L)`. -/
theorem proposition_IV_2_18 (L : Subgroup G) [L.Normal] :
    ∃ q : BurnsideRing G →+ BurnsideRing (G ⧸ L),
      ∀ (X : Type*) [MulAction G X] [Finite X], q (classOf X) = classOf (OrbitsNormal L X) :=
  ⟨quotientNormalHom L, fun X _ _ => quotientNormalHom_classOf X⟩

end TomDieck
