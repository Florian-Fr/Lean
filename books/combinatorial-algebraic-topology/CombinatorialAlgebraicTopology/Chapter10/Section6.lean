module

public import TopComb.AcyclicCat.HallTheorem

/-!
# Chapter 10, Section 6: The Möbius function

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.6, pp. 173–178.

The Möbius function of a poset is Mathlib's `IncidenceAlgebra.mu`. The incidence algebra of an
acyclic category `C` with coefficients in `k` is `IncidenceAlg k C`, and its Möbius function is
`moebius k C`; the book uses `k = ℂ`. The function `ξ` of the book is `IncidenceAlg.zeta k C`, and
`e` is the unit `1`. The number `χ̃(Δ(C))` is `reducedTrispEulerChar (nerve C)`, the sum of the
signs `(-1) ^ dim σ` over the nondegenerate simplices minus `1`; for the order complex of a poset it
is `(orderComplex P).reducedEulerChar`.

**Direction.** Compositions are written in the order of the arrows: `m₁ ≫ m₂` is `m₂ ∘ m₁`. The
arrows with source `x` are the objects of `Under x`: `u : Under x` is the arrow `u.hom` from `x` to
`u.right`. In a poset `x ≤ y` means that there is a morphism `x ⟶ y`.

**Finiteness.** The book considers finite categories. The statements hold if every interval
`Factorisation m` is finite (`IsIntervalFinite C`), or, where the arrows from an object are summed,
if every object is the source of finitely many arrows. All sums are finite.

**The case `0̂ = 1̂`.** Theorems 10.24 and 10.26 are stated for two different objects `0̂ ≠ 1̂`. If
the poset has one element, then `μ(0̂, 1̂) = 1`, and the reduced Euler characteristic of the empty
complex is `-1`; see `theorem_10_24_one_element`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopComb TopComb.AcyclicCat SSet
open TauCeti.AbstractSimplicialComplex (orderComplex)

universe v u v' u'

namespace CombinatorialAlgebraicTopology

section Posets

variable {k : Type*} [Ring k] {P : Type u} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]

/-- The definition of the **Möbius function** of a poset (p. 173): `μ(x, x) = 1`, and
`μ(x, y) = -∑ μ(x, z)` for `x < y`, the sum over all `z` with `x ≤ z < y`. -/
theorem section_10_6_1_recursion (x y : P) :
    IncidenceAlgebra.mu k x x = 1 ∧
      (x < y → IncidenceAlgebra.mu k x y = -∑ z ∈ Finset.Ico x y, IncidenceAlgebra.mu k x z) :=
  ⟨IncidenceAlgebra.mu_self x, fun h => IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne h.ne⟩

omit [DecidableEq P] in
/-- The **incidence algebra** of a poset (p. 173): the convolution product is
`(f ∘ g)(x, y) = ∑ f(x, z) g(z, y)`, the sum over `x ≤ z ≤ y`. -/
theorem section_10_6_1_convolution (f g : IncidenceAlgebra k P) (x y : P) :
    (f * g) x y = ∑ z ∈ Finset.Icc x y, f x z * g z y :=
  IncidenceAlgebra.mul_apply f g x y

/-- The second description of the Möbius function of a poset (p. 173): it is the solution of the
equation `μ ∘ ξ = e`, and this solution is unique. -/
theorem section_10_6_1_equation [DecidableLE P] (f : IncidenceAlgebra k P) :
    f * IncidenceAlgebra.zeta k = 1 ↔ f = IncidenceAlgebra.mu k :=
  ⟨fun h => left_inv_eq_right_inv h IncidenceAlgebra.zeta_mul_mu,
    fun h => h ▸ IncidenceAlgebra.mu_mul_zeta k P⟩

/-- **Theorem 10.24** with display (10.16) (p. 173), Hall's theorem. Let `P` be a finite poset with
a least element `0̂ = ⊥` and a greatest element `1̂ = ⊤`, where `0̂ ≠ 1̂`. Then `μ(0̂, 1̂)` is the
reduced Euler characteristic of the order complex of `P̄ = P ∖ {0̂, 1̂}`. (A locally finite poset
with a least and a greatest element is finite.) -/
theorem theorem_10_24 (k : Type*) [Ring k] [BoundedOrder P] [Nontrivial P] :
    IncidenceAlgebra.mu k (⊥ : P) ⊤ =
      ((orderComplex {x : P // x ≠ ⊥ ∧ x ≠ ⊤}).reducedEulerChar : k) :=
  mu_bot_top_eq_reducedEulerChar k

/-- **Theorem 10.24** for the intervals of a locally finite poset: for `x < y` the value `μ(x, y)`
is the reduced Euler characteristic of the order complex of the open interval between `x` and `y`.
-/
theorem theorem_10_24_intervals (k : Type*) [Ring k] {x y : P} (h : x < y) :
    IncidenceAlgebra.mu k x y = ((orderComplex (Set.Ioo x y)).reducedEulerChar : k) :=
  mu_eq_reducedEulerChar k h

/-- An addition to **Theorem 10.24** (p. 173): if `P` has one element, then `μ(0̂, 1̂) = 1`, and the
reduced Euler characteristic of the empty order complex of `P̄` is `-1`. -/
theorem theorem_10_24_one_element [BoundedOrder P] [Subsingleton P] :
    IncidenceAlgebra.mu ℤ (⊥ : P) ⊤ = 1 ∧
      (orderComplex {x : P // x ≠ ⊥ ∧ x ≠ ⊤}).reducedEulerChar = -1 := by
  have : IsEmpty {x : P // x ≠ ⊥ ∧ x ≠ ⊤} := ⟨fun x => x.2.1 (Subsingleton.elim _ _)⟩
  refine ⟨by rw [Subsingleton.elim (⊤ : P) ⊥, IncidenceAlgebra.mu_self], ?_⟩
  have : IsEmpty (nerve {x : P // x ≠ ⊥ ∧ x ≠ ⊤}).N := ⟨fun σ => isEmptyElim (σ.simplex.obj 0)⟩
  rw [← reducedTrispEulerChar_nerve, reducedTrispEulerChar, trispEulerChar_of_isEmpty]
  rfl

end Posets

section Objects

variable {C : Type u} [Category.{v} C] [IsAcyclicCat C]

/-- **Definition 10.25** (p. 174). The Möbius function on the objects of an acyclic category with a
terminal object `t`: its value at `x` is the value of the Möbius function of the morphisms at the
unique morphism from `x` to `t`. It is characterized by the recursion of the book, see
`definition_10_25_recursion`. -/
noncomputable def definition_10_25 [IsIntervalFinite C] {t : C} (ht : IsTerminal t) : C → ℤ :=
  fun x => moebius ℤ C (ht.from x)

variable [∀ x : C, Finite (Under x)] {t : C} (ht : IsTerminal t)

/-- **Definition 10.25** with display (10.19) (p. 174). The Möbius function on the objects is the
only function `μ : 𝒪(C) → ℤ` with `μ(t) = 1` and `μ(x) = -∑ μ(∂_• m)` for `x ≠ t`, where the sum is
taken over all nonidentity morphisms `m` with source `x`. -/
theorem definition_10_25_recursion (μ : C → ℤ) :
    μ = definition_10_25 ht ↔ μ t = 1 ∧ ∀ x, x ≠ t →
      μ x = -∑ᶠ m : {m : Under x // ¬ MorphismProperty.identities C m.hom}, μ m.1.right :=
  funext_iff.trans (eq_moebius_iff_of_isTerminal ht μ)

/-- **Display (10.20)** (p. 175). For `x ≠ t` the sum of the values `μ(∂_• m)` over all morphisms
`m` with source `x` is `0`. -/
theorem display_10_20 {x : C} (hx : x ≠ t) :
    ∑ᶠ m : Under x, definition_10_25 ht m.right = 0 := by
  rw [finsum_under, ((definition_10_25_recursion ht _).1 rfl).2 x hx, neg_add_cancel]

/-- The text before **Definition 10.25** (p. 174): the Möbius function of a poset is a special case
of the Möbius function of an acyclic category. -/
theorem definition_10_25_posets {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    [OrderTop P] (x : P) :
    definition_10_25 (IsTerminal.ofUniqueHom (fun _ : P => homOfLE le_top) fun _ _ =>
      Subsingleton.elim _ _) x = IncidenceAlgebra.mu ℤ x ⊤ :=
  moebius_eq_mu ℤ _

end Objects

section Hall

variable {C : Type u} [Category.{v} C] [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)]

/-- **Theorem 10.26** with display (10.21) (p. 175). Let `C` be a finite acyclic category with an
initial object `s` and a terminal object `t`, where `s ≠ t`. Then `μ(s)` is the reduced Euler
characteristic of the nerve of `C̄ = C ∖ {s, t}`. -/
theorem theorem_10_26 {s t : C} (hs : IsInitial s) (ht : IsTerminal t) (hst : s ≠ t) :
    definition_10_25 ht s = reducedTrispEulerChar (nerve (Deletion C {s, t})) :=
  moebius_eq_reducedTrispEulerChar hs ht hst

/-- **Theorem 10.26** for the values of the Möbius function at the morphisms: if every interval of
the acyclic category `C` is finite and `m` is not an identity, then `μ(m)` is the reduced Euler
characteristic of the nerve of the interval of `m` without its initial and its terminal object. -/
theorem theorem_10_26_morphisms {C : Type u} [Category.{v} C] [IsAcyclicCat C] [IsIntervalFinite C]
    {x y : C} {m : x ⟶ y} (hm : ¬ MorphismProperty.identities C m) :
    moebius ℤ C m = reducedTrispEulerChar (nerve
      (Deletion (Factorisation m) {Factorisation.initial, Factorisation.terminal})) :=
  moebius_eq_reducedTrispEulerChar_interval hm

/-- **Display (10.22)** (p. 175). For every object `x` the value `μ(x)` is the sum of the signs
`(-1) ^ l(c)` over all composable chains `c` of nonidentity morphisms from `x` to `t`; here `l(c)`
is the number of morphisms of `c`, and the object `t` is a chain of length `0` from `t` to `t`. -/
theorem display_10_22 {t : C} (ht : IsTerminal t) (x : C) : definition_10_25 ht x =
    ∑ᶠ c : Σ l : ℕ, {F : ComposableArrows C l //
      (∀ i : Fin l, ¬ MorphismProperty.identities C (F.map (homOfLE i.castSucc_le_succ))) ∧
        F.obj 0 = x ∧ F.obj (Fin.last l) = t}, (-1) ^ c.1 := by
  refine (moebius_eq_finsum_chains ht x).trans ((finsum_congr fun σ => ?_).trans
    ((finsum_subtype_eq_finsum_cond (f := fun σ : (nerve C).N => (-1 : ℤ) ^ σ.dim)
      (fun σ => σ.simplex.obj 0 = x ∧ σ.simplex.obj (Fin.last σ.dim) = t)).symm.trans ?_))
  · split_ifs with h <;> simp [h]
  · refine (finsum_eq_of_bijective (g := fun σ : {σ : (nerve C).N //
      σ.simplex.obj 0 = x ∧ σ.simplex.obj (Fin.last σ.dim) = t} => (-1 : ℤ) ^ σ.1.dim)
      (fun c => ⟨N.mk (X := nerve C) c.2.1
      ((mem_nonDegenerate_iff _).2 c.2.2.1), c.2.2.2⟩) ⟨?_, ?_⟩ fun _ => rfl).symm
    · rintro ⟨l, F, hF⟩ ⟨l', F', hF'⟩ h
      have h' : S.mk (X := nerve C) F = S.mk (X := nerve C) F' := congrArg (fun σ => σ.1.toS) h
      obtain ⟨rfl, h''⟩ := S.mk.inj h'
      obtain rfl := eq_of_heq h''
      rfl
    · rintro ⟨σ, hσ⟩
      exact ⟨⟨σ.dim, σ.simplex, (mem_nonDegenerate_iff _).1 σ.nonDegenerate, hσ⟩, rfl⟩

end Hall

section Algebra

variable {C : Type u} [Category.{v} C] [IsIntervalFinite C] {k : Type*} [CommRing k]

/-- **Definition 10.27** (p. 175), the **incidence algebra** of `C`: its elements are the functions
on the morphisms, with pointwise addition, pointwise multiplication by scalars, and the convolution
`(α ∘ β)(m) = ∑ α(m₁) β(m₂)`, the sum over all pairs of morphisms with `m₂ ∘ m₁ = m`. -/
theorem definition_10_27 (α β : IncidenceAlg k C) (c : k) {x y : C} (m : x ⟶ y) :
    (α + β) m = α m + β m ∧ (c • α) m = c * α m ∧
      (α * β) m = ∑ᶠ p : {p : Σ z, (x ⟶ z) × (z ⟶ y) // p.2.1 ≫ p.2.2 = m},
        α p.1.2.1 * β p.1.2.2 :=
  ⟨rfl, rfl, IncidenceAlg.mul_apply_finsum α β m⟩

omit [IsIntervalFinite C] [CommRing k] in
/-- **Definition 10.27** (p. 175): every function on the morphisms is an element of the incidence
algebra, and the elements are determined by their values. -/
theorem definition_10_27_functions (f : ∀ {x y : C}, (x ⟶ y) → k) :
    ∃! α : IncidenceAlg k C, ∀ {x y : C} (m : x ⟶ y), α m = f m :=
  ⟨⟨fun _ _ m => f m⟩, fun _ => rfl, fun _ h => IncidenceAlg.ext fun _ _ m => h m⟩

/-- The text after **Definition 10.27** (p. 176): the convolution is associative. Both
`((α ∘ β) ∘ γ)(m)` and `(α ∘ (β ∘ γ))(m)` are the sum of `α(m₁) β(m₂) γ(m₃)` over all triples with
`m₃ ∘ m₂ ∘ m₁ = m`. -/
theorem definition_10_27_associative (α β γ : IncidenceAlg k C) {x y : C} (m : x ⟶ y) :
    α * β * γ = α * (β * γ) ∧
      (α * β * γ) m = ∑ᶠ p : {p : Σ (z : C) (w : C), (x ⟶ z) × (z ⟶ w) × (w ⟶ y) //
        p.2.2.1 ≫ p.2.2.2.1 ≫ p.2.2.2.2 = m}, α p.1.2.2.1 * β p.1.2.2.2.1 * γ p.1.2.2.2.2 := by
  refine ⟨IncidenceAlg.convolution_assoc α β γ, ?_⟩
  let e : (Σ d : Factorisation m, Factorisation d.π) ≃
      {p : Σ (z : C) (w : C), (x ⟶ z) × (z ⟶ w) × (w ⟶ y) //
        p.2.2.1 ≫ p.2.2.2.1 ≫ p.2.2.2.2 = m} :=
    { toFun := fun d => ⟨⟨d.1.mid, d.2.mid, d.1.ι, d.2.ι, d.2.π⟩, by simp⟩
      invFun := fun p => ⟨⟨p.1.1, p.1.2.2.1, p.1.2.2.2.1 ≫ p.1.2.2.2.2, p.2⟩,
        ⟨p.1.2.1, p.1.2.2.2.1, p.1.2.2.2.2, rfl⟩⟩
      left_inv := by
        have key {z w : C} (a : x ⟶ z) (b : z ⟶ y) (h : a ≫ b = m) (c : z ⟶ w) (d : w ⟶ y)
            (h' : c ≫ d = b) (h'' : a ≫ c ≫ d = m) :
            (⟨⟨z, a, c ≫ d, h''⟩, ⟨w, c, d, rfl⟩⟩ : Σ d : Factorisation m, Factorisation d.π) =
              ⟨⟨z, a, b, h⟩, ⟨w, c, d, h'⟩⟩ := by
          subst h'
          rfl
        rintro ⟨⟨z, a, b, h⟩, ⟨w, c, d, h'⟩⟩
        exact key a b h c d h' _
      right_inv := fun _ => rfl }
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sigma,
    IncidenceAlg.convolution_assoc, IncidenceAlg.mul_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [IncidenceAlg.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- The text after **Definition 10.27** (p. 176): the functions `ξ` and `e`, and `e` is a two-sided
unit for the convolution. -/
theorem definition_10_27_unit (α : IncidenceAlg k C) :
    (∀ {x y : C} (m : x ⟶ y), IncidenceAlg.zeta k C m = 1) ∧
      (∀ x : C, (1 : IncidenceAlg k C) (𝟙 x) = 1) ∧
      (∀ {x y : C} (m : x ⟶ y), ¬ MorphismProperty.identities C m →
        (1 : IncidenceAlg k C) m = 0) ∧
      α * 1 = α ∧ 1 * α = α :=
  ⟨fun _ => rfl, IncidenceAlg.one_id, fun _ h => IncidenceAlg.one_of_not h, mul_one α, one_mul α⟩

variable [IsAcyclicCat C]

/-- **Proposition 10.28** (p. 176). The equation `μ ∘ ξ = e` has a unique solution, the
**Möbius function** `moebius k C`, and this solution satisfies `ξ ∘ μ = e` as well. -/
theorem proposition_10_28 :
    (∃! μ : IncidenceAlg k C, μ * IncidenceAlg.zeta k C = 1) ∧
      ∀ μ : IncidenceAlg k C, μ * IncidenceAlg.zeta k C = 1 →
        μ = moebius k C ∧ IncidenceAlg.zeta k C * μ = 1 :=
  ⟨⟨moebius k C, moebius_mul_zeta k C, fun _ h => mul_zeta_eq_one_iff.1 h⟩, fun _ h =>
    ⟨mul_zeta_eq_one_iff.1 h, zeta_mul_eq_one_iff.2 (mul_zeta_eq_one_iff.1 h)⟩⟩

/-- **Display (10.23)** (p. 176), with the value at the identities. The Möbius function has the
value `1` at the identities, and for a nonidentity morphism `m` the value `μ(m)` is `-∑ μ(m₁)`, the
sum over all decompositions `m = m₂ ∘ m₁` where `m₂` is not an identity. -/
theorem display_10_23 : (∀ x : C, moebius k C (𝟙 x) = 1) ∧
    ∀ {x y : C} {m : x ⟶ y}, ¬ MorphismProperty.identities C m → moebius k C m =
      -∑ᶠ d : {d : Factorisation m // ¬ MorphismProperty.identities C d.π}, moebius k C d.1.ι :=
  ⟨moebius_id, moebius_eq_neg_sum⟩

omit [IsAcyclicCat C] in
/-- The text after **Proposition 10.28** (p. 176): if `t` is a terminal object, then the value
`μ(x)` of Definition 10.25 is `μ(m)` for the unique morphism `m : x ⟶ t`. -/
theorem proposition_10_28_objects {t : C} (ht : IsTerminal t) {x : C} (m : x ⟶ t) :
    definition_10_25 ht x = moebius ℤ C m := by
  rw [ht.hom_ext m (ht.from x)]
  rfl

end Algebra

section Inversion

variable {C : Type u} [Category.{v} C] [∀ x : C, Finite (Under x)] {k : Type*} [CommRing k]

/-- **Displays (10.24)–(10.26)** (pp. 176–177). The formula `(α f)(x) = ∑ α(m) f(∂_• m)`, the sum
over all morphisms `m` with source `x`, defines a representation of the incidence algebra on the
module of all functions on the objects: a homomorphism of algebras to the endomorphisms of this
module. In particular `e f = f` and `α (β f) = (α ∘ β) f`. -/
theorem displays_10_24_to_10_26 :
    ∃ ρ : IncidenceAlg k C →ₐ[k] Module.End k (C → k),
      (∀ α f x, ρ α f x = ∑ᶠ m : Under x, α m.hom * f m.right) ∧
        (∀ f, ρ 1 f = f) ∧ ∀ α β f, ρ α (ρ β f) = ρ (α * β) f :=
  ⟨IncidenceAlg.toEnd k C k, fun _ _ _ => rfl, fun f => by rw [map_one]; rfl,
    fun α β f => by rw [map_mul]; rfl⟩

/-- **Theorem 10.29** (pp. 177–178), **Möbius inversion** for acyclic categories. For functions `f`
and `g` on the objects, `g(x) = ∑ f(∂_• m)` for all `x` if and only if `f(x) = ∑ μ(m) g(∂_• m)` for
all `x`, where both sums are taken over all morphisms `m` with source `x`. -/
theorem theorem_10_29 [IsAcyclicCat C] (f g : C → k) :
    (∀ x, g x = ∑ᶠ m : Under x, f m.right) ↔
      ∀ x, f x = ∑ᶠ m : Under x, moebius k C m.hom * g m.right :=
  moebius_inversion k f g

end Inversion

/-- **Proposition 10.30** with display (10.27) (p. 178). Let `C` and `D` be acyclic categories in
which every interval is finite. Then `μ(α, β) = μ(α) μ(β)` for all morphisms `α` of `C` and `β` of
`D`. -/
theorem proposition_10_30 {C : Type u} [Category.{v} C] [IsAcyclicCat C] [IsIntervalFinite C]
    {D : Type u'} [Category.{v'} D] [IsAcyclicCat D] [IsIntervalFinite D] {k : Type*} [CommRing k]
    {x x' : C} {y y' : D} (α : x ⟶ x') (β : y ⟶ y') :
    moebius k (C × D) ((α, β) : (x, y) ⟶ (x', y')) = moebius k C α * moebius k D β :=
  moebius_prod _

end CombinatorialAlgebraicTopology
