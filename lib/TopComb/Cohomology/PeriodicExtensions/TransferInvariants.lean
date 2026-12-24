module

public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-!
# Transfer and invariant classes for a finite quotient covering

Let `p : E → B` be the quotient covering map of a free action of a finite group `G`. The
transfer of singular chains induces `transfer : Hⁿ(E; M) → Hⁿ(B; M)`, and

* `p^* ∘ transfer` is the sum of the maps `g^*`, `g ∈ G` (`map_transfer`);
* `transfer ∘ p^*` is multiplication by the order of `G` (`transfer_map`).

If the order of `G` is invertible in the coefficient ring `k`, then `p^*` is injective, its image
consists of the classes fixed by all `g^*`, and `average = |G|⁻¹ • transfer` is a left inverse of
`p^*` with `p^* ∘ average` the projection onto the invariant classes.

This is used for T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise III.(4.45).3.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace TopComb.PeriodicExtensions

variable {k : Type} [CommRing k] {G : Type} [Group G] [Fintype G] {E B : TopCat.{0}}
  [MulAction G E] {p : E ⟶ B} (hp : IsQuotientCoveringMap p G) (R M : ModuleCat.{0} k)

/-- Singular chains followed by `Hom(-, M)` and cohomology in degree `n`. -/
abbrev dualCohomology (n : ℕ) :
    (ChainComplex (ModuleCat.{0} k) ℕ)ᵒᵖ ⥤ ModuleCat.{0} k :=
  TauCeti.ChainComplex.linearYonedaFunctor k M ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- The chain map of a continuous map. -/
abbrev chains {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.toSSet.obj X).chainComplex R ⟶ (TopCat.toSSet.obj Y).chainComplex R :=
  SSet.chainComplexMap (TopCat.toSSet.map f) R

theorem dualCohomology_chains {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (dualCohomology M n).map (chains R f).op =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n := rfl

/-- The chain map of the transfer. -/
abbrev chainTransfer :
    (TopCat.toSSet.obj B).chainComplex R ⟶ (TopCat.toSSet.obj E).chainComplex R :=
  hp.isCoveringMap.singularTransfer hp.finite_fiber R

/-- The map of cohomology induced by a translation of a quotient covering. -/
abbrev translate (g : G) (n : ℕ) :
    E.singularCohomology R k M n ⟶ E.singularCohomology R k M n :=
  TopCat.singularCohomologyMap (TopCat.ofHom ⟨(g • ·), hp.continuous_const_smul g⟩) n

/-- The transfer in singular cohomology of a finite quotient covering. -/
def transfer (n : ℕ) : E.singularCohomology R k M n ⟶ B.singularCohomology R k M n :=
  (dualCohomology M n).map (chainTransfer hp R).op

/-- `p^* ∘ transfer` is the sum of the translations. -/
theorem map_transfer (n : ℕ) (y : E.singularCohomology R k M n) :
    TopCat.singularCohomologyMap p n (transfer hp R M n y) =
      ∑ g : G, translate hp R M g n y := by
  have h : transfer hp R M n ≫ TopCat.singularCohomologyMap p n =
      ∑ g : G, translate hp R M g n := by
    have h₁ : chains R p ≫ chainTransfer hp R =
        ∑ g : G, chains R (TopCat.ofHom ⟨(g • ·), hp.continuous_const_smul g⟩) :=
      hp.chainComplexMap_comp_singularTransfer R
    have h₂ : (dualCohomology M n).map (chains R p ≫ chainTransfer hp R).op =
        ∑ g : G, (dualCohomology M n).map
          (chains R (TopCat.ofHom ⟨(g • ·), hp.continuous_const_smul g⟩)).op := by
      rw [h₁, op_sum, Functor.map_sum]
    exact ((dualCohomology M n).map_comp (chainTransfer hp R).op (chains R p).op).symm.trans h₂
  have h' := ConcreteCategory.congr_hom h y
  rw [ConcreteCategory.comp_apply] at h'
  refine h'.trans ?_
  exact (LinearMap.congr_fun (ModuleCat.hom_sum _ _) y).trans (LinearMap.sum_apply _ _ _)

/-- `transfer ∘ p^*` is multiplication by the order of the group. -/
theorem transfer_map (n : ℕ) (x : B.singularCohomology R k M n) :
    transfer hp R M n (TopCat.singularCohomologyMap p n x) = Fintype.card G • x := by
  have hd (b : B) : Nat.card (p ⁻¹' {b}) = Fintype.card G := by
    obtain ⟨e, rfl⟩ := hp.surjective b
    rw [Nat.card_congr (hp.fiberEquivGroup ⟨e, rfl⟩), Nat.card_eq_fintype_card]
  have h : TopCat.singularCohomologyMap p n ≫ transfer hp R M n =
      Fintype.card G • 𝟙 (B.singularCohomology R k M n) := by
    have h₁ : chainTransfer hp R ≫ chains R p = Fintype.card G • 𝟙 _ :=
      hp.isCoveringMap.singularTransfer_comp_chainComplexMap hp.finite_fiber R hd
    have h₂ : (dualCohomology M n).map (chainTransfer hp R ≫ chains R p).op =
        Fintype.card G • 𝟙 _ := by
      rw [h₁, show (Fintype.card G • 𝟙 ((TopCat.toSSet.obj B).chainComplex R)).op =
          Fintype.card G • (𝟙 ((TopCat.toSSet.obj B).chainComplex R)).op from
            map_nsmul (opHom _ _) _ _, Functor.map_nsmul, op_id,
        CategoryTheory.Functor.map_id]
    exact ((dualCohomology M n).map_comp (chains R p).op (chainTransfer hp R).op).symm.trans h₂
  exact ConcreteCategory.congr_hom h x

section Invertible

variable [Invertible (Fintype.card G : k)]

include hp in
/-- The pullback to a covering of invertible degree is injective. -/
theorem injective_map (n : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) p n) := by
  intro x y h
  have h' := congrArg (fun z => (⅟(Fintype.card G : k)) • transfer hp R M n z) h
  simpa only [transfer_map, ← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]
    using h'

/-- The averaged transfer. -/
def average (n : ℕ) : E.singularCohomology R k M n →ₗ[k] B.singularCohomology R k M n :=
  ⅟(Fintype.card G : k) • (transfer hp R M n).hom

theorem average_map (n : ℕ) (x : B.singularCohomology R k M n) :
    average hp R M n (TopCat.singularCohomologyMap p n x) = x := by
  change ⅟(Fintype.card G : k) • transfer hp R M n _ = x
  rw [transfer_map, ← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]

theorem map_average (n : ℕ) (y : E.singularCohomology R k M n) :
    TopCat.singularCohomologyMap p n (average hp R M n y) =
      ⅟(Fintype.card G : k) • ∑ g : G, translate hp R M g n y := by
  change TopCat.singularCohomologyMap p n (⅟(Fintype.card G : k) • transfer hp R M n y) = _
  rw [map_smul, map_transfer]

/-- An invariant class is the pullback of its average. -/
theorem map_average_of_invariant (n : ℕ) (y : E.singularCohomology R k M n)
    (hy : ∀ g : G, translate hp R M g n y = y) :
    TopCat.singularCohomologyMap p n (average hp R M n y) = y := by
  rw [map_average, Finset.sum_congr rfl fun g _ => hy g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]

/-- **Invariant classes.** If the order of `G` is invertible in the coefficient ring, the
cohomology of the quotient is the invariant part of the cohomology of the covering. -/
theorem mem_range_map_iff (n : ℕ) (y : E.singularCohomology R k M n) :
    (∃ x, TopCat.singularCohomologyMap p n x = y) ↔ ∀ g : G, translate hp R M g n y = y := by
  refine ⟨?_, fun h => ⟨_, map_average_of_invariant hp R M n y h⟩⟩
  rintro ⟨x, rfl⟩ g
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
  exact congrArg (fun f => TopCat.singularCohomologyMap f n x)
    (TopCat.ext fun e => hp.map_smul g)

end Invertible

end TopComb.PeriodicExtensions
