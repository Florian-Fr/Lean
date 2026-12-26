module

public import TopComb.Arrangement.OrlikSolomonAlgebra.Whitney
public import TopComb.Arrangement.OrlikSolomonAlgebra.Unitriangular
public import TopComb.Arrangement.Poincare.ComplexComplement
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing

/-!
# The cohomology of the complement of a hyperplane arrangement over a commutative ring

Let `M` be the complement of a central arrangement of hyperplanes in a finite-dimensional complex
vector space, given by nonzero linear forms, and let `R` be a commutative ring. The formula of
M. Goresky and R. MacPherson describes the reduced cohomology of `M` by the reduced homology of the
lower intervals of the intersection lattice, and these intervals are homotopy equivalent to wedges
of spheres. Hence `Hⁱ(M; R)` is, up to a free summand of finite rank, the free module with one
generator for every nbc set of `i` hyperplanes. With classes `v S` and linear forms `φ S` whose
matrix of values is unitriangular this suffices to see that the classes `v S` are a basis.

## Main results

* `nonempty_augCellHomology_Ioo_prod_equiv`: the reduced homology of the lower intervals of a
  geometric lattice with coefficients in a commutative ring.
* `nonempty_cohomologyGroup_prod_equiv`: **`Hⁱ(M; R) × C ≅ R ^ (nbc sets of cardinality i) × C`**
  for a free module `C` of finite rank.
* `bijective_pi_of_prod_equiv`: detection by linear forms.

## References

* M. Goresky, R. MacPherson, *Stratified Morse Theory*, Springer, 1988.
* P. Orlik, L. Solomon, *Combinatorics and topology of complements of hyperplanes*, Invent. Math. 56
  (1980), 167–189.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module IncidenceAlgebra TauCeti Matroid
open TauCeti.AbstractSimplicialComplex
open scoped Simplicial ContinuousMap

namespace TopComb

section Detection

variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Finite B] [AddCommGroup C]
  [Module R C] [Module.Finite R C] {φ : B → A →ₗ[R] R} {v : B → A} (w : B → ℕ)

include w in
/-- **Detection by linear forms.** If the matrix of values is unitriangular and `A` is isomorphic to
`R ^ B` up to a finitely generated summand, then the linear forms give an isomorphism `A ≅ R ^ B`.
-/
theorem bijective_pi_of_prod_equiv (h₁ : ∀ b, φ b (v b) = 1)
    (h₀ : ∀ b c, b ≠ c → ¬ w b < w c → φ b (v c) = 0) (e : (A × C) ≃ₗ[R] (B → R) × C) :
    Function.Bijective (LinearMap.pi φ) := by
  have := Fintype.ofFinite B
  have hs := surjective_pi_of_unitriangular w h₁ h₀
  have hinj : Function.Injective ((LinearMap.prodMap (LinearMap.pi φ) LinearMap.id) ∘ₗ
      e.symm.toLinearMap) := by
    refine OrzechProperty.injective_of_surjective_endomorphism _ ?_
    rw [LinearMap.coe_comp, LinearMap.coe_prodMap]
    exact (Function.Surjective.prodMap hs Function.surjective_id).comp e.symm.surjective
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, hs⟩
  have h : e (a, 0) = 0 := hinj (by
    rw [map_zero, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply, ha, map_zero, Prod.mk_zero_zero])
  exact congrArg Prod.fst (e.injective (h.trans (map_zero e).symm))

end Detection

/-- A module that is zero is isomorphic to the module of the functions on the empty type `Fin 0`. -/
theorem nonempty_equiv_fin_zero_fun (R : Type*) [CommRing R] {A : Type*} [AddCommGroup A]
    [Module R A] [Subsingleton A] {n : ℕ} (hn : n = 0) : Nonempty (A ≃ₗ[R] (Fin n → R)) := by
  subst hn
  exact ⟨LinearEquiv.ofSubsingleton A _⟩

/-- A product of products of two modules. -/
def piProdLinearEquiv (R : Type*) [CommRing R] {X : Type*} (P Q : X → Type*)
    [∀ x, AddCommGroup (P x)] [∀ x, Module R (P x)] [∀ x, AddCommGroup (Q x)]
    [∀ x, Module R (Q x)] : (∀ x, P x × Q x) ≃ₗ[R] (∀ x, P x) × ∀ x, Q x where
  toFun f := (fun x => (f x).1, fun x => (f x).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g x := (g.1 x, g.2 x)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exchange of the last two factors of a product of three modules. -/
def prodSwapLinearEquiv (R A B C : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] :
    ((A × B) × C) ≃ₗ[R] (A × C) × B where
  toFun x := ((x.1.1, x.2), x.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section Interval

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [IsAtomistic L]
  [IsUpperModularLattice L] [LocallyFiniteOrder L] [DecidableEq L]

/-- **The homology of the lower intervals of a geometric lattice over a commutative ring.** For an
element `x ≠ ⊥` of height `n` in a finite geometric lattice, the reduced homology of the open
interval `(⊥, x)` in degree `d` is, up to a free summand of rank one, free of rank `|μ(⊥, x)|` for
`d = n - 2`, and zero otherwise. -/
theorem nonempty_augCellHomology_Ioo_prod_equiv (R : Type) [CommRing R] {x : L} (hx : x ≠ ⊥) {n : ℕ}
    (hn : Order.height x = n) (d : ℤ) :
    Nonempty ((augCellHomology R R (nerve (Set.Ioo ⊥ x)) d × R) ≃ₗ[R]
      (Fin (if d = n - 2 then (mu ℤ ⊥ x).natAbs else 0) → R) × R) := by
  classical
  have key : Nonempty (augCellHomology R R (nerve (Set.Ioo ⊥ x)) d ≃ₗ[R]
      (Fin (if d = n - 2 then (mu ℤ ⊥ x).natAbs else 0) → R)) →
      Nonempty ((augCellHomology R R (nerve (Set.Ioo ⊥ x)) d × R) ≃ₗ[R]
      (Fin (if d = n - 2 then (mu ℤ ⊥ x).natAbs else 0) → R) × R) :=
    fun ⟨e⟩ => ⟨e.prodCongr (LinearEquiv.refl R R)⟩
  rcases isEmpty_or_nonempty (Set.Ioo ⊥ x) with hE | hE
  · -- The interval is empty, and `x` is an atom.
    refine key ?_
    have hcov : ⊥ ⋖ x := ⟨bot_lt_iff_ne_bot.2 hx, fun y hy hyx => hE.elim ⟨y, hy, hyx⟩⟩
    have hn1 : n = 1 := by
      have h1 : Order.height x = ((0 : ℕ) : ℕ∞) + 1 := by
        have h2 : ∀ y < x, y = ⊥ := fun y hy => by
          by_contra h
          exact hE.elim ⟨y, bot_lt_iff_ne_bot.2 h, hy⟩
        refine Order.height_eq_coe_add_one_iff.2 ⟨?_, ⟨⊥, hcov.lt, by simp⟩, fun y hy => ?_⟩
        · rw [hn]
          exact ENat.natCast_lt_top n
        · rw [h2 y hy, Order.height_bot]
          exact bot_le
      rw [hn] at h1
      exact_mod_cast h1
    have : IsEmpty ((nerve (Set.Ioo ⊥ x)) _⦋0⦌) := ⟨fun s => hE.elim (s.obj 0)⟩
    have hmu : mu ℤ ⊥ x = -1 := by
      have h1 : Finset.Ico ⊥ x = {⊥} := by
        rw [← Finset.coe_inj, Finset.coe_Ico, hcov.Ico_eq, Finset.coe_singleton]
      rw [mu_eq_neg_sum_Ico_of_ne hcov.ne, h1, Finset.sum_singleton, mu_self]
    subst hn1
    rw [hmu]
    by_cases hd : d = -1
    · subst hd
      obtain ⟨e⟩ := nonempty_augCellHomology_neg_one_equiv R R (nerve (Set.Ioo ⊥ x))
      exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) R R).symm⟩
    · have := subsingleton_augCellHomology_of_isEmpty R R (nerve (Set.Ioo ⊥ x)) hd
      exact nonempty_equiv_fin_zero_fun R (ite_eq_right (by push_cast; omega))
  · let _ : LocallyFiniteOrder (Set.Iic x) := inferInstance
    have := isAtomistic_Iic x
    have := isUpperModularLattice_Iic x
    have : Nonempty {y : Set.Iic x // y ≠ ⊥ ∧ y ≠ ⊤} :=
      (properIicOrderIso x).toEquiv.nonempty_congr.2 hE
    obtain ⟨e⟩ := nonempty_homotopyEquiv_sphereWedge_geometricLattice (L := Set.Iic x)
      ((height_top_Iic x).trans hn)
    rw [mu_bot_top_Iic] at e
    let X := nerve (Set.Ioo ⊥ x)
    have hX : Nonempty (X _⦋0⦌) := ⟨nerveEquiv.symm hE.some⟩
    let J := ULift.{0} (Fin (mu ℤ ⊥ x).natAbs)
    have e' : SSet.toTop.obj X ≃ₕ TopCat.sphereWedge.{0} fun _ : J => n - 2 :=
      ((posetNerveRealizationHomeomorph (Set.Ioo ⊥ x)).trans
        ((Nerve.orderComplexHomeomorphOfOrderIso (properIicOrderIso x)).symm.trans
          (Nerve.realizationHomeomorph _))).toHomotopyEquiv.trans e
    have hn2 : 2 ≤ n := by
      obtain ⟨y, hy, hyx⟩ := hE
      have h1 := Order.height_pos_of_bot_lt hy
      have h2 := Order.height_add_one_le hyx
      rw [hn] at h2
      have h3 : (1 : ℕ∞) + 1 ≤ n := (add_le_add_left (Order.one_le_iff_pos.2 h1) 1).trans h2
      exact_mod_cast h3
    by_cases hd : d < -1
    · have := subsingleton_augCellHomology_of_lt R R X hd
      exact key (nonempty_equiv_fin_zero_fun R (ite_eq_right (by omega)))
    by_cases hd1 : d = -1
    · subst hd1
      have := subsingleton_augCellHomology_neg_one R R X
      exact key (nonempty_equiv_fin_zero_fun R (ite_eq_right (by omega)))
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (a := d) (by omega)
    -- the reduced homology of the wedge of spheres
    have hw : Nonempty (((reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        (TopCat.sphereWedge.{0} fun _ : J => n - 2)) ≃ₗ[R]
        (Fin (if (q : ℤ) = n - 2 then (mu ℤ ⊥ x).natAbs else 0) → R)) := by
      refine ⟨(TopCat.reducedSingularHomologySphereWedgeLinearEquiv (K := R)
        (fun _ : J => n - 2) q).trans ((Finsupp.linearEquivFunOnFinite R R _).trans
          (LinearEquiv.funCongrLeft R R ?_))⟩
      refine Fintype.equivOfCardEq ?_
      rw [Fintype.card_fin, Fintype.card_subtype]
      by_cases h : n - 2 = q
      · rw [ite_eq_left (by omega)]
        simp [h, J]
      · rw [ite_eq_right (by omega)]
        simp [h]
    obtain ⟨g⟩ := hw
    have e₂ := (e'.singularHomologyIso (ModuleCat.of R R) q).toLinearEquiv
    cases q with
    | zero =>
      obtain ⟨f⟩ := nonempty_augCellHomology_zero_equiv R R X
      let w₀ : TopCat.sphereWedge.{0} fun _ : J => n - 2 := WedgeSum.base _
      let s := (singularHomology₀SplitIso (ModuleCat.of R R) w₀ ≪≫
        ModuleCat.biprodIsoProd _ _).toLinearEquiv
      exact ⟨f.symm.trans (e₂.trans (s.trans (g.prodCongr (LinearEquiv.refl R R))))⟩
    | succ q =>
      obtain ⟨f⟩ := nonempty_augCellHomology_succ_equiv R R X q
      exact key ⟨f.trans (e₂.trans ((((reducedSingularHomologySuccIso (ModuleCat.of R R) q).app
        _).symm.toLinearEquiv).trans g))⟩

end Interval

/-! ### The complement of an arrangement -/

namespace AffineArrangement

variable {ι V : Type} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {l : ι → V →ₗ[ℂ] ℂ}

/-- The number of the nbc sets of `i` hyperplanes is the sum of the numbers `|μ(⊥, x)|` over the
elements `x` of height `i` of the intersection lattice. -/
theorem card_nbcSets_filter_eq_sum_mu (hl : ∀ i, l i ≠ 0)
    [Fintype (IntersectionLattice fun i => LinearMap.ker (l i))]
    [DecidableEq (IntersectionLattice fun i => LinearMap.ker (l i))]
    [LocallyFiniteOrder (IntersectionLattice fun i => LinearMap.ker (l i))] (i : ℕ) :
    ((nbcSets (linearMatroid (k := ℂ) l)).filter fun S => S.card = i).card =
      ∑ x : IntersectionLattice fun i => LinearMap.ker (l i),
        if Order.height x = i then (mu ℤ ⊥ x).natAbs else 0 := by
  rcases le_or_gt i (finrank ℂ V) with hi | hi
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have h1 := coeff_charPoly_centralForms hl hj.symm
    rw [coeff_charPoly_eq_card_nbcSets l hj.symm, ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨i, rfl⟩, one_mul] at h1
    refine Nat.cast_injective (R := ℤ) (h1.trans ?_)
    push_cast
    rfl
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun S hS h => ?_)]
    · refine (Finset.sum_eq_zero fun x _ => ite_eq_right fun h => ?_).symm
      rw [height_intersectionLattice (isCoatom_ker hl) x] at h
      have h1 : finrank ℂ (V ⧸ x.toSubmodule) = i := by exact_mod_cast h
      have h2 := x.toSubmodule.finrank_quotient_add_finrank
      omega
    · have := card_le_finrank_of_mem_nbcSets hS
      omega

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- **The cohomology of the complement of a complex hyperplane arrangement over a commutative
ring**: up to a free summand of finite rank, `Hⁱ(M; R)` is free with one generator for every nbc set
of `i` hyperplanes. -/
theorem nonempty_cohomologyGroup_prod_equiv (hl : ∀ i, l i ≠ 0) (R : Type) [CommRing R] (i : ℕ) :
    ∃ n : ℕ, Nonempty ((CohomologyGroup R (TopCat.of
      (arrangementComplement fun i => LinearMap.ker (l i))) i × (Fin n → R)) ≃ₗ[R]
        ({S // S ∈ (nbcSets (linearMatroid (k := ℂ) l)).filter fun S => S.card = i} → R) ×
          (Fin n → R)) := by
  classical
  let A : ι → Submodule ℂ V := fun i => LinearMap.ker (l i)
  have hA : ∀ i, IsCoatom (A i) := isCoatom_ker hl
  have := Fintype.ofFinite (IntersectionLattice A)
  let _ : LocallyFiniteOrder (IntersectionLattice A) := Fintype.toLocallyFiniteOrder
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have := isAtomistic_intersectionLattice hA
  have := isUpperModularLattice_intersectionLattice hA
  let X := {x : IntersectionLattice A // x ≠ ⊥}
  let m : X → ℕ := fun x => if Order.height x.1 = i then (mu ℤ ⊥ x.1).natAbs else 0
  let Y := TopCat.of (arrangementComplement A)
  -- the reduced cohomology
  have h₁ : Nonempty ((augCellCohomology R R (TopCat.toSSet.obj Y) i × (X → R)) ≃ₗ[R]
      ((Σ x, Fin (m x)) → R) × (X → R)) := by
    obtain ⟨e⟩ := nonempty_reducedCohomology_equiv_of_ne_top A (fun j => (hA j).1) R R i
    have e₁ : ∀ x : X, Nonempty ((augCellHomology R R (nerve (Set.Ioo ⊥ x.1))
        ((realCodim A x.1 : ℤ) - i - 2) × R) ≃ₗ[R] (Fin (m x) → R) × R) := fun x => by
      have hh := height_intersectionLattice hA x.1
      have hr : realCodim A x.1 = 2 * finrank ℂ (V ⧸ x.1.toSubmodule) := by
        rw [← Complex.finrank_real_complex, finrank_mul_finrank]
        rfl
      have hm : m x = if (realCodim A x.1 : ℤ) - i - 2 =
          (finrank ℂ (V ⧸ x.1.toSubmodule) : ℕ) - 2 then (mu ℤ ⊥ x.1).natAbs else 0 := by
        change (if _ then _ else _) = _
        rw [hh, hr]
        congr 1
        refine propext ⟨fun h => ?_, fun h => ?_⟩
        · norm_cast at h
          omega
        · norm_cast
          omega
      rw [hm]
      exact nonempty_augCellHomology_Ioo_prod_equiv R x.2 hh _
    exact ⟨(e.prodCongr (LinearEquiv.refl R (X → R))).trans
      ((piProdLinearEquiv R _ _).symm.trans ((LinearEquiv.piCongrRight fun x => (e₁ x).some).trans
        ((piProdLinearEquiv R _ _).trans
          ((LinearEquiv.piCurry R fun x (_ : Fin (m x)) => R).symm.prodCongr
            (LinearEquiv.refl R (X → R))))))⟩
  -- the cohomology
  have h₂ : Nonempty ((CohomologyGroup R Y i × (X → R)) ≃ₗ[R]
      (((Σ x, Fin (m x)) ⊕ Fin (if i = 0 then 1 else 0)) → R) × (X → R)) := by
    obtain ⟨e⟩ := h₁
    cases i with
    | zero =>
      have := nonempty_arrangementComplement A fun j => (hA j).1
      obtain ⟨f⟩ := nonempty_reducedCohomology_zero_equiv R R Y
      let u : R ≃ₗ[R] (Fin (if 0 = 0 then 1 else 0) → R) :=
        (LinearEquiv.funUnique (Fin 1) R R).symm
      exact ⟨(f.prodCongr (LinearEquiv.refl R (X → R))).trans
        ((prodSwapLinearEquiv R _ _ _).trans ((e.prodCongr u).trans
          ((prodSwapLinearEquiv R _ _ _).trans
            ((LinearEquiv.sumArrowLequivProdArrow _ _ R R).symm.prodCongr
              (LinearEquiv.refl R (X → R))))))⟩
    | succ i =>
      obtain ⟨f⟩ := nonempty_reducedCohomology_succ_equiv R R Y i
      have : IsEmpty (Fin (if i + 1 = 0 then 1 else 0)) := by
        rw [ite_eq_right (Nat.succ_ne_zero i)]
        infer_instance
      exact ⟨(f.symm.prodCongr (LinearEquiv.refl R (X → R))).trans (e.trans
        ((LinearEquiv.funCongrLeft R R (Equiv.sumEmpty _ _)).prodCongr
          (LinearEquiv.refl R (X → R))))⟩
  obtain ⟨e⟩ := h₂
  have hcard : Nonempty (((Σ x, Fin (m x)) ⊕ Fin (if i = 0 then 1 else 0)) ≃
      {S // S ∈ (nbcSets (linearMatroid (k := ℂ) l)).filter fun S => S.card = i}) := by
    let _ := Finset.fintypeCoeSort ((nbcSets (linearMatroid (k := ℂ) l)).filter fun S => S.card = i)
    refine ⟨Fintype.equivOfCardEq (Eq.trans ?_ (Fintype.card_coe _).symm)⟩
    rw [ card_nbcSets_filter_eq_sum_mu hl i,
      Fintype.sum_eq_add_sum_subtype_ne _ (⊥ : IntersectionLattice A), Fintype.card_sum,
      Fintype.card_sigma, add_comm, mu_self, Order.height_bot]
    simp only [Fintype.card_fin]
    congr 1
    by_cases hi : i = 0
    · simp [hi]
    · rw [ite_eq_right hi, ite_eq_right fun h => hi (by exact_mod_cast h.symm)]
  let q : (X → R) ≃ₗ[R] (Fin (Fintype.card X) → R) :=
    LinearEquiv.funCongrLeft R R (Fintype.equivFin X).symm
  exact ⟨Fintype.card X, ⟨(LinearEquiv.prodCongr (LinearEquiv.refl R _) q.symm).trans (e.trans
    ((LinearEquiv.funCongrLeft R R hcard.some.symm).prodCongr q))⟩⟩

end AffineArrangement

end TopComb
