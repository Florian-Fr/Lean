module

public import TopComb.MiddleDimension.CollarDuality
public import TopComb.InvolutionSignature.RelativeThom
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-!
# The intersection form in the middle dimension

Let `(X, A)` be a pair with a class `w ∈ H₂ₘ(X, A; ℤ)`, `m ≥ 4` even, such that `γ ↦ w ⌢ γ` is
bijective in all degrees, `Hⱼ(X; ℤ) = 0` for `0 < j < m` and `Hⱼ(A; ℤ) = 0` for `0 < j ≤ m`
(`TopComb.MiddleDimension.IsMiddlePair`; here `m = i + 1`). With the inverse `D` of the cap product
the *intersection form* on `Hₘ(X; ℤ)` is `β(x, y) = ⟨D x, y⟩`.

* `TopComb.MiddleDimension.IsMiddlePair.form_symm`: `β` is symmetric;
* `TopComb.MiddleDimension.IsMiddlePair.exists_form_eq`: `β` is unimodular;
* `TopComb.MiddleDimension.IsMiddlePair.pairForm_eq`: over the real numbers `β` is the form
  `a ↦ ⟨a ⌣ a, w⟩` on `Hᵐ(X, A; ℝ)`;
* `TopComb.MiddleDimension.IsMiddlePair.subsingleton_succ`: `Hₘ₊₁(X; ℤ) = 0`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti Set Topology Module
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.MiddleDimension

section CastClass

variable {X : Type} [TopologicalSpace X] {A : Set X} {p : ℕ}

theorem IsIntegralCocycle.eq_zero_of_coboundary {c : Sing (TopCat.of X) (p + 1) → ℤ}
    {γ : IntegralH X A (p + 1)} (h : IsIntegralCocycle c γ) {θ : Sing (TopCat.of X) p → ℤ}
    (hθ : VanishesOn A θ) (hc : coboundary θ = c) : γ = 0 := by
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨φ, hφ⟩ := exists_comp_of_vanishesOn hθ
  let L := (TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex intObj ℤ intObj
  refine (L.moduleCat_homologyπ_eq_zero_iff (m := p) (by simp) z).2
    ⟨φ, L.moduleCat_iCycles_injective _ ?_⟩
  refine (L.moduleCat_iCycles_toCycles_apply (p + 1) p φ).trans ?_
  let ψ : (pairChains X A).X₃.X (p + 1) ⟶ intObj := L.iCycles (p + 1) z
  have : Epi ((pairChains X A).g.f (p + 1)) := (shortExact_pairChains_eval X A (p + 1)).epi_g
  change (pairChains X A).X₃.d (p + 1) p ≫ φ = ψ
  rw [← cancel_epi ((pairChains X A).g.f (p + 1)), ← Category.assoc,
    (pairChains X A).g.comm, Category.assoc, hφ]
  refine chain_hom_ext fun σ ↦ ?_
  have h1 := ConcreteCategory.congr_hom (chainValue_coboundary θ) (simplexChain σ)
  rw [hc, chainValue_simplexChain, hz σ] at h1
  exact congrArg ULift.up h1.symm

theorem bijective_castClass_int :
    Function.Bijective (castClass (X := X) (A := A) (p := p) ℤ) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun γ hγ ↦ ?_
    obtain ⟨c, hc⟩ := exists_isIntegralCocycle γ
    obtain ⟨θ, hθ, h⟩ := (hc.relRepresents (k := ℤ)).eq_zero_iff.1 hγ
    exact hc.eq_zero_of_coboundary hθ (h.trans (funext fun σ ↦ Int.cast_id))
  · intro a
    obtain ⟨φ, hφ⟩ := exists_relRepresents (k := ℤ) (M := ModuleCat.of ℤ ℤ) a
    obtain ⟨γ, hγ⟩ := exists_isIntegralCocycle_of_isCocycle hφ.isCocycle hφ.vanishesOn
    refine ⟨γ, relRepresents_unique (hγ.relRepresents (k := ℤ)) ?_⟩
    exact Eq.subst (motive := fun ψ ↦ RelRepresents (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (X := TopCat.of X) ψ a) (funext fun σ ↦ Int.cast_id.symm) hφ

/-- The product of the classes of a pair, with either factor made absolute. -/
theorem leftCup_toAbs {k : Type} [CommRing k] {q n : ℕ} (h : p + q = n + 1) (a : PairH k X A p)
    (b : PairH k X A q) : leftCup A h a (toAbs A q b) = pairCup A h a b := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) a
  obtain ⟨ψ, hψ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) b
  exact relRepresents_unique (relRepresents_leftCup hφ hψ.represents h)
    (relRepresents_cupPull (ContinuousMap.id X) h hψ hφ.represents)

end CastClass

variable {X : Type} [TopologicalSpace X] {A : Set X} {i : ℕ}

/-- The pair `(X, A)` satisfies duality with respect to `w` in dimension `2(i + 1)`, and the
integral homology of `X` and `A` vanishes in the degrees below the middle one, for `A` also in the
middle degree. -/
structure IsMiddlePair (w : PairHomology X A (i + 1 + i + 1)) : Prop where
  /-- The degree is at least four. -/
  three_le : 3 ≤ i
  /-- The middle degree is even. -/
  even : Even (i + 1)
  /-- Duality. -/
  bijective : ∀ p q (h : p + q = i + 1 + i + 1), Function.Bijective (capClass h w)
  /-- The homology of the total space vanishes below the middle degree. -/
  total : ∀ j, 0 < j → j ≤ i → Subsingleton (AbsHomology X j)
  /-- The homology of the subspace vanishes up to the middle degree. -/
  sub : ∀ j, 0 < j → j ≤ i + 1 → Subsingleton (AbsHomology A j)

theorem map_int_smul {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (f : M →+ N) (m : ℤ) (x : M) :
    f (@HSMul.hSMul ℤ M M (@instHSMul ℤ M DistribMulAction.toDistribSMul.toSMul) m x) =
      @HSMul.hSMul ℤ N N (@instHSMul ℤ N DistribMulAction.toDistribSMul.toSMul) m (f x) :=
  map_intCast_smul f ℤ ℤ m x

theorem projective_of_subsingleton {M : ModuleCat.{0} ℤ} (h : Subsingleton M) : Projective M :=
  (ModuleCat.isZero_of_iff_subsingleton.2 h).projective

theorem subsingleton_absH {k : Type} [CommRing k] {Y : Type} [TopologicalSpace Y] {j : ℕ}
    (h₁ : Subsingleton (AbsHomology Y j)) (h₂ : Subsingleton (AbsHomology Y (j + 1))) :
    Subsingleton (AbsH k Y (j + 1)) := by
  have := projective_of_subsingleton h₁
  refine subsingleton_of_forall_eq 0 fun a ↦ eq_zero_of_absEval fun x ↦ ?_
  rw [Subsingleton.elim x 0]
  exact map_zero (absEvalHom a)

namespace IsMiddlePair

variable {w : PairHomology X A (i + 1 + i + 1)} (hw : IsMiddlePair w)

include hw

theorem bijective_toAbs (k : Type) [CommRing k] :
    Function.Bijective (toAbs (k := k) A (i + 1)) := by
  have h3 := hw.three_le
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
  have h1 : Subsingleton (AbsH k A (j + 1 + 1)) :=
    subsingleton_absH (hw.sub _ (by omega) (by omega)) (hw.sub _ (by omega) (by omega))
  have h2 : Subsingleton (AbsH k A (j + 1 + 1 + 1)) :=
    subsingleton_absH (hw.sub _ (by omega) (by omega)) (hw.sub _ (by omega) (by omega))
  exact ⟨injective_toAbs A rfl, fun x ↦ (absPull_val_eq_zero_iff A _ x).1 (Subsingleton.elim _ _)⟩

theorem subsingleton_succ : Subsingleton (AbsHomology X (i + 1 + 1)) := by
  have h3 := hw.three_le
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 + 1 := ⟨i - 3, by omega⟩
  have h1 : Subsingleton (AbsH ℤ A (j + 1 + 1)) :=
    subsingleton_absH (hw.sub _ (by omega) (by omega)) (hw.sub _ (by omega) (by omega))
  have h2 : Subsingleton (AbsH ℤ X (j + 1 + 1 + 1)) :=
    subsingleton_absH (hw.total _ (by omega) (by omega)) (hw.total _ (by omega) (by omega))
  have h4 : Subsingleton (PairH ℤ X A (j + 1 + 1 + 1)) := (injective_toAbs A rfl).subsingleton
  have h5 : Subsingleton (IntegralH X A (j + 1 + 1 + 1)) :=
    bijective_castClass_int.1.subsingleton
  exact (hw.bijective (j + 1 + 1 + 1) (j + 1 + 1 + 1 + 1 + 1) (by omega)).2.subsingleton

/-- The inverse `D` of the cap product in the middle degree. -/
def dual : AbsHomology X (i + 1) ≃+ IntegralH X A (i + 1) :=
  (AddEquiv.ofBijective (capClass (by omega) w) (hw.bijective (i + 1) (i + 1) (by omega))).symm

theorem capClass_dual (x : AbsHomology X (i + 1)) : capClass (by omega) w (hw.dual x) = x :=
  (AddEquiv.ofBijective (capClass (by omega) w)
    (hw.bijective (i + 1) (i + 1) (by omega))).apply_symm_apply x

/-- The class `D x` over `k`. -/
def dualClass (k : Type) [CommRing k] : AbsHomology X (i + 1) →+ PairH k X A (i + 1) :=
  (castClass k).comp hw.dual.toAddMonoidHom

/-- `⟨a, x⟩ = ⟨D x ⌣ a, w⟩`. -/
theorem absEval_eq_pairEval {k : Type} [CommRing k] (x : AbsHomology X (i + 1))
    (a : AbsH k X (i + 1)) :
    absEval x a = pairEval w (leftCup A (by omega) (hw.dualClass k x) a) := by
  conv_lhs => rw [← hw.capClass_dual x]
  exact absEval_cap (by omega) (hw.dual x) w a

/-- **The intersection form** `β(x, y) = ⟨D x, y⟩` on `Hₘ(X; ℤ)`. -/
def form : AbsHomology X (i + 1) →ₗ[ℤ] AbsHomology X (i + 1) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y ↦ absEval y (toAbs A (i + 1) (hw.dualClass ℤ x)))
    (fun x x' y ↦ by rw [map_add, map_add, map_add])
    (fun m x y ↦ map_int_smul ((absEval (k := ℤ) y).toAddMonoidHom.comp
      ((toAbs A (i + 1)).toAddMonoidHom.comp (hw.dualClass ℤ))) m x)
    (fun x y y' ↦ absEval_add y y' _)
    fun m x y ↦ map_intCast_smul (absEvalHom (toAbs A (i + 1) (hw.dualClass ℤ x))) ℤ ℤ m y

theorem form_apply (x y : AbsHomology X (i + 1)) :
    hw.form x y = absEval y (toAbs A (i + 1) (hw.dualClass ℤ x)) := rfl

/-- The form over the ring `k`. -/
theorem cast_form (k : Type) [CommRing k] (x y : AbsHomology X (i + 1)) :
    (hw.form x y : k) = absEval y (toAbs A (i + 1) (hw.dualClass k x)) :=
  (absEval_castClass (k := k) (hw.dual x) y).symm

theorem cast_form_eq_pairEval (k : Type) [CommRing k] (x y : AbsHomology X (i + 1)) :
    (hw.form x y : k) =
      pairEval w (pairCup A (by omega) (hw.dualClass k y) (hw.dualClass k x)) := by
  rw [hw.cast_form, hw.absEval_eq_pairEval, leftCup_toAbs]

/-- The intersection form is symmetric. -/
theorem form_symm (x y : AbsHomology X (i + 1)) : hw.form x y = hw.form y x := by
  have h1 := hw.cast_form_eq_pairEval ℤ x y
  have h2 := hw.cast_form_eq_pairEval ℤ y x
  rw [Int.cast_id] at h1 h2
  rw [h1, h2, ← leftCup_toAbs, leftCup_toAbs_of_even hw.even]

/-- The value of the real form on the class `D x`. -/
theorem pairForm_eq (x : AbsHomology X (i + 1)) :
    pairForm A (by omega) (pairEval w) (hw.dualClass ℝ x) = hw.form x x :=
  (hw.cast_form_eq_pairEval ℝ x x).symm

/-- **The intersection form is unimodular**: every homomorphism `Hₘ(X; ℤ) → ℤ` is `β(x, ·)` for a
class `x`. -/
theorem exists_form_eq (l : AbsHomology X (i + 1) →ₗ[ℤ] ℤ) : ∃ x, hw.form x = l := by
  obtain ⟨a, ha⟩ := exists_absEval_eq l.toAddMonoidHom
  obtain ⟨b, rfl⟩ := (hw.bijective_toAbs ℤ).2 a
  obtain ⟨γ, rfl⟩ := bijective_castClass_int.2 b
  refine ⟨hw.dual.symm γ, LinearMap.ext fun y ↦ ?_⟩
  rw [form_apply]
  refine Eq.trans ?_ (ha y)
  exact congrArg (fun γ ↦ absEval y (toAbs A (i + 1) (castClass ℤ γ)))
    (hw.dual.apply_symm_apply γ)

/-- The intersection form is nondegenerate. -/
theorem eq_zero_of_form {x : AbsHomology X (i + 1)} (h : ∀ y, hw.form x y = 0) : x = 0 := by
  have := projective_of_subsingleton (hw.total i (by have := hw.three_le; omega) le_rfl)
  have h1 : toAbs A (i + 1) (hw.dualClass ℤ x) = 0 := eq_zero_of_absEval h
  have h2 := (injective_iff_map_eq_zero _).1 (hw.bijective_toAbs ℤ).1 _ h1
  exact hw.dual.map_eq_zero_iff.1 ((injective_iff_map_eq_zero _).1 bijective_castClass_int.1 _ h2)

/-- The group `Hₘ(X; ℤ)` is torsion-free. -/
theorem isTorsionFree : Module.IsTorsionFree ℤ (AbsHomology X (i + 1)) := by
  refine ⟨fun m hm x y h ↦ sub_eq_zero.1 (hw.eq_zero_of_form fun z ↦ ?_)⟩
  have h1 : m • hw.form (x - y) z = 0 := by
    have h2 : hw.form (x - y) = hw.form x - hw.form y := map_sub _ _ _
    have h3 : m • hw.form x = m • hw.form y :=
      (LinearMap.map_smul hw.form m x).symm.trans
        ((congrArg hw.form h).trans (LinearMap.map_smul hw.form m y))
    rw [← LinearMap.smul_apply, h2, smul_sub, h3, sub_self, LinearMap.zero_apply]
  exact (smul_eq_zero.1 h1).resolve_left hm.ne_zero

/-- **The real form of the intersection form**: a basis `b` of `Hₘ(X; ℤ)` gives the basis `D bᵢ` of
`Hᵐ(X, A; ℝ)`. -/
theorem exists_basis {r : ℕ} (b : Basis (Fin r) ℤ (AbsHomology X (i + 1))) :
    ∃ c : Basis (Fin r) ℝ (PairH ℝ X A (i + 1)), ∀ j, hw.dualClass ℝ (b j) = c j := by
  have := projective_of_subsingleton (hw.total i (by have := hw.three_le; omega) le_rfl)
  let F : PairH ℝ X A (i + 1) →ₗ[ℝ] (Fin r → ℝ) :=
    LinearMap.pi fun j ↦ absEval (b j) ∘ₗ toAbs A (i + 1)
  have hF : Function.Injective F := by
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    refine (injective_iff_map_eq_zero _).1 (hw.bijective_toAbs ℝ).1 _
      (eq_zero_of_absEval fun x ↦ ?_)
    let l := absEvalHom (toAbs A (i + 1) a)
    have h1 : ({ l with map_smul' := map_intCast_smul l ℤ ℤ } : AbsHomology X (i + 1) →ₗ[ℤ] ℝ) =
        0 := b.ext fun j ↦ congrFun ha j
    exact LinearMap.congr_fun h1 x
  have h2 (j : Fin r) : ∃ x, F (hw.dualClass ℝ x) = Pi.single j 1 := by
    obtain ⟨x, hx⟩ := hw.exists_form_eq (b.coord j)
    refine ⟨x, funext fun j' ↦ ?_⟩
    refine (hw.cast_form ℝ x (b j')).symm.trans ?_
    rw [hx, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    split_ifs <;> simp_all
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range fun j ↦ hw.dualClass ℝ (b j)) := by
    have h1 (x : AbsHomology X (i + 1)) :
        hw.dualClass ℝ x ∈ Submodule.span ℝ (Set.range fun j ↦ hw.dualClass ℝ (b j)) := by
      rw [← b.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_int_smul, ← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    choose x hx using h2
    intro a _
    have h3 : a = ∑ j, F a j • hw.dualClass ℝ (x j) := hF (by
      rw [map_sum]
      simp only [map_smul, hx]
      exact (pi_eq_sum_univ' (F a)))
    rw [h3]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (h1 _)
  have hS : Function.Surjective F := fun v ↦ by
    choose x hx using h2
    refine ⟨∑ j, v j • hw.dualClass ℝ (x j), ?_⟩
    rw [map_sum]
    simp only [map_smul, hx]
    exact (pi_eq_sum_univ' v).symm
  have hd : Fintype.card (Fin r) = finrank ℝ (PairH ℝ X A (i + 1)) := by
    rw [(LinearEquiv.ofBijective F ⟨hF, hS⟩).finrank_eq, finrank_fintype_fun_eq_card]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank _ hs hd, fun j ↦ by
    rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩

end IsMiddlePair

end TopComb.MiddleDimension
