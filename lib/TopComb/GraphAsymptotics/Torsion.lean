module

public import TopComb.GraphAsymptotics.BettiGrowth
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.AlgebraicTopology.Singular.Coefficients.ZModCoefficientSequence

/-!
# The torsion of the integral homology of the ordered configuration spaces of a graph

Let `Γ` be a connected finite graph that is not a circle, and let `p` be a prime. The rational Betti
numbers of the space `F_k(Γ)` of `k` ordered points on `Γ` and its Betti numbers over the field with
`p` elements have the same leading term, which does not depend on the field. By the universal
coefficients, the difference bounds the torsion of the integral homology: if `Λ^i > 0`, then the
number of the elements `x` of `H_i(F_k(Γ); ℤ)` with `p x = 0` is `p ^ t(k)`, where `t(k)` is
`o(k ^ (Λ^i - 1) * k!)`.

For the universal coefficients let `X` be a space of finite CW type. The long exact sequence of
`0 → ℤ → ℤ → ℤ/p → 0` embeds `H_i(X; ℤ) / p` into `H_i(X; ℤ/p)`. The group `H_i(X; ℤ)` is finitely
generated, and its rank is the dimension of `H_i(X; ℚ)`, since `ℚ` is flat over `ℤ`. For a finitely
generated abelian group `M` of rank `r` the order of `M / p` is `p ^ r` times the number of the
elements `x` of `M` with `p x = 0`.

## Main definitions

* `TopComb.GraphAsymptotics.integralHomology X i`: the singular homology `H_i(X; ℤ)`.

## Main results

* `TopComb.GraphAsymptotics.natCard_quotient_range_lsmul`: the order of `M / n` for a finitely
  generated abelian group `M`.
* `TopComb.GraphAsymptotics.finrank_integralHomology`: the rank of `H_i(X; ℤ)` is the dimension of
  `H_i(X; ℚ)`.
* `TopComb.GraphAsymptotics.pow_finrank_mul_natCard_torsion_le`: the bound for the elements of order
  dividing `p` by the Betti numbers over the rational numbers and over the field with `p` elements.
* `TopComb.Multigraph.exists_isLittleO_natCard_torsion`: **the growth of the number of the elements
  of order dividing `p`** in the homology of the spaces `F_k(Γ)`.
* `TopComb.Multigraph.isLittleO_natCard_torsion`: this number is `o(p ^ (k ^ (Λ^i - 1) * k!))`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Corollary 1.8.
-/

@[expose] public section

noncomputable section

open Module CategoryTheory AlgebraicTopology Asymptotics Filter TauCeti
  TopComb.InverseBundle
open scoped Nat

universe u

namespace TopComb.GraphAsymptotics

/-! ### Finitely generated abelian groups -/

section AbelianGroups

theorem index_range_nsmul_eq_natCard_quotient (M : Type*) [AddCommGroup M] (n : ℕ) :
    (nsmulAddMonoidHom (α := M) n).range.index =
      Nat.card (M ⧸ LinearMap.range (LinearMap.lsmul ℤ M n)) := by
  have h : (nsmulAddMonoidHom (α := M) n).range =
      (LinearMap.range (LinearMap.lsmul ℤ M n)).toAddSubgroup := by
    ext x
    simp [AddMonoidHom.mem_range]
  rw [h]
  rfl

theorem index_range_nsmul_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (n : ℕ) : (nsmulAddMonoidHom (α := A) n).range.index =
      (nsmulAddMonoidHom (α := B) n).range.index := by
  rw [← AddSubgroup.index_map_equiv _ e]
  congr 1
  ext x
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
  exact ⟨fun ⟨_, ⟨y, rfl⟩, h⟩ => ⟨e y, by rw [← h]; exact (map_nsmul e n y).symm⟩,
    fun ⟨y, h⟩ => ⟨n • e.symm y, ⟨_, rfl⟩, by
      rw [← h]; exact (map_nsmul e n _).trans (by rw [e.apply_symm_apply])⟩⟩

/-- The index of the subgroup of the multiples of `n` in a finitely generated abelian group `M` is
`n ^ rk M` times the number of the elements `x` of `M` with `n x = 0`. -/
theorem index_range_nsmul (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] (n : ℕ) [NeZero n] :
    (nsmulAddMonoidHom (α := M) n).range.index =
      n ^ finrank ℤ M * Nat.card {x : M // n • x = 0} := by
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.1 inferInstance
  obtain ⟨d, ι, _, q, hq, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod M
  have (i : ι) : NeZero (q i ^ e i) := ⟨pow_ne_zero _ (hq i).ne_zero⟩
  set N := DirectSum ι fun i => ZMod (q i ^ e i)
  have : Finite N :=
    Finite.of_equiv _ (DirectSum.addEquivProd fun i => ZMod (q i ^ e i)).symm.toEquiv
  have h1 : (nsmulAddMonoidHom (α := (Fin d →₀ ℤ) × N) n).range =
      (nsmulAddMonoidHom (α := Fin d →₀ ℤ) n).range.prod (nsmulAddMonoidHom (α := N) n).range := by
    rw [← AddMonoidHom.range_prodMap]
    rfl
  have h2 : finrank ℤ M = d := by
    have h3 : LinearMap.ker (LinearMap.fst ℤ (Fin d →₀ ℤ) N) ≤ Submodule.torsion ℤ _ := by
      rintro ⟨x, y⟩ hx
      obtain rfl : x = 0 := hx
      obtain ⟨m, hm, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (isOfFinAddOrder_of_finite y)
      refine (Submodule.mem_torsion_iff _).2 ⟨⟨m, mem_nonZeroDivisors_of_ne_zero (by omega)⟩, ?_⟩
      exact Prod.ext (smul_zero _) ((natCast_zsmul y m).trans hy)
    rw [f.toIntLinearEquiv.finrank_eq, ← finrank_quotient_eq_of_le_torsion h3,
      ((LinearMap.fst ℤ (Fin d →₀ ℤ) N).quotKerEquivOfSurjective
        LinearMap.fst_surjective).finrank_eq]
    simp
  have h4 : Nat.card {x : M // n • x = 0} = Nat.card (nsmulAddMonoidHom (α := N) n).ker := by
    refine Nat.card_congr
      { toFun := fun x => ⟨(f x.1).2, ?_⟩
        invFun := fun y => ⟨f.symm (0, y.1), ?_⟩
        left_inv := fun x => Subtype.ext (f.injective ?_)
        right_inv := fun y => Subtype.ext ?_ }
    · have h := congrArg (fun z => (f z).2) x.2
      simpa using h
    · rw [← map_nsmul, Prod.smul_mk, smul_zero, show n • y.1 = 0 from y.2]
      exact map_zero _
    · have h := congrArg (fun z => (f z).1) x.2
      have h5 : n • (f x.1).1 = 0 := by simpa using h
      have h6 := (smul_eq_zero.1 h5).resolve_left (NeZero.ne n)
      rw [f.apply_symm_apply]
      exact Prod.ext h6.symm rfl
    · simp
  rw [index_range_nsmul_congr f, h1, AddSubgroup.index_prod, index_range_nsmul_eq_natCard_quotient,
    ModN.natCard_eq, AddSubgroup.index_range, h2, h4]
  simp

/-- **The order of `M / n`** for a finitely generated abelian group `M` is `n ^ rk M` times the
number of the elements `x` of `M` with `n x = 0`. -/
theorem natCard_quotient_range_lsmul (M : Type*) [AddCommGroup M] [m : Module ℤ M]
    [Module.Finite ℤ M] (n : ℕ) [NeZero n] :
    Nat.card (M ⧸ LinearMap.range (LinearMap.lsmul ℤ M n)) =
      n ^ finrank ℤ M * Nat.card {x : M // n • x = 0} := by
  obtain rfl : m = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  exact (index_range_nsmul_eq_natCard_quotient M n).symm.trans (index_range_nsmul M n)

/-- The order of a finite abelian group with `p x = 0` for all `x` is a power of the prime `p`. -/
theorem exists_natCard_eq_pow_of_nsmul_eq_zero (T : Type*) [AddCommGroup T] [Finite T] (p : ℕ)
    [Fact p.Prime] (hT : ∀ x : T, p • x = 0) : ∃ t, Nat.card T = p ^ t := by
  exact (IsPGroup.iff_card (G := Multiplicative T)).1 fun x => ⟨1, by
    rw [pow_one]
    exact hT x.toAdd⟩

/-- For a prime `p`, the number of the elements `x` with `p x = 0` of a finitely generated abelian
group is a power of `p`. -/
theorem exists_natCard_torsion_eq_pow (M : Type*) [AddCommGroup M] [m : Module ℤ M]
    [Module.Finite ℤ M] (p : ℕ) [Fact p.Prime] : ∃ t, Nat.card {x : M // p • x = 0} = p ^ t := by
  obtain rfl : m = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let T := (nsmulAddMonoidHom (α := M) p).ker
  have hT (x : T) : p • x = 0 := Subtype.ext x.2
  have h : Module.IsTorsion ℤ T := fun x =>
    ⟨⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero hp⟩, (natCast_zsmul x p).trans (hT x)⟩
  have : Module.Finite ℤ T :=
    Module.Finite.of_injective T.subtype.toIntLinearMap T.subtype_injective
  have : Finite T := Module.finite_of_fg_torsion T h
  exact exists_natCard_eq_pow_of_nsmul_eq_zero T p hT

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [i : Module ℤ A] [j : Module ℤ B]

include i j

theorem finite_int_of_addEquiv [Module.Finite ℤ A] (e : A ≃+ B) : Module.Finite ℤ B := by
  obtain rfl : i = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain rfl : j = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  exact .equiv e.toIntLinearEquiv

end AbelianGroups

/-- If `t = o(s)` and `s` tends to infinity, then `b ^ t = o(b ^ s)` for every `b > 1`. -/
theorem isLittleO_pow_of_isLittleO {b : ℝ} (hb : 1 < b) {t s : ℕ → ℕ}
    (h : (fun k => (t k : ℝ)) =o[atTop] fun k => (s k : ℝ)) (hs : Tendsto s atTop atTop) :
    (fun k => b ^ t k) =o[atTop] fun k => b ^ s k := by
  have h1 : ∀ᶠ k in atTop, 2 * t k ≤ s k := by
    filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hk
    exact_mod_cast (by linarith : (2 : ℝ) * t k ≤ s k)
  have h2 : Tendsto (fun k => s k - t k) atTop atTop := by
    rw [tendsto_atTop]
    intro c
    filter_upwards [h1, hs.eventually_ge_atTop (2 * c)] with k hk hk'
    omega
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [h1, ((tendsto_pow_atTop_atTop_of_one_lt hb).comp h2).eventually_ge_atTop c⁻¹]
    with k hk hk'
  have hb0 := zero_lt_one.trans hb
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← Nat.sub_add_cancel (by omega : t k ≤ s k), pow_add, ← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) ((inv_le_iff_one_le_mul₀' hc).1 hk')

/-! ### Universal coefficients -/

section Coefficients

variable (X : Type u) [TopologicalSpace X] (i : ℕ)

/-- The singular homology `H_i(X; ℤ)` of a space. -/
abbrev integralHomology : ModuleCat.{u} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) i).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of X)

/-- The homology with coefficients in a commutative ring `R` does not depend on whether `R` is
regarded as an `R`-module or as an abelian group. -/
theorem nonempty_homologyRestrictEquiv (R : Type u) [CommRing R] [m : Module ℤ R] :
    Nonempty (((singularHomologyFunctor (ModuleCat.{u} R) i).obj (ModuleCat.of R R)).obj
      (TopCat.of X) ≃+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) i).obj
        (ModuleCat.of ℤ R)).obj (TopCat.of X)) := by
  obtain rfl : m = (Ring.toIntAlgebra R).toModule := Subsingleton.elim _ _
  exact ⟨(((CategoryTheory.Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{u} (algebraMap ℤ R)) (ModuleCat.of R R) i).app (TopCat.of X)) ≪≫
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) i).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := R) R)).app
        (TopCat.of X)).toLinearEquiv.toAddEquiv⟩

/-- **The integral homology** of a space of finite CW type is finitely generated. -/
instance finite_integralHomology [FiniteCWType X] : Module.Finite ℤ (integralHomology X i) := by
  have : IsNoetherianRing (ULift.{u} ℤ) :=
    isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have := finite_singularHomology_of_finiteCWType X
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) i
  obtain ⟨e⟩ := nonempty_homologyRestrictEquiv X i (ULift.{u} ℤ)
  have := Module.Finite.trans (R := ℤ) (ULift.{u} ℤ)
    (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) i).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X))
  exact finite_int_of_addEquiv e

/-- The rank of the homology with coefficients in a commutative ring `Z` is the dimension of the
homology with coefficients in `Q`, if `Z` is a subring of the field `Q` and `Q` is its field of
fractions. -/
theorem finrank_homology_fractionRing (Z Q : Type u) [CommRing Z] [Field Q]
    (f : Z →+* Q) (hf : Function.Injective f) (hs : ∀ z, ∃ a b, z = f a / f b) :
    finrank Z (((singularHomologyFunctor (ModuleCat.{u} Z) i).obj (ModuleCat.of Z Z)).obj
      (TopCat.of X)) = finrank Q (((singularHomologyFunctor (ModuleCat.{u} Q) i).obj
        (ModuleCat.of Q Q)).obj (TopCat.of X)) := by
  let _ := f.toAlgebra
  have : FaithfulSMul Z Q := (faithfulSMul_iff_algebraMap_injective Z Q).2 hf
  have : IsFractionRing Z Q := IsFractionRing.of_field Z Q hs
  have hflat : f.Flat := IsLocalization.flat _ (nonZeroDivisors Z)
  let F : ModuleCat.{u} Z ⥤ ModuleCat.{u} Q := ModuleCat.extendScalars.{u, u, u} f
  have : Limits.PreservesFiniteLimits F :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let H := ((singularHomologyFunctor (ModuleCat.{u} Z) i).obj (ModuleCat.of Z Z)).obj (TopCat.of X)
  let e₀ : F.obj (ModuleCat.of Z Z) ≅ ModuleCat.of Q Q :=
    (TensorProduct.AlgebraTensorModule.rid Z Q Q).toModuleIso
  let e₁ := (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F
    (ModuleCat.of Z Z) i).app (TopCat.of X)
  let e₂ := ((singularHomologyFunctor (ModuleCat.{u} Q) i).mapIso e₀).app (TopCat.of X)
  have h1 := (e₁ ≪≫ e₂).toLinearEquiv.finrank_eq
  have h2 := IsLocalizedModule.finrank_eq (nonZeroDivisors Z)
    (TensorProduct.mk Z Q H 1) le_rfl
  have h3 := IsLocalization.finrank_eq (N := TensorProduct Z Q H) Q (nonZeroDivisors Z) le_rfl
  exact (h2.symm.trans h3.symm).trans h1

/-- **The rank of `H_i(X; ℤ)` is the dimension of `H_i(X; ℚ)`.** -/
theorem finrank_integralHomology :
    finrank ℤ (integralHomology X i) = finrank (ULift.{u} ℚ)
      (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℚ)) i).obj
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).obj (TopCat.of X)) := by
  let Z := ULift.{u} ℤ
  let Q := ULift.{u} ℚ
  let f : Z →+* Q := (Int.castRingHom Q).comp ULift.ringEquiv.toRingHom
  have hf (a : Z) : (f a).down = a.down := ULift.down_intCast _
  rw [← finrank_homology_fractionRing X i Z Q f
    (fun a b h => ULift.down_injective (Int.cast_injective (α := ℚ) (by rw [← hf, ← hf, h])))
    fun z => ⟨⟨z.down.num⟩, ⟨z.down.den⟩, ULift.down_injective (by
      rw [ULift.div_down, hf, hf]
      exact (Rat.num_div_den z.down).symm)⟩]
  obtain ⟨e⟩ := nonempty_homologyRestrictEquiv X i Z
  refine (congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (R := Z) (R' := ℤ) ULift.down e
    ULift.down_bijective fun r m => ?_)).symm
  have h : r = ((r.down : ℤ) : Z) := ULift.down_injective (ULift.down_intCast.{0, u} _).symm
  conv_lhs => rw [h, Int.cast_smul_eq_zsmul]
  exact (map_zsmul e _ _).trans (int_smul_eq_zsmul _ _ _).symm

variable [FiniteCWType X] (p : ℕ) [Fact p.Prime]

/-- The group `H_i(X; ℤ) / p` embeds into `H_i(X; ℤ/p)`. This is the inequality of the orders. -/
theorem natCard_quotient_integralHomology_le :
    Nat.card (integralHomology X i ⧸
      LinearMap.range (LinearMap.lsmul ℤ (integralHomology X i) p)) ≤
    p ^ finrank (ULift.{u} (ZMod p))
      (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod p))) i).obj
        (ModuleCat.of (ULift.{u} (ZMod p)) (ULift.{u} (ZMod p)))).obj (TopCat.of X)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := finite_singularHomology_of_finiteCWType X
    (ModuleCat.of (ULift.{u} (ZMod p)) (ULift.{u} (ZMod p))) i
  have h1 := natCard_eq_pow_finrank (K := ULift.{u} (ZMod p))
    (V := ((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod p))) i).obj
        (ModuleCat.of (ULift.{u} (ZMod p)) (ULift.{u} (ZMod p)))).obj (TopCat.of X))
  rw [Nat.card_congr (Equiv.ulift : ULift.{u} (ZMod p) ≃ ZMod p), Nat.card_zmod] at h1
  have : Finite (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod p))) i).obj
        (ModuleCat.of (ULift.{u} (ZMod p)) (ULift.{u} (ZMod p)))).obj (TopCat.of X)) :=
    Module.finite_of_finite (ULift.{u} (ZMod p))
  obtain ⟨e⟩ := nonempty_homologyRestrictEquiv X i (ULift.{u} (ZMod p))
  have h2 := ((TopCat.of X).singularHomology_exact_coefficient₂
    (zmodCoefficientSequence_shortExact.{u} p) i).moduleCat_range_eq_ker
  let g := (((TopCat.of X).singularChainComplexCoefficientShortComplex
      (zmodCoefficientSequence.{u} p)).map (HomologicalComplex.homologyFunctor _ _ i)).g.hom
  have h3 : LinearMap.range (LinearMap.lsmul ℤ (integralHomology X i) p) = LinearMap.ker g :=
    (congrArg LinearMap.range (TopCat.singularHomologyFunctor_map_zmodCoefficientSequence_f_app
      (TopCat.of X) p i)).symm.trans h2
  have : Finite (((singularHomologyFunctor (ModuleCat.{u} ℤ) i).obj
    (ModuleCat.of ℤ (ULift.{u} (ZMod p)))).obj (TopCat.of X)) := .of_equiv _ e.toEquiv
  rw [← h1, Nat.card_congr e.toEquiv, h3]
  exact Nat.card_le_card_of_injective (fun x => (g.quotKerEquivRange x).1)
    (Subtype.val_injective.comp g.quotKerEquivRange.injective)

/-- **The torsion of the integral homology and the Betti numbers.** For a space `X` of finite CW
type and a prime `p`, the number of the elements `x` of `H_i(X; ℤ)` with `p x = 0` is at most
`p ^ (b - b')`, where `b` is the Betti number over the field with `p` elements and `b'` is the
rational Betti number. -/
theorem pow_finrank_mul_natCard_torsion_le :
    p ^ finrank (ULift.{u} ℚ) (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℚ)) i).obj
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).obj (TopCat.of X)) *
      Nat.card {x : integralHomology X i // p • x = 0} ≤
    p ^ finrank (ULift.{u} (ZMod p))
      (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod p))) i).obj
        (ModuleCat.of (ULift.{u} (ZMod p)) (ULift.{u} (ZMod p)))).obj (TopCat.of X)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← finrank_integralHomology, ← natCard_quotient_range_lsmul]
  exact natCard_quotient_integralHomology_le X i p

end Coefficients

end TopComb.GraphAsymptotics

/-! ### Graphs -/

namespace TopComb.Multigraph

open TopComb.GraphAsymptotics

variable {V E : Type u} [Fintype V] [Finite E] (Γ : Multigraph V E) [ConnectedSpace Γ.Realization]
  [Nonempty E]

/-- The spaces of ordered points on a connected finite graph have finite CW type. -/
theorem finiteCWType_orderedConfiguration (k : ℕ) :
    FiniteCWType (OrderedConfiguration Γ.Realization k) := by
  let _ := Fintype.ofFinite E
  obtain ⟨e⟩ := nonempty_homotopyEquiv_orderComplex_labelPart (fun v => Γ.degree_ne_zero v) k
  exact e.finiteCWType

/-- **The torsion of the integral homology**, Corollary 1.8 of arXiv:2510.00201 for the elements of
order dividing `p`. Let `Γ` be a connected finite graph that is not a circle, let `Λ^i > 0`, and let
`p` be a prime. Then the number of the elements `x` of `H_i(F_k(Γ); ℤ)` with `p x = 0` is
`p ^ t(k)`, where `t(k)` is `o(k ^ (Λ^i - 1) * k!)`. The statement is for the elements of order
dividing `p`, not for the elements whose order is a higher power of `p`. -/
theorem exists_isLittleO_natCard_torsion (hc : ∃ v, Γ.degree v ≠ 2) (i : ℕ)
    (hi : 0 < Γ.maxInessential i) (p : ℕ) [Fact p.Prime] :
    ∃ t : ℕ → ℕ, (∀ k, Nat.card {x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) i).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of (OrderedConfiguration Γ.Realization k)) //
          p • x = 0} = p ^ t k) ∧
      (fun k => (t k : ℝ)) =o[atTop] fun k => (k : ℝ) ^ (Γ.maxInessential i - 1) * k ! := by
  have := Γ.finiteCWType_orderedConfiguration
  choose t ht using fun k => exists_natCard_torsion_eq_pow
    (integralHomology (OrderedConfiguration Γ.Realization k) i) p
  refine ⟨t, ht, ?_⟩
  have h1 (k) : bettiConf (ULift.{u} ℚ) Γ i k + t k ≤ bettiConf (ULift.{u} (ZMod p)) Γ i k := by
    have h := pow_finrank_mul_natCard_torsion_le (OrderedConfiguration Γ.Realization k) i p
    rw [ht k, ← pow_add] at h
    exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 h
  have h2 := (isLittleO_bettiConf_sub_mapWordCount (ULift.{u} (ZMod p)) Γ hc i hi).sub
    (isLittleO_bettiConf_sub_mapWordCount (ULift.{u} ℚ) Γ hc i hi)
  refine IsBigO.trans_isLittleO (.of_bound 1 (.of_forall fun k => ?_)) h2
  have h3 : (bettiConf (ULift.{u} ℚ) Γ i k : ℝ) + t k ≤ bettiConf (ULift.{u} (ZMod p)) Γ i k :=
    mod_cast h1 k
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), sub_sub_sub_cancel_right]
  exact (le_sub_iff_add_le'.2 h3).trans (le_abs_self _)

/-- **The number of the elements of order dividing `p`** in `H_i(F_k(Γ); ℤ)` is
`o(p ^ (k ^ (Λ^i - 1) * k!))`, for a connected finite graph `Γ` that is not a circle, `Λ^i > 0` and
a prime `p`. See Corollary 1.8 of arXiv:2510.00201; the stronger form in terms of the exponents is
`exists_isLittleO_natCard_torsion`. -/
theorem isLittleO_natCard_torsion (hc : ∃ v, Γ.degree v ≠ 2) (i : ℕ)
    (hi : 0 < Γ.maxInessential i) (p : ℕ) [Fact p.Prime] :
    (fun k => (Nat.card {x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) i).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of (OrderedConfiguration Γ.Realization k)) //
          p • x = 0} : ℝ)) =o[atTop] fun k => (p : ℝ) ^ (k ^ (Γ.maxInessential i - 1) * k !) := by
  obtain ⟨t, ht, h⟩ := Γ.exists_isLittleO_natCard_torsion hc i hi p
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  simp_rw [ht, Nat.cast_pow]
  refine isLittleO_pow_of_isLittleO hp (by simpa only [Nat.cast_mul, Nat.cast_pow] using h)
    (tendsto_atTop_mono' _ ?_ tendsto_id)
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (Nat.self_le_factorial k).trans (Nat.le_mul_of_pos_left _ (by positivity))

end TopComb.Multigraph
