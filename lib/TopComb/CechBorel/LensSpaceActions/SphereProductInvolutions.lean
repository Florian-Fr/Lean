module

public import TopComb.CechBorel.FixedPointExercises.ComplexProjectiveCohomology
public import TopComb.CechBorel.FixedPointExercises.RealProjectiveCohomology
public import TopComb.CechBorel.FixedPointExercises.SphereProductProjective
public import TopComb.CechBorel.ProjectiveFourAction
public import TopComb.TransformationGroups.BrieskornRoundSphere

/-!
# Involutions on `S³ × S⁵` with fixed point set a projective 3-space

Let `ℤ₂ = {1, T}` act on a finitistic space `X` with the mod 2 cohomology ring of `S³ × S⁵`, such
that the fixed point set `F` has the mod 2 cohomology ring of `ℝP³`.

* `CechBorel.exists_lift_sq_one_eq`: if `Sq²` is zero on `Ȟ³(X; ℤ₂)`, then there is a class
  `α ∈ Ȟ³_G(X; ℤ₂)` with nonzero restriction to the fibre and `Sq¹ α = t α`.
* `CechBorel.exists_smul_ne_of_fixedPoints_projective`: if furthermore `Ȟ⁴(X; ℤ) = 0`, then `T^*` is
  not the identity of `Ȟ³(X; ℤ)`.
* `CechBorel.involution_sphereProduct_projective` (Exercise VII.13): if `T` is an involution on
  `S³ × S⁵` with `F ≅ ℝP³`, then `T^*` is not the identity of `H³(S³ × S⁵; ℤ)`.

**Proof.** Let `x` generate `Ȟ¹(F; ℤ₂)` and let `α` be a lift of the generator of degree three. It
can be chosen with the restriction `c₁ t² x + c₂ t x² + c₃ x³` to `F`. There are `d₁, d₂ ∈ ℤ₂` such
that `Sq¹ α = d₁ t α`, since `Ȟⁱ(X; ℤ₂) = 0` for `i = 1, 2, 4`, and such that `Sq² α` restricts to
`d₂ t² (c₁ t² x + c₂ t x² + c₃ x³)`, since `Sq² = 0` on `Ȟ³(X; ℤ₂)`. For `d₁ = 0` the comparison of
the components gives `c₁ = c₂ = 0`. Then the product of `α` and of a lift of the generator of degree
five restricts to zero on `F`, although it restricts to the generator of degree eight on the fibre,
which is a contradiction. So `d₁ = 1`, and as in Theorem VII.3.3 there is a class `y ∈ Ȟ³(X; ℤ₄)`
with `T^*y = -y` and `2y ≠ 0`. It is the reduction of an integral class.

The hypothesis on `Sq²` holds for `S³ × S⁵`, where the generator of degree three comes from `S³`. It
does not hold for `SU(3)`, which has the cohomology ring of `S³ × S⁵`; the complex conjugation of
`SU(3)` has the fixed point set `SO(3) ≅ ℝP³` and is the identity on `H³(SU(3); ℤ)`.

This is Exercise VII.13 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 430.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module DirectSum TopComb.Smith TopComb.Cech
open scoped Pointwise TensorProduct

universe u v

namespace TopComb

namespace Cech

/-- **Degrees in which a product of two spheres has no cohomology**: `Ȟⁱ(Sⁿ × Sᵐ; R) = 0` for
`i ≠ 0, n, m, n + m`, if `Ȟ^*(Sᵐ; R)` is flat over `R`. -/
theorem subsingleton_cohomology_spheres (R : Type) [CommRing R] {n m i : ℕ}
    [Module.Flat R (⨁ j, RelCohomology R
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ∅ j)]
    (h0 : i ≠ 0) (hn : i ≠ n) (hm : i ≠ m) (hnm : i ≠ n + m) :
    Subsingleton (CohomologyGroup R (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) i) := by
  have hb := bijective_crossMap_sphere R (n + 1)
    (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) isClosed_empty
  have hz : DirectSum.component R ℕ _ i ∘ₗ crossMap R
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) = 0 := by
    refine tensor_total_ext fun i' j' a b => ?_
    by_cases hi : i' = 0 ∨ i' = n
    · by_cases hj : j' = 0 ∨ j' = m
      · refine (congrArg (DirectSum.component R ℕ _ i) (absLhMap_lof _ _ i' j' a b)).trans ?_
        exact DirectSum.of_eq_of_ne _ _ _ (by omega)
      · push Not at hj
        have : Subsingleton (RelCohomology R
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ∅ j') :=
            subsingleton_cohomology_sphere _ finrank_euclideanSpace_fin hj.1 hj.2
        rw [Subsingleton.elim b 0, map_zero, TensorProduct.tmul_zero, map_zero, map_zero]
    · push Not at hi
      have : Subsingleton (RelCohomology R
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∅ i') :=
          subsingleton_cohomology_sphere _ finrank_euclideanSpace_fin hi.1 hi.2
      rw [Subsingleton.elim a 0, map_zero, TensorProduct.zero_tmul, map_zero, map_zero]
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨t, ht⟩ := hb.2 (DirectSum.lof R ℕ _ i x)
  have h1 := LinearMap.congr_fun hz t
  rw [LinearMap.comp_apply, ht] at h1
  exact (DirectSum.of_eq_same i x).symm.trans h1

/-- `Sqᵏ` is zero on `Ȟⁿ(Sⁿ × Sᵐ; ℤ₂)` for `k ≥ 1`, `1 ≤ n < m`: the generator of `Ȟⁿ` is the
image of a class of `Sⁿ`. -/
theorem sq_spheres_eq_zero {n m k N : ℕ} (hn : 1 ≤ n) (hnm : n < m) (hk : 1 ≤ k) (h : k + n = N) :
    Cech.sq (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) k n N h = 0 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let S' := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  obtain ⟨y⟩ : Nonempty S' := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hf : Continuous (Prod.fst : S × S' → S) := continuous_fst
  have hs : Continuous fun x : S => ((x, y) : S × S') := by fun_prop
  have hinj : Function.Injective (groupMap (R := ZMod 2) hf n) :=
    Function.LeftInverse.injective (g := groupMap (R := ZMod 2) hs n) fun x =>
      (groupMap_comp hs hf continuous_id x).symm.trans (groupMap_id continuous_id x)
  have h2 := (isCohomologySphereProduct_spheres 2 n m).finrank_eq n
  rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
    at h2
  have := h2.1
  have : FiniteDimensional (ZMod 2) (CohomologyGroup (ZMod 2) S n) :=
    FiniteDimensional.of_injective _ hinj
  have h1 : Module.finrank (ZMod 2) (CohomologyGroup (ZMod 2) S n) = 1 := by
    have h3 := (isModCohomologySphere_sphere 2 finrank_euclideanSpace_fin (by omega) :
      IsModCohomologySphere 2 S n) n
    rw [rankENat_eq_finrank (M := CohomologyGroup (ZMod 2) S n), ite_eq_right (by omega),
      ite_eq_left rfl, zero_add] at h3
    exact_mod_cast h3
  have hsur : Function.Surjective (groupMap (R := ZMod 2) hf n) := by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h1.trans h2.2.symm)).1 hinj
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨u, rfl⟩ := hsur x
  have h3 : Subsingleton (CohomologyGroup (ZMod 2) S N) :=
    subsingleton_cohomology_sphere _ finrank_euclideanSpace_fin (by omega) (by omega)
  refine (cohomologyMap_sq hf (Set.empty_subset _) k n N h u).symm.trans ?_
  exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

section Integers

attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra
  instMulActionIntOfSubtractionMonoid instSMulWithZeroInt AddGroup.intSMulWithZero

/-- `Ȟ⁴(S³ × S⁵; ℤ) = 0`. -/
theorem subsingleton_cohomology_four_int :
    Subsingleton (CohomologyGroup ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (5 + 1))) 1) 4) := by
  have hfree : ∀ j, Module.Free ℤ
      (CohomologyGroup ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (5 + 1))) 1) j) := fun j =>
    .of_equiv (isIntCohomologySphere_sphere (E := EuclideanSpace ℝ (Fin (5 + 1))) (m := 5)
      (by norm_num) (by simp) j).some.symm
  have hflat : Module.Flat ℤ (⨁ j, RelCohomology ℤ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (5 + 1))) 1) ∅ j) :=
    @Module.Flat.of_free ℤ (CohomologyRing ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (5 + 1))) 1))
      _ _ _ (Module.Free.directSum ℤ _)
  exact subsingleton_cohomology_spheres ℤ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Integers

end Cech

namespace CechBorel

attribute [local instance] fixedAction

section Lift

variable {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X] [ParacompactSpace X] (hX : Finitistic X)

/-- The component of degree `l` of the restriction to the fixed point set with `t = 1`, for classes
of degree `n`. -/
def evalComp (W : ClassifyingGenerators.{u} 2 G) (l n : ℕ) : BorelGroup 2 G X n →ₗ[ZMod 2]
    Cech.CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X) l :=
  DirectSum.component (ZMod 2) ℕ _ l ∘ₗ fixedEval W hG X ∘ₗ
    DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G X) n

omit [ContinuousConstSMul G X] [ParacompactSpace X] in
theorem evalComp_apply (W : ClassifyingGenerators.{u} 2 G) (l n : ℕ) (z : BorelGroup 2 G X n) :
    evalComp hG W l n z = fixedEval W hG X (DirectSum.of (BorelGroup 2 G X) n z) l := rfl

omit [ContinuousConstSMul G X] [ParacompactSpace X] in
/-- The components of a Steenrod square, see `CechBorel.fixedCoord_sq`. -/
theorem evalComp_sq (W : ClassifyingGenerators.{u} 2 G) {k n m : ℕ} (hm : k + n = m) (l : ℕ)
    (z : BorelGroup 2 G X n) :
    evalComp hG W l m ((sq Set.univ (∅ : Set X) k n m hm).hom z) = ∑ i ∈ Finset.range (k + 1),
      if h : i ≤ l then ((n - (l - i)).choose (k - i) : ZMod 2) •
        (Cech.sq (∅ : Set (MulAction.fixedPoints G X)) i (l - i) l (Nat.add_sub_of_le h)).hom
          (evalComp hG W (l - i) n z)
      else 0 := by
  have e : ∀ l n z, evalComp hG W l n z = fixedCoord (A := (∅ : Set X)) W hG l n z := fun l n z =>
    (fixedCoord_eq_fixedEval W hG l n z).symm
  simp only [e]
  exact fixedCoord_sq W hG hm l z

omit [ParacompactSpace X] in
/-- **Lifts without component of degree zero**: let the fixed point set be connected. A class of
positive degree that lifts has a lift without component of degree zero on the fixed point set. -/
theorem exists_lift_evalComp_zero (W : ClassifyingGenerators.{u} 2 G)
    [ConnectedSpace (MulAction.fixedPoints G X)] {n : ℕ} (hn : 0 < n) (z : BorelGroup 2 G X n) :
    ∃ z' : BorelGroup 2 G X n, (toCech (G := G) (∅ : Set X) (Fp.{u} 2) n).hom z' =
      (toCech (G := G) (∅ : Set X) (Fp.{u} 2) n).hom z ∧ evalComp hG W 0 n z' = 0 := by
  obtain ⟨c, hc⟩ := exists_smul_one_eq_of_connectedSpace (k := ZMod 2) (evalComp hG W 0 n z)
  refine ⟨z - c • wAct W n 0 borelOne, ?_, ?_⟩
  · rw [map_sub, map_smul, toCech_wAct W hG (fun g => smul_empty_subset g) hn, smul_zero, sub_zero]
  · have h1 : evalComp hG W 0 n (wAct W n 0 borelOne) =
        Cech.one PUnit.{1} (MulAction.fixedPoints G X) (ZMod 2) := by
      rw [evalComp_apply, fixedEval_wAct W hG (Nat.zero_le n)]
      refine (congrArg (fun x : Cech.CohomologyRing (ZMod 2) (MulAction.fixedPoints G X) => x 0)
        (fixedEval_one W hG)).trans ?_
      exact DirectSum.of_eq_same
        (β := Cech.CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) 0 (Cech.one PUnit.{1} _ _)
    rw [map_sub, map_smul, h1]
    exact sub_eq_zero.2 hc.symm

include hG hX in
/-- **The Bockstein operation on the lifted class** (see the text at the beginning of the file): let
`X` have the mod 2 cohomology ring of `S³ × S⁵` and `F` that of `ℝP³`, and let `Sq²` be zero on
`Ȟ³(X; ℤ₂)`. Then there is a class `α ∈ Ȟ³_G(X; ℤ₂)` with nonzero restriction to the fibre and
`Sq¹ α = t α`. -/
theorem exists_lift_sq_one_eq (W : ClassifyingGenerators.{u} 2 G)
    (h : IsCohomologySphereProduct (ZMod 2) X 3 5)
    (hF : IsCohomologyProjectiveSpace (ZMod 2) (MulAction.fixedPoints G X) 3 1)
    (hSq : Cech.sq (∅ : Set X) 2 3 5 rfl = 0) :
    ∃ α : BorelGroup 2 G X 3, (toCech (G := G) (∅ : Set X) (Fp.{u} 2) 3).hom α ≠ 0 ∧
      (sq Set.univ (∅ : Set X) 1 3 4 rfl).hom α = wAct W 4 3 α := by
  have hN := fun i (hi : i > 3 + 5) => h.subsingleton hi
  have hfX := fun i => (h.finrank_eq i).1
  have dF := hF.hasDegrees le_rfl
  have hF0 : ∀ i, 3 < i → Subsingleton
      (Cech.CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X) i) := fun i hi =>
    dF.subsingleton (i := i) fun h => by
      obtain ⟨j, hj, h⟩ := Multiset.mem_map.1 h
      have := Multiset.mem_range.1 hj
      omega
  have : Nonempty (MulAction.fixedPoints G X) := dF.nonempty (by simp)
  have : PreconnectedSpace (MulAction.fixedPoints G X) := dF.preconnectedSpace (by simp)
  have : ConnectedSpace (MulAction.fixedPoints G X) := { toNonempty := inferInstance }
  have hone : Cech.one PUnit.{1} (MulAction.fixedPoints G X) (ZMod 2) ≠ 0 := one_ne_zero_of_nonempty
  have hsqF := (hF.low_degrees (by norm_num) le_rfl le_rfl le_rfl).2
  have hT : TotallyNonhomologous (G := G) 2 (∅ : Set X) := by
    refine (sum_finrank_fixed_eq_iff 2 hG _ isClosed_empty (smul_empty_subset (G := G)) hX (3 + 5)
      hN).1 (Eq.trans ?_ h.totalRank_eq.symm)
    refine (Finset.sum_congr rfl fun i _ => (dF i).2).trans ?_
    decide
  obtain ⟨a, b, hb, -, -⟩ := h
  have hab0 : ringCup (rfl : 3 + 5 = 8) a b ≠ 0 := fun h0 => by
    have e := congrFun (hb.1 (a₁ := ![0, 0, 0, 1]) (a₂ := 0) (by
      simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.zero_apply, zero_smul, add_zero, zero_add,
        one_smul]
      rw [of_mul_of_eq rfl, h0, map_zero])) 3
    exact one_ne_zero e
  obtain ⟨α₀, hα₀⟩ := hT 3 a
  obtain ⟨β₀, hβ₀⟩ := hT 5 b
  obtain ⟨α, hα, a0⟩ := exists_lift_evalComp_zero hG W (by norm_num) α₀
  obtain ⟨β, hβ, b0⟩ := exists_lift_evalComp_zero hG W (by norm_num) β₀
  rw [hα₀] at hα
  rw [hβ₀] at hβ
  have ha0 : a ≠ 0 := fun h0 => hab0 (by rw [h0, map_zero, LinearMap.zero_apply])
  let φ : ∀ k, BorelGroup 2 G X k →ₗ[ZMod 2]
      Cech.CohomologyRing (ZMod 2) (MulAction.fixedPoints G X) :=
    fun k => fixedEval W hG X ∘ₗ DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G X) k
  have hφ1 : φ 0 borelOne = 1 := fixedEval_one W hG
  have hφw : ∀ {k j : ℕ}, j ≤ k → ∀ z, φ k (wAct W k j z) = φ j z := fun h z =>
    fixedEval_wAct W hG h z
  have hφm : ∀ {i j k : ℕ} (h : i + j = k) x y, φ k (borelCup h x y) = φ i x * φ j y :=
    fun h x y => (congrArg _ (borelOf_mul_of_eq h x y).symm).trans (fixedEval_mul W hG _ _)
  have hinj : ∀ {k : ℕ} {z : BorelGroup 2 G X k}, φ k z = 0 → z = 0 := fun h =>
    injective_fixedEval W hG hX hN hT h
  -- the classes of degree at most four
  have hlow : ∀ z : BorelGroup 2 G X 4, evalComp hG W 0 4 z = 0 →
      ∃ d : ZMod 2, φ 4 z = d • φ 3 α := by
    intro z hz
    have hall : ∀ {k : ℕ} (z : BorelGroup 2 G X k),
        z ∈ ⨅ _ : k ≤ 4, (Submodule.span (ZMod 2) {1, φ 3 α}).comap (φ k) := fun {k} z => by
      refine mem_of_lifts W hG (fun g => smul_empty_subset g)
        (fun k => ⨅ _ : k ≤ 4, (Submodule.span (ZMod 2) {1, φ 3 α}).comap (φ k))
        (fun {k j} hjk z hz => ?_) (fun k x => ?_) z
      · rw [Submodule.mem_iInf] at hz ⊢
        exact fun hk => (congrArg (· ∈ Submodule.span (ZMod 2) {1, φ 3 α}) (hφw hjk z)).mpr
          (hz (hjk.trans hk))
      · refine mem_of_sphereProduct_basis hb (fun k => (⨅ _ : k ≤ 4,
          (Submodule.span (ZMod 2) {1, φ 3 α}).comap (φ k)).map
            (toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom)
          ⟨borelOne, (Submodule.mem_iInf _).2 fun _ => ?_, toCech_borelOne⟩
          ⟨α, (Submodule.mem_iInf _).2 fun _ => Submodule.subset_span (Or.inr rfl), hα⟩
          ⟨β, (Submodule.mem_iInf _).2 fun h => absurd h (by norm_num), hβ⟩
          ⟨borelCup rfl α β, (Submodule.mem_iInf _).2 fun h => absurd h (by norm_num),
            (toCech_borelCup rfl α β).trans (by rw [hα, hβ])⟩ x
        exact Submodule.subset_span (Or.inl hφ1)
    obtain ⟨d₀, d, hd⟩ := Submodule.mem_span_pair.1 ((Submodule.mem_iInf _).1 (hall z) le_rfl)
    have h0 := congrArg (DirectSum.component (ZMod 2) ℕ
      (Cech.CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) 0) hd
    rw [map_add, map_smul, map_smul, show DirectSum.component (ZMod 2) ℕ _ 0 (φ 3 α) = 0 from a0,
      smul_zero, add_zero] at h0
    have h1 := (smul_eq_zero.1 (h0.trans hz)).resolve_right fun h1 =>
      hone ((DirectSum.of_eq_same 0 _).symm.trans h1)
    exact ⟨d, by rw [← hd, h1, zero_smul, zero_add]⟩
  -- the components of the squares of `α`
  have s0 : ∀ l (x : Cech.CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X) l),
      (Cech.sq ∅ 0 l l (Nat.zero_add l)).hom x = x := fun l =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cech.sq_zero l))
  have p0 : evalComp hG W 0 4 ((sq Set.univ (∅ : Set X) 1 3 4 rfl).hom α) = 0 := by
    rw [evalComp_sq, Finset.sum_range_succ, Finset.sum_range_one, dite_eq_left le_rfl,
      dite_eq_right (by norm_num), add_zero]
    exact (congrArg _ ((s0 0 _).trans a0)).trans (smul_zero _)
  have p2 : evalComp hG W 2 4 ((sq Set.univ (∅ : Set X) 1 3 4 rfl).hom α) =
      evalComp hG W 2 3 α + (Cech.sq ∅ 1 1 2 rfl).hom (evalComp hG W 1 3 α) := by
    rw [evalComp_sq, Finset.sum_range_succ, Finset.sum_range_one, dite_eq_left (by norm_num),
      dite_eq_left (by norm_num)]
    exact congrArg₂ (· + ·) ((congrArg₂ (· • ·) (by decide : ((3 - (2 - 0)).choose (1 - 0) :
      ZMod 2) = 1) (s0 2 _)).trans (one_smul _ _)) ((congrArg₂ (· • ·) (by decide :
        ((3 - (2 - 1)).choose (1 - 1) : ZMod 2) = 1) rfl).trans (one_smul _ _))
  have q0 : evalComp hG W 0 5 ((sq Set.univ (∅ : Set X) 2 3 5 rfl).hom α) = 0 := by
    rw [evalComp_sq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      dite_eq_left le_rfl, dite_eq_right (by norm_num), dite_eq_right (by norm_num), add_zero,
      add_zero]
    exact (congrArg _ ((s0 0 _).trans a0)).trans (smul_zero _)
  have q1 : evalComp hG W 1 5 ((sq Set.univ (∅ : Set X) 2 3 5 rfl).hom α) =
      evalComp hG W 1 3 α := by
    rw [evalComp_sq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      dite_eq_left (by norm_num), dite_eq_left le_rfl, dite_eq_right (by norm_num), add_zero]
    refine (congrArg₂ (· + ·) ((congrArg₂ (· • ·) (by decide : ((3 - (1 - 0)).choose (2 - 0) :
      ZMod 2) = 1) (s0 1 _)).trans (one_smul _ _)) ?_).trans (add_zero _)
    exact (congrArg _ ((congrArg (Cech.sq ∅ 1 0 1 rfl).hom a0).trans (map_zero _))).trans
      (smul_zero _)
  have q2 : evalComp hG W 2 5 ((sq Set.univ (∅ : Set X) 2 3 5 rfl).hom α) = 0 := by
    rw [evalComp_sq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      dite_eq_left (by norm_num), dite_eq_left (by norm_num), dite_eq_left le_rfl]
    let add (u v : Cech.CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X) 2) := u + v
    refine (congrArg₂ add (congrArg₂ add ((congrArg₂ (· • ·) (by decide :
      ((3 - (2 - 0)).choose (2 - 0) : ZMod 2) = 0) rfl).trans (zero_smul _ _))
        ((congrArg₂ (· • ·) (by decide : ((3 - (2 - 1)).choose (2 - 1) : ZMod 2) = 0) rfl).trans
          (zero_smul _ _))) ?_).trans ((add_zero _).trans (add_zero _))
    exact (congrArg _ ((congrArg (Cech.sq ∅ 2 0 2 rfl).hom a0).trans (map_zero _))).trans
      (smul_zero _)
  obtain ⟨d₁, h₁⟩ := hlow _ p0
  obtain ⟨y, hy⟩ := exists_eq_wAct_of_toCech_eq_zero hG (fun g => smul_empty_subset g) W (m := 4)
    (z := (sq Set.univ (∅ : Set X) 2 3 5 rfl).hom α) (by
      refine (toCech_sq_apply (A := (∅ : Set X)) 2 3 5 rfl α).trans ?_
      rw [hSq]
      rfl)
  have hy' : φ 5 ((sq Set.univ (∅ : Set X) 2 3 5 rfl).hom α) = φ 4 y := by
    rw [hy, hφw (by norm_num)]
  obtain ⟨d₂, h₂⟩ := hlow y ((congrArg (fun z : Cech.CohomologyRing (ZMod 2)
    (MulAction.fixedPoints G X) => z 0) hy').symm.trans q0)
  have h₁' : ∀ l, evalComp hG W l 4 ((sq Set.univ (∅ : Set X) 1 3 4 rfl).hom α) =
      d₁ • evalComp hG W l 3 α := fun l =>
    (congrArg (DirectSum.component (ZMod 2) ℕ _ l) h₁).trans (map_smul _ _ _)
  have h₂' : ∀ l, evalComp hG W l 5 ((sq Set.univ (∅ : Set X) 2 3 5 rfl).hom α) =
      d₂ • evalComp hG W l 3 α := fun l =>
    (congrArg (DirectSum.component (ZMod 2) ℕ _ l) (hy'.trans h₂)).trans (map_smul _ _ _)
  have h01 : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
  rcases h01 d₁ with rfl | rfl
  · exfalso
    have r1 : evalComp hG W 2 3 α + (Cech.sq ∅ 1 1 2 rfl).hom (evalComp hG W 1 3 α) = 0 :=
      p2.symm.trans ((h₁' 2).trans (zero_smul _ _))
    have hsq0 : (Cech.sq (∅ : Set (MulAction.fixedPoints G X)) 1 1 2 rfl).hom
        (evalComp hG W 1 3 α) = 0 → evalComp hG W 1 3 α = 0 := fun h0 => hsqF _ (by
      rw [of_mul_of_eq (rfl : 1 + 1 = 2), ← Cech.sq_self (rfl : 1 + 1 = 2), h0, map_zero])
    have r2 : evalComp hG W 1 3 α = 0 ∧ evalComp hG W 2 3 α = 0 := by
      rcases h01 d₂ with rfl | rfl
      · have a1 := q1.symm.trans ((h₂' 1).trans (zero_smul _ _))
        rw [a1, map_zero, add_zero] at r1
        exact ⟨a1, r1⟩
      · have a2 := ((one_smul _ _).symm.trans (h₂' 2).symm).trans q2
        rw [a2, zero_add] at r1
        exact ⟨hsq0 r1, a2⟩
    -- the product with the lift of the class of degree five
    have hprod : φ 3 α * φ 5 β = 0 := by
      by_contra hne
      obtain ⟨i, j, hij⟩ := OddPrime.exists_mul_ne_zero hne
      have hi : 3 ≤ i := by
        by_contra hlt
        refine hij ?_
        have : φ 3 α i = 0 := by
          interval_cases i
          exacts [a0, r2.1, r2.2]
        rw [this, map_zero, zero_mul]
      have hj : 1 ≤ j := by
        by_contra hlt
        refine hij ?_
        obtain rfl : j = 0 := by omega
        rw [show φ 5 β 0 = 0 from b0, map_zero, mul_zero]
      have := hF0 (i + j) (by omega)
      exact hij (by rw [of_mul_of_eq rfl, Subsingleton.elim (ringCup _ _ _) 0, map_zero])
    have h8 : borelCup (rfl : 3 + 5 = 8) α β = 0 := hinj ((hφm rfl α β).trans hprod)
    refine hab0 (Eq.trans ?_ ((congrArg (toCech (G := G) (∅ : Set X) (Fp.{u} 2) 8).hom h8).trans
      (map_zero _)))
    rw [← hα, ← hβ]
    exact (toCech_borelCup rfl α β).symm
  · refine ⟨α, fun h0 => ha0 (hα.symm.trans h0), sub_eq_zero.1 (hinj ?_)⟩
    rw [map_sub, h₁, one_smul, hφw (by norm_num), sub_self]

end Lift

section Integral

attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra
  instMulActionIntOfSubtractionMonoid instSMulWithZeroInt AddGroup.intSMulWithZero

/-- **Involutions on `X ∼₂ S³ × S⁵` with `F ∼₂ ℝP³`**: let a group `G` of order two act on a
finitistic space `X` with the mod 2 cohomology ring of `S³ × S⁵` such that the fixed point set has
the mod 2 cohomology ring of `ℝP³`. If `Sq²` is zero on `Ȟ³(X; ℤ₂)` and `Ȟ⁴(X; ℤ) = 0`, then `g ≠ 1`
in `G` does not act trivially on `Ȟ³(X; ℤ)`. -/
theorem exists_smul_ne_of_fixedPoints_projective {G : Type} [Group G] (hG : Nat.card G = 2)
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : Finitistic X)
    (h : IsCohomologySphereProduct (ZMod 2) X 3 5)
    (hF : IsCohomologyProjectiveSpace (ZMod 2) (MulAction.fixedPoints G X) 3 1)
    (hSq : Cech.sq (∅ : Set X) 2 3 5 rfl = 0) (hZ : Subsingleton (Cech.CohomologyGroup ℤ X 4))
    {g : G} (hg : g ≠ 1) :
    ∃ y : Cech.CohomologyGroup ℤ X 3, Cech.groupMap (R := ℤ) (continuous_const_smul g) 3 y ≠ y := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  obtain ⟨α, hα, hsq⟩ := exists_lift_sq_one_eq hG hX W h hF hSq
  have hs : Subsingleton (Cech.CohomologyGroup (ZMod 2) X (1 + 1)) := by
    have h2 := h.finrank_eq 2
    have := h2.1
    exact (finrank_zero_iff (R := ZMod 2)).1 h2.2
  obtain ⟨y, hy, hgy⟩ := exists_four_class hG (W.ne_zero 1) (k := 1) hs rfl (x := α) (e := 1)
    ((hsq.trans (wAct_eq W rfl α)).trans (one_smul _ _).symm) hα (involutionSign hG (-1))
    fun g hg => (involutionSign_apply hG _ hg).trans (ite_eq_right one_ne_zero).symm
  obtain ⟨z, rfl⟩ := surjective_intToFour (X := X) (A := ∅) (n := 3) hZ y
  refine ⟨z, fun hz => hy ?_⟩
  have h1 := hgy g
  rw [involutionSign_apply hG _ hg, Units.val_neg, Units.val_one, neg_smul, one_smul] at h1
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel) (A := (∅ : Set X))
      (B := (∅ : Set X)) (n := 3) (g := intToFour.{u}) (continuous_const_smul g) (fun _ _ => rfl)
        (Set.empty_subset _))) z
  have h3 := (h1.symm.trans h2.symm).trans (congrArg (coefficientMap .rel ∅ intToFour.{u} 3).hom hz)
  rw [two_smul]
  exact neg_eq_iff_add_eq_zero.1 h3

end Integral

/-- **Involutions on `S³ × S⁵` with `F ≅ ℝP³`** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise VII.13, p. 430): if `T` is an involution on `S³ × S⁵` whose fixed point set is
homeomorphic to the real projective 3-space, then `T` acts nontrivially on `H³(S³ × S⁵; ℤ)`. -/
theorem involution_sphereProduct_projective
    {T : Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (5 + 1))) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (5 + 1))) 1}
    (hT : Continuous T) (hTT : Function.Involutive T)
    (hF : Nonempty ({x | T x = x} ≃ₜ TauCeti.RealProjectiveSpace 3)) :
    ∃ y, Cech.groupMap (R := ℤ) hT 3 y ≠ y := by
  let _ := involutionAction T hTT
  have := continuousConstSMul_involutionAction T hTT hT
  obtain ⟨e⟩ := hF
  have hfix : MulAction.fixedPoints ℤˣ _ = {x | T x = x} := Set.ext fun x =>
    mem_fixedPoints_involutionAction T hTT
  have hF' : IsCohomologyProjectiveSpace (ZMod 2) (MulAction.fixedPoints ℤˣ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (5 + 1))) 1)) 3 1 :=
    (isCohomologyProjectiveSpace_realProjectiveSpace (by norm_num)).of_homeomorph
      ((Homeomorph.setCongr hfix).trans e)
  obtain ⟨y, hy⟩ := exists_smul_ne_of_fixedPoints_projective nat_card_units_int
    finitistic_of_compactSpace (isCohomologySphereProduct_spheres 2 3 5) hF'
    (sq_spheres_eq_zero (by norm_num) (by norm_num) (by norm_num) rfl)
    subsingleton_cohomology_four_int (g := (-1 : ℤˣ)) (by decide)
  exact ⟨y, hy⟩

end CechBorel

end TopComb
