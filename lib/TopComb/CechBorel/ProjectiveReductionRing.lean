module

public import TopComb.CechBorel.ProjectiveReduction

/-!
# The reduction `Ȟ^*(X; ℤ) → Ȟ^*(X; ℤ_q)` as a ring map

* `TopComb.Cech.reduceHom_cup`, `TopComb.Cech.reduceHom_one`: reduction mod `q` is multiplicative;
* `TopComb.Cech.reduceHom_groupMap`: it is natural;
* `TopComb.Cech.reduceHom_eq_zero_iff`: its kernel is `q Ȟⁿ(X; ℤ)`;
* `TopComb.Cech.surjective_reduceHom`: it is onto if `Ȟⁿ⁺¹(X; ℤ)` has no `q`-torsion;
* `TopComb.Cech.reduceRingHom`: the ring map `Ȟ^*(X; ℤ) → Ȟ^*(X; ℤ_q)`.

These are the forms of the universal coefficient formula used in the proof of Theorem VII.5.1 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 393.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Set

universe u

namespace TopComb.Cech

attribute [local instance 2000] ModuleCat.instLinear

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul

variable (q : ℕ) [Fact q.Prime] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every cocycle with integral values has a reduction mod `q`. -/
theorem exists_isReduction_cycles {A : Set X} {n : ℕ} (𝒰 : GCovering PUnit.{1} X)
    (a : (Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel A) ℤ intCoeff.{u}).cycles n) :
    ∃ a' : (Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel A) (ZMod q)
      (Smith.fieldCoeff.{0, u} (ZMod q))).cycles n,
      Smith.IsReduction q ((Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel A) ℤ
        intCoeff.{u}).iCycles n a) ((Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel A) (ZMod q)
          (Smith.fieldCoeff.{0, u} (ZMod q))).iCycles n a') := by
  obtain ⟨φ', h⟩ := Smith.exists_isReduction (q := q) ((Smith.relCochainComplex 𝒰.nerve
    (𝒰.subnerve .rel A) ℤ intCoeff.{u}).iCycles n a)
  have h0 := h.d_comp_eq_zero (ConcreteCategory.congr_hom ((Smith.relCochainComplex 𝒰.nerve
    (𝒰.subnerve .rel A) ℤ intCoeff.{u}).iCycles_d n (n + 1)) a)
  refine ⟨(Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel A) (ZMod q)
    (Smith.fieldCoeff.{0, u} (ZMod q))).moduleCatCyclesMk φ' (n + 1) (by simp) h0, ?_⟩
  have h1 := HomologicalComplex.iCycles_moduleCatCyclesMk (Smith.relCochainComplex 𝒰.nerve
    (𝒰.subnerve .rel A) (ZMod q) (Smith.fieldCoeff.{0, u} (ZMod q))) n φ' (n + 1) (by simp) h0
  intro x
  exact (congrArg (fun φ => (Smith.cochainHom (M := Smith.fieldCoeff.{0, u} (ZMod q)) φ
    (Smith.reduction q n x) : ULift.{u} (ZMod q)).down) h1).trans (h x)

/-- **Reduction mod `q` is multiplicative** for the cup product of absolute classes. -/
theorem reduceHom_cup {i j n : ℕ} (h : i + j = n) (x : CohomologyGroup ℤ X i)
    (y : CohomologyGroup ℤ X j) :
    reduceHom q ∅ n (ringCup h x y) =
      (ringCup h (reduceHom q ∅ i x) (reduceHom q ∅ j y) : CohomologyGroup (ZMod q) X n) := by
  obtain ⟨𝒰, x', y', rfl, rfl⟩ := exists_rep_toCohomology₂ x y
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ i x'
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ j y'
  obtain ⟨a', ha⟩ := exists_isReduction_cycles q 𝒰 a
  obtain ⟨b', hb⟩ := exists_isReduction_cycles q 𝒰 b
  rw [reduceHom_toCohomology q 𝒰 a a' ha, reduceHom_toCohomology q 𝒰 b b' hb]
  refine (congrArg (reduceHom q ∅ n) (cup_toCohomology_self _ _ h 𝒰 _ _)).trans
    (Eq.trans ?_ (cup_toCohomology_self _ _ h 𝒰 _ _).symm)
  rw [Smith.cupHom_homologyπ, Smith.cupHom_homologyπ]
  refine reduceHom_toCohomology q 𝒰 _ _ ?_
  rw [Smith.iCycles_cupPairing_cycles, Smith.iCycles_cupPairing_cycles]
  exact ha.cupCochain hb

/-- **Reduction mod `q` preserves the unit.** -/
theorem reduceHom_one : reduceHom q ∅ 0 (one PUnit.{1} X ℤ) = one PUnit.{1} X (ZMod q) := by
  let 𝒰 : GCovering PUnit.{1} X := Classical.arbitrary _
  obtain ⟨a, ha, ha'⟩ := Smith.iCycles_unitClass (K := 𝒰.nerve) (R := ℤ)
    (GCovering.notMem_subnerve_rel_empty 𝒰)
  obtain ⟨b, hb, hb'⟩ := Smith.iCycles_unitClass (K := 𝒰.nerve) (R := ZMod q)
    (GCovering.notMem_subnerve_rel_empty 𝒰)
  rw [← toCohomology_unitClass 𝒰, ← toCohomology_unitClass 𝒰, ← ha, ← hb]
  refine reduceHom_toCohomology q 𝒰 a b ?_
  rw [ha', hb']
  exact Smith.isReduction_unitCochain

/-- **Reduction mod `q` is natural.** -/
theorem reduceHom_groupMap {f : X → Y} (hf : Continuous f) (n : ℕ) (x : CohomologyGroup ℤ Y n) :
    reduceHom q ∅ n (groupMap hf n x) =
      (groupMap hf n (reduceHom q ∅ n x : CohomologyGroup (ZMod q) Y n)) := by
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel) (A := (∅ : Set X))
      (B := (∅ : Set Y)) (n := n) (g := reductionCoeff.{u} q) hf (fun _ _ => rfl)
        (empty_subset _))) x
  have h2 := ConcreteCategory.congr_hom (modCohomologyIso_naturality (G := PUnit.{1}) q
    (k := .rel) (A := (∅ : Set X)) (B := (∅ : Set Y)) (n := n) hf (fun _ _ => rfl)
      (empty_subset _)) (reduceHom q ∅ n x)
  have h3 : (modCohomologyIso (G := PUnit.{1}) q .rel (∅ : Set Y) n).hom (reduceHom q ∅ n x) =
      (coefficientMap .rel ∅ (reductionCoeff.{u} q) n).hom x :=
    ConcreteCategory.congr_hom (modCohomologyIso (G := PUnit.{1}) q .rel (∅ : Set Y) n).inv_hom_id _
  have h4 : (modCohomologyIso (G := PUnit.{1}) q .rel (∅ : Set X) n).hom
      (groupMap hf n (reduceHom q ∅ n x : CohomologyGroup (ZMod q) Y n)) =
      (coefficientMap .rel ∅ (reductionCoeff.{u} q) n).hom (groupMap hf n x) :=
    h2.trans ((congrArg (fun z => (cohomologyMap .rel (modCoeff.{u} q) n hf (fun _ _ => rfl)
      (empty_subset _)).hom z) h3).trans h1.symm)
  exact (congrArg (fun z => (modCohomologyIso (G := PUnit.{1}) q .rel (∅ : Set X) n).inv z)
    h4.symm).trans (ConcreteCategory.congr_hom
      (modCohomologyIso (G := PUnit.{1}) q .rel (∅ : Set X) n).hom_inv_id _)

/-- **The kernel of the reduction** mod `q` is `q Ȟⁿ(X, A; ℤ)`. -/
theorem reduceHom_eq_zero_iff {A : Set X} {n : ℕ} (x : cohomology PUnit.{1} X A intCoeff.{u} n) :
    reduceHom q A n x = 0 ↔ ∃ y : cohomology PUnit.{1} X A intCoeff.{u} n, q • y = x := by
  have h1 : reduceHom q A n x = 0 ↔ (coefficientMap .rel A (reductionCoeff.{u} q) n).hom x = 0 :=
    (modCohomologyIso (G := PUnit.{1}) q .rel A n).toLinearEquiv.symm.map_eq_zero_iff
  rw [h1]
  refine (exact_coefficientMap_mul_reduction q .rel A n x).trans ?_
  exact exists_congr fun y => by rw [← coefficientMap_mul_apply q .rel A n y]

/-- **The reduction is onto** if `Ȟⁿ⁺¹(X, A; ℤ)` has no `q`-torsion. -/
theorem surjective_reduceHom {A : Set X} {n : ℕ}
    (h : ∀ x : cohomology PUnit.{1} X A intCoeff.{u} (n + 1), q • x = 0 → x = 0) :
    Function.Surjective (reduceHom q A n) := by
  intro y
  obtain ⟨x, hx⟩ := (exact_coefficientMap_reduction_bockstein q .rel A n
    ((modCohomologyIso (G := PUnit.{1}) q .rel A n).hom y)).1 (h _ (by
      rw [← coefficientMap_mul_apply q .rel A (n + 1)]
      exact (exact_bockstein_coefficientMap_mul q .rel A n _).2 ⟨_, rfl⟩))
  refine ⟨x, (congrArg (fun z => (modCohomologyIso (G := PUnit.{1}) q .rel A n).inv z)
    hx).trans ?_⟩
  exact ConcreteCategory.congr_hom (modCohomologyIso (G := PUnit.{1}) q .rel A n).hom_inv_id _

variable (X) in
/-- **The ring map of the reduction of the coefficients** `Ȟ^*(X; ℤ) → Ȟ^*(X; ℤ_q)`. -/
def reduceRingHom : CohomologyRing ℤ X →+* CohomologyRing (ZMod q) X :=
  DirectSum.toSemiring
    (fun n => (DirectSum.of (CohomologyGroup (ZMod q) X) n).comp (reduceHom q (∅ : Set X) n))
    (congrArg (DirectSum.of (CohomologyGroup (ZMod q) X) 0) (reduceHom_one q))
    fun {i j} x y => (congrArg (DirectSum.of (CohomologyGroup (ZMod q) X) (i + j))
      (reduceHom_cup q rfl x y)).trans (of_mul_of_eq rfl _ _).symm

/-- Reduction mod `q`, as a ring homomorphism, on a class of degree `n`. -/
theorem reduceRingHom_of (n : ℕ) (x : CohomologyGroup ℤ X n) :
    reduceRingHom q X (DirectSum.of (CohomologyGroup ℤ X) n x) =
      DirectSum.of (CohomologyGroup (ZMod q) X) n (reduceHom q ∅ n x) :=
  DirectSum.toSemiring_of _ _ _ n x

/-- The components of the reduction. -/
theorem reduceRingHom_apply (x : CohomologyRing ℤ X) (n : ℕ) :
    reduceRingHom q X x n = reduceHom q ∅ n (x n) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m a =>
    rw [reduceRingHom_of]
    by_cases h : n = m
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]

/-- Reduction of an integral multiple. -/
theorem reduceRingHom_smul (r : ℤ) (x : CohomologyRing ℤ X) :
    reduceRingHom q X (r • x) = ((r : ℤ) : ZMod q) • reduceRingHom q X x := by
  exact map_intCast_smul (reduceRingHom q X) ℤ (ZMod q) r x

/-- **The kernel of the reduction of the ring** is `q Ȟ^*(X; ℤ)`. -/
theorem reduceRingHom_eq_zero_iff (x : CohomologyRing ℤ X) :
    reduceRingHom q X x = 0 ↔ ∃ y : CohomologyRing ℤ X, (q : ℤ) • y = x := by
  constructor
  · intro h
    choose y hy using fun n => (reduceHom_eq_zero_iff q (x n)).1 (by
      rw [← reduceRingHom_apply, h, DirectSum.zero_apply])
    classical
    obtain ⟨N, hN⟩ := exists_forall_apply_eq_zero x
    refine ⟨∑ n ∈ Finset.range N, DirectSum.of (CohomologyGroup ℤ X) n (y n), ?_⟩
    refine DFinsupp.ext fun m => ?_
    rw [Nat.cast_smul_eq_nsmul, DirectSum.smul_apply, DirectSum.sum_apply, ← hy m]
    by_cases hm : m < N
    · rw [Finset.sum_eq_single m (fun n _ hn => DirectSum.of_eq_of_ne _ _ _ hn.symm)
        fun h => absurd (Finset.mem_range.2 hm) h, DirectSum.of_eq_same]
    · have h0 : ∀ n ∈ Finset.range N,
          DirectSum.of (CohomologyGroup ℤ X) n (y n) m = 0 := fun n hn =>
        DirectSum.of_eq_of_ne _ _ _ (by have := Finset.mem_range.1 hn; omega)
      rw [Finset.sum_eq_zero h0, smul_zero, hy m, hN m (not_lt.1 hm)]
  · rintro ⟨y, rfl⟩
    rw [reduceRingHom_smul, Int.cast_natCast, ZMod.natCast_self, zero_smul]

end TopComb.Cech
