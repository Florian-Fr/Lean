module

public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.ModTwo.CupPowers
public import TopComb.OrderedCellComplexes.CupProducts

/-!
# Products of equal classes

This file relates products `x ⌣ ⋯ ⌣ x` of equal classes, considered as products of a family, to the
powers of classes in the rest of the library.

* `TopComb.cupProd_const_ne_zero_of_power`: for classes of degree one modulo two;
* `TopComb.exists_cupProd_ne_zero_of_posPower`: for the cohomology of the integral singular chains
  with values in a commutative ring `R`. If the power `xʲ⁺¹` is nonzero there, then a class of the
  cohomology of the singular chains over `R` has a nonzero product with `j + 1` factors. The two
  classes are represented by cocycles with the same values on singular simplices.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite SSet TauCeti MonoidalCategory

namespace TopComb

/-! ### Rearranging the factors -/

/-- A class commutes with the products of its copies. -/
theorem ringCup_cupProd_const_comm {X : TopCat.{0}} {k : Type} [CommRing k] {p : ℕ}
    (y : RingCohomology X k p) : ∀ (n : ℕ) {m : ℕ} (h : ∑ _ : Fin n, p + p = m)
      (h' : p + ∑ _ : Fin n, p = m),
      ringCup h (cupProd (fun _ : Fin n ↦ p) fun _ ↦ y) y =
        ringCup h' y (cupProd (fun _ : Fin n ↦ p) fun _ ↦ y)
  | 0, m, h, h' => by
    have h1 : ∀ (s m : ℕ) (h0 : 0 = s) (h : s + p = m) (h' : p + s = m),
        ringCup h (degreeZeroUnit h0) y = ringCup h' y (degreeZeroUnit h0) := by
      rintro _ m rfl h h'
      obtain rfl : m = p := by omega
      exact (X.singularCup_singularCohomologyZeroOne_left h y).trans
        (X.singularCup_singularCohomologyZeroOne_right h' y).symm
    exact h1 _ _ _ _ _
  | n + 1, m, h, h' => by
    have h1 := ringCup_cupProd_const_comm y n (m := ∑ _ : Fin (n + 1), p)
      (by rw [Fin.sum_univ_succ, add_comm]) (Fin.sum_univ_succ fun _ ↦ p).symm
    rw [cupProd_succ]
    refine (X.singularCup_assoc_unit k _ h (m' := ∑ _ : Fin (n + 1), p)
      (by rw [Fin.sum_univ_succ, add_comm]) h' y _ y).trans ?_
    exact congrArg (ringCup h' y) h1

/-- The powers of a class of degree one modulo two are products of equal classes. -/
theorem cupProd_const_eq_power {X : Type} [TopologicalSpace X]
    (a : RingCohomology (TopCat.of X) (ZMod 2) 1) : ∀ (j : ℕ) (e : ∑ _ : Fin (j + 1), 1 = j + 1),
      e ▸ cupProd (fun _ : Fin (j + 1) ↦ 1) (fun _ ↦ a) = Height.power a j
  | 0, e => ringCup_degreeZeroUnit (X := TopCat.of X) (k := ZMod 2) (p := 1) (m := 0) rfl rfl rfl
    rfl a
  | j + 1, e => by
    have h1 := cupProd_const_eq_power a j (by simp)
    have h2 : ∀ (s : ℕ) (e' : s = j + 1) (h : 1 + s = ∑ _ : Fin (j + 2), 1)
        (c : RingCohomology (TopCat.of X) (ZMod 2) s),
        e ▸ ringCup h a c = ringCup (show 1 + (j + 1) = j + 1 + 1 by omega) a (e' ▸ c) := by
      rintro _ rfl h c
      revert h e
      generalize ∑ _ : Fin (j + 2), 1 = t
      rintro rfl h
      rfl
    refine (h2 _ (by simp) (Fin.sum_univ_succ fun _ ↦ 1).symm _).trans ?_
    exact congrArg _ h1

/-- If a power of a class of degree one modulo two is nonzero, then so is the product of the
family of equal classes. -/
theorem cupProd_const_ne_zero_of_power {X : Type} [TopologicalSpace X]
    {a : RingCohomology (TopCat.of X) (ZMod 2) 1} {j : ℕ} (h : Height.power a j ≠ 0) :
    cupProd (fun _ : Fin (j + 1) ↦ 1) (fun _ ↦ a) ≠ 0 := by
  intro h0
  have h1 : ∀ (s : ℕ) (e : s = j + 1), e ▸ (0 : RingCohomology (TopCat.of X) (ZMod 2) s) =
      (0 : RingCohomology (TopCat.of X) (ZMod 2) (j + 1)) := by
    rintro _ rfl
    rfl
  rw [← cupProd_const_eq_power a j (by simp), h0, h1] at h
  exact h rfl

/-! ### Cocycles over the integers and over the ring of coefficients -/

section

open scoped Simplicial

variable {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]

/-- The values of a cocycle have vanishing alternating sums over the faces of a simplex. -/
theorem sum_cocycleValues {Y : SSet.{0}} {n : ℕ} (z : (GluingData.homCochainsSSet k M Y).cycles n)
    (y : Y _⦋n + 1⦌) :
    ∑ a : Fin (n + 2), (-1 : ℤ) ^ a.val • GluingData.cocycleValues k M z (Y.δ a y) = 0 := by
  refine (cochainValuesEquiv_linearYonedaObj_d k (ModuleCat.of k M) Y n _ y).symm.trans ?_
  have h := (GluingData.homCochainsSSet k M Y).moduleCat_d_iCycles_apply (n := n) (n + 1) z
  exact (congrArg (fun φ ↦ cochainValuesEquiv k (ModuleCat.of k M) Y (n + 1) φ y) h).trans
    (congrFun (map_zero _) _)

/-- A function on simplices with vanishing alternating sums over faces is the function of values of
a cocycle. -/
theorem exists_cocycleValues_eq {Y : SSet.{0}} {n : ℕ} (f : Y _⦋n⦌ → M)
    (hf : ∀ y : Y _⦋n + 1⦌, ∑ a : Fin (n + 2), (-1 : ℤ) ^ a.val • f (Y.δ a y) = 0) :
    ∃ z, GluingData.cocycleValues (X := Y) k M (n := n) z = f := by
  let C := GluingData.homCochainsSSet k M Y
  let φ : C.X n := (cochainValuesEquiv k (ModuleCat.of k M) Y n).symm f
  have hφ : cochainValuesEquiv k (ModuleCat.of k M) Y n φ = f := LinearEquiv.apply_symm_apply _ f
  have h0 : C.d n (n + 1) φ = 0 := by
    apply (cochainValuesEquiv k (ModuleCat.of k M) Y (n + 1)).injective
    refine Eq.trans ?_ (map_zero _).symm
    funext y
    refine (cochainValuesEquiv_linearYonedaObj_d k (ModuleCat.of k M) Y n φ y).trans ?_
    rw [hφ]
    exact hf y
  refine ⟨C.moduleCatCyclesMk φ (n + 1) (by simp) h0, ?_⟩
  exact (congrArg (cochainValuesEquiv k (ModuleCat.of k M) Y n)
    (C.iCycles_moduleCatCyclesMk n φ (n + 1) (by simp) h0)).trans hφ

/-- The class of a cocycle of positive degree is zero if and only if its values are alternating sums
of the values of a function on the faces. -/
theorem homologyπ_eq_zero_iff_exists {Y : SSet.{0}} {n : ℕ}
    (z : (GluingData.homCochainsSSet k M Y).cycles (n + 1)) :
    (GluingData.homCochainsSSet k M Y).homologyπ (n + 1) z = 0 ↔
      ∃ b : Y _⦋n⦌ → M, ∀ y : Y _⦋n + 1⦌, GluingData.cocycleValues k M z y =
        ∑ a : Fin (n + 2), (-1 : ℤ) ^ a.val • b (Y.δ a y) := by
  let C := GluingData.homCochainsSSet k M Y
  refine (C.moduleCat_homologyπ_eq_zero_iff (m := n) (n := n + 1) (by simp) z).trans ⟨?_, ?_⟩
  · rintro ⟨b, rfl⟩
    refine ⟨cochainValuesEquiv k (ModuleCat.of k M) Y n b, fun y ↦ ?_⟩
    refine Eq.trans ?_ (cochainValuesEquiv_linearYonedaObj_d k (ModuleCat.of k M) Y n b y)
    exact congrArg (fun φ ↦ cochainValuesEquiv k (ModuleCat.of k M) Y (n + 1) φ y)
      (C.moduleCat_iCycles_toCycles_apply _ _ b)
  · rintro ⟨b, hb⟩
    refine ⟨(cochainValuesEquiv k (ModuleCat.of k M) Y n).symm b, ?_⟩
    apply C.moduleCat_iCycles_injective
    apply (cochainValuesEquiv k (ModuleCat.of k M) Y (n + 1)).injective
    funext y
    refine (congrArg (fun φ ↦ cochainValuesEquiv k (ModuleCat.of k M) Y (n + 1) φ y)
      (C.moduleCat_iCycles_toCycles_apply _ _ _)).trans ?_
    refine (cochainValuesEquiv_linearYonedaObj_d k (ModuleCat.of k M) Y n _ y).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    exact (hb y).symm

/-! ### Powers -/

attribute [local instance 1500] ModuleCat.instLinear

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- The values of a cup product of cochains of the integral singular chains with values in a
commutative ring. -/
theorem cochainValues_cupCochain_int {p q n : ℕ} (h : p + q = n)
    (φ : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex Postnikov.integers).X p ⟶ ModuleCat.of ℤ R)
    (ψ : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex Postnikov.integers).X q ⟶ ModuleCat.of ℤ R)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj (TopCat.of X)) n
        (TauCeti.ChainComplex.cupCochain ℤ
          ((TopCat.of X).alexanderWhitneyDiagonal (λ_ Postnikov.integers).inv)
          (Postnikov.multiplication R) p q n h φ ψ) s =
      cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj (TopCat.of X)) p φ
          ((TopCat.toSSet.obj (TopCat.of X)).map
            (SimplexCategory.subinterval 0 p (by omega)).op s) *
        cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj (TopCat.of X)) q ψ
          ((TopCat.toSSet.obj (TopCat.of X)).map
            (SimplexCategory.subinterval p q (by omega)).op s) := by
  simp only [cochainValuesEquiv_apply]
  rw [← ModuleCat.comp_apply, TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ℤ)
    (TopCat.of X) (λ_ Postnikov.integers).inv (Postnikov.multiplication R) p q n h φ ψ s,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  rfl

/-- The values of a cup product of cocycles of the integral singular chains with values in a
commutative ring. -/
theorem cocycleValues_cupCycles_int {p q n : ℕ} (h : p + q = n)
    (z : (GluingData.homCochainsSSet ℤ R (TopCat.toSSet.obj (TopCat.of X))).cycles p)
    (w : (GluingData.homCochainsSSet ℤ R (TopCat.toSSet.obj (TopCat.of X))).cycles q)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    GluingData.cocycleValues ℤ R (TauCeti.ChainComplex.cupCycles ℤ
        ((TopCat.of X).alexanderWhitneyDiagonal (λ_ Postnikov.integers).inv)
        (Postnikov.multiplication R) p q n h z w) s =
      GluingData.cocycleValues ℤ R z ((TopCat.toSSet.obj (TopCat.of X)).map
          (SimplexCategory.subinterval 0 p (by omega)).op s) *
        GluingData.cocycleValues ℤ R w ((TopCat.toSSet.obj (TopCat.of X)).map
          (SimplexCategory.subinterval p q (by omega)).op s) := by
  rw [GluingData.cocycleValues, TauCeti.ChainComplex.iCycles_cupCycles]
  exact cochainValues_cupCochain_int h
    ((GluingData.homCochainsSSet ℤ R (TopCat.toSSet.obj (TopCat.of X))).iCycles p z)
    ((GluingData.homCochainsSSet ℤ R (TopCat.toSSet.obj (TopCat.of X))).iCycles q w) s

/-- The values of a cup product of cocycles of the singular chains over a commutative ring. -/
theorem cocycleValues_cupCycles {p q n : ℕ} (h : p + q = n)
    (z : (GluingData.homCochainsSSet R R (TopCat.toSSet.obj (TopCat.of X))).cycles p)
    (w : (GluingData.homCochainsSSet R R (TopCat.toSSet.obj (TopCat.of X))).cycles q)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    GluingData.cocycleValues R R (TauCeti.ChainComplex.cupCycles R
        ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} R))).inv)
        (λ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h z w) s =
      GluingData.cocycleValues R R z ((TopCat.toSSet.obj (TopCat.of X)).map
          (SimplexCategory.subinterval 0 p (by omega)).op s) *
        GluingData.cocycleValues R R w ((TopCat.toSSet.obj (TopCat.of X)).map
          (SimplexCategory.subinterval p q (by omega)).op s) := by
  rw [GluingData.cocycleValues, TauCeti.ChainComplex.iCycles_cupCycles]
  exact TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal (TopCat.of X) R p q n h
    ((GluingData.homCochainsSSet R R (TopCat.toSSet.obj (TopCat.of X))).iCycles p z)
    ((GluingData.homCochainsSSet R R (TopCat.toSSet.obj (TopCat.of X))).iCycles q w) s

/-- **Powers and products of equal classes.** If the power `xʲ⁺¹` of a class `x ∈ Hᵖ(X; R)`, `p ≥
1`, is nonzero in the cohomology of the integral singular chains with values in `R`, then some class
`y ∈ Hᵖ(X; R)` of the cohomology of the singular chains over `R` has a nonzero product
`y ⌣ ⋯ ⌣ y` with `j + 1` factors. -/
theorem exists_cupProd_ne_zero_of_posPower {p : ℕ} (hp : p ≠ 0) (x : Geometry.Class X R p) (j : ℕ)
    (hx : Geometry.posPower x j ≠ 0) :
    ∃ y : RingCohomology (TopCat.of X) R p, cupProd (fun _ : Fin (j + 1) ↦ p) (fun _ ↦ y) ≠ 0 := by
  let A := GluingData.homCochainsSSet ℤ R (TopCat.toSSet.obj (TopCat.of X))
  let B := GluingData.homCochainsSSet R R (TopCat.toSSet.obj (TopCat.of X))
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : A.cycles p, A.homologyπ p z₁ = x :=
    A.moduleCat_homologyπ_surjective p x
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : B.cycles p,
      GluingData.cocycleValues R R w₁ = GluingData.cocycleValues ℤ R z₁ :=
    exists_cocycleValues_eq _ (sum_cocycleValues z₁)
  let y : RingCohomology (TopCat.of X) R p := B.homologyπ p w₁
  have key : ∀ j : ℕ, ∃ (z : A.cycles (p * (j + 1))) (w : B.cycles (p * (j + 1))),
      A.homologyπ _ z = Geometry.posPower x j ∧
        GluingData.cocycleValues R R w = GluingData.cocycleValues ℤ R z ∧
        ∀ e : ∑ _ : Fin (j + 1), p = p * (j + 1),
          (B.homologyπ _ w : RingCohomology (TopCat.of X) R (p * (j + 1))) =
            e ▸ cupProd (fun _ : Fin (j + 1) ↦ p) fun _ ↦ y := by
    intro j
    induction j with
    | zero =>
      have h0 : ∀ (m : ℕ) (_ : p = m) (x' : Geometry.Class X R m), HEq x' x →
          ∃ (z : A.cycles m) (w : B.cycles m), A.homologyπ _ z = x' ∧
            GluingData.cocycleValues R R w = GluingData.cocycleValues ℤ R z ∧
            ∀ e : ∑ _ : Fin 1, p = m, (B.homologyπ _ w : RingCohomology (TopCat.of X) R m) =
              e ▸ cupProd (fun _ : Fin 1 ↦ p) fun _ ↦ y := by
        rintro _ rfl x' hx'
        obtain rfl := eq_of_heq hx'
        refine ⟨z₁, w₁, hz₁, hw₁, fun e ↦ ?_⟩
        have h1 := ringCup_degreeZeroUnit (X := TopCat.of X) (k := R) (p := p)
          (Fin.sum_univ_zero fun _ : Fin 0 ↦ p).symm (by simp) (n := ∑ _ : Fin 1, p) (by simp)
          (Fin.sum_univ_succ fun _ : Fin 1 ↦ p).symm y
        rw [show cupProd (fun _ : Fin 1 ↦ p) (fun _ ↦ y) = _ from h1]
      exact h0 _ (by simp) _ (by simp [Geometry.posPower])
    | succ j ih =>
      obtain ⟨z, w, h1, h2, h3⟩ := ih
      refine ⟨TauCeti.ChainComplex.cupCycles ℤ
          ((TopCat.of X).alexanderWhitneyDiagonal (λ_ Postnikov.integers).inv)
          (Postnikov.multiplication R) _ p _ (Nat.mul_succ _ _).symm z z₁,
        TauCeti.ChainComplex.cupCycles R
          ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} R))).inv)
          (λ_ (𝟙_ (ModuleCat.{0} R))).hom _ p _ (Nat.mul_succ _ _).symm w w₁, ?_, ?_, fun e ↦ ?_⟩
      · refine ((TopCat.of X).singularCup_homologyπ ℤ (λ_ Postnikov.integers).inv
          (Postnikov.multiplication R) _ _ _ _ z z₁).symm.trans ?_
        change Postnikov.cup (Postnikov.multiplication R) _ (A.homologyπ _ z) (A.homologyπ p z₁) = _
        rw [h1, hz₁]
        rfl
      · funext s
        rw [cocycleValues_cupCycles (Nat.mul_succ _ _).symm,
          cocycleValues_cupCycles_int (Nat.mul_succ _ _).symm, h2, hw₁]
      · refine ((TopCat.of X).singularCup_homologyπ R _ _ _ _ _ _ w w₁).symm.trans ?_
        have h4 : ∀ (t : ℕ) (e' : ∑ _ : Fin (j + 1), p = t) (h : t + p = p * (j + 1 + 1))
            (c : RingCohomology (TopCat.of X) R t),
            c = e' ▸ cupProd (fun _ : Fin (j + 1) ↦ p) (fun _ ↦ y) →
            ringCup h c y = e ▸ cupProd (fun _ : Fin (j + 1 + 1) ↦ p) fun _ ↦ y := by
          rintro _ rfl h c rfl
          revert h e
          generalize p * (j + 1 + 1) = m
          rintro rfl h
          exact ringCup_cupProd_const_comm y (j + 1) h (Fin.sum_univ_succ fun _ ↦ p).symm
        exact h4 _ (by simp [mul_comm]) _ _ (h3 _)
  refine ⟨y, fun h0 ↦ hx ?_⟩
  obtain ⟨z, w, h1, h2, h3⟩ := key j
  have h4 : ∀ (s m : ℕ) (e : s = m) (c : RingCohomology (TopCat.of X) R s), c = 0 →
      (e ▸ c : RingCohomology (TopCat.of X) R m) = 0 := by
    rintro _ _ rfl _ rfl
    rfl
  have h5 := (h3 (by simp [mul_comm])).trans (h4 _ _ _ _ h0)
  rw [← h1]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero hp j.succ_ne_zero)
  clear h1 h3
  revert z w
  rw [hm]
  intro z w h2 h5
  refine (homologyπ_eq_zero_iff_exists z).2 ?_
  rw [← h2]
  exact (homologyπ_eq_zero_iff_exists w).1 h5

end

end TopComb
