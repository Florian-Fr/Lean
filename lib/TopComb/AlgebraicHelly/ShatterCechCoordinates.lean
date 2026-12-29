module

public import TopComb.AlgebraicHelly.ShatterCechVanishing
public import Mathlib.Algebra.CharP.Basic

/-! # Coordinate description of the dual ordered Čech total

Duals of the coproducts in the ordered Čech chain double complex are
products of the ordinary singular cochains of its finite intersections.
In characteristic two their differential is the unsigned sum of
restrictions and singular coboundaries.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology Limits Opposite TopologicalSpace HomologicalComplex₂
open scoped Finset

namespace TopComb.AlgebraicHelly
universe u

variable {K : Type u} [Field K] {X : TopCat.{u}} {ι : Type u} [LinearOrder ι]
variable (U : ι → Opens X)

/-- The coefficient field as an object of the category of vector spaces. -/
abbrev CechCoeff (K : Type u) [Field K] := ModuleCat.of K K
/-- The ordered Čech double complex of singular chains of the open family `U`. -/
abbrev CechDouble := TauCeti.cechDoubleComplex U (CechCoeff K)
/-- The shape of a chain complex in natural degrees. -/
abbrev cechShape := ComplexShape.down ℕ
/-- The total complex of ordered Čech singular chains of the open family `U`. -/
abbrev CechSingular := TauCeti.cechSingularChains U (CechCoeff K)

/-- An array with a component for each intersection in a total
Čech cochain degree. -/
abbrev OrderedCechCoordinates (n : ℕ) :=
  ∀ p q : ℕ, p+q=n → ∀ s : {s : Finset ι // s.card=p+1},
    ((CechSingular (K := K) U).obj (op s.val)).X q ⟶ CechCoeff K

/-- The individual intersection chain inclusion into the total chains. -/
def orderedCechSummand {n p q : ℕ} (h : p+q=n) (s : {s : Finset ι // s.card=p+1}) :
    ((CechSingular (K := K) U).obj (op s.val)).X q ⟶
      (orderedCechChains (K := K) U).X n :=
  (TauCeti.cechDoubleComplexι U (CechCoeff K) s).f q ≫ (CechDouble (K := K) U).ιTotal cechShape p q n h

/-- Extract the component of each intersection. -/
def orderedCechUnpack {n : ℕ} (f : (orderedCechChains (K := K) U).X n ⟶ CechCoeff K) :
    OrderedCechCoordinates (K := K) U n :=
  fun _ _ h s => orderedCechSummand U h s ≫ f

/-- Conversely, the universal linear functional on the coproduct
total having the prescribed components. -/
def orderedCechPack {n : ℕ} (x : OrderedCechCoordinates (K := K) U n) :
    (orderedCechChains (K := K) U).X n ⟶ CechCoeff K :=
  (CechDouble (K := K) U).totalDesc fun p q h =>
    (TauCeti.isColimitCechDoubleComplexXCofan U (CechCoeff K) p q).desc
      (Cofan.mk (CechCoeff K) (x p q h))

@[simp] theorem orderedCechUnpack_pack {n : ℕ} (x : OrderedCechCoordinates (K := K) U n) :
    orderedCechUnpack U (orderedCechPack U x) = x := by
  funext p q h s
  change (TauCeti.cechDoubleComplexι U (CechCoeff K) s).f q ≫
      (CechDouble (K := K) U).ιTotal cechShape p q n h ≫ orderedCechPack U x = _
  rw [orderedCechPack, ι_totalDesc]
  exact (TauCeti.isColimitCechDoubleComplexXCofan U (CechCoeff K) p q).fac _ ⟨s⟩

@[simp] theorem orderedCechPack_unpack {n : ℕ}
    (f : (orderedCechChains (K := K) U).X n ⟶ CechCoeff K) :
    orderedCechPack U (orderedCechUnpack U f) = f := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  apply TauCeti.cechDoubleComplex_X_X_hom_ext
  intro s
  rw [← Category.assoc]
  have hh := congrFun (congrFun (congrFun (congrFun
    (orderedCechUnpack_pack U (orderedCechUnpack U f)) p) q) h) s
  exact hh

/-- Horizontal and vertical pieces of the chain boundary on an
intersection summand, including the zero-edge cases. -/
theorem orderedCechSummand_d_succ_succ (p q : ℕ) (s : {s : Finset ι // s.card=p+2}) :
    orderedCechSummand (K := K) U (n := p+q+2) (p := p+1) (q := q+1) (by omega) s ≫
      (orderedCechChains (K := K) U).d (p+q+2) (p+q+1) =
      (∑ i : s.val, ((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
        ((CechSingular (K := K) U).map (homOfLE (s.val.erase_subset i.val)).op).f (q+1) ≫
        orderedCechSummand (K := K) U (p := p) (q := q+1) (by omega)
          ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property]; omega⟩) +
      ((-1 : ℤˣ)^ (p+1)) •
        (((CechSingular (K := K) U).obj (op s.val)).d (q+1) q ≫
        orderedCechSummand (K := K) U (p := p+1) (q := q) (by omega) s) := by
  unfold orderedCechSummand orderedCechChains
  rw [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
    ι_D₁, ι_D₂, d₁_eq _ _ (show cechShape.Rel (p+1) p from rfl) _ _ (by dsimp; omega),
    d₂_eq _ _ _ (show cechShape.Rel (q+1) q from rfl) _ (by dsimp; omega)]
  rw [show ComplexShape.ε₁ cechShape cechShape cechShape (p+1,q+1)=1 from rfl,
    show ComplexShape.ε₂ cechShape cechShape cechShape (p+1,q+1)=(-1 : ℤˣ)^(p+1) from rfl,
    one_smul]
  rw [Preadditive.comp_add, Linear.comp_units_smul]
  congr 1
  · rw [← Category.assoc, TauCeti.cechDoubleComplexι_f_comp_d_f, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp, Category.assoc]
  · rw [← Category.assoc, TauCeti.cechDoubleComplexι_f_comp_d, Category.assoc]

/-- At horizontal degree zero only the vertical boundary remains. -/
theorem orderedCechSummand_d_zero_succ (q : ℕ) (s : {s : Finset ι // s.card=1}) :
    orderedCechSummand (K := K) U (n := q+1) (p := 0) (q := q+1) (by omega) s ≫
      (orderedCechChains (K := K) U).d (q+1) q =
      (((CechSingular (K := K) U).obj (op s.val)).d (q+1) q ≫
        orderedCechSummand (K := K) U (p := 0) (q := q) (by omega) s) := by
  unfold orderedCechSummand orderedCechChains
  rw [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
    d₁_eq_zero _ _ _ _ _ (by simp)]
  simp only [zero_add]
  rw [d₂_eq _ _ _ (show cechShape.Rel (q+1) q from rfl) _ (by dsimp; omega)]
  rw [show ComplexShape.ε₂ cechShape cechShape cechShape (0,q+1)=1 from rfl, one_smul,
    ← Category.assoc, TauCeti.cechDoubleComplexι_f_comp_d, Category.assoc]

/-- At vertical degree zero only the horizontal boundary remains. -/
theorem orderedCechSummand_d_succ_zero (p : ℕ) (s : {s : Finset ι // s.card=p+2}) :
    orderedCechSummand (K := K) U (n := p+1) (p := p+1) (q := 0) (by omega) s ≫
      (orderedCechChains (K := K) U).d (p+1) p =
      ∑ i : s.val, ((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
        ((CechSingular (K := K) U).map (homOfLE (s.val.erase_subset i.val)).op).f 0 ≫
        orderedCechSummand (K := K) U (p := p) (q := 0) (by omega)
          ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property]; omega⟩ := by
  unfold orderedCechSummand orderedCechChains
  rw [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
    d₂_eq_zero _ _ _ _ _ (by simp), add_zero,
    d₁_eq _ _ (show cechShape.Rel (p+1) p from rfl) _ _ (by simp)]
  rw [show ComplexShape.ε₁ cechShape cechShape cechShape (p+1,0)=1 from rfl, one_smul,
    ← Category.assoc, TauCeti.cechDoubleComplexι_f_comp_d_f, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, Category.assoc]


/-- Cochain differential of the ordered Čech total, expressed in
its individual intersection coordinates. -/
def orderedCechCoordinateD (n : ℕ) (x : OrderedCechCoordinates (K := K) U n) :
    OrderedCechCoordinates (K := K) U (n+1) :=
  orderedCechUnpack U ((orderedCechChains (K := K) U).d (n+1) n ≫ orderedCechPack U x)

private theorem sign_pow_hom [CharP K 2] {V : ModuleCat K} (f : V ⟶ CechCoeff K) (n : ℕ) :
    ((-1 : ℤ)^n) • f = f := by
  have hneg : -f = f := by
    apply ModuleCat.hom_ext
    ext v
    change -(f.hom v) = f.hom v
    have h : f.hom v + f.hom v = 0 := by
      rw [← two_mul, show (2:K)=0 from CharP.cast_eq_zero K 2, zero_mul]
    exact neg_eq_of_add_eq_zero_left h
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, neg_one_zsmul, hneg, ih]

/-- On a mixed bidegree, the total differential is the unsigned
sum of restrictions and vertical coboundary. -/
theorem orderedCechCoordinateD_succ_succ [CharP K 2] (p q : ℕ)
    (x : OrderedCechCoordinates (K := K) U (p+q+1)) (s : {s : Finset ι // s.card=p+2}) :
    orderedCechCoordinateD U (p+q+1) x (p+1) (q+1) (by omega) s =
      (∑ i : s.val, ((CechSingular (K := K) U).map (homOfLE (s.val.erase_subset i.val)).op).f (q+1) ≫
          x p (q+1) (by omega) ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property]; omega⟩) +
      (((CechSingular (K := K) U).obj (op s.val)).d (q+1) q ≫
        x (p+1) q (by omega) s) := by
  unfold orderedCechCoordinateD orderedCechUnpack
  rw [← Category.assoc, orderedCechSummand_d_succ_succ, Preadditive.add_comp, Preadditive.sum_comp,
    Linear.units_smul_comp]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Preadditive.zsmul_comp, sign_pow_hom, Category.assoc]
    exact congrArg (fun f => _ ≫ f)
      (congrFun (congrFun (congrFun (congrFun (orderedCechUnpack_pack U x) p) (q+1)) (by omega))
        ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property]; omega⟩)
  · rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      sign_pow_hom, Category.assoc]
    exact congrArg (fun f => _ ≫ f)
      (congrFun (congrFun (congrFun (congrFun (orderedCechUnpack_pack U x) (p+1)) q) (by omega)) s)

theorem orderedCechCoordinateD_zero_succ (q : ℕ)
    (x : OrderedCechCoordinates (K := K) U q) (s : {s : Finset ι // s.card=1}) :
    orderedCechCoordinateD U q x 0 (q+1) (by omega) s =
      ((CechSingular (K := K) U).obj (op s.val)).d (q+1) q ≫ x 0 q (by omega) s := by
  unfold orderedCechCoordinateD orderedCechUnpack
  rw [← Category.assoc, orderedCechSummand_d_zero_succ, Category.assoc]
  exact congrArg (fun f => _ ≫ f)
    (congrFun (congrFun (congrFun (congrFun (orderedCechUnpack_pack U x) 0) q) (by omega)) s)

theorem orderedCechCoordinateD_succ_zero [CharP K 2] (p : ℕ)
    (x : OrderedCechCoordinates (K := K) U p) (s : {s : Finset ι // s.card=p+2}) :
    orderedCechCoordinateD U p x (p+1) 0 (by omega) s =
      ∑ i : s.val, ((CechSingular (K := K) U).map (homOfLE (s.val.erase_subset i.val)).op).f 0 ≫
        x p 0 (by omega) ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property]; omega⟩ := by
  unfold orderedCechCoordinateD orderedCechUnpack
  rw [← Category.assoc, orderedCechSummand_d_succ_zero, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Preadditive.zsmul_comp, sign_pow_hom, Category.assoc]
  exact congrArg (fun f => _ ≫ f)
    (congrFun (congrFun (congrFun (congrFun (orderedCechUnpack_pack U x) p) 0) (by omega))
      ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property]; omega⟩)

/-- Ordered Čech coordinate cochains compute the vanishing in
positive degrees of the union's ordinary singular homology. -/
theorem orderedCechCoordinate_exact (hU : ⋃ i, (U i : Set X) = Set.univ) (q : ℕ)
    (hq : IsZero (((singularHomologyFunctor (ModuleCat.{u} K) (q+1)).obj
      (CechCoeff K)).obj X))
    (x : OrderedCechCoordinates (K := K) U (q+1))
    (hx : orderedCechCoordinateD U (q+1) x = fun _ _ _ _ => 0) :
    ∃ y : OrderedCechCoordinates (K := K) U q, orderedCechCoordinateD U q y = x := by
  have h0 : (orderedCechChains (K := K) U).d (q+2) (q+1) ≫ orderedCechPack U x = 0 := by
    have hh := congrArg (orderedCechPack U) hx
    rw [orderedCechCoordinateD, orderedCechPack_unpack] at hh
    rw [hh]
    apply HomologicalComplex₂.total.hom_ext
    intro p r h
    apply TauCeti.cechDoubleComplex_X_X_hom_ext
    intro s
    rw [← Category.assoc, comp_zero]
    have hhh := congrFun (congrFun (congrFun (congrFun
      (orderedCechUnpack_pack U (fun _ _ _ _ => 0 : OrderedCechCoordinates (K := K) U (q+2))) p) r) h) s
    exact hhh
  obtain ⟨y,hy⟩ := orderedCechDual_total_exact U hU q hq (orderedCechPack U x).hom
    (congrArg ModuleCat.Hom.hom h0)
  let fy : (orderedCechChains (K := K) U).X q ⟶ CechCoeff K := ModuleCat.ofHom y
  refine ⟨orderedCechUnpack U fy, ?_⟩
  unfold orderedCechCoordinateD
  rw [orderedCechPack_unpack]
  have hh : (orderedCechChains (K := K) U).d (q+1) q ≫ fy =
      orderedCechPack U x := ModuleCat.hom_ext hy
  rw [hh, orderedCechUnpack_pack]

end TopComb.AlgebraicHelly
