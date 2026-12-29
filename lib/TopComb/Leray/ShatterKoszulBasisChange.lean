module

public import TopComb.Leray.ShatterCoordinateKoszul
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Exterior-power Koszul basis change

The Koszul boundary on tensor products of coefficient spaces and exterior powers
is the contraction against the linear multiplication operators. The naturality of
exterior contraction gives a change of basis for the Koszul sequence.
-/

@[expose] public section

noncomputable section

open TensorProduct Module Finset

namespace TopComb.Leray.ShatterKoszul

universe u v w w'

variable {K : Type u} [Field K]
  {U : Type v} [AddCommGroup U] [Module K U]
  {W : Type w} [AddCommGroup W] [Module K W]

/-- Exterior contraction lowers wedge degree by one. -/
theorem exteriorContract_mem (d : Module.Dual K U) (p : ℕ) {x : ExteriorAlgebra K U}
    (hx : x ∈ ⋀[K]^(p+1) U) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K U)) d x ∈ ⋀[K]^p U := by
  induction p generalizing x with
  | zero =>
    rw [zero_add, ExteriorAlgebra.exteriorPower, pow_one] at hx
    obtain ⟨v, rfl⟩ := hx
    rw [show ExteriorAlgebra.ι K v = CliffordAlgebra.ι 0 v from rfl,
      CliffordAlgebra.contractLeft_ι, ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem _
  | succ p ih =>
    rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha y hy =>
      obtain ⟨v, rfl⟩ := ha
      rw [show ExteriorAlgebra.ι K v = CliffordAlgebra.ι 0 v from rfl,
        CliffordAlgebra.contractLeft_ι_mul]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hy) ?_
      rw [ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul ⟨v, rfl⟩ (ih hy)
    | add y _ z _ hy hz =>
      rw [map_add]
      exact Submodule.add_mem _ hy hz

/-- Graded exterior contraction, linear in the covector. -/
def exteriorContract (p : ℕ) :
    Module.Dual K U →ₗ[K] (⋀[K]^(p+1) U →ₗ[K] ⋀[K]^p U) where
  toFun d := (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K U)) d).restrict
    fun _ hx => exteriorContract_mem d p hx
  map_add' d e := LinearMap.ext fun x => Subtype.ext (by
    change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K U)) (d+e) x.val =
      CliffordAlgebra.contractLeft d x.val + CliffordAlgebra.contractLeft e x.val
    rw [map_add, LinearMap.add_apply])
  map_smul' c d := LinearMap.ext fun x => Subtype.ext (by
    change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K U)) (c • d) x.val =
      c • CliffordAlgebra.contractLeft d x.val
    rw [map_smul, LinearMap.smul_apply])

theorem coe_exteriorContract (p : ℕ) (d : Module.Dual K U) (x : ⋀[K]^(p+1) U) :
    (exteriorContract p d x : ExteriorAlgebra K U) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K U)) d x.val := rfl

/-- Exterior contraction is natural under every linear map, with the covector pulled back. -/
theorem exterior_map_contract (f : U →ₗ[K] W) (d : Module.Dual K W)
    (x : ExteriorAlgebra K U) :
    ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K U)) (d.comp f) x) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K W)) d (ExteriorAlgebra.map f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero]
    refine Eq.symm ((congrArg _ ((ExteriorAlgebra.map f).commutes r)).trans ?_)
    exact CliffordAlgebra.contractLeft_algebraMap (Q := 0) d r
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | ι_mul x v hx =>
    have h1 (y : ExteriorAlgebra K U) (v : U) : ExteriorAlgebra.map f (CliffordAlgebra.ι 0 v * y) =
        CliffordAlgebra.ι 0 (f v) * ExteriorAlgebra.map f y :=
      (map_mul _ _ _).trans (congrArg (· * _) (ExteriorAlgebra.map_apply_ι f v))
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, h1, h1, hx,
      CliffordAlgebra.contractLeft_ι_mul]
    rfl

theorem exteriorPower_map_contract (p : ℕ) (f : U →ₗ[K] W) (d : Module.Dual K W)
    (x : ⋀[K]^(p+1) U) :
    exteriorPower.map p f (exteriorContract p (d.comp f) x) =
      exteriorContract p d (exteriorPower.map (p+1) f x) := by
  apply Subtype.ext
  rw [exteriorPower.coe_map, coe_exteriorContract, coe_exteriorContract, exteriorPower.coe_map]
  exact exterior_map_contract f d x.val

/-! ### Tensor-valued differentials -/

section TensorKoszul

variable {J : Type w'} [Fintype J]
  {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Tensor-valued Koszul differential formed by multiplication operators
and contraction covectors. -/
def tensorKoszulD (p : ℕ) (m : J → M →ₗ[K] N) (d : J → Module.Dual K U) :
    M ⊗[K] ⋀[K]^(p+1) U →ₗ[K] N ⊗[K] ⋀[K]^p U :=
  ∑ j, TensorProduct.map (m j) (exteriorContract p (d j))

/-- Naturality for every change of exterior generators; with a linear equivalence this
is an invertible change of the Koszul differential. -/
theorem tensorKoszulD_change (p : ℕ) (m : J → M →ₗ[K] N)
    (d : J → Module.Dual K W) (f : U →ₗ[K] W)
    (x : M ⊗[K] ⋀[K]^(p+1) U) :
    TensorProduct.map LinearMap.id (exteriorPower.map p f)
        (tensorKoszulD p m (fun j => (d j).comp f) x) =
      tensorKoszulD p m d
        (TensorProduct.map LinearMap.id (exteriorPower.map (p+1) f) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [tensorKoszulD, LinearMap.sum_apply, TensorProduct.map_tmul, map_sum,
      LinearMap.id_apply, exteriorPower_map_contract]

/-- The exterior-power map of a linear equivalence has its inverse from the inverse map. -/
def exteriorPowerEquiv (p : ℕ) (f : U ≃ₗ[K] W) : ⋀[K]^p U ≃ₗ[K] ⋀[K]^p W where
  toLinearMap := exteriorPower.map p f.toLinearMap
  invFun := exteriorPower.map p f.symm.toLinearMap
  left_inv x := by
    change exteriorPower.map p f.symm.toLinearMap (exteriorPower.map p f.toLinearMap x) = x
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, LinearEquiv.symm_comp,
      exteriorPower.map_id]
    rfl
  right_inv x := by
    change exteriorPower.map p f.toLinearMap (exteriorPower.map p f.symm.toLinearMap x) = x
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, LinearEquiv.comp_symm,
      exteriorPower.map_id]
    rfl

/-- The exterior-power change of basis has an inverse. -/
def tensorExteriorEquiv (p : ℕ) (f : U ≃ₗ[K] W) :
    M ⊗[K] ⋀[K]^p U ≃ₗ[K] M ⊗[K] ⋀[K]^p W :=
  TensorProduct.congr (LinearEquiv.refl K M) (exteriorPowerEquiv p f)

end TensorKoszul


/-! ### Comparison with subset coordinates in characteristic two -/

section ExteriorBasis

open Set.powersetCard

variable [CharP K 2] {J : Type w'} [LinearOrder J] (b : Basis J K U)

omit [CharP K 2] in
theorem exteriorBasis_empty : b.ExteriorAlgebra ∅ = 1 := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (card_empty : (∅ : Finset J).card=0)]
  simp [ExteriorAlgebra.ιMulti_family]

omit [CharP K 2] in
theorem exteriorBasis_singleton (i : J) : b.ExteriorAlgebra {i} = ExteriorAlgebra.ι K (b i) := by
  let s : Set.powersetCard J 1 := ⟨{i}, card_singleton i⟩
  rw [ExteriorAlgebra.basis_apply_powersetCard b s]
  have he : Set.powersetCard.ofFinEmbEquiv.symm s 0 = i := by
    have hmem := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s
      (Set.powersetCard.ofFinEmbEquiv.symm s 0)).mp ⟨0, rfl⟩
    exact mem_singleton.mp hmem
  simp [ExteriorAlgebra.ιMulti_family, he]

/-- In characteristic two, any ordering sign acts as +1 on the exterior algebra. -/
theorem exteriorBasis_insert (i : J) (S : Finset J) (hi : i ∉ S) :
    ExteriorAlgebra.ι K (b i) * b.ExteriorAlgebra S = b.ExteriorAlgebra (insert i S) := by
  let s : Set.powersetCard J 1 := ⟨{i}, card_singleton i⟩
  let t : Set.powersetCard J S.card := ⟨S,rfl⟩
  have hd : Disjoint s.val t.val := by simpa [s,t]
  have h := ExteriorAlgebra.basis_mul_of_disjoint b s t hd
  rw [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union] at h
  change b.ExteriorAlgebra {i} * b.ExteriorAlgebra S =
    (Set.powersetCard.permOfDisjoint hd).sign • b.ExteriorAlgebra ({i} ∪ S) at h
  rw [exteriorBasis_singleton] at h
  rw [Finset.singleton_union] at h
  rw [h]
  rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint hd).sign with hsg | hsg
  · rw [hsg, one_smul]
  · rw [hsg]
    change (-1 : ℤˣ) • b.ExteriorAlgebra (insert i S) = _
    rw [Units.smul_def]
    change (-1 : ℤ) • b.ExteriorAlgebra (insert i S) = _
    rw [← Int.cast_smul_eq_zsmul K, Int.cast_neg, Int.cast_one, CharTwo.neg_one_eq_one, one_smul]

/-- Contracting a coordinate covector deletes the corresponding exterior basis element
when present, and is zero otherwise. -/
theorem exteriorBasis_contract (i : J) (S : Finset J) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K U)) (b.coord i) (b.ExteriorAlgebra S) =
      if i ∈ S then b.ExteriorAlgebra (S.erase i) else 0 := by
  induction S using Finset.induction_on with
  | empty => rw [exteriorBasis_empty, CliffordAlgebra.contractLeft_one]; simp
  | @insert j S hj ih =>
    rw [← exteriorBasis_insert b j S hj]
    change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K U)) (b.coord i)
      (CliffordAlgebra.ι 0 (b j) * b.ExteriorAlgebra S) = _
    rw [CliffordAlgebra.contractLeft_ι_mul, ih]
    by_cases hij : i=j
    · subst j
      simp [hj, Basis.coord_apply]
    · have hcoord : b.coord i (b j) = 0 := by simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hij]
      rw [hcoord, zero_smul, zero_sub]
      by_cases hi : i∈S
      · rw [ite_eq_left hi, ite_eq_left (mem_insert_of_mem hi), erase_insert_of_ne (Ne.symm hij)]
        change -(ExteriorAlgebra.ι K (b j) * b.ExteriorAlgebra (S.erase i)) = _
        rw [← exteriorBasis_insert b j (S.erase i) (fun h => hj (mem_of_mem_erase h)),
          ← neg_one_smul K, CharTwo.neg_one_eq_one, one_smul]
      · simp [hi,hij]


/-- The same coordinate deletion formula in the homogeneous exterior powers. -/
theorem exteriorContract_basis (p : ℕ) (i : J) (s : Set.powersetCard J (p+1)) :
    exteriorContract p (b.coord i) (b.exteriorPower (p+1) s) =
    if hi : i ∈ s.val then b.exteriorPower p
      ⟨s.val.erase i, by change (s.val.erase i).card = p; have := card_erase_add_one hi; have hs : s.val.card=p+1 := s.property; omega⟩ else 0 := by
  apply Subtype.ext
  rw [coe_exteriorContract, ← ExteriorAlgebra.basis_eq_coe_basis b s, exteriorBasis_contract]
  split_ifs with hi
  · rw [← ExteriorAlgebra.basis_eq_coe_basis]
  · rfl

end ExteriorBasis

section CovectorExpansion

variable {J L : Type*} [Fintype J] [Fintype L]
  {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (b : Basis J K U)

/-- Coordinate expansion of a covector in the dual basis. -/
theorem covector_expansion (d : Module.Dual K U) :
    d = ∑ j, d (b j) • b.coord j := by
  apply b.ext
  intro i
  classical
  rw [LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp [Basis.coord_apply]
  · intro j _ hji
    simp [Basis.coord_apply, Finsupp.single_eq_of_ne hji]
  · simp

/-- The tensor Koszul differential can be written in any basis. The new multiplication
operators are the coordinate combinations of the old operators. -/
theorem tensorKoszulD_expand (p : ℕ) (m : L → M →ₗ[K] N) (d : L → Module.Dual K U)
    (x : M ⊗[K] ⋀[K]^(p+1) U) :
    tensorKoszulD p m d x =
      tensorKoszulD p (fun j => ∑ i, d i (b j) • m i) b.coord x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [tensorKoszulD, LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.smul_apply]
    have h (i : L) : exteriorContract p (d i) y =
        ∑ j, d i (b j) • exteriorContract p (b.coord j) y := by
      have he := congrArg (fun d' : Module.Dual K U => exteriorContract p d' y)
        (covector_expansion b (d i))
      simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using he
    simp_rw [h, TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.sum_tmul,
      TensorProduct.smul_tmul']
    rw [Finset.sum_comm]

end CovectorExpansion


namespace RestrictionDiagram

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
  (V : RestrictionDiagram.{v,u,w} ι K)
  {J : Type w'} [Fintype J]

/-- The full array with zeros off one exterior degree is equivalent to the array
on exactly the exterior subsets of that cardinality. -/
def groupEquivSlotPi (p k : ℕ) :
    V.LinearKoszulGroup J p k ≃ₗ[K] (Set.powersetCard J p → V.DegreeCoefficients k) where
  toFun x I := x.val I.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨fun I => if hI : I.card=p then x ⟨I,hI⟩ else 0,
    by intro I hI; change (if h : I.card=p then x ⟨I,h⟩ else 0) = 0; rw [dite_eq_right hI]⟩
  left_inv x := by
    apply Subtype.ext
    funext I
    change (if hI : I.card=p then x.val I else 0) = x.val I
    by_cases hI : I.card=p
    · simp [hI]
    · rw [dite_eq_right hI, x.property I hI]
  right_inv x := by
    funext I
    have hI : I.val.card=p := I.property
    change (if h : I.val.card=p then x ⟨I.val,h⟩ else 0) = x I
    rw [dite_eq_left hI]

/-- Tensor exterior powers and homogeneous slot arrays are the same chain groups, via
the exterior-power basis. -/
def tensorGroupEquiv [LinearOrder J] (b : Basis J K U) (p k : ℕ) :
    V.DegreeCoefficients k ⊗[K] ⋀[K]^p U ≃ₗ[K] V.LinearKoszulGroup J p k :=
  TensorProduct.congr (LinearEquiv.refl K (V.DegreeCoefficients k))
    (b.exteriorPower p).equivFun ≪≫ₗ
    TensorProduct.piScalarRight K K (V.DegreeCoefficients k) (Set.powersetCard J p) ≪≫ₗ
    (V.groupEquivSlotPi p k).symm

omit [Fintype ι] [DecidableEq ι] in
/-- On a pure tensor, the array coordinate at I is the exterior coefficient times
the polynomial-module coefficient. -/
theorem tensorGroupEquiv_tmul [LinearOrder J] (b : Basis J K U) (p k : ℕ)
    (x : V.DegreeCoefficients k) (y : ⋀[K]^p U) (I : Set.powersetCard J p) :
    (V.tensorGroupEquiv b p k (x ⊗ₜ y)).val I.val =
      (b.exteriorPower p).coord I y • x := by
  change (if hI : I.val.card=p then
    TensorProduct.piScalarRight K K (V.DegreeCoefficients k) (Set.powersetCard J p)
      (TensorProduct.congr (LinearEquiv.refl K (V.DegreeCoefficients k))
        (b.exteriorPower p).equivFun (x ⊗ₜ y)) ⟨I.val,hI⟩ else 0) = _
  rw [dite_eq_left (show I.val.card=p from I.property), TensorProduct.congr_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  rfl

/-- Evaluation on exterior slots is linear. -/
def groupEval (p k : ℕ) (I : Finset J) :
    V.LinearKoszulGroup J p k →ₗ[K] V.DegreeCoefficients k where
  toFun x := x.val I
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype J] in
theorem groupEval_apply (p k : ℕ) (I : Finset J)
    (x : V.LinearKoszulGroup J p k) : V.groupEval p k I x = x.val I := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Evaluation of a pure tensor at an exterior basis element. -/
theorem tensorGroupEquiv_basis_tmul [LinearOrder J] (b : Basis J K U) (p k : ℕ)
    (x : V.DegreeCoefficients k) (S : Set.powersetCard J p) (I : Finset J) :
    (V.tensorGroupEquiv b p k (x ⊗ₜ b.exteriorPower p S)).val I =
      if I = S.val then x else 0 := by
  by_cases hI : I.card=p
  · let T : Set.powersetCard J p := ⟨I,hI⟩
    have h := V.tensorGroupEquiv_tmul b p k x (b.exteriorPower p S) T
    change (V.tensorGroupEquiv b p k (x ⊗ₜ b.exteriorPower p S)).val I =
      (b.exteriorPower p).coord T (b.exteriorPower p S) • x at h
    rw [h, Basis.coord_apply, Basis.repr_self]
    by_cases he : I=S.val
    · have hTS : T=S := Subtype.ext he
      simp [he,hTS]
    · have hTS : T ≠ S := fun h => he (congrArg Subtype.val h)
      simp [he,Finsupp.single_eq_of_ne hTS]
  · have he : I ≠ S.val := fun h => hI (h ▸ (show S.val.card=p from S.property))
    rw [ite_eq_right he, (V.tensorGroupEquiv b p k (x ⊗ₜ b.exteriorPower p S)).property I hI]


section ArrayComparison

variable [LinearOrder J] [CharP K 2] (b : Basis J K U)

/-- Tensor basis differential and the subset differential agree on pure basis
tensors. -/
theorem tensorGroupEquiv_D_basis (forms : J → ι → K) (p k : ℕ)
    (x : V.DegreeCoefficients k) (S : Set.powersetCard J (p+1)) :
    V.tensorGroupEquiv b p (k+1)
        (tensorKoszulD p (fun i => V.linearMul (forms i) k) b.coord
          (x ⊗ₜ b.exteriorPower (p+1) S)) =
      V.linearKoszulD forms p k (V.tensorGroupEquiv b (p+1) k
        (x ⊗ₜ b.exteriorPower (p+1) S)) := by
  apply Subtype.ext
  funext I
  change V.groupEval p (k+1) I
      (V.tensorGroupEquiv b p (k+1) (tensorKoszulD p
        (fun i => V.linearMul (forms i) k) b.coord (x ⊗ₜ b.exteriorPower (p+1) S))) =
    V.linearKoszulBoundary forms k
      (V.tensorGroupEquiv b (p+1) k (x ⊗ₜ b.exteriorPower (p+1) S)).val I
  simp only [tensorKoszulD, LinearMap.sum_apply, TensorProduct.map_tmul, map_sum,
    V.linearKoszulBoundary_apply]
  have hterm (j : J) : V.groupEval p (k+1) I
      (V.tensorGroupEquiv b p (k+1) (V.linearMul (forms j) k x ⊗ₜ
        exteriorContract p (b.coord j) (b.exteriorPower (p+1) S))) =
    if j ∈ S.val ∧ I = S.val.erase j then V.linearMul (forms j) k x else 0 := by
    rw [exteriorContract_basis]
    by_cases hj : j ∈ S.val
    · rw [dite_eq_left hj, V.groupEval_apply, V.tensorGroupEquiv_basis_tmul]
      simp [hj]
    · rw [dite_eq_right hj, TensorProduct.tmul_zero, map_zero, map_zero]
      simp [hj]
  simp_rw [hterm, V.tensorGroupEquiv_basis_tmul]
  have hset : (univ \ I : Finset J) = univ.filter (fun j => j ∉ I) := by ext j; simp
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : j ∈ S.val ∧ I=S.val.erase j ↔ j ∉ I ∧ insert j I=S.val := by
    constructor
    · rintro ⟨hj,rfl⟩
      exact ⟨notMem_erase _ _, insert_erase hj⟩
    · rintro ⟨hj,he⟩
      rw [← he, erase_insert hj]
      exact ⟨mem_insert_self _ _, rfl⟩
  simp only [he]
  by_cases h : j ∈ I
  · simp [h]
  · by_cases he' : insert j I=S.val <;> simp [h,he']

/-- Full tensor-versus-array differential compatibility, by spanning with
exterior basis tensors. -/
theorem tensorGroupEquiv_D (forms : J → ι → K) (p k : ℕ)
    (z : V.DegreeCoefficients k ⊗[K] ⋀[K]^(p+1) U) :
    V.tensorGroupEquiv b p (k+1)
        (tensorKoszulD p (fun i => V.linearMul (forms i) k) b.coord z) =
      V.linearKoszulD forms p k (V.tensorGroupEquiv b (p+1) k z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    have hy : y = ∑ S, (b.exteriorPower (p+1)).repr y S • b.exteriorPower (p+1) S :=
      ((b.exteriorPower (p+1)).sum_repr y).symm
    rw [hy]
    simp_rw [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
      V.tensorGroupEquiv_D_basis b forms p k x]


omit [Fintype ι] [DecidableEq ι] [CharP K 2] in
/-- Changing support coefficients commutes with the tensor-to-slot equivalence. -/
theorem tensorGroupEquiv_natural {Y : RestrictionDiagram.{v,u,w} ι K} (f : Hom V Y)
    (p k : ℕ) (z : V.DegreeCoefficients k ⊗[K] ⋀[K]^p U) :
    f.mapLinearKoszulGroup p k (V.tensorGroupEquiv b p k z) =
      Y.tensorGroupEquiv b p k (TensorProduct.map (f.mapDegree k) LinearMap.id z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    apply Subtype.ext
    funext I
    by_cases hI : I.card=p
    · let T : Set.powersetCard J p := ⟨I,hI⟩
      change f.mapDegree k ((V.tensorGroupEquiv b p k (x ⊗ₜ y)).val T.val) =
        (Y.tensorGroupEquiv b p k
          (TensorProduct.map (f.mapDegree k) LinearMap.id (x ⊗ₜ y))).val T.val
      rw [V.tensorGroupEquiv_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        Y.tensorGroupEquiv_tmul, map_smul]
    · rw [(f.mapLinearKoszulGroup p k (V.tensorGroupEquiv b p k (x ⊗ₜ y))).property I hI,
        (Y.tensorGroupEquiv b p k
          (TensorProduct.map (f.mapDegree k) LinearMap.id (x ⊗ₜ y))).property I hI]

end ArrayComparison

section ActualChange

variable {L : Type*} [Fintype L] [LinearOrder L] [LinearOrder J] [CharP K 2]
  (b : Basis J K U) (c : Basis L K U)

/-- The transformed linear forms, obtained from the matrix of the given linear
map in the two bases. -/
def transformedForms (f : U →ₗ[K] U) (forms : L → ι → K) (j : J) : ι → K :=
  ∑ i, c.coord i (f (b j)) • forms i

omit [Fintype J] [LinearOrder L] [LinearOrder J] [CharP K 2] in
theorem linearMul_transformedForms (f : U →ₗ[K] U) (forms : L → ι → K) (j : J) (k : ℕ) :
    V.linearMul (transformedForms b c f forms j) k =
      ∑ i, c.coord i (f (b j)) • V.linearMul (forms i) k := by
  change V.linearMulMap k (∑ i, c.coord i (f (b j)) • forms i) = _
  simp only [map_sum, map_smul]
  rfl

/-- Change of basis isomorphism between the homogeneous finite Koszul array groups. -/
def basisChangeGroupEquiv (f : U ≃ₗ[K] U) (p k : ℕ) :
    V.LinearKoszulGroup J p k ≃ₗ[K] V.LinearKoszulGroup L p k :=
  (V.tensorGroupEquiv b p k).symm ≪≫ₗ tensorExteriorEquiv p f ≪≫ₗ
    V.tensorGroupEquiv c p k

omit [Fintype ι] [DecidableEq ι] [CharP K 2] in
theorem tensorExteriorEquiv_apply (f : U ≃ₗ[K] U) (p k : ℕ)
    (z : V.DegreeCoefficients k ⊗[K] ⋀[K]^p U) :
    tensorExteriorEquiv p f z =
      TensorProduct.map LinearMap.id (exteriorPower.map p f.toLinearMap) z := rfl

/-- The basis change intertwines the arbitrary linear-form Koszul differentials.
No regularity hypothesis on the forms or on the coefficient diagram is required. -/
theorem basisChangeGroupEquiv_D (f : U ≃ₗ[K] U) (forms : L → ι → K) (p k : ℕ)
    (x : V.LinearKoszulGroup J (p+1) k) :
    V.basisChangeGroupEquiv b c f p (k+1)
      (V.linearKoszulD (transformedForms b c f.toLinearMap forms) p k x) =
    V.linearKoszulD forms p k (V.basisChangeGroupEquiv b c f (p+1) k x) := by
  obtain ⟨z,rfl⟩ := (V.tensorGroupEquiv b (p+1) k).surjective x
  simp only [basisChangeGroupEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [← V.tensorGroupEquiv_D b, LinearEquiv.symm_apply_apply, V.tensorExteriorEquiv_apply,
    V.tensorExteriorEquiv_apply, ← V.tensorGroupEquiv_D c]
  congr 1
  have he := tensorKoszulD_change p (fun i => V.linearMul (forms i) k) c.coord f.toLinearMap z
  rw [tensorKoszulD_expand b] at he
  simpa only [LinearMap.comp_apply, V.linearMul_transformedForms b c] using he

omit [Fintype ι] [DecidableEq ι] [CharP K 2] in
/-- Change of exterior basis is natural in the coefficient diagram. It therefore
intertwines the vertical differentials of a cochain diagram, not just horizontal ones. -/
theorem basisChangeGroupEquiv_natural {Y : RestrictionDiagram.{v,u,w} ι K}
    (g : Hom V Y) (f : U ≃ₗ[K] U) (p k : ℕ) (x : V.LinearKoszulGroup J p k) :
    g.mapLinearKoszulGroup p k (V.basisChangeGroupEquiv b c f p k x) =
      Y.basisChangeGroupEquiv b c f p k (g.mapLinearKoszulGroup p k x) := by
  obtain ⟨z,rfl⟩ := (V.tensorGroupEquiv b p k).surjective x
  simp only [basisChangeGroupEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [V.tensorGroupEquiv_natural c, V.tensorGroupEquiv_natural b,
    LinearEquiv.symm_apply_apply, V.tensorExteriorEquiv_apply, Y.tensorExteriorEquiv_apply]
  congr 1
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp

end ActualChange
end RestrictionDiagram

end TopComb.Leray.ShatterKoszul
