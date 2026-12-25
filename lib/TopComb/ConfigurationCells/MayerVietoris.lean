module

public import TopComb.Cohomology.LerayHirschCover
public import TopComb.Cohomology.ModTwo.CupProducts
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

@[expose] public section

/-!
# The Mayer–Vietoris sequence of two open subsets with mod-2 coefficients

For open subsets `U`, `V` of a space `Z` the groups `Hⁱ(U ∪ V)`, `Hⁱ(U) × Hⁱ(V)` and `Hⁱ(U ∩ V)`
with coefficients in `𝔽₂` form a long exact sequence of vector spaces and linear maps
(`ConfigurationCells.exists_mayerVietoris`), in which all maps except the connecting ones are
restrictions `ConfigurationCells.res`. The file also contains the invariance of the groups under
homotopy equivalences (`pullHomotopyEquiv`) and the description of `H⁰` by values at points
(`value`).
-/

noncomputable section

namespace TopComb.ConfigurationCells

open CategoryTheory MonoidalCategory TauCeti Module Topology
open TopComb.Height (F R H)
open TopComb.Postnikov (pull pull_comp pull_id pull_homotopic)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### Homotopy equivalences -/

/-- A homotopy equivalence induces isomorphisms in cohomology. -/
def pullHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (i : ℕ) : H Y i ≃ₗ[F] H X i :=
  LinearEquiv.ofLinearMap (pull e.toFun R i).hom (pull e.invFun R i).hom
    (LinearMap.ext fun x ↦ by
      refine (pull_comp e.toFun e.invFun R i x).symm.trans ?_
      rw [pull_homotopic e.left_inv]
      exact pull_id x)
    (LinearMap.ext fun y ↦ by
      refine (pull_comp e.invFun e.toFun R i y).symm.trans ?_
      rw [pull_homotopic e.right_inv]
      exact pull_id y)

@[simp] theorem pullHomotopyEquiv_apply (e : ContinuousMap.HomotopyEquiv X Y) (i : ℕ) (y : H Y i) :
    pullHomotopyEquiv e i y = pull e.toFun R i y := rfl

/-! ### Degree zero -/

/-- The value of a class of degree zero at a point. -/
def value (x : X) : H X 0 →ₗ[F] F := singularCohomologyZeroEval (k := F) (X := TopCat.of X) x

theorem value_ext {u v : H X 0} (h : ∀ x : X, value x u = value x v) : u = v :=
  singularCohomologyZero_ext (k := F) (X := TopCat.of X) h

@[simp] theorem value_pull (f : C(X, Y)) (x : X) (u : H Y 0) :
    value x (pull f R 0 u) = value (f x) u :=
  singularCohomologyZeroEval_naturality (k := F) (TopCat.ofHom f) x u

theorem value_eq_of_joined {x y : X} (h : Joined x y) (u : H X 0) : value x u = value y u :=
  singularCohomologyZeroEval_eq_of_joined (k := F) (X := TopCat.of X) h u

theorem exists_value_eq (f : X → F) (hf : ∀ x y, Joined x y → f x = f y) :
    ∃ u : H X 0, ∀ x, value x u = f x :=
  exists_singularCohomologyZeroEval_eq (k := F) (X := TopCat.of X) f hf

/-- The group `H⁰` of a path-connected space is one-dimensional. -/
def valueEquiv [PathConnectedSpace X] (x : X) : H X 0 ≃ₗ[F] F :=
  LinearEquiv.ofBijective (value x)
    ⟨fun _ _ h ↦ value_ext fun y ↦ by
      rw [← value_eq_of_joined (PathConnectedSpace.joined x y),
        ← value_eq_of_joined (PathConnectedSpace.joined x y), h],
      fun t ↦ (exists_value_eq (fun _ : X ↦ t) fun _ _ _ ↦ rfl).imp fun _ h ↦ h x⟩

/-! ### Restrictions and the exact sequence -/

/-- The restriction `Hⁱ(B) → Hⁱ(A)` for subsets `A ⊆ B` of a space. -/
def res {A B : Set Z} (h : A ⊆ B) (i : ℕ) : H B i →ₗ[F] H A i :=
  (pull (ContinuousMap.inclusion h) R i).hom

theorem res_apply {A B : Set Z} (h : A ⊆ B) (i : ℕ) (x : H B i) :
    res h i x = pull (ContinuousMap.inclusion h) R i x := rfl

theorem res_res {A B D : Set Z} (h : A ⊆ B) (h' : B ⊆ D) (i : ℕ) (x : H D i) :
    res h i (res h' i x) = res (h.trans h') i x :=
  (pull_comp (ContinuousMap.inclusion h) (ContinuousMap.inclusion h') R i x).symm

@[simp] theorem value_res {A B : Set Z} (h : A ⊆ B) (x : A) (u : H B 0) :
    value x (res h 0 u) = value (⟨x.1, h x.2⟩ : B) u :=
  value_pull _ x u

/-- The homeomorphism from a subset of a subspace to the corresponding subset of the space. -/
def innerHomeomorph {A B : Set Z} (h : A ⊆ B) (A' : Set B) (hA' : ∀ x : B, x ∈ A' ↔ x.1 ∈ A) :
    A' ≃ₜ A where
  toFun x := ⟨x.1.1, (hA' _).mp x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, (hA' _).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {U V : Set Z}

/-- The restriction `Hⁱ(U ∪ V) → Hⁱ(U) × Hⁱ(V)`. -/
def toProd (U V : Set Z) (i : ℕ) : H ↥(U ∪ V) i →ₗ[F] H U i × H V i :=
  (res Set.subset_union_left i).prod (res Set.subset_union_right i)

/-- The difference `Hⁱ(U) × Hⁱ(V) → Hⁱ(U ∩ V)` of the restrictions. -/
def fromProd (U V : Set Z) (i : ℕ) : H U i × H V i →ₗ[F] H ↥(U ∩ V) i :=
  (res Set.inter_subset_left i).coprod (-res Set.inter_subset_right i)

/-- Exactness is transported along linear equivalences. -/
theorem exact_of_equiv {A B D A' B' D' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup D'] [Module F A] [Module F B] [Module F D]
    [Module F A'] [Module F B'] [Module F D'] {f : A →ₗ[F] B} {g : B →ₗ[F] D} {f' : A' →ₗ[F] B'}
    {g' : B' →ₗ[F] D'} (a : A ≃ₗ[F] A') (b : B ≃ₗ[F] B') (d : D ≃ₗ[F] D')
    (h₁ : ∀ x, f' (a x) = b (f x)) (h₂ : ∀ x, g' (b x) = d (g x)) (h : Function.Exact f' g') :
    Function.Exact f g := fun y ↦ by
  rw [← d.map_eq_zero_iff, ← h₂, h (b y)]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨a.symm x, b.injective ?_⟩
    rw [← h₁, a.apply_symm_apply, hx]
  · rintro ⟨x, rfl⟩
    exact ⟨a x, h₁ x⟩

/-- The Mayer–Vietoris sequence of an open cover of a space by two sets. -/
theorem exists_mayerVietoris_cover {U V : Set Z} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ∪ V = Set.univ) :
    ∃ δ : ∀ i, H ↥(U ∩ V) i →ₗ[F] H Z (i + 1),
      (∀ i, Function.Exact ((pull (ContinuousMap.subtypeVal U) R i).hom.prod
        (pull (ContinuousMap.subtypeVal V) R i).hom) (fromProd U V i)) ∧
      (∀ i, Function.Exact (fromProd U V i) (δ i)) ∧
      (∀ i, Function.Exact (δ i) ((pull (ContinuousMap.subtypeVal U) R (i + 1)).hom.prod
        (pull (ContinuousMap.subtypeVal V) R (i + 1)).hom)) ∧
      Function.Injective ((pull (ContinuousMap.subtypeVal U) R 0).hom.prod
        (pull (ContinuousMap.subtypeVal V) R 0).hom) :=
  ⟨fun i ↦ (TopCat.singularCohomologyMayerVietorisδ (X := TopCat.of Z) (U := U) (V := V)
      (ModuleCat.of F F) F R hU hV h i (i + 1) rfl).hom,
    fun i ↦ exact_baseToProd_baseFromProd (Y := TopCat.of Z) (M := R) hU hV h i,
    fun i ↦ exact_baseFromProd_δ (Y := TopCat.of Z) (M := R) hU hV h i,
    fun i ↦ exact_δ_baseToProd (Y := TopCat.of Z) (M := R) hU hV h i,
    injective_baseToProd_zero (Y := TopCat.of Z) (M := R) hU hV h⟩

/-- The subset of the subspace `U ∪ V` given by a subset of the space. -/
abbrev inner (U V A : Set Z) : Set ↥(U ∪ V) := {x | x.1 ∈ A}

/-- The comparison of the middle terms. -/
def innerProdEquiv (U V : Set Z) (i : ℕ) :
    (H U i × H V i) ≃ₗ[F] (H (inner U V U) i × H (inner U V V) i) :=
  (pullHomotopyEquiv (innerHomeomorph Set.subset_union_left (inner U V U)
    fun _ ↦ Iff.rfl).toHomotopyEquiv i).prodCongr
  (pullHomotopyEquiv (innerHomeomorph Set.subset_union_right (inner U V V)
    fun _ ↦ Iff.rfl).toHomotopyEquiv i)

/-- The comparison of the terms of the intersection. -/
def innerInterEquiv (U V : Set Z) (i : ℕ) :
    H ↥(U ∩ V) i ≃ₗ[F] H ↥(inner U V U ∩ inner U V V) i :=
  pullHomotopyEquiv (innerHomeomorph (Set.inter_subset_left.trans Set.subset_union_left)
    (inner U V U ∩ inner U V V) fun _ ↦ Iff.rfl).toHomotopyEquiv i

theorem innerProdEquiv_toProd (i : ℕ) (x : H ↥(U ∪ V) i) :
    (pull (ContinuousMap.subtypeVal (inner U V U)) R i).hom.prod
        (pull (ContinuousMap.subtypeVal (inner U V V)) R i).hom x =
      innerProdEquiv U V i (toProd U V i x) :=
  Prod.ext
    (pull_comp (innerHomeomorph Set.subset_union_left (inner U V U)
      fun _ ↦ Iff.rfl).toHomotopyEquiv.toFun (ContinuousMap.inclusion Set.subset_union_left) R i x)
    (pull_comp (innerHomeomorph Set.subset_union_right (inner U V V)
      fun _ ↦ Iff.rfl).toHomotopyEquiv.toFun (ContinuousMap.inclusion Set.subset_union_right) R i x)

theorem fromProd_innerProdEquiv (i : ℕ) (z : H U i × H V i) :
    fromProd (inner U V U) (inner U V V) i (innerProdEquiv U V i z) =
      innerInterEquiv U V i (fromProd U V i z) := by
  obtain ⟨x, y⟩ := z
  let c := (innerHomeomorph (Set.inter_subset_left.trans Set.subset_union_left)
    (inner U V U ∩ inner U V V) fun _ ↦ Iff.rfl).toHomotopyEquiv.toFun
  have e₁ : res Set.inter_subset_left i (innerProdEquiv U V i (x, y)).1 =
      innerInterEquiv U V i (res Set.inter_subset_left i x) :=
    (pull_comp (ContinuousMap.inclusion Set.inter_subset_left) (innerHomeomorph
      Set.subset_union_left (inner U V U) fun _ ↦ Iff.rfl).toHomotopyEquiv.toFun R i x).symm.trans
      (pull_comp c (ContinuousMap.inclusion Set.inter_subset_left) R i x)
  have e₂ : res Set.inter_subset_right i (innerProdEquiv U V i (x, y)).2 =
      innerInterEquiv U V i (res Set.inter_subset_right i y) :=
    (pull_comp (ContinuousMap.inclusion Set.inter_subset_right) (innerHomeomorph
      Set.subset_union_right (inner U V V) fun _ ↦ Iff.rfl).toHomotopyEquiv.toFun R i y).symm.trans
      (pull_comp c (ContinuousMap.inclusion Set.inter_subset_right) R i y)
  simp only [fromProd, LinearMap.coprod_apply, LinearMap.neg_apply, map_add, map_neg, e₁, e₂]

/-- **The Mayer–Vietoris sequence** of two open subsets `U` and `V` of a space, with coefficients in
`𝔽₂`. -/
theorem exists_mayerVietoris (hU : IsOpen U) (hV : IsOpen V) :
    ∃ δ : ∀ i, H ↥(U ∩ V) i →ₗ[F] H ↥(U ∪ V) (i + 1),
      (∀ i, Function.Exact (toProd U V i) (fromProd U V i)) ∧
      (∀ i, Function.Exact (fromProd U V i) (δ i)) ∧
      (∀ i, Function.Exact (δ i) (toProd U V (i + 1))) ∧
      Function.Injective (toProd U V 0) := by
  obtain ⟨δ, h₁, h₂, h₃, h₄⟩ := exists_mayerVietoris_cover (U := inner U V U) (V := inner U V V)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (Set.eq_univ_of_forall fun x ↦ x.2)
  refine ⟨fun i ↦ δ i ∘ₗ (innerInterEquiv U V i).toLinearMap, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun x y hxy ↦ h₄ ?_⟩
  · exact exact_of_equiv (.refl F _) _ _ (innerProdEquiv_toProd i) (fromProd_innerProdEquiv i)
      (h₁ i)
  · exact exact_of_equiv _ _ (.refl F _) (fromProd_innerProdEquiv i) (fun _ ↦ rfl) (h₂ i)
  · exact exact_of_equiv _ (.refl F _) _ (fun _ ↦ rfl) (innerProdEquiv_toProd (i + 1)) (h₃ i)
  · rw [innerProdEquiv_toProd, innerProdEquiv_toProd, hxy]

end TopComb.ConfigurationCells
