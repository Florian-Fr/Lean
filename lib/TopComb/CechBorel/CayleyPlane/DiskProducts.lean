module

public import TopComb.CechBorel.DualitySpheres

/-!
# The relative cross product of two disks

Let `V` be a real inner product space of finite dimension `n ≥ 0` with unit disk `D` and unit sphere
`∂D ⊆ D`, and `R` a commutative ring.

* `TopComb.Cech.IsModuleGenerator`: an element `x` of an `R`-module `M` with `R ≅ M`, `r ↦ r x`.
* `TopComb.Cech.relPull`: the map `f^* : Ȟⁿ(Y, B; R) → Ȟⁿ(X, A; R)` of a continuous map of pairs.
* `TopComb.Cech.isLerayHirsch_unitDisk`: for a closed pair `(X, A)` with flat cohomology the cross
  product `Ȟ^*(D, ∂D; R) ⊗ Ȟ^*(X, A; R) → Ȟ^*(D × X, D × A ∪ ∂D × X; R)` is bijective. The disk is
  a cube, and its boundary is a finite union of convex sets.
* `TopComb.Cech.isModuleGenerator_diskCross`: if `e` and `e'` generate `Ȟⁿ(D, ∂D; R)`, then
  `pr₂^*e ∪ pr₁^*e'` generates `Ȟ²ⁿ(D × D, D × ∂D ∪ ∂D × D; R)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set DirectSum TensorProduct Topology Metric Module

universe u v

namespace TopComb.Cech

section Generator

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

variable (R) in
/-- The element `x` freely generates the `R`-module `M`: the map `R → M`, `r ↦ r x`, is
bijective. -/
def IsModuleGenerator (x : M) : Prop :=
  Function.Bijective fun r : R => r • x

theorem IsModuleGenerator.map {x : M} (hx : IsModuleGenerator R x) {f : M →ₗ[R] N}
    (hf : Function.Bijective f) : IsModuleGenerator R (f x) := by
  have e : (fun r : R => r • f x) = f ∘ fun r => r • x := funext fun r => (map_smul f r x).symm
  rw [IsModuleGenerator, e]
  exact hf.comp hx

theorem IsModuleGenerator.of_map {x : M} {f : M →ₗ[R] N} (hf : Function.Bijective f)
    (hx : IsModuleGenerator R (f x)) : IsModuleGenerator R x := by
  have e : (fun r : R => r • f x) = f ∘ fun r => r • x := funext fun r => (map_smul f r x).symm
  rw [IsModuleGenerator, e] at hx
  exact (Function.Bijective.of_comp_iff' hf _).1 hx

theorem isModuleGenerator_one : IsModuleGenerator R (1 : R) := by
  have e : (fun r : R => r • (1 : R)) = id := funext fun r => mul_one r
  rw [IsModuleGenerator, e]
  exact Function.bijective_id

theorem exists_isModuleGenerator (e : M ≃ₗ[R] R) : ∃ x : M, IsModuleGenerator R x :=
  ⟨e.symm 1, isModuleGenerator_one.map (f := e.symm.toLinearMap) e.symm.bijective⟩

theorem IsModuleGenerator.unit_smul {x : M} (hx : IsModuleGenerator R x) {c : R} (hc : IsUnit c) :
    IsModuleGenerator R (c • x) := by
  obtain ⟨c, rfl⟩ := hc
  refine hx.map (f := LinearMap.lsmul R M (c : R)) ⟨fun a b h => ?_, fun y => ⟨(c⁻¹ : Rˣ) • y, ?_⟩⟩
  · exact MulAction.injective c h
  · exact smul_inv_smul c y

theorem IsModuleGenerator.exists_eq {x : M} (hx : IsModuleGenerator R x) (y : M) :
    ∃ r : R, y = r • x :=
  (hx.2 y).imp fun _ h => h.symm

/-- Two generators differ by a unit. -/
theorem IsModuleGenerator.exists_unit {x y : M} (hx : IsModuleGenerator R x)
    (hy : IsModuleGenerator R y) : ∃ c : Rˣ, y = (c : R) • x := by
  obtain ⟨c, hc⟩ := hx.exists_eq y
  obtain ⟨d, hd⟩ := hy.exists_eq x
  have h1 : c * d = 1 := hy.1 (by
    change (c * d) • y = (1 : R) • y
    rw [mul_smul, ← hd, ← hc, one_smul])
  exact ⟨Units.mkOfMulEqOne c d h1, hc⟩

end Generator

section Pull

variable (R : Type v) [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z}

/-- **The map of a continuous map of pairs** `f : (X, A) → (Y, B)` in Čech cohomology with
coefficients in a commutative ring. -/
abbrev relPull {f : X → Y} (hf : Continuous f) (hAB : A ⊆ f ⁻¹' B) (n : ℕ) :
    RelCohomology R Y B n →ₗ[R] RelCohomology R X A n :=
  (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) n hf (punit_equivariant f) hAB).hom

variable {R}

theorem relPull_relPull {f : X → Y} (hf : Continuous f) {g : Y → Z} (hg : Continuous g)
    {h : X → Z} (hh : Continuous h) (e : ∀ x, g (f x) = h x) (hAB : A ⊆ f ⁻¹' B)
    (hBC : B ⊆ g ⁻¹' C) (hAC : A ⊆ h ⁻¹' C) {n : ℕ} (x : RelCohomology R Z C n) :
    relPull R hf hAB n (relPull R hg hBC n x) = relPull R hh hAC n x :=
  cohomologyMap_cohomologyMap_apply _ n hf hg hh e hAB hBC hAC x

theorem relPull_eq_self {f : X → X} (hf : Continuous f) (e : ∀ x, f x = x) (hA : A ⊆ f ⁻¹' A)
    {n : ℕ} (x : RelCohomology R X A n) : relPull R hf hA n x = x := by
  obtain rfl : f = id := funext e
  have h := cohomologyMap_id (G := PUnit.{1}) (X := X) (k := .rel) (A := A)
    (M := Smith.fieldCoeff.{v, u} R) (n := n) hf (fun _ _ => rfl) hA
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

/-- The product `Ȟⁱ(X, A; R) × Ȟʲ(X, B; R) → Ȟⁿ(X, C; R)`, `i + j = n`, `C ⊆ A ∪ B`. -/
abbrev relProd {A B C : Set X} (hC : C ⊆ A ∪ B) {i j n : ℕ} (h : i + j = n) :
    RelCohomology R X A i →ₗ[R] RelCohomology R X B j →ₗ[R] RelCohomology R X C n :=
  cup (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R)) hC h

theorem relPull_relProd {f : X → Y} (hf : Continuous f) {A B C : Set Y} {A' B' C' : Set X}
    (hC : C ⊆ A ∪ B) (hC' : C' ⊆ A' ∪ B') (hA : A' ⊆ f ⁻¹' A) (hB : B' ⊆ f ⁻¹' B)
    (hCC : C' ⊆ f ⁻¹' C) {i j n : ℕ} (h : i + j = n) (x : RelCohomology R Y A i)
    (y : RelCohomology R Y B j) : relPull R hf hCC n (relProd hC h x y) =
      relProd hC' h (relPull R hf hA i x) (relPull R hf hB j y) :=
  cohomologyMap_cup hf _ _ _ _ _ _ _ h x y

end Pull

section Disk

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- **The unit disk is a cube**: there is a continuous injective map of the unit disk of `V`,
`dim V = n`, onto `[-1, 1]ⁿ` that takes the unit sphere, and nothing else, to the boundary. -/
theorem exists_unitDisk_cube : ∃ φ : UnitDisk V → Fin (finrank ℝ V) → ℝ, Continuous φ ∧
    Function.Injective φ ∧ range φ = closedBall 0 1 ∧
      φ ⁻¹' sphere (0 : Fin (finrank ℝ V) → ℝ) 1 = unitDiskBoundary V := by
  let n := finrank ℝ V
  let e : V ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let s : Set V := e ⁻¹' closedBall 0 1
  have hs : IsCompact s := e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)
  have hf : frontier s = e ⁻¹' sphere 0 1 :=
    (e.toHomeomorph.preimage_frontier (closedBall 0 1)).symm.trans
      (congrArg _ (frontier_closedBall 0 one_ne_zero))
  have hne : (interior s).Nonempty := ⟨0, by
    refine mem_interior_iff_mem_nhds.2 (e.continuous.continuousAt.preimage_mem_nhds ?_)
    rw [map_zero]
    exact closedBall_mem_nhds 0 one_pos⟩
  obtain ⟨h, -, hc, hh⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    ((convex_closedBall (0 : Fin n → ℝ) 1).linear_preimage e.toLinearEquiv.toLinearMap) hne
    hs.isBounded
  have hc' : h '' s = closedBall 0 1 := by
    rw [← hc]
    exact congrArg _ (hs.isClosed.closure_eq).symm
  have hh' : h '' frontier s = sphere 0 1 := hh
  refine ⟨fun x => e (h.symm x), e.continuous.comp (h.symm.continuous.comp continuous_subtype_val),
    e.injective.comp (h.symm.injective.comp Subtype.val_injective), ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      rw [← hc'] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      change e (h.symm (h z)) ∈ _
      rw [h.symm_apply_apply]
      exact hz
    · intro hy
      have hz : e.symm y ∈ s := by
        rw [mem_preimage, e.apply_symm_apply]
        exact hy
      refine ⟨⟨h (e.symm y), hc' ▸ mem_image_of_mem h hz⟩, ?_⟩
      simp
  · ext x
    have h1 : e (h.symm x) ∈ sphere (0 : Fin n → ℝ) 1 ↔ h.symm x ∈ frontier s := by rw [hf]; rfl
    have h2 : h.symm x ∈ frontier s ↔ (x : V) ∈ sphere (0 : V) 1 := by
      rw [← hh', Homeomorph.image_eq_preimage_symm]
      rfl
    exact h1.trans (h2.trans mem_sphere_zero_iff_norm)

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] [ParacompactSpace X]
  [T2Space X] {A : Set X}

variable (R V) in
/-- **The relative Künneth formula for a disk**: the cross product
`Ȟ^*(D, ∂D; R) ⊗ Ȟ^*(X, A; R) → Ȟ^*(D × X, D × A ∪ ∂D × X; R)` is bijective, `A` closed and
`Ȟ^*(X, A; R)` flat. -/
theorem isLerayHirsch_unitDisk (hA : IsClosed A) [Module.Flat R (⨁ j, RelCohomology R X A j)] :
    IsLerayHirsch (continuous_fst : Continuous (Prod.fst : UnitDisk V × X → UnitDisk V))
      (sndMap R (UnitDisk V) A) (unitDiskBoundary V) := by
  obtain ⟨φ, hφ, hi, hr, hs⟩ := exists_unitDisk_cube V
  have e : φ ⁻¹' ⋃ D ∈ cubeFaces (finrank ℝ V), D = unitDiskBoundary V := by
    rw [← hs]
    ext x
    rw [mem_preimage, mem_preimage, mem_sphere_iff_cubeFaces (hr ▸ mem_range_self x)]
    simp only [mem_iUnion, exists_prop]
  rw [← e]
  exact isLerayHirsch_preimage_of_convex hA (cubeFaces _)
    (fun D hD => isClosed_convex_of_mem_cubeFaces hD) hφ hi (hr ▸ convex_closedBall _ _)
    bijective_fibreRestrict_sndMap

/-- A graded module that is zero except in degree `n`, where it is generated by `x`. -/
theorem isModuleGenerator_lof {W : ℕ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    {n : ℕ} (h : ∀ i, i ≠ n → Subsingleton (W i)) {x : W n} (hx : IsModuleGenerator R x) :
    IsModuleGenerator R (DirectSum.lof R ℕ W n x) := by
  refine hx.map ⟨DirectSum.of_injective n, fun y => ⟨y n, DFinsupp.ext fun i => ?_⟩⟩
  by_cases hi : i = n
  · subst hi
    exact DirectSum.of_eq_same _ _
  · exact (h i hi).elim _ _

theorem IsModuleGenerator.tmul {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {x : M} {y : N} (hx : IsModuleGenerator R x) (hy : IsModuleGenerator R y) :
    IsModuleGenerator R (x ⊗ₜ[R] y) := by
  let f := TensorProduct.congr
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M x) hx)
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R N y) hy)
  have h1 : IsModuleGenerator R ((1 : R) ⊗ₜ[R] (1 : R)) :=
    .of_map (f := (TensorProduct.lid R R).toLinearMap) (TensorProduct.lid R R).bijective
      (by simpa using isModuleGenerator_one)
  have h2 := h1.map (f := f.toLinearMap) f.bijective
  have h3 : f ((1 : R) ⊗ₜ[R] (1 : R)) = x ⊗ₜ[R] y := by
    refine (TensorProduct.congr_tmul _ _ _ _).trans ?_
    exact congrArg₂ _ (one_smul R x) (one_smul R y)
  exact h3 ▸ h2

/-- **The cross product of two generators of disks**: if `e` and `e'` generate `Ȟⁿ(D, ∂D; R)`,
`n = dim V`, then `pr₂^*e ∪ pr₁^*e'` generates `Ȟ²ⁿ(D × D, D × ∂D ∪ ∂D × D; R)`. -/
theorem isModuleGenerator_diskCross {n m : ℕ} (hV : finrank ℝ V = n) (hm : n + n = m)
    {e e' : RelCohomology R (UnitDisk V) (unitDiskBoundary V) n} (he : IsModuleGenerator R e)
    (he' : IsModuleGenerator R e') :
    IsModuleGenerator R (relProd (R := R)
      (subset_rfl : (Prod.snd ⁻¹' unitDiskBoundary V ∪ Prod.fst ⁻¹' unitDiskBoundary V :
        Set (UnitDisk V × UnitDisk V)) ⊆ _) hm
      (relPull R continuous_snd subset_rfl n e) (relPull R continuous_fst subset_rfl n e')) := by
  subst hm
  have hz : ∀ i, i ≠ n → Subsingleton (RelCohomology R (UnitDisk V) (unitDiskBoundary V) i) :=
    fun i hi => subsingleton_cohomology_unitDisk _ V hV hi
  have g := isModuleGenerator_lof hz he
  have g' := isModuleGenerator_lof hz he'
  have : Module.Flat R (⨁ j, RelCohomology R (UnitDisk V) (unitDiskBoundary V) j) :=
    Module.Flat.of_linearEquiv
      (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ _) g).symm
  have h := (g'.tmul g).map (isLerayHirsch_unitDisk V R (X := UnitDisk V)
    (isClosed_unitDiskBoundary (V := V)))
  rw [lhMap, totalPairing_lof, lhCup_apply, map_smul] at h
  have hs : IsUnit ((-1 : R) ^ (n * n)) := (isUnit_one.neg).pow _
  have h2 := h.unit_smul hs
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h2
  refine ⟨fun a b hab => h2.1 ?_, fun y => ?_⟩
  · exact (map_smul _ _ _).symm.trans ((congrArg _ hab).trans (map_smul _ _ _))
  · obtain ⟨r, hr⟩ := h2.2 (DirectSum.lof R ℕ _ _ y)
    exact ⟨r, DirectSum.of_injective (n + n) (((DirectSum.lof R ℕ _ _).map_smul _ _).trans hr)⟩

end Disk

end TopComb.Cech
