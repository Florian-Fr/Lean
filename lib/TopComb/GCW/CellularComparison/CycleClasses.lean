module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Basic

/-!
# Chains representing homology classes

For a complex of modules, `TopComb.IsCycleOfClass K n z c` says that the chain `z` is a cycle with
homology class `c`. The main result `TopComb.exists_isCycleOfClass_of_δ` is the step of the
construction of a chain map out of a cellular chain complex: in a short exact sequence
`0 → K → L → E → 0` of complexes, a class `c ∈ Hₙ(E)` whose image under the connecting
homomorphism is the class of a given cycle `t` of `K` is represented by the image of a chain of
`L` whose boundary is exactly `t`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v u w

namespace TopComb

section Abelian

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}

/-- In a complex of an abelian category, a map from a projective object into the cycles which
vanishes in homology lifts through the differential. -/
theorem exists_comp_toCycles_of_projective (K : HomologicalComplex C c) {T : C} [Projective T]
    (i j : ι) (hij : c.prev j = i) (y : T ⟶ K.cycles j) (hy : y ≫ K.homologyπ j = 0) :
    ∃ x : T ⟶ K.X i, x ≫ K.toCycles i j = y := by
  have hex : (ShortComplex.mk (K.toCycles i j) (K.homologyπ j)
      (K.toCycles_comp_homologyπ i j)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel i j hij)
  exact ⟨hex.liftFromProjective y hy, hex.liftFromProjective_comp y hy⟩

/-- **Lifting classes with a prescribed connecting homomorphism**: let `0 → K → L → E → 0` be a
short exact sequence of complexes, `x : T ⟶ Hᵢ(E)` a map from a projective object and
`y : T ⟶ Zⱼ(K)` a map into the cycles which represents `x ≫ δ`. Then `x` is represented by the
image of a map `z : T ⟶ Lᵢ` with boundary `y`. -/
theorem exists_lift_of_δ {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)
    {T : C} [Projective T] (i j : ι) (hij : c.Rel i j) (x : T ⟶ S.X₃.homology i)
    (y : T ⟶ S.X₁.cycles j) (hy : y ≫ S.X₁.homologyπ j = x ≫ hS.δ i j hij) :
    ∃ (z : T ⟶ S.X₂.X i) (w : T ⟶ S.X₃.cycles i),
      z ≫ S.X₂.d i j = (y ≫ S.X₁.iCycles j) ≫ S.f.f j ∧
        w ≫ S.X₃.iCycles i = z ≫ S.g.f i ∧ w ≫ S.X₃.homologyπ i = x := by
  have := hS.epi_g
  have := hS.mono_f
  let w := Projective.factorThru x (S.X₃.homologyπ i)
  have hw : w ≫ S.X₃.homologyπ i = x := Projective.factorThru_comp _ _
  let z₀ := Projective.factorThru (w ≫ S.X₃.iCycles i) (S.g.f i)
  have hz₀ : z₀ ≫ S.g.f i = w ≫ S.X₃.iCycles i := Projective.factorThru_comp _ _
  have hSj := hS.map_of_exact (HomologicalComplex.eval C c j)
  have := hSj.mono_f
  have hd : (z₀ ≫ S.X₂.d i j) ≫ S.g.f j = 0 := by
    rw [Category.assoc, ← S.g.comm, reassoc_of% hz₀, iCycles_d, comp_zero]
  let y₀ := hSj.exact.lift (z₀ ≫ S.X₂.d i j) hd
  have hy₀ : y₀ ≫ S.f.f j = z₀ ≫ S.X₂.d i j := hSj.exact.lift_f _ hd
  have hδ := hS.δ_eq i j hij (w ≫ S.X₃.iCycles i) (by rw [Category.assoc, iCycles_d, comp_zero])
    z₀ hz₀ y₀ hy₀ _ rfl
  have hw' : S.X₃.liftCycles (w ≫ S.X₃.iCycles i) j (c.next_eq' hij)
      (by rw [Category.assoc, iCycles_d, comp_zero]) = w := by
    rw [← cancel_mono (S.X₃.iCycles i), liftCycles_i]
  rw [hw', ← Category.assoc, hw, ← hy] at hδ
  obtain ⟨u, hu⟩ := exists_comp_toCycles_of_projective S.X₁ i j (c.prev_eq' hij)
    (y - S.X₁.liftCycles y₀ _ rfl (by
      rw [← cancel_mono (S.f.f _), Category.assoc, ← S.f.comm, reassoc_of% hy₀, d_comp_d,
        comp_zero, zero_comp])) (by rw [Preadditive.sub_comp, hδ, sub_self])
  refine ⟨z₀ + u ≫ S.f.f i, w, ?_, ?_, hw⟩
  · have h := congrArg (· ≫ S.X₁.iCycles j ≫ S.f.f j) hu
    simp only [Category.assoc, Preadditive.sub_comp, toCycles_i_assoc, liftCycles_i_assoc,
      hy₀] at h
    rw [Preadditive.add_comp, Category.assoc, S.f.comm, h, Category.assoc]
    abel
  · rw [Preadditive.add_comp, Category.assoc, ← HomologicalComplex.comp_f, S.zero,
      HomologicalComplex.zero_f, comp_zero, add_zero, hz₀]

end Abelian

section Modules

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}

/-- The chain `z` is a cycle with homology class `x`. -/
def IsCycleOfClass (K : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) (z : K.X i)
    (x : K.homology i) : Prop :=
  ∃ y : K.cycles i, K.iCycles i y = z ∧ K.homologyπ i y = x

variable {K L : HomologicalComplex (ModuleCat.{v} R) c} {i : ι}

theorem IsCycleOfClass.zero : IsCycleOfClass K i 0 0 :=
  ⟨0, map_zero _, map_zero _⟩

theorem IsCycleOfClass.add {z z' : K.X i} {x x' : K.homology i} (h : IsCycleOfClass K i z x)
    (h' : IsCycleOfClass K i z' x') : IsCycleOfClass K i (z + z') (x + x') := by
  obtain ⟨y, rfl, rfl⟩ := h
  obtain ⟨y', rfl, rfl⟩ := h'
  exact ⟨y + y', map_add _ _ _, map_add _ _ _⟩

theorem IsCycleOfClass.smul (r : R) {z : K.X i} {x : K.homology i} (h : IsCycleOfClass K i z x) :
    IsCycleOfClass K i (r • z) (r • x) := by
  obtain ⟨y, rfl, rfl⟩ := h
  exact ⟨r • y, (K.iCycles i).hom.map_smul r y, (K.homologyπ i).hom.map_smul r y⟩

theorem IsCycleOfClass.map (φ : K ⟶ L) {z : K.X i} {x : K.homology i} (h : IsCycleOfClass K i z x) :
    IsCycleOfClass L i (φ.f i z) (homologyMap φ i x) := by
  obtain ⟨y, rfl, rfl⟩ := h
  exact ⟨cyclesMap φ i y, ConcreteCategory.congr_hom (cyclesMap_i φ i) y,
    (ConcreteCategory.congr_hom (homologyπ_naturality φ i) y).symm⟩

variable (K i) in
/-- The pairs `(v, x)` such that `p v` represents the class `x`. -/
def cycleOfClassSubmodule {V : Type*} [AddCommGroup V] [Module R V] (p : V →ₗ[R] K.X i) :
    Submodule R (V × K.homology i) where
  carrier := {x | IsCycleOfClass K i (p x.1) x.2}
  zero_mem' := by
    change IsCycleOfClass K i (p 0) 0
    rw [map_zero]
    exact .zero
  add_mem' {x y} hx hy := by
    change IsCycleOfClass K i (p (x.1 + y.1)) (x.2 + y.2)
    rw [map_add]
    exact hx.add hy
  smul_mem' r x hx := by
    change IsCycleOfClass K i (p (r • x.1)) (r • x.2)
    rw [map_smul]
    exact hx.smul r

/-- A cycle represents one class. -/
theorem IsCycleOfClass.unique {z : K.X i} {x x' : K.homology i} (h : IsCycleOfClass K i z x)
    (h' : IsCycleOfClass K i z x') : x = x' := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', rfl⟩ := h'
  rw [(ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance (hy.trans hy'.symm)]

theorem IsCycleOfClass.d_eq_zero {z : K.X i} {x : K.homology i} (h : IsCycleOfClass K i z x)
    (j : ι) : K.d i j z = 0 := by
  obtain ⟨y, rfl, -⟩ := h
  exact ConcreteCategory.congr_hom (K.iCycles_d i j) y

/-- A chain with zero boundary represents a class. -/
theorem exists_isCycleOfClass {z : K.X i} (h : ∀ j, K.d i j z = 0) :
    ∃ x, IsCycleOfClass K i z x := by
  have hex : (ShortComplex.mk (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d i _)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel i _ rfl)
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex z (h _)
  exact ⟨_, y, hy, rfl⟩

theorem exists_cycleOfClass (x : K.homology i) : ∃ z, IsCycleOfClass K i z x := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance x
  exact ⟨_, y, rfl, rfl⟩

/-- **The inductive step for chain maps out of cellular chains**: in a short exact sequence
`0 → K → L → E → 0` of complexes of modules, let `t` be a cycle of `K` which represents the image
of `x ∈ Hᵢ(E)` under the connecting homomorphism. Then `x` is represented by the image of a chain
of `L` with boundary `t`. -/
theorem exists_isCycleOfClass_of_δ {S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)}
    (hS : S.ShortExact) [Small.{v} R] (i j : ι) (hij : c.Rel i j) (x : S.X₃.homology i)
    {t : S.X₁.X j} (ht : IsCycleOfClass S.X₁ j t (hS.δ i j hij x)) :
    ∃ z : S.X₂.X i, S.X₂.d i j z = S.f.f j t ∧ IsCycleOfClass S.X₃ i (S.g.f i z) x := by
  obtain ⟨y, rfl, hy⟩ := ht
  let e : Shrink.{v} R ≃ₗ[R] R := Shrink.linearEquiv R R
  let T : ModuleCat.{v} R := ModuleCat.of R (Shrink.{v} R)
  have : Module.Projective R (Shrink.{v} R) := .of_equiv e.symm
  have : Projective T := inferInstance
  let ev {N : ModuleCat.{v} R} (n : N) : T ⟶ N :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton R _ n).comp e.toLinearMap)
  have hev {N : ModuleCat.{v} R} (n : N) : ev n (e.symm 1) = n := by
    change e (e.symm 1) • n = n
    rw [LinearEquiv.apply_symm_apply, one_smul]
  obtain ⟨z, w, h1, h2, h3⟩ := exists_lift_of_δ hS i j hij (ev x) (ev y)
    (ModuleCat.hom_ext (LinearMap.ext fun r => by
      change (S.X₁.homologyπ j).hom (e r • y) = (hS.δ i j hij).hom (e r • x)
      rw [map_smul, map_smul]
      exact congrArg (e r • ·) hy))
  refine ⟨z (e.symm 1), ?_, w (e.symm 1), ConcreteCategory.congr_hom h2 _,
    (ConcreteCategory.congr_hom h3 _).trans (hev x)⟩
  refine (ConcreteCategory.congr_hom h1 (e.symm 1)).trans ?_
  exact congrArg (fun a => S.f.f j (S.X₁.iCycles j a)) (hev y)

end Modules

end TopComb
