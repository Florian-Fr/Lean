module

public import TopComb.Connectivity.ProductHomology
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Topology.PathSpace.Prepend
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TopComb.Index.FadellHusseini.Spheres
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-!
# Truncated vanishing for recursive powers

If a self-map `f` of a path-connected space with a homotopy-unital multiplication vanishes on
mod-two homology in degrees `0 < p < c`, then the recursive `2^q`-th power vanishes in degrees
`0 < n < 2^q c` (`recursivePower_map_low`). The case of loop spaces and double loop spaces
(`double_loop_power_map_low`).
-/

@[expose] public section

noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicTopology TopologicalSpace unitInterval
namespace TopComb.Hedetniemi.TruncatedPower

/-- The category of vector spaces over the field with two elements. -/
abbrev F := ModuleCat.{0} (ZMod 2)
/-- The field with two elements as the unit object of `F`. -/
abbrev K := (𝟙_ F)
/-- Mod-two singular homology in degree `n` as a functor. -/
abbrev H (n : ℕ) : TopCat.{0} ⥤ F := (singularHomologyFunctor F n).obj K

variable {X : TopCat.{0}} [PathConnectedSpace X]

/-- The constant self-map of `X` with value `x`. -/
def constant (x : X) : X ⟶ X := TopCat.ofHom (ContinuousMap.const X x)

omit [PathConnectedSpace X] in
lemma H_const (x : X) {n : ℕ} (hn : n ≠ 0) :
    (H n).map (constant x)=0 := by
  let pt : TopCat.{0} := TopCat.of PUnit
  have hpt : IsZero ((H n).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n _ pt hn
  have h : constant x =
      TopCat.ofHom (ContinuousMap.const X PUnit.unit) ≫
        TopCat.ofHom (ContinuousMap.const pt x) := rfl
  rw [h, Functor.map_comp, hpt.eq_of_src ((H n).map _) 0, comp_zero]

lemma tensor_zero_right {A A' B B' : F} (f : A ⟶ A') :
    f ⊗ₘ (0 : B ⟶ B') = 0 := by
  rw [MonoidalCategory.tensorHom_def,MonoidalPreadditive.whiskerLeft_zero,comp_zero]

lemma zero_tensor_left {A A' B B' : F} (g : B ⟶ B') :
    (0 : A ⟶ A') ⊗ₘ g = 0 := by
  rw [MonoidalCategory.tensorHom_def,MonoidalPreadditive.zero_whiskerRight,zero_comp]

/-- If a self-map induces zero in positive degrees below c, in degrees below
2c its product with itself has no mixed positive-degree contribution. -/
theorem product_map_low (f : X ⟶ X) (x : X) (c n : ℕ) (hn : 0<n) (h2 : n<2*c)
    (hf : ∀ p, 0<p → p<c → (H p).map f=0) :
    (H n).map (f ⊗ₘ f) =
      (H n).map (f ⊗ₘ constant x) + (H n).map (constant x ⊗ₘ f) := by
  let KI := TopCat.singularHomologyKunnethUnitIso (k:=ZMod 2) X X n
  have hT : GradedObject.Monoidal.tensorHom (fun p => (H p).map f)
      (fun q => (H q).map f) n =
      GradedObject.Monoidal.tensorHom (fun p => (H p).map f)
        (fun q => (H q).map (constant x)) n +
      GradedObject.Monoidal.tensorHom (fun p => (H p).map (constant x))
        (fun q => (H q).map f) n := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq => ?_
    rw [Preadditive.comp_add,GradedObject.Monoidal.ι_tensorHom,
      GradedObject.Monoidal.ι_tensorHom,GradedObject.Monoidal.ι_tensorHom]
    rcases p with _|p
    · obtain rfl : q=n := by omega
      rw [H_const x (by omega : q≠0),tensor_zero_right,zero_comp,
        zero_add,TauCeti.singularHomology₀_map_eq_id_of_pathConnectedSpace K f,
        TauCeti.singularHomology₀_map_eq_id_of_pathConnectedSpace K (constant x)]
    rcases q with _|q
    · obtain rfl : n=p+1 := by omega
      rw [H_const x (by omega : p+1≠0),zero_tensor_left,zero_comp,
        add_zero,TauCeti.singularHomology₀_map_eq_id_of_pathConnectedSpace K f,
        TauCeti.singularHomology₀_map_eq_id_of_pathConnectedSpace K (constant x)]
    rw [H_const x (by omega : p+1≠0),H_const x (by omega : q+1≠0),
      zero_tensor_left,tensor_zero_right,
      zero_comp,zero_add]
    by_cases h : p+1<c
    · rw [hf _ (by omega) h,zero_tensor_left,zero_comp]
    · rw [hf _ (by omega) (by omega : q+1<c),tensor_zero_right,zero_comp]
  have nat (g h : X ⟶ X) :
      GradedObject.Monoidal.tensorHom (fun p => (H p).map g) (fun q => (H q).map h) n ≫ KI.hom =
        KI.hom ≫ (H n).map (g ⊗ₘ h) := by
    apply GradedObject.Monoidal.tensorObj_ext
    intro p q hpq
    simp only [KI, GradedObject.Monoidal.ι_tensorHom_assoc,
      TopCat.ι_singularHomologyKunnethUnitIso_hom,
          TopCat.ι_singularHomologyKunnethUnitIso_hom_assoc]
    rw [TopCat.singularHomologyCross_naturality_assoc]
    congr 1
    exact ((singularHomologyFunctor F n).map (λ_ K).hom).naturality (g ⊗ₘ h)
  apply (cancel_epi KI.hom).mp
  rw [Preadditive.comp_add,←nat f f,←nat f (constant x),←nat (constant x) f,
    ←Preadditive.add_comp,hT]

/-- The diagonal in the product of a topological space with itself. -/
def diag : X ⟶ X ⊗ X := TopCat.ofHom ⟨fun y => (y,y),continuous_id.prodMk continuous_id⟩

/-- The inclusion `y ↦ (y, x)` of `X` into `X × X`. -/
def axisLeft (x : X) : X ⟶ X ⊗ X :=
  TopCat.ofHom ⟨fun y => (y,x),continuous_id.prodMk continuous_const⟩

/-- The inclusion `y ↦ (x, y)` of `X` into `X × X`. -/
def axisRight (x : X) : X ⟶ X ⊗ X :=
  TopCat.ofHom ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

omit [PathConnectedSpace X] in
lemma diag_product_left (f : X ⟶ X) (x : X) :
    diag ≫ (f ⊗ₘ constant x) = f ≫ axisLeft x := by
  ext y <;> rfl

omit [PathConnectedSpace X] in
lemma diag_product_right (f : X ⟶ X) (x : X) :
    diag ≫ (constant x ⊗ₘ f) = f ≫ axisRight x := by
  ext y <;> rfl

/-- The pointwise product `y ↦ μ (f y, f y)` of a self-map with itself. -/
def double (μ : X ⊗ X ⟶ X) (f : X ⟶ X) : X ⟶ X := diag ≫ (f ⊗ₘ f) ≫ μ

/-- Doubling a self-map of a connected H-space doubles the range of positive
degrees in which it induces zero on mod-two homology. Only a two-sided unit up
to homotopy is needed; neither commutativity nor a presentation of the
homology algebra is assumed. -/
theorem double_map_low (μ : X ⊗ X ⟶ X) (x : X)
    (hleft : ∀ n, (H n).map (axisLeft x ≫ μ)=𝟙 _)
    (hright : ∀ n, (H n).map (axisRight x ≫ μ)=𝟙 _)
    (f : X ⟶ X) (c n : ℕ) (hn : 0<n) (h2 : n<2*c)
    (hf : ∀ p, 0<p → p<c → (H p).map f=0) :
    (H n).map (double μ f)=0 := by
  rw [double,Functor.map_comp,Functor.map_comp,product_map_low f x c n hn h2 hf,
    Preadditive.add_comp,Preadditive.comp_add]
  have hL : (H n).map (diag : X ⟶ X ⊗ X) ≫ (H n).map (f ⊗ₘ constant x) ≫
      (H n).map μ = (H n).map f := by
    rw [← Category.assoc,← Functor.map_comp,diag_product_left,Functor.map_comp,Category.assoc,
      ← Functor.map_comp,hleft, Category.comp_id]
  have hR : (H n).map (diag : X ⟶ X ⊗ X) ≫ (H n).map (constant x ⊗ₘ f) ≫
      (H n).map μ = (H n).map f := by
    rw [← Category.assoc,← Functor.map_comp,diag_product_right,Functor.map_comp,Category.assoc,
      ← Functor.map_comp,hright, Category.comp_id]
  rw [hL,hR]
  ext z
  change (H n).map f z + (H n).map f z=0
  rw [← two_smul (ZMod 2),show (2 : ZMod 2)=0 from rfl,zero_smul]

/-- Iterated doubling starts with the identity map, so its qth iterate kills
all positive homology degrees below 2^q times the connectivity bound. -/
def recursivePower (μ : X ⊗ X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | q+1 => double μ (recursivePower μ q)

theorem recursivePower_map_low (μ : X ⊗ X ⟶ X) (x : X)
    (hleft : ∀ n, (H n).map (axisLeft x ≫ μ)=𝟙 _)
    (hright : ∀ n, (H n).map (axisRight x ≫ μ)=𝟙 _)
    (c : ℕ) (hvanish : ∀ p, 0<p → p<c → IsZero ((H p).obj X)) :
    ∀ q n, 0<n → n<2^q*c → (H n).map (recursivePower μ q)=0 := by
  intro q
  induction q with
  | zero =>
    intro n hn h2
    exact (hvanish n hn (by simpa using h2)).eq_of_src _ _
  | succ q ih =>
    intro n hn h2
    exact double_map_low μ x hleft hright _ _ n hn
      (by simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h2)
      ih

omit [PathConnectedSpace X] in
lemma recursivePower_two (μ : X⊗X ⟶ X) :
    recursivePower μ 2 = double μ (𝟙 X) ≫ double μ (𝟙 X) := by
  ext x
  rfl

/-- The field universal coefficient theorem transfers zero homology maps to
zero cohomology maps in the same degree, without a finite-type hypothesis. -/
theorem cohomologyMap_zero_of_homologyMap_zero {A B : TopCat.{0}} (f : A ⟶ B)
    (n : ℕ) (hf : (H n).map f=0) (a : B.singularCohomology K (ZMod 2) K n) :
    TopCat.singularCohomologyMap f n a=0 := by
  apply (A.singularKroneckerEquivOfProjectiveHomology K K n).injective
  rw [TopCat.singularKroneckerEquivOfProjectiveHomology_apply,
      TopCat.singularKroneckerEquivOfProjectiveHomology_apply,
    TopCat.singularKronecker_naturality, hf, zero_comp, map_zero]

/-- The same truncated endpoint stated directly for cohomology. -/
theorem recursivePower_cohomology_low (μ : X ⊗ X ⟶ X) (x : X)
    (hleft : ∀ n, (H n).map (axisLeft x ≫ μ)=𝟙 _)
    (hright : ∀ n, (H n).map (axisRight x ≫ μ)=𝟙 _)
    (c : ℕ) (hvanish : ∀ p, 0<p → p<c → IsZero ((H p).obj X))
    (q n : ℕ) (hn : 0<n) (h2 : n<2^q*c) (a : X.singularCohomology K (ZMod 2) K n) :
    TopCat.singularCohomologyMap (recursivePower μ q) n a=0 :=
  cohomologyMap_zero_of_homologyMap_zero _ n
    (recursivePower_map_low μ x hleft hright c hvanish q n hn h2) a

section Loops

variable {Y : Type} [TopologicalSpace Y] (y : Y)

/-- The loop space of `Y` at `y` as a topological space object. -/
abbrev Loop := TopCat.of (Path y y)

/-- Concatenation of loops. -/
def loopMul : Loop y ⊗ Loop y ⟶ Loop y :=
  TopCat.ofHom ⟨fun p => p.1.trans p.2,Path.continuous_trans⟩

lemma loop_unit_right (n : ℕ) :
    (H n).map (axisRight (Path.refl y) ≫ loopMul y)=𝟙 _ := by
  have h : (axisRight (Path.refl y) ≫ loopMul y).hom.Homotopic (ContinuousMap.id (Path y y)) := by
    have e : (axisRight (Path.refl y) ≫ loopMul y).hom = Path.prepend (Path.refl y) y := by
      ext γ : 1
      rw [Path.prepend_apply]
      rfl
    rw [e]
    exact Path.homotopic_prepend_refl y y
  have hh := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f:=axisRight (Path.refl y) ≫ loopMul y) (g:=𝟙 (Loop y)) h.some K n
  exact hh.trans ((H n).map_id _)

lemma loop_unit_left (n : ℕ) :
    (H n).map (axisLeft (Path.refl y) ≫ loopMul y)=𝟙 _ := by
  let φ : I → I :=
    fun t => ⟨Path.Homotopy.transReflReparamAux t,Path.Homotopy.transReflReparamAux_mem_I t⟩
  have hφ : Continuous φ := by fun_prop
  have hφ₀ : φ 0=0 := Subtype.ext Path.Homotopy.transReflReparamAux_zero
  have hφ₁ : φ 1=1 := Subtype.ext Path.Homotopy.transReflReparamAux_one
  let r : C(Path y y,Path y y) := ⟨fun γ => γ.reparam φ hφ hφ₀ hφ₁,by fun_prop⟩
  have hr : r=(axisLeft (Path.refl y) ≫ loopMul y).hom := by
    ext γ t
    exact congrArg (fun p : Path y y => p t) (Path.Homotopy.trans_refl_reparam γ).symm
  have h : (axisLeft (Path.refl y) ≫ loopMul y).hom.Homotopic (ContinuousMap.id (Path y y)) := by
    rw [←hr]
    exact ⟨(Path.reparamHomotopy φ hφ hφ₀ hφ₁).symm⟩
  have hh := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f:=axisLeft (Path.refl y) ≫ loopMul y) (g:=𝟙 (Loop y)) h.some K n
  exact hh.trans ((H n).map_id _)

theorem loop_power_map_low [PathConnectedSpace (Path y y)]
    (c : ℕ) (hvanish : ∀ p, 0<p → p<c → IsZero ((H p).obj (Loop y))) :
    ∀ q n, 0<n → n<2^q*c → (H n).map (recursivePower (loopMul y) q)=0 :=
  recursivePower_map_low (loopMul y) (Path.refl y) (loop_unit_left y) (loop_unit_right y) c hvanish

/-- Actual fixed-interval loop spaces lose exactly one degree of connectivity. -/
theorem loop_connected (d : ℕ) (hy : IsNConnected (d+1) Y) :
    IsNConnected d (Path y y) := by
  have : PathConnectedSpace (Path y y) :=
    (TauCeti.pathConnectedSpace_loopSpace_iff_subsingleton_pi1 y).2
      (hy.subsingleton_homotopyGroup (by omega) y)
  refine isNConnected_iff.2 ⟨⟨Path.refl y⟩,fun k hk p => ?_⟩
  have h := (TauCeti.subsingleton_homotopyGroup_loopSpace_iff y k).2
    (hy.subsingleton_homotopyGroup (by omega) y)
  exact (TauCeti.homotopyGroupEquivOfPath (N:=Fin k)
    (PathConnectedSpace.somePath (Path.refl y) p)).subsingleton_congr.mp h

/-- The actual qth iterated doubling on the double loop space of any
(d+2)-connected space kills positive mod-two homology below 2^q(d+1). -/
theorem double_loop_power_map_low (d : ℕ) (hy : IsNConnected (d+2) Y) :
    ∀ q n, 0<n → n<2^q*(d+1) →
      (H n).map (recursivePower (loopMul (Path.refl y)) q)=0 := by
  have h1 := loop_connected y (d+1) hy
  have h2 := loop_connected (Path.refl y) d h1
  have : PathConnectedSpace (Path (Path.refl y) (Path.refl y)) :=
    (TauCeti.pathConnectedSpace_loopSpace_iff_subsingleton_pi1 (Path.refl y)).2
      (h1.subsingleton_homotopyGroup (by omega) (Path.refl y))
  exact loop_power_map_low (Path.refl y) (d+1)
    (fun p hp hc => h2.isZero_singularHomology (ZMod 2) (by omega) (by omega))

end Loops

end TopComb.Hedetniemi.TruncatedPower
