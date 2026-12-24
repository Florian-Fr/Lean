module

public import Mathlib.Analysis.Complex.Tietze
public import TopComb.KTheory.EquivariantDegrees.ClopenDecomposition

/-!
# Morphisms of equivariant bundles over a closed subspace

Let `G` be a finite group, `X` a normal `G`-space and `i : A → X` an equivariant closed embedding.
Each morphism between the restrictions to `A` of two `G`-bundles over `X` is the restriction of a
morphism over `X` (`TopComb.BurnsideRing.exists_pull_map_eq`): the matrix entries are extended by
the Tietze extension theorem, and the extension is averaged over `G`.

* `homOfFun`: morphisms of product bundles given by equivariant functions with values in the linear
  maps;
* `liftHom`: the morphism of bundles given by a morphism of the ambient product bundles.

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped Classical

namespace TopComb.BurnsideRing

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

/-! ### Morphisms given by functions -/

section Functions

variable {V W Z : FDRep ℂ G}

theorem actionHom_mul (V : FDRep ℂ G) (g h : G) :
    actionHom V (g * h) = actionHom V h ≫ actionHom V g := by
  simp only [actionHom, map_mul]
  rfl

theorem actionHom_one (V : FDRep ℂ G) : actionHom V 1 = 𝟙 V.V := by
  simp only [actionHom, map_one]
  rfl

theorem actionHom_inv_comp (V : FDRep ℂ G) (g : G) : actionHom V g⁻¹ ≫ actionHom V g = 𝟙 V.V := by
  rw [← actionHom_mul, mul_inv_cancel, actionHom_one]

theorem actionHom_comp_inv (V : FDRep ℂ G) (g : G) : actionHom V g ≫ actionHom V g⁻¹ = 𝟙 V.V := by
  rw [← actionHom_mul, inv_mul_cancel, actionHom_one]

omit [TopologicalSpace X] in
/-- The morphism of product bundles given by an equivariant function with values in the linear
maps. -/
def homOfFun (f : X → (V.V ⟶ W.V))
    (hf : ∀ g x, actionHom V g ≫ f (g • x) = f x ≫ actionHom W g) :
    (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W where
  app y := f y.back
  naturality {y y'} a := by
    have ha : (a.hom : G) • y.back = y'.back := a.map_val
    refine Eq.trans ?_ (hf a.hom y.back)
    rw [ha]
    rfl

omit [TopologicalSpace X] in
theorem fibreMap_homOfFun (f : X → (V.V ⟶ W.V))
    (hf : ∀ g x, actionHom V g ≫ f (g • x) = f x ≫ actionHom W g) (x : X) :
    fibreMap (homOfFun f hf) x = f x := rfl

theorem regular_homOfFun {f : X → (V.V ⟶ W.V)}
    (hf : ∀ g x, actionHom V g ≫ f (g • x) = f x ≫ actionHom W g) (hc : MatrixContinuous f) :
    Regular (homOfFun f hf) := hc

/-- The continuous function of a morphism of product bundles. -/
theorem matrixContinuous_fibreMap
    {f : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj W} (hf : Regular f) :
    MatrixContinuous (fibreMap f) := hf

theorem matrixContinuous_finsetSum {H ι : Type*} [AddCommGroup H] [Module ℂ H]
    {f : ι → X → H} (s : Finset ι) (h : ∀ j ∈ s, MatrixContinuous (f j)) :
    MatrixContinuous fun x ↦ ∑ j ∈ s, f j x := by
  intro l
  simp only [map_sum]
  exact continuous_finsetSum _ fun j hj ↦ h j hj l

/-- The **average** of a function with values in the linear maps. -/
def averageFun [Fintype G] (f : X → (V.V ⟶ W.V)) (x : X) : V.V ⟶ W.V :=
  (Fintype.card G : ℂ)⁻¹ • ∑ h : G, actionHom V h ≫ f (h • x) ≫ actionHom W h⁻¹

omit [TopologicalSpace X] in
theorem averageFun_naturality [Fintype G] (f : X → (V.V ⟶ W.V)) (g : G) (x : X) :
    actionHom V g ≫ averageFun f (g • x) = averageFun f x ≫ actionHom W g := by
  simp only [averageFun, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum,
    Preadditive.sum_comp]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
  have h1 : actionHom W (h * g)⁻¹ ≫ actionHom W g = actionHom W h⁻¹ := by
    rw [← actionHom_mul, mul_inv_rev, mul_inv_cancel_left]
  change _ = (actionHom V (h * g) ≫ f ((h * g) • x) ≫ actionHom W (h * g)⁻¹) ≫ actionHom W g
  rw [Category.assoc, Category.assoc, h1, actionHom_mul, Category.assoc, mul_smul]

omit [TopologicalSpace X] in
theorem averageFun_eq [Fintype G] {f : X → (V.V ⟶ W.V)} {x : X}
    (h : ∀ g, actionHom V g ≫ f (g • x) = f x ≫ actionHom W g) : averageFun f x = f x := by
  have h1 (g : G) : actionHom V g ≫ f (g • x) ≫ actionHom W g⁻¹ = f x := by
    rw [← Category.assoc, h, Category.assoc, actionHom_comp_inv, Category.comp_id]
  rw [averageFun, Finset.sum_congr rfl fun g _ ↦ h1 g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem matrixContinuous_averageFun [Fintype G] [ContinuousConstSMul G X] {f : X → (V.V ⟶ W.V)}
    (hf : MatrixContinuous f) : MatrixContinuous (averageFun f) := by
  have h := matrixContinuous_finsetSum (Finset.univ : Finset G)
    (f := fun h x ↦ actionHom V h ≫ f (h • x) ≫ actionHom W h⁻¹) fun h _ ↦
      (MatrixContinuous.const (actionHom V h)).comp
        ((hf.pull (continuous_const_smul h)).comp (MatrixContinuous.const (actionHom W h⁻¹)))
  exact h.linear ((Fintype.card G : ℂ)⁻¹ • LinearMap.id)

end Functions

/-- The **Tietze extension theorem** for functions with values in a finite-dimensional space. -/
theorem exists_matrixContinuous_extension {A : Type w} [TopologicalSpace A] [NormalSpace X]
    {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H] {i : A → X}
    (hi : IsClosedEmbedding i) {f : A → H} (hf : MatrixContinuous f) :
    ∃ F : X → H, MatrixContinuous F ∧ ∀ a, F (i a) = f a := by
  let b := Module.finBasis ℂ H
  choose F hF using fun j ↦ ContinuousMap.exists_extension' hi
    ⟨_, (MatrixContinuous.coordinates b).1 hf j⟩
  refine ⟨fun x ↦ ∑ j, F j x • b j, (MatrixContinuous.coordinates b).2 fun j ↦ ?_, fun a ↦ ?_⟩
  · refine (F j).continuous.congr fun x ↦ ?_
    rw [b.repr_sum_self]
  · conv_rhs => rw [← b.sum_repr (f a)]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • b j) (congrFun (hF j) a)

/-! ### Extension of morphisms -/

section Extension

open ContinuousBundle

variable {E F H : ContinuousBundle G X}

/-- The morphism of bundles given by a continuous morphism of the ambient product bundles. -/
def liftHom (E F : ContinuousBundle G X)
    (m : (fromPointBundle ℂ G X).obj E.ambient ⟶ (fromPointBundle ℂ G X).obj F.ambient)
    (hm : Regular m) : E ⟶ F :=
  ⟨E.incl ≫ m ≫ F.proj, by
    change Regular (E.proj ≫ (E.incl ≫ m ≫ F.proj) ≫ F.incl)
    simpa only [Category.assoc] using E.regular.comp (hm.comp F.regular)⟩

/-- The morphism of the ambient product bundles given by a morphism of bundles. -/
def ambientHom (u : E ⟶ F) :
    (fromPointBundle ℂ G X).obj E.ambient ⟶ (fromPointBundle ℂ G X).obj F.ambient :=
  E.proj ≫ u.val ≫ F.incl

theorem regular_ambientHom (u : E ⟶ F) : Regular (ambientHom u) := u.property

theorem incl_ambientHom_proj (u : E ⟶ F) : E.incl ≫ ambientHom u ≫ F.proj = u.val := by
  rw [ambientHom, Category.assoc, ContinuousBundle.retract_assoc, Category.assoc, F.retract,
    Category.comp_id]

theorem liftHom_ambientHom (u : E ⟶ F) : liftHom E F _ (regular_ambientHom u) = u :=
  Subtype.ext (incl_ambientHom_proj u)

/-- Two morphisms are equal if they are equal on all fibres. -/
theorem hom_ext_fibre {u v : E ⟶ F}
    (h : ∀ x : X, u.val.app (ActionCategory.objEquiv G X x) =
      v.val.app (ActionCategory.objEquiv G X x)) : u = v :=
  Subtype.ext (NatTrans.ext (funext fun y ↦ h y.back))

variable {A : Type w} [TopologicalSpace A] [MulAction G A] {i : A →[G] X}

/-- **Extension of morphisms.** For a finite group `G` and an equivariant closed embedding
`i : A → X` into a normal space each morphism between the restrictions of two bundles to `A` is the
restriction of a morphism over `X`. -/
theorem exists_pull_map_eq [Finite G] [ContinuousConstSMul G X] [NormalSpace X]
    (hi : IsClosedEmbedding i)
    (u : (pull i hi.continuous).obj E ⟶ (pull i hi.continuous).obj F) :
    ∃ v : E ⟶ F, (pull i hi.continuous).map v = u := by
  have := Fintype.ofFinite G
  let U : (fromPointBundle ℂ G A).obj E.ambient ⟶ (fromPointBundle ℂ G A).obj F.ambient :=
    ambientHom (X := A) u
  obtain ⟨m, hm, hm'⟩ := exists_matrixContinuous_extension hi
    (matrixContinuous_fibreMap (regular_ambientHom (X := A) u : Regular U))
  have h1 (a : A) : averageFun m (i a) = fibreMap U a := by
    refine (averageFun_eq fun g ↦ ?_).trans (hm' a)
    rw [← map_smul, hm', hm']
    exact fibreMap_naturality U g a
  refine ⟨liftHom E F (homOfFun (averageFun m) (averageFun_naturality m))
    (matrixContinuous_averageFun hm), ?_⟩
  refine Subtype.ext (Eq.trans (NatTrans.ext (funext fun a ↦ ?_)) (incl_ambientHom_proj u))
  exact congrArg (fun m ↦ ((pull i hi.continuous).obj E).incl.app a ≫ m ≫
    ((pull i hi.continuous).obj F).proj.app a) (h1 a.back)

end Extension

end TopComb.BurnsideRing
