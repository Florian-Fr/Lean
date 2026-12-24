module

public import TopComb.KTheory.EquivariantPairs.ComplexBundles
public import TopComb.KTheory.EquivariantPeriodicity.BottClass
public import TopComb.KTheory.EquivariantThom.ContractibleComplexes
public import Mathlib.Topology.Instances.Matrix

/-!
# Classes of equivariant families of idempotent matrices

Let `G` be a group and let `D : G → GL_ι(ℂ)` be a matrix representation. A continuous family `e` of
idempotent matrices on a `G`-space `X` with `D(g) e(x) = e(g x) D(g)` defines a complex `G`-vector
bundle over `X`, the family of the images. This file contains the calculus of the classes
`[e] ∈ K_G(X)` of these bundles (`TopComb.IdemRep.toK`):

* equivalent families have the same class (`TopComb.IdemRep.toK_eq_of_equiv`);
* the class of a Kronecker product is the product of the classes (`TopComb.IdemRep.toK_kron`);
* the class of a sum of orthogonal families is the sum of the classes
  (`TopComb.IdemRep.toK_eq_add`);
* the classes are natural (`TopComb.IdemRep.resK_toK`) and homotopy invariant
  (`TopComb.IdemRep.toK_slice`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Matrix
open scoped MonoidalCategory Kronecker Classical

namespace TopComb

open BurnsideRing BurnsideRing.ContinuousBundle

universe u v w w'

variable {G : Type u} [Group G]

/-- The representation on `ℂ^ι` given by a homomorphism into the matrices. -/
def matrixRep {ι : Type} [Fintype ι] [DecidableEq ι] (D : G →* Matrix ι ι ℂ) : FDRep ℂ G :=
  FDRep.of (V := ι → ℂ) ((Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] _).toAlgHom.toMonoidHom.comp D)

/-- **An equivariant family of idempotent matrices** on the `G`-space `X`, for a matrix
representation `D` of `G`. -/
structure IdemRep {ι : Type} [Fintype ι] [DecidableEq ι] (D : G →* Matrix ι ι ℂ) (X : Type v)
    [TopologicalSpace X] [MulAction G X] where
  /-- The family of matrices. -/
  toFun : X → Matrix ι ι ℂ
  continuous_toFun : Continuous toFun
  mul_self : ∀ x, toFun x * toFun x = toFun x
  equivariant : ∀ g x, D g * toFun x = toFun (g • x) * D g

/-- The class of the image of a sum of two orthogonal idempotents is the sum of the classes. -/
theorem of_idemImage_eq_add {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C] [Preadditive C]
    [HasBinaryBiproducts C] [IsIdempotentComplete C] {B : C} {e f h : B ⟶ B} (H : e + f = h)
    (he : e ≫ e = e) (hf : f ≫ f = f) (hh : h ≫ h = h) (h3 : e ≫ f = 0) (h4 : f ≫ e = 0) :
    (SplitK0.of (SplitK0.idemImage h hh) : SplitK0.{w} C) =
      SplitK0.of (SplitK0.idemImage e he) + SplitK0.of (SplitK0.idemImage f hf) := by
  obtain ⟨ι, π, h1, h2⟩ := SplitK0.exists_idemImage e he
  obtain ⟨ι', π', h1', h2'⟩ := SplitK0.exists_idemImage f hf
  rw [← SplitK0.of_biprod]
  have h5 : ι ≫ π' = 0 := by
    calc _ = ι ≫ (π ≫ ι) ≫ (π' ≫ ι') ≫ π' := by
          simp only [Category.assoc, h1', reassoc_of% h1, Category.comp_id]
      _ = 0 := by rw [h2, h2', ← Category.assoc e, h3, zero_comp, comp_zero]
  have h6 : ι' ≫ π = 0 := by
    calc _ = ι' ≫ (π' ≫ ι') ≫ (π ≫ ι) ≫ π := by
          simp only [Category.assoc, h1, reassoc_of% h1', Category.comp_id]
      _ = 0 := by rw [h2, h2', ← Category.assoc f, h4, zero_comp, comp_zero]
  refine SplitK0.of_idemImage hh (i := biprod.desc ι ι') (p := biprod.lift π π') ?_ ?_
  · refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_ <;>
      simp [h1, h1', h5, h6]
  · rw [biprod.lift_desc, h2, h2', H]

section Matrices

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : Type v} [TopologicalSpace X] [MulAction G X]

/-- The matrix of the action of `g` in a basis of a representation. -/
def basisRep (V : FDRep ℂ G) (b : Module.Basis ι ℂ V.V) : G →* Matrix ι ι ℂ where
  toFun g := homMatrix b b (actionHom V g)
  map_one' := by rw [actionHom_one, homMatrix_id]
  map_mul' g h := by rw [actionHom_mul, homMatrix_comp b b b]

theorem basisRep_apply (V : FDRep ℂ G) (b : Module.Basis ι ℂ V.V) (g : G) :
    basisRep V b g = homMatrix b b (actionHom V g) := rfl

/-- The standard basis of the representation `ℂ^ι`. -/
def matrixRepBasis (D : G →* Matrix ι ι ℂ) : Module.Basis ι ℂ (matrixRep D).V :=
  Pi.basisFun ℂ ι

theorem basisRep_matrixRep (D : G →* Matrix ι ι ℂ) : basisRep (matrixRep D) (matrixRepBasis D) =
    D := MonoidHom.ext fun g ↦ by
  change LinearMap.toMatrix (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) (Matrix.toLin' (D g)) = D g
  exact LinearMap.toMatrix_toLin _ _ _

/-- The matrix family of a bundle, in a basis of the ambient representation. -/
def bundleIdem (E : ContinuousBundle G X) (b : Module.Basis ι ℂ E.ambient.V) :
    IdemRep (basisRep E.ambient b) X where
  toFun x := homMatrix b b (idemFun E x)
  continuous_toFun := continuous_homMatrix b b (matrixContinuous_idemFun E)
  mul_self x := by rw [← homMatrix_comp b b b, idemFun_idem]
  equivariant g x := by
    rw [basisRep_apply, ← homMatrix_comp b b b, ← homMatrix_comp b b b]
    exact congrArg _ (ambientFun_naturality (𝟙 E) g x).symm

/-- The morphism of bundles given by an equivariant family of matrices. -/
def bundleHom {E F : ContinuousBundle G X} (b : Module.Basis ι ℂ E.ambient.V)
    (b' : Module.Basis κ ℂ F.ambient.V) (u : X → Matrix κ ι ℂ) (hu : Continuous u)
    (h : ∀ g x, basisRep F.ambient b' g * u x = u (g • x) * basisRep E.ambient b g) : E ⟶ F :=
  homOfAmbientFun (fun x ↦ ofMatrix b b' (u x))
    (fun g x ↦ homMatrix_injective b b' (by
      rw [homMatrix_comp b b b', homMatrix_comp b b' b', homMatrix_ofMatrix, homMatrix_ofMatrix]
      exact (h g x).symm))
    (matrixContinuous_ofMatrix b b' hu)

theorem homMatrix_bundleHom {E F : ContinuousBundle G X} (b : Module.Basis ι ℂ E.ambient.V)
    (b' : Module.Basis κ ℂ F.ambient.V) (u : X → Matrix κ ι ℂ) (hu : Continuous u)
    (h : ∀ g x, basisRep F.ambient b' g * u x = u (g • x) * basisRep E.ambient b g)
    (h1 : ∀ x, u x * (bundleIdem E b).toFun x = u x)
    (h2 : ∀ x, (bundleIdem F b').toFun x * u x = u x) (x : X) :
    homMatrix b b' (ambientFun (bundleHom b b' u hu h) x) = u x := by
  refine (congrArg _ (ambientFun_homOfAmbientFun _ _ _ (fun x ↦ ?_) (fun x ↦ ?_) x)).trans
    (homMatrix_ofMatrix b b' (u x))
  · refine homMatrix_injective b b' ?_
    rw [homMatrix_comp b b b', homMatrix_ofMatrix]
    exact h1 x
  · refine homMatrix_injective b b' ?_
    rw [homMatrix_comp b b' b', homMatrix_ofMatrix]
    exact h2 x

omit [DecidableEq κ] in
theorem bundle_hom_ext {E F : ContinuousBundle G X} (b : Module.Basis ι ℂ E.ambient.V)
    (b' : Module.Basis κ ℂ F.ambient.V) {s t : E ⟶ F}
    (h : ∀ x, homMatrix b b' (ambientFun s x) = homMatrix b b' (ambientFun t x)) : s = t :=
  ambientFun_injective fun x ↦ homMatrix_injective b b' (h x)

theorem bundleIdem_trivial (V : FDRep ℂ G) (b : Module.Basis ι ℂ V.V) (x : X) :
    (bundleIdem ((trivial G X).obj V) b).toFun x = 1 :=
  (congrArg (homMatrix b b) (idemFun_trivial V x)).trans (homMatrix_id b)

end Matrices

namespace IdemRep

variable {ι κ μ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
  {D : G →* Matrix ι ι ℂ} {D' : G →* Matrix κ κ ℂ} {D₁ : G →* Matrix μ μ ℂ}
  {D₁' : G →* Matrix ν ν ℂ} {X : Type v} [TopologicalSpace X] [MulAction G X]

instance : CoeFun (IdemRep D X) fun _ ↦ X → Matrix ι ι ℂ := ⟨toFun⟩

@[ext]
theorem ext {e f : IdemRep D X} (h : ∀ x, e x = f x) : e = f := by
  cases e; cases f; congr; exact funext h

/-- **Equivalent families of idempotents**: there are continuous equivariant families `u`, `v` of
matrices with `v u = e` and `u v = f`. -/
def Equivalent (e : IdemRep D X) (f : IdemRep D' X) : Prop :=
  ∃ (u : X → Matrix κ ι ℂ) (v : X → Matrix ι κ ℂ), Continuous u ∧ Continuous v ∧
    (∀ g x, D' g * u x = u (g • x) * D g) ∧ (∀ g x, D g * v x = v (g • x) * D' g) ∧
      (∀ x, v x * u x = e x) ∧ ∀ x, u x * v x = f x

theorem Equivalent.symm {e : IdemRep D X} {f : IdemRep D' X} (h : e.Equivalent f) :
    f.Equivalent e := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨v, u, h2, h1, h4, h3, h6, h5⟩

theorem Equivalent.refl (e : IdemRep D X) : e.Equivalent e :=
  ⟨e, e, e.continuous_toFun, e.continuous_toFun, e.equivariant, e.equivariant, e.mul_self,
    e.mul_self⟩

/-- The families in an equivalence can be chosen in the corners of the idempotents. -/
theorem Equivalent.exists_corner {e : IdemRep D X} {f : IdemRep D' X} (h : e.Equivalent f) :
    ∃ (u : X → Matrix κ ι ℂ) (v : X → Matrix ι κ ℂ), Continuous u ∧ Continuous v ∧
      (∀ g x, D' g * u x = u (g • x) * D g) ∧ (∀ g x, D g * v x = v (g • x) * D' g) ∧
        (∀ x, v x * u x = e x) ∧ (∀ x, u x * v x = f x) ∧ (∀ x, u x * e x = u x) ∧
          (∀ x, f x * u x = u x) ∧ (∀ x, v x * f x = v x) ∧ ∀ x, e x * v x = v x := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h
  have e1 (x) : e x * v x = v x * f x := by rw [← h5, ← h6, Matrix.mul_assoc]
  have e2 (x) : f x * u x = u x * e x := by rw [← h5, ← h6, Matrix.mul_assoc]
  refine ⟨fun x ↦ u x * e x, fun x ↦ v x * f x, h1.matrix_mul e.continuous_toFun,
    h2.matrix_mul f.continuous_toFun, fun g x ↦ ?_, fun g x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← Matrix.mul_assoc, h3, Matrix.mul_assoc, e.equivariant, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h4, Matrix.mul_assoc, f.equivariant, Matrix.mul_assoc]
  · change v x * f.toFun x * (u x * e.toFun x) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (f.toFun x), e2, Matrix.mul_assoc (u x), e.mul_self,
      ← Matrix.mul_assoc, h5, e.mul_self]
  · change u x * e.toFun x * (v x * f.toFun x) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (e.toFun x), e1, Matrix.mul_assoc (v x), f.mul_self,
      ← Matrix.mul_assoc, h6, f.mul_self]
  · exact (Matrix.mul_assoc _ _ _).trans (congrArg _ (e.mul_self x))
  · change f.toFun x * (u x * e.toFun x) = u x * e.toFun x
    rw [← e2, ← Matrix.mul_assoc, f.mul_self]
  · exact (Matrix.mul_assoc _ _ _).trans (congrArg _ (f.mul_self x))
  · change e.toFun x * (v x * f.toFun x) = v x * f.toFun x
    rw [← e1, ← Matrix.mul_assoc, e.mul_self]

/-! ### The class of a family -/

variable (D X) in
/-- The standard basis of the ambient representation of the product bundle with fibre `ℂ^ι`. -/
def ambientBasis : Module.Basis ι ℂ ((trivial G X).obj (matrixRep D)).ambient.V := matrixRepBasis D

/-- The endomorphism of the product bundle given by a family of idempotents. -/
def endo (e : IdemRep D X) :
    (trivial G X).obj (matrixRep D) ⟶ (trivial G X).obj (matrixRep D) :=
  bundleHom (E := (trivial G X).obj (matrixRep D)) (F := (trivial G X).obj (matrixRep D))
    (ambientBasis D X) (ambientBasis D X) e e.continuous_toFun fun g x ↦ by
      have h := DFunLike.congr_fun (basisRep_matrixRep D) g
      exact (congrArg (· * e x) h).trans ((e.equivariant g x).trans (congrArg (_ * ·) h.symm))

theorem homMatrix_endo (e : IdemRep D X) (x : X) :
    homMatrix (ambientBasis D X) (ambientBasis D X) (ambientFun e.endo x) = e x := by
  let T := (trivial G X).obj (matrixRep D)
  let c : Module.Basis ι ℂ T.ambient.V := ambientBasis D X
  have hT (x : X) : (bundleIdem T c).toFun x = 1 := bundleIdem_trivial _ _ x
  exact homMatrix_bundleHom c c e.toFun e.continuous_toFun _
    (fun x ↦ by rw [hT, Matrix.mul_one]) (fun x ↦ by rw [hT, Matrix.one_mul]) x

theorem endo_idem (e : IdemRep D X) : e.endo ≫ e.endo = e.endo :=
  bundle_hom_ext (ambientBasis D X) (ambientBasis D X) fun x ↦ by
    rw [ambientFun_comp_apply]
    refine (homMatrix_comp (ambientBasis D X) (ambientBasis D X) (ambientBasis D X) _ _).trans ?_
    rw [homMatrix_endo, e.mul_self]

/-- **The class in `K_G(X)`** of the bundle of the images of an equivariant family of idempotent
matrices. -/
def toK (e : IdemRep D X) : ContinuousK G X := SplitK0.of (SplitK0.idemImage e.endo e.endo_idem)

/-- The class of a bundle, computed from a family of idempotents equivalent to its own. -/
theorem toK_eq_of {e : IdemRep D X} {E : ContinuousBundle G X} (b : Module.Basis κ ℂ E.ambient.V)
    (h : e.Equivalent (bundleIdem E b)) : e.toK = SplitK0.of E := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.exists_corner
  let T := (trivial G X).obj (matrixRep D)
  let c : Module.Basis ι ℂ T.ambient.V := ambientBasis D X
  have hD (g : G) : basisRep T.ambient c g = D g := DFunLike.congr_fun (basisRep_matrixRep D) g
  have hT (x : X) : (bundleIdem T c).toFun x = 1 := bundleIdem_trivial _ _ x
  let p : T ⟶ E := bundleHom c b u h1 fun g x ↦ by rw [hD]; exact h3 g x
  let i : E ⟶ T := bundleHom b c v h2 fun g x ↦ by rw [hD]; exact h4 g x
  have hp (x) : homMatrix c b (ambientFun p x) = u x :=
    homMatrix_bundleHom _ _ _ _ _ (fun x ↦ by rw [hT, Matrix.mul_one]) h8 x
  have hi (x) : homMatrix b c (ambientFun i x) = v x :=
    homMatrix_bundleHom _ _ _ _ _ h9 (fun x ↦ by rw [hT, Matrix.one_mul]) x
  refine SplitK0.of_idemImage e.endo_idem (i := i) (p := p) ?_ ?_
  · refine bundle_hom_ext b b fun x ↦ ?_
    rw [ambientFun_comp_apply, homMatrix_comp b c b, hp, hi, h6]
    rfl
  · refine bundle_hom_ext c c fun x ↦ ?_
    rw [ambientFun_comp_apply, homMatrix_comp c b c, hp, hi, h5]
    exact (e.homMatrix_endo x).symm

/-- Every family of idempotents is equivalent to the family of a bundle with its class. -/
theorem exists_bundle (e : IdemRep D X) : ∃ E : ContinuousBundle G X, e.toK = SplitK0.of E ∧
    e.Equivalent (bundleIdem E (Module.finBasis ℂ E.ambient.V)) := by
  obtain ⟨i, p, h1, h2⟩ := SplitK0.exists_idemImage e.endo e.endo_idem
  let E := SplitK0.idemImage e.endo e.endo_idem
  let T := (trivial G X).obj (matrixRep D)
  let c : Module.Basis ι ℂ T.ambient.V := ambientBasis D X
  let b := Module.finBasis ℂ E.ambient.V
  have hD (g : G) : basisRep T.ambient c g = D g := DFunLike.congr_fun (basisRep_matrixRep D) g
  refine ⟨E, rfl, fun x ↦ homMatrix c b (ambientFun p x), fun x ↦ homMatrix b c (ambientFun i x),
    continuous_homMatrix c b (matrixContinuous_ambientFun p),
    continuous_homMatrix b c (matrixContinuous_ambientFun i), fun g x ↦ ?_, fun g x ↦ ?_,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← hD, basisRep_apply, basisRep_apply, ← homMatrix_comp c b b, ← homMatrix_comp c c b,
      ambientFun_naturality]
  · rw [← hD, basisRep_apply, basisRep_apply, ← homMatrix_comp b c c, ← homMatrix_comp b b c,
      ambientFun_naturality]
  · rw [← homMatrix_comp c b c, ← ambientFun_comp_apply, h2]
    exact e.homMatrix_endo x
  · rw [← homMatrix_comp b c b, ← ambientFun_comp_apply, h1]
    rfl

/-- The composition of equivalences. -/
theorem Equivalent.trans {e : IdemRep D X} {f : IdemRep D' X} {h : IdemRep D₁ X}
    (H : e.Equivalent f) (H' : f.Equivalent h) : e.Equivalent h := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := H.exists_corner
  obtain ⟨u', v', k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := H'.exists_corner
  refine ⟨fun x ↦ u' x * u x, fun x ↦ v x * v' x, k1.matrix_mul h1, h2.matrix_mul k2,
    fun g x ↦ ?_, fun g x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← Matrix.mul_assoc, k3, Matrix.mul_assoc, h3, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h4, Matrix.mul_assoc, k4, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (v' x), k5, h8, h5]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (u x), h6, k10, k6]

/-- **Equivalent families have the same class.** -/
theorem toK_eq_of_equiv {e : IdemRep D X} {f : IdemRep D' X} (h : e.Equivalent f) :
    e.toK = f.toK := by
  obtain ⟨E, h1, h2⟩ := f.exists_bundle
  rw [h1]
  exact toK_eq_of _ (h.trans h2)

/-! ### Products -/

/-- The Kronecker product of two matrix representations. -/
def _root_.TopComb.kronRep (D : G →* Matrix ι ι ℂ) (D' : G →* Matrix κ κ ℂ) :
    G →* Matrix (ι × κ) (ι × κ) ℂ where
  toFun g := D g ⊗ₖ D' g
  map_one' := by rw [map_one, map_one, one_kronecker_one]
  map_mul' g h := by rw [map_mul, map_mul, mul_kronecker_mul]

theorem _root_.TopComb.continuous_kronecker {X : Type*} [TopologicalSpace X] {l m n p : Type*}
    {a : X → Matrix l m ℂ} {b : X → Matrix n p ℂ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x ↦ a x ⊗ₖ b x :=
  continuous_matrix fun i j ↦ (ha.matrix_elem i.1 j.1).mul (hb.matrix_elem i.2 j.2)

/-- The Kronecker product of two families of idempotents. -/
def kron (e : IdemRep D X) (f : IdemRep D' X) : IdemRep (kronRep D D') X where
  toFun x := e x ⊗ₖ f x
  continuous_toFun := continuous_kronecker e.continuous_toFun f.continuous_toFun
  mul_self x := by rw [← mul_kronecker_mul, e.mul_self, f.mul_self]
  equivariant g x := by
    change (D g ⊗ₖ D' g) * _ = _ * (D g ⊗ₖ D' g)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, e.equivariant, f.equivariant]

theorem kron_apply (e : IdemRep D X) (f : IdemRep D' X) (x : X) : e.kron f x = e x ⊗ₖ f x := rfl

theorem Equivalent.kron {e : IdemRep D X} {f : IdemRep D' X} {e' : IdemRep D₁ X}
    {f' : IdemRep D₁' X} (h : e.Equivalent e') (h' : f.Equivalent f') :
    (e.kron f).Equivalent (e'.kron f') := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨u', v', k1, k2, k3, k4, k5, k6⟩ := h'
  refine ⟨fun x ↦ u x ⊗ₖ u' x, fun x ↦ v x ⊗ₖ v' x, continuous_kronecker h1 k1,
    continuous_kronecker h2 k2, fun g x ↦ ?_, fun g x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · change (D₁ g ⊗ₖ D₁' g) * _ = _ * (D g ⊗ₖ D' g)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h3, k3]
  · change (D g ⊗ₖ D' g) * _ = _ * (D₁ g ⊗ₖ D₁' g)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h4, k4]
  · rw [← mul_kronecker_mul, h5, k5, kron_apply]
  · rw [← mul_kronecker_mul, h6, k6, kron_apply]

/-- **The class of a Kronecker product** is the product of the classes. -/
theorem toK_kron (e : IdemRep D X) (f : IdemRep D' X) : (e.kron f).toK = e.toK * f.toK := by
  obtain ⟨E, h1, h2⟩ := e.exists_bundle
  obtain ⟨F, k1, k2⟩ := f.exists_bundle
  rw [h1, k1, SplitK0.of_mul_of]
  let b := Module.finBasis ℂ E.ambient.V
  let b' := Module.finBasis ℂ F.ambient.V
  let c : Module.Basis _ ℂ (E ⊗ F).ambient.V := b.tensorProduct b'
  refine toK_eq_of c ?_
  obtain ⟨u, v, l1, l2, l3, l4, l5, l6⟩ := h2.kron k2
  have hD (g : G) : basisRep (E ⊗ F).ambient c g =
      kronRep (basisRep E.ambient b) (basisRep F.ambient b') g :=
    TensorProduct.toMatrix_map b b' b b' (actionHom E.ambient g).hom.hom
      (actionHom F.ambient g).hom.hom
  have hE (x : X) : bundleIdem (E ⊗ F) c x = (bundleIdem E b).kron (bundleIdem F b') x :=
    (congrArg (homMatrix c c) (idemFun_tensor E F x)).trans
      (TensorProduct.toMatrix_map b b' b b' (idemFun E x).hom.hom (idemFun F x).hom.hom)
  exact ⟨u, v, l1, l2, fun g x ↦ by rw [hD]; exact l3 g x, fun g x ↦ by rw [hD]; exact l4 g x,
    l5, fun x ↦ (l6 x).trans (hE x).symm⟩

/-! ### Naturality and homotopy invariance -/

section Naturality

variable {H : Type w} [Group H] {φ : H →* G} {Z : Type w'} [TopologicalSpace Z] [MulAction H Z]

/-- The pullback of a family of idempotents. -/
def res (e : IdemRep D X) (f : Z →ₑ[φ] X) (hf : Continuous f) : IdemRep (D.comp φ) Z where
  toFun z := e (f z)
  continuous_toFun := e.continuous_toFun.comp hf
  mul_self z := e.mul_self (f z)
  equivariant h z := by
    rw [map_smulₛₗ f h z]
    exact e.equivariant (φ h) (f z)

/-- **The classes of families of idempotents are natural**, also for changes of the group. -/
theorem resK_toK (e : IdemRep D X) (f : Z →ₑ[φ] X) (hf : Continuous f) :
    resK f hf e.toK = (e.res f hf).toK := by
  obtain ⟨E, h1, u, v, h2, h3, h4, h5, h6, h7⟩ := e.exists_bundle
  rw [h1, resK_of]
  refine (toK_eq_of (E := (resPull f hf).obj E) (Module.finBasis ℂ E.ambient.V)
    ⟨fun z ↦ u (f z), fun z ↦ v (f z), h2.comp hf, h3.comp hf, fun g z ↦ ?_, fun g z ↦ ?_,
      fun z ↦ h6 (f z), fun z ↦ h7 (f z)⟩).symm
  · exact (h4 (φ g) (f z)).trans (congrArg (fun y ↦ u y * D (φ g)) (map_smulₛₗ f g z).symm)
  · exact (h5 (φ g) (f z)).trans (congrArg (fun y ↦ v y * _) (map_smulₛₗ f g z).symm)

/-- The pullback along a `G`-map. -/
def pull {Z : Type w} [TopologicalSpace Z] [MulAction G Z] (e : IdemRep D X) (f : Z →[G] X)
    (hf : Continuous f) : IdemRep D Z where
  toFun z := e (f z)
  continuous_toFun := e.continuous_toFun.comp hf
  mul_self z := e.mul_self (f z)
  equivariant g z := by
    rw [map_smul f g z]
    exact e.equivariant g (f z)

theorem pull_toK {Z : Type w} [TopologicalSpace Z] [MulAction G Z] (e : IdemRep D X)
    (f : Z →[G] X) (hf : Continuous f) : pullContinuousK f hf e.toK = (e.pull f hf).toK := by
  obtain ⟨E, h1, u, v, h2, h3, h4, h5, h6, h7⟩ := e.exists_bundle
  rw [h1, pullContinuousK_of]
  refine (toK_eq_of (E := (ContinuousBundle.pull f hf).obj E) (Module.finBasis ℂ E.ambient.V)
    ⟨fun z ↦ u (f z), fun z ↦ v (f z), h2.comp hf, h3.comp hf, fun g z ↦ ?_, fun g z ↦ ?_,
      fun z ↦ h6 (f z), fun z ↦ h7 (f z)⟩).symm
  · exact (h4 g (f z)).trans (congrArg (fun y ↦ u y * D g) (map_smul f g z).symm)
  · exact (h5 g (f z)).trans (congrArg (fun y ↦ v y * _) (map_smul f g z).symm)

end Naturality

/-- **Homotopy invariance.** The members of a continuous family of families of idempotents, with a
preconnected parameter space, have the same class. -/
theorem toK_eq_of_homotopy [CompactSpace X] {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (e : T → IdemRep D X) (he : Continuous fun p : T × X ↦ e p.1 p.2) (s t : T) :
    (e s).toK = (e t).toK := by
  let P : IdemRep D (TrivialGSpace G T × X) :=
    { toFun := fun p ↦ e p.1 p.2
      continuous_toFun := he
      mul_self := fun p ↦ (e p.1).mul_self p.2
      equivariant := fun g p ↦ (e p.1).equivariant g p.2 }
  let f (t : T) : X →[G] TrivialGSpace G T × X := ⟨fun x ↦ (t, x), fun _ _ ↦ rfl⟩
  have h := DFunLike.congr_fun (pullContinuousK_homotopy (G := G) (T := T) f
    (continuous_id : Continuous fun p : T × X ↦ p) s t) P.toK
  have h2 (t : T) : pullContinuousK (f t) (continuous_const.prodMk continuous_id) P.toK =
    (e t).toK := P.pull_toK (f t) _
  rw [← h2, ← h2]
  exact h

/-! ### Constant families and sums -/

/-- The constant family with the value `1`. -/
def one (D : G →* Matrix ι ι ℂ) (X : Type v) [TopologicalSpace X] [MulAction G X] :
    IdemRep D X where
  toFun _ := 1
  continuous_toFun := continuous_const
  mul_self _ := Matrix.mul_one 1
  equivariant g _ := by rw [Matrix.mul_one, Matrix.one_mul]

theorem toK_one (D : G →* Matrix ι ι ℂ) :
    (one D X).toK = productBundleK G X (SplitK0.of (matrixRep D)) := by
  rw [productBundleK_of]
  refine toK_eq_of (E := (trivial G X).obj (matrixRep D)) (matrixRepBasis D) ?_
  have hD (g : G) : basisRep (matrixRep D) (matrixRepBasis D) g = D g :=
    DFunLike.congr_fun (basisRep_matrixRep D) g
  exact ⟨fun _ ↦ 1, fun _ ↦ 1, continuous_const, continuous_const,
    fun g _ ↦ (congrArg (· * 1) (hD g)).trans ((Matrix.mul_one _).trans (Matrix.one_mul _).symm),
    fun g _ ↦ (Matrix.mul_one _).trans ((hD g).symm.trans (Matrix.one_mul _).symm),
    fun _ ↦ Matrix.mul_one _,
    fun x ↦ (Matrix.mul_one _).trans (bundleIdem_trivial (matrixRep D) _ x).symm⟩

/-- The class of the family `1` for the trivial representation of dimension 1. -/
theorem toK_one_unit : (one (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) X).toK = 1 := by
  let b : Module.Basis (Fin 1) ℂ (𝟙_ (FDRep ℂ G)).V := Module.Basis.singleton (Fin 1) ℂ
  have hD (g : G) : basisRep (𝟙_ (FDRep ℂ G)) b g = 1 := homMatrix_id b
  rw [SplitK0.one_def]
  refine toK_eq_of (E := 𝟙_ (ContinuousBundle G X)) b ?_
  exact ⟨fun _ ↦ 1, fun _ ↦ 1, continuous_const, continuous_const,
    fun g _ ↦ congrArg (· * 1) (hD g), fun g _ ↦ congrArg (1 * ·) (hD g).symm,
    fun _ ↦ Matrix.mul_one _,
    fun x ↦ (Matrix.mul_one _).trans (bundleIdem_trivial (𝟙_ (FDRep ℂ G)) b x).symm⟩

/-- **The class of a sum** of two orthogonal families of idempotents is the sum of the classes. -/
theorem toK_eq_add {e f h : IdemRep D X} (h1 : ∀ x, h x = e x + f x) (h2 : ∀ x, e x * f x = 0)
    (h3 : ∀ x, f x * e x = 0) : h.toK = e.toK + f.toK := by
  have h4 : e.endo + f.endo = h.endo :=
    bundle_hom_ext (ambientBasis D X) (ambientBasis D X) fun x ↦ by
      rw [ambientFun_add_apply, map_add, homMatrix_endo, homMatrix_endo, homMatrix_endo, h1]
  have h5 (e f : IdemRep D X) (h2 : ∀ x, e x * f x = 0) : f.endo ≫ e.endo = 0 :=
    bundle_hom_ext (ambientBasis D X) (ambientBasis D X) fun x ↦ by
      rw [ambientFun_comp_apply, ambientFun_zero_apply, map_zero]
      refine (homMatrix_comp (ambientBasis D X) (ambientBasis D X) (ambientBasis D X) _ _).trans ?_
      rw [homMatrix_endo, homMatrix_endo, h2]
  exact of_idemImage_eq_add h4 e.endo_idem f.endo_idem h.endo_idem (h5 f e h3) (h5 e f h2)

end IdemRep

end TopComb
