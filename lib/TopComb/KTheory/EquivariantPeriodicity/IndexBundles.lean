module

public import TopComb.KTheory.EquivariantPairs.TrivialDecomposition
public import TopComb.KTheory.EquivariantPeriodicity.FibreIntegral
public import TopComb.KTheory.EquivariantPeriodicity.ProjectiveLine

/-!
# Index bundles of equivariant bundles over a product with the 2-sphere

Let `E` be a `G`-bundle over `X × S²`, where `G` acts trivially on `S²`. An **index presentation**
of `E` by a bundle `F` over `X` consists of maps `i(x, s) : F_x → E_(x, s)` and
`r(x, s) : E_(x, s) → F_x`, for `s` in the parameter space of the projective line, such that the
integral of the composites `F_x → E_(x, s) → F_x` is the identity
(`TopComb.BurnsideRing.IndexDatum`). The composites `E_(x, t) → F_x → E_(x, s)` are the kernel of a
projection operator in the sections of `E` along `S²`.

A sequence `Fₙ` of bundles over `X` is an **index sequence** of `E` if there are index presentations
of `E` by `Fₙ` for which these kernels approach the kernels `Kₙ(s, t) e(x, t) e(x, s)`, where `Kₙ`
is the kernel of the projection onto the homogeneous polynomials of degree `n`
(`TopComb.BurnsideRing.IsIndex`). For a holomorphic bundle `E` over the projective line and large
`n` the space of holomorphic sections of `E ⊗ O(n)` has this property.

This file contains the formal properties of index sequences: isomorphisms, direct sums, products
with bundles over `X` and pullbacks.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped Classical MonoidalCategory

namespace TopComb.BurnsideRing

open SphereKernel ContinuousBundle
open KTheory (Sphere2)

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

/-! ### The functions of morphisms on the ambient representations -/

section Ambient

variable {E F D : ContinuousBundle G X}

theorem ambientFun_comp_apply (u : E ⟶ F) (w : F ⟶ D) (x : X) :
    ambientFun (u ≫ w) x = ambientFun u x ≫ ambientFun w x := by
  have h : ambientHom (u ≫ w) = ambientHom u ≫ ambientHom w := by
    change E.proj ≫ (u.val ≫ w.val) ≫ D.incl =
      (E.proj ≫ u.val ≫ F.incl) ≫ F.proj ≫ w.val ≫ D.incl
    simp only [Category.assoc, ContinuousBundle.retract_assoc]
  exact congrArg (fun m ↦ fibreMap m x) h

theorem ambientFun_add_apply (u w : E ⟶ F) (x : X) :
    ambientFun (u + w) x = ambientFun u x + ambientFun w x := by
  have h : ambientHom (u + w) = ambientHom u + ambientHom w := by
    change E.proj ≫ (u.val + w.val) ≫ F.incl = E.proj ≫ u.val ≫ F.incl + E.proj ≫ w.val ≫ F.incl
    rw [Preadditive.add_comp, Preadditive.comp_add]
  exact congrArg (fun m ↦ fibreMap m x) h

theorem ambientFun_zero_apply (x : X) : ambientFun (0 : E ⟶ F) x = 0 :=
  (ambientFun_eq_zero_iff _ x).2 rfl

theorem ambientFun_injective {u v : E ⟶ F} (h : ∀ x, ambientFun u x = ambientFun v x) : u = v := by
  have h' : ambientHom u = ambientHom v := fibreMap_ext h
  refine Subtype.ext ?_
  rw [← incl_ambientHom_proj u, h', incl_ambientHom_proj]

/-- The idempotent of a bundle on the ambient representation. -/
def idemFun (E : ContinuousBundle G X) (x : X) : E.ambient.V ⟶ E.ambient.V := ambientFun (𝟙 E) x

theorem idemFun_comp_ambientFun (u : E ⟶ F) (x : X) :
    idemFun E x ≫ ambientFun u x = ambientFun u x := by
  rw [idemFun, ← ambientFun_comp_apply, Category.id_comp]

theorem ambientFun_comp_idemFun (u : E ⟶ F) (x : X) :
    ambientFun u x ≫ idemFun F x = ambientFun u x := by
  rw [idemFun, ← ambientFun_comp_apply, Category.comp_id]

theorem idemFun_idem (E : ContinuousBundle G X) (x : X) :
    idemFun E x ≫ idemFun E x = idemFun E x := idemFun_comp_ambientFun (𝟙 E) x

theorem matrixContinuous_idemFun (E : ContinuousBundle G X) : MatrixContinuous (idemFun E) :=
  matrixContinuous_ambientFun (𝟙 E)

/-- The morphism of bundles given by an equivariant function with values in the linear maps of the
ambient representations. -/
def homOfAmbientFun (f : X → (E.ambient.V ⟶ F.ambient.V))
    (hf : ∀ g x, actionHom E.ambient g ≫ f (g • x) = f x ≫ actionHom F.ambient g)
    (hc : MatrixContinuous f) : E ⟶ F :=
  liftHom E F (homOfFun f hf) (regular_homOfFun hf hc)

theorem ambientFun_homOfAmbientFun (f : X → (E.ambient.V ⟶ F.ambient.V))
    (hf : ∀ g x, actionHom E.ambient g ≫ f (g • x) = f x ≫ actionHom F.ambient g)
    (hc : MatrixContinuous f) (h : ∀ x, idemFun E x ≫ f x = f x)
    (h' : ∀ x, f x ≫ idemFun F x = f x) (x : X) :
    ambientFun (homOfAmbientFun f hf hc) x = f x := by
  have h1 : ambientFun (homOfAmbientFun f hf hc) x = idemFun E x ≫ f x ≫ idemFun F x := by
    let y := ActionCategory.objEquiv G X x
    change E.proj.app y ≫ (E.incl.app y ≫ f x ≫ F.proj.app y) ≫ F.incl.app y =
      (E.proj.app y ≫ 𝟙 _ ≫ E.incl.app y) ≫ f x ≫ F.proj.app y ≫ 𝟙 _ ≫ F.incl.app y
    simp only [Category.assoc, Category.id_comp]
    exact congrArg (fun m ↦ E.proj.app y ≫ E.incl.app y ≫ m) (Category.assoc _ _ _)
  rw [h1, h', h]

end Ambient

/-! ### Index presentations -/

/-- The product of `X` with the 2-sphere with the trivial action. -/
abbrev SphereProd (G : Type u) (X : Type v) : Type v := X × TrivialGSpace G Sphere2

/-- The point `(x, s)` of `X × S²` given by a parameter `s`. -/
def spherePt (G : Type u) (x : X) (s : Param) : SphereProd G X := (x, toSphere s)

omit [TopologicalSpace X] in
theorem smul_spherePt (g : G) (x : X) (s : Param) :
    g • spherePt G x s = spherePt G (g • x) s := rfl

omit [Group G] [MulAction G X] in
theorem continuous_spherePt : Continuous fun p : X × Param ↦ spherePt G p.1 p.2 :=
  continuous_fst.prodMk (continuous_toSphere.comp continuous_snd)

omit [Group G] [TopologicalSpace X] [MulAction G X] in
theorem spherePt_eq {s t : Param} (h : ‖pairing s t‖ = 1) (x : X) :
    spherePt G x s = spherePt G x t :=
  congrArg (Prod.mk x) (toSphere_eq_of_norm_pairing h)

/-- Equivariant continuous families of linear maps `F_x → E_(x, s) → F_x` for a bundle `E` over
`X × S²` and a bundle `F` over `X`. The linear maps are given on the ambient representations. -/
@[ext]
structure IndexMaps (E : ContinuousBundle G (SphereProd G X)) (F : ContinuousBundle G X) where
  /-- The maps `F_x → E_(x, s)`. -/
  incl : X → Param → (F.ambient.V ⟶ E.ambient.V)
  /-- The maps `E_(x, s) → F_x`. -/
  retr : X → Param → (E.ambient.V ⟶ F.ambient.V)
  continuous_incl : MatrixContinuous fun p : X × Param ↦ incl p.1 p.2
  continuous_retr : MatrixContinuous fun p : X × Param ↦ retr p.1 p.2
  smul_incl : ∀ g x s, actionHom F.ambient g ≫ incl (g • x) s = incl x s ≫ actionHom E.ambient g
  smul_retr : ∀ g x s, actionHom E.ambient g ≫ retr (g • x) s = retr x s ≫ actionHom F.ambient g
  idem_incl : ∀ x s, idemFun F x ≫ incl x s = incl x s
  incl_idem : ∀ x s, incl x s ≫ idemFun E (spherePt G x s) = incl x s
  idem_retr : ∀ x s, idemFun E (spherePt G x s) ≫ retr x s = retr x s
  retr_idem : ∀ x s, retr x s ≫ idemFun F x = retr x s

/-- An **index presentation** of a bundle `E` over `X × S²` by a bundle `F` over `X`: equivariant
continuous families of linear maps `F_x → E_(x, s) → F_x` such that the integral of the composites
over `s` is the identity. -/
structure IndexDatum (E : ContinuousBundle G (SphereProd G X)) (F : ContinuousBundle G X)
    extends IndexMaps E F where
  integral_eq : ∀ x, fibreIntegral (fun s ↦ incl x s ≫ retr x s) = idemFun F x

namespace IndexMaps

variable {E E' : ContinuousBundle G (SphereProd G X)} {F F' : ContinuousBundle G X}

/-- The kernel `E_(x, t) → F_x → E_(x, s)` of an index presentation. -/
def kernelFun (D : IndexMaps E F) (x : X) (s t : Param) : E.ambient.V ⟶ E.ambient.V :=
  D.retr x t ≫ D.incl x s

theorem continuous_kernelFun (D : IndexMaps E F) :
    MatrixContinuous fun p : X × Param × Param ↦ D.kernelFun p.1 p.2.1 p.2.2 :=
  (D.continuous_retr.pull (h := fun p : X × Param × Param ↦ (p.1, p.2.2)) (by fun_prop)).comp
    (D.continuous_incl.pull (h := fun p : X × Param × Param ↦ (p.1, p.2.1)) (by fun_prop))

/-- The kernel `Kₙ(s, t) e(x, t) e(x, s)` of the compressed projection. -/
def modelFun (E : ContinuousBundle G (SphereProd G X)) (x : X) (s t : Param) :
    E.ambient.V ⟶ E.ambient.V :=
  idemFun E (spherePt G x t) ≫ idemFun E (spherePt G x s)

theorem continuous_modelFun (E : ContinuousBundle G (SphereProd G X)) :
    MatrixContinuous fun p : X × Param × Param ↦ modelFun E p.1 p.2.1 p.2.2 :=
  ((matrixContinuous_idemFun E).pull (h := fun p : X × Param × Param ↦ spherePt G p.1 p.2.2)
    (continuous_spherePt.comp (g := fun p : X × Param ↦ spherePt G p.1 p.2)
      (f := fun p : X × Param × Param ↦ (p.1, p.2.2)) (by fun_prop))).comp
    ((matrixContinuous_idemFun E).pull (h := fun p : X × Param × Param ↦ spherePt G p.1 p.2.1)
      (continuous_spherePt.comp (g := fun p : X × Param ↦ spherePt G p.1 p.2)
        (f := fun p : X × Param × Param ↦ (p.1, p.2.1)) (by fun_prop)))

end IndexMaps

/-- The defect of a sequence of index presentations: the difference of the kernel and the kernel
`Kₙ(s, t) e(x, t) e(x, s)`. -/
def indexDefect {E : ContinuousBundle G (SphereProd G X)} {F : ℕ → ContinuousBundle G X}
    (D : ∀ n, IndexDatum E (F n)) (n : ℕ) (x : X) (s t : Param) : E.ambient.V ⟶ E.ambient.V :=
  (D n).kernelFun x s t - kernel n s t • IndexMaps.modelFun E x s t

theorem continuous_indexDefect {E : ContinuousBundle G (SphereProd G X)}
    {F : ℕ → ContinuousBundle G X} (D : ∀ n, IndexDatum E (F n)) (n : ℕ) (x : X) (s : Param) :
    MatrixContinuous (indexDefect D n x s) := by
  have h := (D n).continuous_kernelFun.add
    (matrixContinuous_kernel_smul n (IndexMaps.continuous_modelFun E)).neg
  simp only [← sub_eq_add_neg] at h
  exact h.pull (h := fun t ↦ (x, s, t)) (by fun_prop)

/-- The sequence `Fₙ` of bundles over `X` is an **index sequence** of the bundle `E` over
`X × S²`. -/
def IsIndex (E : ContinuousBundle G (SphereProd G X)) (F : ℕ → ContinuousBundle G X) : Prop :=
  ∃ D : ∀ n, IndexDatum E (F n), KernelNull (indexDefect D)

end TopComb.BurnsideRing
