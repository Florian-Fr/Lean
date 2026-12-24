module

public import TopComb.KTheory.EquivariantPeriodicity.IndexBundles
public import TopComb.KTheory.EquivariantThom.FibreIntegral

/-!
# Index bundles of equivariant bundles over a product with a quantized space

Let `P` be a `G`-space with an invariant quantization over the `G`-space `S`, and let `E` be a
`G`-bundle over `X × S`. An **index presentation** of `E` by a bundle `F` over `X` consists of maps
`i(x, s) : F_x → E_(x, p(s))` and `r(x, s) : E_(x, p(s)) → F_x`, for `s ∈ P`, such that the integral
of the composites `F_x → E_(x, p(s)) → F_x` is the identity
(`TopComb.EquivariantThom.IndexDatum`).

A sequence `Fₙ` of bundles over `X` is an **index sequence** of `E` if there are index presentations
of `E` by `Fₙ` for which the kernels `E_(x, p(t)) → F_x → E_(x, p(s))` approach the kernels
`Kₙ(s, t) e(x, t) e(x, s)` (`TopComb.EquivariantThom.IsIndex`).

This is the generalization of the index sequences in
`TopComb.KTheory.EquivariantPeriodicity.IndexBundles` for the 2-sphere with the trivial action.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory
open scoped Classical MonoidalCategory

namespace TopComb.EquivariantThom

open BurnsideRing ContinuousBundle Quantization

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S] [Quantization P S]
  [CompactProbabilitySpace P] [MulAction G P] [MulAction G S] [Invariant G P]

/-! ### Index presentations -/

/-- The point `(x, p(s))` of `X × S` given by a point `s` of `P`. -/
def basePt (x : X) (s : P) : X × S := (x, proj s)

omit [TopologicalSpace X] [CompactProbabilitySpace P] in
theorem smul_basePt (g : G) (x : X) (s : P) : g • basePt x s = basePt (g • x) (g • s) :=
  Prod.ext rfl (Invariant.proj_smul g s).symm

omit [CompactProbabilitySpace P] in
theorem continuous_basePt : Continuous fun p : X × P ↦ basePt p.1 p.2 :=
  continuous_fst.prodMk (continuous_proj.comp continuous_snd)

omit [TopologicalSpace X] [CompactProbabilitySpace P] in
theorem basePt_eq {s t : P} (h : proj s = proj t) (x : X) : basePt x s = basePt x t :=
  congrArg (Prod.mk x) h

/-- Equivariant continuous families of linear maps `F_x → E_(x, s) → F_x` for a bundle `E` over
`X × S` and a bundle `F` over `X`. The linear maps are given on the ambient representations. -/
@[ext]
structure IndexMaps (P : Type) {S : Type} [TopologicalSpace P] [MeasureSpace P]
    [TopologicalSpace S] [Quantization P S] [MulAction G P] [MulAction G S]
    (E : ContinuousBundle G (X × S)) (F : ContinuousBundle G X) where
  /-- The maps `F_x → E_(x, s)`. -/
  incl : X → P → (F.ambient.V ⟶ E.ambient.V)
  /-- The maps `E_(x, s) → F_x`. -/
  retr : X → P → (E.ambient.V ⟶ F.ambient.V)
  continuous_incl : MatrixContinuous fun p : X × P ↦ incl p.1 p.2
  continuous_retr : MatrixContinuous fun p : X × P ↦ retr p.1 p.2
  smul_incl : ∀ g x s,
    actionHom F.ambient g ≫ incl (g • x) (g • s) = incl x s ≫ actionHom E.ambient g
  smul_retr : ∀ g x s,
    actionHom E.ambient g ≫ retr (g • x) (g • s) = retr x s ≫ actionHom F.ambient g
  idem_incl : ∀ x s, idemFun F x ≫ incl x s = incl x s
  incl_idem : ∀ x s, incl x s ≫ idemFun E (basePt x s) = incl x s
  idem_retr : ∀ x s, idemFun E (basePt x s) ≫ retr x s = retr x s
  retr_idem : ∀ x s, retr x s ≫ idemFun F x = retr x s

/-- An **index presentation** of a bundle `E` over `X × S` by a bundle `F` over `X`: equivariant
continuous families of linear maps `F_x → E_(x, s) → F_x` such that the integral of the composites
over `s` is the identity. -/
structure IndexDatum (P : Type) {S : Type} [TopologicalSpace P] [MeasureSpace P]
    [TopologicalSpace S] [Quantization P S] [MulAction G P] [MulAction G S]
    (E : ContinuousBundle G (X × S)) (F : ContinuousBundle G X)
    extends IndexMaps P E F where
  integral_eq : ∀ x, fibreIntegral (fun s ↦ incl x s ≫ retr x s) = idemFun F x

namespace IndexMaps

variable {E E' : ContinuousBundle G (X × S)} {F F' : ContinuousBundle G X}

/-- The kernel `E_(x, t) → F_x → E_(x, s)` of an index presentation. -/
def kernelFun (D : IndexMaps P E F) (x : X) (s t : P) : E.ambient.V ⟶ E.ambient.V :=
  D.retr x t ≫ D.incl x s

omit [CompactProbabilitySpace P] [Invariant G P] in
theorem continuous_kernelFun (D : IndexMaps P E F) :
    MatrixContinuous fun p : X × P × P ↦ D.kernelFun p.1 p.2.1 p.2.2 :=
  (D.continuous_retr.pull (h := fun p : X × P × P ↦ (p.1, p.2.2)) (by fun_prop)).comp
    (D.continuous_incl.pull (h := fun p : X × P × P ↦ (p.1, p.2.1)) (by fun_prop))

/-- The kernel `Kₙ(s, t) e(x, t) e(x, s)` of the compressed projection. -/
def modelFun (E : ContinuousBundle G (X × S)) (x : X) (s t : P) :
    E.ambient.V ⟶ E.ambient.V :=
  idemFun E (basePt x t) ≫ idemFun E (basePt x s)

omit [MulAction G P] [Invariant G P] [CompactProbabilitySpace P] in
theorem continuous_modelFun (E : ContinuousBundle G (X × S)) :
    MatrixContinuous fun p : X × P × P ↦ modelFun E p.1 p.2.1 p.2.2 :=
  ((matrixContinuous_idemFun E).pull (h := fun p : X × P × P ↦ basePt p.1 p.2.2)
    (continuous_basePt.comp (g := fun p : X × P ↦ basePt p.1 p.2)
      (f := fun p : X × P × P ↦ (p.1, p.2.2)) (by fun_prop))).comp
    ((matrixContinuous_idemFun E).pull (h := fun p : X × P × P ↦ basePt p.1 p.2.1)
      (continuous_basePt.comp (g := fun p : X × P ↦ basePt p.1 p.2)
        (f := fun p : X × P × P ↦ (p.1, p.2.1)) (by fun_prop)))

end IndexMaps

/-- The defect of a sequence of index presentations: the difference of the kernel and the kernel
`Kₙ(s, t) e(x, t) e(x, s)`. -/
def indexDefect {E : ContinuousBundle G (X × S)} {F : ℕ → ContinuousBundle G X}
    (D : ∀ n, IndexDatum P E (F n)) (n : ℕ) (x : X) (s t : P) : E.ambient.V ⟶ E.ambient.V :=
  (D n).kernelFun x s t - kernel n s t • IndexMaps.modelFun E x s t

omit [Invariant G P] [CompactProbabilitySpace P] in
theorem continuous_indexDefect {E : ContinuousBundle G (X × S)}
    {F : ℕ → ContinuousBundle G X} (D : ∀ n, IndexDatum P E (F n)) (n : ℕ) (x : X) (s : P) :
    MatrixContinuous (indexDefect D n x s) := by
  have h := (D n).continuous_kernelFun.add
    (matrixContinuous_kernel_smul n (IndexMaps.continuous_modelFun E)).neg
  simp only [← sub_eq_add_neg] at h
  exact h.pull (h := fun t ↦ (x, s, t)) (by fun_prop)

variable (P) in
/-- The sequence `Fₙ` of bundles over `X` is an **index sequence** of the bundle `E` over
`X × S`. -/
def IsIndex (E : ContinuousBundle G (X × S)) (F : ℕ → ContinuousBundle G X) : Prop :=
  ∃ D : ∀ n, IndexDatum P E (F n), KernelNull (indexDefect D)

end TopComb.EquivariantThom
