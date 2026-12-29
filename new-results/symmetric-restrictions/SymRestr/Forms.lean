module

public import SymRestr.Lib.Isometries
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Real forms on Euclidean spaces and their symmetric restrictions

A form of degree `d` on a real vector space `V` is a function `y ↦ M(y, …, y)` for a multilinear
form `M` in `d` variables; on `ℝⁿ` these are the homogeneous polynomials of degree `d`
(`SymRestr.mem_formSpace_iff_polynomial` in `SymRestr/Polynomials.lean`).

* `SymRestr.Form V d`: the space `𝒫_d(V)` of forms of degree `d`, with the topology of locally
  uniform convergence;
* `SymRestr.Form.comp`: the form `Q ∘ A` for a linear map `A`;
* `SymRestr.IsInvariant G Q`: the form `Q` is invariant under the group `G` of linear isometries;
* `SymRestr.HasCommonRestriction G P`: the forms `P₁, …, Pₘ` on `E` have a common `G`-symmetric
  restriction, that is, a linear isometry `X` for which all `Pᵢ ∘ X` are `G`-invariant;
* `SymRestr.threshold G d`: the number `n_G(d₁, …, dₘ)`, the least `n` such that any forms of
  degrees `d₁, …, dₘ` on `ℝⁿ` have a common `G`-symmetric restriction.
-/

@[expose] public section

noncomputable section

open Set Topology Module

namespace SymRestr

variable {U V W E F : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The function `y ↦ M(y, …, y)`. -/
def diagonal (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (d : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin d => V) ℝ →ₗ[ℝ] C(V, ℝ) where
  toFun M := ⟨fun y => M fun _ => y, M.cont.comp (continuous_pi fun _ => continuous_id)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The forms of degree `d` as a subspace of the continuous functions: the functions
`y ↦ M(y, …, y)` for the continuous multilinear forms `M` in `d` variables. -/
def formSpace (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (d : ℕ) :
    Submodule ℝ C(V, ℝ) :=
  LinearMap.range (diagonal V d)

/-- The space `𝒫_d(V)` of real forms of degree `d` on `V`, with the topology of locally uniform
convergence. -/
abbrev Form (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (d : ℕ) : Type _ :=
  formSpace V d

variable {d m : ℕ}

theorem mem_formSpace_iff {f : C(V, ℝ)} :
    f ∈ formSpace V d ↔ ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin d => V) ℝ,
      ∀ y, f y = M fun _ => y :=
  ⟨fun ⟨M, hM⟩ => ⟨M, fun _ => hM ▸ rfl⟩,
    fun ⟨M, hM⟩ => ⟨M, ContinuousMap.ext fun y => (hM y).symm⟩⟩

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (Form V d) := by
  have : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin d => V) ℝ) :=
    Module.Finite.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ) (A := ℝ))
      ContinuousMultilinearMap.toMultilinearMap_injective
  unfold Form formSpace
  infer_instance

namespace Form

instance : CoeFun (Form V d) fun _ => V → ℝ := ⟨fun Q => Q.1⟩

@[ext] theorem ext {Q R : Form V d} (h : ∀ y, Q y = R y) : Q = R :=
  Subtype.ext (ContinuousMap.ext h)

theorem continuous_coe (Q : Form V d) : Continuous fun y => Q y := Q.1.continuous

@[simp] theorem add_apply (Q R : Form V d) (y : V) : (Q + R) y = Q y + R y := rfl

@[simp] theorem sub_apply (Q R : Form V d) (y : V) : (Q - R) y = Q y - R y := rfl

@[simp] theorem smul_apply (c : ℝ) (Q : Form V d) (y : V) : (c • Q) y = c * Q y := rfl

@[simp] theorem zero_apply (y : V) : (0 : Form V d) y = 0 := rfl

/-- A form is homogeneous. -/
theorem apply_smul (Q : Form V d) (c : ℝ) (y : V) : Q (c • y) = c ^ d * Q y := by
  obtain ⟨M, hM⟩ := mem_formSpace_iff.1 Q.2
  rw [hM, hM]
  simpa using M.map_smul_univ (fun _ => c) fun _ => y

/-- The form `Q ∘ A` for a continuous linear map `A`. -/
def comp (Q : Form V d) (A : U →L[ℝ] V) : Form U d :=
  ⟨Q.1.comp ⟨A, A.continuous⟩, by
    obtain ⟨M, hM⟩ := mem_formSpace_iff.1 Q.2
    exact mem_formSpace_iff.2 ⟨M.compContinuousLinearMap fun _ => A, fun y => hM _⟩⟩

@[simp] theorem comp_apply (Q : Form V d) (A : U →L[ℝ] V) (y : U) : Q.comp A y = Q (A y) := rfl

theorem comp_comp (Q : Form V d) (A : U →L[ℝ] V) (B : W →L[ℝ] U) :
    (Q.comp A).comp B = Q.comp (A.comp B) := rfl

@[simp] theorem comp_id (Q : Form V d) : Q.comp (.id ℝ V) = Q := rfl

/-- The linear map `Q ↦ Q ∘ A`. -/
def compₗ (A : U →L[ℝ] V) : Form V d →ₗ[ℝ] Form U d where
  toFun Q := Q.comp A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem compₗ_apply (A : U →L[ℝ] V) (Q : Form V d) : compₗ A Q = Q.comp A := rfl

/-- The composition `Q ∘ A` depends continuously on `Q` and `A`. -/
theorem continuous_comp [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] :
    Continuous fun p : Form V d × (U →L[ℝ] V) => p.1.comp p.2 := by
  have : ProperSpace U := FiniteDimensional.proper ℝ U
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  exact ContinuousEval.continuous_eval.comp ((continuous_subtype_val.comp
    (continuous_fst.comp continuous_fst)).prodMk (isBoundedBilinearMap_apply.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

/-- A map into the space of forms on a finite-dimensional space is continuous if its values at each
vector are. -/
theorem continuous_of_apply [FiniteDimensional ℝ V] {Z : Type*} [TopologicalSpace Z]
    {f : Z → Form V d} (h : ∀ y, Continuous fun z => f z y) : Continuous f := by
  let e : Form V d →ₗ[ℝ] V → ℝ :=
    { toFun := fun Q y => Q y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he : LinearMap.ker e = ⊥ := LinearMap.ker_eq_bot.2 fun Q R h => ext (congrFun h)
  exact (LinearMap.isClosedEmbedding_of_injective he).isInducing.continuous_iff.2
    (continuous_pi h)

theorem continuous_apply_right (y : V) : Continuous fun Q : Form V d => Q y :=
  (ContinuousEvalConst.continuous_eval_const y).comp continuous_subtype_val

end Form

/-! ### Invariant forms and symmetric restrictions -/

/-- The form `Q` is invariant under the group `G` of linear isometries. -/
def IsInvariant (G : Subgroup (U ≃ₗᵢ[ℝ] U)) (Q : Form U d) : Prop :=
  ∀ g ∈ G, ∀ y, Q (g y) = Q y

/-- The forms `P₁, …, Pₘ` on `E` have a common `G`-symmetric restriction: a linear isometry
`X : U → E` such that all forms `Pᵢ ∘ X` are `G`-invariant. -/
def HasCommonRestriction (G : Subgroup (U ≃ₗᵢ[ℝ] U)) {d : Fin m → ℕ} (P : ∀ i, Form E (d i)) :
    Prop :=
  ∃ X : U →ₗᵢ[ℝ] E, ∀ i, IsInvariant G ((P i).comp X.toContinuousLinearMap)

/-- Common symmetric restrictions of the forms `Pᵢ ∘ A`, for a linear isometry `A`, give common
symmetric restrictions of the forms `Pᵢ`. -/
theorem HasCommonRestriction.of_comp {G : Subgroup (U ≃ₗᵢ[ℝ] U)} {d : Fin m → ℕ}
    {P : ∀ i, Form E (d i)} (A : F →ₗᵢ[ℝ] E)
    (h : HasCommonRestriction G fun i => (P i).comp A.toContinuousLinearMap) :
    HasCommonRestriction G P :=
  let ⟨X, hX⟩ := h
  ⟨A.comp X, hX⟩

/-- Every tuple of forms of degrees `d₁, …, dₘ` on `ℝⁿ` has a common `G`-symmetric restriction. -/
def AlwaysRestricts (G : Subgroup (U ≃ₗᵢ[ℝ] U)) (d : Fin m → ℕ) (n : ℕ) : Prop :=
  ∀ P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i), HasCommonRestriction G P

/-- The coordinate inclusion `ℝⁿ → ℝᵖ` for `n ≤ p`. -/
theorem exists_isometry_euclidean {n p : ℕ} (h : n ≤ p) :
    Nonempty (EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : Orthonormal ℝ fun i : Fin n =>
      EuclideanSpace.basisFun (Fin p) ℝ (Fin.castLE h i) :=
    (EuclideanSpace.basisFun (Fin p) ℝ).orthonormal.comp _ (Fin.castLE_injective h)
  refine ⟨(b.toBasis.constr ℝ fun i : Fin n =>
    EuclideanSpace.basisFun (Fin p) ℝ (Fin.castLE h i)).isometryOfOrthonormal
      (v := b.toBasis) (by simp) ?_⟩
  convert hv using 1
  funext i
  simp

theorem AlwaysRestricts.mono {G : Subgroup (U ≃ₗᵢ[ℝ] U)} {d : Fin m → ℕ} {n p : ℕ} (hnp : n ≤ p)
    (h : AlwaysRestricts G d n) : AlwaysRestricts G d p := fun _ =>
  let ⟨A⟩ := exists_isometry_euclidean hnp
  .of_comp A (h _)

/-- The number `n_G(d₁, …, dₘ)`: the least `n` such that any forms `P₁, …, Pₘ` of degrees
`d₁, …, dₘ` on `ℝⁿ` have a common `G`-symmetric restriction. (It is `0` if there is no such `n`.) -/
def threshold (G : Subgroup (U ≃ₗᵢ[ℝ] U)) (d : Fin m → ℕ) : ℕ :=
  sInf {n | AlwaysRestricts G d n}

theorem threshold_le {G : Subgroup (U ≃ₗᵢ[ℝ] U)} {d : Fin m → ℕ} {n : ℕ}
    (h : AlwaysRestricts G d n) : threshold G d ≤ n :=
  Nat.sInf_le h

/-- If the property holds in some dimension, it holds exactly in the dimensions `n ≥ n_G(d)`. -/
theorem alwaysRestricts_iff {G : Subgroup (U ≃ₗᵢ[ℝ] U)} {d : Fin m → ℕ} {p : ℕ}
    (h : AlwaysRestricts G d p) {n : ℕ} : AlwaysRestricts G d n ↔ threshold G d ≤ n :=
  ⟨threshold_le, fun hn => .mono hn (Nat.sInf_mem (s := {n | AlwaysRestricts G d n}) ⟨p, h⟩)⟩

theorem lt_threshold {G : Subgroup (U ≃ₗᵢ[ℝ] U)} {d : Fin m → ℕ} {n p : ℕ}
    (h : AlwaysRestricts G d p) (hn : ¬AlwaysRestricts G d n) : n < threshold G d :=
  not_le.1 fun h' => hn ((alwaysRestricts_iff h).2 h')

end SymRestr
