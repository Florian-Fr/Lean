module

public import TopComb.AlgebraicHelly.ShatterKoszulSpectral
public import TopComb.Leray.ShatterLinearKoszul

/-! # Fixed-total-degree linear-form Koszul bicomplex

A covariant diagram of cochain complexes on the subsets of a
finite index set supplies the coefficient cochains. The horizontal
differential is the linear-form Koszul map, while the vertical
differential is induced by the coefficient cochain differential. Fixed
polynomial-plus-exterior degree is imposed by a support submodule.
The two differentials give the previously constructed finite column
filtration and spectral sequence.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul

universe u v w z

namespace TopComb.AlgebraicHelly

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {F : Type v} [Field F]

/-- A sequence of coefficient restriction diagrams with a square-zero cochain differential. -/
structure ShatterRestrictionCochains (ι : Type u) (F : Type v) [Field F] where
  /-- The diagram in cochain degree `q`. -/
  D : ℤ → RestrictionDiagram.{u,v,w} ι F
  /-- The differential from cochain degree `q - 1` to `q`. -/
  d : ∀ q : ℤ, RestrictionDiagram.Hom (D (q-1)) (D q)
  dsq : ∀ q, (d q).comp (d (q-1)) = 0

namespace ShatterRestrictionCochains

variable (C : ShatterRestrictionCochains.{u,v,w} ι F)
    {J : Type z} [Fintype J] [DecidableEq J]

/-- The unrestricted array of exterior and polynomial degrees. -/
abbrev Array (q : ℤ) := ∀ e k : ℕ, (C.D q).LinearKoszulGroup J e k

/-- Horizontal Koszul differential on the degree arrays. -/
def arrayH (b : J → ι → F) (q : ℤ) : C.Array (J := J) q →ₗ[F] C.Array (J := J) q where
  toFun x e k := match k with
    | 0 => 0
    | k+1 => (C.D q).linearKoszulD b e k (x (e+1) k)
  map_add' x y := by
    funext e k
    cases k
    · exact (zero_add 0).symm
    · rename_i k
      exact map_add ((C.D q).linearKoszulD b e k) (x (e+1) k) (y (e+1) k)
  map_smul' a x := by
    funext e k
    cases k
    · exact (smul_zero a).symm
    · rename_i k
      exact map_smul ((C.D q).linearKoszulD b e k) a (x (e+1) k)

@[simp] theorem arrayH_zero (b : J → ι → F) (q : ℤ) (x : C.Array (J := J) q) (e : ℕ) :
    C.arrayH b q x e 0 = 0 := rfl

@[simp] theorem arrayH_succ (b : J → ι → F) (q : ℤ) (x : C.Array (J := J) q) (e k : ℕ) :
    C.arrayH b q x e (k+1) = (C.D q).linearKoszulD b e k (x (e+1) k) := rfl

/-- Vertical differential induced by the cochain morphism. -/
def arrayV (q : ℤ) : C.Array (J := J) (q-1) →ₗ[F] C.Array (J := J) q where
  toFun x e k := (C.d q).mapLinearKoszulGroup e k (x e k)
  map_add' x y := by funext e k; exact map_add ((C.d q).mapLinearKoszulGroup (J := J) e k) (x e k) (y e k)
  map_smul' a x := by funext e k; exact map_smul ((C.d q).mapLinearKoszulGroup (J := J) e k) a (x e k)

omit [DecidableEq ι] [Fintype ι] [Fintype J] [DecidableEq J] in
@[simp] theorem arrayV_apply (q : ℤ) (x : C.Array (J := J) (q-1)) (e k : ℕ) :
    C.arrayV q x e k = (C.d q).mapLinearKoszulGroup e k (x e k) := rfl

theorem arrayH_sq [CharP F 2] (b : J → ι → F) (q : ℤ) (x : C.Array (J := J) q) :
    C.arrayH b q (C.arrayH b q x) = 0 := by
  funext e k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rw [arrayH_succ,arrayH_zero,map_zero]; rfl
    | succ k =>
      rw [arrayH_succ,arrayH_succ]
      exact (C.D q).linearKoszulD_sq b e k (x (e+2) k)

omit [DecidableEq ι] [Fintype ι] [Fintype J] [DecidableEq J] in
theorem arrayV_sq (q : ℤ) (x : C.Array (J := J) (q-1-1)) :
    C.arrayV q (C.arrayV (q-1) x) = 0 := by
  funext e k
  rw [arrayV_apply,arrayV_apply,← LinearMap.comp_apply,
    ← RestrictionDiagram.Hom.mapLinearKoszulGroup_comp,C.dsq,
    RestrictionDiagram.Hom.mapLinearKoszulGroup_zero,LinearMap.zero_apply]
  rfl

theorem arrayVH_commute (b : J → ι → F) (q : ℤ) (x : C.Array (J := J) (q-1)) :
    C.arrayV q (C.arrayH b (q-1) x) = C.arrayH b q (C.arrayV q x) := by
  funext e k
  cases k with
  | zero => rw [arrayV_apply,arrayH_zero,arrayH_zero,map_zero]
  | succ k =>
    rw [arrayV_apply,arrayH_succ,arrayH_succ,arrayV_apply]
    exact (C.d q).mapLinearKoszulD b e k (x (e+1) k)

/-- The homogeneous piece in column p, containing precisely
exterior degree -p and polynomial degree N+p. -/
def FixedGroup (J : Type z) (N : ℕ) (p q : ℤ) :
    Submodule F (C.Array (J := J) q) where
  carrier := {x | ∀ e k : ℕ, ¬ (p = -(e : ℤ) ∧ e+k=N) → x e k = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy e k h
    change x e k + y e k = 0
    rw [hx e k h,hy e k h,zero_add]
  smul_mem' := by
    intro a x hx e k h
    change a • x e k = 0
    rw [hx e k h,smul_zero]

omit [DecidableEq ι] [Fintype ι] [Fintype J] [DecidableEq J] in
theorem arrayV_fixed (N : ℕ) (p q : ℤ) {x : C.Array (J := J) (q-1)}
    (hx : x ∈ C.FixedGroup J N p (q-1)) : C.arrayV q x ∈ C.FixedGroup J N p q := by
  intro e k h
  rw [arrayV_apply,hx e k h,map_zero]

theorem arrayH_fixed (b : J → ι → F) (N : ℕ) (p q : ℤ) {x : C.Array (J := J) q}
    (hx : x ∈ C.FixedGroup J N (p-1) q) : C.arrayH b q x ∈ C.FixedGroup J N p q := by
  intro e k h
  cases k with
  | zero => rfl
  | succ k =>
    rw [arrayH_succ,hx (e+1) k (by
      intro hh
      apply h
      obtain ⟨h₁,h₂⟩ := hh
      constructor <;> omega),map_zero]

/-- The cochain Koszul bicomplex in one fixed total degree. -/
def linearKoszulBicomplex [CharP F 2] (b : J → ι → F) (N : ℕ) : ShatterDoubleComplex F where
  V p q := ModuleCat.of F (C.FixedGroup J N p q)
  vertical p q := (C.arrayV q).restrict (fun _ hx => C.arrayV_fixed N p q hx)
  horizontal p q := (C.arrayH b q).restrict (fun _ hx => C.arrayH_fixed b N p q hx)
  vertical_sq p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact C.arrayV_sq q x.1
  horizontal_sq p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact C.arrayH_sq b q x.1
  commute p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact C.arrayVH_commute b q x.1

/-- Fixed total degree N has no columns outside [-N,0]. -/
theorem linearKoszulBicomplex_zero_columns [CharP F 2] (b : J → ι → F) (N : ℕ) (p q : ℤ)
    (hp : p < -(N : ℤ) ∨ 0 < p) : Subsingleton ((C.linearKoszulBicomplex b N).V p q) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  funext e k
  have h : ¬ (p = -(e : ℤ) ∧ e+k=N) := by
    intro hh
    rcases hp with hp|hp <;> omega
  exact (x.2 e k h).trans (y.2 e k h).symm

/-- The fixed-degree Koszul total has a finite column filtration. -/
theorem linearKoszulBicomplex_filtration_finite [CharP F 2] (b : J → ι → F) (N : ℕ) :
    (C.linearKoszulBicomplex b N).filtration.IsFiniteBetween (-(N : ℤ)) 0 :=
  (C.linearKoszulBicomplex b N).filtration_finite _ _ (C.linearKoszulBicomplex_zero_columns b N)

/-- Evaluation identifies a fixed-degree group with its homogeneous
Koszul coefficient term. -/
def fixedGroupEquiv (N e k : ℕ) (hN : e+k=N) (q : ℤ) :
    C.FixedGroup J N (-(e : ℤ)) q ≃ₗ[F] (C.D q).LinearKoszulGroup J e k where
  toFun x := x.1 e k
  invFun y := ⟨fun e' k' => if he : e'=e then if hk : k'=k then
      (by subst e'; subst k'; exact y) else 0 else 0,by
    intro e' k' h
    by_cases he : e'=e
    · subst e'
      by_cases hk : k'=k
      · subst k'
        exact (h ⟨rfl,hN⟩).elim
      · simp [hk]
    · simp [he]⟩
  left_inv x := by
    apply Subtype.ext
    funext e' k'
    by_cases he : e'=e
    · subst e'
      by_cases hk : k'=k
      · subst k'
        simp
      · have hx := x.2 e k' (by intro h; exact hk (by omega))
        simp [hk,hx]
    · have hx := x.2 e' k' (by intro h; exact he (by omega))
      simp [he,hx]
  right_inv y := by simp
  map_add' x y := rfl
  map_smul' a x := rfl

end ShatterRestrictionCochains

end TopComb.AlgebraicHelly
