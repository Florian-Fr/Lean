module

public import TopComb.AlgebraicHelly.ShatterLinearBicomplexNatural

/-! # Degree-one multiplication on the fixed-degree Koszul totals -/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul
open Finset

universe u v w z

namespace TopComb.Leray.ShatterKoszul.RestrictionDiagram

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {F : Type v} [Field F]
    (V : RestrictionDiagram.{u,v,w} ι F) {J : Type z} [DecidableEq J] [Fintype J]

/-- Degree-one multiplication leaves all exterior slots unchanged. -/
def groupMul (c : ι → F) (e k : ℕ) : V.LinearKoszulGroup J e k →ₗ[F] V.LinearKoszulGroup J e (k+1) where
  toFun x := ⟨fun I => V.linearMul c k (x.1 I), fun I hI => by
    change V.linearMul c k (x.1 I) = 0
    rw [x.2 I hI,map_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    funext I
    exact map_add (V.linearMul c k) (x.1 I) (y.1 I)
  map_smul' a x := by
    apply Subtype.ext
    funext I
    exact map_smul (V.linearMul c k) a (x.1 I)

omit [DecidableEq J] [Fintype J] in
@[simp] theorem groupMul_apply (c : ι → F) (e k : ℕ) (x : V.LinearKoszulGroup J e k) (I : Finset J) :
    (V.groupMul c e k x).1 I = V.linearMul c k (x.1 I) := rfl

omit [DecidableEq J] [Fintype J] in
theorem groupMul_commute (c c' : ι → F) (e k : ℕ) (x : V.LinearKoszulGroup J e k) :
    V.groupMul c e (k+1) (V.groupMul c' e k x) = V.groupMul c' e (k+1) (V.groupMul c e k x) := by
  apply Subtype.ext
  funext I
  exact V.linearMul_commute c c' k _

theorem groupMul_linearKoszulD (b : J → ι → F) (c : ι → F) (e k : ℕ)
    (x : V.LinearKoszulGroup J (e+1) k) :
    V.groupMul c e (k+1) (V.linearKoszulD b e k x) =
      V.linearKoszulD b e (k+1) (V.groupMul c (e+1) k x) := by
  apply Subtype.ext
  funext I
  change V.linearMul c (k+1) (V.linearKoszulBoundary b k x.1 I) =
    V.linearKoszulBoundary b (k+1) (V.groupMul c (e+1) k x).1 I
  simp only [linearKoszulBoundary_apply,map_sum,groupMul_apply]
  exact Finset.sum_congr rfl fun i _ => V.linearMul_commute c (b i) k _

variable {V} {W : RestrictionDiagram.{u,v,w} ι F}

omit [DecidableEq J] [Fintype J] in
theorem Hom.mapLinearKoszulGroup_groupMul (f : Hom V W) (c : ι → F) (e k : ℕ)
    (x : V.LinearKoszulGroup J e k) :
    f.mapLinearKoszulGroup e (k+1) (V.groupMul c e k x) =
      W.groupMul c e k (f.mapLinearKoszulGroup e k x) := by
  apply Subtype.ext
  funext I
  exact f.mapDegree_linearMul c k (x.1 I)

end TopComb.Leray.ShatterKoszul.RestrictionDiagram

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {F : Type v} [Field F]
    (C : ShatterRestrictionCochains.{u,v,w} ι F) {J : Type z} [DecidableEq J] [Fintype J]

/-- Degree one linear-form multiplication on all array coordinates. -/
def arrayMul (c : ι → F) (q : ℤ) : C.Array (J := J) q →ₗ[F] C.Array (J := J) q where
  toFun x e k := match k with
    | 0 => 0
    | k+1 => (C.D q).groupMul c e k (x e k)
  map_add' x y := by
    funext e k
    cases k with
    | zero => exact (zero_add 0).symm
    | succ k => exact map_add _ _ _
  map_smul' a x := by
    funext e k
    cases k with
    | zero => exact (smul_zero a).symm
    | succ k => exact map_smul ((C.D q).groupMul c e k) a (x e k)

omit [DecidableEq J] [Fintype J] in
@[simp] theorem arrayMul_zero (c : ι → F) (q : ℤ) (x : C.Array (J := J) q) (e : ℕ) :
    C.arrayMul c q x e 0 = 0 := rfl

omit [DecidableEq J] [Fintype J] in
@[simp] theorem arrayMul_succ (c : ι → F) (q : ℤ) (x : C.Array (J := J) q) (e k : ℕ) :
    C.arrayMul c q x e (k+1) = (C.D q).groupMul c e k (x e k) := rfl

omit [DecidableEq J] [Fintype J] in
theorem arrayMul_fixed (c : ι → F) (N : ℕ) (p q : ℤ) {x : C.Array (J := J) q}
    (hx : x ∈ C.FixedGroup J N p q) : C.arrayMul c q x ∈ C.FixedGroup J (N+1) p q := by
  intro e k hk
  cases k with
  | zero => rfl
  | succ k =>
    rw [arrayMul_succ,hx _ _ (by intro h; apply hk; obtain ⟨h₁,h₂⟩ := h; exact ⟨h₁,by omega⟩),map_zero]

omit [DecidableEq J] [Fintype J] in
theorem arrayMul_v (c : ι → F) (q : ℤ) (x : C.Array (J := J) (q-1)) :
    C.arrayMul c q (C.arrayV q x) = C.arrayV q (C.arrayMul c (q-1) x) := by
  funext e k
  cases k with
  | zero => rw [arrayMul_zero,arrayV_apply,arrayMul_zero,map_zero]
  | succ k =>
    rw [arrayMul_succ,arrayV_apply,arrayV_apply,arrayMul_succ]
    exact ((C.d q).mapLinearKoszulGroup_groupMul c e k (x e k)).symm

theorem arrayMul_h (b : J → ι → F) (c : ι → F) (q : ℤ) (x : C.Array (J := J) q) :
    C.arrayMul c q (C.arrayH b q x) = C.arrayH b q (C.arrayMul c q x) := by
  funext e k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rw [arrayMul_succ,arrayH_zero,map_zero,arrayH_succ,arrayMul_zero,map_zero]
    | succ k =>
      rw [arrayMul_succ,arrayH_succ,arrayH_succ,arrayMul_succ]
      exact (C.D q).groupMul_linearKoszulD b c e k (x (e+1) k)

omit [DecidableEq J] [Fintype J] in
theorem arrayMul_commute (c c' : ι → F) (q : ℤ) (x : C.Array (J := J) q) :
    C.arrayMul c q (C.arrayMul c' q x) = C.arrayMul c' q (C.arrayMul c q x) := by
  funext e k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [arrayMul_succ]
      exact (C.D q).groupMul_commute c c' e k (x e k)

variable [CharP F 2]

/-- Multiplication by a degree-one form is a morphism of the two
fixed-degree Koszul bicomplexes. -/
def linearKoszulMul (b : J → ι → F) (c : ι → F) (N : ℕ) :
    ShatterDoubleComplex.Hom (C.linearKoszulBicomplex b N) (C.linearKoszulBicomplex b (N+1)) where
  app p q := (C.arrayMul c q).restrict fun _ hx => C.arrayMul_fixed c N p q hx
  comm_v p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact C.arrayMul_v c q x.1
  comm_h p q := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact C.arrayMul_h b c q x.1

/-- The degree-one maps on fixed-degree total complexes commute. -/
theorem linearKoszulMul_totalMap_commute (b : J → ι → F) (c c' : ι → F) (N : ℕ) :
    (C.linearKoszulMul b c' N).totalMap ≫ (C.linearKoszulMul b c (N+1)).totalMap =
      (C.linearKoszulMul b c N).totalMap ≫ (C.linearKoszulMul b c' (N+1)).totalMap := by
  ext q : 2
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext p s
  apply Subtype.ext
  exact C.arrayMul_commute c c' s (x.1 p s).1

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
