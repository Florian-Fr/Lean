module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.CharP.Basic

/-! # A total cochain complex with its column filtration

A pair of commuting differentials in characteristic two defines an
ordinary cochain complex by summing them on each diagonal. Projection and the single-column complexes are explicit linear maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory Module HomologicalComplex

universe u v

namespace TopComb.AlgebraicHelly

/-- An ordinary cochain bicomplex in characteristic two. The two
differentials increase the respective integer indices. -/
structure ShatterDoubleComplex (F : Type u) [Field F] where
  /-- The space in bidegree `(p, q)`. -/
  V : ℤ → ℤ → ModuleCat.{v} F
  /-- The vertical differential into bidegree `(p, q)`. -/
  vertical : ∀ p q : ℤ, V p (q-1) →ₗ[F] V p q
  /-- The horizontal differential into bidegree `(p, q)`. -/
  horizontal : ∀ p q : ℤ, V (p-1) q →ₗ[F] V p q
  vertical_sq : ∀ p q, (vertical p q).comp (vertical p (q-1)) = 0
  horizontal_sq : ∀ p q, (horizontal p q).comp (horizontal (p-1) q) = 0
  commute : ∀ p q, (vertical p q).comp (horizontal p (q-1)) =
    (horizontal p q).comp (vertical (p-1) q)

namespace ShatterDoubleComplex

variable {F : Type u} [Field F] (B : ShatterDoubleComplex.{u,v} F)

/-- Unrestricted array; each total degree will be its diagonal submodule. -/
abbrev Array := ∀ p q : ℤ, B.V p q

/-- The vertical differential on arrays. -/
def v : B.Array →ₗ[F] B.Array where
  toFun x p q := B.vertical p q (x p (q-1))
  map_add' x y := by funext p q; exact map_add _ _ _
  map_smul' a x := by funext p q; exact map_smul _ _ _

/-- The horizontal differential on arrays. -/
def h : B.Array →ₗ[F] B.Array where
  toFun x p q := B.horizontal p q (x (p-1) q)
  map_add' x y := by funext p q; exact map_add _ _ _
  map_smul' a x := by funext p q; exact map_smul _ _ _

@[simp] theorem v_apply (x : B.Array) (p q : ℤ) : B.v x p q = B.vertical p q (x p (q-1)) := rfl
@[simp] theorem h_apply (x : B.Array) (p q : ℤ) : B.h x p q = B.horizontal p q (x (p-1) q) := rfl

/-- The total differential. -/
def D : B.Array →ₗ[F] B.Array := B.v+B.h

theorem D_apply (x : B.Array) (p q : ℤ) : B.D x p q = B.v x p q + B.h x p q := rfl

theorem D_sq [CharP F 2] (x : B.Array) : B.D (B.D x) = 0 := by
  funext p q
  simp only [D_apply,v_apply,h_apply,map_add]
  have hv := LinearMap.congr_fun (B.vertical_sq p q) (x p (q-1-1))
  have hh := LinearMap.congr_fun (B.horizontal_sq p q) (x (p-1-1) q)
  have hc := LinearMap.congr_fun (B.commute p q) (x (p-1) (q-1))
  simp only [LinearMap.comp_apply,LinearMap.zero_apply] at hv hh hc
  rw [hv,hh,hc,zero_add,add_zero,← two_smul F]
  exact (show _ = 0 from by rw [show (2 : F) = 0 from CharP.cast_eq_zero F 2,zero_smul])

/-- The diagonal p+q=n of the bicomplex. -/
def Diag (n : ℤ) : Submodule F B.Array where
  carrier := {x | ∀ p q, p+q ≠ n → x p q = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy p q hn
    change x p q + y p q = 0
    rw [hx p q hn,hy p q hn,zero_add]
  smul_mem' := by
    intro a x hx p q hn
    change a • x p q = 0
    rw [hx p q hn,smul_zero]

theorem v_diag {n : ℤ} {x : B.Array} (hx : x ∈ B.Diag n) : B.v x ∈ B.Diag (n+1) := by
  intro p q hn
  rw [v_apply,hx p (q-1) (by omega),map_zero]

theorem h_diag {n : ℤ} {x : B.Array} (hx : x ∈ B.Diag n) : B.h x ∈ B.Diag (n+1) := by
  intro p q hn
  rw [h_apply,hx (p-1) q (by omega),map_zero]

theorem D_diag {n m : ℤ} (hn : n+1=m) {x : B.Array} (hx : x ∈ B.Diag n) :
    B.D x ∈ B.Diag m := by
  subst m
  exact (B.Diag _).add_mem (B.v_diag hx) (B.h_diag hx)

/-- The total cochain complex, with the sum of the two differentials. -/
def total [CharP F 2] : CochainComplex (ModuleCat.{v} F) ℤ where
  X n := ModuleCat.of F (B.Diag n)
  d n m := if hn : n+1=m then ModuleCat.ofHom (B.D.restrict (fun _ hx => B.D_diag hn hx)) else 0
  shape n m hn := by
    have h : ¬ n+1=m := hn
    simp [h]
  d_comp_d' n m k hn hm := by
    have hn' : n+1=m := hn
    have hm' : m+1=k := hm
    simp only [dite_eq_left hn',dite_eq_left hm']
    apply ModuleCat.hom_ext
    ext x : 1
    apply Subtype.ext
    exact B.D_sq x.1

theorem total_d_apply [CharP F 2] {n m : ℤ} (hn : n+1=m) (x : B.Diag n) :
    (B.total.d n m x).1 = B.D x.1 := by
  change ((if h : n+1=m then ModuleCat.ofHom (B.D.restrict
    (fun _ hx => B.D_diag h hx)) else 0) x).1 = _
  rw [dite_eq_left hn]
  rfl

/-- The diagonal supported in a single column. -/
def ColumnDiag (p n : ℤ) : Submodule F B.Array where
  carrier := {x | x ∈ B.Diag n ∧ ∀ a q, a ≠ p → x a q = 0}
  zero_mem' := ⟨(B.Diag n).zero_mem,fun _ _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨(B.Diag n).add_mem hx.1 hy.1,?_⟩
    intro a q ha
    change x a q + y a q = 0
    rw [hx.2 a q ha,hy.2 a q ha,zero_add]
  smul_mem' := by
    intro k x hx
    refine ⟨(B.Diag n).smul_mem k hx.1,?_⟩
    intro a q ha
    change k • x a q = 0
    rw [hx.2 a q ha,smul_zero]

theorem v_column {p n m : ℤ} (hn : n+1=m) {x : B.Array} (hx : x ∈ B.ColumnDiag p n) :
    B.v x ∈ B.ColumnDiag p m := by
  subst m
  refine ⟨B.v_diag hx.1,fun a q ha => ?_⟩
  rw [v_apply,hx.2 a _ ha,map_zero]

/-- The column complex with total-degree indexing. -/
def column (p : ℤ) : CochainComplex (ModuleCat.{v} F) ℤ where
  X n := ModuleCat.of F (B.ColumnDiag p n)
  d n m := if hn : n+1=m then ModuleCat.ofHom (B.v.restrict (fun _ hx => B.v_column hn hx)) else 0
  shape n m hn := by
    have h : ¬ n+1=m := hn
    simp [h]
  d_comp_d' n m k hn hm := by
    have hn' : n+1=m := hn
    have hm' : m+1=k := hm
    simp only [dite_eq_left hn',dite_eq_left hm']
    apply ModuleCat.hom_ext
    ext x : 1
    apply Subtype.ext
    funext a q
    exact LinearMap.congr_fun (B.vertical_sq a q) (x.1 a (q-1-1))

theorem column_d_apply (p : ℤ) {n m : ℤ} (hn : n+1=m) (x : B.ColumnDiag p n) :
    ((B.column p).d n m x).1 = B.v x.1 := by
  change ((if h : n+1=m then ModuleCat.ofHom (B.v.restrict
    (fun _ hx => B.v_column h hx)) else 0) x).1 = _
  rw [dite_eq_left hn]
  rfl

/-- Projection to a column of a total array. -/
def project (p : ℤ) : B.Array →ₗ[F] B.Array where
  toFun x a q := if a=p then x a q else 0
  map_add' x y := by funext a q; by_cases ha : a=p <;> simp [ha]
  map_smul' k x := by funext a q; by_cases ha : a=p <;> simp [ha]

theorem project_apply (p : ℤ) (x : B.Array) (a q : ℤ) :
    B.project p x a q = if a=p then x a q else 0 := rfl

theorem project_diag (p : ℤ) {n : ℤ} {x : B.Array} (hx : x ∈ B.Diag n) :
    B.project p x ∈ B.ColumnDiag p n := by
  constructor
  · intro a q ha
    rw [project_apply,hx a q ha,ite_self]
  · intro a q ha
    simp [project_apply,ha]

/-- Projection commutes with the vertical differential. -/
theorem project_v (p : ℤ) (x : B.Array) : B.project p (B.v x) = B.v (B.project p x) := by
  funext a q
  simp only [project_apply,v_apply]
  by_cases ha : a=p <;> simp [ha]


/-- Horizontal differentiation shifts a pure column by one. -/
theorem h_column {p n m : ℤ} (hn : n+1=m) {x : B.Array} (hx : x ∈ B.ColumnDiag p n) :
    B.h x ∈ B.ColumnDiag (p+1) m := by
  subst m
  refine ⟨B.h_diag hx.1,fun a q ha => ?_⟩
  rw [h_apply,hx.2 (a-1) q (by omega),map_zero]

theorem vh_commute (x : B.Array) : B.v (B.h x) = B.h (B.v x) := by
  funext p q
  exact LinearMap.congr_fun (B.commute p q) (x (p-1) (q-1))

/-- Projection of a pure column to itself is the identity. -/
theorem project_column_eq (p n : ℤ) (x : B.ColumnDiag p n) : B.project p x.1 = x.1 := by
  funext a q
  by_cases ha : a=p
  · rw [project_apply,ite_eq_left ha]
  · rw [project_apply,ite_eq_right ha,x.2.2 a q ha]

end ShatterDoubleComplex

end TopComb.AlgebraicHelly
