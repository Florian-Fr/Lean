module

public import TopComb.EquivariantDiagonal.ManifoldCochains
public import TopComb.Index.InvolutionDegree.SphereTransfer

/-!
# Values of cochains modulo two on singular chains

The value `TopComb.EquivariantDiagonal.ev φ c` of a cochain `φ` with values in `ℤ/2` on a singular
chain `c` satisfies Stokes' formula (`ev_bd`) and is natural (`ev_push`). A cochain that vanishes on
the simplices in `A` vanishes on the chains in `A` (`ev_eq_zero`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TauCeti Simplicial Opposite TopComb TopComb.InvolutionDegree
open Metric Module AlgebraicTopology

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-! ### Values of cochains on chains -/

/-- The coefficient module. -/
local notation "kk" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- The value of a cochain on a singular chain. -/
def ev (φ : Cochain X n) : Chain X n →ₗ[ZMod 2] ZMod 2 :=
  ((cochainValuesEquiv (ZMod 2) kk (TopCat.toSSet.obj (TopCat.of X)) n).symm φ).hom

/-- A chain as a homomorphism on the coefficients. -/
def chainHom (c : Chain X n) :
    kk ⟶ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex kk).X n :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ c)

theorem chainEval_chainHom (φ : Cochain X n) (c : Chain X n) :
    chainEval φ (chainHom c) = ev φ c :=
  congrArg (ev φ) (one_smul (ZMod 2) c)

theorem ev_bd (φ : Cochain X n) (c : Chain X (n + 1)) : ev φ (bd X n c) = ev (cobd n φ) c := by
  refine Eq.trans ?_ ((chainEval_d φ (chainHom c)).trans (chainEval_chainHom _ c))
  exact (congrArg (fun x => ev φ (bd X n x)) (one_smul (ZMod 2) c)).symm

theorem ev_push (f : C(X, Y)) (φ : Cochain Y n) (c : Chain X n) :
    ev φ (push f n c) = ev (pull f φ) c := by
  refine Eq.trans ?_ ((chainEval_map (TopCat.toSSet.map (TopCat.ofHom f)) φ (chainHom c)).trans
    (chainEval_chainHom _ c))
  exact (congrArg (fun x => ev φ (push f n x)) (one_smul (ZMod 2) c)).symm

theorem ev_add (φ ψ : Cochain X n) (c : Chain X n) : ev (φ + ψ) c = ev φ c + ev ψ c := by
  rw [← chainEval_chainHom, chainEval_fun_add, chainEval_chainHom, chainEval_chainHom]

theorem ev_zero (c : Chain X n) : ev (0 : Cochain X n) c = 0 := by
  rw [← chainEval_chainHom]
  exact chainEval_eq_zero (fun _ => rfl) _

/-- A singular simplex as a chain. -/
def simplexChain (σ : Simp X n) : Chain X n :=
  ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := kk) σ).hom (1 : ZMod 2)

theorem ev_simplexChain (φ : Cochain X n) (σ : Simp X n) : ev φ (simplexChain σ) = φ σ :=
  chainEval_ι φ σ

/-- A cochain that vanishes on the simplices in `A` vanishes on the chains in `A`. -/
theorem ev_eq_zero {A : Set X} {φ : Cochain X n} (hφ : Van A φ) {c : Chain X n}
    (hc : c ∈ InvolutionDegree.supp A n) : ev φ c = 0 := by
  obtain ⟨c', rfl⟩ := mem_supp_iff_exists.1 hc
  rw [ev_push, show pull (incl A) φ = 0 from funext fun σ => van_iff.1 hφ _ ?_, ev_zero]
  rw [Simp.map_push]
  rintro _ ⟨x, rfl⟩
  exact (σ.map x).2

/-- The value on `(1 + t) c`. -/
theorem ev_sig (t : C(X, X)) (φ : Cochain X n) (c : Chain X n) :
    ev φ (sig t n c) = ev (φ + pull t φ) c := by
  rw [sig_apply, map_add, ev_push, ev_add]

/-! ### Points -/

/-- The singular simplex of degree zero at a point. -/
def pt (x : X) : Simp X 0 := TopCat.toSSetObj₀Equiv.symm x

theorem push_pt (f : C(X, Y)) (x : X) : Simp.push f (pt x) = pt (f x) := by
  apply ((TopCat.of Y).toSSetObjEquiv _).injective
  change (Simp.push _ _).map = (pt (f x)).map
  rw [Simp.map_push]
  rfl

theorem push_simplexChain (f : C(X, Y)) (σ : Simp X n) :
    push f n (simplexChain σ) = simplexChain (Simp.push f σ) :=
  ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X))
    (TopCat.toSSet.obj (TopCat.of Y)) (TopCat.toSSet.map (TopCat.ofHom f)) kk σ) (1 : ZMod 2)

theorem bd_sig (t : C(X, X)) (c : Chain X (n + 1)) :
    bd X n (sig t (n + 1) c) = sig t n (bd X n c) := by
  rw [sig_apply, sig_apply, map_add, bd_push]

theorem sig_sig {t : C(X, X)} (ht : ∀ x, t (t x) = x) (c : Chain X n) :
    sig t n (sig t n c) = 0 := (smith t ht).s_s n c

/-- The sum of the coefficients of a chain of degree zero. -/
abbrev augm : Chain X 0 →ₗ[ZMod 2] ZMod 2 := ev fun _ => 1

theorem augm_bd (c : Chain X 1) : augm (bd X 0 c) = 0 := by
  rw [augm, ev_bd, show cobd 0 (fun _ : Simp X 0 => (1 : ZMod 2)) = 0 from ?_, ev_zero]
  funext σ
  rw [simplexCobd_apply, Fin.sum_univ_two]
  rfl

theorem augm_sig (t : C(X, X)) (c : Chain X 0) : augm (sig t 0 c) = 0 := by
  rw [augm, ev_sig]
  exact (congrArg (fun φ => ev φ c) (cochain_add_self _)).trans (ev_zero c)

end TopComb.EquivariantDiagonal
