module

public import SymRestr.Forms
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Products of forms

* `SymRestr.mul_mem_formSpace`: the product of forms of degrees `d` and `e` is a form of degree
  `d + e`;
* `SymRestr.functional_mem_formSpace`: linear functionals are forms of degree `1`;
* `SymRestr.roundForm V r`: the form `y ↦ |y|²ʳ`.
-/

@[expose] public section

noncomputable section

open Set Topology Module

namespace SymRestr

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d e : ℕ}

theorem update_castAdd {α : Type*} (v : Fin (d + e) → α) (i : Fin d) (x : α) :
    (fun j => Function.update v (Fin.castAdd e i) x (Fin.castAdd e j)) =
      Function.update (fun j => v (Fin.castAdd e j)) i x := by
  funext j
  simp [Function.update_apply]

theorem update_natAdd {α : Type*} (v : Fin (d + e) → α) (i : Fin e) (x : α) :
    (fun j => Function.update v (Fin.natAdd d i) x (Fin.natAdd d j)) =
      Function.update (fun j => v (Fin.natAdd d j)) i x := by
  funext j
  simp [Function.update_apply]

theorem update_castAdd_natAdd {α : Type*} (v : Fin (d + e) → α) (i : Fin d) (x : α) :
    (fun j => Function.update v (Fin.castAdd e i) x (Fin.natAdd d j)) =
      fun j => v (Fin.natAdd d j) := by
  funext j
  exact Function.update_of_ne (by rw [Ne, Fin.ext_iff]; simp; omega) _ _

theorem update_natAdd_castAdd {α : Type*} (v : Fin (d + e) → α) (i : Fin e) (x : α) :
    (fun j => Function.update v (Fin.natAdd d i) x (Fin.castAdd e j)) =
      fun j => v (Fin.castAdd e j) := by
  funext j
  exact Function.update_of_ne (by rw [Ne, Fin.ext_iff]; simp; omega) _ _

/-- The multilinear form `(v, w) ↦ M(v) N(w)`. -/
def mulMultilinear (M : ContinuousMultilinearMap ℝ (fun _ : Fin d => V) ℝ)
    (N : ContinuousMultilinearMap ℝ (fun _ : Fin e => V) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (d + e) => V) ℝ where
  toFun v := M (fun i => v (Fin.castAdd e i)) * N (fun i => v (Fin.natAdd d i))
  map_update_add' {h} v i x y := by
    rw [Subsingleton.elim h (instDecidableEqFin _)]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [update_castAdd, update_castAdd, update_castAdd, update_castAdd_natAdd,
        update_castAdd_natAdd, update_castAdd_natAdd, M.map_update_add, add_mul]
    · rw [update_natAdd, update_natAdd, update_natAdd, update_natAdd_castAdd,
        update_natAdd_castAdd, update_natAdd_castAdd, N.map_update_add, mul_add]
  map_update_smul' {h} v i c x := by
    rw [Subsingleton.elim h (instDecidableEqFin _)]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [update_castAdd, update_castAdd, update_castAdd_natAdd, update_castAdd_natAdd,
        M.map_update_smul, smul_mul_assoc]
      rfl
    · rw [update_natAdd, update_natAdd, update_natAdd_castAdd, update_natAdd_castAdd,
        N.map_update_smul, mul_smul_comm]
      rfl
  cont := (M.cont.comp (continuous_pi fun _ => continuous_apply _)).mul
    (N.cont.comp (continuous_pi fun _ => continuous_apply _))

/-- The product of forms of degrees `d` and `e` is a form of degree `d + e`. -/
theorem mul_mem_formSpace {f g : C(V, ℝ)} (hf : f ∈ formSpace V d) (hg : g ∈ formSpace V e) :
    f * g ∈ formSpace V (d + e) := by
  obtain ⟨M, hM⟩ := mem_formSpace_iff.1 hf
  obtain ⟨N, hN⟩ := mem_formSpace_iff.1 hg
  exact mem_formSpace_iff.2 ⟨mulMultilinear M N, fun y => congrArg₂ _ (hM y) (hN y)⟩

/-- Constants are forms of degree `0`. -/
theorem const_mem_formSpace (c : ℝ) : ContinuousMap.const V c ∈ formSpace V 0 :=
  mem_formSpace_iff.2 ⟨.constOfIsEmpty ℝ _ c, fun _ => rfl⟩

theorem one_mem_formSpace : (1 : C(V, ℝ)) ∈ formSpace V 0 := const_mem_formSpace 1

/-- Linear functionals are forms of degree `1`. -/
theorem functional_mem_formSpace (ℓ : V →L[ℝ] ℝ) : (ℓ : C(V, ℝ)) ∈ formSpace V 1 :=
  mem_formSpace_iff.2 ⟨ContinuousMultilinearMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) ℓ, fun _ => rfl⟩

theorem pow_mem_formSpace {f : C(V, ℝ)} (hf : f ∈ formSpace V d) (r : ℕ) :
    f ^ r ∈ formSpace V (d * r) := by
  induction r with
  | zero => exact one_mem_formSpace
  | succ r ih => exact pow_succ f r ▸ mul_mem_formSpace ih hf

variable [FiniteDimensional ℝ V]

theorem normSq_mem_formSpace :
    (⟨fun y => ‖y‖ ^ 2, continuous_norm.pow 2⟩ : C(V, ℝ)) ∈ formSpace V 2 := by
  let b := stdOrthonormalBasis ℝ V
  have h : (⟨fun y => ‖y‖ ^ 2, continuous_norm.pow 2⟩ : C(V, ℝ)) =
      ∑ i, (innerSL ℝ (b i) : C(V, ℝ)) * (innerSL ℝ (b i) : C(V, ℝ)) := by
    ext y
    rw [ContinuousMap.sum_apply]
    refine (b.sum_sq_norm_inner_right y).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, sq]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun i _ =>
    mul_mem_formSpace (functional_mem_formSpace _) (functional_mem_formSpace _)

/-- The form `y ↦ |y|²ʳ`. -/
def roundForm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (r : ℕ) : Form V (2 * r) :=
  ⟨⟨fun y => ‖y‖ ^ 2, continuous_norm.pow 2⟩ ^ r, pow_mem_formSpace normSq_mem_formSpace r⟩

theorem roundForm_apply (r : ℕ) (y : V) : roundForm V r y = ‖y‖ ^ (2 * r) :=
  (pow_mul _ _ _).symm

end SymRestr
