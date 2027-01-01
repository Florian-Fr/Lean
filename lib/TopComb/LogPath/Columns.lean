module

public import TopComb.LogPath.Labels
public import Mathlib.LinearAlgebra.Finsupp.SumProd

/-! # The columns of every path resolution of the star -/

@[expose] public section

noncomputable section

open TopComb.PathResolution

namespace TopComb.LogPath.Star

variable {n : ℕ} (P : (star n).Selection)

/-- Combine generator and relation coordinates. -/
def coords (n : ℕ) :
    Vec (Label n) ≃ₗ[K] Vec (star n).shape.Gen × Vec (star n).shape.Rel :=
  Finsupp.sumFinsuppLEquivProdFinsupp K

@[simp] theorem coords_gen (g : (star n).shape.Gen) :
    coords n (unit (.inl g)) = (unit g,0) := by
  ext <;> simp [coords,unit,Finsupp.single_apply]

@[simp] theorem coords_rel (r : (star n).shape.Rel) :
    coords n (unit (.inr r)) = (0,unit r) := by
  ext <;> simp [coords,unit,Finsupp.single_apply]

/-- The differential, in the combined coordinates. -/
def matrix : Vec (Label n) →ₗ[K] Vec (Label n) :=
  (coords n).symm.toLinearMap.comp (P.differential.comp (coords n).toLinearMap)

theorem matrix_apply (x : Vec (Label n)) :
    coords n (matrix P x) = P.differential (coords n x) :=
  (coords n).apply_symm_apply _

/-- One of the two spoke generators. -/
def gen (i : Index n) (j : Fin 2) : (star n).shape.Gen := ⟨spoke i,j⟩
/-- The relation between the generators of a spoke. -/
def rel (i : Index n) : (star n).shape.Rel := ⟨spoke i,(0 : Fin 1)⟩

theorem left_forced (i : Index n) : P.index (gen i 0) none = 0 := by
  have h := (P.le (gen i 0) none (by simp [gen,star,facets,spoke])).1
  change gap n (P.index (gen i 0) none).val ≤ n+3+i.val at h
  ext
  simp [gap] at h
  split at h <;> simp_all; omega

theorem right_forced (i : Index n) :
    P.index (gen i 1) none = Fin.last (n+1) := by
  have h := (P.le (gen i 1) none (by simp [gen,star,facets,spoke])).2
  let j := P.index (gen i 1) none
  have hj : j.val < n+2 := j.isLt
  change gap n (n+1-j.val) ≤ 2*(n+2)-i.val at h
  ext
  change j.val = n+1
  unfold gap at h
  split at h <;> omega

theorem leaf_forced (i : Index n) (g : (star n).shape.Gen) :
    P.index g (leaf i) = 0 := Subsingleton.elim (α := Fin 1) _ _

@[simp] theorem matrix_hub (j : Index n) : matrix P (unit (hub j)) = 0 := by
  apply (coords n).injective
  have hs : (star n).faces none = ∅ := rfl
  rw [matrix_apply,hub,coords_gen,P.differential_apply,P.correction_unit,P.zeroth_unit]
  simp [hs]

@[simp] theorem matrix_outer (i : Index n) : matrix P (unit (outer i)) = 0 := by
  apply (coords n).injective
  have hs : (star n).faces (leaf i) = ∅ := rfl
  rw [matrix_apply,outer,coords_gen,P.differential_apply,P.correction_unit,P.zeroth_unit]
  simp [hs]

theorem matrix_gen (i : Index n) (j : Fin 2) :
    matrix P (unit (.inl (gen i j))) =
      unit (hub (n := n) (P.index (gen i j) none)) + unit (outer i) := by
  apply (coords n).injective
  rw [matrix_apply,coords_gen,P.differential_apply,P.correction_unit,P.zeroth_unit]
  have hs : (star n).faces (gen i j).1 = {none,leaf i} := rfl
  have hh : (star n).faces none = ∅ := rfl
  have hl : (star n).faces (leaf i) = ∅ := rfl
  have hne : none ≠ leaf i := by simp [leaf]
  simp [hs,hh,hl,leaf_forced,hne,hub,outer]

@[simp] theorem matrix_early (i : Index n) :
    matrix P (unit (early i)) = unit (hub 0) + unit (outer i) := by
  change matrix P (unit (.inl (gen i 0))) = _
  rw [matrix_gen,left_forced]
  rfl

@[simp] theorem matrix_late (i : Index n) :
    matrix P (unit (late i)) = unit (hub (Fin.last (n+1))) + unit (outer i) := by
  change matrix P (unit (.inl (gen i 1))) = _
  rw [matrix_gen,right_forced]

@[simp] theorem matrix_link (j : Fin (n+1)) :
    matrix P (unit (link j)) = unit (hub j.castSucc) + unit (hub j.succ) := by
  apply (coords n).injective
  rw [matrix_apply,link,coords_rel,P.differential_apply,P.first_unit]
  have hs : (star n).faces none = ∅ := rfl
  simp [hs,hub]
  rfl

theorem long_path (i : Index n) :
    P.first (unit (rel i)) =
      ∑ j : Fin (n+1), unit (I := (star n).shape.Rel) ⟨none,j⟩ := by
  rw [P.first_unit]
  have hs : (star n).faces (rel i).1 = {none,leaf i} := rfl
  have hl : (star n).shape.left (rel i) = gen i 0 := rfl
  have hr : (star n).shape.right (rel i) = gen i 1 := rfl
  have he : none ≠ leaf i := by simp [leaf]
  rw [hs,Finset.sum_pair he,hl,hr,left_forced,right_forced,leaf_forced,leaf_forced]
  have hz : (star n).shape.path (leaf i) 0 0 = 0 := by simp [Staircase.path,twice]
  erw [hz,add_zero,(star n).shape.path_eq_sum none (Fin.zero_le (Fin.last (n+1)))]
  have hall : (star n).shape.initial none (Fin.last (n+1)) \
      (star n).shape.initial none 0 = Finset.univ := by
    ext j
    simp
    exact ((star n).shape.mem_initial none (Fin.last (n+1)) j).mpr j.isLt
  erw [hall]
  rfl

theorem matrix_top (i : Index n) :
    matrix P (unit (top i)) =
      (unit (early i) + unit (late i)) + ∑ j : Fin (n+1), unit (link j) := by
  apply (coords n).injective
  change coords n (matrix P (unit (.inr (rel i)))) = _
  rw [matrix_apply,coords_rel,P.differential_apply,long_path]
  simp [link,early,late,Prod.mk_add_mk]
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum]
  rfl

end TopComb.LogPath.Star
