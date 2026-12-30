module

public import TopComb.Convex.NetworkDegree
public import TopComb.Convex.LocalHyperbolicity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The matrix of a mixed degree on a face
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.Network

variable {V E : Type*} {G : Network V E} {h : E → ℝ} {F : Finset E} {i j : E}

variable [Fintype E] {x y : E → ℝ} {L : List (E → ℝ)}

def unitVec (i j : E) : ℝ := if j = i then 1 else 0

def mat (G : Network V E) (h : E → ℝ) (F : Finset E) (L : List (E → ℝ)) (i j : E) : ℝ :=
  G.degree h (insert i F) (unitVec j :: L)

variable [Fintype V] (hb : G.Bounded) (hs : G.Simple h) (_hf : G.Valid h F)
    (hc : F.card + L.length + 3 = Fintype.card V)

include hb hs _hf hc

theorem mv_mat (hi : i ∈ G.link h F) (hx : ∀ j ∈ F, x j = 0) :
    mv (G.link h F) (G.mat h F L) x i = G.degree h (insert i F) (x::L) := by
  have hsiz := hs.size _hf (G.src i)
  obtain ⟨hne,hv⟩ := G.mem_link.mp hi
  have hcard : (insert i F).card + L.length + 2 = Fintype.card V := by
    rw [card_insert_of_notMem hne]; omega
  obtain ⟨v,hv',he'⟩ := hs.normal hne hv
  have step (y : E → ℝ) (hy : ∀ j ∈ F, y j = 0) :
      G.degree h (insert i F) (y :: L) = ∑ j ∈ G.link h (insert i F),
        (y j - y i * G.grad v j) * G.degree h (insert j (insert i F)) L := by
    let w := (-y i) • v
    have hw (j : E) : y j + G.grad w j = y j - y i * G.grad v j := by
      simp only [w,grad,Pi.smul_apply,smul_eq_mul]; ring
    have hz : ∀ j ∈ insert i F, y j + G.grad w j = 0 := by
      intro j hj
      rw [hw]
      rcases mem_insert.mp hj with rfl|hj
      · rw [he',mul_one,sub_self]
      · rw [hy j hj,hv' j hj,mul_zero,sub_zero]
    rw [degree_at hb hs hv hcard hz]
    simp_rw [hw]
  unfold mv mat
  rw [step x hx]
  have hm := sum_congr (s₁ := G.link h F) (s₂ := G.link h F) rfl
    (fun k hk => congrArg (fun a => a * x k)
      (step (unitVec k) (fun j hj => by
        simp [unitVec,show j ≠ k by rintro rfl; exact (G.mem_link.mp hk).1 hj])))
  rw [hm]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hj' := G.link_subset h F i hj
  simp only [sub_mul, sum_sub_distrib, unitVec, ite_mul, one_mul, zero_mul]
  simp [hi,hj']
  ring


theorem q_mat (hx : ∀ j ∈ F, x j = 0) (hy : ∀ j ∈ F, y j = 0) :
    q (G.link h F) (G.mat h F L) x y = G.degree h F (x::y::L) := by
  rw [degree_expand hb hs _hf (L := y::L) (by simp;omega) hx]
  exact sum_congr rfl fun i hi => congrArg (x i * ·) (mv_mat hb hs _hf hc hi hy)

theorem mat_comm (hi : i ∈ G.link h F) (hj : j ∈ G.link h F) :
    G.mat h F L i j = G.mat h F L j i := by
  have eq (k l : E) (hk : k ∈ G.link h F) :
      G.mat h F L k l = G.degree h F (unitVec k :: unitVec l :: L) := by
    rw [degree_expand hb hs _hf (L := unitVec l :: L) (by simp;omega)
      (x := unitVec k) (fun j hj => by
        simp [unitVec,show j ≠ k by rintro rfl; exact (G.mem_link.mp hk).1 hj])]
    simp [unitVec,mat,hk]
  rw [eq i j hi,eq j i hj,degree_swap hb hs _hf hc]

theorem mat_grad {p : V → ℝ} (hp : G.Free F p) (hi : i ∈ G.link h F) :
    mv (G.link h F) (G.mat h F L) (G.grad p) i = 0 := by
  rw [mv_mat hb hs _hf hc hi hp]
  obtain ⟨he,hv⟩ := G.mem_link.mp hi
  have ht : (insert i F).card + L.length + 2 = Fintype.card V := by
    rw [card_insert_of_notMem he];omega
  simpa [degree_expand hb hs hv ht (x := 0) (by simp)] using
    degree_translate hb hs hv ht 0 p

theorem mat_val (hi : i ∈ G.link h F) (hj : j ∈ G.link h F) (hne : i ≠ j) :
    G.mat h F L i j = if G.Valid h (insert i (insert j F)) then
      G.degree h (insert i (insert j F)) L else 0 := by
  have hsiz := hs.size _hf (G.src i)
  obtain ⟨he,hv⟩ := G.mem_link.mp hi
  have ht : (insert i F).card + L.length + 2 = Fintype.card V := by
    rw [card_insert_of_notMem he];omega
  rw [mat,degree_expand hb hs hv ht (x := unitVec j) (by
    intro k hk
    simp [unitVec,show k ≠ j by rintro rfl; simp [hne.symm, (G.mem_link.mp hj).1] at hk])]
  simp [unitVec,insert_comm j i, hne.symm, (G.mem_link.mp hj).1]

end TopComb.Network
