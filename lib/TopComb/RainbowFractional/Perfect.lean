module

public import TopComb.RainbowFractional.Uniform

/-! # Perfect fractional matchings in equal parts

Aharoni, Holzman and Jiang, arXiv:1805.09732.
-/

@[expose] public section
noncomputable section
namespace TopComb.RainbowFractional

open Finset

variable {C E V : Type*} [DecidableEq V] {edge : E → Finset V} {n : ℝ}
  {A : Finset E} {U : C → Finset E}

variable [Fintype V] {r : ℕ} {p : V → Fin r}

/-- A perfect fractional matching saturates each vertex. -/
def Perfect (edge : E → Finset V) (A : Finset E) (w : E → ℝ) :=
  Matching edge A w ∧ ∀ v, ∑ e ∈ A with v ∈ edge e, w e = 1

private theorem sum_part (h : ∀ e ∈ A, ∀ j, #{v ∈ edge e | p v = j} = 1)
    (j : Fin r) (w : E → ℝ) :
    ∑ v with p v = j, ∑ e ∈ A with v ∈ edge e, w e = ∑ e ∈ A, w e := by
  conv_lhs =>
    enter [2,v]
    rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_filter,sum_const]
  have h' : (univ.filter fun v => p v = j).filter (fun v => v ∈ edge e) =
      (edge e).filter (fun v => p v = j) := by
    ext
    simp [and_comm]
  rw [h',h e he j,one_smul]

/-- Perfect matching corollary after Theorem 1.7. Equal parts of positive size `n`
and `r n − r + 1` colors suffice. -/
theorem perfect [Fintype C] (hr : 2 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (hsize : ∀ j, #{v | p v = j} = n)
    (hp : ∀ i, ∀ e ∈ U i, ∀ j, #{v ∈ edge e | p v = j} = 1)
    (hc : r*n-r+1 ≤ Fintype.card C) (h : ∀ i, ∃ w, Perfect edge (U i) w) :
    ∃ A : Finset E, Rainbow U A ∧ ∃ w, Perfect edge A w := by
  have hu (i) : Supports edge (U i) n := by
    obtain ⟨w,hw,h'⟩ := h i
    refine ⟨w,hw,?_⟩
    rw [← sum_part (hp i) ⟨0,by omega⟩]
    simp [h',hsize]
  obtain ⟨A,hA,w,hw,h'⟩ := partite hr ⟨p,hp⟩ hn hc hu
  refine ⟨A,hA,w,hw,fun v => ?_⟩
  obtain ⟨c,_,he⟩ := hA
  have hsum := sum_part (fun e he' => hp (c e) e (he e he')) (p v) w
  rw [h'] at hsum
  apply le_antisymm (hw.2 v)
  by_contra! hn'
  have hlt : ∑ u with p u = p v, ∑ e ∈ A with u ∈ edge e, w e <
      ∑ _u : V with p _u = p v, (1 : ℝ) :=
    sum_lt_sum (fun u _ => hw.2 u) ⟨v,by simp,hn'⟩
  simp [hsum,hsize] at hlt

end TopComb.RainbowFractional
