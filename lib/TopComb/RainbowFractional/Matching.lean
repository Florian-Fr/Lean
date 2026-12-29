module

public import TopComb.RainbowFractional.Selection

/-! # Fractional matchings as rainbow profiles

Aharoni, Holzman and Jiang, arXiv:1805.09732.
-/

@[expose] public section
noncomputable section
namespace TopComb.RainbowFractional

open Finset

variable {C E V : Type*} [DecidableEq V] {edge : E → Finset V} {n : ℝ}
  {A : Finset E} {U : C → Finset E}

/-- Nonnegative weights on the edge family `A`, with capacity one at each vertex. -/
def Matching (edge : E → Finset V) (A : Finset E) (w : E → ℝ) :=
  (∀ e ∈ A, 0 ≤ w e) ∧ ∀ v, ∑ e ∈ A with v ∈ edge e, w e ≤ 1

/-- The edge family has a fractional matching of size at least `n`. -/
def Supports (edge : E → Finset V) (A : Finset E) (n : ℝ) :=
  ∃ w : E → ℝ, Matching edge A w ∧ n ≤ ∑ e ∈ A, w e

/-- Choose distinct colors for the selected edges, each from its own color. -/
def Rainbow (U : C → Finset E) (A : Finset E) :=
  ∃ c : E → C, Set.InjOn c (A : Set E) ∧ ∀ e ∈ A, e ∈ U (c e)

/-- A rainbow set of edges carrying a fractional matching of size exactly `n`. -/
def RainbowMatching (edge : E → Finset V) (U : C → Finset E) (n : ℝ) :=
  ∃ A : Finset E, Rainbow U A ∧ ∃ w : E → ℝ, Matching edge A w ∧ ∑ e ∈ A, w e = n

/-- Incidence vectors restricted to a finite set of vertices. -/
def inc (edge : E → Finset V) (G : Finset V) (e : E) (v : G) : ℝ :=
  if v.val ∈ edge e then 1 else 0

theorem affordable (G : Finset V) (hn : 0 < n) (h : ∀ i, Supports edge (U i) n) :
    Affordable U (inc edge G) n := by
  intro i g hg
  obtain ⟨w,⟨hw,hl⟩,hs⟩ := h i
  by_contra! he
  have hpos : 0 < ∑ e ∈ U i, w e := hn.trans_le hs
  obtain ⟨e,he',he''⟩ : ∃ e ∈ U i, 0 < w e := by
    by_contra! h
    exact hpos.not_ge (sum_nonpos h)
  have hlt : (∑ e ∈ U i, w e) * ∑ v, g v <
      ∑ e ∈ U i, w e * (n * score g (inc edge G e)) := by
    rw [sum_mul]
    exact sum_lt_sum (fun e he' => mul_le_mul_of_nonneg_left (he e he').le (hw e he'))
      ⟨e,he',mul_lt_mul_of_pos_left (he e he') he''⟩
  apply hlt.not_ge
  calc
    _ = n * ∑ v, g v * ∑ e ∈ U i with v.val ∈ edge e, w e := by
      simp only [score,inc,mul_sum,sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun e _ => by split <;> ring
    _ ≤ n * ∑ v, g v := by
      apply mul_le_mul_of_nonneg_left _ hn.le
      exact sum_le_sum fun v _ => mul_le_of_le_one_right (hg v) (hl v.val)
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (sum_nonneg fun _ _ => hg _)

variable [Fintype C]

theorem rainbow_image [Nonempty C] [DecidableEq E] {σ : C → E} (hσ : σ ∈ choices U) :
    Rainbow U (univ.image σ) := by
  have hp (e) (he : e ∈ univ.image σ) : ∃ i, σ i = e := by simpa using he
  choose! c hc using hp
  refine ⟨c,fun x hx y hy h => ?_,fun e he => ?_⟩
  · exact (hc x hx).symm.trans ((congrArg σ h).trans (hc y hy))
  · have h := mem_choices.mp hσ (c e)
    rw [hc e he] at h
    exact h

theorem combine [Nonempty C] {G : Finset V} {σ : C → E} {w : C → ℝ}
    (hσ : σ ∈ choices U) (hw : w ∈ weights C n) (hG : ∀ i, edge (σ i) ⊆ G)
    (hl : ∀ v, load (inc edge G) σ w v ≤ 1) : RainbowMatching edge U n := by
  classical
  let A := univ.image σ
  let W (e) := ∑ i with σ i = e, w i
  have hm : ∀ i ∈ univ, σ i ∈ A := fun i hi => mem_image_of_mem _ hi
  refine ⟨A,rainbow_image hσ,W,⟨fun _ _ => sum_nonneg fun i _ => hw.1 i,?_⟩,?_⟩
  · intro v
    by_cases hv : v ∈ G
    · have he : ∑ e ∈ A with v ∈ edge e, W e = load (inc edge G) σ w ⟨v,hv⟩ := by
        rw [sum_filter,load,← sum_fiberwise_of_maps_to hm]
        refine sum_congr rfl fun e _ => ?_
        unfold W
        split
        · rename_i h
          refine sum_congr rfl fun i hi => ?_
          simp [inc,(mem_filter.mp hi).2,h]
        · rename_i h
          symm
          exact sum_eq_zero fun i hi => by simp [inc,(mem_filter.mp hi).2,h]
      rw [he]
      exact hl _
    · have he : A.filter (fun e => v ∈ edge e) = ∅ := by
        ext e
        simp only [A,mem_filter,mem_image,notMem_empty,iff_false]
        rintro ⟨⟨i,_,rfl⟩,h⟩
        exact hv (hG i h)
      rw [he,sum_empty]
      exact zero_le_one
  · exact (sum_fiberwise_of_maps_to hm w).trans hw.2

end TopComb.RainbowFractional
