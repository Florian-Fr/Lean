module

public import TopComb.SquareBraids.Conjugates

/-!
# Realizing the reduced relators

For every pair of indices, choose the central position in (27)
and split the remaining slack nearly equally between the two
outside parameters. This supplies (23) without separate choices
for the ranges in Propositions 6.8, 6.10 and 6.11.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

variable {p n r s t u v : ℕ}

/-- The parameter constraints in (23). -/
def Admissible (p n r s t u v : ℕ) :=
  let d := (max r v + 1) + (max s u + 1)
  1 ≤ t ∧ 1 ≤ r + v ∧ r+s+t+u+v = n-2 ∧ d ≤ p-1 ∧ t ≤ 2*(p-d)

theorem anchor_bound (hp : p ≤ n) (hn : n+5 ≤ 2*p)
    (hi : 1 ≤ i) (hij : i < j) (hj : j < n-1) :
    let a := anchor (n-p) i j
    i + 2 * ((n-j)/2 + max a (j-i-1-a) + 2) ≤ 2*p := by
  dsimp only [anchor]
  split
  · rename_i hs
    have := hs.1
    omega
  rename_i hs
  have ha := anchor_lt (n-p) hi hij
  rw [anchor,ite_eq_right hs] at ha
  rcases max_choice ((n-p-i/2)-(n-p-j/2)) (j-i-1-((n-p-i/2)-(n-p-j/2))) with h|h <;>
    rw [h] <;> omega

theorem parameters (hp : p ≤ n) (hn : n+5 ≤ 2*p)
    (hi : 1 ≤ i) (hij : i < j) (hj : j < n-1) :
    ∃ r u v, Admissible p n r (anchor (n-p) i j) i u v ∧
      anchor (n-p) i j + i + u + 1 = j := by
  let s := anchor (n-p) i j
  let u := j-i-1-s
  let r := (n-j-1)/2
  let v := (n-j)/2
  have ha : s+i < j := anchor_lt _ hi hij
  have he : i + 2*(v + max s u + 2) ≤ 2*p := anchor_bound hp hn hi hij hj
  have hr : r ≤ v := by unfold r v; omega
  have hh : r+v+j+1 = n := by unfold r v; omega
  have hu : s+i+u+1 = j := by unfold u; omega
  refine ⟨r,u,v,?_,hu⟩
  unfold Admissible
  rw [max_eq_right hr]
  change 1 ≤ i ∧ 1 ≤ r+v ∧ r+s+i+u+v = n-2 ∧ (v+1)+(max s u+1) ≤ p-1 ∧ _
  have hx : (v+1)+(max s u+1) ≤ p-1 := by omega
  exact ⟨hi,by omega,by omega,hx,by dsimp only [s] at *; omega⟩

theorem indices (h : Admissible p n r s t u v) :
    1 ≤ t ∧ t < s+t+u+1 ∧ s+t+u+1 < n-1 := by
  simp only [Admissible] at h
  omega

end TopComb.SquareBraids
