module

public import TopComb.Convex.MeetingHulls

/-! # The convex hull constant for Euclidean unit balls

Definition 4.1 and Lemma 4.2 of arXiv:2609.09652. The sharp bound
for two meeting simplices gives the value of the supremum over pairs
of arbitrary finite sets with intersecting convex hulls.
-/

@[expose] public section
noncomputable section
namespace TopComb.BallDistance

open TopComb.Convex Set

/-- The ambient Euclidean space of the ball of dimension `n`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Separations of two finite sets of diameter at most one whose convex hulls meet. -/
def separations (n : ℕ) : Set ℝ :=
  {r | ∃ A B : Set (Space n), A.Finite ∧ B.Finite ∧
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1) ∧ (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 1) ∧
    (convexHull ℝ A ∩ convexHull ℝ B).Nonempty ∧ ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y}

/-- The supremal separation in Definition 4.1 of arXiv:2609.09652. -/
def alpha (n : ℕ) : ℝ := sSup (separations n)

theorem greatest_separation (n : ℕ) : IsGreatest (separations n) (meetingRatio n) := by
  constructor
  · obtain ⟨s,t,hs,ht,_,_,hi,h⟩ := exists_simplices_dist_eq_meetingRatio n one_pos
    have diam {k : ℕ} (p : Fin (k+1) → Space n)
        (hp : ∀ i j, i ≠ j → dist (p i) (p j) = 1) :
        ∀ x ∈ range p, ∀ y ∈ range p, dist x y ≤ 1 := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      rcases eq_or_ne i j with rfl|hne
      · simp
      exact (hp i j hne).le
    refine ⟨range s.points,range t.points,finite_range _,finite_range _,
      diam _ hs,diam _ ht,?_,?_⟩
    · rwa [s.convexHull_eq_closedInterior,t.convexHull_eq_closedInterior]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [(h i j).1,one_mul]
  rintro r ⟨A,B,_,_,ha,hb,hi,h⟩
  obtain ⟨x,hx,y,hy,hd⟩ := exists_dist_le_of_convexHull_inter
    (finrank_euclideanSpace_fin (𝕜 := ℝ)).le ha hb hi
  simpa using (h x hx y hy).trans hd

theorem alpha_eq (n : ℕ) : alpha n = meetingRatio n :=
  (greatest_separation n).csSup_eq

/-- Lemma 4.2 of arXiv:2609.09652, in both parities. -/
theorem alpha_formula (n : ℕ) :
    (Even n → alpha n = Real.sqrt ((n : ℝ) / (n+2))) ∧
    (Odd n → alpha n = Real.sqrt (((n : ℝ)^2 + 2*n - 1) / ((n+1)*(n+3)))) := by
  rw [alpha_eq]
  constructor
  · intro hn
    rw [meetingRatio_of_even hn]
    congr 1
    field_simp
    ring
  intro hn
  rw [meetingRatio_of_odd hn]
  congr 1
  field_simp
  ring

theorem alpha_nonneg (n : ℕ) : 0 ≤ alpha n := by rw [alpha_eq]; exact meetingRatio_nonneg _

theorem alpha_lt_one (n : ℕ) : alpha n < 1 := by rw [alpha_eq]; exact meetingRatio_lt_one _

theorem bound_half (n : ℕ) : (1 : ℝ) / 2 < 1 / (1 + alpha n) :=
  one_div_lt_one_div_of_lt (by linarith [alpha_nonneg n]) (by linarith [alpha_lt_one n])

end TopComb.BallDistance
