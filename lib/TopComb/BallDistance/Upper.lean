module

public import TopComb.BallDistance.Surjection

/-! # Strict upper bound for finite-dimensional balls

Theorem 4 of H. Adams and K. Sharma, *Gromov–Hausdorff Distance
Between Euclidean Unit Balls*, arXiv:2609.09652.
-/

@[expose] public section
noncomputable section
namespace TopComb.BallDistance

open Metric Set GromovHausdorff MetricConvergence

variable {m n : ℕ}

private theorem strict_pair (f : Ball n → Ball m)
    (L : Space n →ₗᵢ[ℝ] Space m)
    (hb : ∀ x : Ball n, ‖x.val‖ = 1 → (f x).val = L x.val)
    (x y : Ball n) :
    |dist (f x) (f y) - dist x y| < 2 := by
  have hu := dist_le_two x y
  have hv := dist_le_two (f x) (f y)
  rcases hu.eq_or_lt with h|h
  · have hxy : dist x y ≤ ‖x.val‖ + ‖y.val‖ := by
      rw [Subtype.dist_eq,dist_eq_norm]
      exact norm_sub_le _ _
    have hx : ‖x.val‖ = 1 := by linarith [norm_le x,norm_le y]
    have hy : ‖y.val‖ = 1 := by linarith [norm_le x,norm_le y]
    rw [Subtype.dist_eq,hb x hx,hb y hy,L.dist_map,Subtype.dist_eq,sub_self,abs_zero]
    exact zero_lt_two
  rcases eq_or_ne x y with rfl|hne
  · simp
  rw [abs_lt]
  constructor <;> linarith [dist_pos.mpr hne,dist_nonneg (x := f x) (y := f y)]

/-- Theorem 4 of arXiv:2609.09652. The distance between the
two positive-dimensional Euclidean balls is strictly less than one. -/
theorem upper (hm : n < m) (hn : 1 ≤ n) :
    ghDist (Ball m) (Ball n) < 1 := by
  obtain ⟨L,f,hf,hs,_,hb⟩ := odd_surjection hm hn
  let D (p : Ball n × Ball n) := |dist (f p.1) (f p.2) - dist p.1 p.2|
  have hD : Continuous D := by unfold D; fun_prop
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hD.continuousOn
  have hlt : D p < 2 := strict_pair f L (fun x hx => (hb x hx).1) p.1 p.2
  have hR : IsCorrespondence (range fun x => (f x,x)) :=
    isCorrespondence_range_prodMk hs Function.surjective_id
  have hpos : 0 ≤ D p / 2 := div_nonneg (abs_nonneg _) zero_le_two
  have hle : correspondenceEGHDist (Ball m) (Ball n) ≤ ENNReal.ofReal (D p / 2) := by
    refine hR.correspondenceEGHDist_le hpos ?_
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [mul_div_cancel₀ _ two_ne_zero]
    change D (x,y) ≤ D p
    exact hp (mem_univ (x,y))
  rw [correspondenceEGHDist_eq_ofReal_ghDist,ENNReal.ofReal_le_ofReal_iff hpos] at hle
  linarith

end TopComb.BallDistance
