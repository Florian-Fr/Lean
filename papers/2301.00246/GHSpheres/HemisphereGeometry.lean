module

public import GHSpheres.HemisphereData
public import TopComb.Rips.Critical.RegularSimplex
public import GHSpheres.Equator

/-! # Equatorial belt and regular simplex landmarks in the polar cap -/

public section

noncomputable section
namespace GHSpheres

open TopComb.Rips

open TopComb.Rips
open scoped RealInnerProductSpace

/-- The `n+2` regular simplex vertices on the equator meet every closed hemisphere. -/
theorem exists_equatorial_landmark (n : ℕ) (x : S (n+1)) :
    ∃ i, θ x (Equator.point n (RegularSimplex.vertex n i)) ≤ Real.pi/2 := by
  by_contra! hn
  have hneg (i : Fin (n+2)) : ⟪x.val,Equator.inclusion n (RegularSimplex.vertex n i).val⟫ < 0 := by
    have := hn i
    rwa [angle_formula, Equator.coe_point, Real.pi_div_two_lt_arccos] at this
  have hs := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (n+2))))
    Finset.univ_nonempty (fun i _ => hneg i)
  rw [← inner_sum, ← map_sum, RegularSimplex.sum_vertex, map_zero, inner_zero_right,
    Finset.sum_const_zero] at hs
  exact (lt_irrefl 0) hs

/-- The polar cap has a regular simplex of angular diameter at most `2π/3`;
every point in the complementary upper belt is within `π/6` of the equator. -/
theorem exists_hemisphereGeometry (n : ℕ) (hn : 1 ≤ n) : Nonempty (HemisphereGeometry n) := by
  refine ⟨{ pole := Equator.pole n, equator := Equator.point n, equator_dist := Equator.angle_eq n,
            equator_pole := Equator.angle_pole n, belt := ?_, landmarks := Set.range (RegularSimplex.vertex n),
            landmark_dist := ?_, cap := ?_ }⟩
  · intro x hb hu
    obtain ⟨y,hy⟩ := Equator.exists_distance_eq n x hu
    exact ⟨y, by rw [hy]; linarith⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact RegularSimplex.angle_vertex_le hn i j
  · intro x _
    obtain ⟨i,hi⟩ := exists_equatorial_landmark n x
    exact ⟨RegularSimplex.vertex n i, Set.mem_range_self i, hi⟩

end GHSpheres
