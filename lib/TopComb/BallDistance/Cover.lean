module

public import TopComb.BallDistance.Basic
public import TopComb.BorsukUlamLyusternikShnirelman
public import TopComb.Rips.OpenSphere

/-! # Covering radii and distance

The argument of Proposition 3 of arXiv:2609.09652 applies whenever the
first space contains an isometric unit sphere. The preimages of finitely
many covering balls give a cover after taking closures.
-/

@[expose] public section
noncomputable section
namespace TopComb.BallDistance

open Metric Set GromovHausdorff MetricConvergence Examples Rips

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {m : ℕ} {r : ℝ}

private theorem closure_pair {S : Set X} (hs : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ r)
    {x y : X} (hx : x ∈ closure S) (hy : y ∈ closure S) : dist x y ≤ r := by
  have h (z : X) (hz : z ∈ S) : dist z y ≤ r :=
    closure_minimal (show S ⊆ {w | dist z w ≤ r} from fun _ hw => hs _ hz _ hw)
      (isClosed_le (continuous_const.dist continuous_id) continuous_const) hy
  exact closure_minimal (show S ⊆ {w | dist w y ≤ r} from fun _ hz => h _ hz)
    (isClosed_le (continuous_id.dist continuous_const) continuous_const) hx

theorem cover_lower {j : Sphere m → X} (hj : Isometry j)
    {c : Fin (m+1) → Y} (hc : IsClosedCover dist r c) :
    ENNReal.ofReal (1-r) ≤ correspondenceEGHDist X Y := by
  by_contra! h
  obtain ⟨D,hD,_,f,hf⟩ := exists_isApproxIsometry_lt_of_correspondenceEGHDist_lt h
  let S (i : Fin (m+1)) := {x : Sphere m | dist (f (j x)) (c i) ≤ r}
  have hcov : ⋃ i, closure (S i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := hc (f (j x))
    exact mem_iUnion.mpr ⟨i,subset_closure hi⟩
  obtain ⟨i,x,hx,hx'⟩ := BorsukUlam.exists_antipodal_mem_of_closed_cover
    _ (fun _ => isClosed_closure) hcov
  have hd (a : Sphere m) (ha : a ∈ S i) (b : Sphere m) (hb : b ∈ S i) :
      dist a b ≤ D + 2*r := by
    change dist (f (j a)) (c i) ≤ r at ha
    change dist (f (j b)) (c i) ≤ r at hb
    have hm := (abs_le.mp (hf.abs_dist_sub_le (j a) (j b))).1
    rw [hj.dist_eq] at hm
    linarith [dist_triangle_right (f (j a)) (f (j b)) (c i)]
  linarith [closure_pair hd hx hx',opposite x]

theorem finite_lower {c : Fin (m+1) → Y} [CompactSpace Y] [Nonempty Y]
    (hc : IsClosedCover dist r c) :
    1-r ≤ ghDist (Ball (m+1)) Y := by
  have h := cover_lower boundary_isometry hc
  rw [correspondenceEGHDist_eq_ofReal_ghDist,
    ENNReal.ofReal_le_ofReal_iff (show 0 ≤ ghDist (Ball (m+1)) Y from dist_nonneg)] at h
  exact h

/-- Proposition 3 of arXiv:2609.09652. Centers may be repeated, so the cover
uses at most `m` points. -/
theorem covering_bound (m n : ℕ) (hm : 0 < m) :
    1 - coveringRadius (dist : Ball n → Ball n → ℝ) m ≤ ghDist (Ball m) (Ball n) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [sub_le_comm,coveringRadius]
    refine le_csInf ⟨2,zero_le_two,fun _ => Classical.arbitrary _,fun x => ?_⟩ ?_
    · exact ⟨0,dist_le_two _ _⟩
    rintro r ⟨_,c,hc⟩
    exact sub_le_comm.mp (finite_lower hc)

end TopComb.BallDistance
