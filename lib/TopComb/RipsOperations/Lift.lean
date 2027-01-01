module

public import TopComb.RipsOperations.ProjectivePath

/-!
# Lifting small projective simplices

The antipodal action has the strong diameter property below π/3 on
the unit sphere. An inner product estimate gives sign consistency and
uniqueness, as required in §§4.4–4.6 of arXiv:2503.17130.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric
open TopComb.OperationStability TopComb.Persistence
open Real NormedSpace TauCeti Topology
open TauCeti.RealProjectiveSpace
open scoped Classical RealInnerProductSpace

namespace TopComb.RipsOperations

/-- Round real projective space in the normalization of §4.6. -/
structure Projective (X : Type) [MetricSpace X] (n : ℕ) where
  /-- Projective coordinates. -/
  coord : X ≃ₜ RealProjectiveSpace n
  /-- Quotient of the great-circle distance on the sphere of radius two. -/
  dist_eq : ∀ x y : Surface n,
    dist (coord.symm (RealProjectiveSpace.mk n x)) (coord.symm (RealProjectiveSpace.mk n y)) =
      2 * arccos |⟪x.val, y.val⟫|

variable {n : ℕ} {X : Type} [MetricSpace X] {r : ℝ}

/-- The choice of sign facing a preferred unit vector. -/
def facing (u : Surface n) (a : RealProjectiveSpace n) : Surface n :=
  if 0 ≤ ⟪u.val, (rep a).val⟫ then rep a else -rep a

theorem mk_facing (u : Surface n) (a : RealProjectiveSpace n) :
    RealProjectiveSpace.mk n (facing u a) = a := by
  unfold facing
  split <;> simp [mk_rep]

theorem inner_facing (u : Surface n) (a : RealProjectiveSpace n) :
    ⟪u.val, (facing u a).val⟫ = |⟪u.val, (rep a).val⟫| := by
  unfold facing
  split
  next h => exact (abs_of_nonneg h).symm
  next h => rw [neg_val, inner_neg_right, abs_of_neg (lt_of_not_ge h)]

theorem same_sign (u v w : Surface n) (hv : 1/2 < ⟪u.val, v.val⟫)
    (hw : 1/2 < ⟪u.val, w.val⟫) (h : 1/2 < |⟪v.val,w.val⟫|) :
    1/2 < ⟪v.val, w.val⟫ := by
  have hp := real_inner_self_nonneg (x := v.val + w.val - u.val)
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    unit_self, real_inner_comm u.val v.val, real_inner_comm u.val w.val,
    real_inner_comm v.val w.val] at hp
  rcases lt_abs.mp h with hh | hh
  · exact hh
  · linarith

namespace Projective

variable (P : Projective X n)

theorem inner_large {x y : X} (hd : dist x y < 2 * π / 3) (u v : Surface n)
    (hu : RealProjectiveSpace.mk n u = P.coord x)
    (hv : RealProjectiveSpace.mk n v = P.coord y) : 1/2 < |⟪u.val, v.val⟫| := by
  have he := P.dist_eq u v
  rw [hu, hv, P.coord.symm_apply_apply, P.coord.symm_apply_apply] at he
  rw [← cos_pi_div_three]
  exact (cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos])
    (by linarith only [he, hd] : arccos |⟪u.val, v.val⟫| < π / 3)).trans_eq
      (cos_arccos (by linarith [abs_nonneg ⟪u.val, v.val⟫]) (unit_bound u v))

/-- Coherent unit representatives of the vertices of a face. -/
structure Coherent (s : Finset (Vert X r)) (v : Vert X r → Surface n) : Prop where
  /-- Each representative projects to the given vertex. -/
  projects : ∀ i, RealProjectiveSpace.mk n (v i) = P.coord i.val
  /-- Representatives of vertices in the face have positive inner product. -/
  positive : ∀ i ∈ s, ∀ j ∈ s, 0 < ⟪(v i).val, (v j).val⟫

/-- The lift relative to a reference direction. -/
def orient (u : Surface n) (i : Vert X r) := facing u (P.coord i.val)

theorem close_orient {i : Vert X r} {u : Surface n}
    (h : dist (P.coord.symm (RealProjectiveSpace.mk n u)) i.val < 2 * π / 3) :
    1/2 < ⟪u.val, (P.orient u i).val⟫ := by
  rw [orient, inner_facing]
  exact P.inner_large h u _ (P.coord.apply_symm_apply _).symm (mk_rep _)

theorem coherent_orient (hr : r ≤ 2 * π / 3) {s : Finset (Vert X r)} (hs : s ∈ K X r)
    (u : Surface n) (hu : ∀ i ∈ s,
      dist (P.coord.symm (RealProjectiveSpace.mk n u)) i.val < 2 * π / 3) :
    P.Coherent s (P.orient u) := by
  refine ⟨fun _ => mk_facing _ _, ?_⟩
  intro i hi j hj
  have hd : dist i.val j.val < r := (mem_onVertices.mp hs).2 _
    (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj)
  exact lt_trans (by norm_num : (0 : ℝ) < 1/2) (same_sign u (P.orient u i) (P.orient u j)
    (P.close_orient (hu i hi)) (P.close_orient (hu j hj))
    (P.inner_large (hd.trans_le hr) _ _ (mk_facing _ _) (mk_facing _ _)))

theorem exists_coherent (hr : r ≤ 2 * π / 3) {s : Finset (Vert X r)} (hs : s ∈ K X r) :
    ∃ v, P.Coherent s v := by
  obtain ⟨i, hi⟩ := ((K X r).isRelLowerSet_faces hs).1
  refine ⟨_, P.coherent_orient hr hs (rep (P.coord i.val)) ?_⟩
  intro j hj
  rw [mk_rep, P.coord.symm_apply_apply]
  exact ((mem_onVertices.mp hs).2 _ (Finset.mem_image_of_mem _ hi)
    _ (Finset.mem_image_of_mem _ hj)).trans_le hr

end Projective

end TopComb.RipsOperations
