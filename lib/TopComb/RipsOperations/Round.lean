module

public import TopComb.RipsOperations.Centre

/-!
# Factoring a transition through a round sphere

For two scales below a right angle, the transition between strict Rips
complexes of a round sphere factors up to homotopy through that sphere.
The scale gap lets us use a finite sample even for the weak topology.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric
open TopComb.OperationStability TopComb.Persistence
open Real NormedSpace
open scoped Classical RealInnerProductSpace

namespace TopComb.RipsOperations

variable {X : Type} [MetricSpace X] {s t : ℝ}

/-- The geodesic metric on a unit round sphere in spherical coordinates. -/
structure Round (X : Type) [MetricSpace X] (n : ℕ) where
  /-- Coordinates in Euclidean space. -/
  coord : X ≃ₜ Surface n
  /-- Length of the shorter great-circle arc. -/
  dist_eq : ∀ a b, dist a b = arccos ⟪(coord a).val, (coord b).val⟫

theorem segment_mem (x y : VR X t)
    (h : ∀ i ∈ x.val.support, ∀ j ∈ y.val.support, dist i.val j.val < t)
    (r : unitInterval) :
    (1 - (r : ℝ)) • x.val + (r : ℝ) • y.val ∈ (K X t).standardGeometricComplex.space := by
  let : DecidableEq (Vert X t) := Classical.decEq _
  have hm : x.val.support ∪ y.val.support ∈ K X t := by
    apply mem_onVertices.mpr
    refine ⟨((support_nonempty x).mono Finset.subset_union_left).image _, ?_⟩
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    rcases Finset.mem_union.mp hi with hi | hi <;>
      rcases Finset.mem_union.mp hj with hj | hj
    · exact support_close x hi hj
    · exact h _ hi _ hj
    · rw [dist_comm]
      exact h _ hj _ hi
    · exact support_close y hi hj
  apply mem_realization_iff.mpr
  refine ⟨_, hm, ?_⟩
  rw [Finset.coe_image]
  exact convex_convexHull ℝ _
    (mem_standardSimplex_iff.mpr ⟨Realization.nonneg _ x, Realization.sum_eq_one _ x,
      Finset.subset_union_left⟩)
    (mem_standardSimplex_iff.mpr ⟨Realization.nonneg _ y, Realization.sum_eq_one _ y,
      Finset.subset_union_right⟩)
    (sub_nonneg.mpr r.2.2) r.2.1 (sub_add_cancel _ _)

/-- The line segment homotopy for pointwise contiguous Rips maps. -/
theorem segment (f g : C(VR X s, VR X t))
    (h : ∀ z, ∀ i ∈ (f z).val.support, ∀ j ∈ (g z).val.support, dist i.val j.val < t) :
    f.Homotopic g := by
  refine ⟨{ toFun := fun z => ⟨_, segment_mem _ _ (h z.2) z.1⟩
            continuous_toFun := ?_
            map_zero_left := fun _ => Subtype.ext (by simp)
            map_one_left := fun _ => Subtype.ext (by simp) }⟩
  apply continuous_prod_iff_faceInclusion.mpr
  intro σ
  have hf := f.continuous.comp ((K X s).continuous_faceInclusion σ)
  have hg := g.continuous.comp ((K X s).continuous_faceInclusion σ)
  obtain ⟨a, ha⟩ := Box.finite_support hf
  obtain ⟨b, hb⟩ := Box.finite_support hg
  refine Box.continuous_of_finite_support _ (a ∪ b) (fun p => ?_) (fun i => ?_)
  · exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset_union
      (Finset.Subset.trans Finsupp.support_smul (ha p.2))
      (Finset.Subset.trans Finsupp.support_smul (hb p.2)))
  · have hc := continuous_subtype_val.comp (continuous_fst (X := unitInterval)
      (Y := StandardSimplex σ.val))
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact ((continuous_const.sub hc).mul ((Box.continuous_coord hf i).comp
      continuous_snd)).add (hc.mul ((Box.continuous_coord hg i).comp continuous_snd))

namespace Round

variable {n : ℕ} (S : Round X n)

theorem inner_close (z : VR X s) (hs : s < π / 2) {i j : Vert X s}
    (hi : i ∈ z.val.support) (hj : j ∈ z.val.support) :
    cos s < ⟪(S.coord i.val).val, (S.coord j.val).val⟫ := by
  have h := support_close z hi hj
  rw [S.dist_eq] at h
  have hb := abs_le.mp (unit_bound (S.coord i.val) (S.coord j.val))
  exact (cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos]) h).trans_eq
    (cos_arccos hb.1 hb.2)

/-- The normalized barycenter. -/
def project (hs : s < π / 2) : C(VR X s, X) := by
  let v (i : Vert X s) := S.coord i.val
  have hv (z : VR X s) : avg v z ≠ 0 := by
    obtain ⟨i, hi⟩ := support_nonempty z
    have hp := dist_nonneg.trans_lt (support_close z hi hi)
    exact avg_ne _ z (v i) fun j hj =>
      (cos_pos_of_mem_Ioo ⟨by linarith, hs⟩).trans (S.inner_close z hs hi hj)
  exact (S.coord.symm : C(Surface n, X)).comp
    ⟨fun z => radial _ (hv z), continuous_radial (continuous_avg v) hv⟩

theorem project_close (hs : s < π / 2) (z : VR X s) (i : Vert X s) (hi : i ∈ z.val.support) :
    dist i.val (S.project hs z) < s := by
  let v (j : Vert X s) := S.coord j.val
  have hp := dist_nonneg.trans_lt (support_close z hi hi)
  have hc := cos_pos_of_mem_Ioo (show s ∈ Set.Ioo (-(π / 2)) (π / 2) from ⟨by linarith, hs⟩)
  have h (j) (hj : j ∈ z.val.support) : cos s < ⟪(v i).val, (v j).val⟫ :=
    S.inner_close z hs hi hj
  have hv := avg_ne v z (v i) fun j hj => hc.trans (h j hj)
  let u := radial _ hv
  have he : S.coord (S.project hs z) = u := S.coord.apply_symm_apply u
  rw [S.dist_eq, he]
  exact (arccos_lt_arccos (neg_one_le_cos s) (radial_inner v z (v i) hv hc.le h)
    (abs_le.mp (unit_bound (v i) u)).2).trans_eq (arccos_cos hp.le (by linarith))

include S in
/-- A small-scale transition factors through the original sphere. -/
theorem factor (hst : s < t) (hs : 0 < s) (ha : s < π / 2) :
    ∃ f : C(VR X s, X), ∃ g : C(X, VR X t), (inc X hst.le).Homotopic (g.comp f) := by
  have : CompactSpace X := S.coord.symm.compactSpace
  obtain ⟨g, hg⟩ := sample X (hs.trans hst) (show 0 < (t-s)/2 by linarith) (by linarith)
  refine ⟨S.project ha, g, segment _ _ ?_⟩
  intro z i hi j hj
  obtain ⟨a, ha', he⟩ := mem_inc hst.le z hi
  rw [← he]
  apply (dist_triangle _ (S.project ha z) _).trans_lt
  have h := hg (S.project ha z) j hj
  linarith [S.project_close ha z a ha']

end Round

end TopComb.RipsOperations
