module

public import TopComb.GraphDistortion.Thickening

/-! # Extending away from a connected set to a point that does not disconnect the space -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

variable {X : Type*} [MetricSpace X] {U : Set X} {x y z p a : X}

/-- Non-cut points, i.e. the leaves in a nondegenerate finite metric tree. -/
def noncut (X : Type*) [MetricSpace X] := {z : X | IsPreconnected ({z}ᶜ : Set X)}

/-- Component of the point a after deletion of p. -/
noncomputable def side (p a : X) := connectedComponentIn ({p}ᶜ) a

theorem side_ne (h : y ∈ side p a) : y ≠ p := connectedComponentIn_subset _ _ h

theorem side_self (h : a ≠ p) : a ∈ side p a := mem_connectedComponentIn h

theorem noncut_iff (ha : a ≠ p) : p ∈ noncut X ↔ ∀ y, y ≠ p → y ∈ side p a := by
  constructor
  · intro hp
    exact fun _ hy => IsPreconnected.subset_connectedComponentIn hp ha Subset.rfl hy
  · exact fun h => pre_of_eq fun x hx y hy =>
      (connectedComponentIn_eq (h x hx)).symm.trans (connectedComponentIn_eq (h y hy))

variable [IsGeodesicSpace X]

theorem via (hx : x ∉ side p a) (hy : y ∈ side p a) :
    dist x y = dist x p + dist p y := by
  obtain ⟨T,ht⟩ := exists_isSegment x y
  by_cases hp : p ∈ T
  · exact (ht.dist_add_dist hp).symm
  rw [side,connectedComponentIn_eq hy] at hx
  exact (hx (ht.isPreconnected.subset_connectedComponentIn ht.right_mem (F := {p}ᶜ)
    (fun w hw he => hp ((show w = p from he) ▸ hw)) ht.left_mem)).elim

theorem closed_other (p a : X) : IsClosed (side p a)ᶜ := by
  apply IsOpen.isClosed_compl
  refine Metric.isOpen_iff.mpr fun x hx => ⟨dist x p,dist_pos.mpr (side_ne hx),fun y hy => ?_⟩
  by_contra hn
  rw [mem_ball,via hn hx,dist_comm p x] at hy
  linarith [dist_nonneg (x := y) (y := p)]

variable [CompactSpace X]

theorem behind (hu : IsPreconnected U) (ha : a ∈ U) (hp : p ∉ U) :
    ∃ z ∈ noncut X, z ∉ side p a ∧ ∀ v ∈ U, dist z v = dist z p + dist p v := by
  have hap : a ≠ p := by rintro rfl; contradiction
  have hs : U ⊆ side p a :=
    hu.subset_connectedComponentIn ha (fun w hw he => hp ((show w = p from he) ▸ hw))
  obtain ⟨z,hz,hmax⟩ := (closed_other p a).isCompact.exists_isMaxOn
    ⟨p,fun h => side_ne h rfl⟩ (continuous_id.dist (continuous_const (y := p))).continuousOn
  change z ∉ side p a at hz
  have va := via hz (hs ha)
  have haz : a ≠ z := ne_of_mem_of_not_mem (hs ha) hz
  refine ⟨z,(noncut_iff haz).mpr fun y hy => ?_,hz,fun v hv => via hz (hs hv)⟩
  by_contra h
  have hy' : y ∈ (side p a)ᶜ := fun he => h
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (hs ha)
      (F := {z}ᶜ) (fun w hw he => hz ((show w = z from he) ▸ hw)) he)
  have ve : dist y p = dist y z + dist z p := by
    by_cases he : p = z
    · simp [he]
    apply via h
    by_contra hn
    linarith [via hn (side_self haz),dist_pos.mpr he,dist_comm p z]
  have hle : dist y p ≤ dist z p := hmax hy'
  linarith [dist_pos.mpr hy]

theorem fills (hu : IsPreconnected U) (hne : U.Nonempty) (hl : noncut X ⊆ U) :
    U = univ := by
  obtain ⟨a,ha⟩ := hne
  refine eq_univ_of_forall fun p => ?_
  by_contra hp
  obtain ⟨z,hz,hn,_⟩ := behind hu ha hp
  exact hn (hu.subset_connectedComponentIn ha (F := {p}ᶜ)
    (fun w hw he => hp ((show w = p from he) ▸ hw)) (hl hz))

variable {S : Set X}

omit [IsGeodesicSpace X] [CompactSpace X] in
theorem tube_gap {r : ℝ} (h : tube S r = univ) : gap S ≤ ENNReal.ofReal r := by
  refine gap_le fun x => ?_
  obtain ⟨y,hy,hd⟩ : x ∈ tube S r := by rw [h]; exact mem_univ x
  exact ⟨y,hy,hd.le⟩

omit [IsGeodesicSpace X] [CompactSpace X] in
theorem covered_leaves {L : Set X} {r : ℝ} (h : boundaryGap L S < ENNReal.ofReal r) :
    L ⊆ tube S r := by
  intro x hx
  have h' : infEDist x S ≤ boundaryGap L S := by
    unfold boundaryGap
    exact le_iSup₂ (f := fun x (_ : x ∈ L) => infEDist x S) x hx
  obtain ⟨y,hy,hd⟩ := infEDist_lt_iff.mp (h'.trans_lt h)
  rw [edist_dist,ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hd
  exact ⟨y,hy,hd⟩

/-- Theorem 4.3, in fact for arbitrary compact geodesic spaces using all non-cut points. -/
theorem tree_equality [Nonempty X] (h : boundaryGap (noncut X) S < gap S) :
    correspondenceEGHDist X S = gap S := by
  refine (gh_le_gap S).antisymm (le_of_not_gt fun hn => ?_)
  obtain ⟨r,hr,hl,hr'⟩ := between (max_lt hn h)
  obtain ⟨δ,_,hd,⟨R⟩⟩ := match_of_lt (max_lt_iff.mp hl).1
  obtain ⟨x,hx⟩ := R.left (Classical.arbitrary X)
  exact hr'.not_ge (tube_gap (fills (R.connected hd)
    ⟨x,into_tube hr (R.mem hx)⟩ (covered_leaves (max_lt_iff.mp hl).2)))

/-- Corollary 4.5 for two samples. -/
theorem two_samples [Nonempty X] {Y : Set X} {ε : ℝ≥0∞} (hy : gap Y ≤ ε)
    (h : boundaryGap (noncut X) S + ε < hausdorffEDist S Y) :
    hausdorffEDist S Y - 2 * ε ≤ correspondenceEGHDist S Y := by
  have ht : hausdorffEDist S Y ≤ gap S + ε :=
    hausdorffEDist_triangle.trans (add_le_add (le_of_eq hausdorffEDist_comm) hy)
  have he : boundaryGap (noncut X) S < gap S := by
    by_contra! hh
    exact h.not_ge (ht.trans (add_le_add_left hh ε))
  rw [tsub_le_iff_right,two_mul,← add_assoc]
  apply ht.trans
  apply add_le_add_left
  rw [← tree_equality he,add_comm,correspondenceEGHDist_comm S]
  exact (correspondenceEGHDist_triangle X Y S).trans
    (add_le_add ((gh_le_gap Y).trans hy) le_rfl)

end TopComb.GraphDistortion
