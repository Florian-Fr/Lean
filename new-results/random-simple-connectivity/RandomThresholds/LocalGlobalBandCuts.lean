import RandomThresholds.LocalGlobalBands
import RandomThresholds.LocalGlobalDualBond
import Mathlib.Order.Interval.Finset.Nat

/-! The short-band separator from fundamental primal cycles.

A dual centroid provides at most three branches. For each branch its
boundary is contained in two primal BFS root paths and at most one extra
edge. These paths carry at most one edge at each depth. Therefore only
O(u) of their edges can be incident with faces of a band of width u.
This file proves the finite cut estimate and its conversion to an actual
dual separator. The existence of the primal/dual cotree and centroid
certificates for a general sphere triangulation is a separate step. -/

namespace RandomThresholds.LocalGlobal

open Finset

variable {F E : Type*} [DecidableEq F] [DecidableEq E]

namespace TriangleIncidence

variable (D : TriangleIncidence F E)

/-- Depth of a face and edge, consistent with a primal breadth-first
vertex depth. A face incident with an edge differs from its depth by at
most one. -/
structure DepthData where
  faceDepth : F → ℕ
  edgeDepth : E → ℕ
  incident : ∀ f ∈ D.faces, ∀ e ∈ D.sides f,
    edgeDepth e ≤ faceDepth f ∧ faceDepth f ≤ edgeDepth e + 1

/-- The cut boundary lies on two paths which are strictly increasing in
edge depth, and possibly one additional edge. -/
structure FundamentalCut (d : D.DepthData) (S : Finset F) where
  leftPath : Finset E
  rightPath : Finset E
  extra : Finset E
  left_depth : Set.InjOn d.edgeDepth leftPath
  right_depth : Set.InjOn d.edgeDepth rightPath
  extra_card : extra.card ≤ 1
  boundary_sub : D.boundary S ⊆ leftPath ∪ rightPath ∪ extra

variable {D}

/-- Faces in a short band see at most u+1 depth levels of any BFS root
path. -/
theorem path_edges_in_band (d : D.DepthData) {H : Finset F} (hH : H ⊆ D.faces)
    {u : ℕ} [NeZero u] (r : Fin u) (j : ℕ)
    (hband : ∀ f ∈ H, band u d.faceDepth r f = j)
    (P : Finset E) (hP : Set.InjOn d.edgeDepth P) :
    (P.filter fun e => ∃ f ∈ H, e ∈ D.sides f).card ≤ u+1 := by
  classical
  have hu : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
  let Q := P.filter fun e => ∃ f ∈ H, e ∈ D.sides f
  let shift : E → ℕ := fun e => d.edgeDepth e + r.val
  have hshift : Set.InjOn shift (Q : Set E) := by
    intro e he e' he' h
    exact hP ((mem_filter.mp he).1) ((mem_filter.mp he').1) (by exact Nat.add_right_cancel h)
  have hrange : Q.image shift ⊆ Ico (j*u-1) ((j+1)*u) := by
    intro n hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hn
    obtain ⟨_,f,hf,hef⟩ := mem_filter.mp he
    have ⟨hle,hup⟩ := d.incident f (hH hf) e hef
    have hfband : (d.faceDepth f + r.val)/u = j := hband f hf
    have hlow := ((Nat.div_eq_iff hu).mp hfband).1
    have hhigh := ((Nat.div_eq_iff hu).mp hfband).2
    rw [mem_Ico,Nat.add_mul,one_mul]
    change j*u-1 ≤ d.edgeDepth e+r.val ∧ d.edgeDepth e+r.val < j*u+u
    omega
  calc
    Q.card = (Q.image shift).card := (card_image_of_injOn hshift).symm
    _ ≤ (Ico (j*u-1) ((j+1)*u)).card := card_le_card hrange
    _ ≤ u+1 := by rw [Nat.card_Ico,Nat.add_mul,one_mul]; omega

/-- All branch-interface edges that touch the band, at most 2u+3. -/
theorem FundamentalCut.touched_edges_le (d : D.DepthData) {S H : Finset F}
    (cut : D.FundamentalCut d S) (hH : H ⊆ D.faces) {u : ℕ} [NeZero u] (r : Fin u) (j : ℕ)
    (hband : ∀ f ∈ H, band u d.faceDepth r f = j) :
    ((D.boundary S).filter fun e => ∃ f ∈ H, e ∈ D.sides f).card ≤ 2*u+3 := by
  classical
  let pred := fun e => ∃ f ∈ H, e ∈ D.sides f
  have hsub : (D.boundary S).filter pred ⊆
      cut.leftPath.filter pred ∪ cut.rightPath.filter pred ∪ cut.extra.filter pred := by
    simpa [filter_union] using filter_subset_filter pred cut.boundary_sub
  have hl := path_edges_in_band d hH r j hband cut.leftPath cut.left_depth
  have hr := path_edges_in_band d hH r j hband cut.rightPath cut.right_depth
  have he := (card_filter_le cut.extra pred).trans cut.extra_card
  have hu₁ := card_union_le (cut.leftPath.filter pred) (cut.rightPath.filter pred)
  have hu₂ := card_union_le (cut.leftPath.filter pred ∪ cut.rightPath.filter pred) (cut.extra.filter pred)
  have hcard := card_le_card hsub
  change (cut.leftPath.filter pred).card ≤ u+1 at hl
  change (cut.rightPath.filter pred).card ≤ u+1 at hr
  change ((D.boundary S).filter pred).card ≤ 2*u+3
  omega

/-- The faces of H incident with the given branch interface. -/
def cutFaces (D : TriangleIncidence F E) (H S : Finset F) : Finset F :=
  H.filter fun f => ∃ e ∈ D.boundary S, e ∈ D.sides f

theorem cutFaces_subset (H S : Finset F) : D.cutFaces H S ⊆ H := filter_subset _ _

/-- At most two domain triangles touch each interface edge. -/
theorem cutFaces_le_two_touched (H S : Finset F) (hH : H ⊆ D.faces) :
    (D.cutFaces H S).card ≤ 2*((D.boundary S).filter fun e => ∃ f ∈ H, e ∈ D.sides f).card := by
  classical
  let Q := (D.boundary S).filter fun e => ∃ f ∈ H, e ∈ D.sides f
  have hsub : D.cutFaces H S ⊆ Q.biUnion (fun e => H.filter fun f => e ∈ D.sides f) := by
    intro f hf
    obtain ⟨hf,e,he,hef⟩ := mem_filter.mp hf
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,f,hf,hef⟩, mem_filter.mpr ⟨hf,hef⟩⟩
  calc
    (D.cutFaces H S).card ≤ (Q.biUnion (fun e => H.filter fun f => e ∈ D.sides f)).card := card_le_card hsub
    _ ≤ ∑ e ∈ Q, (H.filter fun f => e ∈ D.sides f).card := card_biUnion_le
    _ ≤ ∑ _e ∈ Q, 2 := sum_le_sum fun e he =>
      D.degree_le_two_of_subset hH ((mem_filter.mp (mem_filter.mp he).1).1)
    _ = 2*Q.card := by simp [Nat.mul_comm]

theorem FundamentalCut.cutFaces_le (d : D.DepthData) {S H : Finset F}
    (cut : D.FundamentalCut d S) (hH : H ⊆ D.faces) {u : ℕ} [NeZero u] (r : Fin u) (j : ℕ)
    (hband : ∀ f ∈ H, band u d.faceDepth r f = j) : (D.cutFaces H S).card ≤ 4*u+6 := by
  have he := cut.touched_edges_le d hH r j hband
  have hf := D.cutFaces_le_two_touched H S hH
  omega

/-- Branches at a weighted centroid of the complementary dual tree.
Each branch interface is supplied with its concrete fundamental cut.
The branch size bound is on intersection with H, not on total global
branch size. -/
structure CentroidCutData (D : TriangleIncidence F E) (d : D.DepthData) (H : Finset F) where
  center : F
  numBranches : ℕ
  numBranches_le : numBranches ≤ 3
  side : Fin numBranches → Finset F
  side_subset : ∀ i, side i ⊆ D.faces
  pairwise_disjoint : ∀ i k, i ≠ k → Disjoint (side i) (side k)
  covers : ∀ f ∈ D.faces, f ≠ center → ∃ i, f ∈ side i
  balance : ∀ i, 3*(H ∩ side i).card ≤ 2*H.card
  cuts : ∀ i, D.FundamentalCut d (side i)

/-- A centroid and its fundamental cuts yield a genuine separator of the
heavy band, with O(u) explicitly bounded removed domain triangles. -/
theorem CentroidCutData.exists_band_separator (d : D.DepthData) {H : Finset F}
    (data : D.CentroidCutData d H) (hH : H ⊆ D.faces) {u : ℕ} [NeZero u] (r : Fin u) (j : ℕ)
    (hband : ∀ f ∈ H, band u d.faceDepth r f = j) :
    ∃ sep : D.DualSeparator H, sep.removed.card ≤ 12*u+19 := by
  classical
  let cuts := (univ : Finset (Fin data.numBranches)).biUnion (fun i => D.cutFaces H (data.side i))
  let Z := (H ∩ {data.center}) ∪ cuts
  have hcuts : cuts ⊆ H := by
    intro f hf
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
    exact D.cutFaces_subset H (data.side i) hi
  have hZ : Z ⊆ H := union_subset inter_subset_left hcuts
  have hcost : cuts.card ≤ data.numBranches*(4*u+6) := by
    calc
      cuts.card ≤ ∑ i ∈ (univ : Finset (Fin data.numBranches)), (D.cutFaces H (data.side i)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ (univ : Finset (Fin data.numBranches)), (4*u+6) :=
        sum_le_sum fun i _ => (data.cuts i).cutFaces_le d hH r j hband
      _ = data.numBranches*(4*u+6) := by simp
  have hz0 : (H ∩ {data.center}).card ≤ 1 := (card_le_card inter_subset_right).trans_eq (card_singleton _)
  have hcost' := hcost.trans (Nat.mul_le_mul_right (4*u+6) data.numBranches_le)
  have hZcost : Z.card ≤ 12*u+19 := by
    have hzu : Z.card ≤ (H ∩ {data.center}).card + cuts.card := card_union_le _ _
    omega
  let label : F → Option (Fin data.numBranches) := fun f =>
    if h : ∃ i, f ∈ data.side i then some h.choose else none
  have hlabel : ∀ f ∈ H \ Z, ∃ i, label f = some i ∧ f ∈ data.side i := by
    intro f hf
    have hfH := (mem_sdiff.mp hf).1
    have hne : f ≠ data.center := by
      intro h
      apply (mem_sdiff.mp hf).2
      exact mem_union_left _ (mem_inter.mpr ⟨hfH,h ▸ mem_singleton_self _⟩)
    have h := data.covers f (hH hfH) hne
    exact ⟨h.choose, by simp [label,h],h.choose_spec⟩
  have hsmall : ∀ p, 3*((H \ Z).filter fun f => label f = p).card ≤ 2*H.card := by
    intro p
    cases p with
    | none =>
      have h0 : (H \ Z).filter (fun f => label f = none) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro f hf
        obtain ⟨hf1,hf2⟩ := mem_filter.mp hf
        obtain ⟨i,hi,-⟩ := hlabel f hf1
        rw [hi] at hf2
        contradiction
      simp [h0]
    | some i =>
      have hsub : (H \ Z).filter (fun f => label f = some i) ⊆ H ∩ data.side i := by
        intro f hf
        obtain ⟨hf1,hf2⟩ := mem_filter.mp hf
        obtain ⟨k,hk,hfk⟩ := hlabel f hf1
        rw [hf2,Option.some.injEq] at hk
        subst k
        exact mem_inter.mpr ⟨(mem_sdiff.mp hf1).1,hfk⟩
      exact (Nat.mul_le_mul_left 3 (card_le_card hsub)).trans (data.balance i)
  have hsep : ∀ f ∈ H \ Z, ∀ g ∈ H \ Z, label f ≠ label g → Disjoint (D.sides f) (D.sides g) := by
    intro f hf g hg hn
    obtain ⟨i,hi,hfi⟩ := hlabel f hf
    obtain ⟨k,hk,hgk⟩ := hlabel g hg
    have hik : i ≠ k := fun h => hn (hi.trans (h ▸ hk.symm))
    have hgi : g ∉ data.side i := fun h => disjoint_left.mp (data.pairwise_disjoint i k hik) h hgk
    rw [disjoint_left]
    intro e hef heg
    have he := D.sides_subset f (hH (mem_sdiff.mp hf).1) hef
    have hd := D.degree_one_of_split_pair (data.side_subset i) he hfi (hH (mem_sdiff.mp hg).1) hef heg hgi
    have hboundary : e ∈ D.boundary (data.side i) := mem_filter.mpr ⟨he,hd⟩
    have hcf : f ∈ D.cutFaces H (data.side i) := mem_filter.mpr ⟨(mem_sdiff.mp hf).1,e,hboundary,hef⟩
    exact (mem_sdiff.mp hf).2 (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hcf⟩))
  obtain ⟨sep,hsep'⟩ := D.exists_separator_of_labels hZ label hsmall hsep
  exact ⟨sep,hsep' ▸ hZcost⟩


/-- Adjacent faces have depths that differ by at most one. -/
theorem DepthData.adjacent_face_depth (d : D.DepthData) {f g : F}
    (hf : f ∈ D.faces) (hg : g ∈ D.faces) (hn : ¬ Disjoint (D.sides f) (D.sides g)) :
    d.faceDepth f ≤ d.faceDepth g + 1 ∧ d.faceDepth g ≤ d.faceDepth f + 1 := by
  classical
  obtain ⟨e,he,h'e⟩ := not_disjoint_iff.mp hn
  have h₁ := d.incident f hf e he
  have h₂ := d.incident g hg e h'e
  omega

/-- The actual finite dual separator bound from breadth-first fundamental
cuts and a weighted dual centroid. No pre-existing planar separator bound
is assumed. The geometric input remains existence of these centroid cut
certificates on the triangulated sphere. -/
theorem exists_dualSeparator_of_centroidCuts (d : D.DepthData)
    (hdata : ∀ H ⊆ D.faces, Nonempty (D.CentroidCutData d H))
    {S : Finset F} (hS : S ⊆ D.faces) (hlarge : 72900 ≤ S.card) :
    ∃ sep : D.DualSeparator S, 6*sep.removed.card ≤ S.card ∧
       (sep.removed.card : ℝ) ≤ 45*Real.sqrt S.card := by
  classical
  let u := Nat.sqrt S.card + 1
  have hu : 0 < u := by unfold u; omega
  obtain ⟨sep,hsep⟩ := D.exists_separator_from_heavy_band S u hu (12*u+19) d.faceDepth
    (fun f hf g hg hn => d.adjacent_face_depth (hS hf) (hS hg) hn) (by
      let _ : NeZero u := ⟨hu.ne'⟩
      intro r j H hbig
      have hH : H ⊆ D.faces := ((filter_subset _ _).trans sdiff_subset).trans hS
      obtain ⟨cut⟩ := hdata H hH
      have hband : ∀ f ∈ H, band u d.faceDepth r f = j := fun f hf => (mem_filter.mp hf).2
      exact cut.exists_band_separator d hH r j hband)
  have hdiv : S.card/u ≤ u := Nat.div_le_of_le_mul (Nat.le_of_lt (Nat.lt_succ_sqrt _))
  have hcost : sep.removed.card ≤ 13*u+19 := by omega
  have hroot : ((Nat.sqrt S.card : ℕ) : ℝ) ≤ Real.sqrt S.card := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [pow_two]
    exact_mod_cast Nat.sqrt_le S.card
  have hrootbig : 270 ≤ Real.sqrt (S.card : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    exact_mod_cast hlarge
  have huc : (u : ℝ) ≤ Real.sqrt S.card + 1 := by
    dsimp [u]
    push_cast
    linarith
  have hcost' : (sep.removed.card : ℝ) ≤ 13*(u : ℝ)+19 := by exact_mod_cast hcost
  have hmain : (sep.removed.card : ℝ) ≤ 45*Real.sqrt S.card := by linarith
  have hmain' : (6*sep.removed.card : ℝ) ≤ S.card := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ S.card by positivity)
    have hmul := mul_nonneg (sub_nonneg.mpr hrootbig) (Real.sqrt_nonneg (S.card : ℝ))
    nlinarith
  exact ⟨sep, by exact_mod_cast hmain',hmain⟩

/-- Combining the finite separator theorem with the proved recursive
potential gives a balanced tree whenever the threshold is at least 72900. -/
theorem exists_balanced_tree_of_centroidCuts (d : D.DepthData)
    (hdata : ∀ H ⊆ D.faces, Nonempty (D.CentroidCutData d H)) (m : ℕ) (hm : 72900 ≤ m) :
    ∀ S ⊆ D.faces, ∃ t : FaceSplitTree D S, FaceSplitTree.Balanced m 135 t := by
  apply D.exists_balanced_tree m 135 (by omega)
  intro S hS hs
  obtain ⟨sep,hsmall,hbound⟩ := D.exists_dualSeparator_of_centroidCuts d hdata hS (by omega)
  exact ⟨sep,hsmall,by linarith⟩

end TriangleIncidence
end RandomThresholds.LocalGlobal
