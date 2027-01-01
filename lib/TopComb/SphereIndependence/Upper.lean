module

public import TopComb.SphereIndependence.Basic
public import TopComb.SubcomplexBounds.Subcomplexes

/-!
# Upper bound on independent sets in spheres

For every vertex of the independent set, choose an incident facet. Its opposite
ridge lies in the induced complex on the complement. Each ridge belongs to two
facets. Successive subcomplex face bounds down to the middle dimension give the
exponent in Theorem 1.2 of arXiv:2608.05568.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.Rigidity TopComb.FaceNumbers

namespace TopComb.SphereIndependence

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {I : Finset ι} {d m : ℕ}

/-- A subfamily of facets indexed by independent vertices has at most two
members for every ridge in the complement, as in Section 3 of arXiv:2608.05568. -/
theorem Independent.card_le_twice_ridges (hi : Independent K I) (hd : 1 ≤ d)
    (he : K.IsEulerianSphere (d + 1)) (hp : K.IsPure d) :
    #I ≤ 2 * (outside K I).augFaceCount d := by
  classical
  have hK := (isEulerianSphere_iff.1 he).1
  have hA := finite_outside hK I
  let R := hA.toFinset.filter fun r => #r = d
  let C := fun r => hK.toFinset.filter fun t => r ⊆ t ∧ #t = d + 1
  have hc (r) (hr : r ∈ R) : #(C r) = 2 := by
    obtain ⟨hr, hn⟩ := mem_filter.1 hr
    have hrK := (outside_le K I) (hA.mem_toFinset.1 hr)
    have heq : K.incidentFacets d r = (C r : Set (Finset ι)) := by
      ext t
      rw [mem_incidentFacets_iff, mem_coe, mem_filter, Set.Finite.mem_toFinset]
      rfl
    have := encard_incidentFacets_of_isEulerianSphere he hrK hn
    rw [heq, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have hr : #R = (outside K I).augFaceCount d := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hd
    rw [augFaceCount_succ, faceCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext s
    rw [mem_coe, mem_filter, Set.Finite.mem_toFinset]
    rfl
  choose! F hF hsub hsize using fun v hv => isPure_iff.1 hp _ (hi.mem v hv)
  have hv (v) (hv : v ∈ I) : v ∈ F v := singleton_subset_iff.1 (hsub v hv)
  have hsep (v) (hv' : v ∈ I) (w) (hw : w ∈ I) (hwv : w ∈ F v) : w = v := by
    by_contra hn
    exact hi.nonedge w hw v hv' hn ((K.isRelLowerSet_faces (hF v hv')).2
      (insert_subset hwv (singleton_subset_iff.2 (hv v hv'))) (insert_nonempty _ _))
  have hinj : Set.InjOn F I := fun v hv' w hw heq =>
    hsep w hw v hv' (heq ▸ hv v hv')
  calc
    #I = #(I.image F) := (card_image_of_injOn hinj).symm
    _ ≤ #(R.biUnion C) := by
      apply card_le_card
      intro t ht
      obtain ⟨v, hv', rfl⟩ := mem_image.1 ht
      have hc' : #(F v |>.erase v) = d := by
        rw [card_erase_of_mem (hv v hv'), hsize v hv', Nat.add_sub_cancel]
      refine mem_biUnion.2 ⟨(F v).erase v, mem_filter.2 ⟨hA.mem_toFinset.2 ?_, hc'⟩,
        mem_filter.2 ⟨hK.mem_toFinset.2 (hF v hv'), erase_subset _ _, hsize v hv'⟩⟩
      refine ⟨(K.isRelLowerSet_faces (hF v hv')).2 (erase_subset _ _)
        (card_pos.1 (hc' ▸ hd)), disjoint_left.2 fun w hw hw' => ?_⟩
      exact (mem_erase.1 hw).1 (hsep v hv' w hw' (mem_erase.1 hw).2)
    _ ≤ ∑ r ∈ R, #(C r) := card_biUnion_le
    _ = _ := by rw [sum_congr rfl hc, sum_const, smul_eq_mul, hr, mul_comm]

private theorem face_bound (hs : Triangulates K (d + 1)) (h : d ≤ 2 * m)
    (hm : 1 ≤ m) (I : Finset ι) (j : ℕ) :
    (outside K I).augFaceCount (m + j) ≤
      (d + 2) ^ j * (outside K I).faceCount 0 ^ m := by
  induction j with
  | zero =>
    rw [Nat.add_zero, pow_zero, one_mul]
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [augFaceCount_succ]
    exact (SubcomplexBounds.faceCount_le_choose (finite_outside hs.1 I) e).trans
      (Nat.choose_le_pow _ _)
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact (SubcomplexBounds.augFaceCount_succ_le_of_homeomorph_sphere
      hs.1 hs.2.some (outside_le K I) (by omega)).trans
      (Nat.mul_le_mul (Nat.sub_le _ _) ih)

/-- **General sphere bound**, a finite form of Lemma 3.3 and Corollary 3.5
of arXiv:2608.05568. With `s` vertices outside an independent set, the number
of vertices in the set is at most `2(d+2)^(d−m) s^m`, for sphere dimension
`d` and `m = ⌊(d+1)/2⌋`. -/
theorem Independent.card_le_pow (hi : Independent K I)
    (hs : Triangulates K (d + 1)) (hd : 1 ≤ d) :
    #I ≤ 2 * (d + 2) ^ (d - (d + 1) / 2) * (K.faceCount 0 - #I) ^ ((d + 1) / 2) := by
  have hu := hi.card_le_twice_ridges hd
    (isEulerianSphere_of_homeomorph_sphere hs.1 hs.2.some)
    (isPure_of_homeomorph_sphere hs.1 hs.2.some)
  have hb := face_bound hs (m := (d + 1) / 2) (by omega) (by omega) I (d - (d + 1) / 2)
  rw [Nat.add_sub_of_le (by omega : (d + 1) / 2 ≤ d)] at hb
  rw [← hi.vertex_count hs.1, Nat.add_sub_cancel, mul_assoc]
  exact hu.trans (Nat.mul_le_mul_left _ hb)

end TopComb.SphereIndependence
