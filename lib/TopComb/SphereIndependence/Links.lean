module

public import TopComb.SphereIndependence.Basic
public import TopComb.NearlyNeighborly.Polytopality
public import TopComb.FlagPseudomanifolds.Connectivity
public import TopComb.Rigidity.LowerBound

/-!
# Vertex links and independent sets in flag spheres

For `d = 4, 5` the Dehn–Sommerville formula for the number of facets bounds the
number of edges left after deleting independent vertices. In dimension four the
estimate on the three-dimensional vertex links uses only their minimum degree.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.Rigidity TopComb.FlagPseudomanifolds TopComb.NearlyNeighborly

namespace TopComb.SphereIndependence

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {I : Finset ι} {d : ℕ}

/-- Each face either avoids the independent set or contains exactly one of its
vertices. This gives the face decomposition in Lemma 3.3 of arXiv:2608.05568. -/
theorem Independent.decomposition (hi : Independent K I) (hK : K.faces.Finite) (j : ℕ) :
    K.faceCount j = (outside K I).faceCount j +
      ∑ v ∈ I, (link K {v}).augFaceCount j := by
  induction I using Finset.induction_on with
  | empty =>
    have h : outside K ∅ = K := SetLike.ext fun s => by simp [mem_outside]
    rw [h, sum_empty, Nat.add_zero]
  | @insert v I hv ih =>
    have hsub := subset_insert v I
    have hv' := hi.mem v (mem_insert_self v I)
    have hI : Independent K I :=
      ⟨fun u hu => hi.mem u (hsub hu), fun u hu w hw => hi.nonedge u (hsub hu) w (hsub hw)⟩
    have hl : link (outside K I) {v} = link K {v} := by
      refine SetLike.ext fun s => ?_
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact iff_of_false (fun h => ((link _ _).isRelLowerSet_faces h).1.ne_empty rfl)
          (fun h => ((link _ _).isRelLowerSet_faces h).1.ne_empty rfl)
      rw [mem_link_vertex hs, mem_link_vertex hs, mem_outside]
      refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, disjoint_left.2 fun w hw hwI => ?_⟩⟩
      exact hi.nonedge v (mem_insert_self _ _) w (hsub hwI) (fun he => hv (he ▸ hwI))
        (pair_mem h.2 (mem_insert_self _ _) hw)
    have hd := faceCount_eq_add_augFaceCount_link (finite_outside hK I)
      (v := v) ⟨hv', disjoint_singleton_left.2 hv⟩ j
    have hdel : (outside K (insert v I)).faceCount j =
        {s | (s ∈ outside K I ∧ v ∉ s) ∧ #s = j + 1}.ncard := by
      rw [faceCount_def]
      congr 1
      ext s
      simp only [Set.mem_ofPred_eq, mem_outside, disjoint_insert_right]
      tauto
    rw [ih hI, hd, ← hdel, hl, sum_insert hv, Nat.add_assoc]

private theorem facets_three (he : K.IsEulerianSphere 3) :
    K.faceCount 2 + 4 = 2 * K.faceCount 0 := by
  have h₀ := he.hNumber_sub_eq (k := 0) (by decide)
  have h₁ := he.hNumber_sub_eq (k := 1) (by decide)
  rw [hNumber_eq_sum (by decide), hNumber_eq_sum (by decide)] at h₀ h₁
  norm_num [sum_range_succ, Nat.choose, augFaceCount_succ] at h₀ h₁
  omega

private theorem facets_four (he : K.IsEulerianSphere 4) :
    K.faceCount 3 + K.faceCount 0 = K.faceCount 1 := by
  have h₀ := he.hNumber_sub_eq (k := 0) (by decide)
  have h₁ := he.hNumber_sub_eq (k := 1) (by decide)
  rw [hNumber_eq_sum (by decide), hNumber_eq_sum (by decide)] at h₀ h₁
  norm_num [sum_range_succ, Nat.choose, augFaceCount_succ] at h₀ h₁
  omega

private theorem facets_five (he : K.IsEulerianSphere 5) :
    K.faceCount 4 + 6 * K.faceCount 0 = 2 * K.faceCount 1 + 12 := by
  have h₀ := he.hNumber_sub_eq (k := 0) (by decide)
  have h₁ := he.hNumber_sub_eq (k := 1) (by decide)
  have h₂ := he.hNumber_sub_eq (k := 2) (by decide)
  rw [hNumber_eq_sum (by decide), hNumber_eq_sum (by decide)] at h₀ h₁ h₂
  norm_num [sum_range_succ, Nat.choose, augFaceCount_succ] at h₀ h₁ h₂
  omega

/-- Each facet of a flag complex with two facets per ridge has distinct opposite
vertices. This is the vertex case of Lemma 2.4(1) of arXiv:2608.05568. -/
theorem twice_le_vertices (he : K.IsEulerianSphere (d + 1)) (hp : K.IsPure d)
    (hf : K.IsFlag) (hne : K ≠ ⊥) (hd : 1 ≤ d) : 2 * (d + 1) ≤ K.faceCount 0 := by
  classical
  obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hne
  obtain ⟨F, hF, _, hc⟩ := isPure_iff.mp hp s hs
  have opp (v) (hv : v ∈ F) :
      ∃ w, {w} ∈ K ∧ w ∉ F ∧ {w, v} ∉ K ∧ ∀ u ∈ F, u ≠ v → {w, u} ∈ K := by
    have hr : #(F.erase v) = d := by rw [card_erase_of_mem hv, hc, Nat.add_sub_cancel]
    have hR := down hF (erase_subset v F) (card_pos.1 (hr ▸ hd))
    have hinc := encard_incidentFacets_of_isEulerianSphere he hR hr
    obtain ⟨T, hT, hne⟩ : ∃ T ∈ K.incidentFacets d (F.erase v), T ≠ F := by
      by_contra! h
      have := Set.encard_mono
        (show K.incidentFacets d (F.erase v) ⊆ {F} from fun t ht => h t ht)
      simp [hinc] at this
    obtain ⟨ht, hFT, hcT⟩ := mem_incidentFacets_iff.1 hT
    obtain ⟨w, hw, hw'⟩ := not_subset.1 (show ¬ T ⊆ F from
      fun h => hne (eq_of_subset_of_card_le h (by omega)))
    have hpair : ∀ u ∈ F, u ≠ v → {w, u} ∈ K :=
      fun u hu huv => pair_mem ht hw (hFT (mem_erase.2 ⟨huv, hu⟩))
    refine ⟨w, vertex_of_mem ht hw, hw', fun he' => ?_, hpair⟩
    have hi := insert_flag hf hF (vertex_of_mem ht hw)
      (fun u hu => (eq_or_ne u v).elim (fun h => h.symm ▸ he') (hpair u hu))
    have hle := hp.card_le hi
    rw [card_insert_of_notMem hw', hc] at hle
    omega
  have : Nonempty ι := ⟨(K.isRelLowerSet_faces hF).1.choose⟩
  choose! f hfk hfo hfn hfp using opp
  have hfI : Set.InjOn f F := by
    intro v hv w hw hvw
    by_contra hn
    exact hfn w hw (hvw ▸ hfp v hv w hw (Ne.symm hn))
  have hdj : Disjoint F (F.image f) := by
    apply disjoint_left.2
    intro v hv hv'
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv'
    exact hfo w hw hv
  have hall : ↑(F ∪ F.image f) ⊆ Rigidity.vertices K := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact vertex_of_mem hF hx
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
    exact hfk w hw
  have h := Set.ncard_le_ncard hall (finite_vertices (isEulerianSphere_iff.1 he).1)
  rwa [Set.ncard_coe_finset, card_union_of_disjoint hdj, card_image_of_injOn hfI,
    hc, ← two_mul, ncard_vertices] at h

private theorem six_le_link (he : K.IsEulerianSphere 4) (hp : K.IsPure 3)
    (hf : K.IsFlag) {v : ι} (hv : {v} ∈ K) : 6 ≤ (link K {v}).faceCount 0 := by
  apply twice_le_vertices (d := 2) (isEulerianSphere_link_vertex he hv)
    (by simpa using hp.link (σ := ({v} : Finset ι))) (flag_link hf hv) _ (by decide)
  rw [Ne, hp.link_eq_bot_iff hv]
  simp

private theorem triple_le_edges (he : K.IsEulerianSphere 4) (hp : K.IsPure 3)
    (hf : K.IsFlag) : 3 * K.faceCount 0 ≤ K.faceCount 1 := by
  have hK := (isEulerianSphere_iff.1 he).1
  have h : ∑ _ ∈ (finite_vertices hK).toFinset, 6 ≤
      ∑ v ∈ (finite_vertices hK).toFinset, (link K {v}).faceCount 0 :=
    sum_le_sum fun v hv => six_le_link he hp hf ((finite_vertices hK).mem_toFinset.1 hv)
  rw [sum_const, smul_eq_mul, card_toFinset_vertices hK, sum_faceCount_link hK] at h
  norm_num at h
  omega

/-- The edge estimate for the complement of an independent set in a flag
3-sphere in the proof of Theorem 4.7 of arXiv:2608.05568. -/
theorem Independent.edges_four (hi : Independent K I) (he : K.IsEulerianSphere 4)
    (hp : K.IsPure 3) (hf : K.IsFlag) :
    K.faceCount 0 + 2 * #I ≤ (outside K I).faceCount 1 := by
  have hK := (isEulerianSphere_iff.1 he).1
  have hl : ∑ v ∈ I, ((link K {v}).augFaceCount 1 + 2) ≤
      ∑ v ∈ I, (link K {v}).augFaceCount 3 := by
    refine sum_le_sum fun v hv => ?_
    have h₁ := six_le_link he hp hf (hi.mem v hv)
    have h₂ := facets_three (isEulerianSphere_link_vertex he (hi.mem v hv))
    rw [augFaceCount_succ, augFaceCount_succ]
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hl
  have h := facets_four he
  rw [hi.decomposition hK, hi.decomposition hK 1] at h
  omega

/-- The edge estimate for the complement of an independent set in a flag
4-sphere in the proof of Theorem 4.7 of arXiv:2608.05568. -/
theorem Independent.edges_five (hi : Independent K I) (he : K.IsEulerianSphere 5)
    (hp : K.IsPure 4) (hf : K.IsFlag) :
    3 * K.faceCount 0 ≤ (outside K I).faceCount 1 + 6 := by
  have hK := (isEulerianSphere_iff.1 he).1
  have hl : ∑ v ∈ I, 2 * (link K {v}).augFaceCount 1 ≤
      ∑ v ∈ I, (link K {v}).augFaceCount 4 := by
    refine sum_le_sum fun v hv => ?_
    have he' := isEulerianSphere_link_vertex he (hi.mem v hv)
    have hp' : (link K {v}).IsPure 3 := by simpa using hp.link (σ := ({v} : Finset ι))
    have h₁ := triple_le_edges he' hp' (flag_link hf (hi.mem v hv))
    have h₂ := facets_four he'
    rw [augFaceCount_succ, augFaceCount_succ]
    omega
  rw [← mul_sum] at hl
  have h := facets_five he
  rw [hi.decomposition hK, hi.decomposition hK 1] at h
  omega

/-- The triangle estimate for the complement in sphere dimension three,
used in Lemma 4.6 of arXiv:2608.05568. -/
theorem Independent.triangles_four (hi : Independent K I) (he : K.IsEulerianSphere 4)
    (hp : K.IsPure 3) (hf : K.IsFlag) :
    (outside K I).faceCount 2 ≤ 2 * (outside K I).faceCount 1 := by
  have hK := (isEulerianSphere_iff.1 he).1
  have hl : ∑ v ∈ I, 2 * (link K {v}).augFaceCount 1 ≤
      ∑ v ∈ I, (link K {v}).augFaceCount 2 := by
    refine sum_le_sum fun v hv => ?_
    have he' := isEulerianSphere_link_vertex he (hi.mem v hv)
    have h₁ := six_le_link he hp hf (hi.mem v hv)
    have h₂ := he'.hNumber_sub_eq (k := 1) (by decide)
    rw [hNumber_eq_sum (by decide), hNumber_eq_sum (by decide)] at h₂
    norm_num [sum_range_succ, Nat.choose, augFaceCount_succ] at h₂
    rw [augFaceCount_succ, augFaceCount_succ]
    omega
  rw [← mul_sum] at hl
  have h := faceCount_two_of_isEulerianSphere_four he
  rw [hi.decomposition hK, hi.decomposition hK 1] at h
  omega

end TopComb.SphereIndependence
