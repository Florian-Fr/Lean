module

public import TopComb.SphereIndependence.Join

/-!
# Joins of cycles and edge subdivisions

A cycle with `t` edges gives `t` separated edges or, by subdividing all of
them, `t` independent vertices in a cycle of length `2t`. Their joins give
the two kinds of examples used in Sections 3 and 4 of arXiv:2608.05568.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.FaceNumbers

namespace TopComb.SphereIndependence

variable {K : PreAbstractSimplicialComplex ℕ} {d m n r k t : ℕ} {flag : Bool}

/-- The boundary of a segment with one selected vertex. -/
theorem supports_zeroSphere : Supports 1 2 1 1 := by
  intro E
  obtain ⟨v, hv⟩ := E.finite_toSet.exists_notMem
  obtain ⟨w, hw⟩ := (insert v E).finite_toSet.exists_notMem
  have hne : v ≠ w := fun e => hw (mem_insert.2 (.inl e.symm))
  let F : Finset ℕ := {v, w}
  have hF : #F = 2 := card_pair hne
  have hmem (x) : {x} ∈ simplexBoundary F ↔ x ∈ F := by
    rw [mem_simplexBoundary]
    exact ⟨fun h => singleton_subset_iff.1 h.2.subset, fun h =>
      ⟨singleton_nonempty _, Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 h, fun he =>
        absurd (congrArg Finset.card he) (by simp [hF])⟩⟩⟩
  refine ⟨simplexBoundary F, isCombinatorialSphere_simplexBoundary hF,
    fun x hx h => ?_, ?_, ?_, {{v}}, ⟨?_, ?_, ?_⟩, card_singleton _⟩
  · rcases mem_insert.1 ((hmem x).1 h) with rfl | he
    · exact hv hx
    exact hw (mem_insert_of_mem (mem_singleton.1 he ▸ hx))
  · refine isFlag_iff.2 fun a ha h => ?_
    have hs : a ⊆ F := fun x hx => (hmem x).1
      (h (singleton_nonempty _) (singleton_subset_iff.2 hx) (by simp))
    exact h ha Subset.rfl ((card_le_card hs).trans_eq hF)
  · have he : Rigidity.vertices (simplexBoundary F) = (F : Set ℕ) := Set.ext hmem
    rw [← Rigidity.ncard_vertices, he, Set.ncard_coe_finset, hF]
  · intro a ha
    rw [mem_singleton.1 ha]
    exact (hmem v).2 (mem_insert_self _ _)
  · simp
  · simp

private theorem cycle_edges (h : K.IsCombinatorialSphere 1) :
    ∃ A, Separated K A 2 ∧ #A = K.faceCount 0 := by
  have h₀ := (isEulerianSphere_of_isCombinatorialSphere h).hNumber_sub_eq (k := 0) (by decide)
  rw [hNumber_eq_sum (by decide), hNumber_eq_sum (by decide)] at h₀
  norm_num [sum_range_succ, Nat.choose, augFaceCount_succ] at h₀
  have hc : K.faceCount 1 = K.faceCount 0 := by omega
  let A := h.finite_faces.toFinset.filter fun a => #a = 2
  have hm (a) : a ∈ A ↔ a ∈ K ∧ #a = 2 := by
    rw [mem_filter, Set.Finite.mem_toFinset]
    rfl
  refine ⟨A, ⟨fun a ha => ((hm a).1 ha).1, fun a ha => ((hm a).1 ha).2, ?_⟩, ?_⟩
  · intro a ha b hb hn hu
    have hle := h.isPure.card_le hu
    exact hn ((eq_of_subset_of_card_le subset_union_left (hle.trans_eq ((hm a).1 ha).2.symm))
      |>.trans (eq_of_subset_of_card_le subset_union_right
        (hle.trans_eq ((hm b).1 hb).2.symm)).symm)
  rw [← hc, faceCount_def, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext hm)

/-- A flag triangulation of the circle with all `t` edges selected. -/
theorem supports_cycle_edges (ht : 4 ≤ t) : Supports 2 t t 2 := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro E
    obtain ⟨K, hK, hE, hf, hn, _⟩ :=
      supports_zeroSphere.join supports_zeroSphere (by decide) (by decide) false E
    obtain ⟨A, hA, h⟩ := cycle_edges hK
    exact ⟨K, hK, hE, hf, hn, A, hA, h.trans hn⟩
  | succ t ht ih =>
    intro E
    obtain ⟨K, hK, hE, hf, hn, A, hA, ha⟩ := ih E
    obtain ⟨L, hL, he, hg, hm, _⟩ := hA.subdivide (flag := true) (r := 1)
      hK hE le_rfl (fun _ => hf) (fun _ => rfl) (by omega)
    obtain ⟨B, hB, h⟩ := cycle_edges hL
    exact ⟨L, hL, he, hg rfl, by omega, B, hB, by omega⟩

/-- Subdividing all edges of a cycle gives a cycle with every other vertex selected. -/
theorem supports_cycle_vertices (ht : 4 ≤ t) : Supports 2 (2 * t) t 1 := by
  intro E
  obtain ⟨K, hK, hE, hf, hn, A, hA, ha⟩ := supports_cycle_edges ht E
  obtain ⟨L, hL, he, hg, hm, I, hI, hi⟩ := hA.subdivide (flag := true) (r := t)
    hK hE le_rfl (fun _ => hf) (fun _ => rfl) ha.ge
  let f := fun x : ℕ => ({x} : Finset ℕ)
  refine ⟨L, hL, he, hg rfl, by omega, I.image f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    exact hI.mem x hx
  · intro a h
    obtain ⟨x, _, rfl⟩ := mem_image.1 h
    exact card_singleton _
  · intro a h b h' hn'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h'
    simpa [f] using hI.nonedge x hx y hy (fun he => hn' (congrArg f he))
  rw [card_image_of_injective _ (show Function.Injective f from singleton_injective), hi]

/-- The join of `m` cycles has `t^m` facets, all available for subdivision. -/
theorem supports_join_cycles (ht : 4 ≤ t) (hm : 1 ≤ m) :
    Supports (2 * m) (m * t) (t ^ m) (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using supports_cycle_edges ht
  | succ m hm ih =>
    simpa [Nat.mul_succ, Nat.succ_mul, pow_succ] using
      ih.join (supports_cycle_edges ht) (by omega) (by decide) false

/-- The general lower-bound construction of Lemma 3.2 of arXiv:2608.05568 with
joins of cycles and, for odd `d`, one suspension. -/
theorem supports_facets (ht : 4 ≤ t) (hd : 4 ≤ d) :
    Supports d (d / 2 * t + 2 * (d % 2)) (t ^ (d / 2)) d := by
  obtain ⟨m, hm, rfl | rfl⟩ :
      ∃ m : ℕ, 1 ≤ m ∧ (d = 2 * m ∨ d = 2 * m + 1) := ⟨d / 2, by omega, by omega⟩
  · simpa [show 2 * m % 2 = 0 by omega] using supports_join_cycles ht hm
  rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega]
  simpa using (supports_join_cycles ht hm).join supports_zeroSphere (by omega) (by decide) false

/-- The flag construction of Lemma 4.2 of arXiv:2608.05568 with two cycles
of length `2t`. Their selected vertices give `t^2` separated edges in the join. -/
theorem supports_cross_edges (ht : 4 ≤ t) (hd : 4 ≤ d) :
    Supports d (4 * t + 2 * (d - 4)) (t ^ 2) 2 := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [show 4 * t + 2 * (4 - 4) = 2 * t + 2 * t by omega, pow_two]
    exact (supports_cycle_vertices ht).join (supports_cycle_vertices ht)
      (by decide) (by decide) false
  | succ d hd ih =>
    rw [show 4 * t + 2 * (d + 1 - 4) = 4 * t + 2 * (d - 4) + 2 by omega]
    exact ih.join supports_zeroSphere (by omega) (by decide) true

/-- A partial subdivision realizes every size from the base vertex count
to the count after subdividing all selected faces. -/
theorem Supports.realize (h : Supports d n r k) (hd : 0 < d) (hk : 2 ≤ k)
    (hf : flag = true → k = 2) (hm : n ≤ m) (hm' : m ≤ n + r) :
    m - n ∈ sizes flag d m := by
  obtain ⟨K, hK, hE, hfK, hn, A, hA, ha⟩ := h ∅
  obtain ⟨L, hL, _, hfL, hcount, I, hi, hc⟩ := hA.subdivide (r := m - n)
    hK hE hk (fun _ => hfK) hf (by omega)
  refine ⟨L, ⟨hL.finite_faces, ?_⟩, hfL, by omega, I, hi, hc⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact nonempty_homeomorph_sphere_of_isCombinatorialSphere hL

end TopComb.SphereIndependence
