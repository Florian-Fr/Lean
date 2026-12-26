module

public import TopComb.Embedding.ProjectiveComplexes
public import TopComb.MonomialIdeals.EagonReiner

/-!
# The dependence on the characteristic: the projective plane with six vertices

Let `K` be the triangulation of the real projective plane with six vertices, given by the ten
triangles of `TopComb.Embedding.rp2SixFacets`.

* `TopComb.MonomialIdeals.ringIsCohenMacaulay_projectivePlaneSix_iff`: the face ring `k[K]` over a
  field `k` is Cohen–Macaulay if and only if the characteristic of `k` is not `2`.
* `TopComb.MonomialIdeals.hasLinearResolution_projectivePlaneSix_iff`: the face ideal of `K` has a
  linear resolution over `k` if and only if the characteristic of `k` is not `2`.
* `TopComb.MonomialIdeals.bettiNumber_projectivePlaneSix_ne_zero_iff`: the Betti number
  `β_{3,(1,…,1)}` of `k[K]` is not zero if and only if the characteristic of `k` is `2`. The Betti
  numbers of a squarefree monomial ideal therefore depend on the characteristic of the field.

The proof reduces the homology of `K` in degree one to the homology in degree two, because `K` is
its own Alexander dual. A cycle on the ten triangles is determined by one coefficient `c`, and it
satisfies `c = -c`.

## References

* G. A. Reisner, *Cohen–Macaulay quotients of polynomial rings*, Adv. Math. 21 (1976).
* C. A. Francisco, J. Mermin and J. Schweig, *A survey of Stanley–Reisner theory*.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.SetChain TopComb.FaceRing TopComb.Embedding
open PreAbstractSimplicialComplex

namespace TopComb.MonomialIdeals

/-- The triangulation of the real projective plane with six vertices. -/
def projectivePlaneSix : PreAbstractSimplicialComplex (Fin 6) where
  faces := {s | s.Nonempty ∧ facetFace rp2SixFacets s}
  isRelLowerSet_faces := fun {_} ⟨h, t, ht, hs⟩ =>
    ⟨h, fun _ hτ hτ0 => ⟨hτ0, t, ht, hτ.trans hs⟩⟩

theorem mem_projectivePlaneSix {s : Finset (Fin 6)} :
    s ∈ projectivePlaneSix ↔ s.Nonempty ∧ facetFace rp2SixFacets s := Iff.rfl

theorem mem_augFaces_projectivePlaneSix {s : Finset (Fin 6)} :
    s ∈ augFaces projectivePlaneSix ↔ facetFace rp2SixFacets s := by
  rw [mem_augFaces, mem_projectivePlaneSix]
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact iff_of_true (.inl rfl) (by decide)
  · rw [or_iff_right h.ne_empty, and_iff_right h]

theorem univ_notMem_projectivePlaneSix : univ ∉ projectivePlaneSix := fun h =>
  absurd h.2 (by decide)

/-- The complex is its own Alexander dual. -/
theorem alexanderDual_projectivePlaneSix :
    projectivePlaneSix.alexanderDual = projectivePlaneSix := by
  refine SetLike.ext fun s => ?_
  rw [mem_alexanderDual_compl_iff, mem_projectivePlaneSix, mem_projectivePlaneSix,
    rp2Six_complementarity s, not_and]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ⟨?_, fun _ => h⟩⟩
  · exact h.2 (nonempty_iff_ne_empty.mpr fun h' => h.1 ((compl_eq_empty_iff s).mp h'))
  · rintro rfl
    exact h (by decide)

variable {k : Type*} [Field k]

/-! ### Cycles on the triangles -/

/-- The coefficients of a cycle at the two triangles that contain an edge. -/
theorem edge_relation {z : Finset (Fin 6) →₀ k}
    (hz : SetChain.supp k (augFaces projectivePlaneSix) 3 z)
    (hz0 : bd k z = 0) (e : Finset (Fin 6)) (u v : Fin 6) (p q : ℕ) {s t : Finset (Fin 6)}
    (h : u ≠ v ∧ u ∉ e ∧ v ∉ e ∧ insert u e = s ∧ insert v e = t ∧ pos s u = p ∧ pos t v = q ∧
      ∀ w, w ∉ e → w ≠ u → w ≠ v → ¬ facetFace rp2SixFacets (insert w e)) :
    (-1) ^ p * z s + (-1) ^ q * z t = 0 := by
  obtain ⟨huv, hu, hv, rfl, rfl, rfl, rfl, hw⟩ := h
  have h1 := DFunLike.congr_fun hz0 e
  rw [bd_apply, ← Finset.sum_subset (s₁ := {u, v}) (fun x hx => ?_) (fun w hw1 hw2 => ?_),
    Finset.sum_pair huv] at h1
  · exact h1
  · rcases mem_insert.mp hx with rfl | hx
    · exact mem_sdiff.mpr ⟨mem_univ _, hu⟩
    · obtain rfl := mem_singleton.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _, hv⟩
  · rw [mem_insert, mem_singleton, not_or] at hw2
    have h2 := hw w (mem_sdiff.mp hw1).2 hw2.1 hw2.2
    rw [not_not.mp (mt (fun h => mem_augFaces_projectivePlaneSix.mp (((supp_iff k).mp hz _ h).1))
      h2), mul_zero]

set_option maxRecDepth 100000 in
/-- If `2 ≠ 0` in `k`, the only cycle on the triangles is zero. -/
theorem acyc_three_projectivePlaneSix (h2 : (2 : k) ≠ 0) :
    Acyc k (augFaces projectivePlaneSix) 3 := by
  intro z hz hz0
  have e02 := edge_relation hz hz0 {0, 1} 2 5 2 2 (s := {0, 1, 2}) (t := {0, 1, 5}) (by decide)
  have e01 := edge_relation hz hz0 {0, 2} 1 3 1 2 (s := {0, 1, 2}) (t := {0, 2, 3}) (by decide)
  have e14 := edge_relation hz hz0 {0, 3} 2 4 1 2 (s := {0, 2, 3}) (t := {0, 3, 4}) (by decide)
  have e23 := edge_relation hz hz0 {0, 5} 1 4 1 1 (s := {0, 1, 5}) (t := {0, 4, 5}) (by decide)
  have e05 := edge_relation hz hz0 {1, 2} 0 4 0 2 (s := {0, 1, 2}) (t := {1, 2, 4}) (by decide)
  have e56 := edge_relation hz hz0 {1, 4} 2 3 1 1 (s := {1, 2, 4}) (t := {1, 3, 4}) (by decide)
  have e46 := edge_relation hz hz0 {3, 4} 0 1 0 0 (s := {0, 3, 4}) (t := {1, 3, 4}) (by decide)
  have e67 := edge_relation hz hz0 {1, 3} 4 5 2 2 (s := {1, 3, 4}) (t := {1, 3, 5}) (by decide)
  have e18 := edge_relation hz hz0 {2, 3} 0 5 0 2 (s := {0, 2, 3}) (t := {2, 3, 5}) (by decide)
  have e39 := edge_relation hz hz0 {4, 5} 0 2 0 0 (s := {0, 4, 5}) (t := {2, 4, 5}) (by decide)
  have c0 : z {0, 1, 2} = 0 := (mul_eq_zero.mp (by
    linear_combination e05 + e56 + e46 - e01 - e14 : (2 : k) * z {0, 1, 2} = 0)).resolve_left h2
  have c1 : z {0, 2, 3} = 0 := by linear_combination e01 + c0
  have c2 : z {0, 1, 5} = 0 := by linear_combination e02 - c0
  have c3 : z {0, 4, 5} = 0 := by linear_combination -e23 - c2
  have c4 : z {0, 3, 4} = 0 := by linear_combination e14 + c1
  have c5 : z {1, 2, 4} = 0 := by linear_combination e05 - c0
  have c6 : z {1, 3, 4} = 0 := by linear_combination -e56 - c5
  have c7 : z {1, 3, 5} = 0 := by linear_combination e67 - c6
  have c8 : z {2, 3, 5} = 0 := by linear_combination e18 - c1
  have c9 : z {2, 4, 5} = 0 := by linear_combination e39 - c3
  refine ⟨0, SetChain.supp_zero k _ _, ?_⟩
  rw [map_zero]
  ext s
  by_contra hs
  obtain ⟨h3, h4⟩ := (supp_iff k).mp hz s (Ne.symm hs)
  obtain ⟨t, ht, hst⟩ := mem_augFaces_projectivePlaneSix.mp h3
  have h5 : ∀ t ∈ rp2SixFacets, t.card = 3 := by decide
  obtain rfl := eq_of_subset_of_card_le hst (by rw [h4, h5 t ht])
  simp only [rp2SixFacets, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hs (by first
      | exact c0.symm | exact c1.symm | exact c2.symm | exact c3.symm | exact c4.symm
      | exact c5.symm | exact c6.symm | exact c7.symm | exact c8.symm | exact c9.symm)

set_option maxRecDepth 100000 in
theorem even_card_filter_facets : ∀ e : Finset (Fin 6),
    Even ((univ \ e).filter fun v => insert v e ∈ rp2SixFacets).card := by decide

/-- If `2 = 0` in `k`, the sum of all triangles is a cycle. -/
theorem not_acyc_three_projectivePlaneSix (h2 : (2 : k) = 0) :
    ¬ Acyc k (augFaces projectivePlaneSix) 3 := by
  intro hA
  let z : Finset (Fin 6) →₀ k :=
    Finsupp.equivFunOnFinite.symm fun s => if s ∈ rp2SixFacets then 1 else 0
  have hzs : ∀ s, z s = if s ∈ rp2SixFacets then 1 else 0 := fun _ => rfl
  have h1 : (-1 : k) = 1 := by linear_combination -h2
  have h5 : ∀ t ∈ rp2SixFacets, t.card = 3 := by decide
  have hz : SetChain.supp k (augFaces projectivePlaneSix) 3 z := (supp_iff k).mpr fun s hs => by
    have hs' : s ∈ rp2SixFacets := by
      by_contra h
      exact hs (by rw [hzs, ite_eq_right h])
    exact ⟨mem_augFaces_projectivePlaneSix.mpr ⟨s, hs', Subset.rfl⟩, h5 s hs'⟩
  have hz0 : bd k z = 0 := by
    ext e
    rw [bd_apply, Finset.sum_congr rfl fun v _ => by rw [sgn, h1, one_pow, one_mul, hzs],
      Finset.sum_boole]
    obtain ⟨n, hn⟩ := even_card_filter_facets e
    rw [hn, Nat.cast_add, ← two_mul, h2, zero_mul]
    rfl
  obtain ⟨y, hy, hyz⟩ := hA z hz hz0
  have hy0 : y = 0 := by
    ext s
    by_contra hs
    obtain ⟨h3, h4⟩ := (supp_iff k).mp hy s hs
    obtain ⟨t, ht, hst⟩ := mem_augFaces_projectivePlaneSix.mp h3
    have h6 := card_le_card hst
    rw [h4, h5 t ht] at h6
    omega
  have h3 := DFunLike.congr_fun hyz {0, 1, 2}
  rw [hy0, map_zero, hzs, ite_eq_left (by decide)] at h3
  exact zero_ne_one h3

/-- The reduced homology in degree one vanishes if and only if `2 ≠ 0` in `k`. -/
theorem acyc_two_projectivePlaneSix_iff :
    Acyc k (augFaces projectivePlaneSix) 2 ↔ (2 : k) ≠ 0 := by
  have h1 := Leray.acyc_dualOn_iff (K := k) (U := univ) (X := augFaces projectivePlaneSix)
    (fun s _ => subset_univ s) (m := 2) (n := 3) (by simp)
  rw [dualOn_univ_augFaces univ_notMem_projectivePlaneSix, alexanderDual_projectivePlaneSix] at h1
  rw [h1]
  exact ⟨fun h h2 => not_acyc_three_projectivePlaneSix h2 h, acyc_three_projectivePlaneSix⟩

/-! ### The face ring -/

/-- The link of a face with at most two vertices has a vertex. -/
theorem exists_link_vertex_projectivePlaneSix : ∀ σ : Finset (Fin 6), facetFace rp2SixFacets σ →
    σ.card ≤ 2 → ∃ v, v ∉ σ ∧ facetFace rp2SixFacets ({v} ∪ σ) := by
  decide

/-- Two vertices of the link of a face with at most one vertex are joined by a path of length two.
-/
theorem exists_link_path_projectivePlaneSix : ∀ σ : Finset (Fin 6), σ.card ≤ 1 →
    ∀ a, a ∉ σ ∧ facetFace rp2SixFacets ({a} ∪ σ) → ∀ b, b ∉ σ ∧ facetFace rp2SixFacets ({b} ∪ σ) →
      ∃ c, c ∉ σ ∧ facetFace rp2SixFacets ({a, c} ∪ σ) ∧ facetFace rp2SixFacets ({c, b} ∪ σ) := by
  decide

theorem isCohenMacaulay_projectivePlaneSix_iff :
    IsCohenMacaulay k projectivePlaneSix ↔ (2 : k) ≠ 0 := by
  constructor
  · intro h
    have h1 := (h.isAcyclicBelow (τ := {0, 1, 2}) ⟨by decide, by decide⟩)
    exact acyc_two_projectivePlaneSix_iff.mp (isAcyclicBelow_iff.mp h1 2 (by decide))
  · intro h2 σ hσ τ hτ
    rw [isAcyclicBelow_iff]
    intro j hj
    have hmem : ∀ ρ, ρ ∈ augFaces (link projectivePlaneSix σ) ↔
        Disjoint ρ σ ∧ facetFace rp2SixFacets (ρ ∪ σ) := fun ρ => by
      rw [mem_augFaces_link hσ, mem_augFaces_projectivePlaneSix]
    have hσ' := mem_augFaces_projectivePlaneSix.mp hσ
    obtain ⟨hdisj, t, ht, hτt⟩ := (hmem τ).mp (.inr hτ)
    have h5 : ∀ t ∈ rp2SixFacets, t.card = 3 := by decide
    have hcard := card_le_card hτt
    rw [card_union_of_disjoint hdisj, h5 t ht] at hcard
    obtain ⟨r, hr, hr'⟩ := exists_link_vertex_projectivePlaneSix σ hσ' (by omega)
    match j, hj with
    | 0, _ =>
      exact acyc_zero_iff.mpr fun _ => ⟨r, (hmem _).mpr ⟨disjoint_singleton_left.mpr hr, hr'⟩⟩
    | 1, _ =>
      refine acyc_one_of_reach k (r := r) fun v hv => ?_
      obtain ⟨hv1, hv2⟩ := (hmem _).mp hv
      obtain ⟨c, hc, hrc, hcv⟩ := exists_link_path_projectivePlaneSix σ (by omega)
        r ⟨hr, hr'⟩ v ⟨disjoint_singleton_left.mp hv1, hv2⟩
      refine .tail (.single ((hmem _).mpr ⟨?_, hrc⟩)) ((hmem _).mpr ⟨?_, hcv⟩)
      · exact disjoint_insert_left.mpr ⟨hr, disjoint_singleton_left.mpr hc⟩
      · exact disjoint_insert_left.mpr ⟨hc, hv1⟩
    | 2, _ =>
      obtain rfl : σ = ∅ := card_eq_zero.mp (by omega)
      rw [link_empty]
      exact acyc_two_projectivePlaneSix_iff.mpr h2
    | j + 3, _ => omega

theorem ringChar_ne_two_iff : ringChar k ≠ 2 ↔ (2 : k) ≠ 0 := by
  refine ⟨Ring.two_ne_zero, fun h h' => h ?_⟩
  have h1 := ringChar.Nat.cast_ringChar (R := k)
  rwa [h', Nat.cast_ofNat] at h1

variable (k) in
/-- **The theorem of Reisner on the dependence on the characteristic.** The face ring of the
projective plane with six vertices over the field `k` is Cohen–Macaulay if and only if the
characteristic of `k` is not `2`. -/
theorem ringIsCohenMacaulay_projectivePlaneSix_iff :
    TauCeti.Ring.IsCohenMacaulay (projectivePlaneSix.StanleyReisnerRing k) ↔ ringChar k ≠ 2 := by
  rw [ringIsCohenMacaulay_stanleyReisnerRing_iff, isCohenMacaulay_projectivePlaneSix_iff,
    ringChar_ne_two_iff]

variable (k) in
/-- The face ideal of the projective plane with six vertices has a linear resolution over `k` if and
only if the characteristic of `k` is not `2`. -/
theorem hasLinearResolution_projectivePlaneSix_iff :
    (∃ d, HasLinearResolution (idealPiece (stanleyReisnerIdeal k projectivePlaneSix.faceIdeal)) d) ↔
      ringChar k ≠ 2 := by
  rw [hasLinearResolution_faceIdeal_iff univ_notMem_projectivePlaneSix,
    alexanderDual_projectivePlaneSix, isCohenMacaulay_projectivePlaneSix_iff, ringChar_ne_two_iff]

variable (k) in
/-- **The Betti numbers depend on the characteristic.** The Betti number `β_{3,(1,…,1)}` of the face
ring of the projective plane with six vertices over `k` is not zero if and only if the
characteristic of `k` is `2`. -/
theorem bettiNumber_projectivePlaneSix_ne_zero_iff :
    bettiNumber (ringQuotPiece (stanleyReisnerIdeal k projectivePlaneSix.faceIdeal)) 3
      (faceExp univ) ≠ 0 ↔ ringChar k = 2 := by
  have h1 : restrictFaces projectivePlaneSix univ = augFaces projectivePlaneSix :=
    Set.ext fun s => ⟨fun h => h.1, fun h => ⟨h, subset_univ s⟩⟩
  rw [bettiNumber_faceRing _ (by decide), h1, Ne, finrank_homologyOfCard_eq_zero_iff, not_iff_comm,
    ← Ne, ringChar_ne_two_iff]
  exact ⟨acyc_three_projectivePlaneSix, fun h h2 => not_acyc_three_projectivePlaneSix h2 h⟩

end TopComb.MonomialIdeals
