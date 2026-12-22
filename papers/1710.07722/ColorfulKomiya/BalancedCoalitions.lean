module

public import ColorfulKomiya.SimplexFaces

/-!
# Closed KKMS covers of a simplex

Shapley's KKMS theorem in *On balanced games without side payments* (1973) gives
a balanced family of coalitions whose closed sets intersect. The colorful version
of Shih and Lee is recalled in Section 3 of arXiv:1710.07722.

A coalition is a nonempty set of players. A family is balanced if it admits
positive weights making the sum over the coalitions containing any given player
equal to one. One can choose such a family with at most as many coalitions as players.
-/

@[expose] public section

noncomputable section

open Set Finset

namespace ColorfulKomiya

variable {k : ℕ}

/-- The KKMS covering condition. The face spanned by a nonempty set of players
`S` is covered by the sets indexed by nonempty subsets of `S`. -/
def IsKKMSCover (A : Finset (Fin (k + 1)) → Set (SE k)) : Prop :=
  ∀ S, S.Nonempty → ∀ x ∈ faceOf S, ∃ T, T.Nonempty ∧ T ⊆ S ∧ x ∈ A T

/-- The colorful KKMS theorem of Shih and Lee, as stated in Section 3 of
arXiv:1710.07722, for closed sets. The selected coalitions have a common
point in their sets. Their barycenters span the simplex barycenter convexly. -/
theorem colorful_closed_kkms
    (A : Fin (k + 1) → Finset (Fin (k + 1)) → Set (SE k))
    (hc : ∀ i T, T.Nonempty → IsClosed (A i T)) (hcov : ∀ i, IsKKMSCover (A i)) :
    ∃ (x : SE k) (T : Fin (k + 1) → Finset (Fin (k + 1))) (lam : Fin (k + 1) → ℝ),
      x ∈ simplexP k ∧ (∀ i, (T i).Nonempty ∧ x ∈ A i (T i)) ∧
      (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      ∑ i, lam i • faceBarycenter (T i) = fun _ => 1 / (k + 1 : ℝ) := by
  classical
  let B (i : Fin (k + 1)) (σ : Face (simplexP k)) : Set (SE k) :=
    {x | x ∈ simplexP k ∧ ∃ T, T.Nonempty ∧ σ.1 = faceOf T ∧ x ∈ A i T}
  have hclosed (i : Fin (k + 1)) (σ : Face (simplexP k)) : IsClosed (B i σ) := by
    by_cases h : ∃ T, T.Nonempty ∧ σ.1 = faceOf T
    · obtain ⟨T, hT, he⟩ := h
      have hB : B i σ = simplexP k ∩ A i T := by
        ext x
        refine ⟨?_, fun hx => ⟨hx.1, T, hT, he, hx.2⟩⟩
        rintro ⟨hx, U, _, hu, hxU⟩
        have : U = T := faceOf_injective (hu.symm.trans he)
        exact ⟨hx, this ▸ hxU⟩
      rw [hB]
      exact isPolytope_simplexP.isCompact.isClosed.inter (hc i T hT)
    · have hB : B i σ = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨_, T, hT, he, _⟩
        exact h ⟨T, hT, he⟩
      rw [hB]
      exact isClosed_empty
  have hcover (i : Fin (k + 1)) (σ : Face (simplexP k)) :
      σ.1 ⊆ ⋃ (τ : Face (simplexP k)) (_ : τ.1 ⊆ σ.1), B i τ := by
    intro x hxσ
    have hx : x ∈ simplexP k := σ.2.1.subset hxσ
    let S := Finset.univ.filter fun j => 0 < x j
    have hS : S.Nonempty := by
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.2.trans_ne one_ne_zero)
      exact ⟨j, mem_filter.mpr ⟨mem_univ j, lt_of_le_of_ne (hx.1 j) hj.symm⟩⟩
    have hxs : x ∈ faceOf S := by
      refine ⟨hx, fun j hj => le_antisymm (not_lt.mp ?_) (hx.1 j)⟩
      exact fun h => hj (mem_filter.mpr ⟨mem_univ j, h⟩)
    obtain ⟨T, hT, hTS, hxT⟩ := hcov i S hS x hxs
    have hsub : faceOf T ⊆ σ.1 :=
      faceOf_subset σ.2.1 hxσ fun j hj => (mem_filter.mp (hTS hj)).2
    exact mem_iUnion₂.mpr ⟨faceOfFace hT, hsub, hx, T, hT, rfl, hxT⟩
  have hctr : bary (Finset.univ : Finset (Fin (k + 1))) ∈ simplexP k :=
    (bary_mem_faceOf Finset.univ_nonempty).1
  obtain ⟨σ, hconv, x, hx⟩ := TopComb.Polytope.colorful_komiya
    isPolytope_simplexP affineDim_simplexP_le
    (fun _ => simplexFacePoint) (fun _ => simplexFacePoint_mem) B hclosed hcover hctr
  rw [mem_iInter] at hx
  choose T hT hσ hxT using fun i => (hx i).2
  have hrange : (range fun i => simplexFacePoint (σ i)) = range fun i => bary (T i) := by
    simp only [simplexFacePoint_of_eq (hT _) (hσ _)]
  rw [hrange, convexHull_range_eq_exists_affineCombination] at hconv
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hconv
  refine ⟨x, T, fun i => if i ∈ s then w i else 0, (hx 0).1,
    fun i => ⟨hT i, hxT i⟩, fun i => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [hw0 i hi, le_rfl]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, hw1]
  · have hsum : ∑ i, (if i ∈ s then w i else 0) • bary (T i) = bary Finset.univ := by
      rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h := congrArg coords hsum
    rw [coords_sum] at h
    simp only [coords_smul] at h
    rw [show coords (bary (Finset.univ : Finset (Fin (k + 1)))) = fun _ => 1 / (k + 1 : ℝ) by
      funext j; simp [coords, bary, faceBarycenter]] at h
    exact h

/-- Shapley's KKMS theorem for closed sets, in terms of coalition weights.
Positive weight implies that the coalition is nonempty and its set contains `x`.
The sum of the weights through each player is one. -/
theorem closed_kkms (A : Finset (Fin (k + 1)) → Set (SE k))
    (hc : ∀ T, T.Nonempty → IsClosed (A T)) (hcov : IsKKMSCover A) :
    ∃ (x : SE k) (w : Finset (Fin (k + 1)) → ℝ),
      x ∈ simplexP k ∧ (∀ T, 0 ≤ w T) ∧
      (∀ T, 0 < w T → T.Nonempty ∧ x ∈ A T) ∧
      (∀ j : Fin (k + 1), ∑ T : Finset (Fin (k + 1)) with j ∈ T, w T = 1) ∧
      (Finset.univ.filter fun T => 0 < w T).card ≤ k + 1 := by
  classical
  obtain ⟨x, T, lam, hx, hT, hlam, -, hbal⟩ :=
    colorful_closed_kkms (fun _ => A) (fun _ => hc) (fun _ => hcov)
  let μ (i : Fin (k + 1)) : ℝ := (k + 1) * lam i / (T i).card
  let w (U : Finset (Fin (k + 1))) := ∑ i with T i = U, μ i
  have hw (U) (h : 0 < w U) : U ∈ Finset.univ.image T := by
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    exact mem_image.mpr ⟨i, mem_univ i, (mem_filter.mp hi).2⟩
  refine ⟨x, w, hx, fun U => ?_, fun U hU => ?_, fun j => ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (by positivity) (hlam i))
      (by positivity)
  · obtain ⟨i, -, rfl⟩ := mem_image.mp (hw U hU)
    exact hT i
  · have hload := (isPerfectFracMatching_of_balanced_simplex T hlam hbal).2 j (Set.mem_univ _)
    rw [vertexLoad_familyWeight] at hload
    simp only [Finset.mem_coe] at hload
    let s := Finset.univ.filter fun i => j ∈ T i
    let t := Finset.univ.filter fun U : Finset (Fin (k + 1)) => j ∈ U
    have hm : ∀ i ∈ s, T i ∈ t :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    refine Eq.trans ?_ ((Finset.sum_fiberwise_of_maps_to hm μ).trans hload)
    refine Finset.sum_congr rfl fun U hU => ?_
    unfold w
    congr 1
    ext i
    simp only [s, mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => ⟨hi.symm ▸ (mem_filter.mp hU).2, hi⟩, And.right⟩
  · have hsub : (Finset.univ.filter fun U => 0 < w U) ⊆ Finset.univ.image T :=
      fun U hU => hw U (mem_filter.mp hU).2
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Shapley's KKMS theorem for closed sets, with the balanced subfamily `C`
of size at most `k + 1` and strictly positive weights on `C`. The size bound is an addition
proved here by passing to a minimal balanced subfamily. -/
theorem closed_kkms_balanced_subfamily (A : Finset (Fin (k + 1)) → Set (SE k))
    (hc : ∀ T, T.Nonempty → IsClosed (A T)) (hcov : IsKKMSCover A) :
    ∃ (C : Finset (Finset (Fin (k + 1)))) (w : Finset (Fin (k + 1)) → ℝ) (x : SE k),
      C.Nonempty ∧ C.card ≤ k + 1 ∧ x ∈ simplexP k ∧
      (∀ T ∈ C, T.Nonempty ∧ 0 < w T ∧ x ∈ A T) ∧
      ∀ j : Fin (k + 1), ∑ T ∈ C with j ∈ T, w T = 1 := by
  obtain ⟨x, w, hx, hw, hxw, hload, hcard⟩ := closed_kkms A hc hcov
  let C := Finset.univ.filter fun T => 0 < w T
  have hsum (j : Fin (k + 1)) : ∑ T ∈ C with j ∈ T, w T = 1 := by
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ C))
      ?_) (hload j)
    intro T hT hn
    have h : ¬ 0 < w T := fun hp =>
      hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ T, hp⟩, (mem_filter.mp hT).2⟩)
    exact le_antisymm (not_lt.mp h) (hw T)
  obtain ⟨T, hT⟩ := Finset.nonempty_of_sum_ne_zero ((hsum 0).trans_ne one_ne_zero)
  refine ⟨C, w, x, ⟨T, (mem_filter.mp hT).1⟩, hcard, hx, fun U hU => ?_, hsum⟩
  have hp := (mem_filter.mp hU).2
  exact ⟨(hxw U hp).1, hp, (hxw U hp).2⟩

end ColorfulKomiya
