module

public import TransversalEquipartitions.Defs
public import TopComb.Convex.Gale

@[expose] public section

/-!
# Minimal Radon pairs and Gale separation

Proposition 2.1 of arXiv:2210.15423 relates minimal Radon pairs to strict linear
separations of the corresponding Gale points. Minimality forces positivity of
every barycentric coefficient on each side.
-/

noncomputable section
namespace TransversalEquipartitions

open Finset
open scoped RealInnerProductSpace

variable {n d q : ℕ} {a : Fin n → Pt d} {b : Fin n → Pt q}

/-- A finite convex combination can be indexed by the labels, including repeated points. -/
private theorem exists_weights {I : Finset (Fin n)} {z : Pt d}
    (hz : z ∈ convexHull ℝ (a '' (I : Set (Fin n)))) :
    ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i ∉ I, u i = 0) ∧
      (∑ i, u i) = 1 ∧ (∑ i, u i • a i) = z := by
  classical
  let C : Set (Pt d) := {z | ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧
    (∀ i ∉ I, u i = 0) ∧ (∑ i, u i) = 1 ∧ (∑ i, u i • a i) = z}
  apply convexHull_min (t := C) ?_ ?_ hz
  · rintro _ ⟨i, hi, rfl⟩
    refine ⟨fun j => if j = i then 1 else 0,
      fun j => by by_cases hj : j = i <;> simp [hj],
      fun j hj => by have hji : j ≠ i := fun hji => hj (hji ▸ hi); simp [hji], by simp, ?_⟩
    simp [ite_smul]
  · rintro z ⟨u, up, us, uone, ux⟩ z' ⟨v, vp, vs, vone, vx⟩ c e hc he hce
    refine ⟨fun i => c * u i + e * v i,
      fun i => add_nonneg (mul_nonneg hc (up i)) (mul_nonneg he (vp i)),
      fun i hi => by simp [us i hi, vs i hi], ?_, ?_⟩
    · simp [sum_add_distrib, ← mul_sum, uone, vone, hce]
    · simp [add_smul, sum_add_distrib, mul_smul, ← smul_sum, ux, vx]

private theorem mem_convexHull_of_weights (I : Finset (Fin n)) (u : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ u i) (hs : ∀ i ∉ I, u i = 0) (hone : ∑ i, u i = 1) :
    (∑ i, u i • a i) ∈ convexHull ℝ (a '' (I : Set (Fin n))) := by
  classical
  have hsum : ∑ i ∈ I, u i = 1 :=
    (sum_subset (subset_univ I) (fun i _ hi => hs i hi)).trans hone
  have hvec : ∑ i ∈ I, u i • a i = ∑ i, u i • a i :=
    sum_subset (subset_univ I) (fun i _ hi => by simp [hs i hi])
  simpa [centerMass, hsum, hvec] using
    I.centerMass_mem_convexHull (fun i _ => hp i) (by rw [hsum]; norm_num)
      (fun i hi => Set.mem_image_of_mem a hi)

/-- Minimality forces strictly positive weights at every vertex on each side. -/
private theorem IsMinRadonPair.exists_strict_relation {I J : Finset (Fin n)}
    (hIJ : IsMinRadonPair a I J) :
    ∃ l : Fin n → ℝ, TopComb.Gale.IsAffRel a l ∧
      (∀ i ∈ I, 0 < l i) ∧ (∀ i ∈ J, l i < 0) ∧
      ∀ i, i ∉ I → i ∉ J → l i = 0 := by
  classical
  obtain ⟨z, hzI, hzJ⟩ := hIJ.1.2
  obtain ⟨u, up, us, uone, uz⟩ := exists_weights hzI
  obtain ⟨v, vp, vs, vone, vz⟩ := exists_weights hzJ
  have upos (i : Fin n) (hi : i ∈ I) : 0 < u i := by
    by_contra hn
    have hui : u i = 0 := le_antisymm (not_lt.mp hn) (up i)
    have hs : ∀ j ∉ I.erase i, u j = 0 := by
      intro j hj
      by_cases hji : j = i
      · simpa [hji] using hui
      · exact us j (fun hjI => hj (mem_erase.mpr ⟨hji, hjI⟩))
    have hz : z ∈ convexHull ℝ (a '' (I.erase i : Set (Fin n))) :=
      uz ▸ mem_convexHull_of_weights (I.erase i) u up hs uone
    have hempty : z ∈ (∅ : Set (Pt d)) :=
      hIJ.2.1 (I.erase i) (erase_ssubset hi) ▸ ⟨hz, hzJ⟩
    exact hempty
  have vpos (i : Fin n) (hi : i ∈ J) : 0 < v i := by
    by_contra hn
    have hvi : v i = 0 := le_antisymm (not_lt.mp hn) (vp i)
    have hs : ∀ j ∉ J.erase i, v j = 0 := by
      intro j hj
      by_cases hji : j = i
      · simpa [hji] using hvi
      · exact vs j (fun hjJ => hj (mem_erase.mpr ⟨hji, hjJ⟩))
    have hz : z ∈ convexHull ℝ (a '' (J.erase i : Set (Fin n))) :=
      vz ▸ mem_convexHull_of_weights (J.erase i) v vp hs vone
    have hempty : z ∈ (∅ : Set (Pt d)) :=
      hIJ.2.2 (J.erase i) (erase_ssubset hi) ▸ ⟨hzI, hz⟩
    exact hempty
  have hdis := disjoint_left.mp hIJ.1.1
  refine ⟨u - v, ⟨by simp [sum_sub_distrib, uone, vone],
    by simp [sub_smul, sum_sub_distrib, uz, vz]⟩, ?_, ?_, ?_⟩
  · intro i hi
    simpa [vs i (fun hj => hdis hi hj)] using upos i hi
  · intro i hi
    simpa [us i (fun hj => hdis hj hi)] using vpos i hi
  · intro i hi hj
    simp [us i hi, vs i hj]

/-- Proposition 2.1(i) of arXiv:2210.15423: a minimal Radon pair gives the
strict signs of a linear functional on its Gale transform. -/
theorem proposition_2_1_i {I J : Finset (Fin n)} (h : TopComb.Gale.IsGaleDual a b)
    (hIJ : IsMinRadonPair a I J) :
    ∃ u : Pt q, (∀ j ∈ I, 0 < ⟪b j, u⟫) ∧ (∀ j ∈ J, ⟪b j, u⟫ < 0) ∧
      ∀ j, j ∉ I → j ∉ J → ⟪b j, u⟫ = 0 := by
  obtain ⟨l, hl, hI, hJ, hzero⟩ := hIJ.exists_strict_relation
  obtain ⟨u, hu⟩ := (h.affRel_iff_exists_inner l).mp hl
  exact ⟨u, by simpa only [hu] using hI,
    by simpa only [hu] using hJ, by simpa only [hu] using hzero⟩

/-- The strict positive and negative classes of an affine relation form a Radon pair. -/
theorem radonPair_of_strict_relation {I J : Finset (Fin n)} {l : Fin n → ℝ}
    (hl : TopComb.Gale.IsAffRel a l) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hp : ∀ i ∈ I, 0 < l i) (hn : ∀ i ∈ J, l i < 0)
    (hz : ∀ i, i ∉ I → i ∉ J → l i = 0) : IsRadonPair a I J := by
  classical
  have hd : Disjoint I J := disjoint_left.mpr fun i hi hj =>
    (hp i hi).not_ge (hn i hj).le
  have hsum : ∑ i ∈ I, l i + ∑ i ∈ J, l i = 0 := by
    rw [← sum_union hd]
    exact (sum_subset (subset_univ (I ∪ J)) (fun i _ hi =>
      hz i (fun h => hi (mem_union_left J h)) (fun h => hi (mem_union_right I h)))).trans hl.1
  have hvec : (∑ i ∈ I, l i • a i) + (∑ i ∈ J, l i • a i) = 0 := by
    rw [← sum_union hd]
    exact (sum_subset (subset_univ (I ∪ J)) (fun i _ hi => by
      rw [hz i (fun h => hi (mem_union_left J h)) (fun h => hi (mem_union_right I h))]
      exact zero_smul _ _)).trans hl.2
  have hpos : 0 < ∑ i ∈ I, l i := sum_pos (fun i hi => hp i hi) hI
  refine ⟨hd, I.centerMass l a,
    I.centerMass_mem_convexHull (fun i hi => (hp i hi).le) hpos
      (fun i hi => Set.mem_image_of_mem a hi), ?_⟩
  rw [centerMass_of_sum_add_sum_eq_zero hsum hvec]
  exact J.centerMass_mem_convexHull_of_nonpos (fun i hi => (hn i hi).le)
    (sum_neg' (fun i hi => (hn i hi).le) (hJ.imp fun i hi => ⟨hi, hn i hi⟩))
    (fun i hi => Set.mem_image_of_mem a hi)

/-- Every Radon pair contains a pair minimal under inclusion of either side. -/
theorem IsRadonPair.exists_minimal {I J : Finset (Fin n)} (h : IsRadonPair a I J) :
    ∃ I' ⊆ I, ∃ J' ⊆ J, IsMinRadonPair a I' J' := by
  classical
  let S : Finset (Finset (Fin n) × Finset (Fin n)) :=
    univ.filter fun p => p.1 ⊆ I ∧ p.2 ⊆ J ∧ IsRadonPair a p.1 p.2
  have hS : S.Nonempty := ⟨(I, J), by simp [S, h]⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p => p.1.card + p.2.card) hS
  obtain ⟨hI, hJ, hpair⟩ := (mem_filter.mp hp).2
  refine ⟨p.1, hI, p.2, hJ, hpair, ?_, ?_⟩
  · intro I' hI'
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hsmall : (I', p.2) ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      exact ⟨hI'.1.trans hI, hJ, hpair.1.mono_left hI'.1, z, hz⟩
    have hle := hmin _ hsmall
    dsimp only at hle
    have hlt := card_lt_card hI'
    omega
  · intro J' hJ'
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hsmall : (p.1, J') ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      exact ⟨hI, hJ'.1.trans hJ, hpair.1.mono_right hJ'.1, z, hz⟩
    have hle := hmin _ hsmall
    dsimp only at hle
    have hlt := card_lt_card hJ'
    omega

/-- Proposition 2.1(ii) of arXiv:2210.15423: prescribed opposite signs on a
centered spanning configuration contain a minimal Radon pair of a Gale preimage. -/
theorem proposition_2_1_ii (b : Fin n → Pt q) (hsum : ∑ j, b j = 0)
    (hspan : Submodule.span ℝ (Set.range b) = ⊤) (hqn : q + 1 ≤ n)
    {u : Pt q} {Jp Jm : Finset (Fin n)} (hJp : Jp.Nonempty) (hJm : Jm.Nonempty)
    (hpos : ∀ j ∈ Jp, 0 < ⟪b j, u⟫) (hneg : ∀ j ∈ Jm, ⟪b j, u⟫ < 0)
    (hzero : ∀ j, j ∉ Jp → j ∉ Jm → ⟪b j, u⟫ = 0) :
    ∃ a : Fin n → Pt (n - q - 1), TopComb.Gale.IsGaleDual a b ∧
      ∃ Ip ⊆ Jp, ∃ Im ⊆ Jm, IsMinRadonPair a Ip Im := by
  obtain ⟨a, ha⟩ := TopComb.Gale.exists_isGaleDual b hsum
    (TopComb.Gale.linearIndependent_coordinateRows_of_span b hspan) hqn
  have hrel : TopComb.Gale.IsAffRel a (fun j => ⟪b j, u⟫) :=
    (ha.affRel_iff_exists_inner _).mpr ⟨u, fun _ => rfl⟩
  have hpair := radonPair_of_strict_relation hrel hJp hJm hpos hneg hzero
  exact ⟨a, ha, hpair.exists_minimal⟩

end TransversalEquipartitions
