module

public import ReayThrackles.Thrackle.LinearGeometry
public import ReayThrackles.Thrackle.LinearPlane

@[expose] public section

/-!
# Separating a facet of a linear thrackle

The transverse plane to a ridge shared by three facets contains three distinct rays. A line
through one of them separates the other two; the corresponding facet has no neighboring facet
through any other ridge. This is the geometric deletion argument of Theorem 5.1 of
arXiv:1608.04279.
-/

noncomputable section

open Finset Module

namespace ReayThrackles.LinThrackle


variable {V : Type*} [DecidableEq V] {d : ℕ} (K : LinThrackle V d)

lemma hull_eq_insert {σ τ : Finset V} {a : V} (h : σ = insert a τ) :
    K.hull σ = convexHull ℝ (insert (K.p a) (K.p '' (τ : Set V))) := by
  rw [h, hull, Finset.coe_insert, Set.image_insert_eq]

lemma hull_nonneg (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) {σ : Finset V}
    (hσ : ∀ v ∈ σ, 0 ≤ f (K.p v)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ K.hull σ) : 0 ≤ f x := by
  apply convexHull_nonneg f _ hx
  rintro _ ⟨v, hv, rfl⟩
  exact hσ v hv

lemma hull_nonpos (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) {σ : Finset V}
    (hσ : ∀ v ∈ σ, f (K.p v) ≤ 0) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ K.hull σ) : f x ≤ 0 := by
  apply convexHull_nonpos f _ hx
  rintro _ ⟨v, hv, rfl⟩
  exact hσ v hv

lemma transverse_not_pos_smul {σ γ τ : Finset V} {a b : V} (hd : 2 ≤ d)
    (hσ : σ ∈ K.facets) (hγ : γ ∈ K.facets) (hσγ : σ ≠ γ)
    (hτσ : τ ⊆ σ) (hτγ : τ ⊆ γ) (hτcard : τ.card = d - 1)
    (q : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] PlanarPoint)
    (hq : ∀ x, q x = 0 ↔ x ∈ affineSpan ℝ (K.p '' (τ : Set V)))
    (ha : a ∈ σ) (hb : b ∈ γ) (hqa : q (K.p a) ≠ 0) {t : ℝ} (ht : 0 < t) :
    q (K.p a) ≠ t • q (K.p b) := by
  have hτne := face_nonempty hd hτcard
  apply not_pos_smul_of_convex_inter_zero
    (convex_convexHull ℝ _) (convex_convexHull ℝ _) (convex_convexHull ℝ _)
    (hτne.to_set.image K.p).convexHull (K.hull_mono hτσ) (K.hull_mono hτγ) q
  · intro x
    simpa only [hull, affineSpan_convexHull] using hq x
  · intro x hx
    exact (hq x).mpr (K.inter_subset_affineSpan_ridge hd hσ hγ hσγ hτσ hτγ hτcard hx)
  · exact subset_convexHull ℝ _ ⟨a, ha, rfl⟩
  · exact subset_convexHull ℝ _ ⟨b, hb, rfl⟩
  · exact hqa
  · exact ht

/-- A facet separating two other facets through a common ridge has no neighbors along its
other ridges. -/
lemma unique_other_ridges_of_separator {J I L τ : Finset V} {a b : V} (hd : 2 ≤ d)
    (hJ : J ∈ K.facets) (hI : I ∈ K.facets) (hL : L ∈ K.facets)
    (hτJ : τ ⊆ J) (hτcard : τ.card = d - 1) (hIa : I = insert a τ)
    (hLb : L = insert b τ) (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hJ0 : ∀ v ∈ J, f (K.p v) = 0) (ha : f (K.p a) < 0) (hb : 0 < f (K.p b)) :
    ∀ ρ ⊆ J, ρ.card = d - 1 → ρ ≠ τ →
      ∀ γ ∈ K.facets, ρ ⊆ γ → γ = J := by
  intro ρ hρJ hρcard hρτ γ hγ hργ
  by_contra hγJ
  have hτne := face_nonempty hd hτcard
  have hτ0 : ∀ v ∈ τ, f (K.p v) = 0 := fun v hv => hJ0 v (hτJ hv)
  have hρ0 : ∀ v ∈ ρ, f (K.p v) = 0 := fun v hv => hJ0 v (hρJ hv)
  have hbad (P : Finset V) (hP : P ∈ K.facets) (c : V) (hPc : P = insert c τ)
      (hc : f (K.p c) ≠ 0)
      (hzero : ∀ x ∈ K.hull γ ∩ K.hull P, f x = 0) : False := by
    have hcP : K.p c ∈ K.hull P :=
      subset_convexHull ℝ _ ⟨c, by simp [hPc], rfl⟩
    have hγP : γ ≠ P := by
      intro heq
      exact hc (hzero (K.p c) ⟨heq.symm ▸ hcP, hcP⟩)
    apply K.not_inter_subset_two_ridge_spans hd hJ hρJ hτJ hρcard hτcard hρτ
      hγ hP hγP
    intro x hx
    have hxτ : x ∈ K.hull τ := by
      apply convexHull_insert_zero_slice (hτne.to_set.image K.p) f
        (fun y hy => by obtain ⟨v, hv, rfl⟩ := hy; exact hτ0 v hv) hc
      · simpa only [K.hull_eq_insert hPc] using hx.2
      · exact hzero x hx
    have hxJ : x ∈ K.hull J := K.hull_mono hτJ hxτ
    exact ⟨K.inter_subset_affineSpan_ridge hd hγ hJ hγJ hργ hρJ hρcard ⟨hx.1, hxJ⟩,
      convexHull_subset_affineSpan _ hxτ⟩
  obtain ⟨w, _, hγw, _⟩ := K.exists_apex hd hγ hργ hρcard
  by_cases hw : 0 ≤ f (K.p w)
  · apply hbad I hI a hIa ha.ne
    intro x hx
    apply le_antisymm
    · apply K.hull_nonpos f _ hx.2
      intro v hv
      rw [hIa, mem_insert] at hv
      rcases hv with rfl | hv
      · exact ha.le
      · exact (hτ0 v hv).le
    · apply K.hull_nonneg f _ hx.1
      intro v hv
      rw [hγw, mem_insert] at hv
      rcases hv with rfl | hv
      · exact hw
      · exact (hρ0 v hv).ge
  · apply hbad L hL b hLb hb.ne'
    intro x hx
    apply le_antisymm
    · apply K.hull_nonpos f _ hx.1
      intro v hv
      rw [hγw, mem_insert] at hv
      rcases hv with rfl | hv
      · exact le_of_not_ge hw
      · exact (hρ0 v hv).le
    · apply K.hull_nonneg f _ hx.2
      intro v hv
      rw [hLb, mem_insert] at hv
      rcases hv with rfl | hv
      · exact hb.le
      · exact (hτ0 v hv).ge

/-- A ridge incident to at least three facets yields a facet with no neighbors through its
other ridges. This is the deletion step in Theorem 5.1 of arXiv:1608.04279. -/
theorem exists_facet_unique_other_ridges {τ : Finset V} (hd : 2 ≤ d)
    (hτcard : τ.card = d - 1)
    (hdegree : 2 < (K.facets.filter fun σ => τ ⊆ σ).card) :
    ∃ J ∈ K.facets, τ ⊆ J ∧
      ∀ ρ ⊆ J, ρ.card = d - 1 → ρ ≠ τ →
        ∀ γ ∈ K.facets, ρ ⊆ γ → γ = J := by
  obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩ := Finset.two_lt_card.mp hdegree
  obtain ⟨hA, hτA⟩ := mem_filter.mp hA
  obtain ⟨hB, hτB⟩ := mem_filter.mp hB
  obtain ⟨hC, hτC⟩ := mem_filter.mp hC
  obtain ⟨a, _, hAa, ha⟩ := K.exists_apex hd hA hτA hτcard
  obtain ⟨b, _, hBb, hb⟩ := K.exists_apex hd hB hτB hτcard
  obtain ⟨c, _, hCc, hc⟩ := K.exists_apex hd hC hτC hτcard
  have hτne := face_nonempty hd hτcard
  have hdim : finrank ℝ (affineSpan ℝ (K.p '' (τ : Set V))).direction + 2 =
      finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [direction_affineSpan, K.finrank_face hA hτA hτne,
      finrank_euclideanSpace_fin, hτcard]
    omega
  obtain ⟨q, hq⟩ := exists_plane_quotient (affineSpan ℝ (K.p '' (τ : Set V)))
    ((hτne.to_set.image K.p).affineSpan ℝ) hdim
  have hqa : q (K.p a) ≠ 0 := fun h => ha ((hq _).mp h)
  have hqb : q (K.p b) ≠ 0 := fun h => hb ((hq _).mp h)
  have hqc : q (K.p c) ≠ 0 := fun h => hc ((hq _).mp h)
  have hba : ∀ t : ℝ, 0 < t → q (K.p b) ≠ t • q (K.p a) := by
    intro t ht
    exact K.transverse_not_pos_smul hd hB hA hAB.symm hτB hτA hτcard q hq
      (by simp [hBb]) (by simp [hAa]) hqb ht
  have hca : ∀ t : ℝ, 0 < t → q (K.p c) ≠ t • q (K.p a) := by
    intro t ht
    exact K.transverse_not_pos_smul hd hC hA hAC.symm hτC hτA hτcard q hq
      (by simp [hCc]) (by simp [hAa]) hqc ht
  have hcb : ∀ t : ℝ, 0 < t → q (K.p c) ≠ t • q (K.p b) := by
    intro t ht
    exact K.transverse_not_pos_smul hd hC hB hBC.symm hτC hτB hτcard q hq
      (by simp [hCc]) (by simp [hBb]) hqc ht
  have hleaf (J I L : Finset V) (hJ : J ∈ K.facets) (hI : I ∈ K.facets)
      (hL : L ∈ K.facets) (j i l : V) (hJj : J = insert j τ)
      (hIi : I = insert i τ) (hLl : L = insert l τ)
      (hsep : planeCross (q (K.p j)) (q (K.p i)) *
        planeCross (q (K.p j)) (q (K.p l)) < 0) :
      ∃ J ∈ K.facets, τ ⊆ J ∧
        ∀ ρ ⊆ J, ρ.card = d - 1 → ρ ≠ τ →
          ∀ γ ∈ K.facets, ρ ⊆ γ → γ = J := by
    have hτJ : τ ⊆ J := by rw [hJj]; exact subset_insert j τ
    let f := (crossLinear (q (K.p j))).toAffineMap.comp q
    have hf (v : V) : f (K.p v) = planeCross (q (K.p j)) (q (K.p v)) := rfl
    have hJ0 : ∀ v ∈ J, f (K.p v) = 0 := by
      intro v hv
      rw [hJj, mem_insert] at hv
      rw [hf]
      rcases hv with rfl | hv
      · exact planeCross_self _
      · rw [(hq _).mpr (mem_affineSpan ℝ ⟨v, hv, rfl⟩), planeCross_zero_right]
    change f (K.p i) * f (K.p l) < 0 at hsep
    refine ⟨J, hJ, hτJ, ?_⟩
    rcases mul_neg_iff.mp hsep with ⟨hi, hl⟩ | ⟨hi, hl⟩
    · exact K.unique_other_ridges_of_separator hd hJ hL hI hτJ hτcard hLl hIi f hJ0
        hl hi
    · exact K.unique_other_ridges_of_separator hd hJ hI hL hτJ hτcard hIi hLl f hJ0
        hi hl
  rcases three_rays_separate hqa hqb hqc hba hca hcb with hsep | hsep | hsep
  · exact hleaf A B C hA hB hC a b c hAa hBb hCc hsep
  · exact hleaf B A C hB hA hC b a c hBb hAa hCc hsep
  · exact hleaf C A B hC hA hB c a b hCc hAa hBb hsep

end ReayThrackles.LinThrackle
