module

public import TopComb.Index.EquivHopf.Additivity
public import TopComb.Index.OrientationCalculus

/-!
# Comparison from a partition of a compact fibre into translates

In the comparison argument of Kushkuley and Balanov, Theorem 2.1′, a zero
set can consist of compact pieces permuted by the group. The transformation rule
for the degree on each piece can be read off from the degree on the entire fibre.
This removes any need for freeness, smoothness or isolated zeros at the counting step.
-/

@[expose] public section

noncomputable section

open Set Module Topology TauCeti TauCeti.HomologicalOrientation

namespace TopComb.EquivHopf

variable {M N E V : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [ChartedSpace V N] {n : ℕ}
  (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N V n)
  (hE : finrank ℝ E = n) (hV : finrank ℝ V = n) (f : C(M, N)) {y : N}

include hV in
/-- A nonzero total degree at a fixed point forces identical degrees on translated
pieces of the fibre. The domain of the open embedding can be disconnected. -/
theorem localDegree_translate {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace E P]
    (j : C(P, M)) (hj : IsOpenEmbedding j) (T : M ≃ₜ M) (L : N ≃ₜ N)
    (he : ∀ x, f (T x) = L (f x)) (hy : L y = y) (h : o.localDegree o' hE f y ≠ 0) :
    (o.comap (T.isOpenEmbedding.comp hj)).localDegree o' hE
      (f.comp ((T : C(M, M)).comp j)) y =
      (o.comap hj).localDegree o' hE (f.comp j) y := by
  let ℓ := o'.localDegree o' hV (L : C(N, N)) y
  have hc {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q]
      (u : HomologicalOrientation Q E n) (k : C(Q, N)) :
      u.localDegree o' hE ((L : C(N, N)).comp k) y = u.localDegree o' hE k y * ℓ := by
    simpa only [hy, ℓ] using
      TopComb.OrientationCalculus.localDegree_comp_homeomorph u o' o' hE hV hV k L y
  have htot := o.localDegree_comap_comp o' hE hV (j := (T : C(M, M))) T.isOpenEmbedding f
    (y := y) (fun x _ => T.surjective x)
  have heq : f.comp (T : C(M, M)) = (L : C(N, N)).comp f := ContinuousMap.ext he
  have heq' : f.comp ((T : C(M, M)).comp j) = (L : C(N, N)).comp (f.comp j) :=
    ContinuousMap.ext fun x => he (j x)
  rw [heq, hc] at htot
  rw [← comap_comap o T.isOpenEmbedding hj, heq', hc]
  rcases eq_or_eq_neg hE o (o.comap T.isOpenEmbedding) with hT | hT
  · rw [hT] at htot ⊢
    have hl : ℓ = 1 := mul_left_cancel₀ h (htot.trans (mul_one _).symm)
    rw [hl, mul_one]
  · rw [hT, localDegree_neg_left _ _ _ hV, neg_mul] at htot
    have hl : ℓ = -1 := mul_left_cancel₀ h ((neg_eq_iff_eq_neg.mp htot).trans (mul_neg_one _).symm)
    rw [hT, comap_neg, localDegree_neg_left _ _ _ hV, hl, mul_neg_one, neg_neg]

include hV in
/-- The comparison formula for a finite partition of a compact fibre into orbits of
pieces. For an orbit with isotropy H one takes the group modulo H as its index type.
Each representative is relatively open in the fibre. -/
theorem localDegree_eq_sum_card_mul {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (T : ∀ i, A i → M ≃ₜ M) (L : ∀ i, A i → N ≃ₜ N)
    (he : ∀ i a x, f (T i a x) = L i a (f x)) (hy : ∀ i a, L i a y = y)
    (hc : IsCompact (f ⁻¹' {y})) (K : ι → Set M)
    (hK : ∀ i, IsClosed ((f ⁻¹' {y}) \ K i))
    (hp : ∀ x ∈ f ⁻¹' {y}, ∃! b : Σ i, A i, (T b.1 b.2).symm x ∈ K b.1) :
    ∃ c : ι → ℤ, o.localDegree o' hE f y = ∑ i, (Fintype.card (A i) : ℤ) * c i := by
  by_cases hz : o.localDegree o' hE f y = 0
  · exact ⟨0, by simp [hz]⟩
  let U (i : ι) : TopologicalSpace.Opens M := ⟨_, (hK i).isOpen_compl⟩
  let j (i : ι) : C(U i, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj (i : ι) : IsOpenEmbedding (j i) := (U i).isOpen.isOpenEmbedding_subtypeVal
  let k (b : Σ i, A i) : C(U b.1, M) := (T b.1 b.2 : C(M, M)).comp (j b.1)
  have hk (b : Σ i, A i) : IsOpenEmbedding (k b) :=
    (T b.1 b.2).isOpenEmbedding.comp (hj b.1)
  have hm (x : M) (hx : x ∈ f ⁻¹' {y}) (b : Σ i, A i) :
      x ∈ range (k b) ↔ (T b.1 b.2).symm x ∈ K b.1 := by
    have hs : (T b.1 b.2).symm x ∈ f ⁻¹' {y} := by
      apply (L b.1 b.2).injective
      rw [← he, Homeomorph.apply_symm_apply, hy]
      exact hx
    constructor
    · rintro ⟨u, hu⟩
      have hu' : (T b.1 b.2).symm x = (u : M) := (T b.1 b.2).symm_apply_eq.mpr hu.symm
      have hmem : (T b.1 b.2).symm x ∈ U b.1 := hu'.symm ▸ u.property
      exact Classical.byContradiction fun hn => hmem ⟨hs, hn⟩
    · intro h
      exact ⟨⟨_, fun h' => h'.2 h⟩, (T b.1 b.2).apply_symm_apply x⟩
  refine ⟨fun i => (o.comap (hj i)).localDegree o' hE (f.comp (j i)) y, ?_⟩
  rw [localDegree_eq_sum_open o hE hk o' hV f hc (fun x hx =>
    (existsUnique_congr (hm x hx)).mpr (hp x hx)), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun a _ =>
    localDegree_translate o o' hE hV f (j i) (hj i) (T i a) (L i a) (he i a) (hy i a) hz

end TopComb.EquivHopf
