module

public import TopComb.Obstruction.DegreeCalculus

@[expose] public section

/-! # Comparing degrees on open neighborhoods of a fibre -/

noncomputable section

open CategoryTheory Module Set Topology TauCeti TauCeti.HomologicalOrientation

namespace TopComb.SphereDegree

variable {M U : Type} [TopologicalSpace M] [TopologicalSpace U] [T2Space M] [T2Space U]
  {N W : Type} [TopologicalSpace N] [TopologicalSpace W] [T2Space N] [T2Space W]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace E M] [ChartedSpace E U] [ChartedSpace F N] [ChartedSpace F W] {n : ℕ}

/-- An open embedding with the pulled-back source orientation has local degree one. -/
theorem localDegree_openEmbedding {k : C(W, N)} (hk : IsOpenEmbedding k)
    (oN : HomologicalOrientation N F n) (hF : finrank ℝ F = n) (y : W) :
    (oN.comap hk).localDegree oN hF k (k y) = 1 := by
  have h : k ⁻¹' {k y} = {y} := by
    ext x
    exact hk.injective.eq_iff
  rw [localDegree_eq_localIndex (oN.comap hk) oN hF hF k h]
  have hs := localIndex_comap hF (oN.comap hk) oN IsOpenEmbedding.id hk
    (f := ContinuousMap.id W) (g := k) (x := y) (Filter.Eventually.of_forall fun _ => rfl)
  simpa only [comap_id, localIndex_id (oN.comap hk) hF, id_eq] using hs.symm

/-- A map's degree can be computed by restricting to open charts around a fibre and its
image, with the pulled-back orientations. -/
theorem degree_via_openEmbeddings [CompactSpace M] [PreconnectedSpace N]
    (oM : HomologicalOrientation M E n) (oN : HomologicalOrientation N F n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) {j : C(U, M)} {k : C(W, N)}
    (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k) (f : C(M, N)) (g : C(U, W))
    (y : W) (hs : f ⁻¹' {k y} ⊆ range j) (hcomm : f.comp j = k.comp g) :
    oM.degree oN hE f = (oM.comap hj).localDegree (oN.comap hk) hE g y := by
  have hfK : IsCompact (f ⁻¹' {k y}) := (isClosed_singleton.preimage f.continuous).isCompact
  have hkK : k ⁻¹' {k y} = {y} := by
    ext x
    exact hk.injective.eq_iff
  have hgfib : g ⁻¹' {y} = j ⁻¹' (f ⁻¹' {k y}) := by
    ext x
    change g x = y ↔ (f.comp j) x = k y
    rw [ContinuousMap.congr_fun hcomm x]
    exact hk.injective.eq_iff.symm
  have hgK : IsCompact (g ⁻¹' {y}) := hgfib ▸ (hj.isInducing.isCompact_preimage_iff hs).2 hfK
  rw [← oM.localDegree_eq_degree oN hE hF f.continuous.isProperMap (k y),
    ← oM.localDegree_comap_comp oN hE hF hj f hs, hcomm,
    TopComb.OrientationCalculus.localDegree_comp_of_fiber (oM.comap hj) (oN.comap hk) oN
      hE hF hF g k hkK hgK, localDegree_openEmbedding hk oN hF, mul_one]

/-- Independently chosen orientations of two connected manifolds change a local degree
only by a sign. -/
theorem localDegree_eq_sign_of_orientations [ConnectedSpace U] [ConnectedSpace W]
    (o₀ o₁ : HomologicalOrientation U E n) (p₀ p₁ : HomologicalOrientation W F n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) (f : C(U, W)) (y : W) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      o₀.localDegree p₀ hE f y = ε * o₁.localDegree p₁ hE f y := by
  rcases eq_or_eq_neg hE o₀ o₁ with rfl | h <;>
    rcases eq_or_eq_neg hF p₀ p₁ with rfl | hp
  · exact ⟨1, Or.inl rfl, by simp⟩
  · exact ⟨-1, Or.inr rfl, by simp [hp, localDegree_neg_right, hF]⟩
  · exact ⟨-1, Or.inr rfl, by simp [h, localDegree_neg_left, hF]⟩
  · exact ⟨1, Or.inl rfl, by simp [h, hp, localDegree_neg_left, localDegree_neg_right, hF]⟩

end TopComb.SphereDegree
