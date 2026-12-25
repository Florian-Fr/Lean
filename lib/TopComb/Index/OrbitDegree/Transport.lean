module

public import TopComb.Index.EquivHopf.IndexModel
public import TopComb.Index.DegreeExcision
public import TopComb.Index.OrientationCalculus

/-!
# Local degrees up to a sign which does not depend on the map

The local degree of a map between connected oriented manifolds of the same dimension is unchanged up
to a sign if the orientations and the models of the manifolds are changed, if the source is replaced
by an open part which contains the fibre, and if the map is composed with a homeomorphism of the
target. The sign is the same for all maps. This is the form in which the coefficients of the orbit
types in Theorem 3.1 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant
Maps* (p. 48), are compared in different coordinates.

* `TopComb.OrbitDegree.localDegree_changeOrientationModel`: change of the models;
* `TopComb.OrbitDegree.exists_sign_localDegree`,
  `TopComb.OrbitDegree.exists_sign_localDegree_comap`: the comparison with a uniform sign. -/

@[expose] public section

noncomputable section

open CategoryTheory Set Filter Topology TauCeti Module TauCeti.HomologicalOrientation

namespace TopComb.OrbitDegree

section Model

variable {M N E F A B : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [ChartedSpace A N]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [ChartedSpace B N] {n : ℕ}

/-- The fundamental class along a compact set does not depend on the model. -/
theorem fundamentalClassOn_changeOrientationModel (s : HomologicalOrientation M E n)
    (h : finrank ℝ E = finrank ℝ F) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) {K : Set M}
    (hK : IsCompact K) :
    (EquivHopf.changeOrientationModel F s h).fundamentalClassOn hF hK =
      s.fundamentalClassOn hE hK := by
  symm
  refine (EquivHopf.changeOrientationModel F s h).eq_fundamentalClassOn hF hK fun x hx => ?_
  exact s.localHomologyRestriction_fundamentalClassOn hE hK hx

/-- The local degree does not depend on the models of the two manifolds. -/
theorem localDegree_changeOrientationModel (s : HomologicalOrientation M E n)
    (t : HomologicalOrientation N A n) (h : finrank ℝ E = finrank ℝ F)
    (k : finrank ℝ A = finrank ℝ B) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (hA : finrank ℝ A = n) (f : C(M, N)) (y : N) :
    (EquivHopf.changeOrientationModel F s h).localDegree (EquivHopf.changeOrientationModel B t k)
      hF f y = s.localDegree t hE f y := by
  by_cases hc : IsCompact (f ⁻¹' {y})
  · rw [localDegree_eq_iff _ _ hF (k.symm.trans hA) f hc,
      fundamentalClassOn_changeOrientationModel s h hE hF hc]
    exact localHomologyMap_fundamentalClassOn_preimage_singleton s t hE f hc
  · rw [localDegree_of_not_isCompact _ _ _ _ hc, localDegree_of_not_isCompact _ _ _ _ hc]

end Model

variable {P M N Q E F A B : Type} [TopologicalSpace P] [T2Space P] [ConnectedSpace P]
  [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
  [TopologicalSpace Q] [T2Space Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [ChartedSpace A N]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [ChartedSpace B Q] {n : ℕ}

/-- **Change of coordinates with a uniform sign, for charts.** Let `j : P → M` be an open embedding
and `L : N → Q` a homeomorphism. Let `k : W → M` and `k' : W' → P` be open embeddings, charts for
example, and let `i : W' → W` be an open embedding with `j ∘ k' = k ∘ i`. For all maps `f : W → N`
whose fibre over `y` lies in the image of `i`, the local degree of `L ∘ f ∘ i` at `L y` is that of
`f` at `y` up to a sign which depends only on `j` and `L` and on the orientations. -/
theorem exists_sign_localDegree_comap {n' : ℕ} (hn : n' = n) (oP : HomologicalOrientation P F n')
    (oM : HomologicalOrientation M E n) (oN : HomologicalOrientation N A n)
    (oQ : HomologicalOrientation Q B n') (hE : finrank ℝ E = n) (hF : finrank ℝ F = n')
    (hA : finrank ℝ A = n) (hB : finrank ℝ B = n') {j : C(P, M)} (hj : IsOpenEmbedding j)
    (L : N ≃ₜ Q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ {W W' : Type} [TopologicalSpace W] [T2Space W]
      [ChartedSpace E W] [TopologicalSpace W'] [T2Space W'] [ChartedSpace F W'] {k : C(W, M)}
      (hk : IsOpenEmbedding k) {k' : C(W', P)} (hk' : IsOpenEmbedding k') {i : C(W', W)}
      (_ : IsOpenEmbedding i) (_ : j.comp k' = k.comp i) (f : C(W, N)) (y : N),
      f ⁻¹' {y} ⊆ range i →
      (oP.comap hk').localDegree oQ hF (((L : C(N, Q)).comp f).comp i) (L y) =
        ε * (oM.comap hk).localDegree oN hE f y := by
  subst hn
  -- a chart of `P` over `E`
  let e : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (hF.trans hE.symm)
  let _ : ChartedSpace E F := e.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ : ChartedSpace E P := ChartedSpace.comp E F P
  have : ConnectedSpace Q := L.surjective.connectedSpace L.continuous
  let oP' := EquivHopf.changeOrientationModel E oP (hF.trans hE.symm)
  let d := oN.degree oQ hA (L : C(N, Q))
  have hd (y : N) : oN.localDegree oQ hA (L : C(N, Q)) (L y) = d :=
    oN.localDegree_eq_degree oQ hA hB L.isProperMap _
  have hd1 : d = 1 ∨ d = -1 := by
    rw [← hd (ConnectedSpace.toNonempty (α := N)).some]
    exact OrientationCalculus.localDegree_homeomorph_eq_one_or oN oQ hA hB L _
  -- the composition with `L`, in the model `E`
  have h₁ {W W' : Type} [TopologicalSpace W] [TopologicalSpace W'] [T2Space W']
      [ChartedSpace F W'] [ChartedSpace E W'] {k' : C(W', P)} (hk' : IsOpenEmbedding k')
      (i : C(W', W)) (f : C(W, N)) (y : N) :
      (oP.comap hk').localDegree oQ hF (((L : C(N, Q)).comp f).comp i) (L y) =
        (oP'.comap hk').localDegree oN hE (f.comp i) y * d := by
    rw [← hd y, ← OrientationCalculus.localDegree_comp_homeomorph (oP'.comap hk') oN oQ hE hA hB]
    have h₂ : oP'.comap hk' =
        EquivHopf.changeOrientationModel E (oP.comap hk') (hF.trans hE.symm) := by
      ext x : 1
      apply (hk'.localOrientationEquiv x _).injective
      rw [localOrientationEquiv_comap_apply]
      exact (oP.localOrientationEquiv_comap_apply hk' x).symm
    rw [h₂]
    exact (localDegree_changeOrientationModel (oP.comap hk') oQ (hF.trans hE.symm) rfl hF hE hB
      ((L : C(N, Q)).comp (f.comp i)) (L y)).symm
  -- the orientation of `P` is that of `M` or its negative
  have h₂ {W W' : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace E W] [TopologicalSpace W']
      [T2Space W'] [ChartedSpace E W'] {k : C(W, M)} (hk : IsOpenEmbedding k) {k' : C(W', P)}
      (hk' : IsOpenEmbedding k') {i : C(W', W)} (hi : IsOpenEmbedding i)
      (h : j.comp k' = k.comp i) (f : C(W, N)) (y : N) (hy : f ⁻¹' {y} ⊆ range i) :
      ((oM.comap hj).comap hk').localDegree oN hE (f.comp i) y =
        (oM.comap hk).localDegree oN hE f y := by
    have h₃ : (oM.comap hj).comap hk' = (oM.comap hk).comap hi :=
      (oM.comap_comap hj hk').trans ((oM.comap_comap_of_comp_eq hk hi (hj.comp hk')
        (congrArg DFunLike.coe h).symm).symm)
    rw [h₃, (oM.comap hk).localDegree_comap_comp oN hE hA hi f hy]
  rcases eq_or_eq_neg hE (oM.comap hj) oP' with h | h
  · refine ⟨d, hd1, fun {W W'} _ _ _ _ _ _ k hk k' hk' i hi hc f y hy => ?_⟩
    let _ : ChartedSpace E W' := ChartedSpace.comp E F W'
    rw [h₁ hk' i f y, h, h₂ hk hk' hi hc f y hy, mul_comm]
  · refine ⟨-d, by omega, fun {W W'} _ _ _ _ _ _ k hk k' hk' i hi hc f y hy => ?_⟩
    let _ : ChartedSpace E W' := ChartedSpace.comp E F W'
    rw [h₁ hk' i f y, h, comap_neg, localDegree_neg_left _ _ _ hA, h₂ hk hk' hi hc f y hy]
    ring

/-- **Change of coordinates with a uniform sign.** Let `j : P → M` be an open embedding and
`L : N → Q` a homeomorphism. For all maps `f : M → N` whose fibre over `y` lies in the image of `j`,
the local degree of `L ∘ f ∘ j` at `L y` is that of `f` at `y` up to a sign which depends neither
on `f` nor on `y`. The orientations and the models of the four manifolds are arbitrary. -/
theorem exists_sign_localDegree (oP : HomologicalOrientation P F n)
    (oM : HomologicalOrientation M E n) (oN : HomologicalOrientation N A n)
    (oQ : HomologicalOrientation Q B n) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (hA : finrank ℝ A = n) (hB : finrank ℝ B = n) {j : C(P, M)} (hj : IsOpenEmbedding j)
    (L : N ≃ₜ Q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (f : C(M, N)) (y : N), f ⁻¹' {y} ⊆ range j →
      oP.localDegree oQ hF (((L : C(N, Q)).comp f).comp j) (L y) =
        ε * oM.localDegree oN hE f y := by
  obtain ⟨ε, hε, h⟩ := exists_sign_localDegree_comap rfl oP oM oN oQ hE hF hA hB hj L
  refine ⟨ε, hε, fun f y hy => ?_⟩
  have h₁ := h (k := ContinuousMap.id M) IsOpenEmbedding.id (k' := ContinuousMap.id P)
    IsOpenEmbedding.id hj rfl f y hy
  have h₂ : oP.comap (j := ContinuousMap.id P) IsOpenEmbedding.id = oP := oP.comap_id
  have h₃ : oM.comap (j := ContinuousMap.id M) IsOpenEmbedding.id = oM := oM.comap_id
  rw [h₂, h₃] at h₁
  exact h₁

end TopComb.OrbitDegree
