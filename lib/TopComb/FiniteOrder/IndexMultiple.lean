module

public import TopComb.CircleBoundaryIndex.SphereFillings
public import TopComb.FiniteOrder.InteriorFilling
public import TopComb.FramedSurgery.HighlyConnected

@[expose] public section

/-!
# Homotopy spheres that bound parallelizable manifolds and the multiples of an index

Let `N` be a closed almost framed manifold of dimension `4n` with the index `τ ≠ 0`. If a homotopy
sphere `S` bounds a connected framed manifold whose index is a multiple of `τ`, then connected sums
with copies of `N`, with one of the two orientations, make the index zero, and framed surgery makes
the manifold `(2n - 1)`-connected.

* `TopComb.FiniteOrder.exists_index_eq_zero`: the index becomes zero;
* `TopComb.FiniteOrder.exists_index_multiple`: if a framed `(2n - 1)`-connected filling with the
  index zero implies that a homotopy sphere is the standard sphere, then there is an `s ≥ 1` such
  that each homotopy sphere that bounds a parallelizable manifold with an index divisible by `s` is
  diffeomorphic to the sphere.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric TopologicalSpace Module CategoryTheory
open TopComb.FramedManifolds TopComb.FramedSurgery TopComb.InvolutionInvariant

open scoped ContDiff Manifold

namespace TopComb.FiniteOrder

section Zero

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {m : ℕ}
  {u : AbsHomology S m} {K W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [IsManifold J ∞ S] [Nonempty S]
  {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  [IsManifold (𝓡 (m + 1)) ∞ N]

/-- **Connected sums that make the index zero.** Let `N` be a closed connected oriented manifold of
dimension `m + 1 = 2k`, `k > 1` even, with a framing of the complement of a finite subset. A
connected framed filling of `S` whose index is a multiple of the index of `N`, and with infinitely
many detected points, can be replaced by a connected framed filling with the index zero. -/
theorem exists_index_eq_zero {i k : ℕ} (hi : i + 1 = k) (hi₀ : 0 < i) (hk : k + k = m + 1)
    (he : Even k) (S₁ : Subsingleton (AbsH ℝ S i)) (S₂ : Subsingleton (AbsH ℝ S k))
    (O : HomologicalOrientation N (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) {U : Opens N}
    (hU : ((U : Set N)ᶜ).Finite) (hN : HasFraming (𝓡 (m + 1)) U (ℝ × K) W) (c : ℕ) :
    ∀ (a : ℤ), a.natAbs = c →
      ∀ (P : FramedFilling J u (ℝ × K) (EuclideanSpace ℝ (Fin (m + 1)) × (ℝ × K))),
      ConnectedSpace P.carrier → (detectedPoints P).Infinite →
      P.index hk = a * cupIndex hk (topEval O (by simp)) →
      ∃ Q : FramedFilling J u (ℝ × K) (EuclideanSpace ℝ (Fin (m + 1)) × (ℝ × K)),
        ConnectedSpace Q.carrier ∧ Q.index hk = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  induction c with
  | zero =>
    intro a ha P h₁ _ h
    exact ⟨P, h₁, by rw [h, Int.natAbs_eq_zero.1 ha, zero_mul]⟩
  | succ c ih =>
    intro a ha P h₁ h₂ h
    obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (a + σ).natAbs = c := by
      rcases lt_or_ge a 0 with h0 | h0
      · exact ⟨1, .inl rfl, by omega⟩
      · exact ⟨-1, .inr rfl, by omega⟩
    obtain ⟨Q, hQ, hQ', hQi⟩ := exists_sum_filling P h₂ hi hi₀ hk he S₁ S₂ O (by simp) hU hN hσ
    exact ih _ hσ' Q hQ hQ' (hQi.trans (by rw [h, add_mul]))

end Zero

/-- The fundamental class of a nonempty closed manifold is not zero. -/
theorem fundamentalClass_ne_zero {S : Type} {m : ℕ} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) S]
    (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (hn : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) : o.fundamentalClass hn ≠ 0 := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty S›
  have h1 := o.singularHomologyToLocalHomology_fundamentalClass hn x
  rw [h, map_zero] at h1
  let f := singularHomologyComplSingletonIsoOfFinrankEq (A := ModuleCat.{0} ℤ) intObj
    (chartAt (EuclideanSpace ℝ (Fin (m + 1))) x) (mem_chart_source _ x) hn
  exact (o x).property.neg_ne f (by rw [← h1, neg_zero])

section Multiple

variable {m n : ℕ} {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- **A highly connected filling with the index zero.** Let `S` be a homotopy sphere of dimension
`4n - 1` that bounds a compact connected parallelizable manifold `W`, and let `N` be a closed
connected oriented manifold of dimension `4n` with a framing of the complement of a finite subset,
such that the index of `W` is a multiple of the index of `N`. Then `S` has a `(2n - 1)`-connected
framed filling with the index zero. -/
theorem exists_connected_filling {D : ℕ} (hn : 2 ≤ n) (hD : 2 * n + 2 * n = D) {N : Type}
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin D)) N] [IsManifold (𝓡 D) ∞ N]
    (O : HomologicalOrientation N (EuclideanSpace ℝ (Fin D)) D) {U : Opens N}
    (hU : ((U : Set N)ᶜ).Finite) {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    (hV : 1 ≤ finrank ℝ V) (hN : HasFraming (𝓡 D) U V V') (hm : m + 1 = 4 * n) (hmD : m + 1 = D)
    (e : ContinuousMap.HomotopyEquiv S (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    {u : AbsHomology S m} {i : S → W} (hi : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (hr : range i = (𝓡∂ (m + 1)).boundary W)
    {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)} (hw : IsRelFundamentalClass w)
    (hb : (TopPair.ofSubset (X := TopCat.of W) ((𝓡∂ (m + 1)).boundary W)).singularHomologyδ intObj
      (m + 1) m rfl w = homMap (⟨fun x ↦ ⟨i x, hr ▸ mem_range_self x⟩,
        hi.isEmbedding.continuous.subtype_mk _⟩ : C(S, (𝓡∂ (m + 1)).boundary W)) m u)
    (hP : haveI : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W)
    (hs : cupIndex hD (topEval O (by simp)) ∣ fillingIndex hm w) :
    ∃ (V V' : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : NormedAddCommGroup V')
      (_ : NormedSpace ℝ V') (_ : FiniteDimensional ℝ V) (_ : FiniteDimensional ℝ V')
      (_ : Nontrivial V) (Q : FramedFilling (𝓡 m) u V V'), IsNConnected (2 * n - 1) Q.carrier ∧
      Q.index (k := 2 * n) (by omega) = 0 := by
  subst hmD
  have : Nonempty S := by
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    exact this.map e.invFun
  have S₁ : Subsingleton (AbsH ℝ S (2 * n - 1)) :=
    subsingleton_absH_of_homotopyEquiv_sphere e (by omega) (by omega)
  have S₂ : Subsingleton (AbsH ℝ S (2 * n)) :=
    subsingleton_absH_of_homotopyEquiv_sphere e (by omega) (by omega)
  -- the framing with a line as a summand
  let K : Type := Fin (finrank ℝ V - 1) → ℝ
  have hK : HasFraming (𝓡 (m + 1)) U (ℝ × K) V' := by
    refine hN.congr (.ofFinrankEq _ _ ?_) (.refl ℝ _)
    simp only [finrank_prod, finrank_self, K, finrank_fin_fun]
    omega
  obtain ⟨P, hP₁, hP₂, ν, hν, hν'⟩ := exists_filling_of_isParallelizable K hm hi hr hw hb hP
  have h₁ : P.index hD = fillingIndex hm w :=
    (P.index_eq_pairIndex (i := 2 * n - 1) (by omega) hD (even_two_mul n) S₁ S₂ hν).trans hν'
  obtain ⟨a, ha⟩ := hs
  obtain ⟨Q, hQ, hQ₀⟩ := exists_index_eq_zero (i := 2 * n - 1) (by omega) (by omega) hD
    (even_two_mul n) S₁ S₂ O hU hK _ a rfl P hP₁ hP₂ (h₁.trans (ha.trans (mul_comm _ _)))
  have : LocallyPathConnectedSpace Q.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (m + 1))) Q.carrier
  have : PathConnectedSpace Q.carrier := pathConnectedSpace_iff_connectedSpace.2 hQ
  obtain ⟨R, -, hR, hR₀⟩ := Q.exists_isNConnected_index (j := 2 * n - 1) (by omega) hD
    (even_two_mul n) S₁ S₂
  exact ⟨_, _, _, _, _, _, inferInstance, inferInstance, inferInstance, R, hR, hR₀.trans hQ₀⟩

end Multiple

/-- **Multiples of an index and the standard sphere** (Kervaire and Milnor). Let `n ≥ 2`. Assume
that there is a closed connected oriented smooth manifold `N` of dimension `4n` with a nonzero index
and with a framing of the complement of a finite subset (`hN`), and that a homotopy sphere of
dimension `4n - 1` with a `(2n - 1)`-connected framed filling with the index zero is diffeomorphic
to the sphere (`hM`). Then there is a number `s ≥ 1` such that each homotopy sphere of dimension
`4n - 1` that is the oriented boundary of a compact connected parallelizable manifold with an index
divisible by `s` is diffeomorphic to the sphere. -/
theorem exists_index_multiple {n : ℕ} (hn : 2 ≤ n)
    (hN : ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : SecondCountableTopology N) (_ : ConnectedSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (4 * n))) N) (_ : IsManifold (𝓡 (4 * n)) ∞ N)
      (O : HomologicalOrientation N (EuclideanSpace ℝ (Fin (4 * n))) (4 * n)) (U : Opens N)
      (V V' : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V') (_ : FiniteDimensional ℝ V'),
      ((U : Set N)ᶜ).Finite ∧ 1 ≤ finrank ℝ V ∧ HasFraming (𝓡 (4 * n)) U V V' ∧
        cupIndex (m := 2 * n) (by omega) (topEval (k := ℝ) O (by simp)) ≠ 0)
    (hM : ∀ {m : ℕ} (hm : m + 1 = 4 * n) (S : Type) [TopologicalSpace S] [T2Space S]
      [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
      (V V' : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
      [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] (u : AbsHomology S m)
      (P : FramedFilling (𝓡 m) u V V'),
      Nonempty (ContinuousMap.HomotopyEquiv S (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) →
      u ≠ 0 → IsNConnected (2 * n - 1) P.carrier →
      P.index (k := 2 * n) (by omega) = 0 →
      Nonempty (S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :
    ∃ s : ℕ, 0 < s ∧ ∀ {m : ℕ} (hm : m + 1 = 4 * n)
      (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
      (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
      [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
      (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m) (i : S → W)
      (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)),
      Nonempty (ContinuousMap.HomotopyEquiv S (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) →
      ∀ (hi : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i) (hr : range i = (𝓡∂ (m + 1)).boundary W),
      IsRelFundamentalClass w →
      (TopPair.ofSubset (X := TopCat.of W) ((𝓡∂ (m + 1)).boundary W)).singularHomologyδ intObj
        (m + 1) m rfl w = homMap (⟨fun x ↦ ⟨i x, hr ▸ mem_range_self x⟩,
          hi.isEmbedding.continuous.subtype_mk _⟩ : C(S, (𝓡∂ (m + 1)).boundary W)) m
            (o.fundamentalClass (by simp)) →
      (haveI : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp);
        IsParallelizable (𝓡∂ (m + 1)) W) →
      (s : ℤ) ∣ fillingIndex hm w →
      Nonempty (S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  obtain ⟨N, _, _, _, _, _, _, _, O, U, V, V', _, _, _, _, _, _, hU, hV, hf, hτ⟩ := hN
  refine ⟨_, Int.natAbs_pos.2 hτ, ?_⟩
  intro m hm S _ _ _ _ _ W _ _ _ _ _ _ o i w ⟨e⟩ hi hr hw hb hP hs
  obtain ⟨V₁, V₁', _, _, _, _, _, _, _, Q, h₁, h₂⟩ :=
    exists_connected_filling hn (by omega) O hU hV hf hm hm e hi hr hw hb hP (Int.natAbs_dvd.1 hs)
  refine hM hm S V₁ V₁' _ Q ⟨e⟩ ?_ h₁ h₂
  obtain ⟨m, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have : Nonempty S := by
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    exact this.map e.invFun
  exact fundamentalClass_ne_zero o _

end TopComb.FiniteOrder
