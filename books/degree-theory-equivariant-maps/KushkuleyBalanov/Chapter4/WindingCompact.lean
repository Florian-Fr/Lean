module

public import KushkuleyBalanov.Chapter4.WindingOrbitTypes
import TopComb.BurnsideRingLie.MaximalTorusOrbits
import TopComb.LeraySchauder.CompactFieldFormula
import TopComb.LeraySchauder.CompactIsotropy
import TopComb.LeraySchauder.TorusFields

/-!
# Chapter 4, §4.2. Remark 4.1 for compact Lie groups

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
§4.2.2, Remark 4.1, p. 84.

A compact Lie group `G` acts continuously by linear isometries on the Euclidean spaces `V` and `W`
of the same finite dimension and on a Euclidean space `E` of arbitrary dimension. Let `Ω` be a
bounded open invariant subset of `V × E`. Remark 4.1 says that the results of Chapter 3 hold for the
equivariant maps `f (x, y) = (f₁ (x, y), y - f₂ (x, y))` from the closure of `Ω` to `W × E`, where
`f₂` is compact and `f` has no zeros on the boundary. This file contains the statements for the
winding number `γ(f)` that correspond to Theorem 3.2 and to Corollaries 3.3 and 3.5, for two maps
that are equivariantly homotopic on the part of the boundary in a closed invariant set `N`, as in
Theorem 3.2′. The case `N = ∅` concerns two arbitrary maps.

* `remark_4_1_theorem_3_2_a` and `remark_4_1_theorem_3_2_a_zero`: Theorem 3.2(a);
* `remark_4_1_theorem_3_2_b`: Theorem 3.2(b);
* `remark_4_1_theorem_3_2_c`: Theorem 3.2(c);
* `remark_4_1_corollary_3_3`: Corollary 3.3;
* `remark_4_1_corollary_3_5` and `remark_4_1_corollary_3_5_unique`: Corollary 3.5.

## Conventions

* The spaces `V` and `W` are identified by a linear isomorphism `S`, which is not equivariant in
  general, and `γ(f)` is the winding number of `(x, y) ↦ (S⁻¹ (f₁ (x, y)), y - f₂ (x, y))`. In the
  same way the spaces of fixed vectors `V^H` and `W^H` are identified by `L`.
* As in Chapter 3 there are conditions `dim V^K ≤ dim W^K`. In part (b) and in Corollary 3.5 they
  concern the isotropy groups `K ≥ T` of the points of `Ω \ N`, and the isotropy groups `T ∩ G_v`
  of the action of the maximal torus `T` on `V`. The second condition gives the normal map for `T`.
  Part (a) and the first half of Corollary 3.3 need no condition of this kind. Part (a) holds for
  `dim V^T ≠ dim W^T`.
* The sums are over isotropy groups, not over representatives of the orbit types, and the numbers
  `α(K, T)` are contained in the integers `b(K)`.
* The space `E` is an inner product space. Completeness is not needed.
-/

@[expose] public section

noncomputable section

open Set Module TopComb TopComb.Cech TopComb.LeraySchauder TopComb.OrbitDegree
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace KushkuleyBalanov

section General

variable {G E : Type*} {V W : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (E ≃ₗᵢ[ℝ] E)} {Ω N : Set (V × E)}

omit [TopologicalSpace G] [CompactSpace G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem related (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΩi : ∀ g, ∀ p ∈ Ω, (τ g p.1, σ g p.2) ∈ Ω) (hN : IsClosed N)
    (hNi : ∀ g, ∀ p ∈ N, (τ g p.1, σ g p.2) ∈ N) {A B : V × E → W × E}
    (hA : IsProductField τ ρ σ A Ω) (hB : IsProductField τ ρ σ B Ω)
    (h : ProductFieldsHomotopicOn τ ρ σ A B (N ∩ frontier Ω)) : RelatedFields τ ρ σ Ω N A B :=
  ⟨hΩ, hb, hΩi, hN, hNi, hA.1, hB.1, hA.2, hB.2, hA.3, hB.3, h⟩

omit [TopologicalSpace G] [CompactSpace G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- For the empty set the homotopy is no condition. -/
theorem productFieldsHomotopicOn_empty (A B : V × E → W × E) :
    ProductFieldsHomotopicOn τ ρ σ A B ∅ :=
  ⟨fun _ => 0, IsCompactMapOn.const 0 |>.mono (subset_univ _), by simp, by simp, by simp, by simp⟩

section Torus

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hτ : ∀ x, Continuous fun g => τ g x)
  (hρ : ∀ x, Continuous fun g => ρ g x) (hσ : ∀ x, Continuous fun g => σ g x)
  (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩi : ∀ g, ∀ p ∈ Ω, (τ g p.1, σ g p.2) ∈ Ω)

include hG hτ hρ hσ hΩ hb hΩi

/-- **Remark 4.1** (p. 84), Theorem 3.2(a) and Theorem 3.2′(a). Let `T` be a torus in `G`, for
example a maximal torus. Let `dim V^T ≠ dim W^T`, or let `N` contain all points of `Ω` fixed by `T`.
Two maps `f` and `f'` as in the remark that are equivariantly homotopic
on `N ∩ ∂Ω` have the same winding number. There is no condition for other subgroups. -/
theorem remark_4_1_theorem_3_2_a (hN : IsClosed N) (hNi : ∀ g, ∀ p ∈ N, (τ g p.1, σ g p.2) ∈ N)
    {T : Subgroup G} (hT : IsTorus T)
    (hd : finrank ℝ (fixedVec τ T) ≠ finrank ℝ (fixedVec ρ T) ∨
      ∀ p ∈ Ω, p.1 ∈ fixedVec τ T → p.2 ∈ fixedVec σ T → p ∈ N)
    (S : V ≃L[ℝ] W) {A B : V × E → W × E} (hA : IsProductField τ ρ σ A Ω)
    (hB : IsProductField τ ρ σ B Ω) (h : ProductFieldsHomotopicOn τ ρ σ A B (N ∩ frontier Ω)) :
    windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω =
      windingNumber (fun p => (S.symm (B p).1, p.2 - (B p).2)) Ω :=
  (related hΩ hb hΩi hN hNi hA hB h).windingNumber_eq_of_isTorus hG hτ hρ hσ hT hd S

/-- **Remark 4.1** (p. 84), Theorem 3.2(a) for one map. Let `dim V^T ≠ dim W^T` for a torus `T`. The
winding number of each map as in the remark is zero. For maps between manifolds as in Chapter 3 the
case `dim M^T > dim S^T` is different, since the normal bundle of `M^T` need not be trivial. -/
theorem remark_4_1_theorem_3_2_a_zero {T : Subgroup G} (hT : IsTorus T)
    (hd : finrank ℝ (fixedVec τ T) ≠ finrank ℝ (fixedVec ρ T)) (S : V ≃L[ℝ] W)
    {A : V × E → W × E} (hA : IsProductField τ ρ σ A Ω) :
    windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω = 0 :=
  (related hΩ hb hΩi isClosed_empty (fun _ _ hp => hp.elim) hA hA (by
    rw [empty_inter]
    exact productFieldsHomotopicOn_empty A A)).windingNumber_eq_zero_of_isTorus hG hτ hρ hσ hT hd S

/-- **Remark 4.1** (p. 84), Corollary 3.3, for a torus `T` in `G`, in particular for a group `G = T`
that is a torus. Let `dim V^T = dim W^T`, and let `dim V^K ≤ dim W^K` for the isotropy groups
`K = T ∩ G_v` of the action of `T` on `V`. There is an integer `a`, which depends only on the
representations and on the identifications `S` and `L`, such that
`γ(f) - γ(f') = a (γ(f^T) - γ(f'^T))` for all maps `f` and `f'` as in the remark, where `f^T` is the
restriction to the vectors fixed by `T`. If `W^T ≠ 0` then `γ(f) = a γ(f^T)`. The other half of
Corollary 3.3 is `remark_4_1_theorem_3_2_a`. -/
theorem remark_4_1_corollary_3_3 {T : Subgroup G} (hT : IsTorus T)
    (hdT : finrank ℝ (fixedVec τ T) = finrank ℝ (fixedVec ρ T))
    (hdL : ∀ v : V, finrank ℝ (fixedVec τ (T ⊓ isotropyGroup τ v)) ≤
      finrank ℝ (fixedVec ρ (T ⊓ isotropyGroup τ v)))
    (S : V ≃L[ℝ] W) (L : fixedVec τ T ≃L[ℝ] fixedVec ρ T) :
    ∃ a : ℤ, (∀ A B : V × E → W × E, IsProductField τ ρ σ A Ω → IsProductField τ ρ σ B Ω →
      windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω -
        windingNumber (fun p => (S.symm (B p).1, p.2 - (B p).2)) Ω =
          a * (rowWinding σ L A Ω - rowWinding σ L B Ω)) ∧
      (fixedVec ρ T ≠ ⊥ → ∀ A : V × E → W × E, IsProductField τ ρ σ A Ω →
        windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω = a * rowWinding σ L A Ω) := by
  have := hG.t2Space
  obtain ⟨D⟩ := exists_isotropyModel_of_isClosed hG hτ hρ hT.isClosed hdT hdL
  have key (A B : V × E → W × E) (hA : IsProductField τ ρ σ A Ω) (hB : IsProductField τ ρ σ B Ω) :
      RelatedFields τ ρ σ Ω ∅ A B :=
    related hΩ hb hΩi isClosed_empty (fun _ _ hp => hp.elim) hA hB (by
      rw [empty_inter]
      exact productFieldsHomotopicOn_empty A B)
  refine ⟨_, fun A B hA hB => (key A B hA hB).windingNumber_sub_eq_of_isTorus hG hτ hρ hσ hT D S L,
    fun hW A hA => ?_⟩
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hW
  exact (key A A hA hA).windingNumber_eq_mul_of_isTorus hG hτ hρ hσ hT D S L hw hw0

end Torus

end General

section MaximalRank

variable {G V W : Type} {E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (E ≃ₗᵢ[ℝ] E)} {Ω N : Set (V × E)}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hτ : ∀ x, Continuous fun g => τ g x)
  (hρ : ∀ x, Continuous fun g => ρ g x) (hσ : ∀ x, Continuous fun g => σ g x)
  (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩi : ∀ g, ∀ p ∈ Ω, (τ g p.1, σ g p.2) ∈ Ω)
  (hN : IsClosed N) (hNi : ∀ g, ∀ p ∈ N, (τ g p.1, σ g p.2) ∈ N) {T : Subgroup G}
  (hT : IsMaximalTorus T)

include hG hτ hΩ hb hΩi hN hNi hT

/-- **Remark 4.1** (p. 84), Theorem 3.2(c) and Theorem 3.2′(c). Let the closed subgroup `H` contain
the maximal torus `T`, and let `dim V^K ≤ dim W^K` for the isotropy groups `K ≥ H` of the points of
`Ω \ N`. For two maps `f` and `f'` as in the remark that are equivariantly homotopic on `N ∩ ∂Ω`
there are integers `b(K)`, zero except for finitely many isotropy groups `K ≥ H` of points of
`Ω \ N` with `dim V^K = dim W^K`, such that `γ(f^H) - γ(f'^H) = ∑ b(K) |N(H, K)|`. -/
theorem remark_4_1_theorem_3_2_c {H : Subgroup G} (hH : IsClosed (H : Set G)) (hTH : T ≤ H)
    (hd : ∀ p ∈ Ω, p ∉ N → H ≤ isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2 →
      finrank ℝ (fixedVec τ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) ≤
        finrank ℝ (fixedVec ρ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)))
    (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) {A B : V × E → W × E} (hA : IsProductField τ ρ σ A Ω)
    (hB : IsProductField τ ρ σ B Ω) (h : ProductFieldsHomotopicOn τ ρ σ A B (N ∩ frontier Ω)) :
    ∃ b : Subgroup G → ℤ, b.support.Finite ∧
      (∀ K, b K ≠ 0 → K ∈ regionTypes τ ρ σ Ω N ∧ H ≤ K) ∧
      rowWinding σ L A Ω - rowWinding σ L B Ω = ∑ᶠ K, b K * Nat.card (normalizerCosets H K) := by
  have := remark_3_1_maximalRank hG hT hH hTH
  have hW : H.relIndex (Subgroup.normalizer (H : Set G)) ≠ 0 :=
    (Nat.card_pos (α := WeylGroup H)).ne'
  exact (related hΩ hb hΩi hN hNi hA hB h).exists_rowWinding_sub_eq_finsum hW
    (finite_isotropyGroups hG hτ hH hW) hd L

variable (hd : ∀ p ∈ Ω, p ∉ N → T ≤ isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2 →
  finrank ℝ (fixedVec τ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) ≤
    finrank ℝ (fixedVec ρ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)))

include hρ hσ hd

/-- **Remark 4.1** (p. 84), Theorem 3.2(b) and Theorem 3.2′(b). Let `dim V^K ≤ dim W^K` for the
isotropy groups `K ≥ T` of the points of `Ω \ N`, where `T` is a maximal torus. Let
`dim V^T = dim W^T`, and let `dim V^K ≤ dim W^K` for the isotropy groups `K = T ∩ G_v` of the action
of `T` on `V`. There is an integer `a`, which does not depend on the maps, such that for two maps
`f` and `f'` as in the remark that are equivariantly homotopic on `N ∩ ∂Ω` there are integers `b(K)`
with `γ(f) - γ(f') = a ∑ b(K) χ(G / K)`. The numbers `b(K)` are zero except for finitely many
isotropy groups `K ≥ T` of points of `Ω \ N` with `dim V^K = dim W^K`. -/
theorem remark_4_1_theorem_3_2_b (hdT : finrank ℝ (fixedVec τ T) = finrank ℝ (fixedVec ρ T))
    (hdL : ∀ v : V, finrank ℝ (fixedVec τ (T ⊓ isotropyGroup τ v)) ≤
      finrank ℝ (fixedVec ρ (T ⊓ isotropyGroup τ v))) (S : V ≃L[ℝ] W) :
    ∃ a : ℤ, ∀ A B : V × E → W × E, IsProductField τ ρ σ A Ω → IsProductField τ ρ σ B Ω →
      ProductFieldsHomotopicOn τ ρ σ A B (N ∩ frontier Ω) →
        ∃ b : Subgroup G → ℤ, b.support.Finite ∧
          (∀ K, b K ≠ 0 → K ∈ regionTypes τ ρ σ Ω N ∧ T ≤ K) ∧
          windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω -
            windingNumber (fun p => (S.symm (B p).1, p.2 - (B p).2)) Ω =
              a * ∑ᶠ K, b K * eulerChar (G ⧸ K) ∅ := by
  have := hG.t2Space
  obtain ⟨D⟩ := exists_isotropyModel_of_isClosed hG hτ hρ hT.isTorus.isClosed hdT hdL
  exact ⟨_, fun A B hA hB h =>
    (related hΩ hb hΩi hN hNi hA hB h).exists_windingNumber_sub_eq_mul_finsum
      hG hτ hρ hσ hT hd D S D.A⟩

variable (hdT : finrank ℝ (fixedVec τ T) ≠ finrank ℝ (fixedVec ρ T) ∨ ∀ v : V,
    finrank ℝ (fixedVec τ (T ⊓ isotropyGroup τ v)) ≤
      finrank ℝ (fixedVec ρ (T ⊓ isotropyGroup τ v))) (S : V ≃L[ℝ] W) {A B : V × E → W × E}
  (hA : IsProductField τ ρ σ A Ω) (hB : IsProductField τ ρ σ B Ω)
  (h : ProductFieldsHomotopicOn τ ρ σ A B (N ∩ frontier Ω))

include hdT hA hB h

/-- **Remark 4.1** (p. 84), Corollary 3.5. Let `dim V^K ≤ dim W^K` for the isotropy groups `K ≥ T`
of the points of `Ω \ N`, where `T` is a maximal torus. Let `dim V^T ≠ dim W^T`, or let
`dim V^K ≤ dim W^K` also for the isotropy groups `K = T ∩ G_v` of the action of `T` on `V`. The
winding numbers of two maps as in the remark that are equivariantly homotopic on `N ∩ ∂Ω` are
congruent modulo the gcd of the Euler characteristics `χ(G / K)`, for the isotropy groups `K` of
maximal rank of points of `Ω \ N` with `dim V^K = dim W^K`. -/
theorem remark_4_1_corollary_3_5 :
    windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω ≡
      windingNumber (fun p => (S.symm (B p).1, p.2 - (B p).2)) Ω
        [ZMOD (subgroupGcd {K ∈ regionTypes τ ρ σ Ω N | IsOfMaximalRank K}
          fun K => eulerChar (G ⧸ K) ∅ : ℕ)] :=
  (Int.modEq_iff_dvd.2 ((related hΩ hb hΩi hN hNi hA hB h).dvd_windingNumber_sub_of_isMaximalTorus
    hG hτ hρ hσ hT hd hdT S fun _ hK hTK => subgroupGcd_dvd
      (S := {K ∈ regionTypes τ ρ σ Ω N | IsOfMaximalRank K}) (m := fun K => eulerChar (G ⧸ K) ∅)
      ⟨hK, T, hT, hTK⟩)).symm

/-- **Remark 4.1** (p. 84), Corollary 3.5, the case of uniqueness. If no isotropy group `K` of a
point of `Ω \ N` with `dim V^K = dim W^K` has maximal rank, the winding number is uniquely
determined by the restriction of the map to `N ∩ ∂Ω`. -/
theorem remark_4_1_corollary_3_5_unique (hr : ∀ K ∈ regionTypes τ ρ σ Ω N, ¬ IsOfMaximalRank K) :
    windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω =
      windingNumber (fun p => (S.symm (B p).1, p.2 - (B p).2)) Ω :=
  sub_eq_zero.1 (zero_dvd_iff.1
    ((related hΩ hb hΩi hN hNi hA hB h).dvd_windingNumber_sub_of_isMaximalTorus
      hG hτ hρ hσ hT hd hdT S fun K hK hTK => (hr K hK ⟨T, hT, hTK⟩).elim))

end MaximalRank

end KushkuleyBalanov
