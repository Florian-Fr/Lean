module

public import TopComb.EulerCharacteristic.Basic
public import TopComb.LeraySchauder.FixedRowFormula
public import TopComb.LeraySchauder.TorusFields
import TopComb.BurnsideRingLie.MaximalTorusOrbits
import TopComb.LeraySchauder.CompactIsotropy

/-!
# Winding numbers of related fields and Euler characteristics of orbits

A compact Lie group `G` acts by linear isometries on the Euclidean spaces `V` and `W` of the same
dimension and on an inner product space `E` of arbitrary dimension. Two related fields from `V × E`
to `W × E` (`TopComb.LeraySchauder.RelatedFields`) are equivariantly homotopic on a closed set `N`.
Let `T` be a maximal torus.

* `TopComb.LeraySchauder.RelatedFields.exists_windingNumber_sub_eq_mul_finsum`: if there is an
  isotropy model for `T`, the difference of the winding numbers is `a ∑ b K * χ(G / K)`, where the
  sum is over the isotropy groups `K ≥ T` of points outside `N` with `dim V^K = dim W^K`. The
  integer `a` depends only on the representations;
* `TopComb.LeraySchauder.RelatedFields.dvd_windingNumber_sub_of_isMaximalTorus`: the congruence of
  the winding numbers modulo a common divisor of these Euler characteristics.

These statements are analogues for compact vector fields of Theorem 3.2 and Corollary 3.5 of
A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (1996).
-/

@[expose] public section

noncomputable section

open Set Module TauCeti TopComb.Cech TopComb.OrbitDegree

namespace TopComb.LeraySchauder.RelatedFields

variable {G V W : Type} {E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (E ≃ₗᵢ[ℝ] E)} {Ω N : Set (V × E)}
  {A A' : V × E → W × E} (h : RelatedFields τ ρ σ Ω N A A')
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hτ : ∀ x, Continuous fun g => τ g x)
  (hρ : ∀ x, Continuous fun g => ρ g x) (hσ : ∀ x, Continuous fun g => σ g x) {T : Subgroup G}
  (hT : TauCeti.Lie.IsMaximalTorus T)
  (hd : ∀ p ∈ Ω, p ∉ N → T ≤ isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2 →
    finrank ℝ (fixedVec τ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) ≤
      finrank ℝ (fixedVec ρ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)))

include h hG hτ hρ hσ hT hd

/-- **The difference of the winding numbers for a compact Lie group.** Let `D` be an isotropy model
for the maximal torus `T`, and let `dim V^K ≤ dim W^K` for the isotropy groups `K ≥ T` of the points
of `Ω \ N`. There are integers `b K`, zero except for finitely many isotropy groups `K ≥ T` of
points of `Ω \ N` with `dim V^K = dim W^K`, such that the difference of the winding numbers is
`a ∑ b K * χ(G / K)`. The integer `a` is the degree of `D`, up to sign. It does not depend on the
fields, on `Ω` and on `N`. -/
theorem exists_windingNumber_sub_eq_mul_finsum (D : IsotropyModel τ ρ T) (S : V ≃L[ℝ] W)
    (L : fixedVec τ T ≃L[ℝ] fixedVec ρ T) :
    ∃ b : Subgroup G → ℤ, b.support.Finite ∧
      (∀ K, b K ≠ 0 → K ∈ regionTypes τ ρ σ Ω N ∧ T ≤ K) ∧
      windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω -
        windingNumber (fun p => (S.symm (A' p).1, p.2 - (A' p).2)) Ω =
          rowDegree L D.c univ * brouwerDegree (fun v => S.symm (D.c v)) univ 0 *
            ∑ᶠ K, b K * eulerChar (G ⧸ K) ∅ := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hW := relIndex_normalizer_maximalTorus_ne_zero hG hT
  obtain ⟨b, hb, hbK, h1⟩ := h.exists_rowWinding_sub_eq_finsum hW
    (finite_isotropyGroups hG hτ hT.isTorus.isClosed hW) hd L
  refine ⟨b, hb, hbK, ?_⟩
  rw [h.windingNumber_sub_eq_of_isTorus hG hτ hρ hσ hT.isTorus D S L, h1]
  congr 1
  refine finsum_congr fun K => ?_
  by_cases h2 : b K = 0
  · rw [h2, zero_mul, zero_mul]
  · obtain ⟨⟨p, -, -, rfl, -⟩, hTK⟩ := hbK K h2
    rw [eulerChar_quotient_eq_relIndex hG hT ((isClosed_eq (hτ _) continuous_const).inter
      (isClosed_eq (hσ _) continuous_const)) hTK]

/-- **Congruence of the winding numbers for a compact Lie group.** Let `dim V^K ≤ dim W^K` for the
isotropy groups `K ≥ T` of the points of `Ω \ N`. For the maximal torus `T` let `dim V^T ≠ dim W^T`,
or let `dim V^{T ∩ G_v} ≤ dim W^{T ∩ G_v}` for all `v` in `V`. If the
integer `q` divides `χ(G / K)` for all isotropy groups `K ≥ T` of points of `Ω \ N` with
`dim V^K = dim W^K`, it divides the difference of the winding numbers. -/
theorem dvd_windingNumber_sub_of_isMaximalTorus
    (hdT : finrank ℝ (fixedVec τ T) ≠ finrank ℝ (fixedVec ρ T) ∨ ∀ v : V,
      finrank ℝ (fixedVec τ (T ⊓ isotropyGroup τ v)) ≤
        finrank ℝ (fixedVec ρ (T ⊓ isotropyGroup τ v))) (S : V ≃L[ℝ] W) {q : ℤ}
    (hq : ∀ K ∈ regionTypes τ ρ σ Ω N, T ≤ K → q ∣ eulerChar (G ⧸ K) ∅) :
    q ∣ windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω -
      windingNumber (fun p => (S.symm (A' p).1, p.2 - (A' p).2)) Ω := by
  have := hG.t2Space
  by_cases h0 : finrank ℝ (fixedVec τ T) = finrank ℝ (fixedVec ρ T)
  swap
  · rw [h.windingNumber_eq_of_isTorus hG hτ hρ hσ hT.isTorus (Or.inl h0) S, sub_self]
    exact dvd_zero _
  · have hdL := hdT.resolve_left fun h1 => h1 h0
    obtain ⟨D⟩ := exists_isotropyModel_of_isClosed hG hτ hρ hT.isTorus.isClosed h0 hdL
    obtain ⟨b, -, hbK, h1⟩ :=
      h.exists_windingNumber_sub_eq_mul_finsum hG hτ hρ hσ hT hd D S D.A
    rw [h1]
    refine Dvd.dvd.mul_left (finsum_induction (fun x => q ∣ x) (dvd_zero _)
      (fun _ _ => dvd_add) fun K => ?_) _
    by_cases h2 : b K = 0
    · rw [h2, zero_mul]
      exact dvd_zero _
    · exact Dvd.dvd.mul_left (hq K (hbK K h2).1 (hbK K h2).2) _

end TopComb.LeraySchauder.RelatedFields
