import SphericalRips.RipsKatzProofFlower
import SphericalRips.RipsKatzConnect
import SphericalRips.RipsAreaCardinal

/-!
# Unconditional forms of the results that assumed Katz's tiling lemma

`katzTiling : KatzTiling` (`RipsKatzProofFlower`) proves Katz's Lemma 3.2 (Katz, *Diameter-extremal
subsets of spheres*, Discrete Comput. Geom. **4** (1989)). Applying it removes the hypothesis
`hK : KatzTiling` from the results of `RipsKatzCount`, `RipsKatzConnect`,
`RipsAreaTiling` and `RipsAreaCardinal`. Each `*_uncond` theorem has the statement of
the conditional one without `hK`.
-/

noncomputable section

open Finset Real
open Convex TopComb.Polytopes
open scoped RealInnerProductSpace

namespace SphericalRips

variable {S : Finset (Eu 3)} {a : ℝ}

/-! ## Katz's count and its consequences -/

/-- **Katz's count** (Katz 1989, Theorem 1): `∑ |T(x)| = 4q - 4`. -/
theorem IsStressedSet.sum_card_tightNbrs_eq_uncond (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    ∑ x ∈ S, (tightNbrs S a x).card = 4 * S.card - 4 :=
  hS.sum_card_tightNbrs_eq katzTiling ha

/-- There are `4q - 4` ordered, i.e. `2q - 2` unordered, tight pairs. -/
theorem IsStressedSet.card_tightPairs_eq_uncond (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ⟪p.1, p.2⟫ = -a).card = 4 * S.card - 4 :=
  hS.card_tightPairs_eq katzTiling ha

/-- **The polar-body identity**: `{w | ∀ x ∈ S, -a ≤ ⟪x, w⟫} = conv S` (anti-self-polarity). -/
theorem polarBody_eq_convexHull_uncond (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    polarBody S a = convexHull ℝ (S : Set (Eu 3)) :=
  polarBody_eq_convexHull katzTiling hS ha

/-- **The facets of `conv S` are exactly the faces `F_x`.** -/
theorem exists_eq_tightFace_of_isFacet_uncond (hS : IsStressedSet S a) (ha : a < 1 / 2)
    {G : Set (Eu 3)} (hG : IsFacet (convexHull ℝ (S : Set (Eu 3))) G) :
    ∃ x ∈ S, G = tightFace S a x :=
  exists_eq_tightFace_of_isFacet katzTiling hS ha hG

/-- `HasKatzAreaTiling` reduces to its area clause. -/
theorem hasKatzAreaTiling_iff_uncond :
    HasKatzAreaTiling ↔ ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 →
      IsStressedSet S a →
        ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π :=
  hasKatzAreaTiling_iff katzTiling

/-- The bipartite double cover of the tight graph is connected. -/
theorem IsStressedSet.connected_tightCover_uncond (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    (tightCover S a).Connected :=
  hS.connected_tightCover katzTiling ha

/-- The tight graph is connected. -/
theorem IsStressedSet.connected_tightGraph_uncond (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    (tightGraph S a).Connected :=
  hS.connected_tightGraph katzTiling ha

/-- **The reduction to graphs** (manuscript, Appendix A, properties (1)–(4)), unconditionally. -/
theorem IsStressedSet.tightGraph_reduction_uncond (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ⟪p.1, p.2⟫ = -a).card = 4 * S.card - 4 ∧
      (∀ x ∈ S, 3 ≤ (tightNbrs S a x).card) ∧
      (∀ y ∈ S, ∀ z ∈ S, y ≠ z → (tightNbrs S a y ∩ tightNbrs S a z).card ≤ 2) ∧
      TopComb.IsPlanarGraph (tightCover S a) ∧ (tightCover S a).Connected ∧
      (tightGraph S a).Connected :=
  hS.tightGraph_reduction katzTiling ha

/-! ## The area clause and `thm:cardinal` -/

/-- The areas of the polar triangles sum to `4π`. -/
theorem IsStressedSet.sum_triArea_uncond (hS : IsStressedSet S a) (ha : a < 1 / 2)
    (R : (x : S) → PolarRep S a x) : ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π :=
  hS.sum_triArea katzTiling ha R

/-- The area clause of `HasKatzAreaTiling`. -/
theorem katzArea_clause_uncond : ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a →
    a < 1 / 2 → IsStressedSet S a →
      ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π :=
  katzArea_clause katzTiling

/-- **`HasKatzAreaTiling` holds.** -/
theorem hasKatzAreaTiling_uncond : HasKatzAreaTiling :=
  hasKatzAreaTiling_of_katzTiling katzTiling

/-- **`HasPolarTiling` holds.** -/
theorem hasPolarTiling_uncond : HasPolarTiling :=
  hasPolarTiling_of_katzTiling katzTiling

/-- **`HasPolarPartition` holds.** -/
theorem hasPolarPartition_uncond : HasPolarPartition :=
  hasPolarPartition_of_katzTiling katzTiling

/-- **Theorem `thm:cardinal`, bound**: `|S| ≤ p + 1`, and `|S| ≤ p` if `a < a_p`. -/
theorem card_le_uncond {p : ℕ} (hp3 : 2 < p) {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a)
    (ha : a ≤ aP p) (hS : IsStressedSet S a) : S.card ≤ p + 1 ∧ (a < aP p → S.card ≤ p) :=
  card_le_of_katzTiling katzTiling hp3 h13 ha hS

/-- **Theorem `thm:cardinal`, equality case**, every odd `p ≥ 3`. -/
theorem cardinal_eq_pyramid_uncond {p : ℕ} (hp : Odd p) (hp3 : 2 < p) {S : Finset (Eu 3)}
    {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a)
    (hcard : S.card = p + 1) :
    a = aP p ∧ ∃ e : Option (Fin p) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid p i) = e i :=
  cardinal_eq_pyramid_of_katzTiling katzTiling hp hp3 h13 ha hS hcard

/-- **Theorem `thm:cardinal`** (as stated in the manuscript), unconditionally. -/
theorem thm_cardinal_uncond {p : ℕ} (hp : Odd p) (hp3 : 2 < p) {ι : Type} [Fintype ι]
    (x : ι → Eu 3) (hx : IsUnit x) {D : ℝ} (hD0 : 0 < D) (hDp : D ≤ rP p)
    (hb : PairBound x (-cos D)) {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0) :
    (stressedSupport x w).card ≤ p + 1 ∧ (D < rP p → (stressedSupport x w).card ≤ p) ∧
      ((stressedSupport x w).card = p + 1 ↔ D = rP p ∧
        ∃ e : Option (Fin p) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
          ∀ i, L (pyramid p i) = e i) :=
  thm_cardinal katzTiling hp hp3 x hx hD0 hDp hb hw hw0

end SphericalRips
