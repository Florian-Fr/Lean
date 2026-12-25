module

public import KushkuleyBalanov.Chapter4.MManifold
public import TopComb.LeraySchauder.WindingNumber
public import TopComb.TransformationGroups.LargeFiniteSubgroups
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TopComb.LeraySchauder.CyclicComparison
import TopComb.LeraySchauder.OneOrbitType

/-!
# Chapter 4, §4.2. The winding number of an equivariant compact vector field

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
§4.2.1, pp. 81–83.

A group acts on a Euclidean space `E` of arbitrary dimension in two ways by linear isometries,
`G₁` on the source and `G₂` on the target. The winding number of a compact vector field on the
boundary of `Ω` is `TopComb.LeraySchauder.windingNumber`. Theorem 4.1 compares the winding numbers
of two equivariant compact vector fields that are equivariantly homotopic on an invariant set.
-/

@[expose] public section

open Set Module TopComb TopComb.LeraySchauder

namespace KushkuleyBalanov

/-- The map `Φ` takes the action `G₁` to the action `G₂` on the set `s`. -/
def IsEquivariantOn {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G₁ G₂ : G →* (E ≃ₗᵢ[ℝ] E)) (Φ : E → E) (s : Set E) : Prop :=
  ∀ g, ∀ x ∈ s, Φ (G₁ g x) = G₂ g (Φ x)

/-- **Equivariant homotopy on a pair** (p. 74). There is a compact equivariant deformation of the
restrictions of `Φ` and `Ψ` to `N`, that is a homotopy `K (t, ·)`, `0 ≤ t ≤ 1`, of equivariant maps
with `x - K (t, x)` compact, that has no zeros on the subset `A` of `N`. -/
def EquivariantlyHomotopicOnPair {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G₁ G₂ : G →* (E ≃ₗᵢ[ℝ] E)) (Φ Ψ : E → E) (N A : Set E) : Prop :=
  ∃ K : ℝ × E → E, IsCompactMapOn (fun p => p.2 - K p) (Icc 0 1 ×ˢ N) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsEquivariantOn G₁ G₂ (fun x => K (t, x)) N) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, K (t, x) ≠ 0) ∧
        (∀ x ∈ N, K (0, x) = Φ x) ∧ ∀ x ∈ N, K (1, x) = Ψ x

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (G₁ G₂ : G →* (E ≃ₗᵢ[ℝ] E)) {Ω N : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
  (hΩi : ∀ g, G₁ g '' Ω = Ω) (hN : IsClosed N) (hNi : ∀ g, ∀ x ∈ N, G₁ g x ∈ N) {Φ Ψ : E → E}
  (hΦ : IsCompactField Φ (closure Ω)) (hΨ : IsCompactField Ψ (closure Ω))
  (hΦe : IsEquivariantOn G₁ G₂ Φ (closure Ω)) (hΨe : IsEquivariantOn G₁ G₂ Ψ (closure Ω))
  (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) (hΨ0 : ∀ x ∈ frontier Ω, Ψ x ≠ 0)
  (hK : EquivariantlyHomotopicOnPair G₁ G₂ Φ Ψ N (N ∩ frontier Ω))

include hΩ hb hΩi hN hNi hΦ hΨ hΦe hΨe hΦ0 hΨ0 hK

/-- **Corollary 4.1** (p. 83). Under the assumptions of Theorem 4.1 let the action `G₁` of the
finite cyclic group be free on `frontier Ω \ N`. The winding numbers are congruent modulo the order
of the group. For a free action no hypothesis on the boundary of `Ω` is needed. -/
theorem corollary_4_1 [Finite G] [IsCyclic G]
    (hfree : ∀ x ∈ frontier Ω, x ∉ N → ∀ g, G₁ g x = x → g = 1) :
    windingNumber Φ Ω ≡ windingNumber Ψ Ω [ZMOD (Nat.card G : ℤ)] := by
  obtain ⟨K, hKc, hKe, hK0, hKΦ, hKΨ⟩ := hK
  refine (Int.modEq_iff_dvd.2 ?_).symm
  exact card_dvd_windingNumber_sub G₁ G₂ hΩ hb (fun g x hx => hΩi g ▸ mem_image_of_mem _ hx) hN hNi
    hfree hΦ hΨ hΦe hΨe hΦ0 hΨ0 (hKc.mono (prod_mono_right inter_subset_left))
    (fun g t ht x hx => hKe t ht g x hx.1) hK0 (fun x hx => hKΦ x hx.1) fun x hx => hKΨ x hx.1

/-- **Theorem 4.1** (pp. 81–82). Let `G₁` and `G₂` be two isometric linear actions of a finite
cyclic group `G` on a Hilbert space. Let `Ω` be a bounded open region, invariant under `G₁`, whose
boundary is an M-manifold, and let `N` be a closed invariant set such that the action `G₁` on
`frontier Ω \ N` has one orbit type `(H)`. If `Φ` and `Ψ` are equivariant compact vector fields on
the closure of `Ω`, without zeros on the boundary, that are equivariantly homotopic on
`(N, N ∩ frontier Ω)`, their winding numbers are congruent modulo `|G / H|`. The group is
commutative, so all points of `frontier Ω \ N` have the stabilizer `H`. Completeness of the space is
not needed. -/
theorem theorem_4_1 [Finite G] [IsCyclic G] (hM : IsMManifoldBoundary Ω) (H : Subgroup G)
    (hH : ∀ x ∈ frontier Ω, x ∉ N → ∀ g, G₁ g x = x ↔ g ∈ H) :
    windingNumber Φ Ω ≡ windingNumber Ψ Ω [ZMOD (H.index : ℤ)] := by
  obtain ⟨K, hKc, hKe, hK0, hKΦ, hKΨ⟩ := hK
  rcases (frontier Ω \ N).eq_empty_or_nonempty with hemp | hne
  · -- The homotopy is defined on the whole boundary.
    have hsub : frontier Ω ⊆ N := sdiff_eq_empty.1 hemp
    have h1 := windingNumber_eq_of_homotopy hΩ hb (hKc.mono (prod_mono_right hsub))
      fun t ht x hx => hK0 t ht x ⟨hsub hx, hx⟩
    rw [windingNumber_congr fun x hx => hKΦ x (hsub hx),
      windingNumber_congr fun x hx => hKΨ x (hsub hx)] at h1
    rw [h1]
  · have hfi (g : G) (x : E) (hx : x ∈ frontier Ω) : G₁ g x ∈ frontier Ω := by
      have h1 : G₁ g '' frontier Ω = frontier Ω := by
        have h2 := (G₁ g).toHomeomorph.image_frontier Ω
        rwa [show (G₁ g).toHomeomorph '' Ω = Ω from hΩi g] at h2
      exact h1 ▸ mem_image_of_mem _ hx
    refine (Int.modEq_iff_dvd.2 ?_).symm
    exact index_dvd_windingNumber_sub G₁ G₂ H
      (fun g hg => hM.eq_one_of_fixed G₁ hΩ hb hfi hN hne fun x hx => (hH x hx.1 hx.2 g).2 hg)
      hΩ hb (fun g x hx => hΩi g ▸ mem_image_of_mem _ hx) hN hNi
      (fun x hx hxN g => (hH x hx hxN g).1) hΦ hΨ hΦe hΨe hΦ0 hΨ0
      (hKc.mono (prod_mono_right inter_subset_left)) (fun g t ht x hx => hKe t ht g x hx.1) hK0
      (fun x hx => hKΦ x hx.1) fun x hx => hKΨ x hx.1

/-- The winding numbers agree if the group has elements of arbitrarily large finite order and acts
freely on `frontier Ω \ N`. -/
theorem windingNumber_eq_of_unbounded_orders (hG : ∀ n : ℕ, ∃ g : G, n < orderOf g)
    (hfree : ∀ x ∈ frontier Ω, x ∉ N → ∀ g, G₁ g x = x → g = 1) :
    windingNumber Φ Ω = windingNumber Ψ Ω := by
  obtain ⟨g, hg⟩ := hG (windingNumber Φ Ω - windingNumber Ψ Ω).natAbs
  have : Finite (Subgroup.zpowers g) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; omega)
  have hdvd : (Nat.card (Subgroup.zpowers g) : ℤ) ∣
      windingNumber Φ Ω - windingNumber Ψ Ω := by
    refine Int.modEq_iff_dvd.1 (corollary_4_1 (G₁.comp (Subgroup.zpowers g).subtype)
      (G₂.comp (Subgroup.zpowers g).subtype) hΩ hb (fun k => hΩi k) hN (fun k => hNi k) hΦ hΨ
      (fun k => hΦe k) (fun k => hΨe k) hΦ0 hΨ0 ?_
      fun x hx hxN k hk => Subtype.ext (hfree x hx hxN k hk)).symm
    obtain ⟨K, hKc, hKe, hK0, hKΦ, hKΨ⟩ := hK
    exact ⟨K, hKc, fun t ht k => hKe t ht k, hK0, hKΦ, hKΨ⟩
  exact sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hg))

/-- **Corollary 4.2** (p. 83). Under the assumptions of Theorem 4.1 let `G` be algebraically
isomorphic to an infinite compact Lie group, and let the action `G₁` be free on `frontier Ω \ N`.
The two winding numbers are equal. The compact group is a Lie group, as in Lemma 2.3. No continuity
of the actions in the group variable is assumed. -/
theorem corollary_4_2 {L : Type*} [Group L] [TopologicalSpace L] [CompactSpace L] [Infinite L]
    (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) (e : G ≃* L)
    (hfree : ∀ x ∈ frontier Ω, x ∉ N → ∀ g, G₁ g x = x → g = 1) :
    windingNumber Φ Ω = windingNumber Ψ Ω := by
  refine windingNumber_eq_of_unbounded_orders G₁ G₂ hΩ hb hΩi hN hNi hΦ hΨ hΦe hΨe hΦ0 hΨ0 hK
    (fun n => ?_) hfree
  obtain ⟨g, hg⟩ := exists_orderOf_eq_of_infinite_compactLieGroup hL (Nat.succ_pos n)
  exact ⟨e.symm g, by rw [e.symm.orderOf_eq, hg]; exact Nat.lt_succ_self n⟩

/-- **Remark 4.1** (p. 84), free complement. Let `G` be an arbitrary finite group and let the
operators `G₁ g - G₂ g` have finite rank. This holds for maps `(x, y) ↦ (f₁(x, y), y - f₂(x, y))`
from `V × E` to `W × E` with `V` and `W` finite-dimensional of the same dimension, after an
isometric identification of `W` with `V`. If the action `G₁` is free on `frontier Ω \ N`, the
winding numbers of two equivariant compact fields that are equivariantly homotopic on `N` are
congruent modulo the order of the group. -/
theorem remark_4_1_free [Finite G]
    (hG : ∀ g, ∃ T : Submodule ℝ E, FiniteDimensional ℝ T ∧ ∀ x, G₁ g x - G₂ g x ∈ T)
    (hfree : ∀ x ∈ frontier Ω, x ∉ N → ∀ g, G₁ g x = x → g = 1) :
    windingNumber Φ Ω ≡ windingNumber Ψ Ω [ZMOD (Nat.card G : ℤ)] := by
  obtain ⟨K, hKc, hKe, hK0, hKΦ, hKΨ⟩ := hK
  refine (Int.modEq_iff_dvd.2 ?_).symm
  exact card_dvd_windingNumber_sub_of_approx G₁ G₂
    (hasInvariantApproximations_of_finite_rank _ _ hG) hΩ hb
    (fun g x hx => hΩi g ▸ mem_image_of_mem _ hx) hN hNi hfree hΦ hΨ hΦe hΨe hΦ0 hΨ0
    (hKc.mono (prod_mono_right inter_subset_left)) (fun g t ht x hx => hKe t ht g x hx.1) hK0
    (fun x hx => hKΦ x hx.1) fun x hx => hKΨ x hx.1

omit hΩ hb hΩi hN hNi hΦ hΨ hΦe hΨe hΦ0 hΨ0 hK in
/-- **Theorem 4.2(a), (b)** (p. 83) for free actions on a Euclidean space. Let a compact Lie group
act on the space by linear isometries, let `Ω` be a bounded open invariant region that contains zero
and let the action be free on the boundary of `Ω`. The winding number of an equivariant compact
vector field on `Ω`, without zeros on the boundary, is congruent to one modulo the order of the
group, and it is equal to one if the group is infinite, where the modulus is zero. -/
theorem theorem_4_2_free [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΩi : ∀ g, G₁ g '' Ω = Ω) (h0 : 0 ∈ Ω)
    (hfree : ∀ x ∈ frontier Ω, ∀ g, G₁ g x = x → g = 1)
    (hΦ : IsCompactField Φ (closure Ω)) (hΦe : IsEquivariantOn G₁ G₁ Φ (closure Ω))
    (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) :
    windingNumber Φ Ω ≡ 1 [ZMOD (Nat.card G : ℤ)] := by
  have key (H : Subgroup G) [Finite H] : (Nat.card H : ℤ) ∣ windingNumber Φ Ω - 1 :=
    card_dvd_windingNumber_sub_one (G₁.comp H.subtype) hΩ hb
      (fun g x hx => hΩi g ▸ mem_image_of_mem _ hx) h0
      (fun x hx g hg => Subtype.ext (hfree x hx g hg)) hΦ (fun g => hΦe g) hΦ0
  refine (Int.modEq_iff_dvd.2 ?_).symm
  cases finite_or_infinite G with
  | inl h => simpa using key ⊤
  | inr h => exact eq_zero_of_forall_finite_subgroup_card_dvd hG (fun H _ => key H) ▸ dvd_zero _

end KushkuleyBalanov
