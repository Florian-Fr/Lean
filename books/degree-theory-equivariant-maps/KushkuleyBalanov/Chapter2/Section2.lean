module

public import KushkuleyBalanov.Chapter2.Section1
public import TopComb.TransformationGroups.LargeFiniteSubgroups

/-!
# Chapter 2, §2.2. Consequences of comparison

An infinite compact Lie group has finite subgroups of unbounded order. Hence the
simultaneous congruences in §2.1 force equality of the two degrees.
-/

@[expose] public section

noncomputable section

open Module Metric TauCeti TopComb.EquivHopf
open scoped ContDiff Manifold

namespace KushkuleyBalanov

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  {G : Type*} [Group G] (τ : G →* Equiv.Perm M) (ρ : G →* (V ≃L[ℝ] V))
  (φ ψ : C(M, sphere (0 : V) 1)) {N : Set M}
  (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
  (hφ : ∀ g x, (φ (τ g x) : V) = ρ g (φ x))
  (hψ : ∀ g x, (ψ (τ g x) : V) = ρ g (ψ x))
  (hN : ∀ g x, x ∈ N → τ g x ∈ N)
  (hf : ∀ x ∉ N, ∀ g, τ g x = x → g = 1)
  (h : EquivariantlyHomotopicOn τ ρ φ ψ hN)

include hτ hρ hφ hψ hf h in
/-- **Corollary 2.4**, finite groups. The degree difference is divisible by the order
of the group whenever the action outside the homotopy set is free. -/
theorem corollary_2_4_finite [Finite G] :
    (Nat.card G : ℤ) ∣ o.degree oS hE ψ - o.degree oS hE φ :=
  Int.modEq_iff_dvd.mp (theorem_2_1 o hE oS τ ρ φ ψ hτ hρ hφ hψ hN hf h)

include hτ hρ hφ hψ hf h in
/-- **Corollary 2.4**, infinite compact Lie groups. -/
theorem corollary_2_4_infinite [TopologicalSpace G] [CompactSpace G] [Infinite G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    o.degree oS hE φ = o.degree oS hE ψ := by
  exact (sub_eq_zero.mp (TopComb.eq_zero_of_forall_finite_subgroup_card_dvd hG
    (finite_subgroup_card_dvd_degree_sub o hE oS τ ρ φ ψ hτ hρ hφ hψ hN hf h))).symm

include hτ hρ hφ hψ hf h in
/-- **Corollary 2.4** (p. 37), smooth source and orthogonal target. In the infinite
case the modulus `Nat.card G` is zero and congruence means equality. -/
theorem corollary_2_4 [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (Nat.card G : ℤ)] := by
  rcases finite_or_infinite G with hfin | hinf
  · exact theorem_2_1 o hE oS τ ρ φ ψ hτ hρ hφ hψ hN hf h
  · rw [corollary_2_4_infinite o hE oS τ ρ φ ψ hτ hρ hφ hψ hN hf h hG]

include hτ hρ hφ hψ in
/-- Comparison for a free finite action requires no homotopy data. -/
theorem corollary_2_4_free [Finite G] (hfree : ∀ x g, τ g x = x → g = 1) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (Nat.card G : ℤ)] := by
  exact theorem_2_1 o hE oS τ ρ φ ψ hτ hρ hφ hψ (N := ∅)
    (by simp) (fun x _ => hfree x)
    ⟨φ.comp ⟨fun z => z.1.val, by fun_prop⟩, fun _ x => x.property.elim,
      fun x => x.property.elim, fun x => x.property.elim⟩

include hτ hρ hφ hψ in
/-- If the maps coincide on every nonfree orbit, use the constant homotopy there. -/
theorem corollary_2_4_of_eq [Finite G]
    (he : ∀ x ∈ nonfreeSet τ, φ x = ψ x) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (Nat.card G : ℤ)] := by
  refine theorem_2_1 o hE oS τ ρ φ ψ hτ hρ hφ hψ (nonfreeSet_invariant τ)
    (fun _ hx g hg => Classical.byContradiction fun hn => hx ⟨g, hn, hg⟩) ?_
  exact ⟨φ.comp ⟨fun z => z.1.val, by fun_prop⟩, fun g x _ => hφ g x, fun _ => rfl,
    fun x => he x x.property⟩

end KushkuleyBalanov
