module

public import TopComb.Index.EquivHopf.ManifoldBall

/-!
# Chapter 1, §1.3. Extension into a representation ball

An equivariant extension regular over zero gives a sphere-valued extension when
the representation dimension exceeds the dimension of the source. In equal
dimensions it gives an extension to the closed ball with finitely many zeros.
The prescribed map on the closed invariant subset need only be continuous.
-/

@[expose] public section

open Set Metric Module TopComb.EquivHopf
open scoped ContDiff Manifold

namespace KushkuleyBalanov

variable {G : Type*} [Group G] [Finite G] {M E V : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
  {K : Set M} (hc : IsClosed K) (hK : ∀ g x, x ∈ K → τ g x ∈ K)
  (hf : ∀ x ∉ K, ∀ g, τ g x = x → g = 1)

include hτ hρ hc hf in
/-- **Corollary 1.4** (p. 27), smooth source. If the dimension of the representation
exceeds that of the source, an equivariant map from the prescribed set to the unit
sphere extends equivariantly over the manifold. -/
theorem corollary_1_4_smooth (hdim : finrank ℝ E < finrank ℝ V)
    (f : C(K, sphere (0 : V) 1))
    (he : ∀ g (x : K), (f ⟨τ g x, hK g x x.2⟩ : V) = ρ g (f x)) :
    ∃ F : C(M, sphere (0 : V) 1), (∀ g x, (F (τ g x) : V) = ρ g (F x)) ∧
      ∀ x : K, F x = f x := by
  let v : C(K, V) := ⟨fun x => f x, continuous_subtype_val.comp f.continuous⟩
  obtain ⟨F, hF, ha, h⟩ := exists_equivariant_sphere_extension_of_finrank_lt
    τ hτ ρ hρ hc hK hf v he hdim (fun x => mem_sphere_zero_iff_norm.mp (f x).2)
  exact ⟨⟨fun x => ⟨F x, mem_sphere_zero_iff_norm.mpr (h x)⟩,
    F.continuous.subtype_mk _⟩, hF, fun x => Subtype.ext (ha x)⟩

include hτ hρ hc hf in
/-- **Corollary 1.5** (pp. 27–28). For a smooth action of a finite group on a closed
smooth manifold, free off the prescribed closed invariant set, a map into the
punctured closed ball of an orthogonal representation of the same dimension extends
equivariantly to the closed ball. Its zero set is finite and lies in the free locus. -/
theorem corollary_1_5 (hdim : finrank ℝ E = finrank ℝ V)
    (f : C(K, (closedBall (0 : V) 1 \ {0} : Set V)))
    (he : ∀ g (x : K), (f ⟨τ g x, hK g x x.2⟩ : V) = ρ g (f x)) :
    ∃ F : C(M, closedBall (0 : V) 1), (∀ g x, (F (τ g x) : V) = ρ g (F x)) ∧
      (∀ x : K, (F x : V) = f x) ∧ {x | (F x : V) = 0}.Finite ∧
      ∀ x, (F x : V) = 0 → ∀ g, τ g x = x → g = 1 := by
  let v : C(K, V) := ⟨fun x => f x, continuous_subtype_val.comp f.continuous⟩
  obtain ⟨F, hF, ha, hb, hfin, h⟩ := exists_equivariant_ball_extension_finite
    τ hτ ρ hρ hc hK hf v he hdim (fun x => mem_closedBall_zero_iff.mp (f x).2.1)
    (fun x => (f x).2.2)
  exact ⟨⟨fun x => ⟨F x, mem_closedBall_zero_iff.mpr (hb x)⟩,
    F.continuous.subtype_mk _⟩, hF, ha, hfin, fun x hx => hf x (h x hx)⟩

end KushkuleyBalanov
