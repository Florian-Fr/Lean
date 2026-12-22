module

public import TopComb.Index.EquivHopf.ManifoldComparison

/-!
# Chapter 2, §2.1. Comparison on the free part

The cylinder formula applies to oriented topological manifolds. For the comparison
principle the source is smooth and the action off the prescribed set is free.
-/

@[expose] public section

noncomputable section

open Set Module Metric TauCeti TopComb.EquivHopf unitInterval
open scoped ContDiff Manifold

namespace KushkuleyBalanov

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

/-- **Lemma 2.1** (p. 32). A single orientation sign works for all extensions into
the ambient vector space, including extensions into the closed ball. -/
theorem lemma_2_1
    (oP : HomologicalOrientation (M × ioo) (E × ℝ) (m + 1 + 1))
    (hP : finrank ℝ (E × ℝ) = m + 1 + 1) (oV : HomologicalOrientation V V (m + 1 + 1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ (φ ψ : C(M, sphere (0 : V) 1)) (F : C(M × I, V)),
      (∀ x, F (x, 0) = (φ x : V)) → (∀ x, F (x, 1) = (ψ x : V)) →
        oP.localDegree oV hP (F.comp ⟨cylι M, continuous_cylι M⟩) 0 =
          ε * (o.degree oS hE ψ - o.degree oS hE φ) :=
  localDegree_cylinder_eq o hE oP hP oV oS

variable {G : Type*} [Group G]
  (τ : G →* Equiv.Perm M) (ρ : G →* (V ≃L[ℝ] V))
  (φ ψ : C(M, sphere (0 : V) 1)) {N : Set M}

/-- Equivariant homotopy on an invariant subset of the source (p. 32). -/
def EquivariantlyHomotopicOn (hN : ∀ g x, x ∈ N → τ g x ∈ N) : Prop :=
  ∃ H : C(N × I, sphere (0 : V) 1),
    (∀ g (x : N) t, (H (⟨τ g x, hN g x x.2⟩, t) : V) = ρ g (H (x, t) : V)) ∧
    (∀ x : N, H (x, 0) = φ x) ∧ (∀ x : N, H (x, 1) = ψ x)

/-- Points having a nonidentity stabilizer. -/
def nonfreeSet : Set M := {x | ∃ g ≠ (1 : G), τ g x = x}

omit [CompactSpace M] [ConnectedSpace M] in
theorem isClosed_nonfreeSet [Finite G] (ht : ∀ g, Continuous (τ g)) :
    IsClosed (nonfreeSet τ) := by
  have he : nonfreeSet τ = ⋃ g : {g : G // g ≠ 1}, {x | τ g x = x} := by
    ext x
    simp [nonfreeSet]
  rw [he]
  exact isClosed_iUnion_of_finite fun g => isClosed_eq (ht g) continuous_id

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem nonfreeSet_invariant (g : G) (x : M) (hx : x ∈ nonfreeSet τ) :
    τ g x ∈ nonfreeSet τ := by
  obtain ⟨a, ha, hax⟩ := hx
  refine ⟨g * a * g⁻¹, fun he => ha ?_, ?_⟩
  · exact mul_left_cancel (show g * a = g * 1 by
      simpa [mul_assoc] using congrArg (· * g) he)
  · simp [Equiv.Perm.mul_apply, hax]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ V] in
/-- An equivariant homotopy restricts to any invariant subspace. -/
theorem EquivariantlyHomotopicOn.mono {hN : ∀ g x, x ∈ N → τ g x ∈ N}
    (h : EquivariantlyHomotopicOn τ ρ φ ψ hN) {B : Set M} (hB : ∀ g x, x ∈ B → τ g x ∈ B)
    (hs : B ⊆ N) : EquivariantlyHomotopicOn τ ρ φ ψ hB := by
  obtain ⟨H, he, h0, h1⟩ := h
  let i : B → N := Set.inclusion hs
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  exact ⟨H.comp ⟨Prod.map i id, hi.prodMap continuous_id⟩, fun g x t => he g (i x) t,
    fun x => h0 (i x), fun x => h1 (i x)⟩

variable [IsManifold 𝓘(ℝ, E) ∞ M]
  (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
  (hφ : ∀ g x, (φ (τ g x) : V) = ρ g (φ x))
  (hψ : ∀ g x, (ψ (τ g x) : V) = ρ g (ψ x))
  (hN : ∀ g x, x ∈ N → τ g x ∈ N)
  (hf : ∀ x ∉ N, ∀ g, τ g x = x → g = 1)
  (h : EquivariantlyHomotopicOn τ ρ φ ψ hN)

include hτ hρ hφ hψ hf h in
/-- **Theorem 2.1′** (p. 32), smooth source and free complement. The only index
occurring on the free part is the order of the group. -/
theorem theorem_2_1_prime [Finite G] :
    ∃ a : ℤ, o.degree oS hE ψ - o.degree oS hE φ = a * (Nat.card G : ℤ) := by
  let := Fintype.ofFinite G
  have hs : nonfreeSet τ ⊆ N := by
    rintro x ⟨g, hg, hx⟩
    by_contra hn
    exact hg (hf x hn g hx)
  obtain ⟨H, hH, h₀, h₁⟩ := EquivariantlyHomotopicOn.mono τ ρ φ ψ h (nonfreeSet_invariant τ) hs
  obtain ⟨a, ha⟩ := card_dvd_degree_sub_manifold o hE oS τ hτ ρ hρ φ ψ hφ hψ
    (isClosed_nonfreeSet τ (fun g => (hτ g).continuous)) (nonfreeSet_invariant τ)
    (fun _ hx g hg => Classical.byContradiction fun hn => hx ⟨g, hn, hg⟩) H hH h₀ h₁
  exact ⟨a, ha.trans (by rw [Nat.card_eq_fintype_card, mul_comm])⟩

include hτ hρ hφ hψ hf h in
/-- **Theorem 2.1** (p. 32), smooth source and free complement. -/
theorem theorem_2_1 [Finite G] :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (Nat.card G : ℤ)] := by
  obtain ⟨a, ha⟩ := theorem_2_1_prime o hE oS τ ρ φ ψ hτ hρ hφ hψ hN hf h
  exact Int.modEq_iff_dvd.mpr ⟨a, ha.trans (mul_comm _ _)⟩

include hτ hρ hφ hψ hf h in
/-- If the action is free outside the homotopy set, restriction to every finite
subgroup gives simultaneous congruences. -/
theorem finite_subgroup_card_dvd_degree_sub (K : Subgroup G) (hK : Finite K) :
    (Nat.card K : ℤ) ∣ o.degree oS hE ψ - o.degree oS hE φ := by
  obtain ⟨H, hH, h₀, h₁⟩ := h
  exact Int.modEq_iff_dvd.mp (theorem_2_1 o hE oS (τ.comp K.subtype) (ρ.comp K.subtype) φ ψ
    (fun g => hτ g) (fun g => hρ g) (fun g => hφ g) (fun g => hψ g)
    (fun g => hN g) (fun x hx g hg => Subtype.ext (hf x hx g hg))
    ⟨H, fun g => hH g, h₀, h₁⟩)

end KushkuleyBalanov
