module

public import KushkuleyBalanov.Chapter1.RegularCut
public import KushkuleyBalanov.Chapter3.GeneralPosition
public import TopComb.Index.EquivHopf.ManifoldBall
import TopComb.Homotopy.Freudenthal.Product
import TauCeti.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.UrysohnsLemma

/-!
# Chapter 3. General position outside a prescribed neighbourhood

Prescribed data on K can meet any of the subspaces. Confine the interpolation to
an arbitrarily small invariant neighbourhood of K with regular boundary. The
dimension estimates then hold on the whole compact free complement.
-/

@[expose] public section

open Module Set Metric TopologicalSpace TopComb TopComb.EquivHopf TauCeti
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {E M V : Type} {G ι : Type*} [Group G] [Finite G] [Finite ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [MetrizableSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
  (L : ι → Submodule ℝ V)

include hτ hρ in
/-- **Lemma B on the free complement from Lemma 1.18.** No avoidance condition is
required on K. On the regular sublevel the extension agrees with a smooth map to
the open ball. The extension is continuous on the whole manifold. -/
theorem lemma_B_free_complement {k : ℕ} (hdim : finrank ℝ E + k + 1 = finrank ℝ V)
    {K W : Set M} (hc : IsClosed K) (hK : ∀ g x, x ∈ K → τ g x ∈ K)
    (hf : ∀ x ∉ K, ∀ g, τ g x = x → g = 1) (ho : IsOpen W) (hKW : K ⊆ W)
    (f : C(K, V)) (he : ∀ g (x : K), f ⟨τ g x, hK g x x.2⟩ = ρ g (f x))
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    ∃ (b : M → ℝ) (a : ℝ) (F : C(M, V)), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ b ∧
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) b a ∧ (∀ g x, b (τ g x) = b x) ∧
      K ⊆ {x | a < b x} ∧ closure {x | a < b x} ⊆ W ∧
      (∀ g x, F (τ g x) = ρ g (F x)) ∧ (∀ x : K, F x = f x) ∧ (∀ x, ‖F x‖ ≤ 1) ∧
      (∃ H : M → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H ∧ (∀ x, ‖H x‖ < 1) ∧
        EqOn F H {x | b x ≤ a}) ∧
      ∀ i, GeneralPositionBound k (L i) (subspaceTrace ρ (L i) {x | b x ≤ a} F) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof E M
  obtain ⟨b, a, hsm, hr, hbe, hlt, hgt⟩ :=
    exists_invariant_regular_cut τ hτ hc hK ho hKW
  have hsmall : closure {x | a < b x} ⊆ W := by
    have hsub : closure {x | a < b x} ⊆ {x | a ≤ b x} :=
      closure_minimal (fun x h => show a ≤ b x from le_of_lt (show a < b x from h))
        (isClosed_le continuous_const hsm.continuous)
    exact fun x hx => Classical.byContradiction fun h => (hgt x h).not_ge (hsub hx)
  let C := {x | b x ≤ a}
  have hC : IsCompact C := (isClosed_le hsm.continuous continuous_const).isCompact
  have hfree (x : M) (hx : x ∈ C) := hf x (fun h => (hlt x h).not_ge hx)
  obtain ⟨H, hH, hHe, hdist, -, hgen⟩ :=
    lemma_B_approx τ hτ ρ L hdim (F := fun _ => 0) contMDiff_const
      (fun _ _ => (map_zero _).symm) hC hfree isOpen_univ
      (fun _ _ _ => trivial) (subset_univ _) one_pos
  have hnorm : ∀ x, ‖H x‖ < 1 := by simpa using hdist
  obtain ⟨A, hA, ha⟩ :=
    exists_equivariant_vector_extension τ (fun g => (hτ g).continuous) ρ hc hK f he
  have hdis : Disjoint (Iic a) (b '' K) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨x, hk, rfl⟩
    exact (hlt x hk).not_ge hx
  obtain ⟨u, hu, hv, -⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_Iic (hc.isCompact.image hsm.continuous).isClosed hdis
  let B (x : M) := H x + u (b x) • (A x - H x)
  have hB : Continuous B :=
    hH.continuous.add ((u.continuous.comp hsm.continuous).smul (A.continuous.sub hH.continuous))
  let F : C(M, V) := ⟨fun x => FrProd.ballRetract (B x), FrProd.continuous_ballRetract.comp hB⟩
  have hag : EqOn F H C := by
    intro x hx
    change FrProd.ballRetract (B x) = H x
    rw [show B x = H x by simp [B, hu (show b x ∈ Iic a from hx)]]
    exact FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr (hnorm x).le)
  refine ⟨b, a, F, hsm, hr, hbe, fun x hx => hlt x hx, hsmall, ?_, ?_,
    fun x => mem_closedBall_zero_iff.mp (FrProd.ballRetract_mem _), ⟨H, hH, hnorm, hag⟩, ?_⟩
  · intro g x
    have heq : B (τ g x) = ρ g (B x) := by simp only [B, hA, hHe, hbe, map_add, map_smul, map_sub]
    change FrProd.ballRetract (B (τ g x)) = ρ g (FrProd.ballRetract (B x))
    rw [heq, FrProd.ballRetract, FrProd.ballRetract, hρ, map_smul]
  · intro x
    have hx : u (b x) = 1 := hv ⟨x, x.2, rfl⟩
    change FrProd.ballRetract (B x) = f x
    rw [show B x = f x by simp [B, hx, ha]]
    exact FrProd.ballRetract_of_mem (mem_closedBall_zero_iff.mpr (hb x))
  · intro i
    have eq : subspaceTrace ρ (L i) C F = subspaceTrace ρ (L i) C H := by
      ext x
      exact and_congr_right fun hx => by rw [hag hx]
    rw [eq]
    exact hgen i

end KushkuleyBalanov
