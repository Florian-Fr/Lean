module

public import KushkuleyBalanov.Chapter3.RegularDimension
public import TopComb.Index.EquivHopf.ManifoldTransverse
import TauCeti.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Chapter 3. Equivariant general position

Lemma B for smooth actions on manifolds without boundary. Use the quotient by each
subspace, including all group translates in the same perturbation problem. A negative
expected dimension forces the inverse image to be empty.
-/

@[expose] public section

open Module Set Topology TopologicalSpace TauCeti TopComb.EquivHopf
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {E M V G ι : Type*} [Group G] [Finite G] [Finite ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [MetrizableSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V)) (L : ι → Submodule ℝ V)

/-- The inverse image of the union of the translates of L, restricted to C. -/
def subspaceTrace (ρ : G →* (V ≃L[ℝ] V)) (L : Submodule ℝ V) (C : Set M) (f : M → V) :
    Set M :=
  {x ∈ C | ∃ g : G, ρ g⁻¹ (f x) ∈ L}

/-- The three dimension ranges of Lemma B for one subspace and all its translates. -/
def GeneralPositionBound (k : ℕ) (L : Submodule ℝ V) (S : Set M) : Prop :=
  HasCoveringDimLE S (finrank ℝ L - k - 1) ∧
  (finrank ℝ L ≤ k → S = ∅) ∧ (finrank ℝ L = k + 1 → S.Finite)

/-- Expected dimension, avoidance, and finiteness for an n-dimensional source. -/
def GeneralPositionInDim (n : ℕ) (L : Submodule ℝ V) (S : Set M) : Prop :=
  HasCoveringDimLE S (n - finrank ℝ (V ⧸ L)) ∧
  (n < finrank ℝ (V ⧸ L) → S = ∅) ∧ (n = finrank ℝ (V ⧸ L) → S.Finite)

omit [MetrizableSpace M] in
/-- In the dimension range of Lemma B the codimension formulation recovers
its usual three bounds. -/
theorem generalPositionInDim_iff_generalPositionBound {n k : ℕ} (L : Submodule ℝ V)
    (S : Set M) (hd : n + k + 1 = finrank ℝ V) :
    GeneralPositionInDim n L S ↔ GeneralPositionBound k L S := by
  have := L.finrank_quotient_add_finrank
  unfold GeneralPositionInDim GeneralPositionBound
  rw [show n - finrank ℝ (V ⧸ L) = finrank ℝ L - k - 1 by omega,
    show n < finrank ℝ (V ⧸ L) ↔ finrank ℝ L ≤ k by omega,
    show n = finrank ℝ (V ⧸ L) ↔ finrank ℝ L = k + 1 by omega]

omit [MetrizableSpace M] in
/-- For equally dimensional source and target the dimension bound is
the dimension of the subspace itself. -/
theorem GeneralPositionInDim.of_eq_dim {n : ℕ} {L : Submodule ℝ V} {S : Set M}
    (h : GeneralPositionInDim n L S) (hd : n = finrank ℝ V) :
    HasCoveringDimLE S (finrank ℝ L) := by
  have := L.finrank_quotient_add_finrank
  have he : n - finrank ℝ (V ⧸ L) = finrank ℝ L := by omega
  exact he ▸ h.1

omit [MetrizableSpace M] [FiniteDimensional ℝ V] in
/-- General position bounds pass to embedded subspaces. -/
theorem GeneralPositionInDim.of_embedding {X : Type*} [TopologicalSpace X]
    [TotallyNormalSpace X] {L : Submodule ℝ V} {A : Set M} {B : Set X} {n : ℕ}
    (h : GeneralPositionInDim n L B) {e : M → X} (he : IsEmbedding e) (hs : MapsTo e A B) :
    GeneralPositionInDim n L A := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((he.comp IsEmbedding.subtypeVal).codRestrict B (fun x => hs x.2)).hasCoveringDimLE h.1
  · intro hn
    exact eq_empty_iff_forall_notMem.mpr fun _ hx => (h.2.1 hn ▸ hs hx : e _ ∈ (∅ : Set X)).elim
  · intro hn
    exact ((h.2.2 hn).preimage he.injective.injOn).subset hs

omit [TopologicalSpace M] [MetrizableSpace M] [Finite G] [FiniteDimensional ℝ V] in
/-- Membership in a translated subspace is the zero equation for its quotient map. -/
theorem subspaceTrace_eq_quotient_zeros (L : Submodule ℝ V) (C : Set M) (H : M → V) :
    subspaceTrace ρ L C H = {x ∈ C | ∃ g : G, L.mkQL (ρ g⁻¹ (H x)) = 0} := by
  ext x
  exact and_congr_right fun _ => exists_congr fun _ => (Submodule.Quotient.mk_eq_zero L).symm

omit [MetrizableSpace M] in
include hτ in
/-- Simultaneous transversality to every translate of the given subspaces.
The perturbation leaves the original map unchanged outside A. -/
theorem lemma_B_approx_transverse [T2Space M] [SecondCountableTopology M]
    {F : M → V} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F)
    (hFe : ∀ g x, F (τ g x) = ρ g (F x))
    {C : Set M} (hC : IsCompact C) (hfree : ∀ x ∈ C, ∀ g, τ g x = x → g = 1)
    {A : Set M} (ho : IsOpen A) (ha : ∀ g x, x ∈ A → τ g x ∈ A) (hCA : C ⊆ A)
    {ε : ℝ} (hε : 0 < ε) :
    haveI (i : ι) : IsClosed (L i : Set V) := (L i).isClosed_of_finiteDimensional
    ∃ H : M → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H ∧ (∀ g x, H (τ g x) = ρ g (H x)) ∧
      (∀ x, ‖H x - F x‖ < ε) ∧ (∀ x ∉ A, H x = F x) ∧
      ∀ i g, ∀ x ∈ C, (L i).mkQL (ρ g⁻¹ (H x)) = 0 →
        IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, V ⧸ L i) (fun y => (L i).mkQL (ρ g⁻¹ (H y))) x := by
  let := Fintype.ofFinite G
  have (i : ι) : IsClosed (L i : Set V) := (L i).isClosed_of_finiteDimensional
  let W := fun j : ι × G => V ⧸ L j.1
  let q (j : ι × G) : V →L[ℝ] W j :=
    (L j.1).mkQL.comp (ρ j.2⁻¹).toContinuousLinearMap
  have hq (j : ι × G) : Function.Surjective (q j) :=
    (L j.1).mkQ_surjective.comp (ρ j.2⁻¹).surjective
  obtain ⟨H, hH, hHe, hdist, heq, hreg⟩ :=
    exists_equivariant_transverse_approx (W := W) q hq τ ρ hτ hF hFe hC hfree ho ha hCA hε
  exact ⟨H, hH, hHe, hdist, heq, fun i g => hreg (i, g)⟩

/-- The three dimension conclusions for a transverse trace. -/
theorem generalPositionInDim_of_transverse [SecondCountableTopology M]
    (P : Submodule ℝ V) [IsClosed (P : Set V)] {C : Set M} (hC : IsCompact C)
    {H : M → V} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H)
    (hr : ∀ g, ∀ x ∈ C, P.mkQL (ρ g⁻¹ (H x)) = 0 →
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, V ⧸ P) (fun y => P.mkQL (ρ g⁻¹ (H y))) x) :
    GeneralPositionInDim (finrank ℝ E) P (subspaceTrace ρ P C H) := by
  rw [subspaceTrace_eq_quotient_zeros]
  refine ⟨lemma_B_dimension ρ P.mkQL hH hr, ?_, lemma_B_finite ρ P.mkQL hH hr hC⟩
  intro h
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, g, hg⟩
  exact lemma_B_avoidance ρ P.mkQL hH hr h g x hx hg

include hτ in
/-- **Lemma B in arbitrary dimensions.** A single supported perturbation gives
the codimension bounds and regular zeros when the zero subspace is listed. -/
theorem lemma_B_approx_in_dim_supported [SecondCountableTopology M]
    {F : M → V} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F)
    (hFe : ∀ g x, F (τ g x) = ρ g (F x))
    {C : Set M} (hC : IsCompact C) (hfree : ∀ x ∈ C, ∀ g, τ g x = x → g = 1)
    {A : Set M} (ho : IsOpen A) (ha : ∀ g x, x ∈ A → τ g x ∈ A) (hCA : C ⊆ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : M → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H ∧ (∀ g x, H (τ g x) = ρ g (H x)) ∧
      (∀ x, ‖H x - F x‖ < ε) ∧ (∀ x ∉ A, H x = F x) ∧
      (∀ i, L i = ⊥ → ∀ x ∈ C, H x = 0 → IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, V) H x) ∧
      ∀ i, GeneralPositionInDim (finrank ℝ E) (L i) (subspaceTrace ρ (L i) C H) := by
  have (i : ι) : IsClosed (L i : Set V) := (L i).isClosed_of_finiteDimensional
  obtain ⟨H, hH, hHe, hdist, heq, hreg⟩ :=
    lemma_B_approx_transverse τ hτ ρ L hF hFe hC hfree ho ha hCA hε
  refine ⟨H, hH, hHe, hdist, heq, ?_, fun i => ?_⟩
  · intro i hi x hx hz
    have hr := hreg i 1 x hx (by rw [hz, map_zero, map_zero])
    have hc := (isRegularPoint_translate_iff ρ (L i).mkQL (L i).mkQ_surjective
      (hH.mdifferentiable (by simp) x) 1).mp hr
    have hk : (L i).mkQL.toLinearMap.ker = ⊥ := (Submodule.ker_mkQ _).trans hi
    rw [hk, Submodule.map_bot, sup_bot_eq, LinearMap.range_eq_top] at hc
    exact isRegularPoint_iff_surjective_mvfderiv.mpr hc
  exact generalPositionInDim_of_transverse ρ (L i) hC hH (hreg i)

include hτ in
/-- Simultaneous transversality gives the estimates of Lemma B without
restricting the difference between the source and target dimensions. -/
theorem lemma_B_approx_in_dim [SecondCountableTopology M]
    {F : M → V} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F)
    (hFe : ∀ g x, F (τ g x) = ρ g (F x))
    {C : Set M} (hC : IsCompact C) (hfree : ∀ x ∈ C, ∀ g, τ g x = x → g = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : M → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H ∧ (∀ g x, H (τ g x) = ρ g (H x)) ∧
      (∀ x, ‖H x - F x‖ < ε) ∧
      (∀ i, L i = ⊥ → ∀ x ∈ C, H x = 0 → IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, V) H x) ∧
      ∀ i, GeneralPositionInDim (finrank ℝ E) (L i) (subspaceTrace ρ (L i) C H) := by
  obtain ⟨H, hH, hHe, hdist, -, hreg, hg⟩ :=
    lemma_B_approx_in_dim_supported τ hτ ρ L hF hFe hC hfree isOpen_univ
      (fun _ _ _ => trivial) (subset_univ _) hε
  exact ⟨H, hH, hHe, hdist, hreg, hg⟩

include hτ in
/-- **Lemma B, approximation on a compact free set.** For a representation of
dimension d + 1 and a manifold of dimension d − k, a single perturbation suffices for
all the subspaces, with no change outside an invariant open neighbourhood. -/
theorem lemma_B_approx [SecondCountableTopology M]
    {k : ℕ} (hdim : finrank ℝ E + k + 1 = finrank ℝ V)
    {F : M → V} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F)
    (hFe : ∀ g x, F (τ g x) = ρ g (F x))
    {C : Set M} (hC : IsCompact C) (hfree : ∀ x ∈ C, ∀ g, τ g x = x → g = 1)
    {A : Set M} (ho : IsOpen A) (ha : ∀ g x, x ∈ A → τ g x ∈ A) (hCA : C ⊆ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : M → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H ∧ (∀ g x, H (τ g x) = ρ g (H x)) ∧
      (∀ x, ‖H x - F x‖ < ε) ∧ (∀ x ∉ A, H x = F x) ∧
      ∀ i, GeneralPositionBound k (L i) (subspaceTrace ρ (L i) C H) := by
  obtain ⟨H, hH, hHe, hdist, heq, -, hg⟩ :=
    lemma_B_approx_in_dim_supported τ hτ ρ L hF hFe hC hfree ho ha hCA hε
  exact ⟨H, hH, hHe, hdist, heq, fun i =>
    (generalPositionInDim_iff_generalPositionBound _ _ hdim).mp (hg i)⟩

variable [CompactSpace M]

include hτ in
/-- **Lemma B, free smooth case.** The map takes values in the open unit ball.
For an orthogonal action the trace is exactly the inverse image of G(B ∩ L). -/
theorem lemma_B {k : ℕ} (hdim : finrank ℝ E + k + 1 = finrank ℝ V)
    (hfree : ∀ x, ∀ g, τ g x = x → g = 1) :
    ∃ H : M → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H ∧ (∀ g x, H (τ g x) = ρ g (H x)) ∧
      (∀ x, ‖H x‖ < 1) ∧
      ∀ i, GeneralPositionBound k (L i) (subspaceTrace ρ (L i) univ H) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof E M
  obtain ⟨H, hH, he, hnorm, -, hd⟩ :=
    lemma_B_approx τ hτ ρ L hdim (F := fun _ => 0) contMDiff_const
      (fun _ _ => (map_zero _).symm) isCompact_univ (fun x _ => hfree x)
      isOpen_univ (fun _ _ _ => trivial) (Subset.refl _) one_pos
  exact ⟨H, hH, he, by simpa using hnorm, hd⟩

omit [TopologicalSpace M] [CompactSpace M]
  [Finite G] [MetrizableSpace M] [FiniteDimensional ℝ V] in
/-- For an invariant region containing the image one can intersect each subspace with
the region before taking its translates. In particular this applies to an invariant ball. -/
theorem subspaceTrace_eq_preimage (L : Submodule ℝ V) (C : Set M)
    {B : Set V} (hB : ∀ g v, v ∈ B → ρ g v ∈ B) {f : M → V} (hf : ∀ x ∈ C, f x ∈ B) :
    subspaceTrace ρ L C f = C ∩ f ⁻¹' (⋃ g : G, ρ g '' (B ∩ (L : Set V))) := by
  ext x
  refine and_congr_right fun hx => ?_
  constructor
  · rintro ⟨g, hg⟩
    refine mem_iUnion.mpr ⟨g, ρ g⁻¹ (f x), ⟨hB _ _ (hf x hx), hg⟩, ?_⟩
    rw [map_inv]
    exact (ρ g).apply_symm_apply _
  · intro hx'
    obtain ⟨g, v, hv, he⟩ := mem_iUnion.mp hx'
    refine ⟨g, ?_⟩
    rw [← he, map_inv]
    exact ((ρ g).symm_apply_apply v).symm ▸ hv.2

end KushkuleyBalanov
