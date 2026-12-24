module

public import KushkuleyBalanov.Chapter3.CylinderPosition
import KushkuleyBalanov.Chapter2.BallExtension

/-!
# Chapter 3. Relative extension around prescribed zeros

In Lemma 3.8, the cylinder map can already have zeros on the part where
the extension must agree with a given map. If those zeros lie in the
interior of the prescribed set, use the closure of its complement as a
test region for general position with respect to the zero subspace.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace Module unitInterval TauCeti
open scoped Manifold ContDiff

namespace KushkuleyBalanov

attribute [local instance] cylinderChartedSpace

variable {E M V : Type} {G ι : Type*} [Group G] [Finite G] [Finite ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [MetrizableSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
  (L : ι → Submodule ℝ V)
  {K : Set (M × I)} (hc : IsClosed K)
  (hK : ∀ g p, p ∈ K → (τ g p.1, p.2) ∈ K)
  (hf : ∀ p ∉ K, ∀ g, τ g p.1 = p.1 → g = 1)
  (f : C(K, V)) (he : ∀ g (p : K), f ⟨(τ g p.val.1, p.val.2), hK g p p.2⟩ = ρ g (f p))
  (hb : ∀ p, ‖f p‖ ≤ 1)

include hτ hρ hc hf he hb

/-- **Ingredient of Lemma 3.8**, extension off a closed set with zero-free frontier.
The prescribed zeros can form arbitrary clusters in its interior. All
zeros outside the set are regular and form a finite set in equal dimensions.
There are none outside the set in strict dimension deficit. -/
theorem lemma_3_8_cylinder_protected (hdim : finrank ℝ E + 1 ≤ finrank ℝ V)
    (hfr : ∀ p : K, p.val ∈ frontier K → f p ≠ 0)
    (D : ι → Set (M × I)) (hd : ∀ i, IsClosed (D i))
    (hn : ∀ i (p : K), p.val ∈ D i → ∀ g, ρ g⁻¹ (f p) ∉ L i) :
    ∃ F : C(M × I, V), (∀ g x t, F (τ g x, t) = ρ g (F (x, t))) ∧
      (∀ p : K, F p = f p) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      (∀ i, GeneralPositionInDim (finrank ℝ E + 1) (L i) (subspaceTrace ρ (L i) (D i) F)) ∧
      (F ⁻¹' {0} \ K).Finite ∧ (finrank ℝ E + 1 < finrank ℝ V → F ⁻¹' {0} ⊆ K) ∧
      ∃ H : M × ℝ → V, ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ H ∧
        ∀ p ∉ K, F p = 0 → F =ᶠ[𝓝 p] H ∘ cylinderIncl M ∧
          IsRegularPoint 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) H (cylinderIncl M p) := by
  let P : Option ι → Submodule ℝ V := fun i => i.elim ⊥ L
  let B : Option ι → Set (M × I) := fun i => i.elim (interior K)ᶜ D
  have hB (i) : IsClosed (B i) := by
    cases i
    · exact isOpen_interior.isClosed_compl
    · exact hd _
  have havoid : ∀ i (p : K), p.val ∈ B i → ∀ g, ρ g⁻¹ (f p) ∉ P i := by
    rintro (_ | i) p hp g
    · exact fun h => hfr p ⟨subset_closure p.2, hp⟩
        ((map_eq_zero_iff _ (ρ g⁻¹).injective).mp (show ρ g⁻¹ (f p) = 0 from h))
    · exact hn i p hp g
  obtain ⟨F, hF, hFk, hFn, hgen, H, hH, hr⟩ :=
    lemma_3_8_cylinder_regions τ hτ ρ hρ P hc hK hf f he hb B hB havoid
  have hz : F ⁻¹' {0} \ K ⊆ subspaceTrace ρ (P none) (B none) F :=
    fun _ hp => ⟨fun h => hp.2 (interior_subset h), 1,
      by rw [show F _ = 0 from hp.1, map_zero]; exact (P none).zero_mem⟩
  have hq : finrank ℝ (V ⧸ P none) = finrank ℝ V := by
    have h := (P none).finrank_quotient_add_finrank
    rw [show finrank ℝ (P none) = 0 from finrank_bot ℝ V, add_zero] at h
    exact h
  have hlt (hl : finrank ℝ E + 1 < finrank ℝ V) : F ⁻¹' {0} ⊆ K := by
    intro p hp
    by_contra hk
    have ht := hz (show p ∈ F ⁻¹' {0} \ K from ⟨hp, hk⟩)
    rw [(hgen none).2.1 (hl.trans_eq hq.symm)] at ht
    exact ht
  refine ⟨F, hF, hFk, hFn, fun i => hgen (some i), ?_, hlt, H, hH, fun p hp =>
    hr none rfl p fun h => hp (interior_subset h)⟩
  rcases hdim.eq_or_lt with h | h
  · exact ((hgen none).2.2 (h.trans hq.symm)).subset hz
  · rw [sdiff_eq_empty.mpr (hlt h)]
    exact finite_empty

omit [CompactSpace M] hτ hρ hc hf he hb in
/-- Shrink around invariant cylinder data even if the specified open
neighbourhood is not invariant. -/
private theorem cylinder_invariant_shrink
    (hτ : ∀ g, Continuous (τ g)) (hc : IsClosed K)
    (hK : ∀ g p, p ∈ K → (τ g p.1, p.2) ∈ K)
    {U : Set (M × I)} (ho : IsOpen U) (hKU : K ⊆ U) :
    ∃ W : Set (M × I), IsClosed W ∧ K ⊆ interior W ∧ W ⊆ U ∧
      ∀ g p, p ∈ W → (τ g p.1, p.2) ∈ W := by
  let _ : MulAction G (M × I) := MulAction.compHom _ (cylinderPerm τ I)
  have : ContinuousConstSMul G (M × I) :=
    ⟨fun g => ((hτ g).comp continuous_fst).prodMk continuous_snd⟩
  let R := ⋂ g : G, (fun p : M × I => g • p) ⁻¹' U
  have hr : IsOpen R := isOpen_iInter_of_finite fun g => ho.preimage (continuous_const_smul g)
  have hk : K ⊆ R := fun p hp => mem_iInter.mpr fun g => hKU (hK g p hp)
  have hi : ∀ g : G, ∀ p ∈ R, g • p ∈ R := by
    intro g p hp
    refine mem_iInter.mpr fun a => ?_
    change a • g • p ∈ U
    rw [← mul_smul]
    exact mem_iInter.mp hp (a * g)
  obtain ⟨W, hw, hkw, hwr, hiw⟩ := exists_invariant_closed_neighbourhood hc hr hk hi
  exact ⟨W, hw, hkw, fun p hp => by
    simpa using (show (1 : G) • p ∈ U from mem_iInter.mp (hwr hp) 1), hiw⟩

omit he hb in
include hK in
/-- **Ingredient of Lemma 3.8**, preserving germs on the prescribed set. A ball-valued
equivariant map with prescribed zeros isolated as a set from its other
zeros can be changed away from a neighbourhood of the prescribed set.
The replacement has only finitely many regular zeros off that set if the
cylinder dimension is at most the target dimension. -/
theorem lemma_3_8_cylinder_local
    (F : C(M × I, V)) (hF : ∀ g x t, F (τ g x, t) = ρ g (F (x, t)))
    (hFn : ∀ p, ‖F p‖ ≤ 1) (hdim : finrank ℝ E + 1 ≤ finrank ℝ V)
    {U : Set (M × I)} (ho : IsOpen U) (hU : ∀ p ∈ K, F p = 0 → p ∈ U)
    (hz : ∀ p ∈ U, F p = 0 → p ∈ K)
    (D : ι → Set (M × I)) (hd : ∀ i, IsClosed (D i))
    (hn : ∀ i, ∀ p ∈ K, p ∈ D i → ∀ g, ρ g⁻¹ (F p) ∉ L i) :
    ∃ S : C(M × I, V), (∀ g x t, S (τ g x, t) = ρ g (S (x, t))) ∧
      EqOn S F K ∧ (∀ p ∈ K, S =ᶠ[𝓝 p] F) ∧ (∀ p, ‖S p‖ ≤ 1) ∧
      (∀ i, GeneralPositionInDim (finrank ℝ E + 1) (L i) (subspaceTrace ρ (L i) (D i) S)) ∧
      (S ⁻¹' {0} \ K).Finite ∧ (finrank ℝ E + 1 < finrank ℝ V → S ⁻¹' {0} ⊆ K) ∧
      ∃ H : M × ℝ → V, ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ H ∧
        ∀ p ∉ K, S p = 0 → S =ᶠ[𝓝 p] H ∘ cylinderIncl M ∧
          IsRegularPoint 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) H (cylinderIncl M p) := by
  let B := ⋃ i, D i ∩ ⋃ g, (fun p => ρ g⁻¹ (F p)) ⁻¹' (L i : Set V)
  have hB : IsClosed B := isClosed_iUnion_of_finite fun i => (hd i).inter
    (isClosed_iUnion_of_finite fun g => (L i).isClosed_of_finiteDimensional.preimage
      ((ρ g⁻¹).continuous.comp F.continuous))
  let R := (U ∪ (F ⁻¹' {0})ᶜ) ∩ Bᶜ
  have hr : IsOpen R :=
    (ho.union (isClosed_singleton.preimage F.continuous).isOpen_compl).inter hB.isOpen_compl
  have hkr : K ⊆ R := by
    refine fun p hp => ⟨or_iff_not_imp_left.mpr fun h => mt (hU p hp) h, fun h => ?_⟩
    obtain ⟨i, hdi, hgi⟩ := mem_iUnion.mp h
    obtain ⟨g, hg⟩ := mem_iUnion.mp hgi
    exact hn i p hp hdi g hg
  obtain ⟨W, hw, hkw, hwr, hiw⟩ :=
    cylinder_invariant_shrink τ (fun g => (hτ g).continuous) hc hK hr hkr
  have hzw (p) (hp : p ∈ W) (he : F p = 0) : p ∈ K :=
    hz p ((hwr hp).1.resolve_right fun hc => hc he) he
  have hfr (p : W) (hp : p.val ∈ frontier W) : F p ≠ 0 := fun h =>
    hp.2 (hkw (hzw p p.2 h))
  have havoid : ∀ i (p : W), p.val ∈ D i → ∀ g, ρ g⁻¹ (F p) ∉ L i := fun i p hp g h =>
    (hwr p.2).2 (mem_iUnion.mpr ⟨i, hp, mem_iUnion.mpr ⟨g, h⟩⟩)
  have hk : K ⊆ W := hkw.trans interior_subset
  obtain ⟨S, hS, hsw, hSn, hgen, hfin, hlt, H, hH, hreg⟩ :=
    lemma_3_8_cylinder_protected τ hτ ρ hρ L hw hiw (fun p hp => hf p (mt (@hk p) hp))
      (F.restrict W) (fun g p => hF g _ _) (fun p => hFn p) hdim hfr D hd havoid
  have hsame : EqOn S F W := fun p hp => hsw ⟨p, hp⟩
  have hout (p) (hp : p ∉ K) (h : S p = 0) : p ∉ W := fun hw =>
    hp (hzw p hw ((hsame hw).symm.trans h))
  exact ⟨S, hS, hsame.mono hk, fun _ hp =>
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp
      (hkw hp)) (fun _ h => hsame h), hSn, hgen, hfin.subset (fun _ hp => ⟨hp.1, hout _ hp.2 hp.1⟩),
    fun h p hp => hzw p (hlt h hp) ((hsame (hlt h hp)).symm.trans hp),
    H, hH, fun p hp he => hreg p (hout p hp he) he⟩

end KushkuleyBalanov
