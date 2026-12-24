module

public import KushkuleyBalanov.Chapter3.CylinderEnds
public import KushkuleyBalanov.Chapter3.ProtectedCylinder

/-!
# Chapter 3. Preserving local models while changing the end maps

For a prescribed subcylinder with free complement, start with a model
whose zeros near its prescribed zeros lie in that subcylinder. An end
adjustment followed by a relative perturbation preserves the germs
at the prescribed zeros. This also works for nonisolated zero sets.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace Module unitInterval TauCeti TopComb
open scoped Manifold ContDiff

namespace KushkuleyBalanov

attribute [local instance] cylinderChartedSpace

variable {M V : Type} [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Regularity and dimension conditions away from a prescribed subcylinder.
Regularity is measured in a smooth extension to the open cylinder. -/
def RegularCylinderOff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (N : Set M) (F : C(M × I, V)) : Prop :=
  {p | p.1 ∉ N ∧ F p = 0}.Finite ∧
  (finrank ℝ E + 1 < finrank ℝ V → ∀ p, F p = 0 → p.1 ∈ N) ∧
  ∃ H : M × ℝ → V, ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ H ∧
    ∀ p, p.1 ∉ N → F p = 0 → F =ᶠ[𝓝 p] H ∘ cylinderIncl M ∧
      IsRegularPoint 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) H (cylinderIncl M p)

variable {G : Type*} [Group G] [Finite G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetrizableSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [FiniteDimensional ℝ V]
  (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)

include hτ hρ in
/-- **Ingredient of Lemma 3.8 with a model on the prescribed cylinder.** The model may
have additional zeros away from the prescribed set. The prescribed zeros
must have neighbourhoods with no additional zeros. -/
theorem lemma_3_8_cylinder_model (hdim : finrank ℝ E + 1 ≤ finrank ℝ V)
    {N : Set M} (hc : IsClosed N) (hi : ∀ g x, x ∈ N → τ g x ∈ N)
    (hf : ∀ x ∉ N, ∀ g, τ g x = x → g = 1)
    (φ ψ : C(M, V)) (hφ : ∀ g x, φ (τ g x) = ρ g (φ x))
    (hψ : ∀ g x, ψ (τ g x) = ρ g (ψ x))
    (hbφ : ∀ x, ‖φ x‖ = 1) (hbψ : ∀ x, ‖ψ x‖ = 1)
    (B : C(M × I, V)) (hB : ∀ g x t, B (τ g x, t) = ρ g (B (x, t)))
    (hb : ∀ p, ‖B p‖ ≤ 1) (h₀ : ∀ x ∈ N, B (x, 0) = φ x) (h₁ : ∀ x ∈ N, B (x, 1) = ψ x)
    (hz : ∀ p, p.1 ∈ N → B p = 0 → ∀ᶠ q in 𝓝 p, B q = 0 → q.1 ∈ N) :
    ∃ F : C(M × I, V), (∀ g x t, F (τ g x, t) = ρ g (F (x, t))) ∧
      (∀ x, F (x, 0) = φ x) ∧ (∀ x, F (x, 1) = ψ x) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      (∀ p, p.1 ∈ N → F p = B p) ∧ (∀ p, p.1 ∈ N → B p = 0 → F =ᶠ[𝓝 p] B) ∧
      RegularCylinderOff E N F := by
  have hnφ (x) : φ x ≠ 0 := norm_pos_iff.mp ((hbφ x).symm ▸ one_pos)
  have hnψ (x) : ψ x ≠ 0 := norm_pos_iff.mp ((hbψ x).symm ▸ one_pos)
  have hn (x) (hx : x ∈ N) : B (x, 0) ≠ 0 ∧ B (x, 1) ≠ 0 := by
    rw [h₀ x hx, h₁ x hx]
    exact ⟨hnφ x, hnψ x⟩
  obtain ⟨A, he, ha, ha₀, ha₁, hpres, hg⟩ :=
    exists_cylinder_end_adjustment τ ρ hρ B hB hb hc hn φ ψ hφ hψ
      (fun x => (hbφ x).le) fun x => (hbψ x).le
  have heq (p : M × I) (hp : p.1 ∈ N) : A p = B p := hpres _ (h₀ _ hp) (h₁ _ hp) _
  let K := cylinderDataSet N
  have hK (g) (p) (hp : p ∈ K) : (τ g p.1, p.2) ∈ K := hp.imp (hi g _) id
  have hfree (p) (hp : p ∉ K) : ∀ g, τ g p.1 = p.1 → g = 1 :=
    hf _ (fun h => hp (Or.inl h))
  have hcore (p) (hp : p ∈ K) (h : A p = 0) : p.1 ∈ N := by
    rcases p with ⟨x, t⟩
    rcases hp with hx | ht | ht
    · exact hx
    · exact (hnφ x (by rw [show t = 0 from ht, ha₀] at h; exact h)).elim
    · exact (hnψ x (by rw [show t = 1 from ht, ha₁] at h; exact h)).elim
  let U := interior {p | A p = 0 → p.1 ∈ N}
  have hu (p) (hp : p ∈ K) (h : A p = 0) : p ∈ U := by
    have hx := hcore p hp h
    have h' := (heq p hx).symm.trans h
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hg p hx h', hz p hx h'] with q he' hq
    exact fun hq' => hq (he'.symm.trans hq')
  have huz (p) (h : p ∈ U) (hp : A p = 0) : p ∈ K := Or.inl (interior_subset h hp)
  obtain ⟨F, hF, hFA, hnear, hbF, -, hfin, hlt, H, hH, hr⟩ :=
    lemma_3_8_cylinder_local τ hτ ρ hρ (fun _ : Empty => ⊥) (isClosed_cylinderDataSet hc)
      hK hfree A he ha hdim isOpen_interior hu huz (fun _ => ∅)
      (fun _ => isClosed_empty) (fun i => i.elim)
  have hout (p : M × I) (hp : p.1 ∉ N) (h : F p = 0) : p ∉ K :=
    fun hk => hp (hcore p hk ((hFA hk).symm.trans h))
  exact ⟨F, hF, fun x => (hFA (Or.inr (Or.inl rfl))).trans (ha₀ x),
    fun x => (hFA (Or.inr (Or.inr rfl))).trans (ha₁ x), hbF,
    fun p hp => (hFA (Or.inl hp)).trans (heq p hp),
    fun p hp h => (hnear p (Or.inl hp)).trans (hg p hp h),
    hfin.subset (fun p h => ⟨h.2, hout p h.1 h.2⟩),
    fun hl p h => hcore p (hlt hl h) ((hFA (hlt hl h)).symm.trans h), H, hH,
    fun p hp h => hr p (hout p hp h) h⟩

end KushkuleyBalanov
