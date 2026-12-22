module

public import TopComb.Index.EquivHopf.ManifoldFamily
import TauCeti.Geometry.Manifold.Sard.Meagre
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Equivariant transversality to a finite family of kernels

A regular value of each projected map pulls back to a residual condition on a common
translation vector. On a free patch one can realize that translation by a supported
equivariant perturbation. Compactness keeps the earlier regularity conditions open.
-/

@[expose] public section

noncomputable section

open Filter Set Topology TauCeti
open scoped ContDiff Manifold

namespace TopComb.EquivHopf

variable {X E V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [SecondCountableTopology X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} {W : ι → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  [∀ i, FiniteDimensional ℝ (W i)]
  (q : ∀ i, V →L[ℝ] W i) (hq : ∀ i, Function.Surjective (q i))

local notation "D" => 𝓘(ℝ, E)
local notation "T" => 𝓘(ℝ, V)

include hq in
/-- For countably many quotient maps, generic translations give simultaneous regular
values in all the quotient spaces. -/
theorem residual_regular_translations [Countable ι] {F : X → V}
    (hF : ContMDiff D T ∞ F) :
    ∀ᶠ v in residual V, ∀ i, IsRegularValue D 𝓘(ℝ, W i) (q i ∘ F) (q i v) := by
  refine eventually_countable_forall.mpr fun i => ?_
  have h : ContMDiff D 𝓘(ℝ, W i) ∞ (q i ∘ F) := (q i).contDiff.contMDiff.comp hF
  apply (tendsto_residual_of_isOpenMap (q i).continuous ((q i).isOpenMap (hq i))).eventually
  rw [Filter.Eventually, setOf_isRegularValue_eq_compl_image]
  exact h.isMeagre_image_criticalPoints le_rfl

variable {G : Type*} [Group G] [Fintype G]
  (τ : G →* Equiv.Perm X) (ρ : G →* (V ≃L[ℝ] V)) [Finite ι]

include hq in
private theorem transverse_shift
    {F : X → V} (hF : ContMDiff D T ∞ F) (hFe : ∀ g x, F (τ g x) = ρ g (F x))
    {Q : Set X} (hQ : IsCompact Q)
    (hQreg : ∀ i, ∀ x ∈ Q, q i (F x) = 0 → IsRegularPoint D 𝓘(ℝ, W i) (q i ∘ F) x)
    {U : Set X} (ho : IsOpen U)
    {L : V → X → V} (hL : ContMDiff (ModelWithCorners.prod T D) T ∞ (Function.uncurry L))
    (he : ∀ v g y, L v (τ g y) = ρ g (L v y))
    (hb : ∀ v y, ‖L v y‖ ≤ ∑ g, ‖ρ g v‖)
    (ht : ∀ v, ∀ y ∈ U, L v y = v)
    {A : Set X} (ha : ∀ v, ∀ y ∉ A, L v y = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → V, ContMDiff D T ∞ H ∧ (∀ g x, H (τ g x) = ρ g (H x)) ∧
      (∀ x, ‖H x - F x‖ < ε) ∧ (∀ x ∉ A, H x = F x) ∧
      ∀ i, ∀ x ∈ Q ∪ U, q i (H x) = 0 → IsRegularPoint D 𝓘(ℝ, W i) (q i ∘ H) x := by
  let P (v : V) (x : X) := F x - L v x
  have hP : ContMDiff (ModelWithCorners.prod T D) T ∞ (Function.uncurry P) :=
    (hF.comp contMDiff_snd).sub hL
  have h₀ : P 0 = F := by
    ext x
    have hL₀ : L 0 x = 0 := norm_le_zero_iff.mp (by simpa using hb 0 x)
    exact (congrArg (F x - ·) hL₀).trans (sub_zero _)
  have hrg : ∀ᶠ v in 𝓝 (0 : V), ∀ i, ∀ y ∈ Q, q i (P v y) = 0 →
      IsRegularPoint D 𝓘(ℝ, W i) (q i ∘ P v) y := by
    refine eventually_all.mpr fun i => ?_
    have hh : ContMDiff (ModelWithCorners.prod T D) 𝓘(ℝ, W i) ∞
        (Function.uncurry fun v => q i ∘ P v) := (q i).contDiff.contMDiff.comp hP
    refine hQ.eventually_forall_of_forall_eventually fun y hy =>
      (isOpen_regular_slices hh).mem_nhds ?_
    change q i (P 0 y) = 0 → IsRegularPoint D 𝓘(ℝ, W i) (q i ∘ P 0) y
    rw [h₀]
    exact hQreg i y hy
  have hsmall : ∀ᶠ v in 𝓝 (0 : V), ∑ g, ‖ρ g v‖ < ε :=
    (isOpen_lt (continuous_finsetSum _ fun g _ => (ρ g).continuous.norm) continuous_const).mem_nhds
      (by simp [hε])
  have hd := dense_of_mem_residual (residual_regular_translations q hq hF)
  obtain ⟨v, hv, hvQ, hvε⟩ := hd.inter_nhds_nonempty (hrg.and hsmall)
  refine ⟨P v, hP.comp (contMDiff_const.prodMk contMDiff_id), ?_, ?_, ?_, ?_⟩
  · intro g x
    simp only [P, hFe, he, map_sub]
  · intro x
    simpa [P] using (hb v x).trans_lt hvε
  · intro x hx
    simp [P, ha v x hx]
  · intro i x hx hz
    rcases hx with hx | hx
    · exact hvQ i x hx hz
    have heq : q i ∘ P v =ᶠ[𝓝 x] (fun y => q i (F y) + -q i v) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      simp only [Function.comp_apply, P, ht v y hy, map_add, map_neg, sub_eq_add_neg]
    change (q i ∘ P v) x = 0 at hz
    rw [heq.eq_of_nhds, ← sub_eq_add_neg, sub_eq_zero] at hz
    rw [isRegularPoint_iff_surjective_mvfderiv, heq.mvfderiv_eq, mvfderiv_add_const]
    exact isRegularPoint_iff_surjective_mvfderiv.mp ((hv i).isRegularPoint hz)

variable [T2Space X] (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))

include hτ hq in
/-- A smooth equivariant map admits arbitrarily small smooth equivariant perturbations
transverse on a compact free set to all the indicated kernels. Outside a prescribed
invariant open neighbourhood the map is unchanged. -/
theorem exists_equivariant_transverse_approx
    {F : X → V} (hF : ContMDiff D T ∞ F) (hFe : ∀ g x, F (τ g x) = ρ g (F x))
    {C : Set X} (hC : IsCompact C) (hfree : ∀ x ∈ C, ∀ g, τ g x = x → g = 1)
    {A : Set X} (hoA : IsOpen A) (ha : ∀ g x, x ∈ A → τ g x ∈ A) (hCA : C ⊆ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → V, ContMDiff D T ∞ H ∧ (∀ g x, H (τ g x) = ρ g (H x)) ∧
      (∀ x, ‖H x - F x‖ < ε) ∧ (∀ x ∉ A, H x = F x) ∧
      ∀ i, ∀ x ∈ C, q i (H x) = 0 → IsRegularPoint D 𝓘(ℝ, W i) (q i ∘ H) x := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  choose U L ho hU hL he hb ht hz using fun x : C =>
    exists_equivariant_linear_shift (E := E) τ hτ ρ (hfree x x.2) hoA ha (hCA x.2)
  choose K hK hKU hc using fun x : C => local_compact_nhds ((ho x).mem_nhds (hU x))
  obtain ⟨s, hs⟩ := hC.elim_nhds_subcover' (fun x hx => K ⟨x, hx⟩) (fun x hx => hK ⟨x, hx⟩)
  suffices aux : ∀ (s : Finset C) (δ : ℝ), 0 < δ →
      ∃ H : X → V, ContMDiff D T ∞ H ∧ (∀ g x, H (τ g x) = ρ g (H x)) ∧
        (∀ x, ‖H x - F x‖ < δ) ∧ (∀ x ∉ A, H x = F x) ∧
        ∀ i, ∀ x ∈ ⋃ y ∈ s, K y,
          q i (H x) = 0 → IsRegularPoint D 𝓘(ℝ, W i) (q i ∘ H) x by
    obtain ⟨H, hH, hHe, hHF, hHa, hr⟩ := aux s ε hε
    exact ⟨H, hH, hHe, hHF, hHa, fun i x hx => hr i x (hs hx)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro δ hδ
    exact ⟨F, hF, hFe, fun x => by simpa using hδ, fun _ _ => rfl, by simp⟩
  | insert j t _ ih =>
    intro δ hδ
    obtain ⟨B, hB, hBe, hBF, hBa, hr⟩ := ih _ (half_pos hδ)
    have hQ : IsCompact (⋃ y ∈ t, K y) := t.isCompact_biUnion fun y _ => hc y
    obtain ⟨H, hH, hHe, hHB, hHa, hHr⟩ :=
      transverse_shift q hq τ ρ hB hBe hQ hr (ho j)
        (L := fun v y => L j y v) (hL j) (he j) (hb j) (ht j) (hz j) (half_pos hδ)
    refine ⟨H, hH, hHe, fun x => ?_, fun x hx => (hHa x hx).trans (hBa x hx),
      fun i x hx => hHr i x ?_⟩
    · calc
        ‖H x - F x‖ ≤ ‖H x - B x‖ + ‖B x - F x‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ < δ / 2 + δ / 2 := add_lt_add (hHB x) (hBF x)
        _ = δ := add_halves δ
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inr (hKU _ hxy)
      · exact Or.inl (mem_biUnion hy hxy)

end TopComb.EquivHopf
