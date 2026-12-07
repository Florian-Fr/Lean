module

public import TopologicalFLM.FreeModels
public import TopologicalFLM.MorseStability

@[expose] public section
noncomputable section
namespace TopologicalFLM.EquivariantMorse

open Set Topology TopologicalSpace Module TauCeti ConnectedCover
open scoped Manifold ContDiff
variable {G E M : Type} [Group G] [Fintype G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M]
  [MulAction G M]
local notation "I" => 𝓘(ℝ,E)

theorem base_band (density : DensityInput) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {d} (hd : ∀ x ∈ criticalPoints I f, Inertia (E := E) f x d)
    {a b : ℝ} (hab : a < b) (hc : IsCompact {x | f x ≤ b}) :
    ∃ S : Set M,{x | f x ≤ a} ⊆ S ∧ S ⊆ {x | f x ≤ b} ∧ Factorization.Model S d := by
  let ε := (b-a)/4
  have he : 0 < ε := by unfold ε;linarith
  obtain ⟨g,hg,hclose,hidx⟩ := approximate density f hf hd he
  have step (x) : g x ≤ b-ε → f x ≤ b := by intro h;linarith [(abs_lt.mp (hclose x)).1]
  have hcompact : IsCompact {x | g x ≤ b-ε} := hc.of_isClosed_subset
    (isClosed_le hg.contMDiff.continuous continuous_const) (fun x hx => step x hx)
  have hband := hcompact.of_isClosed_subset (isClosed_Icc.preimage hg.contMDiff.continuous)
    (show g ⁻¹' Icc (a+ε) (b-ε) ⊆ {x | g x ≤ b-ε} from fun _ hx => hx.2)
  obtain ⟨c,hh,hreg⟩ := hg.exists_isRegularValue_mem_Ioo (by unfold ε;linarith) hband
  have hsub : IsCompact {x | g x ≤ c} := hcompact.of_isClosed_subset
    (isClosed_le hg.contMDiff.continuous continuous_const) (fun _ hx => le_trans hx hh.2.le)
  refine ⟨_,fun x hx => ?_,fun x hx => step x (le_trans hx hh.2.le),
    boundedCWModel_of_morse hg hsub hreg (fun x hx _ => hidx x hx)⟩
  change f x ≤ a at hx
  change g x ≤ c
  linarith [(abs_lt.mp (hclose x)).2,hh.1]

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
theorem inertia_comp {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {p : M → Y} (hl : IsLocalDiffeomorph I I ∞ p) (f : Y → ℝ) (x : M)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (p x)) (hx : p x ∈ criticalPoints I f) (d) :
    Inertia (E := E) (f ∘ p) x d ↔ Inertia (E := E) f (p x) d := by
  have hneg : p x ∈ criticalPoints I (-f) := by simpa using hx
  unfold Inertia
  rw [show -(f ∘ p) = (-f) ∘ p from rfl,(hl x).manifoldMorseIndex_comp (by simp) (f := -f) hf.neg hneg]

theorem free_band (density : DensityInput) (lift : CoverLiftInput)
    [ContMDiffConstSMul 𝓘(ℝ,E) ∞ G M] [IsCancelSMul G M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f) (hi : ∀ (t : G) x,f (t • x) = f x)
    {d} (hd : ∀ x ∈ criticalPoints I f, Inertia (E := E) f x d)
    {a b : ℝ} (hab : a < b) (hc : IsCompact {x | f x ≤ b}) :
    Band G M {x | f x ≤ a} {x | f x ≤ b} d := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : ContinuousConstSMul G M := ⟨fun t => (contMDiff_const_smul («I» := 𝓘(ℝ,E)) (n := ∞) t).continuous⟩
  let B := MulAction.orbitRel.Quotient G M
  let p : C(M,B) := ⟨Quotient.mk _,continuous_quotient_mk'⟩
  have hp : IsQuotientCoveringMap p G := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have : SecondCountableTopology B := (show IsOpenQuotientMap p from ⟨hp.surjective,p.continuous,hp.isCoveringMap.isLocalHomeomorph.isOpenMap⟩).secondCountableTopology
  have hl : IsLocalDiffeomorph I I ∞ p := isLocalDiffeomorph_quotientMk
  let g : B → ℝ := Quotient.lift f (by rintro _ y ⟨t,rfl⟩; exact hi _ _)
  have hg : ContMDiff I 𝓘(ℝ) 2 g := (hl.contMDiff_comp_iff hp.surjective (by simp)).mp hf
  have hdim (y : B) (hy : y ∈ criticalPoints I g) : Inertia (E := E) g y d := by
    obtain ⟨x,rfl⟩ := hp.surjective y
    exact (inertia_comp hl g x (hg _) hy d).mp (hd x (((hl x).mem_criticalPoints_comp_iff (by simp)).mpr hy))
  have hcg : IsCompact {y | g y ≤ b} := by
    rw [←hp.surjective.image_preimage {y | g y ≤ b}]
    exact hc.image p.continuous
  obtain ⟨S,hs,ht,hm⟩ := base_band density g hg hdim hab hcg
  have hw : Stable G (p ⁻¹' S) := by intro t x hx;change p (t • x) ∈ S; rwa [hp.map_smul]
  refine ⟨p ⁻¹' S,hw,fun x hx => hs (a := p x) hx,fun _ hx => ht hx,?_⟩
  let _ := hw.act
  let q : C(p ⁻¹' S,S) := ⟨_,(p.continuous.comp continuous_subtype_val).subtype_mk (fun x => x.2)⟩
  exact lift_model lift (p := q) (restrict_cover hp S hw) hm
end TopologicalFLM.EquivariantMorse
