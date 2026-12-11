module

public import TopologicalFLM.OrdinaryMorse

@[expose] public section
noncomputable section
namespace TopologicalFLM.Factorization
open TopComb
open TauCeti Topology Set Filter TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem local_model_morse (U : Opens E) (G : E → ℝ) (hm : IsMorseOn 𝓘(ℝ,E) G U)
    {a b : ℝ} (hab : a < b) (hc : IsCompact {x : U | G x ≤ b}) {d : ℕ}
    (hd : ∀ x ∈ U, G x ≤ b → morseIndex G x ≤ d) :
    ∃ c ∈ Set.Ioo a b, Model ↥{x : U | G x ≤ c} d := by
  let π := (Subtype.val : U → E)
  have hl : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ π := isLocalDiffeomorph_subtype_val
  have hh (x : U) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ G x.val :=
    hm.contMDiffOn.contMDiffAt (U.isOpen.mem_nhds x.property)
  have hcrit (x : U) (h : x ∈ criticalPoints 𝓘(ℝ,E) (G ∘ π)) : π x ∈ criticalPoints 𝓘(ℝ,E) G :=
    ((hl x).mem_criticalPoints_comp_iff (by simp)).mp h
  have hG : IsMorse 𝓘(ℝ,E) (G ∘ π) := by
    rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints]
    refine ⟨(show ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (G ∘ π) from fun x => (hh x).comp x (hl.contMDiff x)).contMDiffOn, ?_⟩
    intro x _ hx
    exact ((hl x).isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).mpr
      ((isMorseOn_iff_criticalPoints.mp hm).2 _ x.property (hcrit x hx))
  have hd' (x : U) (hhx : G x ≤ b) (hx : x ∈ criticalPoints 𝓘(ℝ,E) (G ∘ π)) :
      manifoldMorseIndex 𝓘(ℝ,E) (G ∘ π) x ≤ d := by
    rw [(hl x).manifoldMorseIndex_comp (by simp) ((hh x).of_le (by simp)) (hcrit x hx),
      manifoldMorseIndex_modelSpace]
    exact hd _ x.property hhx
  have hband : IsCompact ((G ∘ π) ⁻¹' Set.Icc a b) :=
    hc.of_isClosed_subset (isClosed_Icc.preimage hG.contMDiff.continuous) (fun _ hx => hx.2)
  obtain ⟨c,hh,hreg⟩ := hG.exists_isRegularValue_mem_Ioo hab hband
  have hcs : IsCompact {x : U | G x ≤ c} := hc.of_isClosed_subset (isClosed_le hG.contMDiff.continuous continuous_const)
    (fun _ hx => le_trans hx hh.2.le)
  exact ⟨c,hh,boundedCWModel_of_morse hG hcs hreg (fun x hx h => hd' x (le_trans h hh.2.le) hx)⟩

theorem local_model_potential (U : Opens E) (K : Set E) (hK : IsCompact K) (hUK : (U : Set E) ⊆ K)
    (G : E → ℝ) (hg : ContDiffOn ℝ ∞ G U) {a b : ℝ} (hab : a < b) (hc : IsCompact {x : U | G x ≤ b})
    {d : ℕ} (hd : ∀ (p : E →L[ℝ] ℝ) x, x ∈ U → G x ≤ b → morseIndex (fun y => G y+p y) x ≤ d) :
    ∃ S : Set U,{x : U | G x ≤ a} ⊆ S ∧ S ⊆ {x : U | G x ≤ b} ∧ Model S d := by
  let ε := (b-a)/4
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨R,hp,hcrit⟩ := small_linear U.isOpen hK (hg.of_le (by simp)) hε
  let g := fun x => G x + R x
  have hsm : ContDiff ℝ ∞ R := R.contDiff
  have hsm' : ContDiffOn ℝ ∞ g U := hg.add hsm.contDiffOn
  have hm : IsMorseOn 𝓘(ℝ,E) g U := isMorseOn_modelSpace_iff.mpr ⟨hsm', hcrit⟩
  have hle (x : E) (hx : x ∈ U) : -ε < R x ∧ R x < ε := abs_lt.mp (hp x (hUK hx))
  have hcompact : IsCompact {x : U | g x ≤ b-ε} := by
    apply hc.of_isClosed_subset (isClosed_le hsm'.continuousOn.domRestrict continuous_const)
    intro x hx
    change G x + R x ≤ b - ε at hx
    change G x ≤ b
    linarith only [hx, (hle x x.property).1]
  obtain ⟨c,hc',hmodel⟩ := local_model_morse U g hm (a := a+ε) (by unfold ε; linarith) hcompact
    (fun x hx hh => hd R x hx (by change G x + R x ≤ b-ε at hh;linarith [(hle x hx).1]))
  refine ⟨_,fun x hx => ?_,fun x hx => ?_,hmodel⟩
  · exact (add_le_add hx (hle _ x.2).2.le).trans hc'.1.le
  change G x + R x ≤ c at hx
  change G x ≤ b
  linarith [(hle _ x.2).1,hc'.2]
end TopologicalFLM.Factorization
