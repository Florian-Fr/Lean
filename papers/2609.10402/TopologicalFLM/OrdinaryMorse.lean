module

public import TopologicalFLM.OpenMorse

@[expose] public section
noncomputable section
namespace TopologicalFLM.Factorization
open TopComb

open TauCeti Topology Set Filter TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
private def family (G : E → ℝ) (z : E × Dual E) := G z.1 + z.2 z.1
private def diff (G : E → ℝ) (z : E × Dual E) := fderiv ℝ (fun y => family G (y,z.2)) z.1
omit [FiniteDimensional ℝ E] in
private theorem smooth {G : E → ℝ} {z : E × Dual E} (hg : ContDiffAt ℝ 2 G z.1) :
    ContDiffAt ℝ 2 (family G) z :=
  (hg.comp z contDiffAt_fst).add (contDiffAt_snd.clm_apply contDiffAt_fst)
omit [FiniteDimensional ℝ E] in
private theorem surj {G : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 G x) (p : Dual E) :
    Function.Surjective (fderiv ℝ (diff G) (x,p)) := by
  have hm : ContDiff ℝ 2 (fun q : (E × Dual E) × E => (q.2,q.1.2)) := by fun_prop
  have hc := (smooth (z := (x,p)) hg).comp ((x,p),x) hm.contDiffAt
  have hd : ContDiffAt ℝ 1 (diff G) (x,p) := ContDiffAt.fderiv
    (f := fun z : E × Dual E => fun y : E => family G (y,z.2)) (g := Prod.fst) hc contDiffAt_fst (by norm_num)
  have h := (hd.differentiableAt (by simp)).hasFDerivAt.comp p
    ((hasFDerivAt_const (𝕜 := ℝ) x p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p))
  have eq : (diff G ∘ fun q : Dual E => (x,q)) = (fun q => fderiv ℝ G x + q) := by
    funext q; exact ((hg.differentiableAt (by simp)).hasFDerivAt.add q.hasFDerivAt).fderiv
  rw [eq] at h
  have he := h.unique ((hasFDerivAt_id (𝕜 := ℝ) p).const_add (fderiv ℝ G x))
  exact fun q => ⟨(0,q),congrArg (fun l : Dual E →L[ℝ] Dual E => l q) he⟩

theorem small_linear {G : E → ℝ} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hg : ContDiffOn ℝ 2 G U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : E →L[ℝ] ℝ, (∀ x ∈ K, |p x| < ε) ∧ HasNondegenerateCriticalPointsOn (fun x => G x + p x) U := by
  let W := U ×ˢ (Set.univ : Set (Dual E))
  borelize (Dual E)
  have hae := Manifold.ae_hasNondegenerateCriticalPointsOn_parametric
    (addHaar : Measure (Dual E)) (W := W) (U := family G) (hU.prod isOpen_univ)
    (fun z hz => (smooth (hg.contDiffAt (hU.mem_nhds hz.1))).contDiffWithinAt)
    (fun x a hx _ => surj (hg.contDiffAt (hU.mem_nhds hx.1)) a)
  have hn : ∀ᶠ p : Dual E in 𝓝 0, ∀ x ∈ K, |p x| < ε := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have hh : Continuous (fun z : Dual E × E => |z.1 z.2|) := by fun_prop
    apply hh.continuousAt.eventually_lt continuousAt_const; simpa using hε
  obtain ⟨V,hV,ho,h0⟩ := mem_nhds_iff.mp hn
  obtain ⟨p,hp,hv⟩ := (Measure.dense_of_ae hae).exists_mem_open ho ⟨0,h0⟩
  exact ⟨p,hV hv,HasNondegenerateCriticalPointsOn.mono hp (fun _ hx => ⟨hx,Set.mem_univ _⟩)⟩

def Model (Y : Type u) [TopologicalSpace Y] (d : ℕ) :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (Set.univ : Set W)),
    RelCWComplex.Finite (Set.univ : Set W) ∧ Nonempty (ContinuousMap.HomotopyEquiv W Y) ∧
    ∀ n, d < n → IsEmpty (RelCWComplex.cell (Set.univ : Set W) n)

theorem model_morse (U : Opens E) (G : E → ℝ) (hm : IsMorseOn 𝓘(ℝ,E) G U)
    {a b : ℝ} (hab : a < b) (hc : IsCompact {x : U | G x ≤ b}) {d : ℕ}
    (hd : ∀ x ∈ U, morseIndex G x ≤ d) :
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
  have hd' (x : U) (hx : x ∈ criticalPoints 𝓘(ℝ,E) (G ∘ π)) :
      manifoldMorseIndex 𝓘(ℝ,E) (G ∘ π) x ≤ d := by
    rw [(hl x).manifoldMorseIndex_comp (by simp) ((hh x).of_le (by simp)) (hcrit x hx),
      manifoldMorseIndex_modelSpace]
    exact hd _ x.property
  have hband : IsCompact ((G ∘ π) ⁻¹' Set.Icc a b) :=
    hc.of_isClosed_subset (isClosed_Icc.preimage hG.contMDiff.continuous) (fun _ hx => hx.2)
  obtain ⟨c,hh,hreg⟩ := hG.exists_isRegularValue_mem_Ioo hab hband
  have hcs : IsCompact {x : U | G x ≤ c} := hc.of_isClosed_subset (isClosed_le hG.contMDiff.continuous continuous_const)
    (fun _ hx => le_trans hx hh.2.le)
  exact ⟨c,hh,boundedCWModel_of_morse hG hcs hreg (fun x hx _ => hd' x hx)⟩

theorem model_potential (U : Opens E) (K : Set E) (hK : IsCompact K) (hUK : (U : Set E) ⊆ K)
    (G : E → ℝ) (hg : ContDiffOn ℝ ∞ G U) {a b : ℝ} (hab : a < b) (hc : IsCompact {x : U | G x ≤ b})
    {d : ℕ} (hd : ∀ (p : E →L[ℝ] ℝ) x, x ∈ U → morseIndex (fun y => G y+p y) x ≤ d) :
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
  obtain ⟨c,hc',hmodel⟩ := model_morse U g hm (a := a+ε) (by unfold ε; linarith) hcompact (hd R)
  refine ⟨_,fun x hx => ?_,fun x hx => ?_,hmodel⟩
  · exact (add_le_add hx (hle _ x.2).2.le).trans hc'.1.le
  change G x + R x ≤ c at hx
  change G x ≤ b
  linarith [(hle _ x.2).1,hc'.2]
end TopologicalFLM.Factorization
