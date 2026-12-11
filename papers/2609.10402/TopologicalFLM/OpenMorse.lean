module

public import TopologicalFLM.Perturbation
public import TopComb.Morse.InvariantIndex
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

@[expose] public section

/-!
# Passing from an invariant potential on a bounded open set to the index

The convex perturbations preserve an all-points bound on the Morse index.
A uniform smallness estimate preserves the gap and compactness needed
to apply the quotient theorem.
-/

noncomputable section
open TauCeti Topology Set Filter TopologicalSpace
open scoped Manifold ContDiff
namespace TopologicalFLM
open TopComb
variable {E X J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {σ : X → X} [Fintype J]

theorem indexLE_open_morse (U : Opens E) (T : E →L[ℝ] E) (hi : Function.Involutive T)
    (hU : ∀ x ∈ U, T x ∈ U) (hfree : ∀ x ∈ U, T x ≠ x)
    (G : E → ℝ) (hm : IsMorseOn 𝓘(ℝ,E) G U) (hinv : ∀ x ∈ U, G (T x) = G x)
    {a b : ℝ} (hab : a < b) (hc : IsCompact {x : U | G x ≤ b})
    {d : ℕ} (hd : ∀ x ∈ U, morseIndex G x ≤ d)
    (f : C(X,E)) (hf : ∀ x, f x ∈ U) (he : ∀ x, f (σ x) = T (f x)) (ha : ∀ x, G (f x) ≤ a) :
    IndexLE σ d := by
  let τ : C(U,U) := ⟨fun x => ⟨T x, hU x x.property⟩, (T.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hτ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ τ := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff U τ).mp
    exact T.contDiff.contMDiff.comp contMDiff_subtype_val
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
  let F : C(X,U) := ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  exact indexLE_of_invariant_morse τ (fun x => Subtype.ext (hi x))
    (fun x h => hfree _ x.property (congrArg Subtype.val h)) hτ (G ∘ π) hG
    (fun x => hinv x x.property) hab hc (fun x hx _ => hd' x hx) F (fun x => Subtype.ext (he x)) ha

theorem indexLE_open_potential (U : Opens E) (T : E →L[ℝ] E) (hi : Function.Involutive T)
    (hU : ∀ x ∈ U, T x ∈ U) (hfree : ∀ x ∈ U, T x ≠ x)
    (K : Set E) (hK : IsCompact K) (hUK : (U : Set E) ⊆ K)
    (L : E →L[ℝ] (J → ℝ)) (hL : Function.Injective L)
    (G : E → ℝ) (hg : ContDiffOn ℝ ∞ G U) (hinv : ∀ x ∈ U, G (T x) = G x)
    {a b : ℝ} (hab : a < b) (hc : IsCompact {x : U | G x ≤ b}) {d : ℕ}
    (hd : ∀ (R : E → ℝ) (x : E), x ∈ U → ContDiffAt ℝ 2 R x →
      (∀ v, 0 ≤ hessianQuadraticForm R x v) → morseIndex (fun y => G y + R y) x ≤ d)
    (f : C(X,E)) (hf : ∀ x, f x ∈ U) (he : ∀ x, f (σ x) = T (f x)) (ha : ∀ x, G (f x) ≤ a) :
    IndexLE σ d := by
  let S := ContinuousLinearMap.id ℝ E + T
  let D := ContinuousLinearMap.id ℝ E - T
  have hD (x : E) (hx : x ∈ U) : D x ≠ 0 := sub_ne_zero.mpr (hfree x hx).symm
  have hs (x : E) : S x + D x = x+x := by change x + T x + (x - T x) = _; abel
  let ε := (b-a)/4
  have hε : 0 < ε := by unfold ε; linarith
  have hn : ∀ᶠ p : Param E J in 𝓝 0, ∀ x ∈ K, |perturb S D p x| < ε := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have hh : Continuous (fun z : Param E J × E => |perturb S D z.1 z.2|) :=
      ((smooth_perturb (J := J) S D).continuous.comp (continuous_snd.prodMk continuous_fst)).abs
    apply hh.continuousAt.eventually_lt continuousAt_const
    simpa [perturb] using hε
  obtain ⟨p, hp, hcrit⟩ := perturb_exists S D U.isOpen (hg.of_le (by simp)) hD hs L hL hn
  let R := perturb S D p
  have hsm : ContDiff ℝ ∞ R := smooth_perturb_fixed S D p
  have hr (x : E) : R (T x) = R x := by
    have hs' : S (T x) = S x := by change T x + T (T x) = x + T x; rw [hi, add_comm]
    have hd' : D (T x) = -D x := by change T x - T (T x) = -(x - T x); rw [hi, neg_sub]
    simp [R, perturb, hs', hd']
  let g := fun x => G x + R x
  have hsm' : ContDiffOn ℝ ∞ g U := hg.add hsm.contDiffOn
  have hm : IsMorseOn 𝓘(ℝ,E) g U := isMorseOn_modelSpace_iff.mpr ⟨hsm', hcrit⟩
  have hle (x : E) (hx : x ∈ U) : -ε < R x ∧ R x < ε := abs_lt.mp (hp x (hUK hx))
  have hcompact : IsCompact {x : U | g x ≤ b-ε} := by
    apply hc.of_isClosed_subset (isClosed_le hsm'.continuousOn.domRestrict continuous_const)
    intro x hx
    change G x + R x ≤ b - ε at hx
    change G x ≤ b
    linarith only [hx, (hle x x.property).1]
  refine indexLE_open_morse U T hi hU hfree g hm (fun x hx => congrArg₂ (· + ·) (hinv x hx) (hr x))
    (a := a+ε) (by unfold ε; linarith) hcompact
    (fun x hx => hd R x hx (hsm.contDiffAt.of_le (by simp)) (perturb_psd S D p x)) f hf he ?_
  exact fun x => add_le_add (ha x) (hle _ (hf x)).2.le

end TopologicalFLM
