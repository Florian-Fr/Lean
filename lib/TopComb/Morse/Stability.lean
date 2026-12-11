module

public import TopComb.Morse.InvariantIndex

@[expose] public section

/-!
# Stability of Morse functions

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/MorseStability.lean`.
-/

noncomputable section
namespace TopComb.EquivariantMorse

open Set Topology Filter Module TauCeti QuadraticForm
open scoped Manifold ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
abbrev Dual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Bilin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Dual E

/-- A bound on nonpositive subspaces controls the positive inertia. -/
theorem positive_index (Q : QuadraticForm ℝ E) {d : ℕ}
    (h : ∀ W : Submodule ℝ E, (∀ w : W,Q w.val ≤ 0) → finrank ℝ W ≤ d) :
    finrank ℝ E ≤ d + sigPos Q := by
  obtain ⟨W,hw,hw'⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  have neg (x : E) (hx : x ∈ W) (hn : x ≠ 0) : Q x < 0 := by
    have he := hw' (⟨x,hx⟩ : W) (fun h => hn (congrArg Subtype.val h))
    exact neg_pos.mp he
  have dis : Disjoint W Q.radical := Submodule.disjoint_def.mpr fun x hx hy => by
    by_contra! hn
    exact (neg x hx hn).ne (Q.mem_radical_iff'.mp hy).1
  have hc := h (W ⊔ Q.radical) fun w => by
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp w.2
    rw [←he,add_comm,(Q.mem_radical_iff'.mp hy).2]
    by_cases hn : x=0
    · simp [hn]
    exact (neg x hx hn).le
  have he := W.finrank_sup_add_finrank_inf_eq Q.radical
  rw [dis.eq_bot,finrank_bot,hw] at he
  have := sigPos_add_sigNeg_add_radical (Q := Q)
  omega

theorem positive_near (W : Submodule ℝ E) (b : Bilin E)
    (hb : ∀ w : W,w ≠ 0 → 0 < b w.val w.val) :
    ∀ᶠ c : Bilin E in 𝓝 b, ∀ w : W,w ≠ 0 → 0 < c w.val w.val := by
  have h : ∀ᶠ c : Bilin E in 𝓝 b, ∀ w ∈ Metric.sphere (0 : W) 1, 0 < c (w : E) (w : E) := by
    refine (isCompact_sphere (0 : W) 1).eventually_forall_of_forall_eventually fun w hw => ?_
    have hcont : Continuous (fun z : Bilin E × W => z.1 z.2.val z.2.val) := by fun_prop
    exact continuousAt_const.eventually_lt hcont.continuousAt (hb w (by intro he; simp [he] at hw))
  filter_upwards [h] with c hc w hw
  have hp := hc (‖w‖⁻¹ • w) (mem_sphere_zero_iff_norm.mpr (by simp [norm_smul,hw]))
  simp only [Submodule.coe_smul,map_smul,smul_apply,smul_eq_mul] at hp
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (by positivity)) (by positivity)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
def inChart (f : M → ℝ) (x : M) := f ∘ (extChartAt I x).symm
def jet (f : M → ℝ) (x y : M) : Dual E × Bilin E :=
  let z := extChartAt I x y
  (fderiv ℝ (inChart (E := E) f x) z,fderiv ℝ (fderiv ℝ (inChart (E := E) f x)) z)

/-- Classical fine C² Morse approximation (Hirsch, Differential Topology,
Ch. 2 and Thm. 6.1.2), in a neighborhood formulation on chart jets.
There is no index, dimension or group action in this input. -/
def DensityInput := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [SecondCountableTopology M]
  [IsManifold 𝓘(ℝ,E) ∞ M] (f : M → ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 f →
  ∀ (U : M → Set (Dual E × Bilin E)), (∀ x, U x ∈ 𝓝 (jet f x x)) → ∀ ε : ℝ, 0 < ε →
    ∃ g : M → ℝ, IsMorse 𝓘(ℝ,E) g ∧ (∀ x, |g x - f x| < ε) ∧
      ∀ y, ∃ x, y ∈ (chartAt E x).source ∧ jet g x y ∈ U x

def Inertia (f : M → ℝ) (x : M) (d : ℕ) := finrank ℝ E ≤ d + manifoldMorseIndex I (-f) x
omit [FiniteDimensional ℝ E] in
theorem inertia_eq (f : M → ℝ) (x : M) :
    manifoldMorseIndex I (-f) x = sigPos (hessianQuadraticForm (inChart (E := E) f x) (extChartAt I x x)) := by
  rw [manifoldMorseIndex_def]
  change morseIndex (-(inChart (E := E) f x)) (extChartAt 𝓘(ℝ,E) x x) = _
  rw [morseIndex_def,hessianQuadraticForm_neg,sigNeg_neg]

variable [IsManifold 𝓘(ℝ,E) ∞ M]
theorem stability (f : M → ℝ) (x : M) {d : ℕ}
    (h : x ∈ criticalPoints I f → Inertia (E := E) f x d) :
    ∀ᶠ z : Dual E × Bilin E in 𝓝 (jet f x x), z.1 = 0 →
      ∃ W : Submodule ℝ E,finrank ℝ E ≤ d+finrank ℝ W ∧ ∀ w : W,w ≠ 0 → 0 < z.2 w.val w.val := by
  by_cases h0 : (jet (E := E) f x x).1 = 0
  · have hx := h (mem_criticalPoints.mpr ((mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
      (IsManifold.chart_mem_maximalAtlas (n := 1) x) (mem_chart_source E x)).mpr h0))
    unfold Inertia at hx
    rw [inertia_eq] at hx
    obtain ⟨W,hw,hp⟩ := exists_finrank_eq_sigPos_and_posDef (hessianQuadraticForm (inChart (E := E) f x) (extChartAt I x x))
    have hh := positive_near W (jet (E := E) f x x).2 (fun w hn => by
      have hh := hp w hn
      change 0 < hessianQuadraticForm _ _ _ at hh
      rwa [hessianQuadraticForm_apply] at hh)
    filter_upwards [continuous_snd.continuousAt.eventually hh] with z hz _
    exact ⟨W,hw ▸ hx,hz⟩
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0] with z hz he
  contradiction

theorem approximate [T2Space M] [SecondCountableTopology M] (density : DensityInput)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f) {d : ℕ}
    (hd : ∀ x ∈ criticalPoints I f, Inertia (E := E) f x d) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ℝ, IsMorse I g ∧ (∀ x, |g x - f x| < ε) ∧
      ∀ y ∈ criticalPoints I g, manifoldMorseIndex I g y ≤ d := by
  obtain ⟨g,hg,he,hj⟩ := density E M f hf _ (fun x => stability f x (hd x)) ε hε
  refine ⟨g,hg,he,fun y hy => ?_⟩
  obtain ⟨x,hx,hj'⟩ := hj y
  obtain ⟨W,hw,hp⟩ := hj' ((mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
      (IsManifold.chart_mem_maximalAtlas (n := 1) x) hx).mp (mem_criticalPoints.mp hy))
  let Q := hessianQuadraticForm (inChart (E := E) g x) (extChartAt I x y)
  have hl : finrank ℝ W ≤ sigPos Q := le_sigPos_of_posDef (Q := Q) (fun w hn => by
    change 0 < hessianQuadraticForm _ _ _
    rw [hessianQuadraticForm_apply]; exact hp w hn)
  have hs := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hx
      (hg.contMDiff.contMDiffAt.of_le (by simp)) (mem_criticalPoints.mp hy)]
  rw [morseIndex_def]
  change sigNeg Q ≤ d
  omega
end TopComb.EquivariantMorse
