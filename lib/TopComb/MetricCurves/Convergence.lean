module

public import TopComb.MetricCurves.NaturalParameter
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Analysis.ConstantSpeed
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.Linarith

/-!
# Uniform convergence of curves and the theorem of Arzelà and Ascoli

A sequence of curves converges uniformly to a curve if there are parametrizations on a common
interval that converge uniformly (`Curve.ConvergesUniformly`). The length is lower semi-continuous
for this convergence (`Curve.ConvergesUniformly.length_le_liminf`).

The theorem of Arzelà and Ascoli for curves, `Curve.exists_subseq_convergesUniformly`: in a compact
metric space each sequence of curves on compact intervals with bounded lengths has a uniformly
convergent subsequence. The form for paths, `exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith`,
is for `C`-Lipschitz paths on `[0, 1]` in a compact subset of an extended metric space.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 2.5.2.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal NNReal

namespace TopComb.MetricCurves

/-- **Arzelà–Ascoli for Lipschitz paths.** Let `f n` be `C`-Lipschitz paths on `[0, 1]` with values
in a compact set `K`. Then a subsequence converges uniformly on `[0, 1]` to a `C`-Lipschitz path
in `K`. -/
theorem exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith {X : Type*} [EMetricSpace X] {K : Set X}
    (hK : IsCompact K) {C : ℝ≥0} {f : ℕ → ℝ → X} (hf : ∀ n, LipschitzOnWith C (f n) (Icc 0 1))
    (hfK : ∀ n, MapsTo (f n) (Icc 0 1) K) : ∃ (g : ℝ → X) (k : ℕ → ℕ), StrictMono k ∧
      LipschitzOnWith C g (Icc 0 1) ∧ MapsTo g (Icc 0 1) K ∧
      TendstoUniformlyOn (fun n => f (k n)) g atTop (Icc 0 1) := by
  let F : ℕ → C(Icc (0 : ℝ) 1, X) := fun n =>
    ⟨(Icc 0 1).domRestrict (f n), (hf n).continuousOn.domRestrict⟩
  have hF (n : ℕ) : LipschitzWith C (F n) := (hf n).to_restrict
  have hequi : Equicontinuous fun n => (F n : Icc (0 : ℝ) 1 → X) :=
    (LipschitzWith.uniformEquicontinuous _ C hF).equicontinuous
  have hcomp : IsCompact (closure (range F)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi
      fun t => ⟨K, hK, fun n => hfK n t.2⟩
  obtain ⟨G, -, k, hk, hG⟩ :=
    hcomp.isSeqCompact (x := F) fun n => subset_closure (mem_range_self n)
  have hG' := ContinuousMap.tendsto_iff_tendstoUniformly.1 hG
  have hpt (t : Icc (0 : ℝ) 1) : Tendsto (fun n => f (k n) t) atTop (𝓝 (G t)) :=
    hG'.tendsto_at t
  have hGlip : LipschitzWith C G := fun s t =>
    le_of_tendsto' ((hpt s).edist (hpt t)) fun n => hF (k n) s t
  have hext (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IccExtend (zero_le_one' ℝ) G t = G ⟨t, ht⟩ := IccExtend_of_mem _ _ ht
  refine ⟨IccExtend (zero_le_one' ℝ) G, k, hk, fun s hs t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [hext s hs, hext t ht]
    exact hGlip ⟨s, hs⟩ ⟨t, ht⟩
  · rw [hext t ht]
    exact hK.isClosed.mem_of_tendsto (hpt ⟨t, ht⟩) (.of_forall fun n => hfK _ ht)
  · intro U hU
    filter_upwards [hG' U hU] with n hn t ht
    rw [hext t ht]
    exact hn ⟨t, ht⟩

namespace Curve

section Convergence

variable {X : Type*} [PseudoEMetricSpace X] {ι : Type*} {l : Filter ι}

/-- The curves `c i` **converge uniformly** to the curve `γ` along the filter `l`: there are
parametrizations of all these curves on the same interval that converge uniformly to a
parametrization of `γ` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 2.5.13). -/
def ConvergesUniformly (c : ι → Curve X) (l : Filter ι) (γ : Curve X) : Prop :=
  ∃ (p : ι → ParamCurve X) (q : ParamCurve X), (∀ i, mk (p i) = c i) ∧ mk q = γ ∧
    (∀ i, (p i).dom = q.dom) ∧ TendstoUniformlyOn (fun i => (p i).toFun) q.toFun l q.dom

/-- **The length is lower semi-continuous** for the uniform convergence of curves. -/
theorem ConvergesUniformly.length_le_liminf {c : ι → Curve X} {γ : Curve X}
    (h : ConvergesUniformly c l γ) : γ.length ≤ liminf (fun i => (c i).length) l := by
  obtain ⟨p, q, hp, rfl, hd, hu⟩ := h
  have h1 := TauCeti.eVariationOn_le_liminf_of_eventually_le (l := l) (s := q.dom)
    (F := fun i => (p i).toFun) (u := fun i => (c i).length)
    (.of_forall fun i => by rw [← hp i, length_mk, hd i]) fun t ht => hu.tendsto_at ht
  rwa [length_mk]

end Convergence

/-- A curve is **compact** if it has a parametrization on a compact interval. -/
def IsCompact {X : Type*} [TopologicalSpace X] (γ : Curve X) : Prop :=
  ∃ p : ParamCurve X, mk p = γ ∧ _root_.IsCompact p.dom

/-- A compact interval of parameters is `[a, b]` with `a ≤ b`. -/
theorem _root_.TopComb.MetricCurves.ParamCurve.exists_dom_eq_Icc {X : Type*} [TopologicalSpace X]
    (p : ParamCurve X) (h : _root_.IsCompact p.dom) : ∃ a b : ℝ, a ≤ b ∧ p.dom = Icc a b :=
  ⟨sInf p.dom, sSup p.dom, csInf_le_csSup p.nonempty h.bddBelow h.bddAbove,
    eq_Icc_of_connected_compact ⟨p.nonempty, p.ordConnected.isPreconnected⟩ h⟩

/-- **The constant speed parametrization on `[0, 1]`** of a compact curve of finite length. -/
theorem IsCompact.exists_constantSpeed {X : Type*} [EMetricSpace X] {γ : Curve X}
    (h : γ.IsCompact) (hγ : γ.length ≠ ∞) : ∃ p : ParamCurve X, mk p = γ ∧ p.dom = Icc 0 1 ∧
      HasConstantSpeedOnWith p.toFun (Icc 0 1) γ.length.toNNReal := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨a, b, hab, hI⟩ := p.exists_dom_eq_Icc hp
  rw [length_mk, hI] at hγ ⊢
  obtain ⟨_, ⟨d, rfl, hd, hdc⟩, hs, -⟩ :=
    exists_constantSpeed_unitInterval hab (hI ▸ p.continuousOn) hγ
  exact ⟨d, (hdc p rfl hI).symm, hd, hs⟩

/-- **The theorem of Arzelà and Ascoli for curves** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 2.5.14). In a compact metric space, a sequence of compact curves
with uniformly bounded lengths has a subsequence that converges uniformly to a compact curve. The
length of the limit is at most each bound for the lengths. -/
theorem exists_subseq_convergesUniformly {X : Type*} [EMetricSpace X] [CompactSpace X]
    {c : ℕ → Curve X} (hc : ∀ n, (c n).IsCompact) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ n, (c n).length ≤ C) : ∃ (γ : Curve X) (k : ℕ → ℕ), StrictMono k ∧ γ.IsCompact ∧
      γ.length ≤ C ∧ ConvergesUniformly (c ∘ k) atTop γ := by
  choose p hp hpI hps using fun n => (hc n).exists_constantSpeed (ne_top_of_le_ne_top hC (h n))
  have hlip (n : ℕ) : LipschitzOnWith C.toNNReal (p n).toFun (Icc 0 1) :=
    (hps n).lipschitzOnWith.weaken (ENNReal.toNNReal_mono hC (h n))
  obtain ⟨g, k, hk, hg, -, hlim⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith
    isCompact_univ hlip fun n => mapsTo_univ _ _
  let q : ParamCurve X :=
    ⟨g, Icc 0 1, nonempty_Icc.2 zero_le_one, ordConnected_Icc, hg.continuousOn⟩
  have hconv : ConvergesUniformly (c ∘ k) atTop (mk q) :=
    ⟨fun n => p (k n), q, fun n => hp (k n), rfl, fun n => hpI (k n), hlim⟩
  refine ⟨mk q, k, hk, ⟨q, rfl, isCompact_Icc⟩, ?_, hconv⟩
  exact hconv.length_le_liminf.trans
    ((liminf_le_liminf (.of_forall fun n => h (k n))).trans_eq (liminf_const C))

end Curve

end TopComb.MetricCurves
