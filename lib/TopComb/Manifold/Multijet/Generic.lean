module

public import TopComb.Manifold.Multijet.Cover
public import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Baire.Lemmas

/-!
# Generic regularity from local translations

Sard's theorem supplies arbitrarily small regular values of each individual test map.
If a family realizes constant translations locally, these give density on a countable
compact cover. Joint openness of the regularity test gives openness on each piece.
-/

@[expose] public section

open Filter Set Topology TauCeti
open scoped ContDiff Manifold

namespace TopComb.Multijet

variable {S : Type*} [TopologicalSpace S]

/-- Residual in the exact sense of Frick–Harrison, §3.1. -/
def ResidualGδ (T : Set S) : Prop :=
  ∃ O : ℕ → Set S, (∀ n, IsOpen (O n) ∧ Dense (O n)) ∧ T = ⋂ n, O n

theorem ResidualGδ.isGδ {T : Set S} (h : ResidualGδ T) : IsGδ T := by
  obtain ⟨O, hO, rfl⟩ := h
  exact IsGδ.iInter_of_isOpen fun i => (hO i).1

theorem ResidualGδ.dense [BaireSpace S] {T : Set S} (h : ResidualGδ T) : Dense T := by
  obtain ⟨O, hO, rfl⟩ := h
  exact dense_iInter_of_isOpen (fun i => (hO i).1) (fun i => (hO i).2)

variable {L G W V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace G] [TopologicalSpace W] [ChartedSpace G W]
  {K : ModelWithCorners ℝ L G} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (K) in
/-- Regularity of all zeros in a specified part of the source. -/
def RegularOn (U : Set W) (F : W → V) : Prop :=
  ∀ w ∈ U, F w = 0 → IsRegularPoint K 𝓘(ℝ, V) F w

/-- Testing a jointly open condition on a compact set preserves openness. -/
theorem isOpen_regularOn {F : S → W → V}
    (ho : IsOpen {p : S × W | F p.1 p.2 = 0 → IsRegularPoint K 𝓘(ℝ, V) (F p.1) p.2})
    {U : Set W} (hc : IsCompact U) :
    IsOpen {f | RegularOn K U (F f)} := by
  refine isOpen_iff_mem_nhds.mpr fun f hf => ?_
  exact hc.eventually_forall_of_forall_eventually fun z hz =>
    ho.mem_nhds (show (f, z) ∈ _ from hf z hz)

variable [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [K.Boundaryless]
  [IsManifold K ∞ W] [SecondCountableTopology W]

/-- Local translations realize Sard's regular values as regular zeros. -/
theorem dense_regularOn_of_shift {F : S → W → V}
    (hF : ∀ f, ContMDiff K 𝓘(ℝ, V) ∞ (F f))
    {A U : Set W} (hA : IsOpen A) (hU : U ⊆ A)
    (hshift : ∀ f : S, ∃ P : V → S, Tendsto P (𝓝 0) (𝓝 f) ∧
      ∀ v : V, ∀ z ∈ A, F (P v) z = F f z + v) :
    Dense {f | RegularOn K U (F f)} := by
  refine dense_iff_inter_open.mpr fun O hO ⟨f, hf⟩ => ?_
  obtain ⟨P, ht, hP⟩ := hshift f
  have ht' : Tendsto (fun v => P (-v)) (𝓝 0) (𝓝 f) :=
    ht.comp (by simpa using (continuous_neg.tendsto (0 : V)))
  have hd := (hF f).dense_isRegularValue (by simp)
  obtain ⟨v, hv, hvO⟩ := hd.inter_nhds_nonempty (ht' (hO.mem_nhds hf))
  refine ⟨P (-v), hvO, ?_⟩
  intro z hz he
  have heq : F (P (-v)) =ᶠ[𝓝 z] (fun y => F f y + -v) :=
    Filter.mem_of_superset (hA.mem_nhds (hU hz)) (fun t ht => hP (-v) t ht)
  rw [heq.eq_of_nhds, ← sub_eq_add_neg, sub_eq_zero] at he
  rw [isRegularPoint_iff_surjective_mvfderiv, heq.mvfderiv_eq, mvfderiv_add_const,
    ← isRegularPoint_iff_surjective_mvfderiv]
  exact IsRegularValue.isRegularPoint hv he

/-- Generic regular zeros on an open set. Neither the set nor the test manifold needs
to be compact. If the set is compact, the full regularity condition is open. -/
theorem generic_regularOn [LocallyCompactSpace W] {F : S → W → V}
    (hF : ∀ f, ContMDiff K 𝓘(ℝ, V) ∞ (F f))
    (ho : IsOpen {p : S × W | F p.1 p.2 = 0 → IsRegularPoint K 𝓘(ℝ, V) (F p.1) p.2})
    {U : Set W} (hU : IsOpen U)
    (hshift : ∀ w ∈ U, ∃ A : Set W, IsOpen A ∧ w ∈ A ∧
      ∀ f : S, ∃ P : V → S, Tendsto P (𝓝 0) (𝓝 f) ∧
        ∀ v : V, ∀ z ∈ A, F (P v) z = F f z + v) :
    ResidualGδ {f | RegularOn K U (F f)} ∧
      (IsCompact U → IsOpen {f | RegularOn K U (F f)}) := by
  refine ⟨?_, isOpen_regularOn ho⟩
  choose A hA hw hP using fun w : U => hshift w w.2
  have hc : U ⊆ ⋃ w, A w := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hw ⟨z, hz⟩⟩
  obtain ⟨C, hC, he⟩ := exists_subordinate_compact_cover hU hA hc
  refine ⟨fun n => {f | RegularOn K (C n) (F f)}, fun n =>
    ⟨isOpen_regularOn ho (hC n).1, ?_⟩, ?_⟩
  · rcases (C n).eq_empty_or_nonempty with h | h
    · simp [h, RegularOn]
    obtain ⟨w, hw⟩ := (hC n).2.2 h
    exact dense_regularOn_of_shift hF (hA w) hw (hP w)
  · ext f
    simp only [mem_ofPred_eq, mem_iInter, RegularOn]
    rw [← he]
    simp only [mem_iUnion, forall_exists_index]
    exact forall_comm

end TopComb.Multijet
