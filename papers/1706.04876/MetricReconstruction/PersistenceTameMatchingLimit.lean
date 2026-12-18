module

public import MetricReconstruction.PersistenceTameMatching

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

/-!
# Attainment of the bottleneck distance

Local finiteness gives finitely many candidates for each required bar at a
slightly larger shift. A finite subset of required bars can therefore use
the same partners at the limiting shift. Infinite Hall then gives one
matching of both families at that shift.
-/

noncomputable section

open Filter Set
open scoped NNReal ENNReal Topology

namespace MetricReconstruction

theorem PersistenceBar.CanMatchAt.mono {bar other : PersistenceBar} {δ ε : ℝ≥0}
    (h : bar.CanMatchAt other δ) (hδε : δ ≤ ε) : bar.CanMatchAt other ε := by
  have hδε' := ENNReal.coe_le_coe.mpr hδε
  exact ⟨⟨h.1.1.trans (add_le_add le_rfl hδε), h.1.2.trans (add_le_add le_rfl hδε)⟩,
    ⟨h.2.1.trans (add_le_add le_rfl hδε'), h.2.2.trans (add_le_add le_rfl hδε')⟩⟩

/-- Widening the shift preserves the matching relation. -/
def PersistencePartialMatching.mono {A B : Type*} {barsA : A → PersistenceBar}
    {barsB : B → PersistenceBar} {δ ε : ℝ≥0} (m : PersistencePartialMatching barsA barsB δ)
    (hδε : δ ≤ ε) : PersistencePartialMatching barsA barsB ε where
  pairs := m.pairs
  leftUnique := m.leftUnique
  rightUnique := m.rightUnique
  birthBounds h := (PersistenceBar.CanMatchAt.mono ⟨m.birthBounds h, m.deathBounds h⟩ hδε).1
  deathBounds h := (PersistenceBar.CanMatchAt.mono ⟨m.birthBounds h, m.deathBounds h⟩ hδε).2
  leftDiagonal a h := (m.leftDiagonal a h).trans
    (ENNReal.coe_le_coe.mpr (add_le_add le_rfl (add_le_add hδε hδε)))
  rightDiagonal b h := (m.rightDiagonal b h).trans
    (ENNReal.coe_le_coe.mpr (add_le_add le_rfl (add_le_add hδε hδε)))

private theorem isOpen_longShift (bar : PersistenceBar) : IsOpen {δ | bar.IsLongAt δ} :=
  isOpen_lt (ENNReal.continuous_coe.comp (continuous_const.add (continuous_id.add continuous_id)))
    continuous_const

private theorem isClosed_matchShift (bar other : PersistenceBar) :
    IsClosed {δ | bar.CanMatchAt other δ} := by
  have birth (a b : ℝ≥0) : IsClosed {δ : ℝ≥0 | a ≤ b + δ} :=
    isClosed_le continuous_const (continuous_const.add continuous_id)
  have death (a b : ℝ≥0∞) : IsClosed {δ : ℝ≥0 | a ≤ b + (δ : ℝ≥0∞)} :=
    isClosed_le continuous_const (continuous_const.add ENNReal.continuous_coe)
  exact ((birth bar.birth other.birth).inter (birth other.birth bar.birth)).inter
    ((death bar.death other.death).inter (death other.death bar.death))

private theorem exists_gt_of_eventually {δ : ℝ≥0} {p : ℝ≥0 → Prop}
    (h : ∀ᶠ ε in 𝓝 δ, p ε) : ∃ ε > δ, p ε := by
  have hgt : ∀ᶠ ε in 𝓝[>] δ, δ < ε := self_mem_nhdsWithin
  exact (hgt.and (h.filter_mono nhdsWithin_le_nhds)).exists

private theorem eventually_matches_at_shift {A : Type*} {bars : A → PersistenceBar}
    (h : PersistenceFamilyLocallyFinite bars) {bar : PersistenceBar} {δ : ℝ≥0}
    (hbar : bar.IsLongAt δ) :
    ∀ᶠ ε in 𝓝 δ, bar.IsLongAt ε ∧ ∀ a, bar.CanMatchAt (bars a) ε → bar.CanMatchAt (bars a) δ := by
  classical
  have hlong : ∀ᶠ ε in 𝓝 δ, bar.IsLongAt ε := (isOpen_longShift bar).mem_nhds hbar
  obtain ⟨ε₀, hδε₀, hlong₀⟩ := exists_gt_of_eventually hlong
  have hfin := h.finite_match_candidates hlong₀
  have hmatch : ∀ᶠ ε in 𝓝 δ, ∀ a ∈ hfin.toFinset,
      bar.CanMatchAt (bars a) ε → bar.CanMatchAt (bars a) δ := by
    apply (Filter.eventually_all_finset _).mpr
    intro a _
    by_cases ha : bar.CanMatchAt (bars a) δ
    · exact Eventually.of_forall (fun _ _ => ha)
    · have hn : ∀ᶠ ε in 𝓝 δ, ¬ bar.CanMatchAt (bars a) ε :=
        (isClosed_matchShift bar (bars a)).isOpen_compl.mem_nhds ha
      exact hn.mono (fun _ hne hm => (hne hm).elim)
  filter_upwards [hlong, hmatch, gt_mem_nhds hδε₀] with ε hε hm he
  exact ⟨hε, fun a ha => hm a (hfin.mem_toFinset.mpr (ha.mono he.le)) ha⟩

private theorem finite_choice_of_larger_shifts {A B : Type*}
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar) {δ : ℝ≥0}
    (hBfinite : PersistenceFamilyLocallyFinite barsB)
    (h : ∀ ε > δ, Nonempty (PersistencePartialMatching barsA barsB ε))
    (s : Finset (PersistenceLongLabels barsA δ)) :
    ∃ f : s → B, Function.Injective f ∧ ∀ a, (barsA a.val.val).CanMatchAt (barsB (f a)) δ := by
  have hs : ∀ᶠ ε in 𝓝 δ, ∀ a ∈ s, (barsA a.val).IsLongAt ε ∧
      ∀ b, (barsA a.val).CanMatchAt (barsB b) ε → (barsA a.val).CanMatchAt (barsB b) δ :=
    (Filter.eventually_all_finset s).mpr (fun a _ =>
      eventually_matches_at_shift hBfinite a.property)
  obtain ⟨ε, hε, he⟩ := exists_gt_of_eventually hs
  obtain ⟨m⟩ := h ε hε
  let e : s ↪ A :=
    ⟨fun a => a.val.val, Subtype.val_injective.comp Subtype.val_injective⟩
  obtain ⟨f, hf, hm⟩ := m.exists_injectiveChoice e fun a => (he a.val a.property).1
  exact ⟨f, hf, fun a => (he a.val a.property).2 _ (hm a)⟩

/-- Matching at each strictly larger shift implies matching at the limiting shift. -/
theorem nonempty_persistencePartialMatching_of_larger_shifts {A B : Type*}
    {barsA : A → PersistenceBar} {barsB : B → PersistenceBar} {δ : ℝ≥0}
    (hAfinite : PersistenceFamilyLocallyFinite barsA) (hBfinite : PersistenceFamilyLocallyFinite barsB)
    (h : ∀ ε > δ, Nonempty (PersistencePartialMatching barsA barsB ε)) :
    Nonempty (PersistencePartialMatching barsA barsB δ) := by
  refine nonempty_persistencePartialMatching_of_finite_choices barsA barsB δ hAfinite hBfinite
    (finite_choice_of_larger_shifts barsA barsB hBfinite h) ?_
  intro s
  obtain ⟨f, hf, hm⟩ := finite_choice_of_larger_shifts barsB barsA hAfinite (fun ε hε => by
    obtain ⟨m⟩ := h ε hε
    exact ⟨m.symm⟩) s
  exact ⟨f, hf, fun b => (hm b).symm⟩

/-- A finite upper bound on the bottleneck distance is the cost bound of
some partial matching when the two families are locally finite. -/
theorem nonempty_persistencePartialMatching_iff_bottleneckDistance_le {A B : Type*}
    {barsA : A → PersistenceBar} {barsB : B → PersistenceBar} {δ : ℝ≥0}
    (hAfinite : PersistenceFamilyLocallyFinite barsA) (hBfinite : PersistenceFamilyLocallyFinite barsB) :
    Nonempty (PersistencePartialMatching barsA barsB δ) ↔
      persistenceBottleneckDistance barsA barsB ≤ (δ : ℝ≥0∞) := by
  refine ⟨fun ⟨m⟩ => persistenceBottleneckDistance_le_of_matching m, ?_⟩
  intro h
  apply nonempty_persistencePartialMatching_of_larger_shifts hAfinite hBfinite
  intro ε hε
  have hlt := h.trans_lt (ENNReal.coe_lt_coe.mpr hε)
  unfold persistenceBottleneckDistance at hlt
  obtain ⟨ε', hlt'⟩ := iInf_lt_iff.mp hlt
  obtain ⟨⟨m⟩, hm⟩ := iInf_lt_iff.mp hlt'
  exact ⟨m.mono ((ENNReal.coe_lt_coe.mp hm).le)⟩

end MetricReconstruction
