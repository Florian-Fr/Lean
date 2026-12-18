module

public import MetricReconstruction.PersistenceTameFiniteDiagramStability
public import MetricReconstruction.PersistenceTameFullDiagram
public import MetricReconstruction.PersistenceTameTruncation

public section

/-!
# Bottleneck stability for undecorated q-tame diagrams

For a finite set of required labels of finite death, truncate both modules
above all their deaths by more than the matching shift. In the truncated
diagrams these labels and their partners lie before the cutoff, where the
original multiplicities agree. Finite matching choices give a matching of
the complete finite-death parts. The essential parts match by stabilized ranks.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u

variable {k : Type u} [Field k] {V W : ℝ≥0 ⥤ ModuleCat.{u} k} {δ : ℝ≥0}

private theorem finite_diagram_choices_of_interleaving
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W)
    (I : Interleaving V W (zero_le : 0 ≤ δ))
    (s : Finset (PersistenceLongLabels (persistenceFiniteDiagramBar V) δ)) :
    ∃ f : s → PersistenceFiniteDiagramLabel W, Function.Injective f ∧
      ∀ a, (persistenceFiniteDiagramBar V a.val.val).CanMatchAt (persistenceFiniteDiagramBar W (f a)) δ := by
  classical
  let d (a : PersistenceLongLabels (persistenceFiniteDiagramBar V) δ) :=
    (persistenceFiniteDiagramBar V a.val).death.toNNReal
  let D := s.sup d
  let T := D + δ + 1
  have hbound (a : s) : (persistenceFiniteDiagramBar V a.val.val).death ≤ (D : ℝ≥0∞) := by
    have hd : d a.val ≤ D := Finset.le_sup a.property
    have hne : (persistenceFiniteDiagramBar V a.val.val).death ≠ ⊤ := by simp
    exact (ENNReal.coe_toNNReal hne).symm.le.trans (ENNReal.coe_le_coe.mpr hd)
  have hcut : ((D + δ : ℝ≥0) : ℝ≥0∞) < (T : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ zero_lt_one)
  let eV := persistenceFiniteDiagramLabelTruncateAtEquiv V hV T
  let eW := persistenceFiniteDiagramLabelTruncateAtEquiv W hW T
  let before (a : s) : {a : PersistenceFiniteDiagramLabel V //
      (persistenceFiniteDiagramBar V a).death < (T : ℝ≥0∞)} :=
    ⟨a.val.val, (hbound a).trans_lt ((ENNReal.coe_le_coe.mpr le_self_add).trans_lt hcut)⟩
  let incl : s ↪ PersistenceFiniteDiagramLabel (persistenceTruncateAt V T) :=
    ⟨fun a => (eV (before a)).val, fun a b hab => by
      apply Subtype.ext
      apply Subtype.ext
      change (before a).val = (before b).val
      exact congrArg Subtype.val (eV.injective (Subtype.ext hab))⟩
  have incl_bar (a : s) : persistenceFiniteDiagramBar (persistenceTruncateAt V T) (incl a) =
      persistenceFiniteDiagramBar V a.val.val :=
    persistenceFiniteDiagramLabelTruncateAtEquiv_bar V hV T (before a)
  obtain ⟨m⟩ := nonempty_persistenceFiniteDiagramMatching_of_interleaving
    (hV.truncateAt T) (hW.truncateAt T)
    (fun _ ht => isZero_persistenceTruncateAt_obj V ht)
    (fun _ ht => isZero_persistenceTruncateAt_obj W ht)
    (persistenceTruncateAtInterleaving I T)
  obtain ⟨g, hg, hm⟩ := m.exists_injectiveChoice incl (fun a => incl_bar a ▸ a.val.property)
  have hgT (a : s) : (persistenceFiniteDiagramBar (persistenceTruncateAt W T) (g a)).death <
      (T : ℝ≥0∞) := by
    have hb := (hm a).2.2
    rw [incl_bar a] at hb
    exact hb.trans_lt ((add_le_add (hbound a) (le_rfl : (δ : ℝ≥0∞) ≤ δ)).trans_lt
      (by simpa only [ENNReal.coe_add] using hcut))
  let after (a : s) := eW.symm ⟨g a, hgT a⟩
  have after_bar (a : s) : persistenceFiniteDiagramBar (persistenceTruncateAt W T) (g a) =
      persistenceFiniteDiagramBar W (after a).val :=
    (persistenceFiniteDiagramLabelTruncateAtEquiv_symm_bar W hW T ⟨g a, hgT a⟩).symm
  refine ⟨fun a => (after a).val, ?_, fun a => ?_⟩
  · intro a b h
    apply hg
    have he := congrArg (fun x => (eW x).val)
      (Subtype.ext h : after a = after b)
    simpa only [after, Equiv.apply_symm_apply] using he
  · simpa only [incl_bar, after_bar] using hm a

/-- Interleaved q-tame persistence modules have a matching of their finite-death
diagram labels at the interleaving shift. -/
theorem nonempty_persistenceFiniteDiagramMatching_of_qTame_interleaving
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W)
    (I : Interleaving V W (zero_le : 0 ≤ δ)) :
    Nonempty (PersistencePartialMatching (persistenceFiniteDiagramBar V) (persistenceFiniteDiagramBar W) δ) :=
  nonempty_persistencePartialMatching_of_finite_choices _ _ _
    (persistenceFiniteDiagramBar_locallyFinite _ hV) (persistenceFiniteDiagramBar_locallyFinite _ hW)
    (finite_diagram_choices_of_interleaving hV hW I) fun s => by
      obtain ⟨g, hg, hmatch⟩ := finite_diagram_choices_of_interleaving hW hV I.symm s
      exact ⟨g, hg, fun b => (hmatch b).symm⟩

/-- Interleaved q-tame modules have a partial matching of their full undecorated
diagrams at the interleaving shift. -/
theorem nonempty_persistenceDiagramMatching_of_qTame_interleaving
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W)
    (I : Interleaving V W (zero_le : 0 ≤ δ)) :
    Nonempty (PersistencePartialMatching (persistenceDiagramBar V) (persistenceDiagramBar W) δ) := by
  obtain ⟨m⟩ := nonempty_persistenceFiniteDiagramMatching_of_qTame_interleaving hV hW I
  obtain ⟨m'⟩ := nonempty_persistenceEssentialMatching_of_interleaving I hV hW
  exact ⟨m.sumElim m'⟩

/-- Algebraic stability for q-tame modules on the nonnegative real line:
the bottleneck distance of their undecorated diagrams is bounded by the
interleaving distance. -/
theorem persistenceDiagramBottleneckDistance_le_interleavingDist
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W) :
    persistenceBottleneckDistance (persistenceDiagramBar V) (persistenceDiagramBar W) ≤
      interleavingDist (AddMonoidHom.id NNReal) monotone_id V W := by
  rw [interleavingDist_def]
  apply le_sInf
  rintro _ ⟨δ, ⟨I⟩, rfl⟩
  exact persistenceBottleneckDistance_le_of_matching
    (nonempty_persistenceDiagramMatching_of_qTame_interleaving hV hW I).some

end MetricReconstruction
