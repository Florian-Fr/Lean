module

public import MetricReconstruction.PersistenceTameEssential
public import MetricReconstruction.PersistenceTameMatching

public section

/-!
# Bottleneck stability of essential bars

Interleaving bounds the essential rank at a source by the essential rank
at the shifted source. The ordered rank levels match each other with birth
times at most the interleaving size apart.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

variable {k : Type*} [Field k]

/-- Essential bars satisfy the local finiteness condition for bottleneck matching. -/
theorem persistenceFamilyLocallyFinite_essential {V : ℝ≥0 ⥤ ModuleCat k}
    (hV : IsQTamePersistenceModule V) :
    PersistenceFamilyLocallyFinite (persistenceEssentialBar V) where
  finiteWindow := by
    intro b d η _
    simp [persistenceEssentialBar, ENNReal.coe_ne_top]
  finiteEssential := fun b =>
    (finite_persistenceEssentialLabels_le V hV b).subset (fun _ ha => ha.1)

/-- The right-limit essential birth count inherits the shifted rank inequality. -/
theorem persistenceEssentialBirthRightRank_le_of_interleaving
    {V W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}
    (I : Interleaving V W (zero_le : 0 ≤ δ)) (hW : IsQTamePersistenceModule W) (s : ℝ≥0) :
    persistenceEssentialBirthRightRank V s ≤ persistenceEssentialBirthRightRank W (s + δ) := by
  have hne : {n | ∃ t : ℝ≥0, s + δ < t ∧ persistenceEssentialRank W t = n}.Nonempty :=
    ⟨_, s + δ + 1, lt_add_of_pos_right _ zero_lt_one, rfl⟩
  obtain ⟨t, ht, h⟩ := Nat.sInf_mem hne
  change persistenceEssentialRank W t = persistenceEssentialBirthRightRank W (s + δ) at h
  have hδ : δ ≤ s + δ := le_add_of_nonneg_left zero_le
  have he : (t - δ) + δ = t := tsub_add_cancel_of_le (hδ.trans ht.le)
  have hadd : s + δ < (t - δ) + δ := by rwa [he]
  have hs : s < t - δ := lt_of_add_lt_add_right hadd
  rw [← h]
  refine (persistenceEssentialBirthRightRank_le V hs).trans ?_
  simpa only [he] using persistenceEssentialRank_le_of_interleaving I hW (t - δ)

private theorem essentialBirth_le_add_of_interleaving
    {V W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}
    (I : Interleaving V W (zero_le : 0 ≤ δ))
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W)
    (a : PersistenceEssentialLabel V) (b : PersistenceEssentialLabel W) (hab : a.val = b.val) :
    persistenceEssentialBirth W b ≤ persistenceEssentialBirth V a + δ := by
  have h := (persistenceEssentialBirth_le_iff V hV a _).mp le_rfl
  apply (persistenceEssentialBirth_le_iff W hW b _).mpr
  rw [← hab]
  exact h.trans_le (persistenceEssentialBirthRightRank_le_of_interleaving I hW _)

/-- Interleaved q-tame modules have a matching of their essential bars at the
interleaving shift. Every attained rank level pairs with the same rank level. -/
theorem nonempty_persistenceEssentialMatching_of_interleaving
    {V W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}
    (I : Interleaving V W (zero_le : 0 ≤ δ))
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W) :
    Nonempty (PersistencePartialMatching (persistenceEssentialBar V) (persistenceEssentialBar W) δ) := by
  refine ⟨{
    pairs := fun a b => a.val = b.val
    leftUnique := fun ha hb => Subtype.ext (ha.trans hb.symm)
    rightUnique := fun ha hb => Subtype.ext (ha.symm.trans hb)
    birthBounds := fun {a b} h =>
      ⟨essentialBirth_le_add_of_interleaving I.symm hW hV b a h.symm,
        essentialBirth_le_add_of_interleaving I hV hW a b h⟩
    deathBounds := fun _ => ⟨le_top.trans (le_self_add), le_top.trans (le_self_add)⟩
    leftDiagonal := ?_
    rightDiagonal := ?_ }⟩
  · intro a ha
    obtain ⟨t, ht⟩ := a.property
    exact (ha ⟨⟨a.val, t + δ, ht.trans_le (persistenceEssentialRank_le_of_interleaving I hW t)⟩,
      rfl⟩).elim
  · intro b hb
    obtain ⟨t, ht⟩ := b.property
    exact (hb ⟨⟨b.val, t + δ, ht.trans_le (persistenceEssentialRank_le_of_interleaving I.symm hV t)⟩,
      rfl⟩).elim

/-- The bottleneck distance between essential diagrams is bounded by the
interleaving distance of the q-tame persistence modules. -/
theorem persistenceEssentialBottleneckDistance_le_interleavingDist
    {V W : ℝ≥0 ⥤ ModuleCat k} (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W) :
    persistenceBottleneckDistance (persistenceEssentialBar V) (persistenceEssentialBar W) ≤
      interleavingDist (AddMonoidHom.id NNReal) monotone_id V W := by
  rw [interleavingDist_def]
  apply le_sInf
  rintro _ ⟨δ, ⟨I⟩, rfl⟩
  exact persistenceBottleneckDistance_le_of_matching
    (nonempty_persistenceEssentialMatching_of_interleaving I hV hW).some

end MetricReconstruction
