module

public import TopComb.PersistenceModules.BarMatching
public import Mathlib.Tactic.Linarith

/-!
# Bottleneck distance under restriction

Theorem 2 of arXiv:1903.08298 for arbitrary families of real intervals.
Each copy has an index even if its endpoints coincide with another pair of
endpoints. Matched intervals remain close after intersection with a common
interval whenever both survive. If only one survives, it is short enough to
leave unmatched.
-/

@[expose] public section

noncomputable section

open Set TopComb.PersistenceModules
open scoped Classical NNReal ENNReal

namespace TopComb.ZigzagDistance

variable {A B : Type*} {X : A → Set ℝ} {Y : B → Set ℝ} {m : A ≃. B}
  {S T W : Set ℝ} {δ : ℝ}

/-- Equation (1) of arXiv:1903.08298, on barcodes. -/
def cut (X : A → Set ℝ) (W : Set ℝ) (a : A) := X a ∩ W

theorem cut_connected (hX : ∀ a, (X a).OrdConnected) (hW : W.OrdConnected) (a) :
    (cut X W a).OrdConnected := (hX a).inter hW

/-- A nearby point can be chosen in the common window. -/
theorem near (hT : T.OrdConnected) (hW : W.OrdConnected) (h : IsClose δ S T)
    (hne : (T ∩ W).Nonempty) {x : ℝ} (hx : x ∈ S ∩ W) :
    ∃ y ∈ T ∩ W, |x - y| ≤ δ := by
  obtain ⟨y, hy, hxy⟩ := h.1 x hx.1
  obtain ⟨z, ht, hw⟩ := hne
  by_cases h₁ : y ∈ W
  · exact ⟨y, ⟨hy, h₁⟩, hxy⟩
  rw [abs_le] at hxy
  rcases le_total x y with h₂ | h₂
  · have hz : z ≤ y := le_of_not_ge (fun hyz => h₁ (hW.out hx.2 hw ⟨h₂, hyz⟩))
    rcases le_total z x with h₃ | h₃
    · exact ⟨x, ⟨hT.out ht hy ⟨h₃, h₂⟩, hx.2⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨z, ⟨ht, hw⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · have hz : y ≤ z := le_of_not_ge (fun hzy => h₁ (hW.out hw hx.2 ⟨hzy, h₂⟩))
    rcases le_total x z with h₃ | h₃
    · exact ⟨x, ⟨hT.out hy ht ⟨h₂, h₃⟩, hx.2⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨z, ⟨ht, hw⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem close_cut (hS : S.OrdConnected) (hT : T.OrdConnected) (hW : W.OrdConnected)
    (h : IsClose δ S T) (hs : (S ∩ W).Nonempty) (ht : (T ∩ W).Nonempty) :
    IsClose δ (S ∩ W) (T ∩ W) := by
  refine ⟨fun _ hx => near hT hW h ht hx, fun _ hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := near hS hW h.symm hs hy
  exact ⟨x, hx, (abs_sub_comm _ _).trans_le hxy⟩

/-- A matched partner of a non-short clipped interval survives clipping. -/
theorem survives (hT : T.OrdConnected) (hW : W.OrdConnected) (h : IsClose δ S T)
    (hδ : 0 ≤ δ) {t} (ht : t ∈ S ∩ W) (hr : t + δ + δ ∈ S ∩ W) :
    (T ∩ W).Nonempty :=
  ⟨t + δ, h.mem_of_mem hT ht.1 hr.1 le_rfl le_rfl,
    hW.out ht.2 hr.2 ⟨le_add_of_nonneg_right hδ, le_add_of_nonneg_right hδ⟩⟩

/-- Retain only the matched pairs whose two bars meet the window. -/
def trim (X : A → Set ℝ) (Y : B → Set ℝ) (W : Set ℝ) (m : A ≃. B) : A ≃. B :=
  pequivOfRel (fun a b => b ∈ m a ∧ (cut X W a).Nonempty ∧ (cut Y W b).Nonempty)
    (fun _ _ _ h h' => Option.mem_unique h.1 h'.1)
    (fun _ _ _ h h' =>
      Option.mem_unique (m.mem_iff_mem.mpr h.1) (m.mem_iff_mem.mpr h'.1))

theorem mem_trim {a : A} {b : B} :
    b ∈ trim X Y W m a ↔ b ∈ m a ∧ (cut X W a).Nonempty ∧ (cut Y W b).Nonempty :=
  mem_pequivOfRel

/-- Lemma 3 of arXiv:1903.08298 including the diagonal costs of unmatched bars. -/
theorem matching_cut (hX : ∀ a, (X a).OrdConnected) (hY : ∀ b, (Y b).OrdConnected)
    (hW : W.OrdConnected) (hδ : 0 ≤ δ) (h : IsBarMatching δ X Y m) :
    IsBarMatching δ (cut X W) (cut Y W) (trim X Y W m) where
  isClose hab := by
    obtain ⟨he, ha, hb⟩ := mem_trim.mp hab
    exact close_cut (hX _) (hY _) hW (h.isClose he) ha hb
  isShort_left a hn t ht hr := by
    by_cases he : ∃ b, b ∈ m a
    · obtain ⟨b, hb⟩ := he
      exact hn b <| mem_trim.mpr ⟨hb, ⟨_, ht⟩, survives (hY _) hW (h.isClose hb) hδ ht hr⟩
    exact h.isShort_left a (not_exists.mp he) _ ht.1 hr.1
  isShort_right b hn t ht hr := by
    by_cases he : ∃ a, b ∈ m a
    · obtain ⟨a, ha⟩ := he
      exact hn a <| mem_trim.mpr ⟨ha, survives (hX _) hW (h.isClose ha).symm hδ ht hr, ⟨_, ht⟩⟩
    exact h.isShort_right b (not_exists.mp he) _ ht.1 hr.1

/-- Theorem 2 of arXiv:1903.08298. The restriction can be any interval
and the input can include bars with infinite endpoints. -/
theorem bottleneck_cut (hX : ∀ a, (X a).OrdConnected) (hY : ∀ b, (Y b).OrdConnected)
    (hW : W.OrdConnected) : bottleneckDist (cut X W) (cut Y W) ≤ bottleneckDist X Y := by
  apply le_sInf
  rintro _ ⟨δ, ⟨m, hm⟩, rfl⟩
  exact bottleneckDist_le (matching_cut hX hY hW δ.2 hm)

end TopComb.ZigzagDistance
