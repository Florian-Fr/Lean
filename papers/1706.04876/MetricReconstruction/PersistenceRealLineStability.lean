module

public import MetricReconstruction.PersistenceRealLineDiagram
public import Mathlib.Data.EReal.Operations

import Mathlib.Combinatorics.Hall.Basic

@[expose] public section

/-!
# Algebraic stability over the real line

F. Chazal, D. Cohen-Steiner, M. Glisse, L. J. Guibas and S. Y. Oudot, *Proximity of persistence
modules and their diagrams* (SoCG 2009): the diagrams of two q-tame persistence modules over `ℝ`
that are `δ`-interleaved have a matching of cost at most `δ`. Diagrams are families of intervals of
`ℝ` that count the ranks of the structure maps (`IsIntervalDiagram`), and births and deaths are
extended real numbers, so intervals may be unbounded on both sides.

The modules on `[0, ∞)` given by the restrictions to `[-R, ∞)` are `δ`-interleaved, so their
canonical diagrams have a matching of cost `δ`. An interval longer than `2 δ` has only finitely many
possible partners, and for large `R` a partner in the restrictions is a partner for the intervals of
`ℝ`. Hall's theorem then gives a matching of the two families.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory Set Filter
open scoped NNReal ENNReal Classical

namespace MetricReconstruction

universe u

/-! ### Endpoints and matchings -/

/-- The birth of an interval of `ℝ`: its left endpoint in the extended real numbers. -/
def intervalBirth (S : Set ℝ) : EReal := ⨅ x ∈ S, (x : EReal)

/-- The death of an interval of `ℝ`: its right endpoint in the extended real numbers. -/
def intervalDeath (S : Set ℝ) : EReal := ⨆ x ∈ S, (x : EReal)

theorem intervalBirth_lt_iff {S : Set ℝ} {c : ℝ} : intervalBirth S < c ↔ ∃ x ∈ S, x < c := by
  simp [intervalBirth, iInf_lt_iff]

theorem lt_intervalDeath_iff {S : Set ℝ} {c : ℝ} :
    (c : EReal) < intervalDeath S ↔ ∃ x ∈ S, c < x := by
  simp [intervalDeath, lt_iSup_iff]

/-- The births of two intervals differ by at most `δ`, and so do their deaths. Two infinite
endpoints of the same sign are at distance zero. -/
structure IntervalsWithin (S T : Set ℝ) (δ : ℝ≥0) : Prop where
  birth_le : intervalBirth S ≤ intervalBirth T + (δ : ℝ)
  birth_ge : intervalBirth T ≤ intervalBirth S + (δ : ℝ)
  death_le : intervalDeath S ≤ intervalDeath T + (δ : ℝ)
  death_ge : intervalDeath T ≤ intervalDeath S + (δ : ℝ)

theorem IntervalsWithin.symm {S T : Set ℝ} {δ : ℝ≥0} (h : IntervalsWithin S T δ) :
    IntervalsWithin T S δ :=
  ⟨h.birth_ge, h.birth_le, h.death_ge, h.death_le⟩

/-- An interval longer than `2 δ`. -/
def IntervalLongerThan (S : Set ℝ) (δ : ℝ≥0) : Prop :=
  intervalBirth S + ((δ + δ : ℝ≥0) : ℝ) < intervalDeath S

/-- **A matching of cost at most `δ`** of two families of intervals: a partial bijection such that
the endpoints of partners differ by at most `δ` and every interval longer than `2 δ` has a partner.
-/
def HasIntervalMatching {A B : Type*} (I : A → Set ℝ) (J : B → Set ℝ) (δ : ℝ≥0) : Prop :=
  ∃ r : A → B → Prop, (∀ {a a' b}, r a b → r a' b → a = a') ∧
    (∀ {a b b'}, r a b → r a b' → b = b') ∧
    (∀ {a b}, r a b → IntervalsWithin (I a) (J b) δ) ∧
    (∀ a, IntervalLongerThan (I a) δ → ∃ b, r a b) ∧
    ∀ b, IntervalLongerThan (J b) δ → ∃ a, r a b

/-- The bottleneck distance of two families of intervals. -/
def intervalBottleneckDistance {A B : Type*} (I : A → Set ℝ) (J : B → Set ℝ) : ℝ≥0∞ :=
  ⨅ (δ : ℝ≥0) (_ : HasIntervalMatching I J δ), (δ : ℝ≥0∞)

/-! ### Comparison with the restrictions -/

section Window

variable {S T : Set ℝ} {δ : ℝ≥0} {R : ℝ}

private theorem birth_window_lt (hS : (windowSet S R).Nontrivial) {c : ℝ} (hc : -R < c)
    (h : intervalBirth S < c) (hord : S.OrdConnected) {x : ℝ≥0} (hx : c ≤ x - R) :
    (intervalBar _ hS).birth < x := by
  obtain ⟨y, hy, hyc⟩ := intervalBirth_lt_iff.1 h
  obtain ⟨z, hz⟩ := hS.nonempty
  rw [intervalBar_birth_lt_iff]
  by_cases hyR : -R ≤ y
  · refine ⟨⟨y + R, by linarith⟩, ?_, ?_⟩
    · change y + R - R ∈ S
      rwa [add_sub_cancel_right]
    · exact NNReal.coe_lt_coe.1 (show y + R < x by linarith)
  · refine ⟨0, ?_, ?_⟩
    · refine hord.out hy hz ⟨?_, ?_⟩
      · rw [NNReal.coe_zero]
        linarith
      · rw [NNReal.coe_zero]
        have := z.2
        linarith [z.coe_nonneg]
    · rw [← NNReal.coe_lt_coe, NNReal.coe_zero]
      linarith

private theorem birth_lt_of_window (hS : (windowSet S R).Nontrivial) {x : ℝ≥0} {c : ℝ}
    (h : (intervalBar _ hS).birth < x) (hx : x - R ≤ c) : intervalBirth S < c := by
  obtain ⟨y, hy, hyx⟩ := (intervalBar_birth_lt_iff hS).1 h
  exact intervalBirth_lt_iff.2 ⟨_, hy, by have := NNReal.coe_lt_coe.2 hyx; linarith⟩

private theorem lt_death_window (hS : (windowSet S R).Nontrivial) {x : ℝ≥0} {c : ℝ}
    (h : c < intervalDeath S) (hx : (x : ℝ) - R ≤ c) : (x : ℝ≥0∞) < (intervalBar _ hS).death := by
  obtain ⟨y, hy, hyc⟩ := lt_intervalDeath_iff.1 h
  rw [lt_intervalBar_death_iff]
  refine ⟨⟨y + R, by linarith [x.coe_nonneg]⟩, ?_, ?_⟩
  · change y + R - R ∈ S
    rwa [add_sub_cancel_right]
  · exact NNReal.coe_lt_coe.1 (show (x : ℝ) < y + R by linarith)

private theorem lt_death_of_window (hS : (windowSet S R).Nontrivial) {x : ℝ≥0} {c : ℝ}
    (h : (x : ℝ≥0∞) < (intervalBar _ hS).death) (hx : c ≤ x - R) : c < intervalDeath S := by
  obtain ⟨y, hy, hyx⟩ := (lt_intervalBar_death_iff hS).1 h
  exact lt_intervalDeath_iff.2 ⟨_, hy, by have := NNReal.coe_lt_coe.2 hyx; linarith⟩

private theorem coe_add_lt_of_lt {a : EReal} {c d : ℝ} (h : a + (d : EReal) < c) :
    a < ((c - d : ℝ) : EReal) := by
  rw [EReal.coe_sub]
  exact (EReal.lt_sub_iff_add_lt (Or.inl (EReal.coe_ne_bot d)) (Or.inl (EReal.coe_ne_top d))).2 h

private theorem lt_of_coe_add_lt {a : EReal} {c d : ℝ}
    (h : ((c + d : ℝ) : EReal) < a + (d : EReal)) :
    (c : EReal) < a := by
  by_contra! hle
  exact h.not_ge ((add_le_add_left hle _).trans_eq (EReal.coe_add c d).symm)

/-- The bound for the deaths in the restrictions gives the bound over the real line. -/
private theorem death_le_of_window (hS : (windowSet S R).Nontrivial)
    (hT : (windowSet T R).Nontrivial)
    (h : (intervalBar _ hS).death ≤ (intervalBar _ hT).death + δ) :
    intervalDeath S ≤ intervalDeath T + (δ : ℝ) := by
  by_contra! hlt
  obtain ⟨c, hc, hcS⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hcT := coe_add_lt_of_lt hc
  obtain ⟨z, hz⟩ := hT.nonempty
  have hzc : (z : ℝ) - R < c - δ := by
    by_contra! hle
    refine hcT.not_ge ((EReal.coe_le_coe_iff.2 hle).trans ?_)
    exact le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ T) => (x : EReal)) _ hz
  have hz0 := z.coe_nonneg
  have hd := δ.coe_nonneg
  let x : ℝ≥0 := ⟨c - δ + R, by linarith⟩
  have h1 : ((x + δ : ℝ≥0) : ℝ≥0∞) < (intervalBar _ hS).death :=
    lt_death_window hS hcS (by rw [NNReal.coe_add]; change c - δ + R + δ - R ≤ c; linarith)
  have h2 : (x : ℝ≥0∞) < (intervalBar _ hT).death := by
    rw [ENNReal.coe_add] at h1
    exact (ENNReal.add_lt_add_iff_right ENNReal.coe_ne_top).1 (h1.trans_le h)
  exact lt_asymm hcT (lt_death_of_window hT h2 (by change c - δ ≤ c - δ + R - R; linarith))

/-- The bound for the births in the restrictions gives the bound over the real line, if the larger
birth is not close to the left end of the restriction. -/
private theorem birth_le_of_window (hord : T.OrdConnected) (hS : (windowSet S R).Nontrivial)
    (hT : (windowSet T R).Nontrivial)
    (h : (intervalBar _ hS).birth ≤ (intervalBar _ hT).birth + δ)
    (hR : ((-R + δ : ℝ) : EReal) < intervalBirth S) :
    intervalBirth S ≤ intervalBirth T + (δ : ℝ) := by
  by_contra! hlt
  obtain ⟨c, hc, hcS⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt hlt hR)
  obtain ⟨hc1, hc2⟩ := max_lt_iff.1 hc
  have hcR := EReal.coe_lt_coe_iff.1 hc2
  let x : ℝ≥0 := ⟨c - δ + R, by linarith⟩
  have h1 : (intervalBar _ hT).birth < x :=
    birth_window_lt hT (c := c - δ) (by linarith) (coe_add_lt_of_lt hc1) hord
      (by change c - δ ≤ c - δ + R - R; linarith)
  have h2 : (intervalBar _ hS).birth < x + δ := h.trans_lt (add_lt_add_left h1 δ)
  exact lt_asymm hcS (birth_lt_of_window hS h2
    (by rw [NNReal.coe_add]; change c - δ + R + δ - R ≤ c; linarith))

end Window

/-! ### Partners of a long interval -/

/-- A long interval contains two real numbers with a margin of `δ` on both sides. -/
private theorem exists_margin {S : Set ℝ} {δ : ℝ≥0} (h : IntervalLongerThan S δ) :
    ∃ s t : ℝ, s < t ∧ intervalBirth S + (δ : ℝ) < s ∧ ((t + δ : ℝ) : EReal) < intervalDeath S := by
  obtain ⟨c, hc, hcS⟩ := EReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨p, hp, hpc⟩ := EReal.lt_iff_exists_real_btwn.1 (coe_add_lt_of_lt hc)
  have hpc' := EReal.coe_lt_coe_iff.1 hpc
  rw [NNReal.coe_add] at hpc'
  refine ⟨p + δ, c - δ, by linarith, ?_, by rwa [sub_add_cancel]⟩
  rw [EReal.coe_add]
  exact EReal.add_lt_add_right_coe hp _

variable {A B : Type*} {I : A → Set ℝ} {J : B → Set ℝ} {δ : ℝ≥0}

private theorem mem_of_lt_of_lt {T : Set ℝ} (hT : T.OrdConnected) {s t : ℝ} (hst : s ≤ t)
    (hs : intervalBirth T < s) (ht : t < intervalDeath T) : s ∈ T ∧ t ∈ T := by
  obtain ⟨x, hx, hxs⟩ := intervalBirth_lt_iff.1 hs
  obtain ⟨y, hy, hty⟩ := lt_intervalDeath_iff.1 ht
  exact ⟨hT.out hx hy ⟨hxs.le, hst.trans hty.le⟩, hT.out hx hy ⟨hxs.le.trans hst, hty.le⟩⟩

private theorem finite_partners (hJ : ∀ b, (J b).OrdConnected)
    (hfin : ∀ ⦃s t : ℝ⦄, s < t → {b | s ∈ J b ∧ t ∈ J b}.Finite) {S : Set ℝ}
    (hS : IntervalLongerThan S δ) : {b | IntervalsWithin S (J b) δ}.Finite := by
  obtain ⟨s, t, hst, hs, ht⟩ := exists_margin hS
  refine (hfin hst).subset fun b hb => mem_of_lt_of_lt (hJ b) hst.le (hb.birth_ge.trans_lt hs) ?_
  exact lt_of_coe_add_lt (ht.trans_le hb.death_le)

/-- For large `R` a long interval has a long restriction, and its partners among the restrictions
are partners over the real line. -/
private theorem eventually_partners (hJ : ∀ b, (J b).OrdConnected)
    (hfin : ∀ ⦃s t : ℝ⦄, s < t → {b | s ∈ J b ∧ t ∈ J b}.Finite) {S : Set ℝ}
    (hord : S.OrdConnected) (hS : IntervalLongerThan S δ) :
    ∀ᶠ R : ℝ in atTop, ∃ h : (windowSet S R).Nontrivial,
      (intervalBar _ h).toPersistenceBar.IsLongAt δ ∧ ∀ b, ∀ hb : (windowSet (J b) R).Nontrivial,
        (intervalBar _ h).toPersistenceBar.CanMatchAt (intervalBar _ hb).toPersistenceBar δ →
          IntervalsWithin S (J b) δ := by
  obtain ⟨s, t, hst, hs, ht⟩ := exists_margin hS
  have hd := δ.coe_nonneg
  have hs' := coe_add_lt_of_lt hs
  have hmem : s - δ ∈ S ∧ t + δ ∈ S := mem_of_lt_of_lt hord (by linarith) hs' ht
  -- the interval is long in the restriction
  have hlong : ∀ᶠ R : ℝ in atTop, ∃ h : (windowSet S R).Nontrivial,
      (intervalBar _ h).toPersistenceBar.IsLongAt δ := by
    filter_upwards [eventually_gt_atTop (-(s - δ))] with R hR
    let x : ℝ≥0 := ⟨s - δ + R, by linarith⟩
    let y : ℝ≥0 := ⟨t + δ + R, by linarith⟩
    have hx : x ∈ windowSet S R := by
      change s - δ + R - R ∈ S
      rw [add_sub_cancel_right]
      exact hmem.1
    have hy : y ∈ windowSet S R := by
      change t + δ + R - R ∈ S
      rw [add_sub_cancel_right]
      exact hmem.2
    have hxy : x + (δ + δ) < y := by
      rw [← NNReal.coe_lt_coe]
      push_cast
      change s - δ + R + (δ + δ) < t + δ + R
      linarith
    refine ⟨⟨x, hx, y, hy, ((le_add_of_nonneg_right zero_le).trans_lt hxy).ne⟩, ?_⟩
    refine (ENNReal.coe_le_coe.2 (add_le_add_left (csInf_le (OrderBot.bddBelow _) hx) _)).trans_lt
      ((ENNReal.coe_lt_coe.2 hxy).trans_le (le_sSup ⟨y, hy, rfl⟩))
  -- partners with a finite birth close to the left end of the restriction do not occur
  have hbot : intervalBirth S = ⊥ → ∀ᶠ R : ℝ in atTop, ∀ b ∈ (hfin hst).toFinset,
      intervalBirth (J b) = ⊥ ∨ ((-R + δ : ℝ) : EReal) < intervalBirth (J b) := by
    intro _
    rw [eventually_all_finset]
    intro b _
    by_cases h : intervalBirth (J b) = ⊥
    · exact Eventually.of_forall fun _ => Or.inl h
    · obtain ⟨c, -, hc⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 h)
      filter_upwards [eventually_gt_atTop (δ - c)] with R hR
      exact Or.inr ((EReal.coe_lt_coe_iff.2 (by linarith)).trans hc)
  by_cases hinf : intervalBirth S = ⊥
  · filter_upwards [hlong, hbot hinf, eventually_gt_atTop (δ - s + δ)] with R ⟨h, hl⟩ hR hRs
    refine ⟨h, hl, fun b hb hm => ?_⟩
    -- the birth of the restriction of `S` is zero
    have h0 : (intervalBar _ hb).birth < ⟨s + R, by linarith⟩ := by
      refine hm.1.2.trans_lt ?_
      have h1 : (intervalBar _ h).birth < ⟨s + R - δ, by linarith⟩ :=
        birth_window_lt h (c := s - δ) (by linarith) (hinf ▸ EReal.bot_lt_coe _) hord
          (by change s - δ ≤ s + R - δ - R; linarith)
      refine (add_lt_add_left h1 δ).trans_eq (NNReal.eq ?_)
      change s + R - δ + δ = s + R
      ring
    have hdeath := death_le_of_window h hb hm.2.1
    have hT : s ∈ J b ∧ t ∈ J b := by
      refine mem_of_lt_of_lt (hJ b) hst.le
        (birth_lt_of_window hb h0 (by change s + R - R ≤ s; linarith))
        (lt_of_coe_add_lt (ht.trans_le hdeath))
    have hbirth : intervalBirth (J b) = ⊥ := by
      refine (hR b ((hfin hst).mem_toFinset.2 hT)).resolve_right fun hlt => ?_
      have h1 := birth_le_of_window hord hb h hm.1.2 hlt
      rw [hinf, EReal.bot_add] at h1
      exact not_lt_bot (hlt.trans_le h1)
    refine ⟨?_, ?_, hdeath, death_le_of_window hb h hm.2.2⟩
    · rw [hinf]
      exact bot_le
    · rw [hbirth]
      exact bot_le
  · obtain ⟨c, -, hc⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 hinf)
    filter_upwards [hlong, eventually_gt_atTop (δ - c)] with R ⟨h, hl⟩ hR
    have hRS : ((-R + δ : ℝ) : EReal) < intervalBirth S :=
      (EReal.coe_lt_coe_iff.2 (by linarith)).trans hc
    refine ⟨h, hl, fun b hb hm => ⟨birth_le_of_window (hJ b) h hb hm.1.1 hRS, ?_,
      death_le_of_window h hb hm.2.1, death_le_of_window hb h hm.2.2⟩⟩
    by_contra! hlt
    refine hlt.not_ge (birth_le_of_window hord hb h hm.1.2 (lt_of_le_of_lt ?_ hlt))
    exact hRS.le.trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 hd))

/-! ### Two families of choices -/

/-- Two injective choices on the vertices that must be covered give one matching that covers all of
them (N. S. Mendelsohn and A. L. Dulmage). -/
private theorem exists_relation_of_choices {A B : Type*} (adj : A → B → Prop) (reqA : A → Prop)
    (reqB : B → Prop) (f : {a // reqA a} → B) (g : {b // reqB b} → A)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfm : ∀ a, adj a.val (f a)) (hgm : ∀ b, adj (g b) b.val) :
    ∃ rel : A → B → Prop, (∀ {a a' b}, rel a b → rel a' b → a = a') ∧
      (∀ {a b b'}, rel a b → rel a b' → b = b') ∧ (∀ {a b}, rel a b → adj a b) ∧
      (∀ a, reqA a → ∃ b, rel a b) ∧ ∀ b, reqB b → ∃ a, rel a b := by
  let step : A → A → Prop := fun a a' =>
    ∃ (ha : reqA a) (b : {b // reqB b}), f ⟨a, ha⟩ = b.val ∧ g b = a'
  let reached (a : A) : Prop :=
    ∃ x : {a // reqA a}, x.val ∉ range g ∧ Relation.ReflTransGen step x.val a
  have advance {a a' : A} (h : reached a) (hs : step a a') : reached a' := by
    obtain ⟨x, hx, hpath⟩ := h
    exact ⟨x, hx, hpath.tail hs⟩
  refine ⟨fun a b => (∃ ha : reqA a, reached a ∧ f ⟨a, ha⟩ = b) ∨
    ∃ hb : reqB b, ¬ reached a ∧ g ⟨b, hb⟩ = a, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a a' b (⟨ha, hs, he⟩ | ⟨hb, hs, he⟩) (⟨ha', hs', he'⟩ | ⟨hb', hs', he'⟩)
    · exact congrArg Subtype.val (hf (he.trans he'.symm))
    · exact (hs' (advance hs ⟨ha, ⟨b, hb'⟩, he, he'⟩)).elim
    · exact (hs (advance hs' ⟨ha', ⟨b, hb⟩, he', he⟩)).elim
    · exact he.symm.trans he'
  · rintro a b b' (⟨ha, hs, he⟩ | ⟨hb, hs, he⟩) (⟨ha', hs', he'⟩ | ⟨hb', hs', he'⟩)
    · exact he.symm.trans he'
    · exact (hs' hs).elim
    · exact (hs hs').elim
    · exact congrArg Subtype.val (hg (he.trans he'.symm))
  · rintro a b (⟨ha, _, he⟩ | ⟨hb, _, he⟩)
    · exact he ▸ hfm ⟨a, ha⟩
    · exact he ▸ hgm ⟨b, hb⟩
  · intro a ha
    by_cases hs : reached a
    · exact ⟨f ⟨a, ha⟩, Or.inl ⟨ha, hs, rfl⟩⟩
    · obtain ⟨b, hb⟩ : a ∈ range g := by
        by_contra hnot
        exact hs ⟨⟨a, ha⟩, hnot, Relation.ReflTransGen.refl⟩
      exact ⟨b.val, Or.inr ⟨b.property, hs, hb⟩⟩
  · intro b hb
    by_cases hs : reached (g ⟨b, hb⟩)
    · obtain ⟨x, hx, hpath⟩ := hs
      rcases hpath.cases_tail with he | ⟨a, ha, hra, y, hy, hgy⟩
      · exact (hx ⟨⟨b, hb⟩, he⟩).elim
      · exact ⟨a, Or.inl ⟨hra, ⟨x, hx, ha⟩, hy.trans (congrArg Subtype.val (hg hgy))⟩⟩
    · exact ⟨g ⟨b, hb⟩, Or.inr ⟨hb, hs, rfl⟩⟩

variable {k : Type u} [Field k] {V W : ℝ ⥤ ModuleCat.{u} k}

/-- The long intervals of one diagram have different partners in the other one. -/
private theorem exists_injective_partners (hV : IsRealQTame V) (hW : IsRealQTame W)
    (hI : IsIntervalDiagram V I) (hJ : IsIntervalDiagram W J)
    (F : Interleaving V W (NNReal.coe_nonneg δ)) :
    ∃ f : {a // IntervalLongerThan (I a) δ} → B, Function.Injective f ∧
      ∀ a, IntervalsWithin (I a.1) (J (f a)) δ := by
  have hfinite (a : {a // IntervalLongerThan (I a) δ}) :=
    finite_partners hJ.ordConnected hJ.finite a.2
  obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun a => (hfinite a).toFinset).1 fun s => by
      -- choose the partners in a restriction to `[-R, ∞)` for a large `R`
      obtain ⟨R, hR⟩ := ((eventually_all_finset s).2 fun a _ => eventually_partners
        hJ.ordConnected hJ.finite (hI.ordConnected a.1) a.2).exists
      obtain ⟨m⟩ := nonempty_persistenceDiagramMatching_of_qTame_interleaving
        (hV.realWindow R) (hW.realWindow R) (realWindowInterleaving F R)
      obtain ⟨e, he⟩ := hI.exists_equiv_realWindow R
      obtain ⟨e', he'⟩ := hJ.exists_equiv_realWindow R
      let ι (a : s) : PersistenceDiagramLabel (realWindow V R) :=
        e.symm ⟨a.1.1, (hR a.1 a.2).choose⟩
      have hbar (a : s) : persistenceDiagramBar (realWindow V R) (ι a) =
          (intervalBar _ (hR a.1 a.2).choose).toPersistenceBar := by
        rw [← he]
        simp only [ι, Equiv.apply_symm_apply]
      obtain ⟨g, hg, hgm⟩ := m.exists_injectiveChoice
        ⟨ι, fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x => x.1) (e.symm.injective h)))⟩
        fun a => by
          change (persistenceDiagramBar (realWindow V R) (ι a)).IsLongAt δ
          rw [hbar]
          exact (hR a.1 a.2).choose_spec.1
      have hsub : Finset.univ.image (fun a : s => (e' (g a)).1) ⊆
          s.biUnion fun a => (hfinite a).toFinset := by
        intro b hb
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
        refine Finset.mem_biUnion.2 ⟨a.1, a.2, (hfinite a.1).mem_toFinset.2 ?_⟩
        refine (hR a.1 a.2).choose_spec.2 _ (e' (g a)).2 ?_
        rw [he', ← hbar]
        exact hgm a
      refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
      rw [Finset.card_image_of_injective _ fun a b h => hg (e'.injective (Subtype.ext h)),
        Finset.card_univ, Fintype.card_coe]
  exact ⟨f, hf, fun a => (hfinite a).mem_toFinset.1 (hfm a)⟩

/-- **Algebraic stability over the real line** (F. Chazal, D. Cohen-Steiner, M. Glisse, L. J. Guibas
and S. Y. Oudot, *Proximity of persistence modules and their diagrams*, SoCG 2009). If two q-tame
persistence modules over `ℝ` are `δ`-interleaved, then their diagrams have a matching of cost at
most `δ`. -/
theorem hasIntervalMatching_of_interleaving (hV : IsRealQTame V) (hW : IsRealQTame W)
    (hI : IsIntervalDiagram V I) (hJ : IsIntervalDiagram W J)
    (F : Interleaving V W (NNReal.coe_nonneg δ)) : HasIntervalMatching I J δ := by
  obtain ⟨f, hf, hfm⟩ := exists_injective_partners hV hW hI hJ F
  obtain ⟨g, hg, hgm⟩ := exists_injective_partners hW hV hJ hI F.symm
  exact exists_relation_of_choices (fun a b => IntervalsWithin (I a) (J b) δ) _ _ f g hf hg hfm
    fun b => (hgm b).symm

theorem monotone_toRealAddMonoidHom : Monotone ⇑NNReal.toRealHom.toAddMonoidHom := NNReal.coe_mono

/-- The bottleneck distance of the diagrams of two q-tame persistence modules over `ℝ` is at most
their interleaving distance. -/
theorem intervalBottleneckDistance_le_interleavingDist (hV : IsRealQTame V) (hW : IsRealQTame W)
    (hI : IsIntervalDiagram V I) (hJ : IsIntervalDiagram W J) :
    intervalBottleneckDistance I J ≤
      interleavingDist NNReal.toRealHom.toAddMonoidHom monotone_toRealAddMonoidHom V W := by
  rw [interleavingDist_def]
  refine le_sInf ?_
  rintro _ ⟨δ, ⟨F⟩, rfl⟩
  exact iInf₂_le δ (hasIntervalMatching_of_interleaving hV hW hI hJ F)

end MetricReconstruction
