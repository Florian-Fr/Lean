module

public import MetricReconstruction.PersistenceStability

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Basic.ENNReal.Operations

@[expose] public section

/-!
# Hall matchings for persistence barcodes

For a fixed bottleneck shift, bars longer than twice the shift must be
paired. Hall's inequalities on the two sets of required labels give
injective choices of partners in each direction. A Cantor–Bernstein
argument combines the choices into one matching.
-/

noncomputable section

open scoped NNReal ENNReal

namespace MetricReconstruction

/-- A bar too long to be left unpaired at the given bottleneck shift. -/
def PersistenceBar.IsLongAt (bar : PersistenceBar) (δ : ℝ≥0) : Prop :=
  ((bar.birth + (δ + δ) : ℝ≥0) : ℝ≥0∞) < bar.death

/-- Two bars whose corresponding endpoints are within the bottleneck shift. -/
def PersistenceBar.CanMatchAt (bar other : PersistenceBar) (δ : ℝ≥0) : Prop :=
  (bar.birth ≤ other.birth + δ ∧ other.birth ≤ bar.birth + δ) ∧
    (bar.death ≤ other.death + δ ∧ other.death ≤ bar.death + δ)

theorem PersistenceBar.CanMatchAt.symm {bar other : PersistenceBar} {δ : ℝ≥0}
    (h : bar.CanMatchAt other δ) : other.CanMatchAt bar δ :=
  ⟨⟨h.1.2, h.1.1⟩, ⟨h.2.2, h.2.1⟩⟩

/-- A partial matching read from its other side. -/
def PersistencePartialMatching.symm {A B : Type*} {barsA : A → PersistenceBar}
    {barsB : B → PersistenceBar} {δ : ℝ≥0} (m : PersistencePartialMatching barsA barsB δ) :
    PersistencePartialMatching barsB barsA δ where
  pairs b a := m.pairs a b
  leftUnique := m.rightUnique
  rightUnique := m.leftUnique
  birthBounds h := (m.birthBounds h).symm
  deathBounds h := (m.deathBounds h).symm
  leftDiagonal := m.rightDiagonal
  rightDiagonal := m.leftDiagonal

/-- A partial matching selects distinct partners for any embedded family of long bars. -/
theorem PersistencePartialMatching.exists_injectiveChoice {A B I : Type*}
    {barsA : A → PersistenceBar} {barsB : B → PersistenceBar} {δ : ℝ≥0}
    (m : PersistencePartialMatching barsA barsB δ) (e : I ↪ A)
    (he : ∀ i, (barsA (e i)).IsLongAt δ) :
    ∃ f : I → B, Function.Injective f ∧ ∀ i, (barsA (e i)).CanMatchAt (barsB (f i)) δ := by
  classical
  have hex (i : I) : ∃ b, m.pairs (e i) b := by
    by_contra hn
    exact (he i).not_ge (m.leftDiagonal (e i) hn)
  choose f hf using hex
  refine ⟨f, fun i j hij => e.injective (m.leftUnique (hf i) (hij ▸ hf j)), ?_⟩
  intro i
  exact ⟨m.birthBounds (hf i), m.deathBounds (hf i)⟩

/-- The labels that must be paired by a matching at shift `δ`. -/
abbrev PersistenceLongLabels {A : Type*} (bars : A → PersistenceBar) (δ : ℝ≥0) :=
  {a : A // (bars a).IsLongAt δ}

private theorem exists_injective_choice_of_hall {I E : Type*} (adj : I → E → Prop)
    (hf : ∀ i, {e | adj i e}.Finite)
    (hh : ∀ s : Finset I, s.card ≤ {e | ∃ i ∈ s, adj i e}.ncard) :
    ∃ f : I → E, Function.Injective f ∧ ∀ i, adj i (f i) := by
  classical
  let opts (i : I) := (hf i).toFinset
  have hopt (i : I) (e : E) : e ∈ opts i ↔ adj i e := (hf i).mem_toFinset
  obtain ⟨f, hinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective opts).mp (by
    intro s
    have he : {e | ∃ i ∈ s, adj i e} = (s.biUnion opts : Set E) := by
      ext e
      simp [hopt]
    simpa only [he, Set.ncard_coe_finset] using hh s)
  exact ⟨f, hinj, fun i => (hopt i (f i)).mp (hfmem i)⟩

/-- Two injective choices on the required vertices extend to a single relation
covering them on both sides. -/
private theorem exists_bidirectional_matching {A B : Type*}
    (adj : A → B → Prop) (reqA : A → Prop) (reqB : B → Prop)
    (f : {a // reqA a} → B) (g : {b // reqB b} → A)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfm : ∀ a, adj a.val (f a)) (hgm : ∀ b, adj (g b) b.val) :
    ∃ rel : A → B → Prop,
      (∀ {a a' b}, rel a b → rel a' b → a = a') ∧
      (∀ {a b b'}, rel a b → rel a b' → b = b') ∧
      (∀ {a b}, rel a b → adj a b) ∧
      (∀ a, reqA a → ∃ b, rel a b) ∧
      (∀ b, reqB b → ∃ a, rel a b) := by
  classical
  let step : A → A → Prop := fun a a' =>
    ∃ (ha : reqA a) (b : {b // reqB b}), f ⟨a, ha⟩ = b.val ∧ g b = a'
  let reached (a : A) : Prop :=
    ∃ x : {a // reqA a}, x.val ∉ Set.range g ∧ Relation.ReflTransGen step x.val a
  have advance {a a' : A} (h : reached a) (hs : step a a') : reached a' := by
    obtain ⟨x, hx, hpath⟩ := h
    exact ⟨x, hx, hpath.tail hs⟩
  let rel (a : A) (b : B) : Prop :=
    (∃ ha : reqA a, reached a ∧ f ⟨a, ha⟩ = b) ∨
      (∃ hb : reqB b, ¬ reached a ∧ g ⟨b, hb⟩ = a)
  refine ⟨rel, ?_, ?_, ?_, ?_, ?_⟩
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
    · have hin : a ∈ Set.range g := by
        by_contra hnot
        exact hs ⟨⟨a, ha⟩, hnot, Relation.ReflTransGen.refl⟩
      obtain ⟨b, hb⟩ := hin
      exact ⟨b.val, Or.inr ⟨b.property, hs, hb⟩⟩
  · intro b hb
    by_cases hs : reached (g ⟨b, hb⟩)
    · obtain ⟨x, hx, hpath⟩ := hs
      rcases hpath.cases_tail with he | ⟨a, ha, hstep⟩
      · exact (hx ⟨⟨b, hb⟩, he⟩).elim
      · obtain ⟨hra, y, hy, hgy⟩ := hstep
        have hey : y = ⟨b, hb⟩ := hg hgy
        exact ⟨a, Or.inl ⟨hra, ⟨x, hx, ha⟩, hy.trans (congrArg Subtype.val hey)⟩⟩
    · exact ⟨g ⟨b, hb⟩, Or.inr ⟨hb, hs, rfl⟩⟩

private theorem hall_of_finite_injective_choices {I E : Type*} (adj : I → E → Prop)
    (hfinite : ∀ i, {e | adj i e}.Finite)
    (hc : ∀ s : Finset I, ∃ f : s → E, Function.Injective f ∧ ∀ i, adj i.val (f i)) :
    ∀ s : Finset I, s.card ≤ {e | ∃ i ∈ s, adj i e}.ncard := by
  classical
  intro s
  obtain ⟨f, hf, hmem⟩ := hc s
  let T : Set E := {e | ∃ i ∈ s, adj i e}
  have hT : T.Finite := by
    have hEq : T = ⋃ i ∈ (s : Set I), {e | adj i e} := by
      ext e
      simp [T]
    rw [hEq]
    exact s.finite_toSet.biUnion fun i _ => hfinite i
  let _ : Finite T := hT.to_subtype
  let g (i : s) : T := ⟨f i, i.val, i.property, hmem i⟩
  have h := Nat.card_le_card_of_injective g (fun x y h => hf (congrArg Subtype.val h))
  change s.card ≤ T.ncard
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, ← Nat.card_coe_set_eq] using h

/-- A label family is locally finite when only finitely many finite bars
of length at least a positive threshold lie in each bounded endpoint window,
and finitely many essential bars have birth in each bounded interval. -/
structure PersistenceFamilyLocallyFinite {A : Type*} (bars : A → PersistenceBar) : Prop where
  finiteWindow : ∀ (b d η : ℝ≥0), 0 < η →
    {a | (bars a).birth ≤ b ∧ (bars a).death ≤ (d : ℝ≥0∞) ∧
      ((bars a).birth + η : ℝ≥0) ≤ (bars a).death}.Finite
  finiteEssential : ∀ b : ℝ≥0, {a | (bars a).birth ≤ b ∧ (bars a).death = ⊤}.Finite

/-- A required bar has only finitely many matching candidates in a locally finite family. -/
theorem PersistenceFamilyLocallyFinite.finite_match_candidates {A : Type*}
    {bars : A → PersistenceBar} (h : PersistenceFamilyLocallyFinite bars)
    {bar : PersistenceBar} {δ : ℝ≥0} (hbar : bar.IsLongAt δ) :
    {a | bar.CanMatchAt (bars a) δ}.Finite := by
  by_cases htop : bar.death = ⊤
  · apply (h.finiteEssential (bar.birth + δ)).subset
    intro a ha
    change bar.CanMatchAt (bars a) δ at ha
    refine ⟨ha.1.2, ?_⟩
    exact (ENNReal.add_eq_top.mp (top_le_iff.mp (htop ▸ ha.2.1))).resolve_right
      ENNReal.coe_ne_top
  · let d := bar.death.toNNReal
    have hd : (d : ℝ≥0∞) = bar.death := ENNReal.coe_toNNReal htop
    have hlong : bar.birth + (δ + δ) < d := by
      apply ENNReal.coe_lt_coe.mp
      change ((bar.birth + (δ + δ) : ℝ≥0) : ℝ≥0∞) < bar.death at hbar
      simpa only [hd] using hbar
    let η := d - (bar.birth + (δ + δ))
    have hη : 0 < η := tsub_pos_of_lt hlong
    refine (h.finiteWindow (bar.birth + δ) (d + δ) η hη).subset ?_
    intro a ha
    change bar.CanMatchAt (bars a) δ at ha
    have hupper : (bars a).death ≤ ((d + δ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, hd]
      exact ha.2.2
    refine ⟨ha.1.2, hupper, ?_⟩
    have hfin : (bars a).death ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hupper
    have hda : (((bars a).death.toNNReal : ℝ≥0) : ℝ≥0∞) = (bars a).death :=
      ENNReal.coe_toNNReal hfin
    have hlower : d ≤ (bars a).death.toNNReal + δ := by
      apply ENNReal.coe_le_coe.mp
      simpa only [ENNReal.coe_add, hd, hda] using ha.2.1
    have hsum : (bars a).birth + η + δ ≤ d := calc
      _ ≤ bar.birth + δ + η + δ := add_le_add (add_le_add ha.1.2 le_rfl) le_rfl
      _ = η + (bar.birth + (δ + δ)) := by ac_rfl
      _ = d := tsub_add_cancel_of_le hlong.le
    rw [← hda, ENNReal.coe_le_coe]
    exact le_of_add_le_add_right (hsum.trans hlower)

private theorem finite_choice_of_finite_restriction {X Y : Type*}
    (barsX : X → PersistenceBar) (barsY : Y → PersistenceBar) {δ : ℝ≥0}
    (h : ∀ s : Finset X, ∃ (s' : Finset X) (t' : Finset Y),
      s ⊆ s' ∧ Nonempty (PersistencePartialMatching
        (fun a : s' => barsX a.val) (fun b : t' => barsY b.val) δ))
    (s : Finset (PersistenceLongLabels barsX δ)) :
    ∃ f : s → Y, Function.Injective f ∧
      ∀ a, (barsX a.val.val).CanMatchAt (barsY (f a)) δ := by
  classical
  obtain ⟨s', t', hs, ⟨m⟩⟩ := h (s.image Subtype.val)
  let e : s ↪ s' :=
    ⟨fun a => ⟨a.val.val, hs (Finset.mem_image_of_mem _ a.property)⟩,
      fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun a : s' => a.val) he))⟩
  obtain ⟨f, hf, hm⟩ := m.exists_injectiveChoice e fun a => a.val.property
  exact ⟨fun a => (f a).val, Subtype.val_injective.comp hf, hm⟩

variable {A B : Type*} (barsA : A → PersistenceBar) (barsB : B → PersistenceBar)
    (δ : ℝ≥0)

/-- Hall's conditions for the required labels on both sides give a bottleneck
matching at shift `δ` when each required label has finitely many candidates. -/
theorem nonempty_persistencePartialMatching_of_hall
    (hAfinite : ∀ a : PersistenceLongLabels barsA δ,
      {b | (barsA a.val).CanMatchAt (barsB b) δ}.Finite)
    (hBfinite : ∀ b : PersistenceLongLabels barsB δ,
      {a | (barsA a).CanMatchAt (barsB b.val) δ}.Finite)
    (hA : ∀ s : Finset (PersistenceLongLabels barsA δ),
      s.card ≤ {b | ∃ a ∈ s, (barsA a.val).CanMatchAt (barsB b) δ}.ncard)
    (hB : ∀ s : Finset (PersistenceLongLabels barsB δ),
      s.card ≤ {a | ∃ b ∈ s, (barsA a).CanMatchAt (barsB b.val) δ}.ncard) :
    Nonempty (PersistencePartialMatching barsA barsB δ) := by
  obtain ⟨f, hf, hfm⟩ :=
    exists_injective_choice_of_hall (fun (a : PersistenceLongLabels barsA δ) b =>
      (barsA a.val).CanMatchAt (barsB b) δ) hAfinite hA
  obtain ⟨g, hg, hgm⟩ :=
    exists_injective_choice_of_hall (fun (b : PersistenceLongLabels barsB δ) a =>
      (barsA a).CanMatchAt (barsB b.val) δ) hBfinite hB
  obtain ⟨rel, huA, huB, hadj, hcA, hcB⟩ :=
    exists_bidirectional_matching (fun a b => (barsA a).CanMatchAt (barsB b) δ)
      (fun a => (barsA a).IsLongAt δ) (fun b => (barsB b).IsLongAt δ) f g hf hg hfm hgm
  exact ⟨{
    pairs := rel
    leftUnique := huA
    rightUnique := huB
    birthBounds := fun h => (hadj h).1
    deathBounds := fun h => (hadj h).2
    leftDiagonal := fun a ha => le_of_not_gt fun h => ha (hcA a h)
    rightDiagonal := fun b hb => le_of_not_gt fun h => hb (hcB b h)
  }⟩

/-- For locally finite families, it suffices to find injective choices for
every finite set of required labels on each side separately. -/
theorem nonempty_persistencePartialMatching_of_finite_choices
    (hAfinite : PersistenceFamilyLocallyFinite barsA)
    (hBfinite : PersistenceFamilyLocallyFinite barsB)
    (hA : ∀ s : Finset (PersistenceLongLabels barsA δ), ∃ f : s → B,
      Function.Injective f ∧ ∀ a, (barsA a.val.val).CanMatchAt (barsB (f a)) δ)
    (hB : ∀ s : Finset (PersistenceLongLabels barsB δ), ∃ g : s → A,
      Function.Injective g ∧ ∀ b, (barsA (g b)).CanMatchAt (barsB b.val.val) δ) :
    Nonempty (PersistencePartialMatching barsA barsB δ) := by
  let adjA (a : PersistenceLongLabels barsA δ) (b : B) :=
    (barsA a.val).CanMatchAt (barsB b) δ
  let adjB (b : PersistenceLongLabels barsB δ) (a : A) :=
    (barsA a).CanMatchAt (barsB b.val) δ
  have hA' (a : PersistenceLongLabels barsA δ) : {b | adjA a b}.Finite :=
    hBfinite.finite_match_candidates a.property
  have hB' (b : PersistenceLongLabels barsB δ) : {a | adjB b a}.Finite :=
    (hAfinite.finite_match_candidates b.property).subset fun _ hab => hab.symm
  exact nonempty_persistencePartialMatching_of_hall barsA barsB δ hA' hB'
    (hall_of_finite_injective_choices adjA hA' hA)
    (hall_of_finite_injective_choices adjB hB' hB)

/-- A matching on an arbitrarily large common finite restriction gives a
matching of the two locally finite bar families. -/
theorem nonempty_persistencePartialMatching_of_finite_restrictions
    (hAfinite : PersistenceFamilyLocallyFinite barsA)
    (hBfinite : PersistenceFamilyLocallyFinite barsB)
    (h : ∀ (s : Finset A) (t : Finset B), ∃ (s' : Finset A) (t' : Finset B),
      s ⊆ s' ∧ t ⊆ t' ∧ Nonempty (PersistencePartialMatching
        (fun a : s' => barsA a.val) (fun b : t' => barsB b.val) δ)) :
    Nonempty (PersistencePartialMatching barsA barsB δ) := by
  refine nonempty_persistencePartialMatching_of_finite_choices barsA barsB δ hAfinite hBfinite
    (finite_choice_of_finite_restriction barsA barsB ?_) ?_
  · intro s
    obtain ⟨s', t', hs, _, hm⟩ := h s ∅
    exact ⟨s', t', hs, hm⟩
  · intro s
    obtain ⟨f, hf, hm⟩ := finite_choice_of_finite_restriction barsB barsA (fun t => by
      obtain ⟨s', t', _, ht, ⟨m⟩⟩ := h ∅ t
      exact ⟨t', s', ht, ⟨m.symm⟩⟩) s
    exact ⟨f, hf, fun b => (hm b).symm⟩

end MetricReconstruction
