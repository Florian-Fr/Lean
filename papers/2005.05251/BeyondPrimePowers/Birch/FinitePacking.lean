module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Disjoint packings and binary edge labels
-/

namespace BeyondPrimePowers.Birch

open Finset

variable {V : Type*} [DecidableEq V]

/-- A family of disjoint sets, each of cardinality `r` and satisfying `good`. -/
def IsPacking (r : ℕ) (good : Finset V → Prop) (P : Finset (Finset V)) : Prop :=
  (∀ e ∈ P, e.card = r ∧ good e) ∧ (P : Set (Finset V)).PairwiseDisjoint id

/-- The vertices covered by a packing. -/
def covered (P : Finset (Finset V)) : Finset V := P.biUnion id

@[simp]
theorem mem_covered {P : Finset (Finset V)} {v : V} :
    v ∈ covered P ↔ ∃ e ∈ P, v ∈ e := by simp [covered]

omit [DecidableEq V] in
theorem IsPacking.mono {r : ℕ} {good : Finset V → Prop} {P Q : Finset (Finset V)}
    (hP : IsPacking r good P) (hQ : Q ⊆ P) : IsPacking r good Q :=
  ⟨fun e he => hP.1 e (hQ he), fun _ ha _ hb hne => hP.2 (hQ ha) (hQ hb) hne⟩

omit [DecidableEq V] in
theorem IsPacking.disjoint {r : ℕ} {good : Finset V → Prop} {P : Finset (Finset V)}
    (hP : IsPacking r good P) {a b : Finset V} (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) :
    Disjoint a b := hP.2 ha hb hne

omit [DecidableEq V] in
theorem IsPacking.eq_of_mem_both {r : ℕ} {good : Finset V → Prop} {P : Finset (Finset V)}
    (hP : IsPacking r good P) {a b : Finset V} (ha : a ∈ P) (hb : b ∈ P)
    {v : V} (hva : v ∈ a) (hvb : v ∈ b) : a = b := by
  by_contra hne
  exact Finset.disjoint_left.mp (hP.disjoint ha hb hne) hva hvb

@[simp]
theorem covered_insert (P : Finset (Finset V)) (e : Finset V) :
    covered (insert e P) = e ∪ covered P := by simp [covered]

theorem IsPacking.insert_of_disjoint {r : ℕ} {good : Finset V → Prop} {P : Finset (Finset V)}
    (hP : IsPacking r good P) {e : Finset V} (he : e.card = r) (hg : good e)
    (hd : Disjoint e (covered P)) : IsPacking r good (insert e P) := by
  refine ⟨?_, ?_⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact ⟨he, hg⟩
    · exact hP.1 f hf
  · intro a ha b hb hne
    change a ∈ insert e P at ha
    change b ∈ insert e P at hb
    change Disjoint a b
    rcases mem_insert.mp ha with haeq | haP
    · subst a
      rcases mem_insert.mp hb with hbeq | hbP
      · exact (hne hbeq.symm).elim
      · exact hd.mono_right (fun _ hv => mem_covered.mpr ⟨b, hbP, hv⟩)
    · rcases mem_insert.mp hb with hbeq | hbP
      · subst b
        exact (hd.mono_right
          (show a ⊆ covered P from fun _ hv => mem_covered.mpr ⟨a, haP, hv⟩)).symm
      · exact hP.disjoint haP hbP hne

theorem IsPacking.card_covered {r : ℕ} {good : Finset V → Prop} {P : Finset (Finset V)}
    (hP : IsPacking r good P) : (covered P).card = P.card * r := by
  classical
  unfold covered
  rw [card_biUnion hP.2]
  change (∑ x ∈ P, x.card) = _
  rw [sum_congr rfl (fun x hx => (hP.1 x hx).1), sum_const, smul_eq_mul]

theorem covered_mono {P Q : Finset (Finset V)} (h : P ⊆ Q) : covered P ⊆ covered Q := by
  intro _ hv
  obtain ⟨e, he, hv⟩ := mem_covered.mp hv
  exact mem_covered.mpr ⟨e, h he, hv⟩

@[simp]
theorem covered_union (P Q : Finset (Finset V)) :
    covered (P ∪ Q) = covered P ∪ covered Q := by
  ext v
  simp only [mem_covered, mem_union]
  constructor
  · rintro ⟨e, hP | hQ, he⟩
    · exact Or.inl ⟨e, hP, he⟩
    · exact Or.inr ⟨e, hQ, he⟩
  · rintro (⟨e, hP, he⟩ | ⟨e, hQ, he⟩)
    · exact ⟨e, Or.inl hP, he⟩
    · exact ⟨e, Or.inr hQ, he⟩

theorem IsPacking.union_of_disjoint {r : ℕ} {good : Finset V → Prop} {P Q : Finset (Finset V)}
    (hP : IsPacking r good P) (hQ : IsPacking r good Q)
    (hd : Disjoint (covered P) (covered Q)) : IsPacking r good (P ∪ Q) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with h | h
    · exact hP.1 e h
    · exact hQ.1 e h
  · intro a ha b hb hne
    change a ∈ P ∪ Q at ha
    change b ∈ P ∪ Q at hb
    rcases mem_union.mp ha with haP | haQ <;> rcases mem_union.mp hb with hbP | hbQ
    · exact hP.disjoint haP hbP hne
    · exact hd.mono (fun _ h => mem_covered.mpr ⟨a, haP, h⟩)
        (fun _ h => mem_covered.mpr ⟨b, hbQ, h⟩)
    · exact hd.symm.mono (fun _ h => mem_covered.mpr ⟨a, haQ, h⟩)
        (fun _ h => mem_covered.mpr ⟨b, hbP, h⟩)
    · exact hQ.disjoint haQ hbQ hne

theorem IsPacking.covered_disjoint {r : ℕ} {good : Finset V → Prop} {P Q R : Finset (Finset V)}
    (hP : IsPacking r good P) (hQ : Q ⊆ P) (hR : R ⊆ P) (hd : Disjoint Q R) :
    Disjoint (covered Q) (covered R) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  obtain ⟨e, he, hv⟩ := mem_covered.mp hv
  obtain ⟨f, hf, hw⟩ := mem_covered.mp hw
  have h := hP.eq_of_mem_both (hQ he) (hR hf) hv hw
  exact Finset.disjoint_left.mp hd he (h ▸ hf)

theorem packing_disjoint_of_covered_disjoint {P Q : Finset (Finset V)}
    (hn : ∀ e ∈ P, e.Nonempty) (hd : Disjoint (covered P) (covered Q)) : Disjoint P Q := by
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨v, hv⟩ := hn e he
  exact Finset.disjoint_left.mp hd (mem_covered.mpr ⟨e, he, hv⟩) (mem_covered.mpr ⟨e, hf, hv⟩)

omit [DecidableEq V] in
theorem isPacking_singleton {r : ℕ} {good : Finset V → Prop} {e : Finset V}
    (he : e.card = r) (hg : good e) : IsPacking r good {e} := by
  refine ⟨fun f hf => ?_, ?_⟩
  · rw [mem_singleton.mp hf]
    exact ⟨he, hg⟩
  · intro a ha b hb hne
    exact (hne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim

/-- Maximal cardinality rules out a larger packing confined to the vacated and unused vertices. -/
theorem IsPacking.card_le_of_replacement {r : ℕ} {good : Finset V → Prop}
    {P R Q : Finset (Finset V)} (hP : IsPacking r good P) (hR : R ⊆ P)
    (hQ : IsPacking r good Q) (hr : 0 < r)
    (hmax : ∀ L, IsPacking r good L → L.card ≤ P.card)
    (hdisj : Disjoint (covered (P \ R)) (covered Q)) : Q.card ≤ R.card := by
  have hOld := hP.mono (show P \ R ⊆ P from sdiff_subset)
  have hb := hmax ((P \ R) ∪ Q) (hOld.union_of_disjoint hQ hdisj)
  have hD : Disjoint (P \ R) Q := packing_disjoint_of_covered_disjoint
    (fun e he => card_pos.mp (by rw [(hOld.1 e he).1]; exact hr)) hdisj
  rw [card_union_of_disjoint hD, card_sdiff_of_subset hR] at hb
  have := card_le_card hR
  omega

/-- A symmetric mod-two edge labeling with zero diagonal. -/
structure EdgeLabel (V : Type*) where
  label : V → V → ZMod 2
  symm : ∀ i j, label i j = label j i
  diag : ∀ i, label i i = 0

variable (g : EdgeLabel V)

def EdgeLabel.Adj (i j : V) : Prop := g.label i j = 1

omit [DecidableEq V] in
theorem EdgeLabel.adj_symm {i j : V} : g.Adj i j ↔ g.Adj j i := by
  unfold EdgeLabel.Adj
  rw [g.symm i j]

omit [DecidableEq V] in
@[simp]
theorem EdgeLabel.not_adj_diag (i : V) : ¬g.Adj i i := by
  simp [EdgeLabel.Adj, g.diag]

/-- The parity of a triple is the sum of its three edge labels. -/
def EdgeLabel.triple (i j k : V) : ZMod 2 := g.label i j + g.label j k + g.label k i

/-- A two-element set whose edge has label one. -/
def EdgeLabel.IsEdge (e : Finset V) : Prop := ∃ i j, e = {i, j} ∧ g.Adj i j

/-- A triple with odd edge sum. -/
def EdgeLabel.IsOddTriple (T : Finset V) : Prop :=
  ∃ i j k, T = {i, j, k} ∧ g.triple i j k = 1

theorem bit_add_self (x : ZMod 2) : x + x = 0 := by
  calc
    x + x = x + -x := congrArg (x + ·) (ZMod.neg_eq_self_mod_two (a := x)).symm
    _ = 0 := add_neg_cancel x

/-- Switching changes labels between vertices with different switching bits. -/
def EdgeLabel.switch (s : V → ZMod 2) : EdgeLabel V where
  label i j := g.label i j + s i + s j
  symm i j := by rw [g.symm i j]; ac_rfl
  diag i := by rw [g.diag, zero_add, bit_add_self]

omit [DecidableEq V] in
theorem EdgeLabel.switch_triple (s : V → ZMod 2) (i j k : V) :
    (g.switch s).triple i j k = g.triple i j k := by
  change (g.label i j + s i + s j) + (g.label j k + s j + s k) +
    (g.label k i + s k + s i) = _
  calc
    _ = g.triple i j k + ((s i + s i) + (s j + s j) + (s k + s k)) := by
      unfold EdgeLabel.triple
      ac_rfl
    _ = _ := by simp [bit_add_self]

theorem EdgeLabel.switch_isOddTriple (s : V → ZMod 2) (T : Finset V) :
    (g.switch s).IsOddTriple T ↔ g.IsOddTriple T := by
  simp only [EdgeLabel.IsOddTriple, g.switch_triple]

def EdgeLabel.NoLinkFiveCycle : Prop :=
  ∀ (u : V) (v : Fin 5 → V), (∀ r, g.triple u (v r) (v (r + 1)) = 1) →
    (∀ r, g.triple u (v r) (v (r + 2)) = 0) → False

omit [DecidableEq V] in
theorem EdgeLabel.switch_noLinkFiveCycle (s : V → ZMod 2) :
    (g.switch s).NoLinkFiveCycle ↔ g.NoLinkFiveCycle := by
  simp only [EdgeLabel.NoLinkFiveCycle, g.switch_triple]

omit [DecidableEq V] in
theorem bit_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x

omit [DecidableEq V] in
theorem bit_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 :=
  (bit_eq_zero_or_one x).resolve_right h

omit [DecidableEq V] in
theorem bit_one_add_eq_zero_iff {x : ZMod 2} : 1 + x = 0 ↔ x = 1 := by
  exact (show ∀ x : ZMod 2, 1 + x = 0 ↔ x = 1 by decide) x

omit [DecidableEq V] in
theorem EdgeLabel.triple_diag₁ (i k : V) : g.triple i i k = 0 := by
  rw [EdgeLabel.triple, g.diag, zero_add, ← g.symm i k, bit_add_self]

omit [DecidableEq V] in
theorem EdgeLabel.triple_rotate (i j k : V) : g.triple j k i = g.triple i j k := by
  unfold EdgeLabel.triple
  ac_rfl

omit [DecidableEq V] in
theorem EdgeLabel.triple_eq_zero_of_eq {i j k : V} (h : i = j ∨ j = k ∨ i = k) :
    g.triple i j k = 0 := by
  rcases h with rfl | rfl | rfl
  · exact g.triple_diag₁ _ _
  · rw [← g.triple_rotate i j j, g.triple_diag₁]
  · rw [g.triple_rotate i i j, g.triple_diag₁]

omit [DecidableEq V] in
theorem EdgeLabel.triple_swap (i j k : V) : g.triple j i k = g.triple i j k := by
  unfold EdgeLabel.triple
  rw [g.symm j i, g.symm i k, g.symm k j]
  ac_rfl

theorem card_triple_of_distinct {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ({i, j, k} : Finset V).card = 3 := by
  rw [card_insert_of_notMem (by simp [hij, hki.symm]),
    card_insert_of_notMem (by simp [hjk]), card_singleton]

theorem EdgeLabel.card_of_oddTriple {T : Finset V} (h : g.IsOddTriple T) : T.card = 3 := by
  obtain ⟨i, j, k, rfl, ho⟩ := h
  have hd : ¬(i = j ∨ j = k ∨ i = k) := fun h => zero_ne_one ((g.triple_eq_zero_of_eq h).symm.trans ho)
  exact card_triple_of_distinct (fun h => hd (Or.inl h)) (fun h => hd (Or.inr (Or.inl h)))
    (fun h => hd (Or.inr (Or.inr h.symm)))

theorem EdgeLabel.card_of_edge {e : Finset V} (h : g.IsEdge e) : e.card = 2 := by
  obtain ⟨i, j, rfl, he⟩ := h
  have hne : i ≠ j := fun h => g.not_adj_diag j (h ▸ he)
  rw [card_insert_of_notMem (by simp [hne]), card_singleton]

theorem EdgeLabel.isEdge_pair_iff {i j : V} : g.IsEdge {i, j} ↔ g.Adj i j := by
  refine ⟨?_, fun h => ⟨i, j, rfl, h⟩⟩
  rintro ⟨a, b, he, hab⟩
  have hne : a ≠ b := fun h => g.not_adj_diag b (h ▸ hab)
  have ha : a ∈ ({i, j} : Finset V) := he.symm ▸ (by simp : a ∈ ({a, b} : Finset V))
  have hb : b ∈ ({i, j} : Finset V) := he.symm ▸ (by simp : b ∈ ({a, b} : Finset V))
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hne rfl).elim
  · exact hab
  · exact (g.adj_symm).mp hab
  · exact (hne rfl).elim


end BeyondPrimePowers.Birch
