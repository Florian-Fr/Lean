module

public import TopComb.KneserProducts.Initial
public import TopComb.Kneser.TransversalPrime

@[expose] public section

/-!
# Scores of partially labelled blocks

A label is available if the entries bearing that label contain a member of
the factor family. Until every label is available, count the alternating
length capped at the alternation number, plus the number of available labels,
and cap the result at the size of the block.
-/

noncomputable section

namespace TopComb.KneserProducts

open Finset TransversalKneser

variable {G X : Type} [Fintype G] [Fintype X] [LinearOrder X]
variable {A B : G → Finset X} {F : Set (Finset X)}

/-- Labels whose parts contain a member of `F`. -/
def available (F : Set (Finset X)) (A : G → Finset X) : Finset G := by
  classical
  exact univ.filter fun g => ∃ s ∈ F, s ⊆ A g

lemma mem_available {g : G} : g ∈ available F A ↔ ∃ s ∈ F, s ⊆ A g := by
  classical
  simp [available]

lemma available_mono (sub : A ≤ B) : available F A ⊆ available F B := by
  intro g hg
  obtain ⟨s, hs, m⟩ := mem_available.mp hg
  exact mem_available.mpr ⟨s, hs, m.trans (sub g)⟩

omit [Fintype G] [Fintype X] in
lemma reindex_alt {H : Type} (e : H ≃ G) (a : IsAlternatingTuple A) :
    IsAlternatingTuple (A ∘ e) := by
  refine ⟨fun i j h => a.1 _ _ (e.injective.ne h), ?_⟩
  intro i x hx y hy lt
  obtain ⟨j, ne, z, m, l, u⟩ := a.2 (e i) x hx y hy lt
  refine ⟨e.symm j, fun he => ne ?_, z, by simpa, l, u⟩
  rw [← he, Equiv.apply_symm_apply]

lemma longest_reindex (e : G ≃ G) (A : G → Finset X) : longest (A ∘ e) = longest A := by
  have le (f : G ≃ G) (B : G → Finset X) : longest (B ∘ f) ≤ longest B := by
    apply longest_le
    intro T sub h
    have s : T ∘ f.symm ≤ B := fun i => by simpa using sub (f.symm i)
    exact (f.symm.sum_comp (fun i => (T i).card)).symm.trans_le (le_longest s (reindex_alt _ h))
  exact le_antisymm (le e A) (by simpa [Function.comp_def] using le e.symm (A ∘ e))

lemma longest_empty [Nonempty G] (empty : available F A = ∅) :
    longest A ≤ orderAlternation (Fintype.card G) 0 F := by
  let e := (Fintype.equivFin G).symm
  apply longest_le
  intro T sub h
  rw [size, ← e.sum_comp (fun g => (T g).card)]
  apply sum_card_le_orderAlternation (reindex_alt e h)
  apply (familyColorable_zero_iff_avoids Fintype.card_pos).mpr
  intro i s hs m
  have : e i ∈ available F A := mem_available.mpr ⟨s, hs, m.trans (sub (e i))⟩
  simp [empty] at this

open scoped Classical in
/-- The contribution of a block to the low levels. -/
def score (F : Set (Finset X)) (A : G → Finset X) :=
  if available F A = univ then size A else min (size A)
    (min (longest A) (orderAlternation (Fintype.card G) 0 F) + (available F A).card)

lemma score_le_size (F : Set (Finset X)) (A : G → Finset X) : score F A ≤ size A := by
  unfold score
  split <;> omega

lemma score_le (proper : available F A ≠ univ) : score F A ≤
    orderAlternation (Fintype.card G) 0 F + (Fintype.card G - 1) := by
  have := card_lt_card ((subset_univ _).ssubset_of_ne proper)
  rw [card_univ] at this
  rw [score, ite_eq_right proper]
  omega

lemma score_empty [Nonempty G] (empty : available F A = ∅) : score F A = longest A := by
  have ne : available F A ≠ univ := by rw [empty]; exact univ_nonempty.ne_empty.symm
  rw [score, ite_eq_right ne, min_eq_left (longest_empty empty), empty, card_empty, add_zero,
    min_eq_right (longest_le_size A)]

lemma score_pos [Nonempty G] (F : Set (Finset X)) (ha : 0 < size A) : 0 < score F A := by
  by_cases e : available F A = ∅
  · rw [score_empty e]
    exact longest_pos ha
  have := card_pos.mpr (nonempty_of_ne_empty e)
  unfold score
  split <;> omega

lemma score_mono (F : Set (Finset X)) (h : A ≤ B) : score F A ≤ score F B := by
  have h₁ := size_mono h
  have h₂ := longest_mono h
  have h₃ := card_le_card (available_mono (F := F) h)
  by_cases e : available F B = univ
  · conv_rhs => unfold score
    rw [ite_eq_left e]
    exact (score_le_size _ _).trans h₁
  have n : available F A ≠ univ := fun eq => e (eq_univ_of_forall fun i =>
    available_mono h (eq.symm ▸ mem_univ i))
  rw [score, score, ite_eq_right n, ite_eq_right e]
  omega

lemma available_eq (h : A ≤ B) (eq : score F A = score F B) :
    available F A = available F B := by
  by_contra ne
  have ne' : A ≠ B := fun e => ne (congrArg _ e)
  have h₁ := size_strict h ne'
  have h₂ := longest_mono h
  have h₃ := card_lt_card ((available_mono (F := F) h).ssubset_of_ne ne)
  have n : available F A ≠ univ := fun e => ne (e.trans
    (eq_univ_of_forall fun i => available_mono h (e.symm ▸ mem_univ i)).symm)
  rw [score, score, ite_eq_right n] at eq
  split at eq <;> omega

/-- Cyclic group of order `p` in multiplicative notation. -/
abbrev C (p : ℕ) := Multiplicative (ZMod p)

variable {p : ℕ} [Fact p.Prime] {Y Z : C p → Finset X}

/-- The average of the available labels when they form a proper nonempty set,
otherwise the initial label. -/
def sign (F : Set (Finset X)) (Y : C p → Finset X) (hs : 0 < score F Y) : C p := by
  classical
  exact if available F Y = ∅ ∨ available F Y = univ then
    (begins_exists (hs.trans_le (score_le_size _ _))).choose else average (available F Y)

lemma sign_eq (h : Y ≤ Z) (n : Separate Z) (eq : score F Y = score F Z)
    (hy : 0 < score F Y) (hz : 0 < score F Z) : sign F Y hy = sign F Z hz := by
  have e := available_eq h eq
  unfold sign
  simp only [e]
  split
  · next he =>
      apply Begins.stable (begins_exists (hy.trans_le (score_le_size _ _))).choose_spec
        (begins_exists (hz.trans_le (score_le_size _ _))).choose_spec h n
      rcases he with emp | all
      · rwa [score_empty (e.trans emp), score_empty emp] at eq
      rw [score, score, ite_eq_left (e.trans all), ite_eq_left all] at eq
      have ez : Y = Z := by_contra fun ne => (size_strict h ne).ne eq
      rw [ez]
  · rfl

lemma available_move (F : Set (Finset X)) {g : C p} (m : ∀ h, Z (g * h) = Y h) :
    available F Z = (available F Y).map ⟨(g * ·), mul_right_injective g⟩ := by
  ext h
  obtain ⟨h, rfl⟩ := (Equiv.mulLeft g).surjective h
  change g * h ∈ _ ↔ g * h ∈ _
  rw [mem_map]
  simp [mem_available, m]

lemma full_move (F : Set (Finset X)) {g : C p} (m : ∀ h, Z (g * h) = Y h) :
    available F Z = univ ↔ available F Y = univ := by
  rw [eq_univ_iff_forall, eq_univ_iff_forall, ← (Equiv.mulLeft g).forall_congr_right]
  simp [mem_available, m]

lemma score_move (F : Set (Finset X)) {g : C p} (m : ∀ h, Z (g * h) = Y h) :
    score F Z = score F Y := by
  have e : Z ∘ Equiv.mulLeft g = Y := funext m
  have l : longest Z = longest Y := (longest_reindex (Equiv.mulLeft g) Z).symm.trans
    (congrArg longest e)
  have s : size Z = size Y := (Equiv.sum_comp (Equiv.mulLeft g) (fun i => (Z i).card)).symm.trans
    (congrArg size e)
  have a := available_move F m
  simp only [score, full_move F m, l, s]
  rw [a, card_map]
  split <;> simp_all only

lemma sign_move {g : C p} (m : ∀ h, Z (g * h) = Y h) (n : Separate Z)
    (hy : 0 < score F Y) (hz : 0 < score F Z) :
    sign F Z hz = g * sign F Y hy := by
  have emp : available F Z = ∅ ↔ available F Y = ∅ := by rw [available_move F m]; simp
  unfold sign
  simp only [emp, full_move F m]
  split
  · apply Begins.unique (begins_exists (hz.trans_le (score_le_size _ _))).choose_spec _ n
    obtain ⟨x, mx, hm⟩ := (begins_exists (hy.trans_le (score_le_size _ _))).choose_spec
    refine ⟨x, by rwa [m], ?_⟩
    intro h y my
    obtain ⟨k, rfl⟩ := (Equiv.mulLeft g).surjective h
    exact hm k y (by simpa [m] using my)
  · next e =>
    rw [available_move F m]
    exact average_map_smul (nonempty_of_ne_empty (not_or.mp e).1) (not_or.mp e).2 _

end TopComb.KneserProducts
