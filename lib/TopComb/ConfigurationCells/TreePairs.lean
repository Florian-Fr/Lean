module

public import TopComb.ConfigurationCells.MultisetLetters

@[expose] public section

/-!
# Pairs of trees

Let `X` be a set of trees with a boundary `bd` and divisions `sp`. A `TreePairing` consists of
critical trees `ι s`, where `s` is a letter of a letter system, and of pairs `(w, u)` of the other
trees such that the multiplicity of `w` in the boundary of `u` is odd. The boundary of a critical
tree is zero modulo `2`, its divisions with odd multiplicity are the divisions of the letter, and
the pairs are ordered by a function `key`.

`TreePairing.word` constructs a `TreePairing` for the words of elements of `X`:

* the critical words are the weakly decreasing words of letters with one part;
* if a word has letters that are not critical, the first of them is replaced by its partner
  (`LetterPair`);
* the other words belong to the pairs of `LetterSystem.MergePair`.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Classical in
/-- The multiplicity of `w` in the boundary of `u` is odd. -/
def Incident {X : Type} (bd : X → List X) (w u : X) : Prop := Odd ((bd u).count w)

open Classical in
/-- The multiplicity of `(a, b)` in the divisions of `x` is odd. -/
def Divides {X : Type} (sp : X → List (X × X)) (x a b : X) : Prop := Odd ((sp x).count (a, b))

theorem incident_iff {X : Type} [BEq X] [LawfulBEq X] {bd : X → List X} {w u : X} :
    Incident bd w u ↔ Odd ((bd u).count w) := by
  unfold Incident
  convert Iff.rfl

theorem divides_iff {X : Type} [BEq (X × X)] [LawfulBEq (X × X)] {sp : X → List (X × X)}
    {x a b : X} : Divides sp x a b ↔ Odd ((sp x).count (a, b)) := by
  unfold Divides
  convert Iff.rfl

/-- The critical trees and the pairs of trees. -/
structure TreePairing {X S Z : Type} [LinearOrder Z] (bd : X → List X) (sp : X → List (X × X))
    (Full : X → Prop) (L : LetterSystem S Z) where
  /-- The critical trees. -/
  ι : S → X
  /-- The pairs. -/
  Pair : X → X → Prop
  /-- The values of the function that orders the pairs. -/
  κ : Type
  /-- The order of the values. -/
  order : LinearOrder κ
  /-- The function that orders the pairs. -/
  key : X → κ
  ι_injective : Function.Injective ι
  full_ι : ∀ s, Full (ι s)
  not_incident_ι : ∀ s w, ¬ Incident bd w (ι s)
  exists_div : ∀ s a b, Divides sp (ι s) a b → ∃ a' b', a = ι a' ∧ b = ι b' ∧ L.div s a' b'
  divides : ∀ s a b, L.div s a b → Divides sp (ι s) (ι a) (ι b)
  full_iff : ∀ w u, Pair w u → (Full w ↔ Full u)
  left_unique : ∀ w w' u, Pair w u → Pair w' u → w = w'
  right_unique : ∀ w u u', Pair w u → Pair w u' → u = u'
  not_pair : ∀ w u u', Pair w u → ¬ Pair u u'
  not_pair_ι : ∀ s w, ¬ Pair (ι s) w ∧ ¬ Pair w (ι s)
  total : ∀ x, Full x → (∃ s, ι s = x) ∨ (∃ u, Pair x u) ∨ ∃ w, Pair w x
  incident : ∀ w u, Pair w u → Incident bd w u
  key_eq : ∀ w u, Pair w u → key w = key u
  key_lt : ∀ w w' u u', Full u → Pair w' u → Pair w u' → Incident bd w u → w ≠ w' →
    key w < key u
  key_ι_lt : ∀ s w u, Pair w u → key (ι s) < key u

theorem toLex_lt {α β : Type} [LinearOrder α] [LinearOrder β] {a a' : α} {b b' : β}
    (h : a < a' ∨ a = a' ∧ b < b') : toLex (a, b) < toLex (a', b') := Prod.Lex.toLex_lt_toLex.mpr h

/-! ### The boundary of a word -/

section Words

variable {X : Type} {bd : X → List X} {sp : X → List (X × X)}

theorem Incident.mem {w u : X} (h : Incident bd w u) : w ∈ bd u := by
  classical exact List.count_pos_iff.mp h.pos

theorem Divides.mem {x a b : X} (h : Divides sp x a b) : (a, b) ∈ sp x := by
  classical exact List.count_pos_iff.mp h.pos

theorem not_incident_nil (w : List X) : ¬ Incident (wordBoundary bd sp) w [] :=
  fun h ↦ List.not_mem_nil h.mem

theorem incident_cons {x : X} {t w : List X} (h : Incident (wordBoundary bd sp) w (x :: t)) :
    (∃ y, w = y :: t ∧ Incident bd y x) ∨ (∃ a b, w = a :: b :: t ∧ Divides sp x a b) ∨
      ∃ v, w = x :: v ∧ Incident (wordBoundary bd sp) v t := by
  classical
  rw [incident_iff, wordBoundary] at h
  rw [List.count_append, List.count_append] at h
  have key {Y : Type} [BEq Y] [LawfulBEq Y] (l : List Y) (f : Y → List X)
      (hf : Function.Injective f)
      (h : Odd ((l.map f).count w)) : ∃ y, w = f y ∧ Odd (l.count y) := by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp h.pos)
    exact ⟨y, rfl, by rwa [List.count_map_of_injective _ _ hf] at h⟩
  rw [Nat.odd_add, Nat.odd_add] at h
  by_cases h₃ : Odd (((wordBoundary bd sp t).map (x :: ·)).count w)
  · obtain ⟨v, hv, h⟩ := key _ _ (fun _ _ h ↦ (List.cons_eq_cons.mp h).2) h₃
    exact .inr (.inr ⟨v, hv, incident_iff.mpr h⟩)
  · have h := h.mpr (Nat.not_odd_iff_even.mp h₃)
    by_cases h₂ : Odd (((sp x).map fun p ↦ p.1 :: p.2 :: t).count w)
    · obtain ⟨p, hp, h⟩ := key _ _ (fun p q h ↦ by simpa [Prod.ext_iff] using h) h₂
      exact .inr (.inl ⟨p.1, p.2, hp, divides_iff.mpr h⟩)
    · obtain ⟨y, hy, h⟩ := key _ _ (fun _ _ h ↦ (List.cons_eq_cons.mp h).1)
        (h.mpr (Nat.not_odd_iff_even.mp h₂))
      exact .inl ⟨y, hy, incident_iff.mpr h⟩

variable (hb : ∀ x, x ∉ bd x) (hs : ∀ x, ∀ p ∈ sp x, p.1 ≠ x)

open Classical in
include hb hs in
theorem count_wordBoundary_cons (x : X) (t : List X) :
    (∀ y ∈ bd x, (wordBoundary bd sp (x :: t)).count (y :: t) = (bd x).count y) ∧
      (∀ p ∈ sp x, (wordBoundary bd sp (x :: t)).count (p.1 :: p.2 :: t) = (sp x).count p) ∧
      ∀ v, (wordBoundary bd sp (x :: t)).count (x :: v) = (wordBoundary bd sp t).count v := by
  have h₁ (y) : ((bd x).map (· :: t)).count (y :: t) = (bd x).count y :=
    List.count_map_of_injective _ (· :: t) (fun _ _ h ↦ (List.cons_eq_cons.mp h).1) y
  have h₂ (p) : ((sp x).map fun p ↦ p.1 :: p.2 :: t).count (p.1 :: p.2 :: t) = (sp x).count p :=
    List.count_map_of_injective _ (fun p : X × X ↦ p.1 :: p.2 :: t)
      (fun p q h ↦ by simpa [Prod.ext_iff] using h) p
  have h₃ (v) : ((wordBoundary bd sp t).map (x :: ·)).count (x :: v) =
      (wordBoundary bd sp t).count v :=
    List.count_map_of_injective _ (x :: ·) (fun _ _ h ↦ (List.cons_eq_cons.mp h).2) v
  have z₁ (w) (h : ∀ y ∈ bd x, y :: t ≠ w) : ((bd x).map (· :: t)).count w = 0 :=
    List.count_eq_zero.mpr fun h' ↦ by
      obtain ⟨y, hy, he⟩ := List.mem_map.mp h'
      exact h y hy he
  have z₂ (w) (h : ∀ p ∈ sp x, p.1 :: p.2 :: t ≠ w) :
      ((sp x).map fun p ↦ p.1 :: p.2 :: t).count w = 0 :=
    List.count_eq_zero.mpr fun h' ↦ by
      obtain ⟨y, hy, he⟩ := List.mem_map.mp h'
      exact h y hy he
  have z₃ (y : X) (hy : y ≠ x) (v) : ((wordBoundary bd sp t).map (x :: ·)).count (y :: v) = 0 :=
    List.count_eq_zero.mpr fun h ↦ by
      obtain ⟨_, -, he⟩ := List.mem_map.mp h
      exact hy (List.cons_eq_cons.mp he).1.symm
  refine ⟨fun y hy ↦ ?_, fun p hp ↦ ?_, fun v ↦ ?_⟩ <;>
    rw [wordBoundary, List.count_append, List.count_append]
  · rw [h₁, z₂ _ fun p _ h ↦ by simpa using congrArg List.length h, z₃ y fun h ↦ hb x (h ▸ hy),
      add_zero, add_zero]
  · rw [h₂, z₁ _ fun y _ h ↦ by simpa using congrArg List.length h, z₃ p.1 (hs x p hp),
      zero_add, add_zero]
  · rw [h₃, z₁ _ fun y hy h ↦ hb x (by rwa [(List.cons_eq_cons.mp h).1] at hy),
      z₂ _ fun p hp h ↦ hs x p hp (List.cons_eq_cons.mp h).1, zero_add, zero_add]

include hb hs in
theorem incident_word {x y : X} (h : Incident bd y x) (t : List X) :
    Incident (wordBoundary bd sp) (y :: t) (x :: t) := by
  classical
  rw [incident_iff, (count_wordBoundary_cons hb hs x t).1 y h.mem]
  exact incident_iff.mp h

include hb hs in
theorem Divides.incident {x a b : X} (h : Divides sp x a b) (t : List X) :
    Incident (wordBoundary bd sp) (a :: b :: t) (x :: t) := by
  classical
  rw [incident_iff, (count_wordBoundary_cons hb hs x t).2.1 (a, b) h.mem]
  exact divides_iff.mp h

include hb hs in
theorem Incident.cons {v t : List X} (h : Incident (wordBoundary bd sp) v t) (x : X) :
    Incident (wordBoundary bd sp) (x :: v) (x :: t) := by
  classical
  rw [incident_iff, (count_wordBoundary_cons hb hs x t).2.2 v]
  exact incident_iff.mp h

end Words

namespace TreePairing

variable {X S Z : Type} [LinearOrder Z] {bd : X → List X} {sp : X → List (X × X)}
  {Full : X → Prop} {L : LetterSystem S Z} (P : TreePairing bd sp Full L)

attribute [instance] TreePairing.order

/-! ### Words with letters that are not critical -/

/-- In the first letter that is not critical a tree is replaced by its partner. -/
inductive LetterPair : List X → List X → Prop
  | here {y x : X} (t : List X) : P.Pair y x → LetterPair (y :: t) (x :: t)
  | cons (s : S) {w u : List X} : LetterPair w u → LetterPair (P.ι s :: w) (P.ι s :: u)

namespace LetterPair

variable {P} {w w' u u' : List X}

theorem not_critical (h : P.LetterPair w u) (c : List S) : w ≠ c.map P.ι ∧ u ≠ c.map P.ι := by
  induction h generalizing c with
  | here t h =>
    cases c with
    | nil => simp
    | cons s c =>
      exact ⟨fun h' ↦ (P.not_pair_ι s _).1 ((List.cons_eq_cons.mp h').1 ▸ h),
        fun h' ↦ (P.not_pair_ι s _).2 ((List.cons_eq_cons.mp h').1 ▸ h)⟩
  | cons s _ ih =>
    cases c with
    | nil => simp
    | cons s' c =>
      exact ⟨fun h ↦ (ih c).1 (List.cons_eq_cons.mp h).2,
        fun h ↦ (ih c).2 (List.cons_eq_cons.mp h).2⟩

theorem left_unique (h : P.LetterPair w u) (h' : P.LetterPair w' u) : w = w' := by
  induction h generalizing w' with
  | here t h =>
    cases h' with
    | here _ h' => rw [P.left_unique _ _ _ h h']
    | cons s _ => exact absurd h (P.not_pair_ι s _).2
  | cons s _ ih =>
    generalize hu : P.ι s :: _ = v at h'
    cases h' with
    | here _ h' => exact absurd ((List.cons_eq_cons.mp hu).1 ▸ h') (P.not_pair_ι s _).2
    | cons s' h' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hu
      rw [h₁, ih h']

theorem right_unique (h : P.LetterPair w u) (h' : P.LetterPair w u') : u = u' := by
  induction h generalizing u' with
  | here t h =>
    cases h' with
    | here _ h' => rw [P.right_unique _ _ _ h h']
    | cons s _ => exact absurd h (P.not_pair_ι s _).1
  | cons s _ ih =>
    generalize hu : P.ι s :: _ = v at h'
    cases h' with
    | here _ h' => exact absurd ((List.cons_eq_cons.mp hu).1 ▸ h') (P.not_pair_ι s _).1
    | cons s' h' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hu
      rw [h₁, ih h']

theorem not_letterPair (h : P.LetterPair w u) : ¬ P.LetterPair u u' := by
  intro h'
  induction h generalizing u' with
  | here t h =>
    cases h' with
    | here _ h' => exact P.not_pair _ _ _ h h'
    | cons s _ => exact absurd h (P.not_pair_ι s _).2
  | cons s _ ih =>
    generalize hu : P.ι s :: _ = v at h'
    cases h' with
    | here _ h' => exact absurd ((List.cons_eq_cons.mp hu).1 ▸ h') (P.not_pair_ι s _).1
    | cons s' h' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hu
      exact ih h'

theorem full_iff (h : P.LetterPair w u) : (∀ x ∈ w, Full x) ↔ ∀ x ∈ u, Full x := by
  induction h with
  | here t h => simp only [List.forall_mem_cons, P.full_iff _ _ h]
  | cons s _ ih => simp only [List.forall_mem_cons, ih]

theorem length_eq (h : P.LetterPair w u) : w.length = u.length := by
  induction h with
  | here t h => rfl
  | cons s _ ih => exact congrArg (· + 1) ih

theorem map_key_eq (h : P.LetterPair w u) : w.map P.key = u.map P.key := by
  induction h with
  | here t h => exact congrArg (· :: _) (P.key_eq _ _ h)
  | cons s _ ih => exact congrArg (P.key (P.ι s) :: ·) ih

theorem incident (hb : ∀ x, x ∉ bd x) (hs : ∀ x, ∀ p ∈ sp x, p.1 ≠ x) (h : P.LetterPair w u) :
    Incident (wordBoundary bd sp) w u := by
  induction h with
  | here t h => exact incident_word hb hs (P.incident _ _ h) t
  | cons s _ ih => exact ih.cons hb hs _

/-- The order of these pairs: first the longer words, then the lexicographic order of the values of
`key` at the letters. -/
theorem key_lt (hF : ∀ x, ∀ y ∈ bd x, Full x → Full y) (h : P.LetterPair w' u)
    (h' : P.LetterPair w u') (hu : ∀ x ∈ u, Full x) (hi : Incident (wordBoundary bd sp) w u)
    (hne : w ≠ w') : u.length < w.length ∨
      w.length = u.length ∧ w.map P.key < u.map P.key := by
  induction h generalizing w u' with
  | @here y' x t h =>
    rcases incident_cons hi with ⟨y, rfl, hy⟩ | ⟨a, b, rfl, -⟩ | ⟨v, rfl, -⟩
    · refine .inr ⟨rfl, List.cons_lt_cons_iff.mpr (.inl ?_)⟩
      have hx := hu x List.mem_cons_self
      rcases P.total y (hF x y hy.mem hx) with ⟨s, rfl⟩ | ⟨x', hx'⟩ | ⟨w, hw⟩
      · exact P.key_ι_lt s _ _ h
      · exact P.key_lt y y' x x' hx h hx' hy fun he ↦ hne (by rw [he])
      · exact absurd h' (LetterPair.here t hw).not_letterPair
    · exact .inl (by simp)
    · exact absurd h' (LetterPair.here v h).not_letterPair
  | @cons s w₀ u h ih =>
    rcases incident_cons hi with ⟨y, -, hy⟩ | ⟨a, b, rfl, -⟩ | ⟨v, rfl, hv⟩
    · exact absurd hy (P.not_incident_ι s y)
    · exact .inl (by simp)
    · have h' : ∃ u', P.LetterPair v u' := by
        generalize hw : P.ι s :: v = w at h'
        cases h' with
        | here _ h' => exact absurd ((List.cons_eq_cons.mp hw).1 ▸ h') (P.not_pair_ι s _).1
        | cons s' h' =>
          obtain ⟨-, rfl⟩ := List.cons_eq_cons.mp hw
          exact ⟨_, h'⟩
      obtain ⟨u', h'⟩ := h'
      refine (ih h' (List.forall_mem_cons.mp hu).2 hv fun he ↦ hne (by rw [he])).imp
        (fun h ↦ by simpa using h) fun h ↦ ⟨congrArg (· + 1) h.1, ?_⟩
      exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl, h.2⟩)

end LetterPair

theorem critical_or_letterPair (t : List X) (ht : ∀ x ∈ t, Full x) :
    (∃ c : List S, t = c.map P.ι) ∨ (∃ u, P.LetterPair t u) ∨ ∃ w, P.LetterPair w t := by
  induction t with
  | nil => exact .inl ⟨[], rfl⟩
  | cons x t ih =>
    obtain ⟨hx, ht'⟩ := List.forall_mem_cons.mp ht
    rcases P.total x hx with ⟨s, rfl⟩ | ⟨u, h⟩ | ⟨w, h⟩
    · rcases ih ht' with ⟨c, rfl⟩ | ⟨u, h⟩ | ⟨w, h⟩
      · exact .inl ⟨s :: c, rfl⟩
      · exact .inr (.inl ⟨_, .cons s h⟩)
      · exact .inr (.inr ⟨_, .cons s h⟩)
    · exact .inr (.inl ⟨_, .here t h⟩)
    · exact .inr (.inr ⟨_, .here t h⟩)

/-! ### Words of critical letters -/

theorem exists_refines {w : List X} {c : List S}
    (h : Incident (wordBoundary bd sp) w (c.map P.ι)) :
    ∃ a : List S, w = a.map P.ι ∧ L.Refines a c := by
  induction c generalizing w with
  | nil => exact absurd h (not_incident_nil w)
  | cons s c ih =>
    rcases incident_cons h with ⟨y, -, hy⟩ | ⟨a, b, rfl, hab⟩ | ⟨v, rfl, hv⟩
    · exact absurd hy (P.not_incident_ι s y)
    · obtain ⟨a, b, rfl, rfl, hd⟩ := P.exists_div s a b hab
      exact ⟨a :: b :: c, rfl, .here c hd⟩
    · obtain ⟨a, rfl, ha⟩ := ih hv
      exact ⟨s :: a, rfl, .cons s ha⟩

theorem incident_of_refines (hb : ∀ x, x ∉ bd x) (hs : ∀ x, ∀ p ∈ sp x, p.1 ≠ x) {a c : List S}
    (h : L.Refines a c) : Incident (wordBoundary bd sp) (a.map P.ι) (c.map P.ι) := by
  induction h with
  | here t hd => exact (P.divides _ _ _ hd).incident hb hs _
  | cons s _ ih => exact ih.cons hb hs _

/-- The word of critical letters that belongs to a multiset in `Z`. -/
def criticalWord (s : Multiset Z) : List S := (decreasingWord s).map L.el

theorem decreasing_criticalWord (s : Multiset Z) :
    L.Decreasing ⊤ (criticalWord (L := L) s) := by
  have key (l : List Z) (hl : l.Pairwise (· ≥ ·)) (b : WithTop Z)
      (hb : ∀ z ∈ l, (z : WithTop Z) ≤ b) : L.Decreasing b (l.map L.el) := by
    induction l generalizing b with
    | nil => exact .nil b
    | cons z l ih =>
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hl
      exact .cons (hb z List.mem_cons_self) (ih h₂ z fun y hy ↦ WithTop.coe_le_coe.mpr (h₁ y hy))
  exact key _ (pairwise_decreasingWord s) ⊤ fun _ _ ↦ le_top

theorem exists_criticalWord_eq {c : List S} {b : WithTop Z} (h : L.Decreasing b c) :
    ∃ s : Multiset Z, criticalWord (L := L) s = c := by
  have key : ∃ l : List Z, l.Pairwise (· ≥ ·) ∧ (∀ z ∈ l, (z : WithTop Z) ≤ b) ∧
      l.map L.el = c := by
    induction h with
    | nil => exact ⟨[], .nil, by simp, rfl⟩
    | @cons b z c hz _ ih =>
      obtain ⟨l, h₁, h₂, rfl⟩ := ih
      exact ⟨z :: l, .cons (fun y hy ↦ WithTop.coe_le_coe.mp (h₂ y hy)) h₁,
        List.forall_mem_cons.mpr ⟨hz, fun y hy ↦ (h₂ y hy).trans hz⟩, rfl⟩
  obtain ⟨l, hl, -, rfl⟩ := key
  exact ⟨l, congrArg (List.map L.el) (eq_decreasingWord hl).symm⟩

theorem criticalWord_injective : Function.Injective (criticalWord (L := L)) := fun s s' h ↦ by
  rw [← coe_decreasingWord s, ← coe_decreasingWord s',
    List.map_injective_iff.mpr LetterSystem.el_injective h]

theorem criticalWord_ne_nil {s : Multiset Z} (hs : s ≠ 0) : criticalWord (L := L) s ≠ [] :=
  fun h ↦ hs (by
    rw [← coe_decreasingWord s, List.map_eq_nil_iff.mp h]
    rfl)

theorem divides_criticalWord {s a b : Multiset Z} (ha : a ≠ 0) (hb : b ≠ 0) :
    Divides properSplits ((criticalWord (L := L) s).map P.ι) ((criticalWord (L := L) a).map P.ι)
      ((criticalWord (L := L) b).map P.ι) ↔
        s = a + b ∧ ∀ z, Odd ((s.count z).choose (a.count z)) := by
  classical
  have hinj : Function.Injective (List.map (P.ι ∘ L.el)) :=
    List.map_injective_iff.mpr (P.ι_injective.comp LetterSystem.el_injective)
  have hne {a : Multiset Z} (ha : a ≠ 0) : decreasingWord a ≠ [] := fun h ↦
    criticalWord_ne_nil (L := L) ha (List.map_eq_nil_iff.mpr h)
  rw [divides_iff, criticalWord, criticalWord, criticalWord, List.map_map, List.map_map,
    List.map_map, properSplits_map, ← odd_count_splits_iff]
  refine Iff.of_eq (congrArg Odd ?_)
  refine (List.count_map_of_injective _ _ (hinj.prodMap hinj)
    (decreasingWord a, decreasingWord b)).trans ?_
  unfold properSplits
  rw [List.count_filter (by simp [hne ha, hne hb])]

/-! ### The pairs of words -/

/-- The pairs of words. -/
def WordPair (w u : List X) : Prop :=
  P.LetterPair w u ∨ ∃ a c : List S, L.MergePair ⊤ a c ∧ w = a.map P.ι ∧ u = c.map P.ι

/-- The values of the function that orders the pairs of words. -/
abbrev WordKey : Type := ℕ ×ₗ (ℕᵒᵈ ×ₗ (List P.κ ×ₗ (List Z)ᵒᵈ))

open Classical in
/-- The word of the least parts of the first word of a pair. -/
def lowWord (t : List X) : List Z :=
  if h : ∃ a c : List S, L.MergePair ⊤ a c ∧ (t = a.map P.ι ∨ t = c.map P.ι) then
    h.choose.map L.low else []

open Classical in
/-- The function that orders the pairs of words. -/
def wordKey (t : List X) : P.WordKey :=
  if ∃ s, t = (criticalWord (L := L) s).map P.ι then toLex (0, toLex (0, toLex ([], [])))
  else if ∃ c : List S, t = c.map P.ι then
    toLex (1, toLex (0, toLex ([], OrderDual.toDual (P.lowWord t))))
  else toLex (2, toLex (OrderDual.toDual t.length, toLex (t.map P.key, [])))

theorem map_ι_injective : Function.Injective (List.map P.ι) :=
  List.map_injective_iff.mpr P.ι_injective

theorem wordKey_critical (s : Multiset Z) : P.wordKey ((criticalWord (L := L) s).map P.ι) =
    toLex (0, toLex (0, toLex ([], []))) := ite_eq_left ⟨s, rfl⟩

theorem wordKey_letterPair {w u : List X} (h : P.LetterPair w u) :
    P.wordKey w = toLex (2, toLex (OrderDual.toDual w.length, toLex (w.map P.key, []))) ∧
      P.wordKey u = toLex (2, toLex (OrderDual.toDual u.length, toLex (u.map P.key, []))) := by
  constructor <;> refine (ite_eq_right ?_).trans (ite_eq_right ?_)
  · exact fun ⟨s, hs⟩ ↦ (h.not_critical _).1 hs
  · exact fun ⟨c, hc⟩ ↦ (h.not_critical c).1 hc
  · exact fun ⟨s, hs⟩ ↦ (h.not_critical _).2 hs
  · exact fun ⟨c, hc⟩ ↦ (h.not_critical c).2 hc

theorem wordKey_mergePair {a c : List S} (h : L.MergePair ⊤ a c) :
    P.wordKey (a.map P.ι) =
        toLex (1, toLex (0, toLex ([], OrderDual.toDual (a.map L.low)))) ∧
      P.wordKey (c.map P.ι) =
        toLex (1, toLex (0, toLex ([], OrderDual.toDual (a.map L.low)))) := by
  have key (t : List X) (ht : t = a.map P.ι ∨ t = c.map P.ι) : P.lowWord t = a.map L.low := by
    have he : ∃ a c : List S, L.MergePair ⊤ a c ∧ (t = a.map P.ι ∨ t = c.map P.ι) :=
      ⟨a, c, h, ht⟩
    rw [lowWord, dite_eq_left he]
    obtain ⟨c', h', ht'⟩ := he.choose_spec
    have hinj {a b : List S} (h₁ : t = a.map P.ι) (h₂ : t = b.map P.ι) : a = b :=
      P.map_ι_injective (h₁.symm.trans h₂)
    congr 1
    rcases ht with ht | ht <;> rcases ht' with ht' | ht'
    · exact hinj ht' ht
    · obtain rfl := hinj ht ht'
      exact absurd h h'.not_mergePair
    · have := hinj ht ht'
      rw [← this] at h'
      exact absurd h' h.not_mergePair
    · obtain rfl := hinj ht ht'
      exact h'.left_unique h
  constructor
  · refine (ite_eq_right ?_).trans ((ite_eq_left ⟨a, rfl⟩).trans (by rw [key _ (.inl rfl)]))
    rintro ⟨s, hs⟩
    rw [P.map_ι_injective hs] at h
    exact ((decreasing_criticalWord s).not_mergePair _).1 h
  · refine (ite_eq_right ?_).trans ((ite_eq_left ⟨c, rfl⟩).trans (by rw [key _ (.inr rfl)]))
    rintro ⟨s, hs⟩
    rw [P.map_ι_injective hs] at h
    exact ((decreasing_criticalWord s).not_mergePair _).2 h

variable (hb : ∀ x, x ∉ bd x) (hs : ∀ x, ∀ p ∈ sp x, p.1 ≠ x)
  (hF : ∀ x, ∀ y ∈ bd x, Full x → Full y) [LinearOrder (Part Z)]
  (hmono : ∀ z : Z, StrictMono (Part.mk z))

/-- **The pairs for words.** From the critical trees and the pairs of trees in `X` one obtains the
critical words and the pairs of words of elements of `X`. -/
def word : TreePairing (wordBoundary bd sp) properSplits (fun t ↦ t ≠ [] ∧ ∀ x ∈ t, Full x)
    (multisetLetters hmono) where
  ι s := (criticalWord (L := L) s.1).map P.ι
  Pair := P.WordPair
  κ := P.WordKey
  order := inferInstance
  key := P.wordKey
  ι_injective s s' h := Subtype.ext (criticalWord_injective (P.map_ι_injective h))
  full_ι s := by
    refine ⟨fun h ↦ criticalWord_ne_nil s.2 (List.map_eq_nil_iff.mp h), fun x hx ↦ ?_⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    exact P.full_ι c
  not_incident_ι s w h := by
    obtain ⟨a, -, ha⟩ := P.exists_refines h
    exact (decreasing_criticalWord s.1).not_refines a ha
  exists_div s a b h := by
    have hm := h.mem
    rw [criticalWord, List.map_map, properSplits_map] at hm
    obtain ⟨⟨u, v⟩, hm', huv⟩ := List.mem_map.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp huv
    obtain ⟨hm', hu, hv⟩ := mem_properSplits.mp hm'
    have hsub := sublist_of_mem_splits hm'
    have key {u : List Z} (hu : u.Sublist (decreasingWord s.1)) :
        u.map (P.ι ∘ L.el) = (criticalWord (L := L) (u : Multiset Z)).map P.ι := by
      rw [criticalWord, List.map_map,
        ← eq_decreasingWord ((pairwise_decreasingWord s.1).sublist hu)]
    have hu₀ : (u : Multiset Z) ≠ 0 := fun h ↦ hu ((Multiset.coe_eq_zero _).mp h)
    have hv₀ : (v : Multiset Z) ≠ 0 := fun h ↦ hv ((Multiset.coe_eq_zero _).mp h)
    refine ⟨⟨u, hu₀⟩, ⟨v, hv₀⟩, key hsub.1, key hsub.2, ?_⟩
    simp only [Prod.map, key hsub.1, key hsub.2] at h
    exact (multisetLetters_div_iff hmono).mpr ((P.divides_criticalWord hu₀ hv₀).mp h)
  divides s a b h :=
    (P.divides_criticalWord a.2 b.2).mpr ((multisetLetters_div_iff hmono).mp h)
  full_iff w u h := by
    rcases h with h | ⟨a, c, h, rfl, rfl⟩
    · refine and_congr ?_ h.full_iff
      rw [← List.length_pos_iff, ← List.length_pos_iff, h.length_eq]
    · obtain ⟨⟨z, -, t, rfl⟩, s, t', -, rfl⟩ := h.exists_eq_cons
      refine iff_of_true ⟨by simp, fun x hx ↦ ?_⟩ ⟨by simp, fun x hx ↦ ?_⟩ <;>
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx <;> exact P.full_ι c
  left_unique w w' u h h' := by
    rcases h with h | ⟨a, c, h, rfl, rfl⟩ <;> rcases h' with h' | ⟨a', c', h', rfl, hu⟩
    · exact h.left_unique h'
    · exact absurd hu (h.not_critical _).2
    · exact absurd rfl (h'.not_critical _).2
    · rw [← P.map_ι_injective hu] at h'
      rw [h.left_unique h']
  right_unique w u u' h h' := by
    rcases h with h | ⟨a, c, h, rfl, rfl⟩ <;> rcases h' with h' | ⟨a', c', h', hw, rfl⟩
    · exact h.right_unique h'
    · exact absurd hw (h.not_critical _).1
    · exact absurd rfl (h'.not_critical _).1
    · rw [← P.map_ι_injective hw] at h'
      rw [h.right_unique h']
  not_pair w u u' h h' := by
    rcases h with h | ⟨a, c, h, rfl, rfl⟩ <;> rcases h' with h' | ⟨a', c', h', hw, rfl⟩
    · exact h.not_letterPair h'
    · exact absurd hw (h.not_critical _).2
    · exact absurd rfl (h'.not_critical _).1
    · rw [← P.map_ι_injective hw] at h'
      exact h.not_mergePair h'
  not_pair_ι s w := by
    constructor <;> rintro (h | ⟨a, c, h, h₁, h₂⟩)
    · exact absurd rfl (h.not_critical _).1
    · rw [← P.map_ι_injective h₁] at h
      exact ((decreasing_criticalWord s.1).not_mergePair _).1 h
    · exact absurd rfl (h.not_critical _).2
    · rw [← P.map_ι_injective h₂] at h
      exact ((decreasing_criticalWord s.1).not_mergePair _).2 h
  total t ht := by
    rcases P.critical_or_letterPair t ht.2 with ⟨c, rfl⟩ | ⟨u, h⟩ | ⟨w, h⟩
    · rcases LetterSystem.decreasing_or_mergePair (L := L) c with h | ⟨u, h⟩ | ⟨w, h⟩
      · obtain ⟨s, rfl⟩ := exists_criticalWord_eq h
        refine .inl ⟨⟨s, ?_⟩, rfl⟩
        rintro rfl
        exact ht.1 (by simp [criticalWord, decreasingWord])
      · exact .inr (.inl ⟨_, .inr ⟨_, _, h, rfl, rfl⟩⟩)
      · exact .inr (.inr ⟨_, .inr ⟨_, _, h, rfl, rfl⟩⟩)
    · exact .inr (.inl ⟨u, .inl h⟩)
    · exact .inr (.inr ⟨w, .inl h⟩)
  incident w u h := by
    rcases h with h | ⟨a, c, h, rfl, rfl⟩
    · exact h.incident hb hs
    · exact P.incident_of_refines hb hs h.refines
  key_eq w u h := by
    rcases h with h | ⟨a, c, h, rfl, rfl⟩
    · obtain ⟨h₁, h₂⟩ := P.wordKey_letterPair h
      rw [h₁, h₂, h.length_eq, h.map_key_eq]
    · exact (P.wordKey_mergePair h).1.trans (P.wordKey_mergePair h).2.symm
  key_lt w w' u u' hu h h' hi hne := by
    rcases h with h | ⟨a, c, h, rfl, rfl⟩
    · rw [(P.wordKey_letterPair h).2]
      rcases h' with h' | ⟨a', c', h', rfl, rfl⟩
      · rw [(P.wordKey_letterPair h').1]
        refine toLex_lt (.inr ⟨rfl, toLex_lt ?_⟩)
        exact (h.key_lt hF h' hu.2 hi hne).imp OrderDual.toDual_lt_toDual.mpr fun h ↦
          ⟨congrArg OrderDual.toDual h.1, toLex_lt (.inl h.2)⟩
      · rw [(P.wordKey_mergePair h').1]
        exact toLex_lt (.inl (Nat.lt_succ_self 1))
    · obtain ⟨a', rfl, ha'⟩ := P.exists_refines hi
      rcases h' with h' | ⟨a'', c', h', hw, rfl⟩
      · exact absurd rfl (h'.not_critical _).1
      · rw [← P.map_ι_injective hw] at h'
        rw [(P.wordKey_mergePair h).2, (P.wordKey_mergePair h').1]
        refine toLex_lt (.inr ⟨rfl, toLex_lt
          (.inr ⟨rfl, toLex_lt (.inr ⟨rfl, ?_⟩)⟩)⟩)
        exact OrderDual.toDual_lt_toDual.mpr
          (h.lt_of_refines ha' h' fun he ↦ hne (by rw [he]))
  key_ι_lt s w u h := by
    rw [P.wordKey_critical]
    rcases h with h | ⟨a, c, h, rfl, rfl⟩
    · rw [(P.wordKey_letterPair h).2]
      exact toLex_lt (.inl (Nat.succ_pos 1))
    · rw [(P.wordKey_mergePair h).2]
      exact toLex_lt (.inl Nat.one_pos)

end TreePairing

end TopComb.ConfigurationCells
