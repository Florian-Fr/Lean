module

public import ColorfulWords.Alternation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-!
# Chunks and insertion patterns (arXiv:2205.04776)

The word combinatorics behind Theorem 14 of F. Frick, R. A. Jeffs, *Colorful Words and
$d$-Tverberg Complexes*. Words are on an alphabet `A ⊕ B`; the letters `Sum.inl c` play the
role of the vertices in `A`, the letters `Sum.inr b` that of the vertices in `B`.

* `body a F E M`: every word is `E₀ D₀ E₁ D₁ ⋯ D_{M-1} E_M` (`exists_decomp`), where the
  `E_g` contain no letter of `A` and the chunk `D_i = chunkWord (inl (a i)) (F i)` is the letter
  `a i` repeated, with words `F i` without letters of `A` inserted between consecutive copies;
  consecutive chunks have different letters. So `a 0, …, a (M-1)` is the reduced restriction of
  the word to `A`.
* `length_le_of_altCount_le` (Claim 1 of the paper): a word on a set of `n` letters in which
  consecutive letters differ and no two letters alternate `D + 1` times has at most
  `n (n - 1) D + 1` letters.
* `prof d b M`: the insertion pattern of a letter `b ∈ B`: the boundary words `E_g` that contain
  `b`, and for each chunk `i` the number, capped at `d + 1`, of its inserted words `F i` that
  contain `b`. It is a subset of a fixed set with `(M₀ + 1) + M₀ (d + 1)` elements when
  `M ≤ M₀`.
* `transfer_body`: an alternating subword on `{inl c, inr b}` of length at most `2L` (with at most
  `L` copies of `b`) can be relabeled to `b'` if the pattern of `b'` dominates that of `b`; so equal
  patterns give the same neighbors in `A`.
* `alt_sublist_body`: two letters `b ≠ b'` with the same pattern alternate at least as often as
  the number of segments `E_g`, `D_i` containing them.
-/

open scoped List

namespace ColorfulWords

/-! ### Chunks -/

section ChunkWord

variable {β : Type*}

/-- The letter `c`, repeated, with the words `F₀, F₁, …` inserted between consecutive copies:
`c F₀ c F₁ c ⋯ c`. -/
def chunkWord (c : β) : List (List β) → List β
  | [] => [c]
  | F :: Fs => c :: (F ++ chunkWord c Fs)

theorem mem_chunkWord {c z : β} {Fs : List (List β)} :
    z ∈ chunkWord c Fs ↔ z = c ∨ ∃ G ∈ Fs, z ∈ G := by
  induction Fs with
  | nil => simp [chunkWord]
  | cons F Fs ih =>
    simp only [chunkWord, List.mem_cons, List.mem_append, ih]
    constructor
    · rintro (h | h | h | ⟨G, hG, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨F, Or.inl rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨G, Or.inr hG, h⟩
    · rintro (h | ⟨G, hG, h⟩)
      · exact Or.inl h
      · rcases hG with rfl | hG
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr ⟨G, hG, h⟩))

theorem chunkWord_append (c : β) (Fs : List (List β)) (G : List β) :
    chunkWord c (Fs ++ [G]) = chunkWord c Fs ++ (G ++ [c]) := by
  induction Fs with
  | nil => simp [chunkWord]
  | cons F Fs ih => simp [chunkWord, ih]

theorem eq_nil_or_singleton_of_isChain {l : List β} {y : β} (hch : l.IsChain (· ≠ ·))
    (h : ∀ z ∈ l, z = y) : l = [] ∨ l = [y] := by
  rcases l with _ | ⟨u, _ | ⟨v, l⟩⟩
  · simp
  · simp [h u (by simp)]
  · exact absurd ((h u (by simp)).trans (h v (by simp)).symm) (List.isChain_cons_cons.1 hch).1

variable [DecidableEq β]

/-- The number of the words `F₀, F₁, …` that contain the letter `y`. -/
def cntIn (y : β) (Fs : List (List β)) : ℕ := Fs.countP fun G => y ∈ G

theorem cntIn_cons (y : β) (F : List β) (Fs : List (List β)) :
    cntIn y (F :: Fs) = cntIn y Fs + if y ∈ F then 1 else 0 := by
  simp [cntIn, List.countP_cons]

theorem cntIn_pos {y : β} {Fs : List (List β)} : 0 < cntIn y Fs ↔ ∃ G ∈ Fs, y ∈ G := by
  simp [cntIn]

/-- **Alternating subwords of a chunk**: an alternating word on `{c, y}` (`y ≠ c`) is a subword
of `c F₀ c F₁ ⋯ c` (no `F_t` containing `c`) if and only if it has at most as many copies of `y`
as there are words `F_t` containing `y`. -/
theorem sublist_chunkWord_iff {c y : β} (hcy : c ≠ y) {Fs : List (List β)}
    (hFs : ∀ G ∈ Fs, c ∉ G) {V : List β} (hch : V.IsChain (· ≠ ·))
    (hV : ∀ z ∈ V, z = c ∨ z = y) : V <+ chunkWord c Fs ↔ V.count y ≤ cntIn y Fs := by
  induction Fs generalizing V with
  | nil =>
    simp only [chunkWord, cntIn, List.countP_nil, Nat.le_zero, List.count_eq_zero]
    constructor
    · intro h hy
      exact hcy (List.mem_singleton.1 (h.subset hy)).symm
    · intro hy
      have hall : ∀ z ∈ V, z = c := fun z hz =>
        (hV z hz).resolve_right fun h => hy (h ▸ hz)
      rcases eq_nil_or_singleton_of_isChain hch hall with rfl | rfl
      · exact List.nil_sublist _
      · exact List.Sublist.refl _
  | cons F Fs ih =>
    have hcF : c ∉ F := hFs F (List.mem_cons_self ..)
    have hFs' : ∀ G ∈ Fs, c ∉ G := fun G hG => hFs G (List.mem_cons_of_mem _ hG)
    rw [cntIn_cons]
    have key : ∀ U : List β, U.IsChain (· ≠ ·) → (∀ z ∈ U, z = c ∨ z = y) →
        (∀ u ∈ U.head?, u = y) →
        (U <+ F ++ chunkWord c Fs ↔ U.count y ≤ cntIn y Fs + if y ∈ F then 1 else 0) := by
      intro U hU hUl hhead
      rcases U with _ | ⟨u, U⟩
      · simp
      have hu : u = y := hhead u rfl
      rw [hu] at hU hUl ⊢
      have hU' : U.IsChain (· ≠ ·) := hU.tail
      have hUl' : ∀ z ∈ U, z = c ∨ z = y := fun z hz => hUl z (List.mem_cons_of_mem _ hz)
      constructor
      · intro hs
        obtain ⟨U1, U2, hsplit, h1, h2⟩ := List.sublist_append_iff.1 hs
        have hUc : (y :: U).IsChain (· ≠ ·) := hU
        have hUl2 := hUl
        rw [hsplit] at hUc hUl2
        have hall : ∀ z ∈ U1, z = y := fun z hz =>
          (hUl2 z (List.mem_append_left _ hz)).resolve_left fun h => hcF (h ▸ h1.subset hz)
        have hU2 := (ih hFs' hUc.right_of_append fun z hz =>
          hUl2 z (List.mem_append_right _ hz)).1 h2
        rw [hsplit, List.count_append]
        rcases eq_nil_or_singleton_of_isChain hUc.left_of_append hall with h | h
        · rw [h]; simp only [List.count_nil, zero_add]; omega
        · rw [h]
          have : y ∈ F := h1.subset (h ▸ List.mem_singleton_self y)
          simp only [this, ite_true, List.count_singleton_self]
          omega
      · intro hcount
        by_cases hyF : y ∈ F
        · rw [ite_eq_left hyF, List.count_cons_self] at hcount
          have := (ih hFs' hU' hUl').2 (by omega)
          exact (List.singleton_sublist.2 hyF).append this
        · rw [ite_eq_right hyF, Nat.add_zero] at hcount
          exact List.sublist_append_of_sublist_right ((ih hFs' hU hUl).2 hcount)
    rcases V with _ | ⟨v, U⟩
    · simp
    · by_cases hvc : v = c
      · rw [hvc] at hch hV ⊢
        have hU : U.IsChain (· ≠ ·) := hch.tail
        have hUl : ∀ z ∈ U, z = c ∨ z = y := fun z hz => hV z (List.mem_cons_of_mem _ hz)
        have hhead : ∀ u ∈ U.head?, u = y := by
          intro u hu
          rcases U with _ | ⟨u', U⟩
          · simp at hu
          · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
            rw [← hu]
            exact (hUl u' (List.mem_cons_self ..)).resolve_left
              (Ne.symm (List.isChain_cons_cons.1 hch).1)
        rw [List.count_cons_of_ne hcy, chunkWord, List.cons_sublist_cons]
        exact key U hU hUl hhead
      · have hvy : v = y := (hV v (List.mem_cons_self ..)).resolve_left hvc
        rw [hvy] at hch hV ⊢
        rw [chunkWord, ← key (y :: U) hch hV (by simp)]
        constructor
        · intro hs
          rcases List.sublist_cons_iff.1 hs with hs | ⟨r, hr, _⟩
          · exact hs
          · exact absurd (List.cons.inj hr).1 (Ne.symm hcy)
        · intro hs; exact hs.cons c

end ChunkWord

/-! ### The decomposition into chunks -/

section Decomposition

variable {A B : Type*}

/-- The word `E 0 D₀ E 1 D₁ ⋯ D_{M-1} E M` with chunks `D_i = chunkWord (inl (a i)) (F i)`. -/
def body (a : ℕ → A) (F : ℕ → List (List (A ⊕ B))) (E : ℕ → List (A ⊕ B)) : ℕ → List (A ⊕ B)
  | 0 => E 0
  | M + 1 => body a F E M ++ (chunkWord (Sum.inl (a M)) (F M) ++ E (M + 1))

theorem body_congr {a a' : ℕ → A} {F F' : ℕ → List (List (A ⊕ B))} {E E' : ℕ → List (A ⊕ B)}
    (M : ℕ) (ha : ∀ i < M, a i = a' i) (hF : ∀ i < M, F i = F' i) (hE : ∀ g ≤ M, E g = E' g) :
    body a F E M = body a' F' E' M := by
  induction M with
  | zero => exact hE 0 le_rfl
  | succ M ih =>
    simp only [body]
    rw [ih (fun i hi => ha i (by omega)) (fun i hi => hF i (by omega))
      (fun g hg => hE g (by omega)), ha M (by omega), hF M (by omega), hE (M + 1) le_rfl]

/-- **Decomposition into chunks**: every word on `A ⊕ B` is `E₀ D₀ E₁ ⋯ D_{M-1} E_M` with
chunks `D_i` of the letters `a i`, consecutive chunk letters different, and no letter of `A` in
the words `E_g` and in the words inserted into the chunks. -/
theorem exists_decomp [Nonempty A] (W : List (A ⊕ B)) :
    ∃ (M : ℕ) (a : ℕ → A) (F : ℕ → List (List (A ⊕ B))) (E : ℕ → List (A ⊕ B)),
      W = body a F E M ∧ (∀ i, i + 1 < M → a i ≠ a (i + 1)) ∧ (∀ g e, Sum.inl e ∉ E g) ∧
        (∀ i, ∀ G ∈ F i, ∀ e, Sum.inl e ∉ G) := by
  classical
  induction W using List.reverseRecOn with
  | nil =>
    exact ⟨0, fun _ => Classical.arbitrary A, fun _ => [], fun _ => [], rfl,
      fun i h => by omega, fun g e => by simp, fun i G hG => by simp at hG⟩
  | append_singleton W x ih =>
    obtain ⟨M, a, F, E, hW, hch, hE, hF⟩ := ih
    rcases x with c | b
    · by_cases h : ∃ k, M = k + 1 ∧ a k = c
      · obtain ⟨k, rfl, hk⟩ := h
        refine ⟨k + 1, a, Function.update F k (F k ++ [E (k + 1)]),
          Function.update E (k + 1) [], ?_, hch, fun g e => ?_, fun i G hG e => ?_⟩
        · have hb : body a F E k = body a (Function.update F k (F k ++ [E (k + 1)]))
              (Function.update E (k + 1) []) k :=
            body_congr k (fun _ _ => rfl)
              (fun i hi => (Function.update_of_ne (show i ≠ k by omega) _ _).symm)
              (fun g hg => (Function.update_of_ne (show g ≠ k + 1 by omega) _ _).symm)
          simp only [body]
          rw [← hb, Function.update_self, Function.update_self, chunkWord_append, hW, body, hk]
          simp
        · by_cases hg : g = k + 1
          · subst hg; simp
          · rw [Function.update_of_ne hg]; exact hE g e
        · by_cases hi : i = k
          · subst hi
            rw [Function.update_self] at hG
            rcases List.mem_append.1 hG with hG | hG
            · exact hF i G hG e
            · rw [List.mem_singleton.1 hG]; exact hE _ e
          · rw [Function.update_of_ne hi] at hG; exact hF i G hG e
      · refine ⟨M + 1, Function.update a M c, Function.update F M [],
          Function.update E (M + 1) [], ?_, fun i hi => ?_, fun g e => ?_, fun i G hG e => ?_⟩
        · have hb : body a F E M = body (Function.update a M c) (Function.update F M [])
              (Function.update E (M + 1) []) M :=
            body_congr M (fun i hi => (Function.update_of_ne (show i ≠ M by omega) _ _).symm)
              (fun i hi => (Function.update_of_ne (show i ≠ M by omega) _ _).symm)
              (fun g hg => (Function.update_of_ne (show g ≠ M + 1 by omega) _ _).symm)
          simp only [body]
          rw [← hb, Function.update_self, Function.update_self, Function.update_self, hW]
          simp [chunkWord]
        · rw [Function.update_of_ne (show i ≠ M by omega)]
          by_cases hi' : i + 1 = M
          · subst hi'
            rw [Function.update_self]
            exact fun h' => h ⟨i, rfl, h'⟩
          · rw [Function.update_of_ne hi']; exact hch i (by omega)
        · by_cases hg : g = M + 1
          · subst hg; simp
          · rw [Function.update_of_ne hg]; exact hE g e
        · by_cases hi : i = M
          · subst hi; simp at hG
          · rw [Function.update_of_ne hi] at hG; exact hF i G hG e
    · refine ⟨M, a, F, Function.update E M (E M ++ [Sum.inr b]), ?_, hch, fun g e => ?_, hF⟩
      · rw [hW]
        rcases M with _ | M
        · simp [body]
        · have hb : body a F E M =
              body a F (Function.update E (M + 1) (E (M + 1) ++ [Sum.inr b])) M :=
            body_congr M (fun _ _ => rfl) (fun _ _ => rfl)
              (fun g hg => (Function.update_of_ne (show g ≠ M + 1 by omega) _ _).symm)
          simp only [body]
          rw [← hb, Function.update_self]
          simp
      · by_cases hg : g = M
        · subst hg; simp [hE g e]
        · rw [Function.update_of_ne hg]; exact hE g e

/-- The letters `a 0, …, a (M - 1)` of the chunks occur in this order. -/
theorem map_range_sublist_body (a : ℕ → A) (F : ℕ → List (List (A ⊕ B)))
    (E : ℕ → List (A ⊕ B)) (M : ℕ) :
    ((List.range M).map (Sum.inl ∘ a)) <+ body a F E M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.map_append, body]
    refine ih.append ?_
    simp only [List.map_cons, List.map_nil, Function.comp_apply, List.singleton_sublist]
    cases F M <;> simp [chunkWord]

theorem isChain_map_range {a : ℕ → A} {M : ℕ} (h : ∀ i, i + 1 < M → a i ≠ a (i + 1)) :
    ((List.range M).map a).IsChain (· ≠ ·) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  simpa using h i hi

end Decomposition

/-! ### Claim 1 -/

section Claim1

variable {A : Type*} [DecidableEq A] [Fintype A]

/-- Sum of the alternation counts over the ordered pairs of distinct letters. -/
def altSum (c : List A) : ℕ := ∑ p ∈ (Finset.univ : Finset A).offDiag, altCount p.1 p.2 c

theorem length_le_altSum {c : List A} (hch : c.IsChain (· ≠ ·)) : c.length ≤ altSum c + 1 := by
  induction c with
  | nil => simp
  | cons z l ih =>
    rcases l with _ | ⟨w, l⟩
    · simp
    · have hzw := (List.isChain_cons_cons.1 hch).1
      have := ih hch.tail
      have hlt : altSum (w :: l) < altSum (z :: w :: l) := by
        refine Finset.sum_lt_sum (fun p _ => altCount_le_cons _ _ _ _) ⟨(z, w), ?_, ?_⟩
        · simp [hzw]
        · simp only [altCount, ite_true, Ne.symm hzw, ite_false]
          omega
      simp only [List.length_cons] at this ⊢
      omega

/-- **Claim 1 of arXiv:2205.04776** (counting form): a word in which consecutive letters differ
and no two distinct letters alternate more than `D` times has at most `n (n - 1) D + 1` letters,
for an alphabet of `n` letters. -/
theorem length_le_of_altCount_le {c : List A} (hch : c.IsChain (· ≠ ·)) {D : ℕ}
    (hD : ∀ x y, x ≠ y → altCount x y c ≤ D) :
    c.length ≤ (Fintype.card A * Fintype.card A - Fintype.card A) * D + 1 := by
  have h1 := length_le_altSum hch
  have h2 : altSum c ≤ (Finset.univ : Finset A).offDiag.card * D := by
    calc altSum c ≤ ∑ _p ∈ (Finset.univ : Finset A).offDiag, D :=
          Finset.sum_le_sum fun p hp => hD _ _ (Finset.mem_offDiag.1 hp).2.2
      _ = (Finset.univ : Finset A).offDiag.card * D := by rw [Finset.sum_const]; simp
  rw [Finset.offDiag_card, Finset.card_univ] at h2
  omega

end Claim1

/-! ### Insertion patterns -/

section Patterns

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/- Counting letters of `A ⊕ B` through decidable equality, as in the lemmas on general
alphabets. -/
attribute [local instance high] instBEqOfDecidableEq

variable (a : ℕ → A) (F : ℕ → List (List (A ⊕ B))) (E : ℕ → List (A ⊕ B))

/-- The number of words inserted into chunk `i` that contain `b`. -/
def cnt (b : B) (i : ℕ) : ℕ := cntIn (Sum.inr b) (F i)

/-- The insertion pattern of `b` in `E₀ D₀ ⋯ D_{M-1} E_M`: `inl g` for the words `E_g`
containing `b`, and `inr (i, t)` for `t` below the number, capped at `d + 1`, of words inserted
into chunk `i` that contain `b`. -/
def prof (d : ℕ) (b : B) : ℕ → Finset (ℕ ⊕ ℕ × ℕ)
  | 0 => if Sum.inr b ∈ E 0 then {Sum.inl 0} else ∅
  | M + 1 => prof d b M ∪ (Finset.range (min (d + 1) (cnt F b M))).image (fun t => Sum.inr (M, t))
      ∪ if Sum.inr b ∈ E (M + 1) then {Sum.inl (M + 1)} else ∅

/-- The number of segments `E_g`, `D_i` of `E₀ D₀ ⋯ D_{M-1} E_M` containing `b`. -/
def nb (b : B) : ℕ → ℕ
  | 0 => if Sum.inr b ∈ E 0 then 1 else 0
  | M + 1 => nb b M + (if 0 < cnt F b M then 1 else 0) + if Sum.inr b ∈ E (M + 1) then 1 else 0

variable {a F E}

theorem mem_prof_inl {d : ℕ} {b : B} {M g : ℕ} :
    Sum.inl g ∈ prof F E d b M ↔ g ≤ M ∧ Sum.inr b ∈ E g := by
  induction M with
  | zero =>
    simp only [prof]
    split <;> simp_all
  | succ M ih =>
    simp only [prof, Finset.mem_union, ih, Finset.mem_image, reduceCtorEq, and_false,
      exists_false, or_false]
    split
    · simp only [Finset.mem_singleton, Sum.inl.injEq]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨le_rfl, by assumption⟩
      · rintro ⟨h1, h2⟩
        by_cases hg : g = M + 1
        · exact Or.inr hg
        · exact Or.inl ⟨by omega, h2⟩
    · simp only [Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hg
        have : g = M + 1 := by omega
        subst this
        contradiction

theorem mem_prof_inr {d : ℕ} {b : B} {M i t : ℕ} :
    Sum.inr (i, t) ∈ prof F E d b M ↔ i < M ∧ t < min (d + 1) (cnt F b i) := by
  induction M with
  | zero =>
    simp only [prof]
    split <;> simp
  | succ M ih =>
    simp only [prof, Finset.mem_union, ih, Finset.mem_image, Finset.mem_range, Sum.inr.injEq,
      Prod.mk.injEq]
    have : Sum.inr (i, t) ∉ (if Sum.inr b ∈ E (M + 1) then {Sum.inl (M + 1)} else
        (∅ : Finset (ℕ ⊕ ℕ × ℕ))) := by
      split <;> simp
    simp only [this, or_false]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨t', h1, rfl, rfl⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩
      by_cases hi : i = M
      · subst hi; exact Or.inr ⟨t, h2, rfl, rfl⟩
      · exact Or.inl ⟨by omega, h2⟩

theorem card_prof_le (d : ℕ) (b : B) (M : ℕ) : (prof F E d b M).card ≤ (d + 1) * nb F E b M := by
  induction M with
  | zero => simp only [prof, nb]; split <;> simp
  | succ M ih =>
    simp only [prof, nb]
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
    have h1 : ((Finset.range (min (d + 1) (cnt F b M))).image
        (fun t => (Sum.inr (M, t) : ℕ ⊕ ℕ × ℕ))).card ≤
          (d + 1) * if 0 < cnt F b M then 1 else 0 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_range]
      split
      · simp
      · have : cnt F b M = 0 := by omega
        simp [this]
    have h2 : (if Sum.inr b ∈ E (M + 1) then {Sum.inl (M + 1)} else
        (∅ : Finset (ℕ ⊕ ℕ × ℕ))).card ≤ (d + 1) * if Sum.inr b ∈ E (M + 1) then 1 else 0 := by
      split <;> simp
    rw [Nat.mul_add, Nat.mul_add]
    omega

/-- The patterns lie in a fixed set with `(M₀ + 1) + M₀ (d + 1)` elements. -/
theorem prof_subset {d M₀ : ℕ} (b : B) {M : ℕ} (hM : M ≤ M₀) :
    prof F E d b M ⊆ (Finset.range (M₀ + 1)).disjSum (Finset.range M₀ ×ˢ Finset.range (d + 1)) := by
  rintro (g | ⟨i, t⟩) h
  · rw [mem_prof_inl] at h
    simp only [Finset.inl_mem_disjSum, Finset.mem_range]
    omega
  · rw [mem_prof_inr] at h
    simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_range]
    omega

theorem nb_congr {b b' : B} {M : ℕ} (hE : ∀ g ≤ M, (Sum.inr b ∈ E g ↔ Sum.inr b' ∈ E g))
    (hF : ∀ i < M, (0 < cnt F b i ↔ 0 < cnt F b' i)) : nb F E b M = nb F E b' M := by
  induction M with
  | zero => simp only [nb, hE 0 le_rfl]
  | succ M ih =>
    simp only [nb, hE (M + 1) le_rfl, hF M (by omega),
      ih (fun g hg => hE g (by omega)) (fun i hi => hF i (by omega))]

/-- Appending a segment that contains both letters lengthens alternating subwords by one. -/
theorem alt_sublist_append {x y : A ⊕ B} {P S : List (A ⊕ B)} {N : ℕ} (p : Prop) [Decidable p]
    (hP : ∀ L ≤ N, alt x y L <+ P ∧ alt y x L <+ P) (hS : p → x ∈ S ∧ y ∈ S) :
    ∀ L ≤ N + if p then 1 else 0, alt x y L <+ P ++ S ∧ alt y x L <+ P ++ S := by
  intro L hL
  by_cases hLN : L ≤ N
  · exact ⟨(hP L hLN).1.trans (List.sublist_append_left _ _),
      (hP L hLN).2.trans (List.sublist_append_left _ _)⟩
  · by_cases hp : p
    · rw [ite_eq_left hp] at hL
      obtain ⟨hx, hy⟩ := hS hp
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      rw [alt_succ_right, alt_succ_right]
      have h := hP L' (by omega)
      constructor
      · exact h.1.append (List.singleton_sublist.2 (by split <;> assumption))
      · exact h.2.append (List.singleton_sublist.2 (by split <;> assumption))
    · rw [ite_eq_right hp] at hL; omega

/-- **Alternation of letters with the same segments** (Claim 5 of arXiv:2205.04776): if `b` and
`b'` lie in the same segments `E_g` and `D_i`, they alternate at least as often as the number of
these segments. -/
theorem alt_sublist_body {b b' : B} (M : ℕ) (hE : ∀ g ≤ M, (Sum.inr b ∈ E g ↔ Sum.inr b' ∈ E g))
    (hF : ∀ i < M, (0 < cnt F b i ↔ 0 < cnt F b' i)) :
    ∀ L ≤ nb F E b M, alt (Sum.inr b) (Sum.inr b') L <+ body a F E M ∧
      alt (Sum.inr b') (Sum.inr b) L <+ body a F E M := by
  induction M with
  | zero =>
    intro L hL
    simp only [nb] at hL
    rcases L with _ | L
    · simp
    · split at hL
      · have hL0 : L = 0 := by omega
        subst hL0
        have h' := (hE 0 le_rfl).1 (by assumption)
        simp only [alt_succ, alt_zero, body, List.singleton_sublist]
        exact ⟨by assumption, h'⟩
      · omega
  | succ M ih =>
    have ih' := ih (fun g hg => hE g (by omega)) (fun i hi => hF i (by omega))
    have hmem : ∀ c : B, (0 < cnt F c M ↔ Sum.inr c ∈ chunkWord (Sum.inl (a M)) (F M)) := by
      intro c
      rw [cnt, cntIn_pos, mem_chunkWord]
      simp
    have step1 := alt_sublist_append (S := chunkWord (Sum.inl (a M)) (F M)) (0 < cnt F b M) ih'
      fun h => ⟨(hmem b).1 h, (hmem b').1 ((hF M (by omega)).1 h)⟩
    have step2 := alt_sublist_append (S := E (M + 1)) (Sum.inr b ∈ E (M + 1)) step1
      fun h => ⟨h, (hE (M + 1) le_rfl).1 h⟩
    simpa only [body, nb, List.append_assoc] using step2

/-! ### Moving alternations to another letter -/

/-- Replace the letter `inr b` by `inr b'`. -/
def relabel (b b' : B) (z : A ⊕ B) : A ⊕ B := if z = Sum.inr b then Sum.inr b' else z

theorem relabel_inl (b b' : B) (c : A) : relabel b b' (Sum.inl c) = Sum.inl c := by
  simp [relabel]

theorem relabel_self (b b' : B) : relabel b b' (Sum.inr b : A ⊕ B) = Sum.inr b' := by
  simp [relabel]

theorem isChain_map_relabel {b b' : B} {c : A} {V : List (A ⊕ B)} (hch : V.IsChain (· ≠ ·))
    (hV : ∀ z ∈ V, z = Sum.inl c ∨ z = Sum.inr b) : (V.map (relabel b b')).IsChain (· ≠ ·) := by
  induction V with
  | nil => simp
  | cons u V ih =>
    rcases V with _ | ⟨v, V⟩
    · simp
    · have h := List.isChain_cons_cons.1 hch
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      refine ⟨?_, by simpa using ih h.2 fun z hz => hV z (List.mem_cons_of_mem _ hz)⟩
      rcases hV u (by simp) with rfl | rfl <;> rcases hV v (by simp) with rfl | rfl
      · exact absurd rfl h.1
      · simp [relabel_inl, relabel_self]
      · simp [relabel_inl, relabel_self]
      · exact absurd rfl h.1

theorem count_map_relabel {b b' : B} {c : A} {V : List (A ⊕ B)}
    (hV : ∀ z ∈ V, z = Sum.inl c ∨ z = Sum.inr b) :
    (V.map (relabel b b')).count (Sum.inr b') = V.count (Sum.inr b) := by
  induction V with
  | nil => simp
  | cons u V ih =>
    rw [List.map_cons, List.count_cons, List.count_cons,
      ih fun z hz => hV z (List.mem_cons_of_mem _ hz)]
    rcases hV u (by simp) with rfl | rfl
    · simp [relabel_inl]
    · simp [relabel_self]

theorem mem_map_relabel {b b' : B} {c : A} {V : List (A ⊕ B)}
    (hV : ∀ z ∈ V, z = Sum.inl c ∨ z = Sum.inr b) :
    ∀ z ∈ V.map (relabel b b'), z = Sum.inl c ∨ z = Sum.inr b' := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  rcases hV u hu with rfl | rfl
  · left; exact relabel_inl _ _ _
  · right; exact relabel_self _ _

/-- A subword of a segment without letters of `A`, alternating on `{inl c, inr b}`, moves to
`b'` if `b'` lies in the segment whenever `b` does. -/
theorem map_relabel_sublist_of_noA {b b' : B} {c : A} {V S : List (A ⊕ B)} (hS : ∀ e, Sum.inl e ∉ S)
    (hbS : Sum.inr b ∈ S → Sum.inr b' ∈ S) (hVS : V <+ S) (hch : V.IsChain (· ≠ ·))
    (hV : ∀ z ∈ V, z = Sum.inl c ∨ z = Sum.inr b) : V.map (relabel b b') <+ S := by
  have hall : ∀ z ∈ V, z = Sum.inr b := fun z hz =>
    (hV z hz).resolve_left fun h => hS c (h ▸ hVS.subset hz)
  rcases eq_nil_or_singleton_of_isChain hch hall with rfl | rfl
  · simp
  · simp only [List.map_cons, List.map_nil, relabel_self, List.singleton_sublist]
    exact hbS (hVS.subset (List.mem_singleton_self _))

/-- **Transfer of alternations** (the proof of Claim 3 of arXiv:2205.04776, "`σ` can be
recovered from the insertion pattern"): an alternating subword on `{inl c, inr b}` with at most
`L` copies of `inr b` can be relabeled to `inr b'` if `b'` lies in every word `E_g` that contains
`b`, and in at least `min L (number for b)` of the words inserted into each chunk. -/
theorem transfer_body {c : A} {b b' : B} {L : ℕ} (hEA : ∀ g e, Sum.inl e ∉ E g)
    (hFA : ∀ i, ∀ G ∈ F i, ∀ e, Sum.inl e ∉ G) (M : ℕ)
    (hEb : ∀ g ≤ M, Sum.inr b ∈ E g → Sum.inr b' ∈ E g)
    (hFb : ∀ i < M, min L (cnt F b i) ≤ cnt F b' i) :
    ∀ V : List (A ⊕ B), V <+ body a F E M → V.IsChain (· ≠ ·) →
      (∀ z ∈ V, z = Sum.inl c ∨ z = Sum.inr b) → V.count (Sum.inr b) ≤ L →
        V.map (relabel b b') <+ body a F E M := by
  induction M with
  | zero =>
    intro V hV hch hl _
    exact map_relabel_sublist_of_noA (hEA 0) (hEb 0 le_rfl) hV hch hl
  | succ M ih =>
    intro V hV hch hl hL
    rw [body, List.sublist_append_iff] at hV
    obtain ⟨V1, V', rfl, h1, h'⟩ := hV
    obtain ⟨V3, V4, rfl, h3, h4⟩ := List.sublist_append_iff.1 h'
    have hl1 : ∀ z ∈ V1, z = Sum.inl c ∨ z = Sum.inr b := fun z hz => hl z (by simp [hz])
    have hl3 : ∀ z ∈ V3, z = Sum.inl c ∨ z = Sum.inr b := fun z hz => hl z (by simp [hz])
    have hl4 : ∀ z ∈ V4, z = Sum.inl c ∨ z = Sum.inr b := fun z hz => hl z (by simp [hz])
    have hch1 : V1.IsChain (· ≠ ·) := hch.left_of_append
    have hch3 : V3.IsChain (· ≠ ·) := hch.right_of_append.left_of_append
    have hch4 : V4.IsChain (· ≠ ·) := hch.right_of_append.right_of_append
    have hc1 : V1.count (Sum.inr b) ≤ L := le_trans (by simp only [List.count_append]; omega) hL
    have hc3 : V3.count (Sum.inr b) ≤ L := le_trans (by simp only [List.count_append]; omega) hL
    rw [List.map_append, List.map_append, body]
    refine (ih (fun g hg => hEb g (by omega)) (fun i hi => hFb i (by omega)) V1 h1 hch1 hl1
      hc1).append (List.Sublist.append ?_
        (map_relabel_sublist_of_noA (hEA _) (hEb _ le_rfl) h4 hch4 hl4))
    have hFM : ∀ G ∈ F M, Sum.inl c ∉ G := fun G hG => hFA M G hG c
    by_cases hac : a M = c
    · rw [hac] at h3 ⊢
      have hcb : (Sum.inl c : A ⊕ B) ≠ Sum.inr b := by simp
      have hcb' : (Sum.inl c : A ⊕ B) ≠ Sum.inr b' := by simp
      have hcnt := (sublist_chunkWord_iff hcb hFM hch3 hl3).1 h3
      refine (sublist_chunkWord_iff hcb' hFM (isChain_map_relabel hch3 hl3)
        (mem_map_relabel hl3)).2 ?_
      rw [count_map_relabel hl3]
      have := hFb M (by omega)
      simp only [cnt] at this hcnt
      omega
    · have hall : ∀ z ∈ V3, z = Sum.inr b := fun z hz => (hl3 z hz).resolve_left fun h => by
        have := h3.subset hz
        rw [h, mem_chunkWord] at this
        rcases this with h' | ⟨G, hG, h'⟩
        · exact hac (Sum.inl.inj h').symm
        · exact hFM G hG h'
      rcases eq_nil_or_singleton_of_isChain hch3 hall with rfl | rfl
      · simp
      · simp only [List.map_cons, List.map_nil, relabel_self, List.singleton_sublist]
        have hb : 0 < cnt F b M := by
          have := h3.subset (List.mem_singleton_self _)
          rw [mem_chunkWord] at this
          rcases this with h' | ⟨G, hG, h'⟩
          · simp at h'
          · exact cntIn_pos.2 ⟨G, hG, h'⟩
        have hL1 : 1 ≤ L := le_trans (by simp only [List.count_append]; simp; omega) hL
        have := hFb M (by omega)
        have hb' : 0 < cnt F b' M := by omega
        obtain ⟨G, hG, h'⟩ := cntIn_pos.1 hb'
        exact mem_chunkWord.2 (Or.inr ⟨G, hG, h'⟩)

end Patterns

end ColorfulWords
