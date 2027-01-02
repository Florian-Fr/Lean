import SphericalRips.RipsSevenCode
import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum

/-!
# Seven-point stressed supports: soundness of the finite search

The hypotheses `Hyp τ` on a set `τ` of triangles of `Fin 7` are the combinatorial facts that the
proof of Proposition `prop:seven` derives from the balancing polytope `P(S)` of a seven-point
stressed support (the triangles are the complements of the vertex supports of `P(S)`, i.e. the
triangles of the dual sphere `K`):
* `card`: triangles have three vertices;
* `le_two`, `two`: an edge of a triangle lies in exactly two triangles (edges of `P(S)` are
  segments, Lemma `lem:band`);
* `deg`: a vertex lies in at most five triangles (two-faces of `P(S)` have at most five
  vertices, Theorem `thm:pent`);
* `cone`: every point `x` has a triangle avoiding it whose three neighbours avoid it (the vertex
  of `P(S)` formed by `x` and three tight neighbours, with Lemma `lem:cone`), i.e. no vertex has
  the forbidden property.

`Concl τ` is the labelling of Table `tab:stackedoct`: for every point `x` and every triangle `T`
as in `cone`, the points that the manuscript reads off as tight to `x` avoid `T`.
`Safe I X` says that every `τ` satisfying `Hyp` and compatible with the partial state `(I, X)`
satisfies `Concl`; `safe_search`, `safe_starSearch` and `concl_of_rootOK` prove the soundness
of the searches of `RipsSevenCode`, and `safe_of_perm` the invariance under relabelling.
-/

namespace SphericalRips.SevenComb

open Finset

/-! ## Bits -/

theorem testBit_orFold (p : ℕ → Bool) (g : ℕ → ℕ) (l : List ℕ) (a k : ℕ) :
    (orFold p g l a).testBit k = true ↔ a.testBit k = true ∨ ∃ j ∈ l, p j = true ∧ g j = k := by
  induction l generalizing a with
  | nil => simp [orFold]
  | cons j l ih =>
    simp only [orFold]
    rw [ih]
    by_cases h : p j = true
    · simp only [h, ↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h1 | h1) | ⟨i, hi, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨j, Or.inl rfl, h, h1⟩
        · exact Or.inr ⟨i, Or.inr hi, h2⟩
      · rintro (h1 | ⟨i, hi | hi, h2⟩)
        · exact Or.inl (Or.inl h1)
        · subst hi; exact Or.inl (Or.inr h2.2)
        · exact Or.inr ⟨i, hi, h2⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h1 | ⟨i, hi, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨i, Or.inr hi, h2⟩
      · rintro (h1 | ⟨i, hi | hi, h2⟩)
        · exact Or.inl h1
        · subst hi; exact absurd h2.1 h
        · exact Or.inr ⟨i, hi, h2⟩

theorem orFold_lt (p : ℕ → Bool) (g : ℕ → ℕ) (l : List ℕ) (a : ℕ) (ha : a < 2 ^ 7)
    (hg : ∀ j ∈ l, g j < 7) : orFold p g l a < 2 ^ 7 := by
  induction l generalizing a with
  | nil => exact ha
  | cons j l ih =>
    simp only [orFold]
    refine ih _ ?_ (fun i hi => hg i (List.mem_cons_of_mem _ hi))
    split_ifs
    · exact Nat.or_lt_two_pow ha (Nat.pow_lt_pow_right (by norm_num) (hg j (by simp)))
    · exact ha

theorem testBit_addBits {X : ℕ} {l : List ℕ} {k : ℕ} :
    (addBits X l).testBit k = true ↔ X.testBit k = true ∨ k ∈ l := by
  rw [addBits, testBit_orFold]; simp

theorem testBit_or_two_pow {I c k : ℕ} :
    (I ||| 2 ^ c).testBit k = true ↔ I.testBit k = true ∨ k = c := by
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  exact or_congr Iff.rfl eq_comm

theorem testBit_of_lt {c k : ℕ} (hc : c < 2 ^ 7) (hk : 7 ≤ k) : c.testBit k = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hk))

theorem dec_inj {c d : ℕ} (hc : c < 2 ^ 7) (hd : d < 2 ^ 7) (h : dec c = dec d) : c = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · have e : (⟨i, hi⟩ : Fin 7) ∈ dec c ↔ (⟨i, hi⟩ : Fin 7) ∈ dec d := by rw [h]
    simp only [mem_dec] at e
    cases hc' : c.testBit i <;> cases hd' : d.testBit i <;> simp_all
  · rw [testBit_of_lt hc (by omega), testBit_of_lt hd (by omega)]

theorem dec_tc (a b c : Fin 7) : dec (tc a b c) = {a, b, c} := by
  ext v
  simp only [mem_dec, tc, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, mem_insert, mem_singleton, Fin.ext_iff]
  omega

theorem exists_code {T : Finset (Fin 7)} (hT : T.card = 3) : ∃ c ∈ allTris, dec c = T := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  exact ⟨tc a b c, tc_mem a b c hab hac hbc, dec_tc a b c⟩

theorem dec_nb {c : ℕ} {j x : Fin 7} (hj : c.testBit j = true) (hx : c.testBit x = false) :
    dec (nb c j x) = insert x ((dec c).erase j) := by
  ext v
  simp only [mem_dec, nb, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, mem_insert,
    mem_erase, Bool.or_eq_true]
  by_cases hvx : v = x
  · subst hvx; simp
  by_cases hvj : v = j
  · subst hvj
    have : ¬ (x : ℕ) = v := fun e => hvx (Fin.ext e.symm)
    simp [hj, this, hvx]
  · have h1 : (j : ℕ) ≠ v := fun e => hvj (Fin.ext e.symm)
    have h2 : (x : ℕ) ≠ v := fun e => hvx (Fin.ext e.symm)
    simp [h1, h2, hvx, hvj]

/-! ## Lists -/

theorem exists_inj_of_le_countP {l : List ℕ} (hl : l.Nodup) {p : ℕ → Bool} {n : ℕ}
    (h : n ≤ l.countP p) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ i, f i ∈ l ∧ p (f i) = true := by
  rw [List.countP_eq_length_filter] at h
  have hnd : (l.filter p).Nodup := hl.filter p
  refine ⟨fun i => (l.filter p).get ⟨i, lt_of_lt_of_le i.2 h⟩, ?_, fun i => ?_⟩
  · intro i j hij
    have := List.nodup_iff_injective_get.mp hnd hij
    exact Fin.ext (by simpa using this)
  · have := List.get_mem (l.filter p) ⟨i, lt_of_lt_of_le i.2 h⟩
    exact List.mem_filter.mp this

theorem eq_of_countP_eq_one {l : List ℕ} {p : ℕ → Bool} (h : l.countP p = 1)
    {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) (px : p x = true) (py : p y = true) : x = y := by
  by_contra hxy
  have hs : [x, y].Subperm l :=
    List.subperm_of_subset (by simp [hxy]) (by
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption)
  have := hs.countP_le p
  simp [px, py] at this
  omega

/-! ## Hypotheses, conclusion, safe states -/

/-- The triangle `T` avoids `x`, and so do its three neighbours. -/
def InA (τ : Finset (Fin 7) → Prop) (x : Fin 7) (T : Finset (Fin 7)) : Prop :=
  τ T ∧ x ∉ T ∧ ∀ j ∈ T, ¬ τ (insert x (T.erase j))

/-- The combinatorial hypotheses on the triangles of the dual sphere (module docstring). -/
structure Hyp (τ : Finset (Fin 7) → Prop) : Prop where
  card : ∀ T, τ T → T.card = 3
  le_two : ∀ a b : Fin 7, a ≠ b → ∀ T₁ T₂ T₃, τ T₁ → τ T₂ → τ T₃ → a ∈ T₁ → b ∈ T₁ →
    a ∈ T₂ → b ∈ T₂ → a ∈ T₃ → b ∈ T₃ → T₁ = T₂ ∨ T₁ = T₃ ∨ T₂ = T₃
  two : ∀ T, τ T → ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ T', τ T' ∧ a ∈ T' ∧ b ∈ T' ∧ T' ≠ T
  deg : ∀ v : Fin 7, ∀ f : Fin 6 → Finset (Fin 7), Function.Injective f →
    (∀ i, τ (f i) ∧ v ∈ f i) → False
  cone : ∀ x, ∃ T, InA τ x T

/-- The labelling of Table `tab:stackedoct` (`.inl i = uᵢ`, `.inr (.inl i) = vᵢ`,
`.inr (.inr ()) = z`): for `x = uᵢ` the other `uₖ`, and for `x = vᵢ` the point `z` and the `uₖ`,
`k ≠ i`, avoid every triangle as in `cone`. -/
def Concl (τ : Finset (Fin 7) → Prop) : Prop :=
  ∃ L : Fin 3 ⊕ (Fin 3 ⊕ Unit) → Fin 7, Function.Injective L ∧ ∀ x T, InA τ x T →
    (∀ i k, i ≠ k → x = L (.inl i) → L (.inl k) ∉ T) ∧
    (∀ i k, i ≠ k → x = L (.inr (.inl i)) → L (.inl k) ∉ T ∧ L (.inr (.inr ())) ∉ T)

def InvI (τ : Finset (Fin 7) → Prop) (I : ℕ) : Prop :=
  ∀ c ∈ allTris, I.testBit c = true → τ (dec c)

def InvX (τ : Finset (Fin 7) → Prop) (X : ℕ) : Prop :=
  ∀ c ∈ allTris, X.testBit c = true → ¬ τ (dec c)

/-- Every `τ` with `Hyp τ`, containing the triangles of `I` and none of `X`, has `Concl τ`. -/
def Safe (I X : ℕ) : Prop := ∀ τ, Hyp τ → InvI τ I → InvX τ X → Concl τ

theorem Safe.mono {I X X' : ℕ} (h : Safe I X) (hX : ∀ c, X.testBit c = true → X'.testBit c = true) :
    Safe I X' := fun τ hH hI hX' => h τ hH hI fun c hc hb => hX' c hc (hX c hb)

variable {τ : Finset (Fin 7) → Prop}

theorem Hyp.not_three (hH : Hyp τ) {a b : Fin 7} (hab : a ≠ b) {c₁ c₂ c₃ : ℕ}
    (h₁ : c₁ ∈ allTris) (h₂ : c₂ ∈ allTris) (h₃ : c₃ ∈ allTris) (d₁₂ : c₁ ≠ c₂) (d₁₃ : c₁ ≠ c₃)
    (d₂₃ : c₂ ≠ c₃) (t₁ : τ (dec c₁)) (t₂ : τ (dec c₂)) (t₃ : τ (dec c₃))
    (a₁ : a ∈ dec c₁) (b₁ : b ∈ dec c₁) (a₂ : a ∈ dec c₂) (b₂ : b ∈ dec c₂)
    (a₃ : a ∈ dec c₃) (b₃ : b ∈ dec c₃) : False := by
  have l₁ := allTris_lt _ h₁; have l₂ := allTris_lt _ h₂; have l₃ := allTris_lt _ h₃
  rcases hH.le_two a b hab _ _ _ t₁ t₂ t₃ a₁ b₁ a₂ b₂ a₃ b₃ with e | e | e
  · exact d₁₂ (dec_inj l₁ l₂ e)
  · exact d₁₃ (dec_inj l₁ l₃ e)
  · exact d₂₃ (dec_inj l₂ l₃ e)

/-! ## Pruning and branching -/

theorem safe_of_bad {I X : ℕ} (hb : bad I = true) : Safe I X := by
  intro τ hH hI _
  exfalso
  simp only [bad, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨e, he, h3⟩ | ⟨e, he, h6⟩
  · obtain ⟨ha, hb, hab, hnd, hmem, -⟩ := edgeTab_spec e he
    obtain ⟨f, hf, hfm⟩ := exists_inj_of_le_countP hnd h3
    have hne : ∀ i j : Fin 3, i ≠ j → f i ≠ f j := fun i j h e => h (hf e)
    have m := fun i => hmem _ (hfm i).1
    have t := fun i => hI _ (m i).1 (hfm i).2
    exact hH.not_three (a := ⟨e.1, ha⟩) (b := ⟨e.2.1, hb⟩) (fun h => hab (congrArg Fin.val h))
      (m 0).1 (m 1).1 (m 2).1 (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
      (t 0) (t 1) (t 2) (mem_dec.mpr (m 0).2.1) (mem_dec.mpr (m 0).2.2)
      (mem_dec.mpr (m 1).2.1) (mem_dec.mpr (m 1).2.2) (mem_dec.mpr (m 2).2.1)
      (mem_dec.mpr (m 2).2.2)
  · obtain ⟨hv, hnd, hmem⟩ := vertTab_spec e he
    obtain ⟨f, hf, hfm⟩ := exists_inj_of_le_countP hnd h6
    refine hH.deg ⟨e.1, hv⟩ (fun i => dec (f i)) (fun i j h => hf ?_) (fun i => ?_)
    · exact dec_inj (allTris_lt _ (hmem _ (hfm i).1).1) (allTris_lt _ (hmem _ (hfm j).1).1) h
    · exact ⟨hI _ (hmem _ (hfm i).1).1 (hfm i).2, mem_dec.mpr (hmem _ (hfm i).1).2⟩

/-- One node of a search is sound if its children and its leaf test are. -/
theorem safe_step {sel : ℕ × ℕ × List ℕ → Bool} {leaf F : ℕ → ℕ → Bool} {I X : ℕ}
    (hF : ∀ I' X', F I' X' = true → Safe I' X') (hleaf : leaf I X = true → Safe I X)
    (h : step sel leaf F I X = true) : Safe I X := by
  unfold step at h
  rcases Bool.or_eq_true _ _ ▸ h with hb | h
  · exact safe_of_bad hb
  split at h
  · rename_i e he
    have heT := List.mem_of_find?_eq_some he
    have hsel := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at hsel
    obtain ⟨ha, hb, hab, hnd, hmem, hall⟩ := edgeTab_spec e heT
    set l := e.2.2
    intro τ hH hI hX
    obtain ⟨c₀, hc₀l, hc₀I⟩ := List.countP_pos_iff.mp (by rw [← cnt, hsel.1]; norm_num)
    have hc₀ := hmem c₀ hc₀l
    have t₀ := hI c₀ hc₀.1 hc₀I
    have hab' : (⟨e.1, ha⟩ : Fin 7) ≠ ⟨e.2.1, hb⟩ := fun h => hab (congrArg Fin.val h)
    obtain ⟨T', hT', haT', hbT', hne⟩ := hH.two _ t₀ _ (mem_dec.mpr hc₀.2.1) _
      (mem_dec.mpr hc₀.2.2) hab'
    obtain ⟨c', hc', rfl⟩ := exists_code (hH.card _ hT')
    have hc'l : c' ∈ l := hall c' hc' (mem_dec.mp haT') (mem_dec.mp hbT')
    have hc'0 : c' ≠ c₀ := fun e => hne (by rw [e])
    have hc'I : I.testBit c' = false := by
      by_contra hc
      exact hc'0 (eq_of_countP_eq_one hsel.1 hc'l hc₀l (by simpa using hc) hc₀I)
    have hc'X : X.testBit c' = false := by
      by_contra hc; exact hX c' hc' (by simpa using hc) hT'
    have hch := List.all_eq_true.mp h c' (List.mem_filter.mpr ⟨hc'l, by simp [hc'I, hc'X]⟩)
    refine hF _ _ hch τ hH (fun d hd hbit => ?_) (fun d hd hbit => ?_)
    · rcases testBit_or_two_pow.mp hbit with h' | rfl
      · exact hI d hd h'
      · exact hT'
    · rcases testBit_addBits.mp hbit with h' | h'
      · exact hX d hd h'
      · have hnd' := hnd.filter (fun d => !I.testBit d)
        obtain ⟨hdc', hdl⟩ := (hnd'.mem_erase_iff).mp h'
        obtain ⟨hdl, hdI⟩ := List.mem_filter.mp hdl
        simp only [Bool.not_eq_true'] at hdI
        intro td
        have hd' := hmem d hdl
        refine hH.not_three hab' hc₀.1 hc' hd (Ne.symm hc'0) ?_ (Ne.symm hdc') t₀ hT' td
          (mem_dec.mpr hc₀.2.1) (mem_dec.mpr hc₀.2.2) haT' hbT' (mem_dec.mpr hd'.2.1)
          (mem_dec.mpr hd'.2.2)
        rintro rfl; rw [hc₀I] at hdI; exact Bool.noConfusion hdI
  · exact hleaf h

theorem safe_leafBr {F : ℕ → ℕ → Bool} {I : ℕ} (hF : ∀ I' X', F I' X' = true → Safe I' X') :
    ∀ (L : List ℕ) (X : ℕ), leafBr F I X L = true → Hyp τ → InvI τ I → InvX τ X →
      (∀ c ∈ L, c ∈ allTris) → (∃ c ∈ L, τ (dec c)) → Concl τ := by
  intro L
  induction L with
  | nil => intro X _ _ _ _ _ h; simp at h
  | cons c cs ih =>
    intro X h hH hI hX hL hex
    simp only [leafBr, Bool.and_eq_true] at h
    by_cases hc : τ (dec c)
    · refine hF _ _ h.1 τ hH (fun d hd hbit => ?_) hX
      rcases testBit_or_two_pow.mp hbit with h' | rfl
      · exact hI d hd h'
      · exact hc
    · refine ih _ h.2 hH hI (fun d hd hbit => ?_) (fun d hd => hL d (List.mem_cons_of_mem _ hd))
        ?_
      · rcases testBit_or_two_pow.mp hbit with h' | rfl
        · exact hX d hd h'
        · exact hc
      · obtain ⟨d, hd, hτ⟩ := hex
        rcases List.mem_cons.mp hd with rfl | hd
        · exact absurd hτ hc
        · exact ⟨d, hd, hτ⟩

/-! ## The test at a leaf -/

theorem inA_of_InA (hH : Hyp τ) {I : ℕ} (hI : InvI τ I)
    (hall : ∀ c ∈ allTris, τ (dec c) → I.testBit c = true) {x : Fin 7} {T : Finset (Fin 7)}
    (h : InA τ x T) : ∃ c ∈ allTris, dec c = T ∧ inA I x c = true := by
  obtain ⟨c, hc, rfl⟩ := exists_code (hH.card _ h.1)
  refine ⟨c, hc, rfl, ?_⟩
  have hx : c.testBit x = false := by
    by_contra hb; exact h.2.1 (mem_dec.mpr (by simpa using hb))
  simp only [inA, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  refine ⟨⟨hall c hc h.1, hx⟩, fun d hd => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
  obtain ⟨hjv, hjc⟩ := List.mem_filter.mp hj
  have hj7 : j < 7 := by simp [verts] at hjv; omega
  have hmem := nb_mem c hc ⟨j, hj7⟩ x hjc hx
  by_contra hb
  have := hI _ hmem (by simpa using hb)
  rw [dec_nb (j := ⟨j, hj7⟩) hjc hx] at this
  exact h.2.2 ⟨j, hj7⟩ (mem_dec.mpr hjc) this

theorem concl_of_leafOK (hH : Hyp τ) {I : ℕ} (hI : InvI τ I)
    (hall : ∀ c ∈ allTris, τ (dec c) → I.testBit c = true) (h : leafOK I = true) : Concl τ := by
  have hA : verts.all (hasA I) = true := by
    refine List.all_eq_true.mpr fun x hx => ?_
    have hx7 : x < 7 := by simp [verts] at hx; omega
    obtain ⟨T, hT⟩ := hH.cone ⟨x, hx7⟩
    obtain ⟨c, hc, -, hin⟩ := inA_of_InA hH hI hall hT
    exact List.any_eq_true.mpr ⟨c, hc, hin⟩
  simp only [leafOK, hA, Bool.not_true, Bool.false_or, labOK, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hinj, hlt⟩, hgood⟩ := h
  set L := lab I
  refine ⟨fun p => ⟨L.f p, hlt p⟩, fun p q e => hinj p q (congrArg Fin.val e), ?_⟩
  intro x T hT
  obtain ⟨c, hc, rfl, hin⟩ := inA_of_InA hH hI hall hT
  have hg : GoodAt L x c := by
    rcases hgood x (verts_mem x) c hc with h' | h'
    · rw [hin] at h'; exact absurd h' (by decide)
    · simpa using h'
  refine ⟨fun i k hik hx hk => ?_, fun i k hik hx => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · have := hg.1 i k hik (congrArg Fin.val hx)
    rw [mem_dec] at hk; simp only [Lab.f, Sum.elim_inl] at hk; rw [hk] at this
    exact Bool.noConfusion this
  · have := (hg.2 i k hik (congrArg Fin.val hx)).1
    rw [mem_dec] at hk; simp only [Lab.f, Sum.elim_inl] at hk; rw [hk] at this
    exact Bool.noConfusion this
  · have := (hg.2 i k hik (congrArg Fin.val hx)).2
    rw [mem_dec] at hk; simp only [Lab.f, Sum.elim_inr] at hk; rw [hk] at this
    exact Bool.noConfusion this

theorem safe_leaf {F : ℕ → ℕ → Bool} (hF : ∀ I' X', F I' X' = true → Safe I' X') {I X : ℕ}
    (h : (leafOK I && leafBr F I X (rest I X)) = true) : Safe I X := by
  intro τ hH hI hX
  rw [Bool.and_eq_true] at h
  by_cases hall : ∀ c ∈ allTris, τ (dec c) → I.testBit c = true
  · exact concl_of_leafOK hH hI hall h.1
  · push Not at hall
    obtain ⟨c, hc, hτ, hnI⟩ := hall
    have hnX : X.testBit c = false := by
      by_contra hb; exact hX c hc (by simpa using hb) hτ
    refine safe_leafBr hF (rest I X) X h.2 hH hI hX (fun d hd => (List.mem_filter.mp hd).1)
      ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, hτ⟩
    simp only [Bool.not_eq_true] at hnI
    simp [hnI, hnX]

/-- **Soundness of `search`.** -/
theorem safe_search : ∀ f I X, search f I X = true → Safe I X := by
  intro f
  induction f with
  | zero => intro I X h; simp [search] at h
  | succ f ih =>
    intro I X h
    exact safe_step ih (safe_leaf ih) h

end SphericalRips.SevenComb
