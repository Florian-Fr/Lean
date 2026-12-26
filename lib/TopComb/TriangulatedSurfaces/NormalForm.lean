module

public import TopComb.TriangulatedSurfaces.WordMoves

/-!
# Normal forms of surface words

A surface word is a word in which every letter that occurs, occurs exactly twice, as `x` or as
`x⁻¹`. The polygon with this word is a closed surface.

* `TopComb.TriangulatedSurfaces.SurfaceType`, `TopComb.TriangulatedSurfaces.SurfaceType.word`: the
  normal forms `a a⁻¹` for the sphere, `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_g b_g a_g⁻¹ b_g⁻¹` for `g ≥ 1` handles
  and `a₁ a₁ ⋯ a_k a_k` for `k ≥ 1` crosscaps.
* `TopComb.TriangulatedSurfaces.IsSurfaceWord.exists_wordEquiv`: **the normal form of a surface
  word.** The polygon of every surface word that is not empty is homeomorphic to the polygon of a
  normal form. The normal form is orientable if and only if the word contains every letter `x`
  together with `x⁻¹`.

The proof collects handles and crosscaps one after the other at the beginning of the word. If the
rest of the word contains some `x` twice, this pair gives a crosscap. Otherwise it contains `x x⁻¹`,
which can be removed, or two pairs that separate each other, which give a handle. At the end the
handles are replaced by crosscaps if there is a crosscap.
-/

@[expose] public section

namespace TopComb.TriangulatedSurfaces

/-- A **surface word**: every letter that occurs, occurs exactly twice, with any exponents. -/
def IsSurfaceWord (u : List Letter) : Prop :=
  ∀ a ∈ u.map Prod.fst, (u.map Prod.fst).count a = 2

variable {u v W A B : List Letter} {x y : Letter} {a : ℕ}

theorem fresh_iff_count : Fresh a u ↔ (u.map Prod.fst).count a = 0 := by
  rw [List.count_eq_zero, List.mem_map]
  exact ⟨fun h ⟨x, hx, e⟩ => h x hx e, fun h x hx e => h ⟨x, hx, e⟩⟩

theorem isSurfaceWord_iff_count : IsSurfaceWord u ↔
    ∀ a, (u.map Prod.fst).count a = 0 ∨ (u.map Prod.fst).count a = 2 := by
  refine forall_congr' fun a => ?_
  rw [← List.count_pos_iff]
  omega

theorem IsSurfaceWord.of_perm (h : IsSurfaceWord u) (hp : (u.map Prod.fst).Perm (v.map Prod.fst)) :
    IsSurfaceWord v := by
  rw [isSurfaceWord_iff_count] at h ⊢
  exact fun a => hp.count_eq a ▸ h a

theorem perm_map_fst_invWord (u : List Letter) :
    ((invWord u).map Prod.fst).Perm (u.map Prod.fst) := by
  rw [invWord, List.map_reverse, List.map_map]
  exact List.reverse_perm _

theorem count_invWord (u : List Letter) (a : ℕ) :
    ((invWord u).map Prod.fst).count a = (u.map Prod.fst).count a :=
  (perm_map_fst_invWord u).count_eq a

/-! ### Pairs of sides -/

/-- The two occurrences of a letter in a surface word. -/
theorem IsSurfaceWord.fresh_of_eq (h : IsSurfaceWord W) {Q : List Letter} (hxy : y.1 = x.1)
    (hW : W = A ++ x :: (Q ++ y :: B)) : Fresh x.1 A ∧ Fresh x.1 Q ∧ Fresh x.1 B := by
  have h1 := h x.1 (List.mem_map_of_mem (by simp [hW]))
  simp only [hW, List.map_append, List.map_cons, List.count_append, List.count_cons, hxy,
    beq_self_eq_true, ite_true] at h1
  simp only [fresh_iff_count]
  omega

theorem IsSurfaceWord.exists_partner (h : IsSurfaceWord W) (hW : W = A ++ x :: B) :
    (∃ y ∈ A, y.1 = x.1) ∨ ∃ y ∈ B, y.1 = x.1 := by
  by_contra! h0
  have h1 := h x.1 (List.mem_map_of_mem (by simp [hW]))
  simp only [hW, List.map_append, List.map_cons, List.count_append, List.count_cons,
    beq_self_eq_true, ite_true, fresh_iff_count.1 h0.1, fresh_iff_count.1 h0.2] at h1
  omega

/-- A word contains some `x` twice, or `x x⁻¹`, or two pairs `x, x⁻¹` and `y, y⁻¹` that separate
each other. -/
def HasPairs (W : List Letter) : Prop :=
  (∃ A x Q B, W = A ++ x :: (Q ++ x :: B)) ∨ (∃ A x B, W = A ++ x :: Letter.inv x :: B) ∨
    ∃ A x P y Q R S, x.1 ≠ y.1 ∧
      W = A ++ x :: (P ++ y :: (Q ++ Letter.inv x :: (R ++ Letter.inv y :: S)))

theorem IsSurfaceWord.hasPairs_of_eq (h : IsSurfaceWord W) (n : ℕ) : ∀ A x Q B, Q.length = n →
    W = A ++ x :: (Q ++ Letter.inv x :: B) → HasPairs W := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A x Q B hn hW
    rcases Q with - | ⟨y, Q⟩
    · exact .inr (.inl ⟨A, x, B, by simpa using hW⟩)
    obtain ⟨hA, hQ, hB⟩ := h.fresh_of_eq (x := x) (y := Letter.inv x) (Q := y :: Q) rfl hW
    have hyx : y.1 ≠ x.1 := (fresh_cons.1 hQ).1
    have hW' : W = (A ++ [x]) ++ y :: (Q ++ Letter.inv x :: B) := by simpa using hW
    rcases h.exists_partner hW' with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
    · rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hz
        rcases Letter.eq_or_eq_inv hzy with rfl | rfl
        · exact .inl ⟨A₁, z, A₂ ++ [x], Q ++ Letter.inv x :: B, by simpa using hW⟩
        · exact .inr (.inr ⟨A₁, Letter.inv y, A₂, x, [], Q, B, hyx, by simpa using hW⟩)
      · rw [List.mem_singleton.1 hz] at hzy
        exact absurd hzy.symm hyx
    · rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem hz
        rcases Letter.eq_or_eq_inv hzy with rfl | rfl
        · exact .inl ⟨A ++ [x], z, Q₁, Q₂ ++ Letter.inv x :: B, by simpa using hW⟩
        · refine ih Q₁.length ?_ (A ++ [x]) y Q₁ (Q₂ ++ Letter.inv x :: B) rfl (by simpa using hW)
          simp only [List.length_cons, List.length_append] at hn
          omega
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hzy.symm hyx
        obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hz
        rcases Letter.eq_or_eq_inv hzy with rfl | rfl
        · exact .inl ⟨A ++ [x], z, Q ++ Letter.inv x :: B₁, B₂, by simpa using hW⟩
        · exact .inr (.inr ⟨A, x, [], y, Q, B₁, B₂, hyx.symm, by simpa using hW⟩)

theorem IsSurfaceWord.hasPairs (h : IsSurfaceWord W) (hW : W ≠ []) : HasPairs W := by
  rcases W with - | ⟨x, W⟩
  · exact absurd rfl hW
  rcases h.exists_partner (A := []) (B := W) rfl with ⟨y, hy, -⟩ | ⟨y, hy, hyx⟩
  · simp at hy
  · obtain ⟨Q, B, rfl⟩ := List.append_of_mem hy
    rcases Letter.eq_or_eq_inv hyx with rfl | rfl
    · exact .inl ⟨[], y, Q, B, rfl⟩
    · exact h.hasPairs_of_eq _ [] x Q B rfl rfl

/-! ### Handles and crosscaps -/

/-- A handle `x y x⁻¹ y⁻¹` or a crosscap `x x`. -/
inductive Block where
  /-- The word `x x`. -/
  | crosscap (x : Letter)
  /-- The word `x y x⁻¹ y⁻¹`. -/
  | handle (x y : Letter)

namespace Block

/-- The word of a handle or of a crosscap. -/
def word : Block → List Letter
  | crosscap x => [x, x]
  | handle x y => [x, y, Letter.inv x, Letter.inv y]

/-- The letters of a handle or of a crosscap. -/
def gens : Block → List Letter
  | crosscap x => [x]
  | handle x y => [x, y]

/-- Whether a block is a handle. -/
def isHandle : Block → Bool
  | crosscap _ => false
  | handle _ _ => true

/-- The inverse of a block. -/
def inv : Block → Block
  | crosscap x => crosscap (Letter.inv x)
  | handle x y => handle y x

end Block

/-- The word of a sequence of handles and crosscaps. -/
def blocksWord (N : List Block) : List Letter := N.flatMap Block.word

/-- The letters of a sequence of handles and crosscaps. -/
def blocksGens (N : List Block) : List Letter := N.flatMap Block.gens

/-- The inverse of a sequence of handles and crosscaps. -/
def invBlocks (N : List Block) : List Block := (N.map Block.inv).reverse

variable {M N : List Block} {b : Block}

@[simp] theorem blocksWord_nil : blocksWord [] = [] := rfl

@[simp] theorem blocksWord_cons : blocksWord (b :: N) = b.word ++ blocksWord N := rfl

@[simp] theorem blocksWord_append : blocksWord (M ++ N) = blocksWord M ++ blocksWord N := by
  simp [blocksWord]

@[simp] theorem blocksGens_nil : blocksGens [] = [] := rfl

@[simp] theorem blocksGens_cons : blocksGens (b :: N) = b.gens ++ blocksGens N := rfl

@[simp] theorem blocksGens_append : blocksGens (M ++ N) = blocksGens M ++ blocksGens N := by
  simp [blocksGens]

@[simp] theorem invBlocks_nil : invBlocks [] = [] := rfl

@[simp] theorem invBlocks_cons : invBlocks (b :: N) = invBlocks N ++ [b.inv] := by
  simp [invBlocks]

theorem blocksWord_ne_nil (h : N ≠ []) : blocksWord N ≠ [] := by
  rcases N with - | ⟨b, N⟩
  · exact absurd rfl h
  · cases b <;> simp [Block.word]

theorem blocksWord_invBlocks (N : List Block) :
    blocksWord (invBlocks N) = invWord (blocksWord N) := by
  induction N with
  | nil => rfl
  | cons b N ih => cases b <;> simp [ih, Block.word, Block.inv]

theorem count_blocksWord (N : List Block) (a : ℕ) :
    ((blocksWord N).map Prod.fst).count a = 2 * ((blocksGens N).map Prod.fst).count a := by
  induction N with
  | nil => rfl
  | cons b N ih =>
    cases b <;>
    · simp only [blocksWord_cons, blocksGens_cons, Block.word, Block.gens, List.map_append,
        List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil, ih,
        Letter.fst_inv]
      ring

theorem isSurfaceWord_blocksWord_iff :
    IsSurfaceWord (blocksWord N) ↔ ((blocksGens N).map Prod.fst).Nodup := by
  rw [isSurfaceWord_iff_count, List.nodup_iff_count_le_one]
  refine forall_congr' fun a => ?_
  rw [count_blocksWord]
  omega

/-- A sequence of handles and crosscaps with different letters contains no letter twice with the
same exponent if and only if there are no crosscaps. -/
theorem nodup_blocksWord_iff (h : ((blocksGens N).map Prod.fst).Nodup) :
    (blocksWord N).Nodup ↔ ∀ b ∈ N, b.isHandle = true := by
  induction N with
  | nil => simp
  | cons b N ih =>
    cases b with
    | crosscap x => simp [Block.word, Block.isHandle]
    | handle x y =>
      simp only [blocksGens_cons, Block.gens, List.cons_append, List.nil_append, List.map_cons,
        List.nodup_cons, List.mem_cons, not_or] at h
      obtain ⟨⟨hxy, hx⟩, hy, hN⟩ := h
      have key : ∀ z : Letter, z.1 ∉ (blocksGens N).map Prod.fst → z ∉ blocksWord N := by
        intro z hz hz'
        have h1 : 0 < ((blocksWord N).map Prod.fst).count z.1 :=
          List.count_pos_iff.2 (List.mem_map_of_mem hz')
        rw [count_blocksWord, List.count_eq_zero.2 hz] at h1
        omega
      have hxy' : x ≠ y := fun e => hxy (e ▸ rfl)
      have hxy'' : x ≠ Letter.inv y := fun e => hxy (by rw [e]; rfl)
      have hxy''' : y ≠ Letter.inv x := fun e => hxy (by rw [e]; rfl)
      have hinv : ∀ z : Letter, z ≠ Letter.inv z := fun z e => by
        have := congrArg Prod.snd e
        simp [Letter.inv] at this
      have hinv' : Letter.inv x ≠ Letter.inv y := fun e =>
        hxy (congrArg Prod.fst e : (Letter.inv x).1 = (Letter.inv y).1)
      rw [List.forall_mem_cons, ← ih hN]
      simp only [blocksWord_cons, Block.word, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or]
      exact ⟨fun h => ⟨rfl, h.2.2.2.2⟩, fun ⟨_, h⟩ => ⟨⟨hxy', hinv x, hxy'', key x hx⟩,
        ⟨hxy''', hinv y, key y hy⟩, ⟨hinv', key _ hx⟩, key _ hy, h⟩⟩

theorem fresh_blocksWord_iff : Fresh a (blocksWord N) ↔ Fresh a (blocksGens N) := by
  rw [fresh_iff_count, fresh_iff_count, count_blocksWord]
  omega

/-- The rest of a surface word that begins with handles and crosscaps. -/
theorem IsSurfaceWord.of_blocksWord_append (h : IsSurfaceWord (blocksWord N ++ W)) :
    IsSurfaceWord W ∧ ∀ x ∈ W, Fresh x.1 (blocksWord N) := by
  rw [isSurfaceWord_iff_count] at h
  simp only [List.map_append, List.count_append, count_blocksWord] at h
  refine ⟨isSurfaceWord_iff_count.2 fun a => ?_, fun x hx => ?_⟩
  · have := h a
    omega
  · have h1 := h x.1
    have h2 : 0 < (W.map Prod.fst).count x.1 := List.count_pos_iff.2 (List.mem_map_of_mem hx)
    rw [fresh_iff_count, count_blocksWord]
    omega

/-- **Reduction to handles and crosscaps.** The polygon of a word that consists of handles and
crosscaps and of a remaining part `W` is homeomorphic to the polygon of a word of handles and
crosscaps, or to that of `x x⁻¹`. -/
theorem exists_blocks (n : ℕ) : ∀ (W : List Letter) (N : List Block), W.length = n →
    IsSurfaceWord (blocksWord N ++ W) → blocksWord N ++ W ≠ [] →
    ∃ N', ((blocksGens N').map Prod.fst).Nodup ∧
      (N' ≠ [] ∧ WordEquiv (blocksWord N ++ W) (blocksWord N') ∨
        N' = [] ∧ ∃ x, WordEquiv (blocksWord N ++ W) [x, Letter.inv x]) ∧
      ((blocksWord N ++ W).Nodup ↔ ∀ b ∈ N', b.isHandle = true) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W N hn hS hne
  rcases eq_or_ne W [] with rfl | hW
  · simp only [List.append_nil] at hS hne ⊢
    have hS' := isSurfaceWord_blocksWord_iff.1 hS
    exact ⟨N, hS', .inl ⟨by rintro rfl; simp at hne, .refl _⟩, nodup_blocksWord_iff hS'⟩
  obtain ⟨hSW, hfr⟩ := hS.of_blocksWord_append
  rcases hSW.hasPairs hW with ⟨A, x, Q, B, rfl⟩ | ⟨A, x, B, rfl⟩ | ⟨A, x, P, y, Q, R, S, hxy, rfl⟩
  · -- a crosscap
    obtain ⟨hA, hQ, hB⟩ := hSW.fresh_of_eq (y := x) rfl rfl
    have hN := hfr x (by simp)
    have h1 : WordEquiv (blocksWord N ++ (A ++ x :: (Q ++ x :: B)))
        (x :: (Q ++ x :: (B ++ (blocksWord N ++ A)))) :=
      .of_rotate (blocksWord N ++ A) (x :: (Q ++ x :: B)) (by simp) (by simp)
    have h2 := WordEquiv.square (x := x) (Q := Q) (P := B ++ (blocksWord N ++ A)) hQ
      (by simp [hA, hB, hN])
    have h3 := WordEquiv.square_comm (x := x) (X := invWord A)
      (Y := invWord (blocksWord N) ++ (invWord B ++ Q)) (by simp [hA]) (by simp [hN, hB, hQ])
    have h4 : WordEquiv (blocksWord N ++ (A ++ x :: (Q ++ x :: B)))
        (blocksWord (.crosscap x :: invBlocks N) ++ (invWord B ++ (Q ++ invWord A))) := by
      simp only [invWord_append, List.append_assoc, blocksWord_cons, Block.word,
        blocksWord_invBlocks, List.cons_append, List.nil_append] at h1 h2 h3 ⊢
      exact h1.trans (h2.trans h3)
    obtain ⟨N', h5, h6, h7⟩ := ih (invWord B ++ (Q ++ invWord A)).length (by
        subst hn
        simp only [invWord, List.length_append, List.length_cons, List.length_reverse,
          List.length_map]
        omega) (invWord B ++ (Q ++ invWord A)) (.crosscap x :: invBlocks N) rfl
      (hS.of_perm (List.perm_iff_count.2 fun a => by
        simp only [List.map_append, List.count_append, List.map_cons, List.count_cons,
          blocksWord_cons, Block.word, List.cons_append, List.nil_append, blocksWord_invBlocks,
          count_invWord]
        ring)) (by simp [Block.word])
    refine ⟨N', h5, ?_, ?_⟩
    · rcases h6 with ⟨h6, h8⟩ | ⟨h6, z, h8⟩
      · exact .inl ⟨h6, h4.trans h8⟩
      · exact .inr ⟨h6, z, h4.trans h8⟩
    · rw [← h7]
      refine iff_of_false (fun h => ?_) (fun h => ?_)
      · have := (List.nodup_append.1 (List.nodup_append.1 h).2.1).2.1
        simp at this
      · simp [Block.word] at h
  · -- two sides that cancel
    obtain ⟨hA, -, hB⟩ := hSW.fresh_of_eq (x := x) (y := Letter.inv x) (Q := []) rfl rfl
    have hN := hfr x (by simp)
    have hperm : (blocksWord N ++ (A ++ x :: Letter.inv x :: B)).Perm
        (x :: Letter.inv x :: (blocksWord N ++ (A ++ B))) :=
      List.perm_iff_count.2 fun a => by
        simp only [List.count_append, List.count_cons]
        ring
    have hnd : (blocksWord N ++ (A ++ x :: Letter.inv x :: B)).Nodup ↔
        (blocksWord N ++ (A ++ B)).Nodup := by
      have hf : Fresh x.1 (blocksWord N ++ (A ++ B)) := by simp [hN, hA, hB]
      rw [hperm.nodup_iff, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨fun h => h.2.2, fun h => ⟨⟨fun e => ?_, fun h' => hf _ h' rfl⟩,
        fun h' => hf _ h' rfl, h⟩⟩
      have := congrArg Prod.snd e
      simp [Letter.inv] at this
    rw [hnd]
    by_cases h0 : B ++ (blocksWord N ++ A) = []
    · obtain ⟨rfl, h1, rfl⟩ : B = [] ∧ blocksWord N = [] ∧ A = [] := by simpa using h0
      refine ⟨[], by simp, .inr ⟨rfl, x, ?_⟩, by simp [h1]⟩
      rw [h1]
      exact .refl _
    have h1 : WordEquiv (blocksWord N ++ (A ++ x :: Letter.inv x :: B))
        ((B ++ (blocksWord N ++ A)) ++ [x, Letter.inv x]) :=
      .of_rotate (blocksWord N ++ (A ++ [x, Letter.inv x])) B (by simp) (by simp)
    have h2 := WordEquiv.cancel (x := x) h0 (by simp [hN, hA, hB])
    have h3 : WordEquiv (B ++ (blocksWord N ++ A)) (blocksWord N ++ (A ++ B)) :=
      .of_rotate B (blocksWord N ++ A) (by simp) (by simp)
    have h4 := h1.trans (h2.trans h3)
    obtain ⟨N', h5, h6, h7⟩ := ih (A ++ B).length (by
        subst hn
        simp only [List.length_append, List.length_cons]
        omega) (A ++ B) N rfl
      (isSurfaceWord_iff_count.2 fun a => by
        have h5 := isSurfaceWord_iff_count.1 hS a
        have h6 := (hperm.map Prod.fst).count_eq a
        by_cases hax : x.1 = a
        · subst hax
          left
          simp only [List.map_append, List.count_append, fresh_iff_count.1 hN,
            fresh_iff_count.1 hA, fresh_iff_count.1 hB]
        · rw [h6] at h5
          simpa [List.count_cons, hax] using h5)
      (fun h => h0 (by
        simp only [List.append_eq_nil_iff] at h ⊢
        exact ⟨h.2.2, h.1, h.2.1⟩))
    refine ⟨N', h5, ?_, h7⟩
    rcases h6 with ⟨h6, h8⟩ | ⟨h6, z, h8⟩
    · exact .inl ⟨h6, h4.trans h8⟩
    · exact .inr ⟨h6, z, h4.trans h8⟩
  · -- a handle
    have hx := hSW.fresh_of_eq (A := A) (x := x) (y := Letter.inv x) (Q := P ++ y :: Q)
      (B := R ++ Letter.inv y :: S) rfl (by simp)
    have hy := hSW.fresh_of_eq (A := A ++ x :: P) (x := y) (y := Letter.inv y)
      (Q := Q ++ Letter.inv x :: R) (B := S) rfl (by simp)
    have hNx := hfr x (by simp)
    have hNy := hfr y (by simp)
    simp only [fresh_append, fresh_cons, Letter.fst_inv] at hx hy
    obtain ⟨hxA, ⟨hxP, -, hxQ⟩, hxR, -, hxS⟩ := hx
    obtain ⟨⟨hyA, -, hyP⟩, ⟨hyQ, -, hyR⟩, hyS⟩ := hy
    have h1 : WordEquiv (blocksWord N ++ (A ++ x :: (P ++ y :: (Q ++ Letter.inv x ::
        (R ++ Letter.inv y :: S)))))
        (x :: (P ++ y :: (Q ++ Letter.inv x :: (R ++ Letter.inv y ::
          (S ++ (blocksWord N ++ A)))))) :=
      .of_rotate (blocksWord N ++ A) (x :: (P ++ y :: (Q ++ Letter.inv x ::
        (R ++ Letter.inv y :: S)))) (by simp) (by simp)
    have h2 := WordEquiv.handle (x := x) (y := y) (P := P) (Q := Q) (R := R)
      (S := S ++ (blocksWord N ++ A)) hxy hxP hxQ hxR (by simp [*]) hyP hyQ hyR (by simp [*])
    have h3 := WordEquiv.handle_comm (x := x) (y := y) (X := S)
      (Y := blocksWord N ++ (A ++ (R ++ (Q ++ P)))) hxy hxS (by simp [*]) hyS (by simp [*])
    have h4 : WordEquiv (blocksWord N ++ (A ++ x :: (P ++ y :: (Q ++ Letter.inv x ::
        (R ++ Letter.inv y :: S)))))
        (blocksWord (.handle x y :: N) ++ (A ++ (R ++ (Q ++ (P ++ S))))) := by
      simp only [List.append_assoc, blocksWord_cons, Block.word, List.cons_append,
        List.nil_append] at h1 h2 h3 ⊢
      exact h1.trans (h2.trans h3)
    have hperm : (blocksWord N ++ (A ++ x :: (P ++ y :: (Q ++ Letter.inv x ::
        (R ++ Letter.inv y :: S))))).Perm
        (blocksWord (.handle x y :: N) ++ (A ++ (R ++ (Q ++ (P ++ S))))) :=
      List.perm_iff_count.2 fun a => by
        simp only [List.count_append, List.count_cons, blocksWord_cons, Block.word,
          List.cons_append, List.nil_append]
        ring
    obtain ⟨N', h5, h6, h7⟩ := ih (A ++ (R ++ (Q ++ (P ++ S)))).length (by
        subst hn
        simp only [List.length_append, List.length_cons]
        omega) (A ++ (R ++ (Q ++ (P ++ S)))) (.handle x y :: N) rfl
      (hS.of_perm (hperm.map _)) (by simp [Block.word])
    refine ⟨N', h5, ?_, by rw [hperm.nodup_iff, h7]⟩
    rcases h6 with ⟨h6, h8⟩ | ⟨h6, z, h8⟩
    · exact .inl ⟨h6, h4.trans h8⟩
    · exact .inr ⟨h6, z, h4.trans h8⟩

/-- **Handles next to crosscaps are pairs of crosscaps.** -/
theorem exists_crosscaps (g : ℕ) : ∀ N : List Block, N.countP Block.isHandle = g →
    (∃ b ∈ N, b.isHandle = false) → ((blocksGens N).map Prod.fst).Nodup →
    ∃ N', ((blocksGens N').map Prod.fst).Nodup ∧ N'.length = N.length + g ∧
      (∀ b ∈ N', b.isHandle = false) ∧ WordEquiv (blocksWord N) (blocksWord N') := by
  induction g with
  | zero =>
    intro N hN _ hnd
    refine ⟨N, hnd, rfl, fun b hb => ?_, .refl _⟩
    simpa using List.countP_eq_zero.1 hN b hb
  | succ g ih =>
    intro N hN ⟨c, hc, hc'⟩ hnd
    obtain ⟨b, hb, hb'⟩ := List.countP_pos_iff.1 (by omega : 0 < N.countP Block.isHandle)
    rcases c with z | ⟨z, z'⟩
    swap
    · simp [Block.isHandle] at hc'
    rcases b with x | ⟨x, y⟩
    · simp [Block.isHandle] at hb'
    obtain ⟨M, hp, he⟩ : ∃ M, N.Perm (.crosscap z :: .handle x y :: M) ∧
        WordEquiv (blocksWord N) (blocksWord (.crosscap z :: .handle x y :: M)) := by
      have key : ∀ A B : List Block, N = A ++ .handle x y :: B → .crosscap z ∈ A ∨ .crosscap z ∈ B →
          ∃ C D : List Block, N.Perm (.crosscap z :: (C ++ .handle x y :: D)) ∧
            WordEquiv (blocksWord N) (blocksWord (.crosscap z :: (C ++ .handle x y :: D))) := by
        rintro A B rfl (hz | hz)
        · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hz
          exact ⟨A₂, B ++ A₁, by
            simpa only [List.append_assoc, List.cons_append] using List.perm_append_comm (l₁ := A₁)
              (l₂ := .crosscap z :: (A₂ ++ .handle x y :: B)),
            .of_rotate (blocksWord A₁) (blocksWord (.crosscap z :: (A₂ ++ .handle x y :: B)))
              (by simp) (by simp)⟩
        · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hz
          refine ⟨B₂ ++ A, B₁, ?_, .of_rotate (blocksWord (A ++ .handle x y :: B₁))
            (blocksWord (.crosscap z :: B₂)) (by simp) (by simp)⟩
          simpa only [List.append_assoc, List.cons_append] using List.perm_append_comm
            (l₁ := A ++ .handle x y :: B₁) (l₂ := .crosscap z :: B₂)
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hb
      obtain ⟨C, D, hp, he⟩ := key A B hAB (by simpa [hAB] using hc)
      have hnd' := ((hp.flatMap_right Block.gens).map Prod.fst).nodup_iff.1 hnd
      have hfr : Fresh z.1 (blocksWord (C ++ .handle x y :: D)) := by
        rw [fresh_blocksWord_iff, fresh_iff_count, List.count_eq_zero]
        exact (List.nodup_cons.1 hnd').1
      rw [blocksWord_append, fresh_append] at hfr
      refine ⟨D ++ C, hp.trans (.cons _ (by
        simpa only [List.cons_append] using List.perm_append_comm (l₁ := C)
          (l₂ := .handle x y :: D))),
        he.trans ?_⟩
      have := WordEquiv.square_comm (x := z) hfr.1 hfr.2
      simpa [Block.word] using this
    have hnd' := ((hp.flatMap_right Block.gens).map Prod.fst).nodup_iff.1 hnd
    have hnd'' : (z.1 :: x.1 :: y.1 :: (blocksGens M).map Prod.fst).Nodup := hnd'
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd''
    obtain ⟨⟨hzx, hzy, hzM⟩, ⟨hxy, hxM⟩, hyM, hM⟩ := hnd''
    have hfr : ∀ {a}, a ∉ (blocksGens M).map Prod.fst → Fresh a (blocksWord M) := fun h => by
      rw [fresh_blocksWord_iff, fresh_iff_count, List.count_eq_zero]
      exact h
    have hD := WordEquiv.dyck hxy (Ne.symm hzx) (Ne.symm hzy) (hfr hxM) (hfr hyM) (hfr hzM)
    have hgens : ((blocksGens (invBlocks M)).map Prod.fst).Perm ((blocksGens M).map Prod.fst) := by
      refine List.perm_iff_count.2 fun a => ?_
      have h1 := count_blocksWord (invBlocks M) a
      rw [blocksWord_invBlocks, count_invWord, count_blocksWord] at h1
      omega
    have hcount : (invBlocks M).countP Block.isHandle = M.countP Block.isHandle := by
      rw [invBlocks, List.countP_reverse, List.countP_map]
      exact List.countP_congr fun b _ => by cases b <;> simp [Block.isHandle, Block.inv]
    have hN' : N.countP Block.isHandle = M.countP Block.isHandle + 1 := by
      rw [hp.countP_eq, List.countP_cons_of_neg (by simp [Block.isHandle]),
        List.countP_cons_of_pos (by simp [Block.isHandle])]
    obtain ⟨N', h1, h2, h3, h4⟩ := ih (.crosscap (Letter.inv z) :: .crosscap (Letter.inv y) ::
        .crosscap (Letter.inv x) :: invBlocks M) (by
          rw [← hcount] at hN'
          simp only [List.countP_cons, Block.isHandle]
          simp
          omega) ⟨_, List.mem_cons_self, rfl⟩ (by
          change (z.1 :: y.1 :: x.1 :: (blocksGens (invBlocks M)).map Prod.fst).Nodup
          simp only [List.nodup_cons, List.mem_cons, not_or, hgens.mem_iff, hgens.nodup_iff]
          exact ⟨⟨hzy, hzx, hzM⟩, ⟨Ne.symm hxy, hyM⟩, hxM, hM⟩)
    refine ⟨N', h1, ?_, h3, he.trans (WordEquiv.trans ?_ h4)⟩
    · rw [h2, hp.length_eq]
      simp [invBlocks]
      omega
    · simpa [Block.word, blocksWord_invBlocks] using hD

/-! ### Normal forms -/

/-- The word `a_m b_m a_m⁻¹ b_m⁻¹ ⋯` of `g` handles, with the letters `m, m + 1, …`. -/
def handleWord (m : ℕ) : ℕ → List Letter
  | 0 => []
  | g + 1 => [(m, true), (m + 1, true), (m, false), (m + 1, false)] ++ handleWord (m + 2) g

/-- The word `a_m a_m a_{m+1} a_{m+1} ⋯` of `k` crosscaps, with the letters `m, m + 1, …`. -/
def crosscapWord (m : ℕ) : ℕ → List Letter
  | 0 => []
  | k + 1 => [(m, true), (m, true)] ++ crosscapWord (m + 1) k

/-- The types of the connected closed surfaces: the orientable surface of genus `g`, and the
nonorientable surface with `k + 1` crosscaps. -/
inductive SurfaceType where
  /-- The orientable surface of genus `g`. -/
  | orientable (g : ℕ)
  /-- The nonorientable surface with `k + 1` crosscaps. -/
  | nonorientable (k : ℕ)
  deriving DecidableEq

namespace SurfaceType

/-- The **normal forms**: `a a⁻¹` for the sphere, `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯` for the orientable surface of
genus `g ≥ 1`, and `a₁ a₁ a₂ a₂ ⋯` for the nonorientable surfaces. -/
def word : SurfaceType → List Letter
  | orientable 0 => [(0, true), (0, false)]
  | orientable (g + 1) => handleWord 0 (g + 1)
  | nonorientable k => crosscapWord 0 (k + 1)

/-- Whether the surface is orientable. -/
def IsOrientable : SurfaceType → Prop
  | orientable _ => True
  | nonorientable _ => False

/-- The Euler characteristic: `2 - 2 g` for the orientable surface of genus `g`, and `2 - k` for the
nonorientable surface with `k` crosscaps. -/
def eulerChar : SurfaceType → ℤ
  | orientable g => 2 - 2 * g
  | nonorientable k => 1 - k

/-- The type is determined by orientability and Euler characteristic. -/
theorem ext_of_eulerChar {s t : SurfaceType} (h : s.IsOrientable ↔ t.IsOrientable)
    (h' : s.eulerChar = t.eulerChar) : s = t := by
  cases s <;> cases t <;> simp only [IsOrientable, eulerChar] at h h'
  · congr 1
    omega
  · exact (h.1 trivial).elim
  · exact (h.2 trivial).elim
  · congr 1
    omega

end SurfaceType

/-- New names for the letters. -/
def renameLetter (g : ℕ → ℕ) (σ : ℕ → Bool) (x : Letter) : Letter := (g x.1, xor x.2 (σ x.1))

theorem renameLetter_inv (g : ℕ → ℕ) (σ : ℕ → Bool) (x : Letter) :
    renameLetter g σ (Letter.inv x) = Letter.inv (renameLetter g σ x) := by
  simp [renameLetter, Letter.inv]

/-- Different letters can be renamed to `m, m + 1, …`. -/
theorem exists_renameLetter (xs : List Letter) : ∀ m, (xs.map Prod.fst).Nodup →
    ∃ (g : ℕ → ℕ) (σ : ℕ → Bool),
      (∀ a ∈ xs.map Prod.fst, ∀ b ∈ xs.map Prod.fst, g a = g b → a = b) ∧
      xs.map (renameLetter g σ) = (List.range' m xs.length).map fun i => (i, true) := by
  induction xs with
  | nil => exact fun _ _ => ⟨id, fun _ => false, by simp, rfl⟩
  | cons x xs ih =>
    intro m h
    obtain ⟨hx, hxs⟩ := List.nodup_cons.1 h
    obtain ⟨g, σ, h1, h2⟩ := ih (m + 1) hxs
    have h3 : ∀ a ∈ xs.map Prod.fst, m < g a := fun a ha => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      have h4 : renameLetter g σ y ∈ xs.map (renameLetter g σ) := List.mem_map_of_mem hy
      rw [h2] at h4
      obtain ⟨i, hi, h5⟩ := List.mem_map.1 h4
      have h6 : i = g y.1 := congrArg Prod.fst h5
      have := (List.mem_range'_1.1 hi).1
      omega
    have h4 : ∀ a ∈ xs.map Prod.fst, a ≠ x.1 := fun a ha e => hx (e ▸ ha)
    refine ⟨Function.update g x.1 m, Function.update σ x.1 (!x.2), ?_, ?_⟩
    · intro a ha b hb hab
      rw [List.map_cons, List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · rw [Function.update_self, Function.update_of_ne (h4 b hb)] at hab
        exact absurd hab (h3 b hb).ne
      · rw [Function.update_self, Function.update_of_ne (h4 a ha)] at hab
        exact absurd hab (h3 a ha).ne'
      · rw [Function.update_of_ne (h4 a ha), Function.update_of_ne (h4 b hb)] at hab
        exact h1 a ha b hb hab
    · rw [List.map_cons, List.length_cons, List.range'_succ, List.map_cons, ← h2]
      congr 1
      · simp [renameLetter]
      · refine List.map_congr_left fun y hy => ?_
        have := h4 y.1 (List.mem_map_of_mem hy)
        simp [renameLetter, Function.update_of_ne this]

theorem map_blocksWord_handles (f : Letter → Letter) (hf : ∀ x, f (Letter.inv x) = Letter.inv (f x))
    (N : List Block) : ∀ m, (∀ b ∈ N, b.isHandle = true) →
    (blocksGens N).map f = (List.range' m (blocksGens N).length).map (fun i => (i, true)) →
    (blocksWord N).map f = handleWord m N.length := by
  induction N with
  | nil => exact fun _ _ _ => rfl
  | cons b N ih =>
    intro m h1 h2
    obtain ⟨hb, hN⟩ := List.forall_mem_cons.1 h1
    rcases b with x | ⟨x, y⟩
    · simp [Block.isHandle] at hb
    simp only [blocksGens_cons, Block.gens, List.cons_append, List.nil_append, List.map_cons,
      List.length_cons, List.range'_succ, List.cons.injEq] at h2
    obtain ⟨hx, hy, h3⟩ := h2
    simp only [blocksWord_cons, Block.word, List.map_append, List.map_cons, List.map_nil, hf, hx,
      hy, List.length_cons, handleWord, ih (m + 1 + 1) hN h3]
    rfl

theorem map_blocksWord_crosscaps (f : Letter → Letter) (N : List Block) : ∀ m,
    (∀ b ∈ N, b.isHandle = false) →
    (blocksGens N).map f = (List.range' m (blocksGens N).length).map (fun i => (i, true)) →
    (blocksWord N).map f = crosscapWord m N.length := by
  induction N with
  | nil => exact fun _ _ _ => rfl
  | cons b N ih =>
    intro m h1 h2
    obtain ⟨hb, hN⟩ := List.forall_mem_cons.1 h1
    rcases b with x | ⟨x, y⟩
    swap
    · simp [Block.isHandle] at hb
    simp only [blocksGens_cons, Block.gens, List.cons_append, List.nil_append, List.map_cons,
      List.length_cons, List.range'_succ, List.cons.injEq] at h2
    obtain ⟨hx, h3⟩ := h2
    simp only [blocksWord_cons, Block.word, List.map_append, List.map_cons, List.map_nil, hx,
      List.length_cons, crosscapWord, ih (m + 1) hN h3]

/-- The letters of a sequence of handles and crosscaps can be renamed. -/
theorem exists_wordEquiv_map_blocksWord (h : ((blocksGens N).map Prod.fst).Nodup) :
    ∃ (g : ℕ → ℕ) (σ : ℕ → Bool), (blocksGens N).map (renameLetter g σ) =
      (List.range' 0 (blocksGens N).length).map (fun i => (i, true)) ∧
      WordEquiv (blocksWord N) ((blocksWord N).map (renameLetter g σ)) := by
  obtain ⟨g, σ, h1, h2⟩ := exists_renameLetter (blocksGens N) 0 h
  have h3 : ∀ x ∈ blocksWord N, x.1 ∈ (blocksGens N).map Prod.fst := fun x hx => by
    have h4 : 0 < ((blocksWord N).map Prod.fst).count x.1 :=
      List.count_pos_iff.2 (List.mem_map_of_mem hx)
    rw [count_blocksWord] at h4
    exact List.count_pos_iff.1 (by omega)
  exact ⟨g, σ, h2, nonempty_homeomorph_rename (single (blocksWord N)) g σ
    fun _ _ x hx y hy => h1 _ (h3 x hx) _ (h3 y hy)⟩

/-- **The normal form of a surface word.** The polygon of a surface word `u` that is not empty is
homeomorphic to the polygon of a normal form. The normal form is orientable if and only if no letter
occurs in `u` twice with the same exponent. -/
theorem IsSurfaceWord.exists_wordEquiv (h : IsSurfaceWord u) (hu : u ≠ []) :
    ∃ t : SurfaceType, WordEquiv u t.word ∧ (t.IsOrientable ↔ u.Nodup) := by
  obtain ⟨N, h1, h2, h3⟩ := exists_blocks u.length u [] rfl h hu
  simp only [blocksWord_nil, List.nil_append] at h2 h3
  rcases h2 with ⟨hN, h2⟩ | ⟨rfl, x, h2⟩
  · by_cases hH : ∀ b ∈ N, b.isHandle = true
    · obtain ⟨g, σ, h4, h5⟩ := exists_wordEquiv_map_blocksWord h1
      rw [map_blocksWord_handles _ (renameLetter_inv g σ) N 0 hH h4] at h5
      obtain ⟨n, hn⟩ : ∃ n, N.length = n + 1 := Nat.exists_eq_succ_of_ne_zero (by simpa using hN)
      rw [hn] at h5
      exact ⟨.orientable (n + 1), h2.trans h5, iff_of_true trivial (h3.2 hH)⟩
    · obtain ⟨b, hb, hb'⟩ := not_forall₂.1 hH
      obtain ⟨N', h4, h5, h6, h7⟩ := exists_crosscaps _ N rfl ⟨b, hb, by simpa using hb'⟩ h1
      obtain ⟨g, σ, h8, h9⟩ := exists_wordEquiv_map_blocksWord h4
      rw [map_blocksWord_crosscaps _ N' 0 h6 h8] at h9
      obtain ⟨n, hn⟩ : ∃ n, N'.length = n + 1 := Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_iff.2 hN
        omega)
      rw [hn] at h9
      exact ⟨.nonorientable n, h2.trans (h7.trans h9), iff_of_false id fun h => hH (h3.1 h)⟩
  · refine ⟨.orientable 0, h2.trans ?_, iff_of_true trivial (h3.2 (by simp))⟩
    have h4 := nonempty_homeomorph_rename (single [x, Letter.inv x]) (fun _ => 0) (fun _ => !x.2)
      fun _ _ y hy z hz _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hz
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> rfl
    have h5 : [x, Letter.inv x].map (renameLetter (fun _ => 0) fun _ => !x.2) =
        (SurfaceType.orientable 0).word := by
      simp [Letter.inv, renameLetter, SurfaceType.word]
    exact h5 ▸ (show WordEquiv _ ([x, Letter.inv x].map _) from h4)

end TopComb.TriangulatedSurfaces
