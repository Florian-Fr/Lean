module

public import FairDivisionKKM.Necklace.Pieces
public import FairDivisionKKM.Necklace.Balanced
public import FairDivisionKKM.Necklace.Rounding

/-!
# Binary necklace splittings for two kinds of beads (Theorem 2.7)

**Theorem 2.7** of arXiv:1701.04955 (`theorem_2_7`): a necklace with two kinds of beads has a
binary `k`-splitting (Definition 2.6, `IsBinary`) of size `2 (k - 1)`.

As in the paper, the necklace is placed on `[0, k]` and the stronger claim, that the first and the
last piece go to the same thief, is proved by strong induction on `k`, for every function `F`
continuous on `[0, k]` in place of the black beads (`binaryClaim`). By Lemma 2.9 there is a
balanced subnecklace of length `⌊k/2⌋` or `⌈k/2⌉`. It is split among one group of thieves, and the
rest of the necklace, closed up, among the other group; the piece of the second splitting at the
junction is cut in two. The strings are `0‖bᵢ` for the first group and `1‖(cⱼ ⊕ bₓ ⊕ c_y)` for the
second, where `tₓ` owns the end pieces of the subnecklace and `u_y` the pieces around it. Strings of
length `t` are used for every `t` with `k ≤ 2^t`, so that both groups use strings of length
`t - 1`; the theorem takes `t = ⌈log₂ k⌉`. Lemma 2.3 (`lemma_2_3`) then moves the cuts off the
beads, keeping the binary property because empty pieces stay empty.

The induction works with splittings of intervals as lists of pieces
(`FairDivisionKKM.Pieces`); `binary_cutSeq` converts the result into a cut sequence.
-/

@[expose] public section

noncomputable section

open Finset

namespace FairDivisionKKM

open Pieces

/-! ### Binary strings -/

theorem hammingDist_cons {n : ℕ} (a b : Bool) (u v : Fin n → Bool) :
    hammingDist (Fin.cons a u : Fin (n + 1) → Bool) (Fin.cons b v) =
      (if a = b then 0 else 1) + hammingDist u v := by
  unfold hammingDist
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  cases a <;> cases b <;> simp

theorem hammingDist_xor {n : ℕ} (u v w : Fin n → Bool) :
    hammingDist (fun r ↦ xor (u r) (w r)) (fun r ↦ xor (v r) (w r)) = hammingDist u v := by
  unfold hammingDist
  refine congrArg Finset.card (Finset.filter_congr (fun r _ ↦ ?_))
  cases h1 : u r <;> cases h2 : v r <;> cases h3 : w r <;> simp [h1, h2, h3]

/-! ### The claim of the induction -/

/-- The conclusion of the strengthened Theorem 2.7 for a list `L` of pieces of `[0, k]` and
strings `σ` of length `t`: `2k - 1` pieces, distinct strings, the binary condition, every thief
receives length one and the fraction `1/k` of the increment of `F`, and the first and the last
piece have the same owner. -/
def BinaryConclusion (k t : ℕ) {ι : Type} [DecidableEq ι] (F : ℝ → ℝ) (L : List (Piece ι))
    (σ : ι → Fin t → Bool) : Prop :=
  L.length = 2 * k - 1 ∧ Tiles 0 (k : ℝ) L ∧ Function.Injective σ ∧ L.IsChain (AdjOK σ) ∧
    (∀ j, share id L j = 1) ∧ (∀ j, share F L j = (F k - F 0) / k) ∧
    L.head?.map Piece.owner = L.getLast?.map Piece.owner

/-- The strengthened Theorem 2.7 for `k` thieves and strings of length `t`. -/
def BinaryClaim (k t : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = k → ∀ F : ℝ → ℝ,
    ContinuousOn F (Set.Icc 0 k) → ∃ (L : List (Piece ι)) (σ : ι → Fin t → Bool),
      BinaryConclusion k t F L σ

theorem Pieces.Tiles.congr {ι : Type*} {α ω α' ω' : ℝ} {L : List (Piece ι)} (h : Tiles α ω L)
    (hα : α = α') (hω : ω = ω') : Tiles α' ω' L := hα ▸ hω ▸ h

theorem BinaryConclusion.equiv {k t : ℕ} {ι ι' : Type} [DecidableEq ι] [DecidableEq ι']
    {F : ℝ → ℝ} {L : List (Piece ι)} {σ : ι → Fin t → Bool} (h : BinaryConclusion k t F L σ)
    (e : ι ≃ ι') : BinaryConclusion k t F (L.map (Piece.map e 0)) (σ ∘ e.symm) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [h1], (h2.map e 0).congr (by simp) (by simp), h3.comp e.symm.injective,
    isChain_map (fun i i' ↦ by simp) 0 h4, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [← e.apply_symm_apply j, share_map _ _ e.injective]
    convert h5 (e.symm j) using 2
    funext y
    simp
  · rw [← e.apply_symm_apply j, share_map _ _ e.injective]
    simpa using h6 (e.symm j)
  · rw [List.head?_map, List.getLast?_map, Option.map_map, Option.map_map]
    have := congrArg (Option.map e) h7
    simpa [Option.map_map, Function.comp_def, Piece.map] using this

theorem binaryClaim_one (t : ℕ) : BinaryClaim 1 t := by
  intro ι _ _ hι F _
  obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp hι
  refine ⟨[⟨0, 1, j₀⟩], fun _ _ ↦ false, rfl, ?_, fun a b _ ↦ (hj₀ a).trans (hj₀ b).symm,
    List.isChain_singleton _, fun j ↦ ?_, fun j ↦ ?_, rfl⟩
  · simp [Tiles]
  · simp [share, (hj₀ j).symm]
  · simp [share, (hj₀ j).symm]

/-! ### The gluing step -/

/-- The gluing step of the proof of Theorem 2.7: a balanced subnecklace `[x, x + ℓ]` of a
necklace on `[0, ℓ + m]`, split among `ℓ` thieves, and the rest, split among `m` thieves, give a
splitting among `ℓ + m` thieves with strings one bit longer. -/
theorem binaryClaim_glue {ℓ m t : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (Hℓ : BinaryClaim ℓ t)
    (Hm : BinaryClaim m t) (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Icc 0 ((ℓ + m : ℕ) : ℝ)))
    (x : ℝ) (hx : IsBalancedWindow F (ℓ + m) x ℓ) :
    ∃ (L : List (Piece (Fin ℓ ⊕ Fin m))) (σ : Fin ℓ ⊕ Fin m → Fin (t + 1) → Bool),
      BinaryConclusion (ℓ + m) (t + 1) F L σ := by
  obtain ⟨hx0, hxℓ, hbal⟩ := hx
  push_cast at hF hxℓ hbal
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hxm : x ≤ m := by linarith
  -- the subnecklace and the rest
  set Fi : ℝ → ℝ := fun y ↦ F (y + x) with hFi
  set Fo : ℝ → ℝ := fun y ↦ F (min y x) + F (max y x + ℓ) - F (x + ℓ) with hFo
  have hFic : ContinuousOn Fi (Set.Icc 0 ℓ) := by
    refine hF.comp (continuous_id.add continuous_const).continuousOn ?_
    intro y hy
    simp only [Set.mem_Icc] at hy ⊢
    exact ⟨by linarith, by linarith⟩
  have hFoc : ContinuousOn Fo (Set.Icc 0 m) := by
    have c1 : ContinuousOn (fun y ↦ F (min y x)) (Set.Icc 0 m) := by
      refine hF.comp (continuous_id.min continuous_const).continuousOn ?_
      intro y hy
      simp only [Set.mem_Icc] at hy ⊢
      exact ⟨le_min hy.1 hx0, (min_le_right _ _).trans (by linarith)⟩
    have c2 : ContinuousOn (fun y ↦ F (max y x + ℓ)) (Set.Icc 0 m) := by
      refine hF.comp ((continuous_id.max continuous_const).add continuous_const).continuousOn ?_
      intro y hy
      simp only [Set.mem_Icc] at hy ⊢
      exact ⟨by have := le_max_right y x; linarith, by
        have := max_le hy.2 hxm; linarith⟩
    exact (c1.add c2).sub continuousOn_const
  obtain ⟨Li, σ₁, hi1, hi2, hi3, hi4, hi5, hi6, hi7⟩ := Hℓ (Fin ℓ) (by simp) Fi hFic
  obtain ⟨Lo, σ₂, ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩ := Hm (Fin m) (by simp) Fo hFoc
  have hLo : Lo ≠ [] := by
    intro h
    rw [h] at ho1
    simp at ho1
    omega
  obtain ⟨L₁, P, L₂, hsplit, hT₁, hP₁, hP₂, hT₂⟩ := ho2.split hLo hx0 hxm
  obtain ⟨p₀, rest, hLi⟩ : ∃ p₀ rest, Li = p₀ :: rest := by
    refine List.exists_cons_of_ne_nil ?_
    intro h
    rw [h] at hi1
    simp at hi1
    omega
  have hB₁ := hT₁.bounds
  have hB₂ := hT₂.bounds
  -- the strings
  set x₀ := p₀.owner
  set y₀ := P.owner
  set w : Fin t → Bool := fun r ↦ xor (σ₂ y₀ r) (σ₁ x₀ r) with hw
  let σ : Fin ℓ ⊕ Fin m → Fin (t + 1) → Bool :=
    Sum.elim (fun i ↦ Fin.cons false (σ₁ i)) (fun j ↦ Fin.cons true (fun r ↦ xor (σ₂ j r) (w r)))
  have hσl : ∀ i i', hammingDist (σ (Sum.inl i)) (σ (Sum.inl i')) = hammingDist (σ₁ i) (σ₁ i') :=
    fun i i' ↦ by simp [σ, hammingDist_cons]
  have hσr : ∀ j j', hammingDist (σ (Sum.inr j)) (σ (Sum.inr j')) = hammingDist (σ₂ j) (σ₂ j') :=
    fun j j' ↦ by simp [σ, hammingDist_cons, hammingDist_xor]
  have hσx : (fun r ↦ xor (σ₂ y₀ r) (w r)) = σ₁ x₀ := by
    funext r
    simp only [hw]
    cases σ₂ y₀ r <;> cases σ₁ x₀ r <;> rfl
  have hσc : hammingDist (σ (Sum.inr y₀)) (σ (Sum.inl x₀)) = 1 := by
    simp only [σ, Sum.elim_inr, Sum.elim_inl]
    rw [hσx, hammingDist_cons]
    simp
  have hσc' : hammingDist (σ (Sum.inl x₀)) (σ (Sum.inr y₀)) = 1 := by
    rw [hammingDist_comm, hσc]
  -- the glued list
  set A : Piece (Fin ℓ ⊕ Fin m) := ⟨P.lo, x, Sum.inr y₀⟩ with hA
  set B : Piece (Fin ℓ ⊕ Fin m) := ⟨x + ℓ, P.hi + ℓ, Sum.inr y₀⟩ with hB
  set L₁' := L₁.map (Piece.map (Sum.inr : Fin m → Fin ℓ ⊕ Fin m) 0) with hL₁'
  set Li' := Li.map (Piece.map (Sum.inl : Fin ℓ → Fin ℓ ⊕ Fin m) x) with hLi'
  set L₂' := L₂.map (Piece.map (Sum.inr : Fin m → Fin ℓ ⊕ Fin m) ℓ) with hL₂'
  have hsl : ∀ (G : ℝ → ℝ) (i : Fin ℓ),
      share G (L₁' ++ A :: (Li' ++ B :: L₂')) (Sum.inl i) = share (fun y ↦ G (y + x)) Li i := by
    intro G i
    have e1 : share G L₁' (Sum.inl i) = 0 :=
      share_map_of_notMem _ _ _ _ (fun _ ↦ Sum.inr_ne_inl)
    have e2 : share G L₂' (Sum.inl i) = 0 :=
      share_map_of_notMem _ _ _ _ (fun _ ↦ Sum.inr_ne_inl)
    have e3 : share G Li' (Sum.inl i) = share (fun y ↦ G (y + x)) Li i :=
      share_map _ _ Sum.inl_injective _ _
    simp only [share_append, share_cons, e1, e2, e3, hA, hB, reduceCtorEq, ite_false]
    ring
  have hsr : ∀ (G : ℝ → ℝ) (j : Fin m), share G (L₁' ++ A :: (Li' ++ B :: L₂')) (Sum.inr j) =
      share (fun y ↦ G (min y x) + G (max y x + ℓ) - G (x + ℓ)) Lo j := by
    intro G j
    have e1 : share G L₁' (Sum.inr j) =
        share (fun y ↦ G (min y x) + G (max y x + ℓ) - G (x + ℓ)) L₁ j := by
      rw [hL₁', share_map _ _ Sum.inr_injective]
      refine share_congr (fun p hp ↦ ?_) _
      obtain ⟨_, h2, h3⟩ := hB₁ p hp
      rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      simp
    have e2 : share G L₂' (Sum.inr j) =
        share (fun y ↦ G (min y x) + G (max y x + ℓ) - G (x + ℓ)) L₂ j := by
      rw [hL₂', share_map _ _ Sum.inr_injective]
      refine share_congr (fun p hp ↦ ?_) _
      obtain ⟨h1, h2, _⟩ := hB₂ p hp
      rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith)]
      ring
    have e3 : share G Li' (Sum.inr j) = 0 :=
      share_map_of_notMem _ _ _ _ (fun _ ↦ Sum.inl_ne_inr)
    rw [hsplit]
    simp only [share_append, share_cons, e1, e2, e3, hA, hB, Sum.inr.injEq]
    split_ifs
    · rw [min_eq_right hP₂, max_eq_left hP₂, min_eq_left hP₁, max_eq_right hP₁]
      ring
    · ring
  refine ⟨L₁' ++ A :: (Li' ++ B :: L₂'), σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- length
    rw [hsplit] at ho1
    simp only [List.length_append, List.length_cons, List.length_map, hL₁', hLi', hL₂'] at ho1 ⊢
    omega
  · -- tiles
    refine ((hT₁.map Sum.inr 0).congr (α' := 0) (ω' := P.lo) (by simp) (by simp)).append
      ⟨by simp [hA], by simpa [hA] using hP₁, ?_⟩
    refine ((hi2.map Sum.inl x).congr (α' := A.hi) (ω' := x + ℓ) (by simp [hA]) (by ring)).append
      ⟨by simp [hB], by simp [hB]; linarith, (hT₂.map Sum.inr ℓ).congr rfl (by push_cast; ring)⟩
  · -- injectivity
    rintro (i | j) (i' | j') h
    · have := congrFun h
      simp only [σ, Sum.elim_inl] at this
      exact congrArg Sum.inl (hi3 (funext fun r ↦ by simpa using this r.succ))
    · simpa [σ] using congrFun h 0
    · simpa [σ] using congrFun h 0
    · have := congrFun h
      simp only [σ, Sum.elim_inr] at this
      refine congrArg Sum.inr (ho3 (funext fun r ↦ ?_))
      have h' := this r.succ
      simp only [Fin.cons_succ] at h'
      cases hr : σ₂ j r <;> cases hr' : σ₂ j' r <;> cases w r <;> simp_all
  · -- the binary condition
    rw [hsplit, List.isChain_append, List.isChain_cons] at ho4
    obtain ⟨hc₁, ⟨hcP, hc₂⟩, hcb⟩ := ho4
    rw [List.isChain_append, List.isChain_cons, List.isChain_append, List.isChain_cons]
    refine ⟨isChain_map hσr 0 hc₁, ⟨?_, isChain_map hσl x hi4, ⟨?_, isChain_map hσr ℓ hc₂⟩, ?_⟩,
      ?_⟩
    · -- `A` and the first piece of the subnecklace
      intro y hy
      simp only [hLi', hLi, List.map_cons, List.head?_append, List.head?_cons, Option.some_or,
        Option.mem_def, Option.some.injEq] at hy
      subst hy
      intro _ _ _
      exact hσc
    · -- `B` and the next piece of the rest
      intro y hy
      simp only [hL₂', List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hy
      obtain ⟨q, hq, rfl⟩ := hy
      intro h1 h2 h3
      simp only [Piece.map, hB, add_lt_add_iff_right] at h1 h2 h3 ⊢
      rw [hσr]
      exact hcP q hq (by linarith) h2 (fun e ↦ h3 (congrArg Sum.inr e))
    · -- the last piece of the subnecklace and `B`
      intro y hy z hz
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      subst hz
      simp only [hLi', List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hy
      obtain ⟨q, hq, rfl⟩ := hy
      have : q.owner = x₀ := by
        have := hi7
        rw [hLi, List.head?_cons] at this
        rw [hLi] at hq
        rw [hq] at this
        simpa using this.symm
      intro _ _ _
      simp only [Piece.map, this, hB]
      exact hσc'
    · -- the last piece before the subnecklace and `A`
      intro y hy z hz
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      subst hz
      simp only [hL₁', List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hy
      obtain ⟨q, hq, rfl⟩ := hy
      intro h1 h2 h3
      simp only [Piece.map, hA, add_zero] at h1 h2 h3 ⊢
      rw [hσr]
      exact hcb q hq P rfl h1 (by linarith) (fun e ↦ h3 (congrArg Sum.inr e))
  -- shares
  · rintro (i | j)
    · rw [hsl, ← hi5 i]
      exact share_congr (fun p _ ↦ by simp only [id]; ring) _
    · rw [hsr, ← ho5 j]
      refine share_congr (fun p _ ↦ ?_) _
      simp only [id]
      have := min_add_max p.hi x
      have := min_add_max p.lo x
      linarith
  · push_cast
    rintro (i | j)
    · rw [hsl, hi6 i]
      simp only [hFi, zero_add]
      rw [add_comm (ℓ : ℝ) x, hbal]
      field_simp
    · rw [hsr, ho6 j]
      simp only [hFo]
      rw [min_eq_right hxm, max_eq_left hxm, min_eq_left hx0, max_eq_right hx0]
      have key : F (x + ℓ) = F x + ℓ / (ℓ + m) * (F (ℓ + m) - F 0) := by linarith
      rw [key, add_comm (m : ℝ) ℓ]
      field_simp
      ring
  · -- the first and the last piece
    have hlast : ∀ {α : Type} (l l' : List α) (a : α),
        (l ++ a :: l').getLast? = some (l'.getLast?.getD a) := by
      intro α l l' a
      rw [List.getLast?_append, List.getLast?_cons]
      simp
    have hhead : ∀ {α : Type} (l l' : List α) (a : α),
        (l ++ a :: l').head? = some (l.head?.getD a) := by
      intro α l l' a
      rw [List.head?_append]
      simp
    have hC : L₁' ++ A :: (Li' ++ B :: L₂') = (L₁' ++ A :: Li') ++ B :: L₂' := by simp
    rw [hsplit, hhead, hlast] at ho7
    rw [hhead, hC, hlast, hL₁', hL₂', List.head?_map, List.getLast?_map]
    simp only [Option.map_some, Option.some.injEq] at ho7 ⊢
    rcases h1 : L₁.head? with _ | a <;> rcases h2 : L₂.getLast? with _ | b <;>
      simp only [h1, h2, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
        at ho7 ⊢ <;> simp [Piece.map, hA, hB, ho7, y₀]

/-! ### The induction -/

/-- The strengthened Theorem 2.7 (continuous version): for `k ≥ 1` thieves and strings of any
length `t` with `k ≤ 2^t`, every `F` continuous on `[0, k]` admits a binary splitting of `[0, k]`
into `2k - 1` pieces (`2 (k - 1)` cuts) in which each thief receives length one and the fraction
`1/k` of the increment of `F`, and the first and the last piece go to the same thief. -/
theorem binaryClaim : ∀ k, 1 ≤ k → ∀ t, k ≤ 2 ^ t → BinaryClaim k t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk t hkt
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    exact binaryClaim_one t
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := by
    rcases t with _ | t'
    · simp at hkt; omega
    · exact ⟨t', rfl⟩
  have hpow : 2 ^ (t' + 1) = 2 * 2 ^ t' := by ring
  intro ι _ _ hι F hF
  have glue : ∀ ℓ m, 1 ≤ ℓ → 1 ≤ m → ℓ + m = k → ℓ ≤ 2 ^ t' → m ≤ 2 ^ t' → ∀ x,
      IsBalancedWindow F k x ℓ → ∃ (L : List (Piece ι)) (σ : ι → Fin (t' + 1) → Bool),
        BinaryConclusion k (t' + 1) F L σ := by
    intro ℓ m hℓ hm hlm hℓt hmt x hx
    obtain ⟨L, σ, hL⟩ := binaryClaim_glue hℓ hm (ih ℓ (by omega) hℓ t' hℓt)
      (ih m (by omega) hm t' hmt) F (by rw [hlm]; exact hF) x (by rw [hlm]; exact hx)
    rw [hlm] at hL
    let e : Fin ℓ ⊕ Fin m ≃ ι := Fintype.equivOfCardEq (by simp [hι, hlm])
    exact ⟨_, _, hL.equiv e⟩
  rcases lemma_2_9 (k := k) (b := k / 2) (by omega) (by omega) hF with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact glue (k / 2) (k - k / 2) (by omega) (by omega) (by omega) (by omega) (by omega) x hx
  · exact glue (k - k / 2) (k / 2) (by omega) (by omega) (by omega) (by omega) (by omega) x hx

/-! ### From the list of pieces to a cut sequence -/

theorem share_div {ι : Type} [DecidableEq ι] (G : ℝ → ℝ) (c : ℝ) (L : List (Piece ι)) (j : ι) :
    share (fun y ↦ G y / c) L j = share G L j / c := by
  induction L with
  | nil => simp [share_nil]
  | cons p L ih =>
    rw [share_cons, share_cons, ih, add_div]
    split_ifs <;> ring

/-- The splitting of `[0, k]` given by a list of pieces, rescaled to `[0, 1]`, as a cut sequence
with a distribution of its pieces; it is binary, and its class increments are the shares. -/
theorem binary_cutSeq {k : ℕ} (hk : 1 ≤ k) {F : ℝ → ℝ} {L : List (Piece (Fin k))}
    {σ : Fin k → Fin (Nat.clog 2 k) → Bool} (h : BinaryConclusion k (Nat.clog 2 k) F L σ) :
    ∃ t : Fin (2 * (k - 1) + 2) → ℝ, TopComb.Necklace.IsCutSeq t ∧
      ∃ T : Fin (2 * (k - 1) + 1) → Fin k, IsBinary t T ∧
        ∀ (G : ℝ → ℝ) j, TopComb.Necklace.classIncr G t T j = share (fun y ↦ G (y / k)) L j := by
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ := h
  have hlen : L.length = 2 * (k - 1) + 1 := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlo : ∀ (p : ℕ) (hp : p < L.length), cutPos k L p = (L[p]'hp).lo := fun p hp ↦ by
    simp [cutPos, hp]
  refine ⟨fun i ↦ cutPos k L i / k, ⟨?_, ?_, ?_⟩, fun p ↦ (L[(p : ℕ)]'(by omega)).owner,
    ⟨σ, h3, ?_⟩, ?_⟩
  · intro i j hij
    exact div_le_div_of_nonneg_right (h2.cutPos_mono (Fin.le_def.mp hij)) hkR.le
  · simp [h2.cutPos_zero]
  · simp only [Fin.val_last]
    rw [show 2 * (k - 1) + 1 = L.length by omega, cutPos_length]
    field_simp
  · intro i hne1 hne2 hT
    have hi : (i : ℕ) + 1 < L.length := by omega
    have hc := List.isChain_iff_getElem.mp h4 i hi
    simp only [PieceNonempty, Fin.val_castSucc, Fin.val_succ] at hne1 hne2
    rw [div_lt_div_iff_of_pos_right hkR] at hne1 hne2
    rw [hlo _ (by omega), ← h2.getElem_hi _ (by omega)] at hne1
    rw [hlo _ hi, ← h2.getElem_hi _ hi] at hne2
    exact hc hne1 hne2 hT
  · intro G j
    unfold TopComb.Necklace.classIncr share
    rw [Finset.sum_filter, list_sum_map_eq L _ hlen]
    refine sum_congr rfl (fun p _ ↦ ?_)
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hp := p.isLt
    rw [hlo p (by omega), ← h2.getElem_hi p (by omega)]

/-! ### Theorem 2.7 -/

theorem sum_range_unitRamp (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ m ∈ range n, unitRamp (y - m) = min y n := by
  induction n with
  | zero => simp [hy]
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    rcases le_total y n with h | h
    · rw [unitRamp_of_nonpos (by linarith), min_eq_left h, min_eq_left (by linarith), add_zero]
    · rw [min_eq_right h]
      rcases le_total y (n + 1) with h' | h'
      · have e : unitRamp (y - n) = y - n := by
          unfold unitRamp
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [min_eq_left h', e]
        ring
      · rw [min_eq_right h', unitRamp_of_one_le (by linarith)]

/-- For two kinds of beads, the two cumulative functions add up to the length. -/
theorem beadCDF_add {N : ℕ} (hN : 1 ≤ N) (b : Fin N → Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    beadCDF b 0 x + beadCDF b 1 x = x := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : ∑ i : Fin 2, beadCDF b i x = x := by
    unfold beadCDF
    rw [← sum_div, Finset.sum_fiberwise univ b (fun m ↦ unitRamp (N * x - m)),
      Fin.sum_univ_eq_sum_range (fun m ↦ unitRamp (N * x - m)) N,
      sum_range_unitRamp N (by nlinarith [hx.1]), min_eq_left (by nlinarith [hx.2])]
    field_simp
  simpa [Fin.sum_univ_two] using hsum

/-- **Theorem 2.7** of arXiv:1701.04955. A necklace with two kinds of beads, whose number of beads
of each kind is divisible by the number `k ≥ 1` of thieves, has a binary `k`-splitting of size
`2 (k - 1)`. -/
theorem theorem_2_7 {N k : ℕ} (hk : 1 ≤ k) (b : Fin N → Fin 2) (hb : ∀ i, k ∣ beadCount b i) :
    ∃ c : Fin (2 * (k - 1) + 2) → ℕ, ∃ T : Fin (2 * (k - 1) + 1) → Fin k,
      IsSplitting b c T ∧ IsBinary c T := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set F : ℝ → ℝ := fun y ↦ beadCDF b 0 (y / k) with hF
  have hFc : ContinuousOn F (Set.Icc 0 k) :=
    ((continuous_beadCDF b 0).comp (continuous_id.div_const _)).continuousOn
  obtain ⟨L, σ, hL⟩ := binaryClaim k hk (Nat.clog 2 k) (Nat.le_pow_clog one_lt_two k) (Fin k)
    (by simp) F hFc
  have hFsh := hL.2.2.2.2.2.1
  have hidsh := hL.2.2.2.2.1
  obtain ⟨t, ht, T, hbin, hincr⟩ := binary_cutSeq hk hL
  have heq0 : ∀ j, TopComb.Necklace.classIncr (beadCDF b 0) t T j = (F k - F 0) / k := by
    intro j
    rw [hincr, ← hFsh j]
  have heqid : ∀ j, TopComb.Necklace.classIncr id t T j = 1 / k := by
    intro j
    rw [hincr, show (fun y : ℝ ↦ id (y / k)) = fun y : ℝ ↦ id y / (k : ℝ) from rfl, share_div,
      hidsh]
  have heq : ∀ i j j', TopComb.Necklace.classIncr (beadCDF b i) t T j =
      TopComb.Necklace.classIncr (beadCDF b i) t T j' := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      intro i j j'
      have : beadCDF b i = fun _ ↦ 0 := by
        funext x
        simp [beadCDF]
      simp [this, TopComb.Necklace.classIncr]
    have h1 : ∀ j, TopComb.Necklace.classIncr (beadCDF b 1) t T j =
        TopComb.Necklace.classIncr id t T j - TopComb.Necklace.classIncr (beadCDF b 0) t T j := by
      intro j
      unfold TopComb.Necklace.classIncr
      rw [← sum_sub_distrib]
      refine sum_congr rfl (fun p _ ↦ ?_)
      have e1 := beadCDF_add hN b (ht.mem_Icc p.succ)
      have e2 := beadCDF_add hN b (ht.mem_Icc p.castSucc)
      simp only [id]
      linarith
    intro i j j'
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · rw [heq0, heq0]
    · rw [h1, h1, heq0, heq0, heqid, heqid]
  obtain ⟨c, hc, hne⟩ := lemma_2_3 hk b hb t ht T heq
  obtain ⟨σ', hσ', hadj⟩ := hbin
  exact ⟨c, T, hc, σ', hσ', fun i h1 h2 hT ↦ hadj i (hne _ h1) (hne _ h2) hT⟩

end FairDivisionKKM
