import SphericalRips.RipsSevenSound

/-!
# Seven-point stressed supports: relabelling

The hypotheses `Hyp` and the conclusion `Concl` of `RipsSevenSound` are invariant under the
permutations of `Fin 7` (`hyp_relabel`, `concl_of_relabel`). Hence a safe state stays safe after
relabelling (`safe_of_perm`, for a permutation given as a list of images and checked by
`validPerm`). This justifies the two relabelling steps of the search: `canonOK` (the link of `0`
becomes `1, 2, …, D`: `safe_canon`, `safe_starSearch`) and `rootOK` (any triangle becomes
`{0, 1, 2}`: `concl_of_rootOK`).
-/

namespace SphericalRips.SevenComb

open Finset

/-! ## Permutations given by lists -/

theorem validPerm_spec {s : List ℕ} (hs : validPerm s = true) :
    s.length = 7 ∧ (∀ j ∈ s, j < 7) ∧ s.Nodup := by
  simp only [validPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hs
  exact ⟨hs.1.1, hs.1.2, by simpa using hs.2⟩

theorem getD_lt {s : List ℕ} (hs : validPerm s = true) (j : ℕ) : s.getD j 0 < 7 := by
  obtain ⟨hl, hlt, -⟩ := validPerm_spec hs
  by_cases hj : j < s.length
  · rw [List.getD_eq_getElem _ _ hj]; exact hlt _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

/-- The map `j ↦ s[j]`. -/
def permFun (s : List ℕ) (hs : validPerm s = true) (j : Fin 7) : Fin 7 := ⟨s.getD j 0, getD_lt hs j⟩

theorem permFun_injective {s : List ℕ} (hs : validPerm s = true) :
    Function.Injective (permFun s hs) := by
  intro i j h
  obtain ⟨hl, -, hnd⟩ := validPerm_spec hs
  have h' := congrArg Fin.val h
  simp only [permFun] at h'
  rw [List.getD_eq_getElem _ _ (by rw [hl]; exact i.2),
    List.getD_eq_getElem _ _ (by rw [hl]; exact j.2)] at h'
  exact Fin.ext ((hnd.getElem_inj_iff).mp h')

/-- The permutation `j ↦ s[j]` of `Fin 7`. -/
noncomputable def permOf (s : List ℕ) (hs : validPerm s = true) : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective _ (permFun_injective hs).bijective_of_finite

theorem permOf_val {s : List ℕ} (hs : validPerm s = true) (j : Fin 7) :
    (permOf s hs j : ℕ) = s.getD j 0 := rfl

theorem testBit_permCode {s : List ℕ} (hs : validPerm s = true) (c k : ℕ) :
    (permCode s c).testBit k = true ↔
      ∃ j : Fin 7, c.testBit j = true ∧ (permOf s hs j : ℕ) = k := by
  rw [permCode, testBit_orFold]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨j, hj, hc, rfl⟩
    have hj7 : j < 7 := by simp [verts] at hj; omega
    exact ⟨⟨j, hj7⟩, hc, rfl⟩
  · rintro ⟨j, hc, rfl⟩
    exact ⟨j, verts_mem j, hc, rfl⟩

theorem dec_permCode {s : List ℕ} (hs : validPerm s = true) (c : ℕ) :
    dec (permCode s c) = (dec c).map (permOf s hs).toEmbedding := by
  ext v
  rw [mem_dec, testBit_permCode hs, Finset.mem_map]
  simp only [mem_dec, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j, hj, e⟩; exact ⟨j, hj, Fin.ext e⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem permCode_lt {s : List ℕ} (hs : validPerm s = true) (c : ℕ) : permCode s c < 2 ^ 7 :=
  orFold_lt _ _ _ _ (by norm_num) fun j _ => getD_lt hs j

theorem permCode_mem {s : List ℕ} (hs : validPerm s = true) {c : ℕ} (hc : c ∈ allTris) :
    permCode s c ∈ allTris := by
  have hcard : (dec (permCode s c)).card = 3 := by
    rw [dec_permCode hs, card_map, allTris_card c hc]
  obtain ⟨d, hd, e⟩ := exists_code hcard
  rw [← dec_inj (allTris_lt d hd) (permCode_lt hs c) e]
  exact hd

theorem testBit_permMask (s : List ℕ) (M d : ℕ) :
    (permMask s M).testBit d = true ↔ ∃ c ∈ allTris, M.testBit c = true ∧ permCode s c = d := by
  rw [permMask, testBit_orFold]
  simp

/-! ## Invariance of the hypotheses and of the conclusion -/

variable {τ : Finset (Fin 7) → Prop}

/-- The triangle set relabelled by `σ`. -/
def relabel (σ : Equiv.Perm (Fin 7)) (τ : Finset (Fin 7) → Prop) : Finset (Fin 7) → Prop :=
  fun T => τ (T.map σ.symm.toEmbedding)

theorem map_symm_map (σ : Equiv.Perm (Fin 7)) (T : Finset (Fin 7)) :
    (T.map σ.toEmbedding).map σ.symm.toEmbedding = T := by
  ext v; simp [Finset.mem_map_equiv]

theorem map_map_symm (σ : Equiv.Perm (Fin 7)) (T : Finset (Fin 7)) :
    (T.map σ.symm.toEmbedding).map σ.toEmbedding = T := by
  ext v; simp [Finset.mem_map_equiv]

theorem map_insert_erase (σ : Equiv.Perm (Fin 7)) (T : Finset (Fin 7)) (x j : Fin 7) :
    (insert x (T.erase j)).map σ.toEmbedding =
      insert (σ x) ((T.map σ.toEmbedding).erase (σ j)) := by
  rw [Finset.map_insert, Finset.map_erase]; rfl

theorem inA_relabel (σ : Equiv.Perm (Fin 7)) {x : Fin 7} {T : Finset (Fin 7)} :
    InA (relabel σ τ) x T ↔ InA τ (σ.symm x) (T.map σ.symm.toEmbedding) := by
  simp only [InA, relabel, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j hj => ?_⟩
    have := h3 _ hj
    rwa [map_insert_erase, Equiv.symm_apply_apply] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j hj => ?_⟩
    rw [map_insert_erase]
    exact h3 _ (by rwa [Equiv.apply_symm_apply])

theorem hyp_relabel (σ : Equiv.Perm (Fin 7)) (hH : Hyp τ) : Hyp (relabel σ τ) where
  card T h := by rw [← card_map σ.symm.toEmbedding]; exact hH.card _ h
  le_two a b hab T₁ T₂ T₃ h₁ h₂ h₃ a₁ b₁ a₂ b₂ a₃ b₃ := by
    have := hH.le_two (σ.symm a) (σ.symm b) (σ.symm.injective.ne hab) _ _ _ h₁ h₂ h₃
      (mem_map_of_mem _ a₁) (mem_map_of_mem _ b₁) (mem_map_of_mem _ a₂) (mem_map_of_mem _ b₂)
      (mem_map_of_mem _ a₃) (mem_map_of_mem _ b₃)
    simpa only [Finset.map_inj] using this
  two T h a ha b hb hab := by
    obtain ⟨T', h', ha', hb', hne⟩ := hH.two _ h (σ.symm a) (mem_map_of_mem _ ha) (σ.symm b)
      (mem_map_of_mem _ hb) (σ.symm.injective.ne hab)
    refine ⟨T'.map σ.toEmbedding, by simpa only [relabel, map_symm_map] using h',
      by rwa [Finset.mem_map_equiv], by rwa [Finset.mem_map_equiv], fun e => hne ?_⟩
    rw [← e, map_symm_map]
  deg v f hf hfv := hH.deg (σ.symm v) (fun i => (f i).map σ.symm.toEmbedding)
    (fun i j e => hf (Finset.map_inj.mp e)) (fun i => ⟨(hfv i).1, mem_map_of_mem _ (hfv i).2⟩)
  cone x := by
    obtain ⟨T, hT⟩ := hH.cone (σ.symm x)
    exact ⟨T.map σ.toEmbedding, (inA_relabel σ).mpr (by rwa [map_symm_map])⟩

theorem concl_of_relabel (σ : Equiv.Perm (Fin 7)) (h : Concl (relabel σ τ)) : Concl τ := by
  obtain ⟨L, hL, hc⟩ := h
  refine ⟨fun p => σ.symm (L p), σ.symm.injective.comp hL, fun x T hT => ?_⟩
  have hT' : InA (relabel σ τ) (σ x) (T.map σ.toEmbedding) :=
    (inA_relabel σ).mpr (by rwa [Equiv.symm_apply_apply, map_symm_map])
  obtain ⟨h1, h2⟩ := hc _ _ hT'
  refine ⟨fun i k hik hx => ?_, fun i k hik hx => ?_⟩
  · have := h1 i k hik (by rw [hx, Equiv.apply_symm_apply])
    rwa [Finset.mem_map_equiv] at this
  · obtain ⟨a, b⟩ := h2 i k hik (by rw [hx, Equiv.apply_symm_apply])
    exact ⟨by rwa [Finset.mem_map_equiv] at a, by rwa [Finset.mem_map_equiv] at b⟩

/-- **Relabelling a safe state.** -/
theorem safe_of_perm {s : List ℕ} (hs : validPerm s = true) {I X : ℕ}
    (h : Safe (permMask s I) (permMask s X)) : Safe I X := by
  intro τ hH hI hX
  refine concl_of_relabel (permOf s hs)
    (h _ (hyp_relabel _ hH) (fun d _ hb => ?_) (fun d _ hb => ?_))
  · obtain ⟨c, hc, hIc, rfl⟩ := (testBit_permMask s I d).mp hb
    show τ ((dec (permCode s c)).map _)
    rw [dec_permCode hs, map_symm_map]; exact hI c hc hIc
  · obtain ⟨c, hc, hXc, rfl⟩ := (testBit_permMask s X d).mp hb
    show ¬ τ ((dec (permCode s c)).map _)
    rw [dec_permCode hs, map_symm_map]; exact hX c hc hXc

/-! ## Closed edges -/

theorem testBit_closeX_aux {I d : ℕ} : ∀ (L : List (ℕ × ℕ × List ℕ)) (acc : ℕ),
    (L.foldl (fun acc e =>
      if cnt I e.2.2 = 2 then addBits acc (e.2.2.filter (fun c => !I.testBit c)) else acc)
      acc).testBit d = true →
    acc.testBit d = true ∨ ∃ e ∈ L, cnt I e.2.2 = 2 ∧ d ∈ e.2.2 ∧ I.testBit d = false := by
  intro L
  induction L with
  | nil => intro acc h; exact Or.inl h
  | cons e L ih =>
    intro acc h
    rw [List.foldl_cons] at h
    rcases ih _ h with h' | ⟨e', he', h'⟩
    · split_ifs at h' with h2
      · rcases testBit_addBits.mp h' with h'' | h''
        · exact Or.inl h''
        · obtain ⟨hd, hdI⟩ := List.mem_filter.mp h''
          exact Or.inr ⟨e, by simp, h2, hd, by simpa using hdI⟩
      · exact Or.inl h'
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h'⟩

theorem invX_closeX (hH : Hyp τ) {I X : ℕ} (hI : InvI τ I) (hX : InvX τ X) :
    InvX τ (closeX I X) := by
  intro d hd hb td
  rcases testBit_closeX_aux edgeTab X hb with h | ⟨e, he, h2, hde, hdI⟩
  · exact hX d hd h td
  · obtain ⟨ha, hb', hab, hnd, hmem, -⟩ := edgeTab_spec e he
    obtain ⟨f, hf, hfm⟩ := exists_inj_of_le_countP hnd (le_of_eq h2.symm : 2 ≤ cnt I e.2.2)
    have m := fun i => hmem _ (hfm i).1
    have hdf : ∀ i, d ≠ f i := fun i e => by rw [e, (hfm i).2] at hdI; exact Bool.noConfusion hdI
    have hd' := hmem d hde
    exact hH.not_three (a := ⟨e.1, ha⟩) (b := ⟨e.2.1, hb'⟩)
      (fun h => hab (congrArg Fin.val h)) (m 0).1 (m 1).1 hd
      (fun e => absurd (hf e) (by decide)) (Ne.symm (hdf 0)) (Ne.symm (hdf 1))
      (hI _ (m 0).1 (hfm 0).2) (hI _ (m 1).1 (hfm 1).2) td
      (mem_dec.mpr (m 0).2.1) (mem_dec.mpr (m 0).2.2) (mem_dec.mpr (m 1).2.1)
      (mem_dec.mpr (m 1).2.2) (mem_dec.mpr hd'.2.1) (mem_dec.mpr hd'.2.2)

/-! ## The star phase and the root -/

theorem safe_canon (hD : ∀ D, D = 3 ∨ D = 4 ∨ D = 5 → Safe (star D) (starX D)) {I X : ℕ}
    (h : canonOK I X = true) : Safe I X := by
  simp only [canonOK, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hs, D, hDm, hI', hX'⟩ := h
  have hsafe : Safe (permMask (relab (1 :: walk I 6 1 2)) I)
      (permMask (relab (1 :: walk I 6 1 2)) (closeX I X)) := by
    rw [hI']
    refine (hD D (by simpa using hDm)).mono fun c hc => ?_
    rw [← hX', Nat.testBit_and, Bool.and_eq_true] at hc
    exact hc.2
  intro τ hH hI hX
  exact safe_of_perm hs hsafe τ hH hI (invX_closeX hH hI hX)

/-- **Soundness of `starSearch`**, given the three searches from the stars. -/
theorem safe_starSearch (hD : ∀ D, D = 3 ∨ D = 4 ∨ D = 5 → Safe (star D) (starX D)) :
    ∀ f I X, starSearch f I X = true → Safe I X := by
  intro f
  induction f with
  | zero => intro I X h; simp [starSearch] at h
  | succ f ih =>
    intro I X h
    exact safe_step ih (safe_canon hD) h

/-- **The root**: every `τ` with `Hyp τ` has `Concl τ`, given the search from `{0, 1, 2}`. -/
theorem concl_of_rootOK (h7 : Safe (2 ^ 7) 0) (hr : rootOK = true) (hH : Hyp τ) : Concl τ := by
  obtain ⟨T, hT⟩ := hH.cone 0
  obtain ⟨c, hc, rfl⟩ := exists_code (hH.card _ hT.1)
  have hrc := List.all_eq_true.mp hr c hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hrc
  have hs : Safe (permMask (triRel c) (2 ^ c)) (permMask (triRel c) 0) := by
    rw [hrc.2]; exact h7.mono fun k hk => by simp at hk
  refine safe_of_perm hrc.1 hs τ hH (fun d _ hb => ?_) (fun d _ hb => by simp at hb)
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
  rw [← hb]; exact hT.1

end SphericalRips.SevenComb
