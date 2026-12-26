module

public import TopComb.Polytopes.AvoidingFaces
public import TopComb.Nerve.RelationFibers
public import Mathlib.Data.Set.Finite.List

/-!
# Strings of cells

This file has the combinatorial part of the theorem of Billera, Kapranov and Sturmfels on cellular
strings. A `StringSystem` consists of a poset of cells `F`, each with a bottom `bot F` and a top
`top F` in a partial order, `bot F < top F`; a smaller cell has a larger bottom and a smaller top.
A string from `w` to `m` is a list of cells `F₁, …, F_k` with `bot F₁ = w`, `top F_i = bot F_{i+1}`
and `top F_k = m`. Strings are ordered by refinement: `σ ≤ τ` if every cell of `σ` is below a cell
of `τ`.

* `TopComb.Polytopes.StringSystem.CellString S G w`: the poset of the strings of cells below `G` from
  `w` to `top G`.
* `TopComb.Polytopes.StringSystem.nonempty_homotopyEquiv_firstCell`: under a condition on the cells
  with given bottom, the map that takes a string to its first cell is a homotopy equivalence from the
  proper strings from `bot G` to `top G` to the poset of the cells below `G`, other than `G`, with
  the bottom `bot G`.

The proof is an application of Quillen's fiber lemma, by induction on the bottom of the strings.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Polytopes

/-- A poset of cells with a bottom and a top in a partial order. -/
structure StringSystem (𝓕 V : Type*) [PartialOrder 𝓕] [PartialOrder V] where
  /-- The bottom of a cell. -/
  bot : 𝓕 → V
  /-- The top of a cell. -/
  top : 𝓕 → V
  bot_lt_top : ∀ F, bot F < top F
  bot_le_bot : ∀ {F G}, F ≤ G → bot G ≤ bot F
  top_le_top : ∀ {F G}, F ≤ G → top F ≤ top G

namespace StringSystem

variable {𝓕 V : Type*} [PartialOrder 𝓕] [PartialOrder V] (S : StringSystem 𝓕 V)

/-- The list `F₁, …, F_k` is a **string from `w` to `m`**: `bot F₁ = w`, `top F_i = bot F_{i+1}`,
`top F_k = m`. -/
def IsString : V → V → List 𝓕 → Prop
  | w, m, [] => w = m
  | w, m, F :: l => S.bot F = w ∧ IsString (S.top F) m l

variable {S} {w u m : V} {F G : 𝓕} {l l' : List 𝓕}

@[simp] theorem isString_nil : S.IsString w m [] ↔ w = m := Iff.rfl

@[simp] theorem isString_cons : S.IsString w m (F :: l) ↔ S.bot F = w ∧ S.IsString (S.top F) m l :=
  Iff.rfl

theorem IsString.le (h : S.IsString w m l) : w ≤ m := by
  induction l generalizing w with
  | nil => exact le_of_eq h
  | cons F l ih => exact h.1 ▸ (S.bot_lt_top F).le.trans (ih h.2)

theorem IsString.le_bot (h : S.IsString w m l) (hF : F ∈ l) : w ≤ S.bot F := by
  induction l generalizing w with
  | nil => simp at hF
  | cons G l ih =>
    rcases List.mem_cons.1 hF with rfl | hF
    · exact h.1.ge
    · exact h.1 ▸ (S.bot_lt_top G).le.trans (ih h.2 hF)

theorem IsString.eq_nil (h : S.IsString m m l) : l = [] := by
  cases l with
  | nil => rfl
  | cons F l => exact absurd (h.1 ▸ S.bot_lt_top F) (h.2.le).not_gt

theorem IsString.eq_nil_of_eq (h : S.IsString w m l) (hw : w = m) : l = [] := by
  subst hw
  exact h.eq_nil

theorem IsString.append (h : S.IsString w u l) (h' : S.IsString u m l') :
    S.IsString w m (l ++ l') := by
  induction l generalizing w with
  | nil =>
    obtain rfl : w = u := h
    exact h'
  | cons F l ih => exact ⟨h.1, ih h.2⟩

theorem IsString.nodup (h : S.IsString w m l) : l.Nodup := by
  induction l generalizing w with
  | nil => exact List.nodup_nil
  | cons F l ih =>
    exact List.nodup_cons.2 ⟨fun hF => (S.bot_lt_top F).not_ge (h.2.le_bot hF), ih h.2⟩

/-- Refinement of lists: every cell of `l` is below a cell of `l'`. -/
def Refines (l l' : List 𝓕) : Prop := ∀ F ∈ l, ∃ G ∈ l', F ≤ G

theorem Refines.refl (l : List 𝓕) : Refines l l := fun F hF => ⟨F, hF, le_rfl⟩

theorem Refines.trans {l'' : List 𝓕} (h : Refines l l') (h' : Refines l' l'') : Refines l l'' :=
  fun F hF => by
    obtain ⟨G, hG, hFG⟩ := h F hF
    obtain ⟨H, hH, hGH⟩ := h' G hG
    exact ⟨H, hH, hFG.trans hGH⟩

/-- The first cells of comparable strings with the same start are comparable. -/
theorem Refines.head_le (h : S.IsString w m (F :: l)) (h' : S.IsString w u (G :: l'))
    (hr : Refines (F :: l) (G :: l')) : F ≤ G := by
  obtain ⟨K, hK, hFK⟩ := hr F List.mem_cons_self
  rcases List.mem_cons.1 hK with rfl | hK
  · exact hFK
  · have h1 := h'.2.le_bot hK
    have h2 := S.bot_le_bot hFK
    have h3 := S.bot_lt_top G
    rw [h.1, ← h'.1] at h2
    exact absurd (h1.trans h2) h3.not_ge

theorem Refines.tail (h : S.IsString (S.top F) m l) (hr : Refines (F :: l) (F :: l')) :
    Refines l l' := by
  intro K hK
  obtain ⟨K', hK', hKK'⟩ := hr K (List.mem_cons_of_mem F hK)
  rcases List.mem_cons.1 hK' with rfl | hK'
  · exact absurd ((S.bot_lt_top K).trans_le (S.top_le_top hKK')) (h.le_bot hK).not_gt
  · exact ⟨K', hK', hKK'⟩

theorem Refines.antisymm (h : S.IsString w m l) (h' : S.IsString w m l') (hr : Refines l l')
    (hr' : Refines l' l) : l = l' := by
  induction l generalizing l' w with
  | nil =>
    cases l' with
    | nil => rfl
    | cons G l' =>
      obtain ⟨_, h1, -⟩ := hr' G List.mem_cons_self
      exact absurd h1 List.not_mem_nil
  | cons F l ih =>
    cases l' with
    | nil =>
      obtain ⟨_, h1, -⟩ := hr F List.mem_cons_self
      exact absurd h1 List.not_mem_nil
    | cons G l' =>
      obtain rfl : F = G := le_antisymm (hr.head_le h h') (hr'.head_le h' h)
      rw [ih h.2 h'.2 (hr.tail h.2) (hr'.tail h'.2)]

variable (S) in
/-- **The poset of the strings** of cells below `G` from `w` to `top G`, ordered by refinement. -/
def CellString (G : 𝓕) (w : V) : Type _ :=
  {l : List 𝓕 // S.IsString w (S.top G) l ∧ ∀ F ∈ l, F ≤ G}

instance : PartialOrder (S.CellString G w) where
  le σ τ := Refines σ.1 τ.1
  le_refl σ := Refines.refl σ.1
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm σ τ h h' := Subtype.ext (h.antisymm σ.2.1 τ.2.1 h')

theorem CellString.le_def {σ τ : S.CellString G w} : σ ≤ τ ↔ Refines σ.1 τ.1 := Iff.rfl

instance [Finite 𝓕] : Finite (S.CellString G w) := by
  have := Fintype.ofFinite 𝓕
  have h : {l : List 𝓕 | S.IsString w (S.top G) l ∧ ∀ F ∈ l, F ≤ G}.Finite := by
    refine Set.Finite.subset (List.finite_length_le 𝓕 (Fintype.card 𝓕)) ?_
    exact fun l hl => hl.1.nodup.length_le_card
  exact h.to_subtype

theorem CellString.ne_nil (hw : w ≠ S.top G) (σ : S.CellString G w) : σ.1 ≠ [] := fun h => by
  have h1 := σ.2.1
  rw [h] at h1
  exact hw h1

/-- The first cell of a string. -/
def CellString.first (hw : w ≠ S.top G) (σ : S.CellString G w) : 𝓕 := σ.1.head (σ.ne_nil hw)

theorem CellString.eq_cons (hw : w ≠ S.top G) (σ : S.CellString G w) :
    σ.1 = σ.first hw :: σ.1.tail := (List.cons_head_tail _).symm

theorem CellString.isString_cons_first (hw : w ≠ S.top G) (σ : S.CellString G w) :
    S.IsString w (S.top G) (σ.first hw :: σ.1.tail) := σ.eq_cons hw ▸ σ.2.1

theorem CellString.first_le (hw : w ≠ S.top G) (σ : S.CellString G w) : σ.first hw ≤ G :=
  σ.2.2 _ (List.head_mem _)

theorem CellString.first_mono (hw : w ≠ S.top G) {σ τ : S.CellString G w} (h : σ ≤ τ) :
    σ.first hw ≤ τ.first hw := by
  refine Refines.head_le (σ.isString_cons_first hw) (τ.isString_cons_first hw) ?_
  rw [← σ.eq_cons hw, ← τ.eq_cons hw]
  exact h

/-- Cutting a string at the top of `H`. -/
theorem IsString.filter [DecidablePred (· ≤ G)] (h : S.IsString w m l) (hw : w ≤ S.top G)
    (hm : S.top G ≤ m) (hl : ∀ K ∈ l, K ≤ G ∨ S.top G ≤ S.bot K) :
    S.IsString w (S.top G) (l.filter (· ≤ G)) := by
  induction l generalizing w with
  | nil =>
    obtain rfl : w = m := h
    exact le_antisymm hw hm
  | cons K l ih =>
    by_cases hK : K ≤ G
    · rw [List.filter_cons_of_pos (by simpa using hK)]
      exact ⟨h.1, ih h.2 (S.top_le_top hK) fun K' hK' => hl K' (List.mem_cons_of_mem K hK')⟩
    · have h1 : S.top G ≤ w := h.1 ▸ (hl K List.mem_cons_self).resolve_left hK
      rw [List.filter_eq_nil_iff.2]
      · exact le_antisymm hw h1
      · intro K' hK'
        have h2 := h.le_bot hK'
        simp only [decide_eq_true_eq]
        exact fun h3 => absurd ((S.bot_lt_top K').trans_le (S.top_le_top h3)) (h1.trans h2).not_gt

variable [Finite 𝓕]

/-- The cells below `G` with the bottom `w` that satisfy `p`. -/
abbrev FirstCell (S : StringSystem 𝓕 V) (G : 𝓕) (w : V) (p : 𝓕 → Prop) : Type _ :=
  {F : 𝓕 // F ≤ G ∧ S.bot F = w ∧ p F}

/-- **The first cell**: if the posets of the strings that continue a cell `y` with the bottom `w`
inside a cell `z ≥ y` are contractible, then the map to the first cell is a homotopy equivalence. The
condition `p` restricts the first cells. -/
theorem nonempty_homotopyEquiv_first (hw : w ≠ S.top G) (p : 𝓕 → Prop)
    (ih : ∀ y z, y ≤ z → z ≤ G → S.bot y = w →
      ContractibleSpace (orderComplex (S.CellString z (S.top y))).Realization) :
    Nonempty ((orderComplex {σ : S.CellString G w // p (σ.first hw)}).Realization ≃ₕ
      (orderComplex (FirstCell S G w p)).Realization) := by
  classical
  have hG : S.bot G ≤ S.top G := (S.bot_lt_top G).le
  let φ : {σ : S.CellString G w // p (σ.first hw)} →o FirstCell S G w p :=
    { toFun := fun σ => ⟨σ.1.first hw, σ.1.first_le hw, (σ.1.isString_cons_first hw).1, σ.2⟩
      monotone' := fun _ _ h => CellString.first_mono hw h }
  obtain ⟨e, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_ge φ fun y => by
    -- the strings `y, ρ₁, ρ₂, …`
    have hC := ih y.1 G y.2.1 le_rfl y.2.2.1
    let ι : S.CellString G (S.top y.1) →o
        {σ : {σ : S.CellString G w // p (σ.first hw)} // y ≤ φ σ} :=
      { toFun := fun ρ => ⟨⟨⟨y.1 :: ρ.1, ⟨y.2.2.1, ρ.2.1⟩, fun F hF => by
            rcases List.mem_cons.1 hF with rfl | hF
            · exact y.2.1
            · exact ρ.2.2 F hF⟩, y.2.2.2⟩, le_rfl⟩
        monotone' := fun ρ ρ' h F hF => by
          rcases List.mem_cons.1 hF with rfl | hF
          · exact ⟨_, List.mem_cons_self, le_rfl⟩
          · obtain ⟨F', hF', hFF'⟩ := h F hF
            exact ⟨F', List.mem_cons_of_mem _ hF', hFF'⟩ }
    obtain ⟨e, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap ι fun σ => by
      set H := σ.1.1.first hw with hH
      have hyH : y.1 ≤ H := σ.2
      have hHstr := σ.1.1.isString_cons_first hw
      have hHG : H ≤ G := σ.1.1.first_le hw
      have hcons : σ.1.1.1 = H :: σ.1.1.1.tail := σ.1.1.eq_cons hw
      have hD := ih y.1 H hyH hHG y.2.2.1
      -- the cells of a refinement of `H, σ'` are below `H` or above the top of `H`
      have hcell : ∀ K : 𝓕, (∃ K' ∈ σ.1.1.1, K ≤ K') → K ≤ H ∨ S.top H ≤ S.bot K := by
        rintro K ⟨K', hK', hKK'⟩
        rw [hcons] at hK'
        rcases List.mem_cons.1 hK' with rfl | hK'
        · exact Or.inl hKK'
        · exact Or.inr ((hHstr.2.le_bot hK').trans (S.bot_le_bot hKK'))
      have hcell' : ∀ (ρ : {ρ : S.CellString G (S.top y.1) // ι ρ ≤ σ}), ∀ K ∈ ρ.1.1,
          K ≤ H ∨ S.top H ≤ S.bot K := fun ρ K hK =>
        hcell K (ρ.2 K (List.mem_cons_of_mem _ hK))
      let a : S.CellString H (S.top y.1) →o {ρ : S.CellString G (S.top y.1) // ι ρ ≤ σ} :=
        { toFun := fun x => ⟨⟨x.1 ++ σ.1.1.1.tail, x.2.1.append hHstr.2, fun F hF => by
              rcases List.mem_append.1 hF with hF | hF
              · exact (x.2.2 F hF).trans hHG
              · exact σ.1.1.2.2 F (List.mem_of_mem_tail hF)⟩, fun F hF => by
              change ∃ K ∈ σ.1.1.1, F ≤ K
              rw [hcons]
              rcases List.mem_cons.1 hF with rfl | hF
              · exact ⟨H, List.mem_cons_self, hyH⟩
              · rcases List.mem_append.1 hF with hF | hF
                · exact ⟨H, List.mem_cons_self, x.2.2 F hF⟩
                · exact ⟨F, List.mem_cons_of_mem _ hF, le_rfl⟩⟩
          monotone' := fun x x' h F hF => by
            rcases List.mem_append.1 hF with hF | hF
            · obtain ⟨F', hF', hFF'⟩ := h F hF
              exact ⟨F', List.mem_append_left _ hF', hFF'⟩
            · exact ⟨F, List.mem_append_right _ hF, le_rfl⟩ }
      let b : {ρ : S.CellString G (S.top y.1) // ι ρ ≤ σ} →o S.CellString H (S.top y.1) :=
        { toFun := fun ρ => ⟨ρ.1.1.filter (· ≤ H),
            ρ.1.2.1.filter (S.top_le_top hyH) (S.top_le_top hHG) (hcell' ρ),
            fun F hF => by simpa using (List.mem_filter.1 hF).2⟩
          monotone' := fun ρ ρ' h F hF => by
            obtain ⟨hF1, hF2⟩ := List.mem_filter.1 hF
            obtain ⟨F', hF', hFF'⟩ := h F hF1
            have hFH : F ≤ H := by simpa using hF2
            refine ⟨F', List.mem_filter.2 ⟨hF', ?_⟩, hFF'⟩
            rcases hcell' ρ' F' hF' with h1 | h1
            · simpa using h1
            · exact absurd ((S.bot_lt_top F).trans_le (S.top_le_top hFH))
                (h1.trans (S.bot_le_bot hFF')).not_gt }
      refine Nerve.contractibleSpace_orderComplex_of_le a b fun ρ K hK => ?_
      rcases hcell' ρ K hK with h1 | h1
      · exact ⟨K, List.mem_append_left _ (List.mem_filter.2 ⟨hK, by simpa using h1⟩), le_rfl⟩
      · obtain ⟨K', hK', hKK'⟩ := ρ.2 K (List.mem_cons_of_mem _ hK)
        rw [hcons] at hK'
        rcases List.mem_cons.1 hK' with rfl | hK'
        · exact absurd ((S.bot_lt_top K).trans_le (S.top_le_top hKK')) h1.not_gt
        · exact ⟨K', List.mem_append_right _ hK', hKK'⟩
    exact e.symm.contractibleSpace
  exact ⟨e⟩

/-- **Strings from the top of a cell are contractible**, if the posets of the cells below `G` with
the bottom `top y`, for `y ≤ G` with `top y ≠ top G`, are contractible. -/
theorem contractibleSpace_cellString
    (hS : ∀ y G, y ≤ G → S.top y ≠ S.top G →
      ContractibleSpace (orderComplex (FirstCell S G (S.top y) fun _ => True)).Realization)
    (y G : 𝓕) (hy : y ≤ G) :
    ContractibleSpace (orderComplex (S.CellString G (S.top y))).Realization := by
  classical
  have hwf : WellFounded fun y y' : 𝓕 => S.top y' < S.top y :=
    have : IsTrans 𝓕 fun y y' => S.top y' < S.top y := ⟨fun _ _ _ h h' => h'.trans h⟩
    have : Std.Irrefl fun y y' : 𝓕 => S.top y' < S.top y := ⟨fun _ h => h.false⟩
    Finite.wellFounded_of_trans_of_irrefl _
  induction y using hwf.induction generalizing G with
  | _ y ih =>
    by_cases hw : S.top y = S.top G
    · refine Nerve.contractibleSpace_realization_orderComplex_of_forall_le
        (⟨[], hw, by simp⟩ : S.CellString G (S.top y)) fun σ => ?_
      intro F hF
      rw [σ.2.1.eq_nil_of_eq hw] at hF
      exact absurd hF List.not_mem_nil
    · have := hS y G hy hw
      obtain ⟨e⟩ := nonempty_homotopyEquiv_first hw (fun _ => True) fun z z' hz hz' hzw =>
        ih z (hzw ▸ S.bot_lt_top z) z' hz
      have h1 := e.contractibleSpace
      exact contractibleSpace_of_orderIso
        { toFun := fun σ => σ.1
          invFun := fun σ => ⟨σ, trivial⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl } h1

/-- **The proper strings of `G`**: under the condition of `contractibleSpace_cellString`, the poset of
the strings from `bot G` to `top G` other than `[G]` is homotopy equivalent to the poset of the cells
below `G`, other than `G`, with the bottom `bot G`. -/
theorem nonempty_homotopyEquiv_firstCell
    (hS : ∀ y G, y ≤ G → S.top y ≠ S.top G →
      ContractibleSpace (orderComplex (FirstCell S G (S.top y) fun _ => True)).Realization)
    (G : 𝓕) :
    Nonempty ((orderComplex {σ : S.CellString G (S.bot G) // σ.1 ≠ [G]}).Realization ≃ₕ
      (orderComplex (FirstCell S G (S.bot G) (· ≠ G))).Realization) := by
  classical
  have hw : S.bot G ≠ S.top G := (S.bot_lt_top G).ne
  obtain ⟨e⟩ := nonempty_homotopyEquiv_first hw (· ≠ G) fun y z hy _ _ =>
    contractibleSpace_cellString hS y z hy
  have hiff : ∀ σ : S.CellString G (S.bot G), σ.1 ≠ [G] ↔ σ.first hw ≠ G := by
    intro σ
    rw [not_iff_not]
    constructor
    · intro h
      have := σ.eq_cons hw
      rw [h] at this
      exact (List.cons.inj this).1.symm
    · intro h
      have h1 := σ.isString_cons_first hw
      have h2 := σ.eq_cons hw
      rw [h] at h1 h2
      rw [h2, h1.2.eq_nil]
  let i : {σ : S.CellString G (S.bot G) // σ.1 ≠ [G]} ≃o
      {σ : S.CellString G (S.bot G) // σ.first hw ≠ G} :=
    { toFun := fun σ => ⟨σ.1, (hiff _).1 σ.2⟩
      invFun := fun σ => ⟨σ.1, (hiff _).2 σ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨(Nerve.orderComplexHomeomorphOfOrderIso i).toHomotopyEquiv.trans e⟩

end StringSystem

end TopComb.Polytopes
