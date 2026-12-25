module

public import TopComb.ConfigurationCells.CellTrees

@[expose] public section

/-!
# The order of the labels in a tree and the boundary

Two different labels `p`, `q` of a tree lie in the same groups down to some level `r` and in
different groups after it.

* `CellTree.Rel t p q r`: this level is `r`, and `p` comes before `q`;
* `CellTree.Low t p q r`: the level is `r` and `p` comes before `q`, or the level is less than `r`;
* `CellTree.mem_boundary_iff`: for trees `s` and `t` with the same labels, `t` with different labels
  and `dim s = dim t + 1`, the tree `s` belongs to the boundary of `t` if and only if `Rel t p q r`
  implies `Low s p q r`.

In the proof of `CellTree.face_word` the tree `s` is replaced by a family of trees `ys`, with
no condition on labels in different members of the family (`CellTree.IsFace`).
-/

namespace TopComb.ConfigurationCells

namespace CellTree

variable {α : Type} {d : ℕ}

/-- The label `p` lies in an earlier letter of the word than the label `q`. -/
def Before : List (CellTree α d) → α → α → Prop
  | [], _, _ => False
  | x :: t, p, q => (p ∈ labels x ∧ q ∈ labels (d := d + 1) t) ∨ Before t p q

/-- The labels `p` and `q` are separated on level `r`, and `p` comes before `q`. -/
def Rel : {d : ℕ} → CellTree α d → α → α → ℕ → Prop
  | 0, _, _, _, _ => False
  | _ + 1, t, p, q, 0 => Before t p q
  | _ + 1, (t : List _), p, q, r + 1 => ∃ x ∈ t, Rel x p q r

/-- The labels `p` and `q` are separated on a level less than `r`, or on level `r` with `p`
before `q`. -/
def Low : {d : ℕ} → CellTree α d → α → α → ℕ → Prop
  | 0, _, _, _, _ => False
  | _ + 1, t, p, q, 0 => Before t p q
  | _ + 1, (t : List _), p, q, r + 1 => (∃ x ∈ t, Low x p q r) ∨ Before t p q ∨ Before t q p

/-- The condition on a family of trees that is satisfied by the parts of a tree in the
boundary. -/
def IsFace (ys : List (CellTree α d)) (x : CellTree α d) : Prop :=
  ∀ p q r, Rel x p q r → (∃ y ∈ ys, Low y p q r) ∨ ¬ ∃ y ∈ ys, p ∈ labels y ∧ q ∈ labels y

theorem mem_labels_word {t : List (CellTree α d)} {p : α} :
    p ∈ labels (d := d + 1) t ↔ ∃ x ∈ t, p ∈ labels x := List.mem_flatMap

theorem mem_labels_append {s t : List (CellTree α d)} {p : α} :
    p ∈ labels (d := d + 1) (s ++ t) ↔ p ∈ labels (d := d + 1) s ∨ p ∈ labels (d := d + 1) t := by
  simp only [mem_labels_word, List.mem_append, or_and_right, exists_or]

theorem Before.mem {t : List (CellTree α d)} {p q : α} (h : Before t p q) :
    p ∈ labels (d := d + 1) t ∧ q ∈ labels (d := d + 1) t := by
  induction t with
  | nil => exact h.elim
  | cons x t ih =>
    rw [labels_cons, List.mem_append, List.mem_append]
    rcases h with h | h
    · exact ⟨.inl h.1, .inr h.2⟩
    · exact ⟨.inr (ih h).1, .inr (ih h).2⟩

theorem Rel.mem {t : CellTree α d} {p q : α} {r : ℕ} (h : Rel t p q r) :
    p ∈ labels t ∧ q ∈ labels t := by
  induction d generalizing r with
  | zero => exact h.elim
  | succ d ih =>
    cases r with
    | zero => exact Before.mem h
    | succ r =>
      obtain ⟨x, hx, h⟩ := h
      exact ⟨mem_labels_word.mpr ⟨x, hx, (ih h).1⟩, mem_labels_word.mpr ⟨x, hx, (ih h).2⟩⟩

theorem Low.mem {t : CellTree α d} {p q : α} {r : ℕ} (h : Low t p q r) :
    p ∈ labels t ∧ q ∈ labels t := by
  induction d generalizing r with
  | zero => exact h.elim
  | succ d ih =>
    cases r with
    | zero => exact Before.mem h
    | succ r =>
      rcases h with ⟨x, hx, h⟩ | h | h
      · exact ⟨mem_labels_word.mpr ⟨x, hx, (ih h).1⟩, mem_labels_word.mpr ⟨x, hx, (ih h).2⟩⟩
      · exact h.mem
      · exact h.mem.symm

theorem before_append {s t : List (CellTree α d)} {p q : α} : Before (s ++ t) p q ↔
    Before s p q ∨ Before t p q ∨ p ∈ labels (d := d + 1) s ∧ q ∈ labels (d := d + 1) t := by
  induction s with
  | nil => simp [Before, mem_labels_word]
  | cons x s ih =>
    rw [List.cons_append, Before, Before, ih, labels_cons, List.mem_append, mem_labels_append]
    tauto

theorem not_before {t : List (CellTree α d)} (hn : (labels (d := d + 1) t).Nodup)
    {x : CellTree α d} (hx : x ∈ t) {p q : α} (hp : p ∈ labels x) (hq : q ∈ labels x) :
    ¬ Before t p q := by
  induction t with
  | nil => exact id
  | cons y t ih =>
    obtain ⟨-, h₁, h₂⟩ := List.nodup_append.mp hn
    rcases List.mem_cons.mp hx with rfl | hx
    · rintro (h | h)
      · exact h₂ q hq q h.2 rfl
      · exact h₂ p hp p h.mem.1 rfl
    · rintro (h | h)
      · exact h₂ p h.1 p (mem_labels_word.mpr ⟨x, hx, hp⟩) rfl
      · exact ih h₁ hx h

/-- If every label with the property `A` comes before every label without it, the word is divided
into two words. -/
theorem exists_append_of_before (A : α → Prop) (y : List (CellTree α d))
    (hn : (labels (d := d + 1) y).Nodup)
    (h : ∀ p ∈ labels (d := d + 1) y, ∀ q ∈ labels (d := d + 1) y, A p → ¬ A q → Before y p q) :
    ∃ w : List (CellTree α d) × List (CellTree α d), y = w.1 ++ w.2 ∧
      (∀ p ∈ labels (d := d + 1) w.1, A p) ∧ ∀ p ∈ labels (d := d + 1) w.2, ¬ A p := by
  induction y with
  | nil => exact ⟨([], []), rfl, by simp [labels_word], by simp [labels_word]⟩
  | cons x y ih =>
    obtain ⟨-, h₁, h₂⟩ := List.nodup_append.mp hn
    by_cases hA : ∀ p ∈ labels x, A p
    · obtain ⟨w, rfl, hw₁, hw₂⟩ := ih h₁ fun p hp q hq hAp hAq ↦
        (h p (List.mem_append_right _ hp) q (List.mem_append_right _ hq) hAp hAq).resolve_left
          fun h' ↦ h₂ p h'.1 p hp rfl
      refine ⟨(x :: w.1, w.2), rfl, fun p hp ↦ ?_, hw₂⟩
      exact (List.mem_append.mp hp).elim (hA p) (hw₁ p)
    · push Not at hA
      obtain ⟨q, hq, hAq⟩ := hA
      refine ⟨([], x :: y), rfl, by simp [labels_word], fun p hp hAp ↦ ?_⟩
      rcases h p hp q (List.mem_append_left _ hq) hAp hAq with h | h
      · exact h₂ q hq q h.2 rfl
      · exact h₂ q hq q h.mem.2 rfl

theorem Low.of_append {s t : List (CellTree α d)} {p q : α} {r : ℕ}
    (h : Low (d := d + 1) (s ++ t) p q r) (hp : p ∉ labels (d := d + 1) s)
    (hq : q ∉ labels (d := d + 1) s) : Low (d := d + 1) t p q r := by
  have hb (p q) (hp : p ∉ labels (d := d + 1) s) (h : Before (s ++ t) p q) : Before t p q := by
    rcases before_append.mp h with h | h | h
    · exact absurd h.mem.1 hp
    · exact h
    · exact absurd h.1 hp
  cases r with
  | zero => exact hb p q hp h
  | succ r =>
    rcases h with ⟨x, hx, h⟩ | h | h
    · refine .inl ⟨x, (List.mem_append.mp hx).resolve_left fun hx ↦ hp ?_, h⟩
      exact mem_labels_word.mpr ⟨x, hx, h.mem.1⟩
    · exact .inr (.inl (hb p q hp h))
    · exact .inr (.inr (hb q p hq h))

/-! ### Families of trees -/

theorem flatMap_sublist {β γ : Type} (l : List β) {f g : β → List γ}
    (h : ∀ b, (f b).Sublist (g b)) : (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact .slnil
  | cons b l ih => exact (h b).append ih

/-- The sum of the dimensions of a family of trees. -/
def sumDim (ys : List (CellTree α d)) : ℕ := (ys.map dim).sum

theorem dim_eq_sumDim (t : List (CellTree α d)) : dim (d := d + 1) t = sumDim t + t.length := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    rw [dim_cons, ih, sumDim, sumDim, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem sumDim_cons (y : CellTree α d) (ys : List (CellTree α d)) :
    sumDim (y :: ys) = dim y + sumDim ys := by simp [sumDim]

theorem sumDim_append (s t : List (CellTree α d)) : sumDim (s ++ t) = sumDim s + sumDim t := by
  simp [sumDim]

/-- The conclusion for a family `ys` of trees of level `d` and a tree `x`. -/
def FaceBound (ys : List (CellTree α d)) (x : CellTree α d) : Prop :=
  dim x ≤ sumDim ys ∧
    (sumDim ys = dim x → ys = [x] ∨ (∃ p ∈ splitting x, ys = [p.1, p.2]) ∨ 3 ≤ ys.length) ∧
    (sumDim ys = dim x + 1 → ys.length = 1 → ∃ y ∈ boundary x, ys = [y])

/-- The conclusion for a family `ys` of words and a word `x`; here empty words are admitted. -/
def WordBound (ys : List (List (CellTree α d))) (x : List (CellTree α d)) : Prop :=
  dim (d := d + 1) x ≤ sumDim (d := d + 1) ys ∧
    (sumDim (d := d + 1) ys = dim (d := d + 1) x →
      (∀ y, ys = [y] → y = x) ∧ ∀ y y', ys = [y, y'] → (y, y') ∈ splits x) ∧
    (sumDim (d := d + 1) ys = dim (d := d + 1) x + 1 →
      ∀ y, ys = [y] → y ∈ wordBoundary boundary splitting x)

theorem wordBound_nil {ys : List (List (CellTree α d))} (h : ∀ y ∈ ys, y = []) :
    WordBound ys [] := by
  have h₀ : sumDim (d := d + 1) ys = 0 := by
    refine List.sum_eq_zero fun n hn ↦ ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
    rw [h y hy]
    rfl
  refine ⟨Nat.zero_le _, fun _ ↦ ⟨fun y hy ↦ h y (by simp [hy]), fun y y' hy ↦ ?_⟩,
    fun h₁ ↦ ?_⟩
  · rw [h y (by simp [hy]), h y' (by simp [hy])]
    exact List.mem_singleton_self _
  · rw [h₀] at h₁
    exact absurd h₁.symm (Nat.succ_ne_zero _)

/-- The step for the first letter `c`: the family `ys` consists of the words `w.1 ++ w.2`, `w ∈ ws`,
the letters of all words `w.1` are a family for `c`, and the words `w.2` are a family for `x`. -/
theorem wordBound_cons {c : CellTree α d} {x : List (CellTree α d)}
    {ws : List (List (CellTree α d) × List (CellTree α d))}
    (h₁ : FaceBound (ws.flatMap Prod.fst) c) (h₂ : WordBound (ws.map Prod.snd) x)
    (h₀ : ws.flatMap Prod.fst ≠ []) : WordBound (ws.map fun w ↦ w.1 ++ w.2) (c :: x) := by
  have hsum : sumDim (d := d + 1) (ws.map fun w ↦ w.1 ++ w.2) =
      sumDim (ws.flatMap Prod.fst) + (ws.flatMap Prod.fst).length +
        sumDim (d := d + 1) (ws.map Prod.snd) := by
    clear h₁ h₂ h₀
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have h₁ := sumDim_cons (d := d + 1) (w.1 ++ w.2) (ws.map fun w ↦ w.1 ++ w.2)
      have h₂ := sumDim_cons (d := d + 1) w.2 (ws.map Prod.snd)
      have h₃ := dim_eq_sumDim (w.1 ++ w.2)
      have h₄ := dim_eq_sumDim w.2
      rw [sumDim_append, List.length_append] at h₃
      rw [List.flatMap_cons, sumDim_append, List.length_append]
      exact h₁.trans (by rw [ih, h₃]; exact Eq.trans (by omega) (congrArg _ h₂.symm))
  obtain ⟨a₁, a₂, a₃⟩ := h₁
  obtain ⟨b₁, b₂, b₃⟩ := h₂
  have hlen := List.length_pos_iff.mpr h₀
  have hdim := dim_cons c x
  refine ⟨by omega, fun h ↦ ?_, fun h y hy ↦ ?_⟩
  · -- the letters of the words `w.1` are only the letter `c`
    have hz : ws.flatMap Prod.fst = [c] := by
      rcases a₂ (by omega) with h' | ⟨p, -, h'⟩ | h'
      · exact h'
      · have h' : _ = 2 := congrArg List.length h'
        omega
      · omega
    obtain ⟨b₂, b₂'⟩ := b₂ (by omega)
    constructor
    · intro y hy
      obtain ⟨w, rfl, rfl⟩ := List.map_eq_singleton_iff.mp hy
      have : w.1 = [c] := by simpa using hz
      rw [this, b₂ w.2 rfl]
      rfl
    · intro y y' hy
      obtain ⟨w, ws', rfl, rfl, hy'⟩ := List.map_eq_cons_iff.mp hy
      obtain ⟨w', rfl, rfl⟩ := List.map_eq_singleton_iff.mp hy'
      have hm := b₂' w.2 w'.2 rfl
      have hz : w.1 ++ w'.1 = [c] := by simpa using hz
      rcases List.append_eq_singleton_iff.mp hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact mem_splits_cons.mpr (.inr ⟨w'.2, by rw [h₂]; rfl, by rw [h₁]; exact hm⟩)
      · exact mem_splits_cons.mpr (.inl ⟨w.2, by rw [h₁]; rfl, by rw [h₂]; exact hm⟩)
  · obtain ⟨w, rfl, rfl⟩ := List.map_eq_singleton_iff.mp hy
    simp only [List.flatMap_singleton, List.map_cons, List.map_nil] at *
    by_cases hd : sumDim (d := d + 1) [w.2] = dim (d := d + 1) x
    · obtain rfl := (b₂ hd).1 w.2 rfl
      by_cases h1 : w.1.length = 1
      · obtain ⟨b, hb, h'⟩ := a₃ (by omega) h1
        rw [h']
        exact mem_wordBoundary_cons.mpr (.inl ⟨b, hb, rfl⟩)
      · rcases a₂ (by omega) with h' | ⟨p, hp, h'⟩ | h'
        · rw [h'] at h1
          exact absurd rfl h1
        · rw [h']
          exact mem_wordBoundary_cons.mpr (.inr (.inl ⟨p, hp, rfl⟩))
        · omega
    · have hz : w.1 = [c] := by
        rcases a₂ (by omega) with h' | ⟨p, -, h'⟩ | h'
        · exact h'
        · have h' : _ = 2 := congrArg List.length h'
          omega
        · omega
      have h₁ : sumDim w.1 = dim c := by rw [hz]; exact Nat.add_zero _
      have h₂ : w.1.length = 1 := congrArg List.length hz
      rw [hz]
      exact mem_wordBoundary_cons.mpr (.inr (.inr ⟨w.2, b₃ (by omega) w.2 rfl, rfl⟩))

/-- The step from the letters to the words. -/
theorem wordBound_of_isFace
    (ih : ∀ (c : CellTree α d) (z : List (CellTree α d)), IsFull c → (∀ b ∈ z, IsFull b) →
      (labels c).Nodup → (labels (d := d + 1) z).Nodup →
      (∀ p, p ∈ labels (d := d + 1) z ↔ p ∈ labels c) → IsFace z c → FaceBound z c)
    (x : List (CellTree α d)) (ys : List (List (CellTree α d))) (hx : ∀ c ∈ x, IsFull c)
    (hy : ∀ y ∈ ys, ∀ b ∈ y, IsFull b) (hxn : (labels (d := d + 1) x).Nodup)
    (hyn : (labels (d := d + 2) ys).Nodup)
    (hm : ∀ p, p ∈ labels (d := d + 2) ys ↔ p ∈ labels (d := d + 1) x)
    (hf : IsFace (d := d + 1) ys x) : WordBound ys x := by
  induction x generalizing ys with
  | nil =>
    refine wordBound_nil fun y hy' ↦ List.eq_nil_iff_forall_not_mem.mpr fun b hb ↦ ?_
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (hy y hy' b hb).labels_ne_nil
    exact List.not_mem_nil ((hm p).mp (List.mem_flatMap.mpr ⟨y, hy',
      List.mem_flatMap.mpr ⟨b, hb, hp⟩⟩))
  | cons c x ihx =>
    obtain ⟨hc, hx⟩ := List.forall_mem_cons.mp hx
    obtain ⟨hcn, hxn, hcx⟩ := List.nodup_append.mp hxn
    -- the words of the family are divided at the labels of `c`
    have hyn' (y) (hy : y ∈ ys) : (labels (d := d + 1) y).Nodup :=
      (List.nodup_flatMap.mp hyn).1 y hy
    have hys (y) (hy : y ∈ ys) (p) (hp : p ∈ labels (d := d + 1) y) :
        p ∈ labels c ∨ p ∈ labels (d := d + 1) x :=
      List.mem_append.mp ((hm p).mp (List.mem_flatMap.mpr ⟨y, hy, hp⟩))
    have huniq (y) (hy : y ∈ ys) (y') (hy' : y' ∈ ys) (p) (hp : p ∈ labels (d := d + 1) y)
        (hp' : p ∈ labels (d := d + 1) y') (q) (hq : q ∈ labels (d := d + 1) y) :
        q ∈ labels (d := d + 1) y' := by
      by_contra hq'
      have hne : y ≠ y' := fun h ↦ hq' (h ▸ hq)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy'
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hyn).2
      rcases lt_trichotomy i j with h | rfl | h
      · exact hpw i j hi hj h hp hp'
      · exact hne rfl
      · exact hpw j i hj hi h hp' hp
    have hcut (y) (hy : y ∈ ys) := exists_append_of_before (· ∈ labels c) y (hyn' y hy)
      fun p hp q hq hAp hAq ↦ by
        have hq' := (hys y hy q hq).resolve_left hAq
        rcases hf p q 0 (.inl ⟨hAp, hq'⟩) with ⟨y', hy', h⟩ | h
        · have h : Before y' p q := h
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy'
          have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hyn).2
          rcases lt_trichotomy i j with h' | rfl | h'
          · exact absurd h.mem.1 (hpw i j hi hj h' hp)
          · exact h
          · exact absurd hp (hpw j i hj hi h' h.mem.1)
        · exact absurd ⟨y, hy, hp, hq⟩ h
    choose! f hf₁ hf₂ hf₃ using hcut
    obtain ⟨ws, hws, hws₂, hws₃⟩ : ∃ ws : List (List (CellTree α d) × List (CellTree α d)),
        ys = ws.map (fun w ↦ w.1 ++ w.2) ∧
          (∀ w ∈ ws, ∀ p ∈ labels (d := d + 1) w.1, p ∈ labels c) ∧
          ∀ w ∈ ws, ∀ p ∈ labels (d := d + 1) w.2, p ∉ labels c := by
      refine ⟨ys.map f, ?_, ?_, ?_⟩
      · rw [List.map_map]
        exact ((List.map_congr_left fun y hy ↦ (hf₁ y hy).symm).trans (List.map_id ys)).symm
      · simpa using hf₂
      · simpa using hf₃
    clear f hf₁ hf₂ hf₃
    subst hws
    have hmem {w} (hw : w ∈ ws) : w.1 ++ w.2 ∈ ws.map fun w ↦ w.1 ++ w.2 :=
      List.mem_map_of_mem hw
    have hl₁ : labels (d := d + 1) (ws.flatMap Prod.fst) =
        ws.flatMap fun w ↦ labels (d := d + 1) w.1 := List.flatMap_assoc
    have hl₂ : labels (d := d + 2) (ws.map Prod.snd) =
        ws.flatMap fun w ↦ labels (d := d + 1) w.2 := List.flatMap_map _ _ _
    have hl : labels (d := d + 2) (ws.map fun w ↦ w.1 ++ w.2) =
        ws.flatMap fun w ↦ labels (d := d + 1) (w.1 ++ w.2) := List.flatMap_map _ _ _
    have happ (s t : List (CellTree α d)) : labels (d := d + 1) (s ++ t) =
        labels (d := d + 1) s ++ labels (d := d + 1) t := List.flatMap_append
    rw [hl] at hyn hm
    have hmc (p) : p ∈ labels (d := d + 1) (ws.flatMap Prod.fst) ↔ p ∈ labels c := by
      rw [hl₁, List.mem_flatMap]
      refine ⟨fun ⟨w, hw, hp⟩ ↦ hws₂ w hw p hp, fun hp ↦ ?_⟩
      obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp ((hm p).mpr (List.mem_append_left _ hp))
      exact ⟨w, hw, (mem_labels_append.mp h).resolve_right fun h ↦ hws₃ w hw p h hp⟩
    refine wordBound_cons (ih c _ hc ?_ hcn ?_ hmc ?_) (ihx _ hx ?_ hxn ?_ (fun p ↦ ?_) ?_)
      fun h ↦ ?_
    · intro b hb
      obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp hb
      exact hy _ (hmem hw) b (List.mem_append_left _ hb)
    · rw [hl₁]
      exact hyn.sublist (flatMap_sublist _ fun w ↦ happ w.1 w.2 ▸ List.sublist_append_left _ _)
    · -- the letters of the words `w.1`
      intro p q r hr
      refine or_iff_not_imp_right.mpr fun hb ↦ ?_
      obtain ⟨b, hb, hpb, hqb⟩ := not_not.mp hb
      obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp hb
      have hbw : b ∈ w.1 ++ w.2 := List.mem_append_left _ hb
      have hn := hyn' _ (hmem hw)
      have hp : p ∈ labels (d := d + 1) (w.1 ++ w.2) := mem_labels_word.mpr ⟨b, hbw, hpb⟩
      rcases hf p q (r + 1) ⟨c, List.mem_cons_self, hr⟩ with ⟨y, hy', h⟩ | h
      · have hpy := huniq _ hy' _ (hmem hw) p h.mem.1 hp
        obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hy'
        have hn' := hyn' _ hy'
        rcases h with ⟨b', hb', h⟩ | h | h
        · refine ⟨b', List.mem_flatMap.mpr ⟨w', hw', (List.mem_append.mp hb').resolve_right
            fun hb' ↦ ?_⟩, h⟩
          exact hws₃ w' hw' p (mem_labels_word.mpr ⟨b', hb', h.mem.1⟩) hr.mem.1
        all_goals
          have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp (hl ▸ hyn)).2
          obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem (hmem hw)
          obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hy'
          have hij : i = j := by
            rcases lt_trichotomy i j with h' | h' | h'
            · refine absurd ?_ (hpw i j hi hj h' (by rw [hi']; exact hp))
              rw [hj']
              first | exact h.mem.1 | exact h.mem.2
            · exact h'
            · refine absurd (by rw [hi']; exact hp) (hpw j i hj hi h' (a := p) ?_)
              rw [hj']
              first | exact h.mem.1 | exact h.mem.2
          subst hij
          rw [hi'] at hj'
          rw [← hj'] at h
          first
          | exact absurd h (not_before hn hbw hpb hqb)
          | exact absurd h (not_before hn hbw hqb hpb)
      · exact absurd ⟨_, hmem hw, hp, mem_labels_word.mpr ⟨b, hbw, hqb⟩⟩ h
    · intro y hy' b hb
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy'
      exact hy _ (hmem hw) b (List.mem_append_right _ hb)
    · rw [hl₂]
      exact hyn.sublist (flatMap_sublist _ fun w ↦ happ w.1 w.2 ▸ List.sublist_append_right _ _)
    · rw [hl₂, List.mem_flatMap]
      constructor
      · rintro ⟨w, hw, hp⟩
        exact (hys _ (hmem hw) p (mem_labels_append.mpr (.inr hp))).resolve_left (hws₃ w hw p hp)
      · intro hp
        obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp ((hm p).mpr (List.mem_append_right _ hp))
        exact ⟨w, hw, (mem_labels_append.mp h).resolve_left fun h ↦
          hcx p (hws₂ w hw p h) p hp rfl⟩
    · -- the words `w.2`
      intro p q r hr
      have hr' : Rel (d := d + 1) (c :: x) p q r := by
        cases r with
        | zero => exact .inr hr
        | succ r =>
          obtain ⟨b, hb, hr⟩ := hr
          exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩
      have hpc : p ∉ labels c := fun h ↦ hcx p h p hr.mem.1 rfl
      have hqc : q ∉ labels c := fun h ↦ hcx q h q hr.mem.2 rfl
      refine (hf p q r hr').imp ?_ fun h ⟨y, hy', hp, hq⟩ ↦ h ?_
      · rintro ⟨y, hy', h⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy'
        exact ⟨w.2, List.mem_map_of_mem hw, Low.of_append h (fun h ↦ hpc (hws₂ w hw p h))
          fun h ↦ hqc (hws₂ w hw q h)⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy'
        exact ⟨_, hmem hw, mem_labels_append.mpr (.inr hp), mem_labels_append.mpr (.inr hq)⟩
    · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hc.labels_ne_nil
      have := (hmc p).mpr hp
      rw [h] at this
      exact List.not_mem_nil this

/-- The dimensions of a family of trees `ys` with the labels of `x` that satisfies `IsFace ys x`,
and the families for which their sum is `dim x`, or `dim x + 1` for one tree. -/
theorem faceBound (x : CellTree α d) (ys : List (CellTree α d)) (hx : IsFull x)
    (hy : ∀ y ∈ ys, IsFull y) (hxn : (labels x).Nodup) (hyn : (labels (d := d + 1) ys).Nodup)
    (hm : ∀ p, p ∈ labels (d := d + 1) ys ↔ p ∈ labels x) (hf : IsFace ys x) :
    FaceBound ys x := by
  induction d with
  | zero =>
    -- a family of points with one label
    have h : ys = [x] := by
      have h₁ : labels (d := 1) ys = ys := by
        clear hy hyn hm hf
        induction ys with
        | nil => rfl
        | cons y ys ih => exact congrArg (y :: ·) ih
      have h₂ : ∀ p, p ∈ labels x ↔ p = x := fun p ↦ List.mem_singleton
      rw [h₁] at hyn hm
      refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup hyn (List.nodup_singleton x)).mpr
        fun p ↦ (hm p).trans ((h₂ p).trans List.mem_singleton.symm))
    exact ⟨Nat.zero_le _, fun _ ↦ .inl h, fun h' ↦ by
      rw [h] at h'
      exact absurd h' (Nat.succ_ne_zero _).symm⟩
  | succ d ih =>
    obtain ⟨h₁, h₂, h₃⟩ := wordBound_of_isFace (fun c z ↦ ih c z) x ys hx.2
      (fun y hy' ↦ (hy y hy').2) hxn hyn hm hf
    refine ⟨h₁, fun h ↦ ?_, fun h hl ↦ ?_⟩
    · have hne : ys ≠ [] := by
        rintro rfl
        obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hx.labels_ne_nil
        exact List.not_mem_nil ((hm p).mpr hp)
      obtain ⟨h₂, h₂'⟩ := h₂ h
      match ys, hne with
      | [y], _ => exact .inl (congrArg (fun y ↦ [y]) (h₂ y rfl))
      | [y, y'], _ =>
        exact .inr (.inl ⟨(y, y'), mem_properSplits.mpr ⟨h₂' y y' rfl, (hy y (by simp)).1,
          (hy y' (by simp)).1⟩, rfl⟩)
      | _ :: _ :: _ :: _, _ => exact .inr (.inr (by simp))
    · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hl
      exact ⟨y, h₃ h y rfl, rfl⟩

/-! ### The trees in the boundary satisfy the condition -/

theorem Low.of_rel {t : CellTree α d} {p q : α} {r : ℕ} (h : Rel t p q r) : Low t p q r := by
  induction d generalizing r with
  | zero => exact h
  | succ d ih =>
    cases r with
    | zero => exact h
    | succ r =>
      obtain ⟨x, hx, h⟩ := h
      exact .inl ⟨x, hx, ih h⟩

theorem Before.of_mem_splits {t : List (CellTree α d)}
    {w : List (CellTree α d) × List (CellTree α d)} (hw : w ∈ splits t) {p q : α}
    (h : Before t p q) : Before w.1 p q ∨ Before w.2 p q ∨
      (p ∈ labels (d := d + 1) w.1 ∧ q ∈ labels (d := d + 1) w.2) ∨
        p ∈ labels (d := d + 1) w.2 ∧ q ∈ labels (d := d + 1) w.1 := by
  induction t generalizing w with
  | nil => exact h.elim
  | cons x t ih =>
    obtain ⟨u, v⟩ := w
    have hq (w) (hw : w ∈ splits t) (h : q ∈ labels (d := d + 1) t) :
        q ∈ labels (d := d + 1) w.1 ∨ q ∈ labels (d := d + 1) w.2 :=
      List.mem_append.mp ((perm_of_mem_splits hw).mem_iff.mpr h)
    rcases mem_splits_cons.mp hw with ⟨w, h₁, h₂⟩ | ⟨w, h₁, h₂⟩ <;> obtain rfl := h₁ <;>
      simp only [Before, labels_cons, List.mem_append] at h ⊢ <;>
      rcases h with ⟨h, h'⟩ | h <;>
      first
      | (have := hq _ h₂ h'; tauto)
      | (have := ih h₂ h; tauto)

theorem Low.of_mem_splitting {t : CellTree α d} {w : CellTree α d × CellTree α d}
    (hw : w ∈ splitting t) {p q : α} {r : ℕ} (h : Rel t p q r) : Low w.1 p q r ∨ Low w.2 p q r ∨
      (p ∈ labels w.1 ∧ q ∈ labels w.2) ∨ p ∈ labels w.2 ∧ q ∈ labels w.1 := by
  cases d with
  | zero => exact h.elim
  | succ d =>
    have hw := (mem_properSplits.mp hw).1
    cases r with
    | zero => exact Before.of_mem_splits hw h
    | succ r =>
      obtain ⟨x, hx, h⟩ := h
      exact ((mem_or_of_mem_splits hw).mp hx).imp (fun hx ↦ .inl ⟨x, hx, .of_rel h⟩)
        fun hx ↦ .inl (.inl ⟨x, hx, .of_rel h⟩)

theorem Low.of_mem_boundary {t s : CellTree α d} (hs : s ∈ boundary t) {p q : α} {r : ℕ}
    (h : Rel t p q r) : Low s p q r := by
  induction d generalizing r with
  | zero => exact h.elim
  | succ d ih =>
    induction t generalizing s r with
    | nil => exact absurd hs List.not_mem_nil
    | cons x t iht =>
      rcases mem_wordBoundary_cons.mp hs with ⟨y, hy, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩
      · cases r with
        | zero => exact h.imp_left fun h ↦ ⟨(perm_of_mem_boundary hy).mem_iff.mpr h.1, h.2⟩
        | succ r =>
          obtain ⟨b, hb, h⟩ := h
          rcases List.mem_cons.mp hb with rfl | hb
          · exact .inl ⟨y, List.mem_cons_self, ih hy h⟩
          · exact .inl ⟨b, List.mem_cons_of_mem _ hb, .of_rel h⟩
      · have hm (p) (hp : p ∈ labels x) : p ∈ labels w.1 ∨ p ∈ labels w.2 :=
          List.mem_append.mp ((perm_of_mem_splitting hw).mem_iff.mpr hp)
        cases r with
        | zero =>
          rcases h with ⟨h₁, h₂⟩ | h
          · exact (hm p h₁).imp (fun h ↦ ⟨h, List.mem_append_right _ h₂⟩) fun h ↦ .inl ⟨h, h₂⟩
          · exact .inr (.inr h)
        | succ r =>
          obtain ⟨b, hb, h⟩ := h
          rcases List.mem_cons.mp hb with rfl | hb
          · rcases Low.of_mem_splitting hw h with h | h | h | h
            · exact .inl ⟨w.1, List.mem_cons_self, h⟩
            · exact .inl ⟨w.2, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
            · exact .inr (.inl (.inl ⟨h.1, List.mem_append_left _ h.2⟩))
            · exact .inr (.inr (.inl ⟨h.2, List.mem_append_left _ h.1⟩))
          · exact .inl ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), .of_rel h⟩
      · cases r with
        | zero =>
          rcases h with ⟨h₁, h₂⟩ | h
          · exact .inl ⟨h₁, (perm_of_mem_boundary (d := d + 1) hv).mem_iff.mpr h₂⟩
          · exact .inr (iht hv (r := 0) h)
        | succ r =>
          obtain ⟨b, hb, h⟩ := h
          rcases List.mem_cons.mp hb with rfl | hb
          · exact .inl ⟨b, List.mem_cons_self, .of_rel h⟩
          · rcases iht hv (r := r + 1) ⟨b, hb, h⟩ with ⟨b, hb, h⟩ | h | h
            · exact .inl ⟨b, List.mem_cons_of_mem _ hb, h⟩
            · exact .inr (.inl (.inr h))
            · exact .inr (.inr (.inr h))

/-- **The boundary of a tree.** Let `s` and `t` be trees with the same labels, `t` with different
labels, and `dim s = dim t + 1`. Then `s` belongs to the boundary of `t` if and only if the
labels `p`, `q` that are separated in `t` on level `r`, with `p` before `q`, are separated
in `s` on a level less than `r`, or on level `r` and with `p` before `q`. -/
theorem mem_boundary_iff {s t : CellTree α d} (hs : IsFull s) (ht : IsFull t)
    (hn : (labels t).Nodup) (hp : (labels s).Perm (labels t)) (hd : dim s = dim t + 1) :
    s ∈ boundary t ↔ ∀ p q r, Rel t p q r → Low s p q r := by
  refine ⟨fun h p q r ↦ Low.of_mem_boundary h, fun h ↦ ?_⟩
  have h₁ : labels (d := d + 1) [s] = labels s := List.append_nil _
  obtain ⟨-, -, h₃⟩ := faceBound t [s] ht (by simpa using hs) hn (h₁ ▸ hp.nodup_iff.mpr hn)
    (fun p ↦ h₁ ▸ hp.mem_iff) fun p q r hr ↦ .inl ⟨s, List.mem_singleton_self s, h p q r hr⟩
  obtain ⟨y, hy, he⟩ := h₃ hd rfl
  rwa [(List.cons_eq_cons.mp he).1]

/-! ### Levels -/

theorem Rel.low_of_lt {t : CellTree α d} {p q : α} {r r' : ℕ} (h : Rel t p q r') (hr : r' < r) :
    Low t p q r ∧ Low t q p r := by
  induction d generalizing r r' with
  | zero => exact h.elim
  | succ d ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hr)
    cases r' with
    | zero => exact ⟨.inr (.inl h), .inr (.inr h)⟩
    | succ r' =>
      obtain ⟨x, hx, h⟩ := h
      have := ih h (Nat.lt_of_succ_lt_succ hr)
      exact ⟨.inl ⟨x, hx, this.1⟩, .inl ⟨x, hx, this.2⟩⟩

theorem Low.exists_rel {t : CellTree α d} {p q : α} {r : ℕ} (h : Low t p q r) :
    Rel t p q r ∨ ∃ r' < r, Rel t p q r' ∨ Rel t q p r' := by
  induction d generalizing r with
  | zero => exact h.elim
  | succ d ih =>
    cases r with
    | zero => exact .inl h
    | succ r =>
      rcases h with ⟨x, hx, h⟩ | h | h
      · rcases ih h with h | ⟨r', hr, h⟩
        · exact .inl ⟨x, hx, h⟩
        · exact .inr ⟨r' + 1, Nat.succ_lt_succ hr,
            h.imp (fun h ↦ ⟨x, hx, h⟩) fun h ↦ ⟨x, hx, h⟩⟩
      · exact .inr ⟨0, Nat.succ_pos r, .inl h⟩
      · exact .inr ⟨0, Nat.succ_pos r, .inr h⟩

/-- In a tree with different labels the level and the order of two labels are unique. -/
theorem Rel.unique {t : CellTree α d} (hn : (labels t).Nodup) {p q : α} {r r' : ℕ}
    (h : Rel t p q r) : (Rel t p q r' → r = r') ∧ ¬ Rel t q p r' := by
  induction d generalizing r r' with
  | zero => exact h.elim
  | succ d ih =>
    have hb {t : List (CellTree α d)} (hn : (labels (d := d + 1) t).Nodup) (h : Before t p q) :
        ¬ Before t q p := by
      induction t with
      | nil => exact id
      | cons x t iht =>
        obtain ⟨-, h₁, h₂⟩ := List.nodup_append.mp hn
        rintro (h' | h')
        · rcases h with h | h
          · exact h₂ p h.1 p h'.2 rfl
          · exact h₂ q h'.1 q h.mem.2 rfl
        · rcases h with h | h
          · exact h₂ p h.1 p h'.mem.2 rfl
          · exact iht h₁ h h'
    cases r with
    | zero =>
      cases r' with
      | zero => exact ⟨fun _ ↦ rfl, hb hn h⟩
      | succ r' =>
        exact ⟨fun ⟨x, hx, h'⟩ ↦ absurd h (not_before hn hx h'.mem.1 h'.mem.2),
          fun ⟨x, hx, h'⟩ ↦ absurd h (not_before hn hx h'.mem.2 h'.mem.1)⟩
    | succ r =>
      obtain ⟨x, hx, h⟩ := h
      cases r' with
      | zero => exact ⟨fun h' ↦ absurd h' (not_before hn hx h.mem.1 h.mem.2),
          not_before hn hx h.mem.2 h.mem.1⟩
      | succ r' =>
        have key {y} (hy : y ∈ (show List (CellTree α d) from t)) (hp : p ∈ labels y) : x = y := by
          by_contra hne
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
          have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hn).2
          rcases lt_trichotomy i j with h' | rfl | h'
          · exact hpw i j hi hj h' h.mem.1 hp
          · exact hne rfl
          · exact hpw j i hj hi h' hp h.mem.1
        have hxn := (List.nodup_flatMap.mp hn).1 x hx
        constructor
        · rintro ⟨y, hy, h'⟩
          obtain rfl := key hy h'.mem.1
          rw [(ih hxn h).1 h']
        · rintro ⟨y, hy, h'⟩
          obtain rfl := key hy h'.mem.2
          exact (ih hxn h).2 h'

end CellTree

end TopComb.ConfigurationCells
