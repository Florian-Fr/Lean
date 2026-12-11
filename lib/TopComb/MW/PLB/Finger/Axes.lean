module

public import TopComb.MW.PLB.Finger.Model

@[expose] public section

/-!
# Axes and model coordinates for the fingers

For a linear model `L : LinModel q d (fun i => n i.succ)` with `n i + 2 ≤ d` and `q ≥ 1`, each block
has at least two coordinates. We choose:
* `ax 0 = j*` and `ax 1 = j₁`, two distinct coordinates of block `0`; `ax (l+1)` a coordinate of
  block `l`;
* model coordinates `e (l+1) = L.coord l` (the fixed planes) and `e 0` any injection avoiding `j*`.
-/

noncomputable section

namespace TopComb.MW.L4.Finger

open Set Function

variable {q d : ℕ} {n : Fin (q + 1) → ℕ}

theorem one_eq_succ (hq : 1 ≤ q) : (1 : Fin (q + 1)) = Fin.succ ⟨0, by omega⟩ := by
  ext
  simp only [Fin.val_succ]
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

/-- **Axes and model coordinates.** -/
theorem exists_axes (L : L4.LinModel q d (fun i => n i.succ)) (hn : ∀ i, n i + 2 ≤ d)
    (hq : 1 ≤ q) :
    ∃ (ax : Fin (q + 1) → Fin d) (e : ∀ i, Fin (n i) → Fin d), Injective ax ∧
      (∀ i, Injective (e i)) ∧ (∀ i k, e i k ≠ ax i) ∧ (∀ k, e 1 k ≠ ax 0) ∧ ax 1 ≠ ax 0 ∧
      (∀ l k, e l.succ k = L.coord l k) ∧ L.blk (ax 0) ≠ none := by
  -- two distinct coordinates in each block
  have h2 : ∀ l : Fin q, ∃ a b, a ≠ b ∧ L.blk a = some l ∧ L.blk b = some l := by
    intro l
    have hc := L.card_blk l
    have := hn l.succ
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1
      (show 1 < (Finset.univ.filter fun j => L.blk j = some l).card by omega)
    exact ⟨a, b, hab, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩
  choose a b hab ha hb using h2
  set l₀ : Fin q := ⟨0, by omega⟩
  -- an injection of `Fin (n 0)` avoiding `a l₀`
  have hemb : Nonempty (Fin (n 0) ↪ {j : Fin d // j ≠ a l₀}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have := hn 0
    omega
  obtain ⟨emb⟩ := hemb
  let ax : Fin (q + 1) → Fin d := Fin.cases (a l₀) b
  let e : ∀ i, Fin (n i) → Fin d :=
    Fin.cases (motive := fun i => Fin (n i) → Fin d) (fun k => (emb k).1) (fun l => L.coord l)
  have hax0 : ax 0 = a l₀ := rfl
  have haxs : ∀ l, ax l.succ = b l := fun _ => rfl
  have he0 : ∀ k, e 0 k = (emb k).1 := fun _ => rfl
  have hes : ∀ l k, e l.succ k = L.coord l k := fun _ _ => rfl
  have h1 := one_eq_succ (q := q) hq
  refine ⟨ax, e, ?_, ?_, ?_, ?_, ?_, hes, ?_⟩
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ l =>
        rw [hax0, haxs] at hij
        by_cases hl : l = l₀
        · subst hl; exact absurd hij.symm (hab _).symm
        · have := hb l
          rw [← hij, ha l₀] at this
          exact absurd (Option.some_injective _ this).symm hl
    | succ l =>
      induction j using Fin.cases with
      | zero =>
        rw [hax0, haxs] at hij
        by_cases hl : l = l₀
        · subst hl; exact absurd hij (hab _).symm
        · have := hb l
          rw [hij, ha l₀] at this
          exact absurd (Option.some_injective _ this).symm hl
      | succ l' =>
        rw [haxs, haxs] at hij
        have h1 := hb l
        rw [hij, hb l'] at h1
        rw [Option.some_injective _ h1]
  · intro i
    induction i using Fin.cases with
    | zero => exact fun k k' h => emb.injective (Subtype.ext h)
    | succ l => exact L.coord_injective l
  · intro i k
    induction i using Fin.cases with
    | zero => exact (emb k).2
    | succ l =>
      rw [hes, haxs]
      intro h
      exact L.blk_coord l k (h ▸ hb l)
  · have key : ∀ (i : Fin (q + 1)) (hi : i = Fin.succ l₀) (k : Fin (n i)), e i k ≠ ax 0 := by
      intro i hi k
      subst hi
      rw [hes, hax0]
      intro h
      exact L.blk_coord l₀ k (h ▸ ha l₀)
    exact key 1 h1
  · rw [h1, haxs, hax0]
    exact (hab l₀).symm
  · rw [hax0, ha l₀]
    exact Option.some_ne_none _

end TopComb.MW.L4.Finger
