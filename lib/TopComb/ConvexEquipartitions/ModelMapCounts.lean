module

public import TopComb.ConvexEquipartitions.ModelMapDimension
public import TopComb.ConvexEquipartitions.ModelMapLevels
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# The numbers of cells of the configuration space

A cell of the configuration space of `n = m + 1` points in `ℝ^d` is a permutation of the points
together with an index `f i < d` for each of the `m` gaps between neighbours: the gap `i` separates
its two neighbours for the first time in the coordinate `f i`. This is the description of the cells
by permutations with bars. The dual cell has the dimension `∑ i, f i`.

* `gapCell f`: the cell of the identical permutation with the indices `f`.
* `gapCellEquiv d m`: **the cells correspond to the pairs of a permutation and a family of indices**;
  the action is the multiplication of the permutations (`smul_gapCellEquiv`).
* `cellDim p`: the dimension of the dual cell, the codimension of the stratum;
  `cellDim_gapCellEquiv` is the formula `∑ i, f i`.
* `card_cell`: there are `n! d^(n-1)` cells.
* `card_cellDim_eq_zero`, `card_cellDim_eq_top`, `card_cellDim_eq_ridge`: **there are `n!` vertices,
  `n!` facets and `(n - 1) n!` ridges.**
* `card_cellDim_plane`: for `d = 2` there are `n! * (n - 1).choose i` cells of the dimension `i`.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

open Finset

namespace TopComb.ConvexEquipartitions

variable {d m n : ℕ}

/-! ### The cells of the identical permutation -/

/-- The cell of the points in their natural order in which the gap between `i` and `i + 1` separates
the points for the first time in the coordinate `f i`. -/
def gapCell (f : Fin m → Fin d) : Cell d (m + 1) where
  R k a b := ∀ i : Fin m, b ≤ i.castSucc → i.castSucc < a → k < f i
  total k a b := by
    rcases le_total a b with h | h
    · exact Or.inl fun i h1 h2 => absurd (h.trans h1) h2.not_ge
    · exact Or.inr fun i h1 h2 => absurd (h.trans h1) h2.not_ge
  trans k a b c h h' i h1 h2 := by
    rcases lt_or_ge i.castSucc b with h3 | h3
    · exact h' i h1 h3
    · exact h i h3 h2
  refines j k hj a b h i h1 h2 := hj.trans_lt (h i h1 h2)
  separates := by
    have key : ∀ a b : Fin (m + 1), b < a →
        ∃ k, ¬∀ i : Fin m, b ≤ i.castSucc → i.castSucc < a → k < f i := by
      intro a b hab
      have hb : b ≠ Fin.last m := (hab.trans_le (Fin.le_last a)).ne
      refine ⟨f (b.castPred hb), fun h => (h (b.castPred hb) ?_ ?_).false⟩ <;> simp [hab]
    intro a b h
    by_contra hab
    rcases lt_or_gt_of_ne hab with h1 | h1
    · obtain ⟨k, hk⟩ := key b a h1
      exact hk (h k).2
    · obtain ⟨k, hk⟩ := key a b h1
      exact hk (h k).1

theorem gapCell_R (f : Fin m → Fin d) (k : Fin d) (a b : Fin (m + 1)) :
    (gapCell f).R k a b ↔ ∀ i : Fin m, b ≤ i.castSucc → i.castSucc < a → k < f i := Iff.rfl

theorem gapCell_R_of_le (f : Fin m → Fin d) (k : Fin d) {a b : Fin (m + 1)} (h : a ≤ b) :
    (gapCell f).R k a b := fun _ h1 h2 => absurd (h.trans h1) h2.not_ge

theorem gapCell_R_succ (f : Fin m → Fin d) (k : Fin d) (i : Fin m) :
    (gapCell f).R k i.succ i.castSucc ↔ k < f i := by
  refine ⟨fun h => h i le_rfl i.castSucc_lt_succ, fun h j h1 h2 => ?_⟩
  have : j = i := le_antisymm (Fin.castSucc_lt_succ_iff.1 h2) (Fin.castSucc_le_castSucc_iff.1 h1)
  exact this ▸ h

theorem gapCell_injective : Function.Injective (gapCell (d := d) (m := m)) := fun f g h =>
  funext fun i => eq_of_forall_lt_iff fun k => by
    rw [← gapCell_R_succ, ← gapCell_R_succ, h]

/-- A cell whose preorders are compatible with the natural order of the points is a `gapCell`. -/
theorem exists_gapCell_eq {p : Cell d (m + 1)} (hp : ∀ k a b, a ≤ b → p.R k a b) :
    ∃ f, gapCell f = p := by
  have h1 : ∀ i : Fin m, ∃ k, p.Before k i.castSucc i.succ := fun i => by
    obtain ⟨k, hk | hk⟩ := p.exists_before i.castSucc_lt_succ.ne
    · exact ⟨k, hk⟩
    · exact absurd (hp k _ _ i.castSucc_lt_succ.le) hk.1
  choose f hf using h1
  have h2 : ∀ k i, p.R k i.succ i.castSucc ↔ k < f i := by
    intro k i
    refine ⟨fun h => ?_, fun h => (hf i).2 k h⟩
    by_contra h3
    exact (hf i).1 (p.refines _ _ (not_lt.1 h3) _ _ h)
  have h3 : ∀ k a b, (∀ i : Fin m, b ≤ i.castSucc → i.castSucc < a → k < f i) → p.R k a b := by
    intro k a b
    induction a using Fin.induction with
    | zero => exact fun _ => hp k _ _ (Fin.zero_le b)
    | succ i ih =>
      intro h
      rcases le_or_gt i.succ b with h4 | h4
      · exact hp k _ _ h4
      · have h5 : b ≤ i.castSucc := Fin.le_castSucc_iff.2 h4
        exact p.trans k _ _ _ ((h2 k i).2 (h i h5 i.castSucc_lt_succ))
          (ih fun j hj hj' => h j hj (hj'.trans i.castSucc_lt_succ))
  have h4 : (gapCell f).R = p.R := by
    funext k a b
    refine propext ⟨h3 k a b, fun h i hi hi' => (h2 k i).1 ?_⟩
    exact p.trans k _ _ _ (hp k _ _ (Fin.castSucc_lt_iff_succ_le.1 hi'))
      (p.trans k _ _ _ h (hp k _ _ hi))
  refine ⟨f, ?_⟩
  cases p
  exact ConfigurationCell.ext fun k a b => by simp only [ConfigurationCell.Before, h4]

/-! ### All cells -/

/-- Every cell is the image of a `gapCell` under a permutation. -/
theorem exists_smul_gapCell_eq (p : Cell d (m + 1)) :
    ∃ (σ : Equiv.Perm (Fin (m + 1))) (f : Fin m → Fin d), σ • gapCell f = p := by
  have htot : ∀ a b, (∀ k, p.R k a b) ∨ ∀ k, p.R k b a := by
    have key : ∀ k a b, p.Before k a b → ∀ j, p.R j a b := by
      intro k a b hk j
      rcases le_total j k with h | h
      · exact p.refines j k h a b ((p.total k a b).resolve_right hk.1)
      · exact (p.total j a b).resolve_right fun h1 => hk.1 (p.refines k j h b a h1)
    intro a b
    by_cases hab : a = b
    · subst hab
      exact Or.inl fun k => (p.total k a a).elim id id
    · obtain ⟨k, hk⟩ := p.exists_before hab
      exact hk.imp (key k a b) (key k b a)
  have hle := ncard_le_ncard_iff_of_total htot
    fun a b c h h' k => p.trans k a b c (h k) (h' k)
  let h : Fin (m + 1) → ℕ := fun a => {c | ∀ k, p.R k c a}.ncard
  obtain ⟨f, hf⟩ := exists_gapCell_eq (p := (Tuple.sort h)⁻¹ • p) fun k a b hab => by
    have h1 := (hle _ _).1 (Tuple.monotone_sort h hab) k
    simpa [ConfigurationCell.smul_R] using h1
  exact ⟨Tuple.sort h, f, by rw [hf, smul_inv_smul]⟩

theorem smul_gapCell_injective : Function.Injective
    fun q : Equiv.Perm (Fin (m + 1)) × (Fin m → Fin d) => q.1 • gapCell q.2 := by
  rintro ⟨σ, f⟩ ⟨τ, g⟩ h
  replace h : σ • gapCell f = τ • gapCell g := h
  have h1 : (τ⁻¹ * σ) • gapCell f = gapCell g := by rw [mul_smul, h, inv_smul_smul]
  have h2 : StrictMono (τ⁻¹ * σ) := by
    intro a b hab
    by_contra h3
    refine hab.ne ((gapCell f).separates a b fun k => ⟨gapCell_R_of_le f k hab.le, ?_⟩)
    have h4 := gapCell_R_of_le g k (not_lt.1 h3)
    rw [← h1, ConfigurationCell.smul_R] at h4
    simpa using h4
  have h3 : τ⁻¹ * σ = 1 := by
    have h4 := Subsingleton.elim (StrictMono.orderIsoOfSurjective _ h2 (Equiv.surjective _))
      (OrderIso.refl (Fin (m + 1)))
    exact Equiv.ext fun a => DFunLike.congr_fun h4 a
  obtain rfl : τ = σ := inv_mul_eq_one.1 h3
  rw [inv_mul_cancel, one_smul] at h1
  exact Prod.ext rfl (gapCell_injective h1)

/-- **The cells of the configuration space of `m + 1` points in `ℝ^d`** correspond to the pairs of a
permutation and a family of `m` indices less than `d`. -/
noncomputable def gapCellEquiv (d m : ℕ) :
    Equiv.Perm (Fin (m + 1)) × (Fin m → Fin d) ≃ Cell d (m + 1) :=
  Equiv.ofBijective (fun q => q.1 • gapCell q.2) ⟨smul_gapCell_injective, fun p => by
    obtain ⟨σ, f, h⟩ := exists_smul_gapCell_eq p
    exact ⟨(σ, f), h⟩⟩

theorem gapCellEquiv_apply (q : Equiv.Perm (Fin (m + 1)) × (Fin m → Fin d)) :
    gapCellEquiv d m q = q.1 • gapCell q.2 := rfl

theorem smul_gapCellEquiv (σ τ : Equiv.Perm (Fin (m + 1))) (f : Fin m → Fin d) :
    σ • gapCellEquiv d m (τ, f) = gapCellEquiv d m (σ * τ, f) :=
  (mul_smul σ τ (gapCell f)).symm

/-- **There are `n! d^(n-1)` cells.** -/
theorem card_cell (hn : n ≠ 0) : Fintype.card (Cell d n) = n.factorial * d ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [← Fintype.card_congr (gapCellEquiv d m), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rfl

/-! ### Dimensions -/

/-- The dimension of the dual cell of `p`, which is the codimension of the stratum of `p`. -/
noncomputable def cellDim (p : Cell d n) : ℕ := d * n - cellRank p

theorem blockCount_smul (σ : Equiv.Perm (Fin n)) (p : Cell d n) (k : Fin d) :
    blockCount (σ • p) k = blockCount p k :=
  (Nat.card_congr (Quotient.congr (ra := blockSetoid p k) (rb := blockSetoid (σ • p) k) σ
    fun a b => by
      change p.R k a b ∧ p.R k b a ↔ (σ • p).R k (σ a) (σ b) ∧ (σ • p).R k (σ b) (σ a)
      simp [ConfigurationCell.smul_R])).symm

theorem cellRank_smul (σ : Equiv.Perm (Fin n)) (p : Cell d n) : cellRank (σ • p) = cellRank p :=
  sum_congr rfl fun k _ => blockCount_smul σ p k

theorem cellDim_smul (σ : Equiv.Perm (Fin n)) (p : Cell d n) : cellDim (σ • p) = cellDim p := by
  rw [cellDim, cellDim, cellRank_smul]

/-- The number of the blocks of the partition with the index `k` is one more than the number of the
gaps with an index at most `k`. -/
theorem blockCount_gapCell (f : Fin m → Fin d) (k : Fin d) :
    blockCount (gapCell f) k = (univ.filter fun i => f i ≤ k).card + 1 := by
  let g : Option {i // f i ≤ k} → Quotient (blockSetoid (gapCell f) k) := fun o =>
    Quotient.mk _ (o.elim 0 fun i => i.1.succ)
  have key : ∀ (i : Fin m) (b : Fin (m + 1)), f i ≤ k → b ≤ i.castSucc →
      ¬(gapCell f).R k i.succ b := fun i b hi hb h => (h i hb i.castSucc_lt_succ).not_ge hi
  have hinj : Function.Injective g := by
    have h1 : ∀ i j : {i // f i ≤ k}, i.1 < j.1 → g (some i) ≠ g (some j) := fun i j hij h =>
      key j.1 i.1.succ j.2 (Fin.succ_le_castSucc_iff.2 hij) (Quotient.exact h).2
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (Quotient.exact h).2 (key j.1 0 j.2 (Fin.zero_le _))
    · exact absurd (Quotient.exact h).1 (key i.1 0 i.2 (Fin.zero_le _))
    · rcases lt_trichotomy i.1 j.1 with h2 | h2 | h2
      · exact absurd h (h1 i j h2)
      · rw [Subtype.ext h2]
      · exact absurd h.symm (h1 j i h2)
  have hsurj : Function.Surjective g := by
    intro y
    induction y using Quotient.inductionOn with
    | _ a =>
    induction a using Fin.induction with
    | zero => exact ⟨none, rfl⟩
    | succ i ih =>
      by_cases hi : f i ≤ k
      · exact ⟨some ⟨i, hi⟩, rfl⟩
      · obtain ⟨o, ho⟩ := ih
        refine ⟨o, ho.trans (Quotient.sound ⟨gapCell_R_of_le f k i.castSucc_lt_succ.le, ?_⟩)⟩
        exact (gapCell_R_succ f k i).2 (not_le.1 hi)
  rw [blockCount, ← Nat.card_congr (Equiv.ofBijective g ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_subtype]

theorem cellRank_gapCell_add (f : Fin m → Fin d) :
    cellRank (gapCell f) + ∑ i, (f i : ℕ) = d * (m + 1) := by
  have h1 : ∑ k, (univ.filter fun i => f i ≤ k).card = ∑ i, (d - f i) := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← card_filter, filter_le_eq_Ici, Fin.card_Ici]
  simp only [cellRank, blockCount_gapCell, sum_add_distrib, h1, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  have h2 : ∑ i, (d - f i) + ∑ i, (f i : ℕ) = d * m := by
    rw [← sum_add_distrib, sum_congr rfl fun i _ => Nat.sub_add_cancel (f i).is_lt.le]
    simp [mul_comm]
  rw [mul_add, mul_one, ← h2]
  ring

/-- **The dimension of the dual cell** of a permutation with the indices `f` is `∑ i, f i`. -/
theorem cellDim_gapCellEquiv (q : Equiv.Perm (Fin (m + 1)) × (Fin m → Fin d)) :
    cellDim (gapCellEquiv d m q) = ∑ i, (q.2 i : ℕ) := by
  have h := cellRank_gapCell_add q.2
  rw [gapCellEquiv_apply, cellDim_smul, cellDim]
  omega

/-- The number of the cells of a given dimension. -/
theorem card_cellDim_eq (d m i : ℕ) : {p : Cell d (m + 1) | cellDim p = i}.ncard =
    (m + 1).factorial * (univ.filter fun f : Fin m → Fin d => ∑ j, (f j : ℕ) = i).card := by
  have h : {p : Cell d (m + 1) | cellDim p = i} = gapCellEquiv d m ''
      (((univ : Finset (Equiv.Perm (Fin (m + 1)))) ×ˢ
        univ.filter fun f : Fin m → Fin d => ∑ j, (f j : ℕ) = i : Finset _) : Set _) := by
    ext p
    obtain ⟨q, rfl⟩ := (gapCellEquiv d m).surjective p
    simp [cellDim_gapCellEquiv]
  rw [h, Set.ncard_image_of_injective _ (gapCellEquiv d m).injective, Set.ncard_coe_finset,
    card_product, card_univ, Fintype.card_perm, Fintype.card_fin]

/-- **There are `n!` vertices.** -/
theorem card_cellDim_eq_zero (hd : d ≠ 0) (hn : n ≠ 0) :
    {p : Cell d n | cellDim p = 0}.ncard = n.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have h : (univ.filter fun f : Fin m → Fin (c + 1) => ∑ j, (f j : ℕ) = 0) = {0} := by
    ext f
    rw [mem_filter, sum_eq_zero_iff, mem_singleton]
    exact ⟨fun h => funext fun j => Fin.ext (h.2 j (mem_univ j)),
      fun h => ⟨mem_univ _, fun j _ => by rw [h]; rfl⟩⟩
  exact (card_cellDim_eq (c + 1) m 0).trans (by rw [h, card_singleton, mul_one])

/-- Reversing the indices exchanges a dimension with its complement in `(d - 1)(n - 1)`. -/
theorem card_filter_sum_rev (c m : ℕ) {i j : ℕ} (hij : i + j = c * m) :
    (univ.filter fun f : Fin m → Fin (c + 1) => ∑ l, (f l : ℕ) = i).card =
      (univ.filter fun f : Fin m → Fin (c + 1) => ∑ l, (f l : ℕ) = j).card := by
  have h : ∀ f : Fin m → Fin (c + 1), ∑ l, ((f l).rev : ℕ) + ∑ l, (f l : ℕ) = c * m := by
    intro f
    rw [← sum_add_distrib, sum_congr rfl fun l _ => show ((f l).rev : ℕ) + f l = c by
      rw [Fin.val_rev]; omega]
    simp [mul_comm]
  refine card_bij' (fun f _ l => (f l).rev) (fun f _ l => (f l).rev) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_filter] at hf ⊢
    have := h f
    refine ⟨mem_univ _, ?_⟩
    change ∑ l, ((f l).rev : ℕ) = _
    omega
  · intro f hf
    rw [mem_filter] at hf ⊢
    have := h f
    refine ⟨mem_univ _, ?_⟩
    change ∑ l, ((f l).rev : ℕ) = _
    omega
  · simp
  · simp

/-- **There are `n!` facets**, the cells of the dimension `(d - 1)(n - 1)`. -/
theorem card_cellDim_eq_top (hd : d ≠ 0) (hn : n ≠ 0) :
    {p : Cell d n | cellDim p = (d - 1) * (n - 1)}.ncard = n.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have h1 := card_cellDim_eq (c + 1) m 0
  rw [card_cellDim_eq_zero (Nat.succ_ne_zero c) (Nat.succ_ne_zero m)] at h1
  refine (card_cellDim_eq (c + 1) m (c * m)).trans ?_
  rw [card_filter_sum_rev c m (Nat.add_zero _), ← h1]

/-- **There are `(n - 1) n!` ridges**, the cells of the dimension `(d - 1)(n - 1) - 1`, for `d ≥ 2`
and `n ≥ 2`. -/
theorem card_cellDim_eq_ridge (hd : 2 ≤ d) (hn : 2 ≤ n) :
    {p : Cell d n | cellDim p + 1 = (d - 1) * (n - 1)}.ncard = (n - 1) * n.factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  have hpos : 0 < (c + 1) * m := Nat.mul_pos (Nat.succ_pos c) (by omega)
  have h1 : {p : Cell (c + 2) (m + 1) | cellDim p + 1 = (c + 2 - 1) * (m + 1 - 1)} =
      {p | cellDim p = (c + 1) * m - 1} := by
    ext p
    change cellDim p + 1 = (c + 1) * m ↔ cellDim p = (c + 1) * m - 1
    omega
  have h2 : (univ.filter fun f : Fin m → Fin (c + 2) => ∑ j, (f j : ℕ) = 1) =
      univ.image fun i : Fin m => Pi.single i 1 := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hf
      obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, (f i : ℕ) ≠ 0 := exists_ne_zero_of_sum_ne_zero (by omega)
      rw [← add_sum_erase _ _ (mem_univ i)] at hf
      have h3 : ∀ j ∈ univ.erase i, (f j : ℕ) = 0 := sum_eq_zero_iff.1 (by omega)
      refine ⟨i, funext fun j => ?_⟩
      by_cases hij : j = i
      · subst hij
        rw [Pi.single_eq_same]
        exact Fin.ext (by rw [Fin.val_one]; omega)
      · rw [Pi.single_eq_of_ne hij]
        exact Fin.ext (h3 j (mem_erase.2 ⟨hij, mem_univ j⟩)).symm
    · rintro ⟨i, rfl⟩
      rw [sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
  rw [h1, card_cellDim_eq, card_filter_sum_rev (c + 1) m (j := 1) (by omega), h2,
    card_image_of_injective, card_univ, Fintype.card_fin, Nat.add_sub_cancel, mul_comm]
  intro i j hij
  by_contra h3
  have := congrFun hij i
  simp [Pi.single_eq_of_ne h3] at this

/-- **The cells for `d = 2`**: there are `n! * (n - 1).choose i` cells of the dimension `i`. -/
theorem card_cellDim_plane (hn : n ≠ 0) (i : ℕ) :
    {p : Cell 2 n | cellDim p = i}.ncard = n.factorial * (n - 1).choose i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine (card_cellDim_eq 2 m i).trans ?_
  congr 1
  have h1 : ∀ f : Fin m → Fin 2, ∑ j, (f j : ℕ) = (univ.filter fun j => f j = 1).card := by
    intro f
    rw [card_filter]
    refine sum_congr rfl fun j _ => ?_
    generalize f j = y
    fin_cases y <;> rfl
  have h2 := card_powersetCard i (univ : Finset (Fin m))
  rw [card_univ, Fintype.card_fin] at h2
  rw [Nat.succ_sub_one, ← h2]
  refine card_bij' (fun f _ => univ.filter fun j => f j = 1) (fun s _ j => if j ∈ s then 1 else 0)
    ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_filter, h1] at hf
    exact mem_powersetCard.2 ⟨subset_univ _, hf.2⟩
  · intro s hs
    rw [mem_filter, h1]
    simpa using (mem_powersetCard.1 hs).2
  · intro f _
    funext j
    simp only [mem_filter, mem_univ, true_and]
    generalize f j = y
    fin_cases y <;> rfl
  · intro s _
    ext j
    simp

end TopComb.ConvexEquipartitions
