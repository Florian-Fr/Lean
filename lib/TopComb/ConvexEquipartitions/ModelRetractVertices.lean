module

public import TopComb.ConvexEquipartitions.ModelMapCounts
public import TopComb.ConvexEquipartitions.ModelRetractMap

@[expose] public section

/-!
# The vertices of the model in `W_n^{⊕d}` and its dimension

Let `(σ, f)` be a permutation of `n = m + 1` points with an index `f i < d` for each of the `m`
gaps. The point `cellVertex p` of the corresponding cell `p` has the points `x (σ 0), …, x (σ m)`
with `x (σ (i + 1)) = x (σ i) + e_(f i)`, where `e_k` are the standard unit vectors of `ℝ^d`, and
with sum zero. These are the vertices of the geometric realization of the complex of cells in the
paper of P. V. M. Blagojević and G. M. Ziegler.

* `gapVertex f`: the configuration that starts with `0` and has the differences `e_(f i)`.
* `cellVertex p`; `cellVertex_succ` and `sum_cellVertex` are the two conditions,
  `isCellSection_cellVertex` and `cellVertex_smul` say that the choice is one point in every cell and
  commutes with permutations.
* `cellModel_cellVertex_subset`: the model with these vertices lies in `W_n^{⊕d}`.
* `isGreatest_card_cellComplex`: **the longest chains of cells have `(n - 1)(d - 1) + 1` elements**, so
  the complex of cells has the dimension `(d - 1)(n - 1)`.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

open Finset

namespace TopComb.ConvexEquipartitions

variable {d m n : ℕ}

/-! ### The vertices -/

/-- The configuration of `m + 1` points that starts with `0` and has the successive differences
`e_(f i)`. -/
noncomputable def gapVertex (f : Fin m → Fin d) : Fin (m + 1) → Fin d → ℝ :=
  fun a k => ((univ.filter fun i : Fin m => i.castSucc < a ∧ f i = k).card : ℝ)

theorem gapVertex_zero (f : Fin m → Fin d) : gapVertex f 0 = 0 := by
  funext k
  simp [gapVertex]

theorem gapVertex_succ (f : Fin m → Fin d) (i : Fin m) :
    gapVertex f i.succ = gapVertex f i.castSucc + Pi.single (f i) 1 := by
  funext k
  have h : (univ.filter fun j : Fin m => j.castSucc < i.succ ∧ f j = k) =
      (univ.filter fun j : Fin m => j.castSucc < i.castSucc ∧ f j = k) ∪
        if f i = k then {i} else ∅ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union, Fin.castSucc_lt_succ_iff,
      Fin.castSucc_lt_castSucc_iff]
    split_ifs with h1
    · rw [mem_singleton]
      constructor
      · rintro ⟨h2, h3⟩
        exact h2.lt_or_eq.imp (fun h4 => ⟨h4, h3⟩) id
      · rintro (⟨h2, h3⟩ | rfl)
        exacts [⟨h2.le, h3⟩, ⟨le_rfl, h1⟩]
    · simp only [notMem_empty, or_false]
      refine and_congr_left fun h3 => ⟨fun h2 => h2.lt_of_ne ?_, le_of_lt⟩
      rintro rfl
      exact h1 h3
  rw [gapVertex, h, card_union_of_disjoint]
  · split_ifs with h1
    · subst h1
      simp [gapVertex]
    · simp [gapVertex, Ne.symm h1]
  · split_ifs
    · simp
    · simp

/-- Translating a configuration does not change its cell. -/
theorem exists_ofInjective_sub_const {x : Fin n → Fin d → ℝ} {p : Cell d n}
    (h : ∃ hx, ConfigurationCell.ofInjective x hx = p) (c : Fin d → ℝ) :
    ∃ hx, ConfigurationCell.ofInjective (fun a => x a - c) hx = p := by
  obtain ⟨hx, rfl⟩ := h
  refine exists_ofInjective_eq_of_before fun k a b hk => ?_
  obtain ⟨h1, h2⟩ := ConfigurationCell.before_ofInjective.1 hk
  exact ⟨fun j hj => by simp only [Pi.sub_apply, h1 j hj], sub_lt_sub_right h2 _⟩

theorem exists_ofInjective_gapVertex (f : Fin m → Fin d) :
    ∃ h, ConfigurationCell.ofInjective (gapVertex f) h = gapCell f := by
  refine exists_ofInjective_eq_of_before fun k a b hk => ?_
  obtain ⟨h1, h2⟩ := hk
  rw [gapCell_R] at h1
  push Not at h1
  obtain ⟨i, hi, hi', hik⟩ := h1
  have key : ∀ i : Fin m, a ≤ i.castSucc → i.castSucc < b → k ≤ f i := fun i hi hi' => by
    by_contra h3
    exact (h2 (f i) (not_le.1 h3) i hi hi').false
  have hab : a ≤ b := hi.trans hi'.le
  constructor
  · intro j hj
    simp only [gapVertex]
    congr 2
    ext l
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_left fun hl => ⟨fun h3 => h3.trans_le hab, fun h3 => ?_⟩
    by_contra h4
    exact (hl ▸ key l (not_lt.1 h4) h3).not_gt hj
  · simp only [gapVertex, Nat.cast_lt]
    refine card_lt_card ⟨fun l hl => ?_, fun h3 => ?_⟩
    · rw [mem_filter] at hl ⊢
      exact ⟨mem_univ _, hl.2.1.trans_le hab, hl.2.2⟩
    · have h4 := h3 (mem_filter.2 ⟨mem_univ i, hi', le_antisymm hik (key i hi hi')⟩)
      exact (mem_filter.1 h4).2.1.not_ge hi

/-- **The vertex of the model in the cell `p`**: for the permutation `σ` and the indices `f` of `p`,
the configuration with `x (σ (i + 1)) = x (σ i) + e_(f i)` and sum zero. -/
noncomputable def cellVertex (p : Cell d (m + 1)) : Fin (m + 1) → Fin d → ℝ :=
  tupAct ((gapCellEquiv d m).symm p).1 fun a =>
    gapVertex ((gapCellEquiv d m).symm p).2 a -
      ((m : ℝ) + 1)⁻¹ • ∑ b, gapVertex ((gapCellEquiv d m).symm p).2 b

theorem cellVertex_gapCellEquiv (σ : Equiv.Perm (Fin (m + 1))) (f : Fin m → Fin d) :
    cellVertex (gapCellEquiv d m (σ, f)) =
      tupAct σ fun a => gapVertex f a - ((m : ℝ) + 1)⁻¹ • ∑ b, gapVertex f b := by
  rw [cellVertex, Equiv.symm_apply_apply]

/-- The successive differences of the vertex are unit vectors. -/
theorem cellVertex_succ (σ : Equiv.Perm (Fin (m + 1))) (f : Fin m → Fin d) (i : Fin m) :
    cellVertex (gapCellEquiv d m (σ, f)) (σ i.succ) =
      cellVertex (gapCellEquiv d m (σ, f)) (σ i.castSucc) + Pi.single (f i) 1 := by
  simp only [cellVertex_gapCellEquiv, tupAct, Equiv.symm_apply_apply, gapVertex_succ]
  abel

/-- The points of the vertex have the sum zero. -/
theorem sum_cellVertex (p : Cell d (m + 1)) : ∑ a, cellVertex p a = 0 := by
  obtain ⟨⟨σ, f⟩, rfl⟩ := (gapCellEquiv d m).surjective p
  rw [cellVertex_gapCellEquiv]
  simp only [tupAct]
  rw [Equiv.sum_comp σ.symm fun a => gapVertex f a - ((m : ℝ) + 1)⁻¹ • ∑ b, gapVertex f b,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have h : ((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 1)⁻¹ = 1 := by
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  rw [h, one_smul, sub_self]

/-- The choice of the vertices commutes with permutations. -/
theorem cellVertex_smul (σ : Equiv.Perm (Fin (m + 1))) (p : Cell d (m + 1)) :
    cellVertex (σ • p) = tupAct σ (cellVertex p) := by
  obtain ⟨⟨τ, f⟩, rfl⟩ := (gapCellEquiv d m).surjective p
  rw [smul_gapCellEquiv, cellVertex_gapCellEquiv, cellVertex_gapCellEquiv]
  rfl

/-- The vertex of the cell `p` lies in the cell `p`. -/
theorem isCellSection_cellVertex : IsCellSection (cellVertex (d := d) (m := m)) := by
  intro p
  obtain ⟨⟨σ, f⟩, rfl⟩ := (gapCellEquiv d m).surjective p
  rw [cellVertex_gapCellEquiv]
  obtain ⟨h, h1⟩ := exists_ofInjective_sub_const (exists_ofInjective_gapVertex f)
    (((m : ℝ) + 1)⁻¹ • ∑ b, gapVertex f b)
  exact ⟨h.comp σ.symm.injective, by rw [ofInjective_tupAct σ h, h1, gapCellEquiv_apply]⟩

/-- The model with the vertices `cellVertex p` consists of tuples with sum zero. -/
theorem cellModel_cellVertex_subset :
    cellModel (cellVertex (d := d) (m := m)) ⊆ W (m + 1) d := by
  rintro _ ⟨q, -, rfl⟩
  exact mem_Wsub.1 (Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (mem_Wsub.2 (sum_cellVertex p)))

/-! ### The dimension -/

/-- Larger indices give a smaller cell. -/
theorem gapCell_le_gapCell {f g : Fin m → Fin d} (h : f ≤ g) : gapCell g ≤ gapCell f := by
  intro k a b hk
  have h1 : ¬(gapCell f).R k b a := fun h1 => hk.1 fun i hi hi' => (h1 i hi hi').trans_le (h i)
  obtain ⟨j, hj, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin d))
    {j | ¬(gapCell f).R j b a} ⟨k, h1⟩
  have h2 : (gapCell f).Before j a b := ⟨hj, fun i hi => not_not.1 fun h3 => hmin i h3 hi⟩
  rcases (not_lt.1 (hmin k h1)).lt_or_eq with h3 | rfl
  · exact Or.inr ⟨j, h3, Or.inl h2⟩
  · exact Or.inl h2

/-- There is a chain of cells with `(n - 1)(d - 1) + 1` elements: the indices of the gaps are raised
from `0` to `d - 1`, one gap after the other. -/
theorem exists_card_eq_mem_cellComplex (hd : d ≠ 0) (hn : n ≠ 0) :
    ∃ c ∈ cellComplex d n, c.card = (n - 1) * (d - 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  let f : ℕ → Fin m → Fin (c + 1) := fun j i => ⟨min (j - i * c) c, by omega⟩
  have hmono : ∀ j j', j ≤ j' → f j ≤ f j' := fun j j' hj i =>
    Fin.mk_le_mk.2 (min_le_min_right c (Nat.sub_le_sub_right hj _))
  have hlt : ∀ j j', j < j' → j' ≤ m * c → f j ≠ f j' := by
    intro j j' hj hj' h
    have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · omega
      · exact hc
    have h1 : j / c < m := (Nat.div_lt_iff_lt_mul hc).2 (hj.trans_le hj')
    have h2 := Fin.mk.inj (congrFun h ⟨j / c, h1⟩)
    have h3 := Nat.div_add_mod' j c
    have h4 := Nat.mod_lt j hc
    simp only at h2
    omega
  refine ⟨(range (m * c + 1)).image fun j => gapCell (f j),
    ⟨(nonempty_range_iff.2 (Nat.succ_ne_zero _)).image _, ?_⟩, ?_⟩
  · intro p hp q hq _
    obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    obtain ⟨j', -, rfl⟩ := mem_image.1 (mem_coe.1 hq)
    rcases le_total j j' with h | h
    · exact Or.inr (gapCell_le_gapCell (hmono j j' h))
    · exact Or.inl (gapCell_le_gapCell (hmono j' j h))
  · refine (card_image_of_injOn fun j hj j' hj' h => ?_).trans (card_range _)
    have hj := mem_range.1 (mem_coe.1 hj)
    have hj' := mem_range.1 (mem_coe.1 hj')
    have h1 : f j = f j' := gapCell_injective h
    rcases lt_trichotomy j j' with h2 | h2 | h2
    · exact absurd h1 (hlt j j' h2 (by omega))
    · exact h2
    · exact absurd h1.symm (hlt j' j h2 (by omega))

/-- **The complex of cells has the dimension `(d - 1)(n - 1)`**: the largest number of elements of a
chain of cells is `(n - 1)(d - 1) + 1`. -/
theorem isGreatest_card_cellComplex (hd : d ≠ 0) (hn : n ≠ 0) :
    IsGreatest (card '' cellComplex d n) ((n - 1) * (d - 1) + 1) :=
  ⟨exists_card_eq_mem_cellComplex hd hn, by
    rintro _ ⟨c, hc, rfl⟩
    exact card_le_of_mem_cellComplex hc⟩

end TopComb.ConvexEquipartitions
