module

public import TopComb.ConvexEquipartitions.Cells

@[expose] public section

/-!
# The dimension of the complex of cells of the configuration space

The stratum of a cell `p` has the dimension `∑ k, b_k`, where `b_k` is the number of the blocks of
the ordered partition of `p` with the index `k`. This number is strictly monotone in `p`
(`cellRank_strictMono`). As `b_k ≥ 1` for all `k`, and `b_k = n` for the last index, it takes at
most `(d - 1)(n - 1) + 1` values, so every chain has at most `(d - 1)(n - 1) + 1` elements
(`card_le_of_mem_cellComplex`), and the complex of cells has at most the dimension
`(d - 1)(n - 1)`.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

open Finset

namespace TopComb.ConvexEquipartitions

variable {d n : ℕ}

/-- The blocks of the ordered partition of the cell `p` with the index `k`. -/
def blockSetoid (p : Cell d n) (k : Fin d) : Setoid (Fin n) where
  r a b := p.R k a b ∧ p.R k b a
  iseqv := ⟨fun a => ⟨(p.total k a a).elim id id, (p.total k a a).elim id id⟩,
    fun h => ⟨h.2, h.1⟩, fun h h' => ⟨p.trans k _ _ _ h.1 h'.1, p.trans k _ _ _ h'.2 h.2⟩⟩

/-- The number of the blocks of the ordered partition of the cell `p` with the index `k`. -/
noncomputable def blockCount (p : Cell d n) (k : Fin d) : ℕ := Nat.card (Quotient (blockSetoid p k))

/-- The sum of the numbers of the blocks of the partitions of `p`, which is the dimension of the
stratum of `p`. -/
noncomputable def cellRank (p : Cell d n) : ℕ := ∑ k, blockCount p k

theorem blockSetoid_iff (p : Cell d n) (k : Fin d) (a b : Fin n) :
    blockSetoid p k a b ↔ ∀ j ≤ k, ¬p.Before j a b ∧ ¬p.Before j b a := by
  change p.R k a b ∧ p.R k b a ↔ _
  rw [p.R_iff, p.R_iff]
  exact ⟨fun h j hj => ⟨h.2 j hj, h.1 j hj⟩,
    fun h => ⟨fun j hj => (h j hj).2, fun j hj => (h j hj).1⟩⟩

/-- The blocks of a larger cell are contained in the blocks of a smaller one. -/
theorem blockSetoid_le {p q : Cell d n} (h : p ≤ q) (k : Fin d) :
    blockSetoid q k ≤ blockSetoid p k := by
  have key : ∀ a b j, (∀ i ≤ j, ¬q.Before i a b ∧ ¬q.Before i b a) → ¬p.Before j a b := by
    intro a b j hq hp
    rcases h j a b hp with h1 | ⟨i, hi, h1 | h1⟩
    exacts [(hq j le_rfl).1 h1, (hq i hi.le).1 h1, (hq i hi.le).2 h1]
  intro a b hab
  rw [blockSetoid_iff] at hab ⊢
  exact fun j hj => ⟨key a b j fun i hi => hab i (hi.trans hj),
    key b a j fun i hi => (hab i (hi.trans hj)).symm⟩

theorem blockCount_mono {p q : Cell d n} (h : p ≤ q) (k : Fin d) :
    blockCount p k ≤ blockCount q k :=
  Nat.card_le_card_of_surjective (Quotient.map id (blockSetoid_le h k))
    fun y => y.inductionOn fun a => ⟨Quotient.mk _ a, rfl⟩

/-- If the numbers of the blocks agree, so do the blocks. -/
theorem blockSetoid_eq_of_blockCount_eq {p q : Cell d n} (h : p ≤ q) {k : Fin d}
    (hk : blockCount p k = blockCount q k) : blockSetoid q k = blockSetoid p k := by
  refine le_antisymm (blockSetoid_le h k) fun a b hab => ?_
  have h1 : Function.Surjective (Quotient.map id (blockSetoid_le h k)) :=
    fun y => y.inductionOn fun a => ⟨Quotient.mk _ a, rfl⟩
  have h2 := h1.bijective_of_nat_card_le hk.ge
  exact Quotient.exact (h2.1 (Quotient.sound hab : Quotient.mk (blockSetoid p k) a = _))

/-- A cell whose points have different first coordinates is a maximal element. -/
theorem isMax_of_forall_before_zero {p : Cell (d + 1) n}
    (h : ∀ a b, a ≠ b → p.Before 0 a b ∨ p.Before 0 b a) : IsMax p := by
  intro q hpq k a b hk
  have hab : a ≠ b := by
    rintro rfl
    exact hk.1 ((q.total k a a).elim id id)
  have key : ∀ a b, p.Before 0 a b → q.Before 0 a b := fun a b h1 =>
    (hpq 0 a b h1).resolve_right fun ⟨j, hj, _⟩ => Fin.not_lt_zero j hj
  rcases h a b hab with h1 | h1
  · obtain ⟨rfl, -⟩ := hk.unique (Or.inl (key a b h1))
    exact Or.inl h1
  · obtain ⟨rfl, h2⟩ := hk.unique (Or.inr (key b a h1))
    exact absurd ((q.total 0 a b).resolve_right hk.1) (key b a h1).1

/-- A cell whose points agree in all coordinates but the last is a minimal element. -/
theorem isMin_of_forall_before_last {p : Cell (d + 1) n}
    (h : ∀ a b, a ≠ b → p.Before (Fin.last d) a b ∨ p.Before (Fin.last d) b a) : IsMin p := by
  intro q hqp k a b hk
  have hab : a ≠ b := by
    rintro rfl
    exact hk.1 ((p.total k a a).elim id id)
  have hkl : k = Fin.last d := by
    rcases h a b hab with h1 | h1
    exacts [(hk.unique (Or.inl h1)).1.symm, (hk.unique (Or.inr h1)).1.symm]
  subst hkl
  obtain ⟨j, hj⟩ := q.exists_before hab
  have hjl : j = Fin.last d := by
    by_contra hne
    rcases hj with hj | hj
    · rcases hqp j a b hj with h1 | ⟨i, hi, h1⟩
      · exact hne (hk.unique (Or.inl h1)).1
      · exact (hi.trans_le (Fin.le_last j)).ne (hk.unique h1).1
    · rcases hqp j b a hj with h1 | ⟨i, hi, h1⟩
      · exact hne (hk.unique (Or.inr h1)).1
      · exact (hi.trans_le (Fin.le_last j)).ne (hk.unique h1.symm).1
  subst hjl
  refine Or.inl (hj.resolve_right fun hj => ?_)
  rcases hqp _ b a hj with h1 | ⟨i, hi, h1⟩
  · exact h1.1 ((p.total _ a b).resolve_right hk.1)
  · exact hi.ne (hk.unique h1.symm).1

/-- **The dimension of the strata is strictly monotone** on the poset of cells. -/
theorem cellRank_strictMono : StrictMono (cellRank (d := d) (n := n)) := by
  intro p q hpq
  refine (sum_le_sum fun k _ => blockCount_mono hpq.le k).lt_of_ne fun h => hpq.not_ge ?_
  have h1 := (sum_eq_sum_iff_of_le fun k _ => blockCount_mono hpq.le k).1 h
  have h2 : ∀ k, blockSetoid q k = blockSetoid p k := fun k =>
    blockSetoid_eq_of_blockCount_eq hpq.le (h1 k (mem_univ k))
  intro k a b hk
  have h3 : ¬blockSetoid p k a b := by
    rw [← h2, blockSetoid_iff]
    exact fun h3 => (h3 k le_rfl).1 hk
  rw [blockSetoid_iff] at h3
  push Not at h3
  obtain ⟨j, hj, h3⟩ := h3
  have h4 : p.Before j a b ∨ p.Before j b a := by tauto
  rcases hj.lt_or_eq with hj | rfl
  · exact Or.inr ⟨j, hj, h4⟩
  · refine Or.inl (h4.resolve_right fun h5 => ?_)
    rcases hpq.le j b a h5 with h6 | ⟨i, hi, h6⟩
    · exact h6.1 ((q.total j a b).resolve_right hk.1)
    · exact hi.ne (hk.unique h6.symm).1

theorem blockCount_le (p : Cell d n) (k : Fin d) : blockCount p k ≤ n := by
  rw [blockCount]
  simpa using Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := blockSetoid p k))

theorem one_le_blockCount [NeZero n] (p : Cell d n) (k : Fin d) : 1 ≤ blockCount p k :=
  Nat.card_pos

/-- The blocks of the last partition are points. -/
theorem blockCount_last (p : Cell (d + 1) n) : blockCount p (Fin.last d) = n := by
  have h : Function.Injective (Quotient.mk (blockSetoid p (Fin.last d))) := fun a b hab =>
    p.separates a b fun k => by
      obtain ⟨h1, h2⟩ : p.R (Fin.last d) a b ∧ p.R (Fin.last d) b a := Quotient.exact hab
      exact ⟨p.refines _ _ (Fin.le_last k) _ _ h1, p.refines _ _ (Fin.le_last k) _ _ h2⟩
  rw [blockCount]
  simpa using (Nat.card_congr (Equiv.ofBijective _ ⟨h, Quotient.mk_surjective⟩)).symm

theorem cellRank_mem_Icc [NeZero n] (p : Cell (d + 1) n) :
    cellRank p ∈ Icc (d + n) (d * n + n) := by
  rw [cellRank, Fin.sum_univ_castSucc, blockCount_last, mem_Icc]
  constructor
  · refine Nat.add_le_add_right ?_ n
    simpa using card_nsmul_le_sum univ (fun k : Fin d => blockCount p k.castSucc) 1
      fun k _ => one_le_blockCount p _
  · refine Nat.add_le_add_right ?_ n
    simpa using sum_le_card_nsmul univ (fun k : Fin d => blockCount p k.castSucc) n
      fun k _ => blockCount_le p _

/-- **The complex of cells of `n` points in `ℝ^d` has at most the dimension `(d - 1)(n - 1)`**: a
chain of cells has at most `(n - 1)(d - 1) + 1` elements. -/
theorem card_le_of_mem_cellComplex {c : Finset (Cell d n)} (hc : c ∈ cellComplex d n) :
    c.card ≤ (n - 1) * (d - 1) + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (Cell 0 n) := ⟨fun p q => ConfigurationCell.ext fun k => k.elim0⟩
    exact (card_le_one_of_subsingleton c).trans (Nat.le_add_left _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Cell d 0) := ⟨fun p q => ConfigurationCell.ext fun k a => a.elim0⟩
    exact (card_le_one_of_subsingleton c).trans (Nat.le_add_left _ _)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine (card_le_card_of_injOn cellRank (fun p _ => cellRank_mem_Icc p) fun p hp q hq h => ?_).trans
    ?_
  · by_contra hne
    rcases hc.2 hp hq hne with h1 | h1
    · exact (cellRank_strictMono (h1.lt_of_ne hne)).ne h
    · exact (cellRank_strictMono (h1.lt_of_ne' hne)).ne' h
  · rw [Nat.card_Icc]
    refine Nat.sub_le_iff_le_add.2 (le_of_eq ?_)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring

end TopComb.ConvexEquipartitions
