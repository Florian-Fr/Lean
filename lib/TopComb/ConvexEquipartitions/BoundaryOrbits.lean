module

public import TopComb.ConvexEquipartitions.TopChainStrata
public import TopComb.ConvexEquipartitions.TopChainBoundary
public import TopComb.TopObstruction.Primary
public import TopComb.AKS.Ozaydin
public import Mathlib.Data.Nat.Multiplicity

@[expose] public section

/-!
# The boundary of the chain of a minimal cell and the binomial coefficients

The chains strictly above `baseCell c n` in `Cell (c + 1) n` are divided into classes by the first
block `headSet (f 0)` of the smallest cell: the set of the points that come first in the order by
all coordinates but the last. This is a proper nonempty subset `A` of `Fin n`. If `A` and `A'` have
the same number of elements, a permutation that maps `A` onto `A'` and is monotone on `A` and on the
complement of `A` maps the class of `A` to the class of `A'`, and it multiplies the signs of the
chains by the sign of its determinant on `W_n^{⊕c}`. So for an equivariant cochain `e`, the classes
of the `n.choose j` sets with `j` elements contribute the same number.

* `exists_sum_topCoeff_mul_cobdry_eq`: **the pairing of the chain above `baseCell c n` with the
  coboundary of an equivariant cochain is `∑ j ∈ {1, …, n - 1}, n.choose j * γ j` with integers
  `γ j`**;
* `dvd_sum_topCoeff_mul_cobdry`: it is divisible by `p` if `n` is a power of the prime `p`.

This is Lemma 4.2 of Blagojević and Ziegler, for the order complex of the poset of cells.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

noncomputable section

open Finset TopComb.TopObstruction

namespace TopComb.ConvexEquipartitions

variable {c n m : ℕ}

/-! ### The first block of a cell -/

open scoped Classical in
/-- The first block of a cell in the order of the points by all coordinates but the last. -/
def headSet (u : Cell (c + 1) n) : Finset (Fin n) :=
  univ.filter fun a => ∀ b, ∀ k : Fin c, u.R k.castSucc a b

theorem mem_headSet {u : Cell (c + 1) n} {a : Fin n} :
    a ∈ headSet u ↔ ∀ b, ∀ k : Fin c, u.R k.castSucc a b := by simp [headSet]

theorem mem_headSet_smul {g : Equiv.Perm (Fin n)} {u : Cell (c + 1) n} {a : Fin n} :
    a ∈ headSet (g • u) ↔ g⁻¹ a ∈ headSet u := by
  rw [mem_headSet, mem_headSet]
  exact ⟨fun h b k => by simpa [ConfigurationCell.smul_R] using h (g b) k,
    fun h b k => h (g⁻¹ b) k⟩

/-- Points that are separated by the last coordinate only belong to the same block. -/
theorem mem_headSet_iff_of_before_last {u : Cell (c + 1) n} {a b : Fin n}
    (h : u.Before (Fin.last c) a b) : a ∈ headSet u ↔ b ∈ headSet u := by
  have h1 : ∀ k : Fin c, u.R k.castSucc a b := fun k =>
    u.refines _ _ (Fin.le_last _) _ _ ((u.total _ a b).resolve_right h.1)
  have h2 : ∀ k : Fin c, u.R k.castSucc b a := fun k => h.2 _ (Fin.castSucc_lt_last k)
  rw [mem_headSet, mem_headSet]
  exact ⟨fun h3 x k => u.trans _ _ _ _ (h2 k) (h3 x k),
    fun h3 x k => u.trans _ _ _ _ (h1 k) (h3 x k)⟩

theorem headSet_ne_univ {u : Cell (c + 1) n} (hu : baseCell c n < u) : headSet u ≠ univ := by
  intro h
  refine hu.not_ge fun k a b hk => ?_
  cases k using Fin.lastCases with
  | last => exact Or.inl (before_baseCell.2 ⟨rfl, baseCell_le_iff.1 hu.le a b hk⟩)
  | cast k => exact absurd (mem_headSet.1 (h ▸ mem_univ b) a k) hk.1

theorem headSet_nonempty {u : Cell (c + 1) n} (hu : baseCell c n < u) : (headSet u).Nonempty := by
  have hn : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact headSet_ne_univ hu (Subsingleton.elim _ _)
  cases c with
  | zero => exact ⟨hn.some, mem_headSet.2 fun _ k => k.elim0⟩
  | succ c =>
    obtain ⟨a, -, ha⟩ := (univ : Finset (Fin n)).exists_min_image
      (fun a => rankPoint u a (Fin.last c).castSucc) univ_nonempty
    refine ⟨a, mem_headSet.2 fun b k => u.refines _ _ ?_ _ _
      ((rankPoint_le_iff u _ a b).1 (ha b (mem_univ b)))⟩
    exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last k)

theorem card_headSet_mem {u : Cell (c + 1) n} (hu : baseCell c n < u) :
    (headSet u).card ∈ Icc 1 (n - 1) := by
  have h1 := (headSet_nonempty hu).card_pos
  have h2 := card_lt_univ_of_notMem (s := headSet u) (x := ?_) ?_
  · rw [Fintype.card_fin] at h2
    exact mem_Icc.2 ⟨h1, by omega⟩
  · exact (not_forall.1 fun h => headSet_ne_univ hu (eq_univ_iff_forall.2 h)).choose
  · exact (not_forall.1 fun h => headSet_ne_univ hu (eq_univ_iff_forall.2 h)).choose_spec

/-! ### Permutations that are monotone on a set and on its complement -/

/-- `g` maps `A` onto `A'`, and it is monotone on `A` and on the complement of `A`. -/
def Shuffles (g : Equiv.Perm (Fin n)) (A A' : Finset (Fin n)) : Prop :=
  (∀ a, g a ∈ A' ↔ a ∈ A) ∧ ∀ a b, a < b → (a ∈ A ↔ b ∈ A) → g a < g b

theorem Shuffles.inv {g : Equiv.Perm (Fin n)} {A A' : Finset (Fin n)} (h : Shuffles g A A') :
    Shuffles g⁻¹ A' A := by
  have h1 : ∀ a, g⁻¹ a ∈ A ↔ a ∈ A' := fun a => by rw [← h.1]; simp
  refine ⟨h1, fun a b hab hA => ?_⟩
  by_contra h2
  rcases (not_lt.1 h2).lt_or_eq with h3 | h3
  · have h4 := h.2 _ _ h3 (by rw [h1, h1, hA])
    exact lt_asymm hab (by simpa using h4)
  · exact hab.ne (g⁻¹.injective h3).symm

theorem exists_shuffles {A A' : Finset (Fin n)} (h : A.card = A'.card) :
    ∃ g : Equiv.Perm (Fin n), Shuffles g A A' := by
  classical
  have h1 : Fintype.card {a // a ∈ A} = A.card := Fintype.card_coe A
  have h1' : Fintype.card {a // a ∈ A'} = A.card := (Fintype.card_coe A').trans h.symm
  have h2 : Fintype.card {a // a ∉ A} = n - A.card := by
    rw [Fintype.card_subtype_compl, h1, Fintype.card_fin]
  have h2' : Fintype.card {a // a ∉ A'} = n - A.card := by
    rw [Fintype.card_subtype_compl, h1', Fintype.card_fin]
  let e := (monoEquivOfFin _ h1).symm.trans (monoEquivOfFin _ h1')
  let e' := (monoEquivOfFin _ h2).symm.trans (monoEquivOfFin _ h2')
  let g : Equiv.Perm (Fin n) := Equiv.subtypeCongr e.toEquiv e'.toEquiv
  have hg : ∀ a (ha : a ∈ A), g a = e ⟨a, ha⟩ := fun a ha => by
    simp [g, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos ha]
  have hg' : ∀ a (ha : a ∉ A), g a = e' ⟨a, ha⟩ := fun a ha => by
    simp [g, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg ha]
  refine ⟨g, fun a => ?_, fun a b hab hA => ?_⟩
  · by_cases ha : a ∈ A
    · rw [hg a ha]
      exact iff_of_true (e ⟨a, ha⟩).2 ha
    · rw [hg' a ha]
      exact iff_of_false (e' ⟨a, ha⟩).2 ha
  · by_cases ha : a ∈ A
    · rw [hg a ha, hg b (hA.1 ha)]
      exact e.lt_iff_lt.2 hab
    · rw [hg' a ha, hg' b fun hb => ha (hA.2 hb)]
      exact e'.lt_iff_lt.2 hab

/-- A permutation that is monotone on the first block of `u` and on its complement keeps `u` above
`baseCell c n`. -/
theorem Shuffles.baseCell_lt {g : Equiv.Perm (Fin n)} {A' : Finset (Fin n)} {u : Cell (c + 1) n}
    (hg : Shuffles g (headSet u) A') (hu : baseCell c n < u) : baseCell c n < g • u := by
  have hle : baseCell c n ≤ g • u := baseCell_le_iff.2 fun a b hab => by
    have h1 : u.Before (Fin.last c) (g⁻¹ a) (g⁻¹ b) := hab
    have h2 := hg.2 _ _ (baseCell_le_iff.1 hu.le _ _ h1) (mem_headSet_iff_of_before_last h1)
    simpa using h2
  refine lt_of_le_of_ne hle fun h => ?_
  have h1 : g • u ≤ u := h ▸ hu.le
  exact hu.ne (h.trans (ConfigurationCell.smul_eq_of_le h1))

/-! ### The signs of the translated chains -/

theorem rimCoeff_smul (b : Module.Basis (Fin (m + 1)) ℝ (Wsub n c)) {g : Equiv.Perm (Fin n)}
    {A' : Finset (Fin n)} {f : Fin (m + 1) → Cell (c + 1) n} (hf : StrictMono f)
    (hτ : ∀ i, baseCell c n < f i) (hg : Shuffles g (headSet (f 0)) A') :
    (StrictMono fun i => g • f i) ∧ (∀ i, baseCell c n < g • f i) ∧
      rimCoeff b (baseCell c n) cellValue (fun i => g • f i) =
        (chiDet (AKS.wsubRep (r := n) (d := c)) g : ℤ) * rimCoeff b (baseCell c n) cellValue f := by
  have h1 : StrictMono fun i => g • f i := fun i j hij =>
    lt_of_le_not_ge (ConfigurationCell.smul_le_smul g (hf hij).le) fun h =>
      (hf hij).not_ge ((ConfigurationCell.smul_le_smul_iff g).1 h)
  have h2 : ∀ i, baseCell c n < g • f i := fun i =>
    (hg.baseCell_lt (hτ 0)).trans_le (ConfigurationCell.smul_le_smul g
      (hf.monotone (Fin.zero_le i)))
  refine ⟨h1, h2, ?_⟩
  rw [rimCoeff, rimCoeff, ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨hf, hτ⟩, coe_chiDet]
  have h3 : (fun i => cellValue (g • f i)) =
      ((AKS.wsubRep (r := n) (d := c) g : Wsub n c →L[ℝ] Wsub n c) : Wsub n c →ₗ[ℝ] Wsub n c) ∘
        fun i => cellValue (f i) := funext fun i => cellValue_smul g (f i)
  rw [h3, Module.Basis.det_comp, sign_mul, SignType.coe_mul]

open scoped Classical in
/-- The contribution of the chains with a given first block. -/
def headSum (b : Module.Basis (Fin (m + 1)) ℝ (Wsub n c)) (e : (Fin (m + 1) → Cell (c + 1) n) → ℤ)
    (A : Finset (Fin n)) : ℤ :=
  ∑ f : Fin (m + 1) → Cell (c + 1) n,
    if headSet (f 0) = A then rimCoeff b (baseCell c n) cellValue f * e f else 0

/-- **First blocks with the same number of elements contribute the same number.** -/
theorem headSum_eq (b : Module.Basis (Fin (m + 1)) ℝ (Wsub n c))
    {e : (Fin (m + 1) → Cell (c + 1) n) → ℤ}
    (he : IsEqv ⊤ (chiDet (AKS.wsubRep (r := n) (d := c))) e)
    {A A' : Finset (Fin n)} (h : A.card = A'.card) : headSum b e A = headSum b e A' := by
  classical
  obtain ⟨g, hg⟩ := exists_shuffles h
  rw [headSum, headSum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun f => ?_
  have hA : headSet (g • f 0) = A' ↔ headSet (f 0) = A := by
    constructor
    · intro h1
      ext a
      rw [← hg.1, ← h1, mem_headSet_smul]
      simp
    · intro h1
      ext a
      rw [mem_headSet_smul, h1, hg.inv.1]
  change _ = if headSet (g • f 0) = A' then
    rimCoeff b (baseCell c n) cellValue (fun i => g • f i) * e (fun i => g • f i) else 0
  simp only [hA]
  split_ifs with h0
  swap
  · rfl
  by_cases hf : StrictMono f ∧ ∀ i, baseCell c n < f i
  · obtain ⟨-, -, h1⟩ := rimCoeff_smul b hf.1 hf.2 (h0 ▸ hg)
    rw [h1, he g (Subgroup.mem_top g)]
    have h2 : (chiDet (AKS.wsubRep (r := n) (d := c)) g : ℤ) *
        (chiDet (AKS.wsubRep (r := n) (d := c)) g : ℤ) = 1 :=
      Int.units_coe_mul_self _
    linear_combination (-(rimCoeff b (baseCell c n) cellValue f * e f)) * h2
  · have h1 : ¬ (StrictMono (fun i => g • f i) ∧ ∀ i, baseCell c n < g • f i) := by
      rintro ⟨h1, h2⟩
      have h3 := rimCoeff_smul b h1 h2 (g := g⁻¹) (A' := A) (by
        rw [hA.2 h0]
        exact hg.inv)
      simp only [inv_smul_smul] at h3
      exact hf ⟨h3.1, h3.2.1⟩
    rw [rimCoeff, rimCoeff, ite_eq_right hf, ite_eq_right h1, zero_mul, zero_mul]

/-- **The pairing of the chain of the maximal chains above a minimal cell with the coboundary of an
equivariant cochain is a combination of the binomial coefficients** `n.choose j`, `0 < j < n`
(Lemma 4.2 of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant
obstruction theory*). -/
theorem exists_sum_topCoeff_mul_cobdry_eq (b : Module.Basis (Fin (m + 1)) ℝ (Wsub n c))
    {e : (Fin (m + 1) → Cell (c + 1) n) → ℤ}
    (he : IsEqv ⊤ (chiDet (AKS.wsubRep (r := n) (d := c))) e) :
    ∃ γ : ℕ → ℤ, ∑ x, topCoeff b (baseCell c n) cellValue x * cobdry e x =
      ∑ j ∈ Icc 1 (n - 1), (n.choose j : ℤ) * γ j := by
  classical
  refine ⟨fun j => headSum b e (univ.filter fun a : Fin n => (a : ℕ) < j), ?_⟩
  rw [(isConeFan_cellOf c n).sum_topCoeff_mul_cobdry b e]
  have h1 : ∀ j ∈ Icc 1 (n - 1), (n.choose j : ℤ) *
      headSum b e (univ.filter fun a : Fin n => (a : ℕ) < j) =
        ∑ A ∈ powersetCard j univ, headSum b e A := by
    intro j hj
    have h2 : (univ.filter fun a : Fin n => (a : ℕ) < j).card = j := by
      have := (mem_Icc.1 hj).2
      rw [Fin.card_filter_val_lt]
      omega
    rw [Finset.sum_congr rfl fun A hA => headSum_eq b he
      ((mem_powersetCard.1 hA).2.trans h2.symm), Finset.sum_const, card_powersetCard, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1]
  simp only [headSum]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : StrictMono f ∧ ∀ i, baseCell c n < f i
  · rw [Finset.sum_eq_single_of_mem _ (card_headSet_mem (hf.2 0)) fun j _ hj =>
      Finset.sum_eq_zero fun A hA => ite_eq_right fun h2 =>
        hj ((mem_powersetCard.1 hA).2.symm.trans (congrArg card h2.symm)),
      Finset.sum_eq_single_of_mem (headSet (f 0)) (mem_powersetCard.2 ⟨subset_univ _, rfl⟩)
        fun A _ hA => ite_eq_right fun h2 => hA h2.symm, ite_eq_left rfl]
  · have h2 : rimCoeff b (baseCell c n) cellValue f = 0 := ite_eq_right hf
    simp [h2]

/-- **The pairing with an equivariant coboundary is divisible by `p`** if the number of the points
is a power of the prime `p`. -/
theorem dvd_sum_topCoeff_mul_cobdry {p k : ℕ} (hp : p.Prime) (hn : n = p ^ k)
    (b : Module.Basis (Fin (m + 1)) ℝ (Wsub n c))
    {e : (Fin (m + 1) → Cell (c + 1) n) → ℤ}
    (he : IsEqv ⊤ (chiDet (AKS.wsubRep (r := n) (d := c))) e) :
    (p : ℤ) ∣ ∑ x, topCoeff b (baseCell c n) cellValue x * cobdry e x := by
  obtain ⟨γ, hγ⟩ := exists_sum_topCoeff_mul_cobdry_eq b he
  rw [hγ]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_right ?_ _
  have h1 := mem_Icc.1 hj
  rw [Int.natCast_dvd_natCast, hn]
  exact hp.dvd_choose_pow (by omega) (by omega)

end TopComb.ConvexEquipartitions
