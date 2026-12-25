module

public import TopComb.ConfigurationCells.CellBetti
public import TopComb.ConfigurationCells.PlaneBetti
public import Mathlib.Data.Nat.Multiplicity

@[expose] public section

/-!
# The theorem of Fuks on the mod-2 Betti numbers in the plane

The dimension of `Hⁱ(F(ℝ², n)/𝔖_n; 𝔽₂)` is the number of multisets of powers of `2` with sum `n` and
with `n - i` elements (`finrank_plane`). For `n ≥ 1` the group of degree `n - 1` is not zero if and
only if `n` is a power of `2` (`nontrivial_plane_iff`).

The upper bound is `finrank_plane_le`. For the lower bound let `s` be a multiset of powers of `2`.
The sum of the cells whose words are the different arrangements of `s` is a cocycle of the complex
of `CellBetti` (`coboundary_binarySum`): if two neighbouring letters `k`, `k'` are added, the
arrangement with `k'`, `k` gives the same word, and `(k + k).choose k` is even. These cocycles are
linearly independent modulo the coboundaries, since a coboundary has the coefficient zero at each
word of powers of `2` (`coboundary_eq_zero_of_isBinary`).
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology
open TopComb.Height (F R H)
open TopComb.Geometry (UnorderedEuclidean)

variable {N i j : ℕ}

/-! ### Exchanging the two letters -/

/-- Exchange the first two letters. -/
def swapHead : List ℕ → List ℕ
  | k :: k' :: v => k' :: k :: v
  | w => w

/-- If `u` arises from `w` by adding two neighbouring letters, exchange these letters. -/
def swapMerge : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | k :: w, [] => k :: w
  | k :: w, x :: u => if k = x then k :: swapMerge w u else swapHead (k :: w)

theorem swapMerge_here {k k' : ℕ} (hk' : 0 < k') (v : List ℕ) :
    swapMerge (k :: k' :: v) ((k + k') :: v) = k' :: k :: v := by
  rw [swapMerge, ite_eq_right (by omega), swapHead]

theorem swapMerge_cons (k : ℕ) (w u : List ℕ) :
    swapMerge (k :: w) (k :: u) = k :: swapMerge w u := by
  rw [swapMerge, ite_eq_left rfl]

namespace OddMerge

variable {w u : List ℕ}

theorem swapMerge_perm (h : OddMerge w u) (hw : ∀ k ∈ w, 0 < k) : (swapMerge w u).Perm w := by
  induction h with
  | @here k k' v _ =>
    rw [swapMerge_here (hw k' (by simp))]
    exact .swap k k' v
  | cons k _ ih =>
    rw [swapMerge_cons]
    exact (ih fun k hk ↦ hw k (List.mem_cons_of_mem _ hk)).cons k

theorem oddMerge_swapMerge (h : OddMerge w u) (hw : ∀ k ∈ w, 0 < k) :
    OddMerge (swapMerge w u) u := by
  induction h with
  | @here k k' v h =>
    rw [swapMerge_here (hw k' (by simp)), add_comm k]
    rw [Nat.choose_symm_add, add_comm k] at h
    exact .here v h
  | cons k _ ih =>
    rw [swapMerge_cons]
    exact .cons k (ih fun k hk ↦ hw k (List.mem_cons_of_mem _ hk))

theorem swapMerge_swapMerge (h : OddMerge w u) (hw : ∀ k ∈ w, 0 < k) :
    swapMerge (swapMerge w u) u = w := by
  induction h with
  | @here k k' v h =>
    rw [swapMerge_here (hw k' (by simp)), add_comm k, swapMerge_here (hw k (by simp))]
  | cons k _ ih =>
    rw [swapMerge_cons, swapMerge_cons, ih fun k hk ↦ hw k (List.mem_cons_of_mem _ hk)]

theorem swapMerge_ne (h : OddMerge w u) (hw : ∀ k ∈ w, 0 < k) :
    swapMerge w u ≠ w := by
  induction h with
  | @here k k' v h =>
    rw [swapMerge_here (hw k' (by simp))]
    intro he
    obtain rfl := (List.cons_eq_cons.mp he).1
    exact not_odd_choose_self (hw k' (by simp)) h
  | cons k _ ih =>
    rw [swapMerge_cons]
    exact fun he ↦ ih (fun k hk ↦ hw k (List.mem_cons_of_mem _ hk)) (List.cons_eq_cons.mp he).2

theorem length_eq (h : OddMerge w u) : w.length = u.length + 1 := by
  induction h with
  | here _ _ => simp
  | cons _ _ ih => simp [ih]

/-- The second word has a letter that is not a power of `2`. -/
theorem exists_ne_two_pow (h : OddMerge w u) (hw : ∀ k ∈ w, 0 < k) :
    ∃ k ∈ u, 2 ^ Nat.log 2 k ≠ k := by
  induction h with
  | @here k k' v h =>
    refine ⟨k + k', by simp, fun he ↦ ?_⟩
    have h₁ := hw k (by simp)
    have h₂ := hw k' (by simp)
    rw [← he] at h
    exact Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr
      (Nat.prime_two.dvd_choose_pow h₁.ne' (by omega)))
  | cons k _ ih =>
    obtain ⟨x, hx, h⟩ := ih fun k hk ↦ hw k (List.mem_cons_of_mem _ hk)
    exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

end OddMerge

/-! ### The cocycles -/

/-- The words whose letters are powers of `2`. -/
def IsBinary (l : Fin N → Fin 2) : Prop := ∀ k ∈ columnWord l, 2 ^ Nat.log 2 k = k

/-- The multiset of the exponents of the letters of a word of powers of `2`. -/
def exponents (l : CellIndex 2 N j) (h : IsBinary l.1) : BinaryPartition (N + 1) j :=
  ⟨((columnWord l.1).map (Nat.log 2) : Multiset ℕ), by
    have h₁ : ((columnWord l.1).map (Nat.log 2)).map (2 ^ ·) = columnWord l.1 := by
      rw [List.map_map]
      exact (List.map_congr_left h).trans (List.map_id _)
    rw [Multiset.map_coe, h₁, Multiset.sum_coe, sum_columnWord], by
    have := codim_add_length l.1
    rw [l.2] at this
    rw [Multiset.coe_card, List.length_map]
    omega⟩

/-- Every multiset of exponents belongs to a cell. -/
theorem exists_exponents_eq (s : BinaryPartition (N + 1) j) :
    ∃ (l : CellIndex 2 N j) (h : IsBinary l.1), exponents l h = s := by
  obtain ⟨s, hs, hc⟩ := s
  induction s using Quotient.inductionOn with
  | h w =>
    obtain ⟨l, hl⟩ := exists_columnWord_eq (N := N) (w := w.map (2 ^ ·))
      (fun k hk ↦ by obtain ⟨e, -, rfl⟩ := List.mem_map.mp hk; positivity) hs
    have h₁ : codim l = j := by
      have h₁ := codim_add_length l
      have h₂ : w.length + j = N + 1 := hc
      rw [hl, List.length_map] at h₁
      omega
    refine ⟨⟨l, h₁⟩, fun k hk ↦ ?_, Subtype.ext ?_⟩
    · rw [hl] at hk
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hk
      rw [Nat.log_pow Nat.one_lt_two]
    · refine congrArg (fun w : List ℕ ↦ (w : Multiset ℕ)) ?_
      rw [hl, List.map_map]
      exact (List.map_congr_left fun e _ ↦ Nat.log_pow Nat.one_lt_two e).trans (List.map_id w)

open Classical in
/-- The linear combinations of the sums of the cells whose words are the arrangements of a given
multiset of powers of `2`. -/
def binarySum (N j : ℕ) : (BinaryPartition (N + 1) j → F) →ₗ[F] (CellIndex 2 N j → F) where
  toFun x l := if h : IsBinary l.1 then x (exponents l h) else 0
  map_add' x y := by
    funext l
    by_cases h : IsBinary l.1 <;> simp [h]
  map_smul' c x := by
    funext l
    by_cases h : IsBinary l.1 <;> simp [h]

theorem binarySum_of_isBinary (x : BinaryPartition (N + 1) j → F) {l : CellIndex 2 N j}
    (h : IsBinary l.1) : binarySum N j x l = x (exponents l h) := dite_eq_left h

theorem binarySum_of_not_isBinary (x : BinaryPartition (N + 1) j → F) {l : CellIndex 2 N j}
    (h : ¬ IsBinary l.1) : binarySum N j x l = 0 := dite_eq_right h

/-- The coefficients of `binarySum` depend only on the letters of the word. -/
theorem binarySum_congr (x : BinaryPartition (N + 1) j → F) {l l' : CellIndex 2 N j}
    (h : (columnWord l.1).Perm (columnWord l'.1)) : binarySum N j x l = binarySum N j x l' := by
  by_cases hl : IsBinary l.1
  · have hl' : IsBinary l'.1 := fun k hk ↦ hl k (h.mem_iff.mpr hk)
    rw [binarySum_of_isBinary x hl, binarySum_of_isBinary x hl']
    exact congrArg x (Subtype.ext (Multiset.coe_eq_coe.mpr (h.map (Nat.log 2))))
  · have hl' : ¬ IsBinary l'.1 := fun h' ↦ hl fun k hk ↦ h' k (h.mem_iff.mp hk)
    rw [binarySum_of_not_isBinary x hl, binarySum_of_not_isBinary x hl']

theorem odd_card_iff (l : CellIndex 2 N j) (a : CellIndex 2 N (j + 1)) :
    Odd (rayPerms l.1 a.1).card ↔ OddMerge (columnWord l.1) (columnWord a.1) :=
  odd_card_rayPerms_iff (a.2.trans (congrArg (· + 1) l.2.symm))

/-- The sum of the arrangements of a multiset of powers of `2` is a cocycle. -/
theorem coboundary_binarySum (x : BinaryPartition (N + 1) j → F) :
    coboundary 2 N j (binarySum N j x) = 0 := by
  classical
  funext a
  rw [coboundary_apply, Pi.zero_apply, ← Finset.sum_filter_of_ne
    (p := fun l : CellIndex 2 N j ↦ Odd (rayPerms l.1 a.1).card) fun l _ hl ↦
      ZMod.natCast_ne_zero_iff_odd.mp (left_ne_zero_of_mul hl)]
  have hex (l : CellIndex 2 N j) (hl : l ∈ Finset.univ.filter fun l : CellIndex 2 N j ↦
      Odd (rayPerms l.1 a.1).card) : ∃ l' : CellIndex 2 N j,
      columnWord l'.1 = swapMerge (columnWord l.1) (columnWord a.1) := by
    have hp := pos_of_mem_columnWord l.1
    have h := ((odd_card_iff l a).mp (Finset.mem_filter.mp hl).2).swapMerge_perm hp
    obtain ⟨l', hl'⟩ := exists_columnWord_eq (N := N) (fun k hk ↦ hp k (h.mem_iff.mp hk))
      (h.sum_eq.trans (sum_columnWord l.1))
    refine ⟨⟨l', ?_⟩, hl'⟩
    have h₁ := codim_add_length l'
    have h₂ := codim_add_length l.1
    rw [hl', h.length_eq] at h₁
    have := l.2
    omega
  choose g hg using hex
  have hmem (l) (hl) : g l hl ∈ Finset.univ.filter fun l : CellIndex 2 N j ↦
      Odd (rayPerms l.1 a.1).card := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (odd_card_iff _ a).mpr ?_⟩
    rw [hg]
    exact ((odd_card_iff l a).mp (Finset.mem_filter.mp hl).2).oddMerge_swapMerge
      (pos_of_mem_columnWord _)
  refine Finset.sum_involution g (fun l hl ↦ ?_) (fun l hl _ he ↦ ?_) hmem fun l hl ↦ ?_
  · have h := (odd_card_iff l a).mp (Finset.mem_filter.mp hl).2
    rw [ZMod.natCast_eq_one_iff_odd.mpr (Finset.mem_filter.mp hl).2,
      ZMod.natCast_eq_one_iff_odd.mpr (Finset.mem_filter.mp (hmem l hl)).2, one_mul, one_mul,
      binarySum_congr x (l := g l hl) (l' := l) (by
        rw [hg]
        exact h.swapMerge_perm (pos_of_mem_columnWord _))]
    exact CharTwo.add_self_eq_zero _
  · refine ((odd_card_iff l a).mp (Finset.mem_filter.mp hl).2).swapMerge_ne
      (pos_of_mem_columnWord _) ?_
    rw [← hg l hl, he]
  · refine Subtype.ext (columnWord_injective ?_)
    rw [hg, hg]
    exact ((odd_card_iff l a).mp (Finset.mem_filter.mp hl).2).swapMerge_swapMerge
      (pos_of_mem_columnWord _)

/-- A coboundary has the coefficient zero at each word of powers of `2`. -/
theorem coboundary_eq_zero_of_isBinary (x : CellIndex 2 N j → F) {a : CellIndex 2 N (j + 1)}
    (ha : IsBinary a.1) : coboundary 2 N j x a = 0 := by
  rw [coboundary_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp fun ho ↦ ?_), zero_mul]
  obtain ⟨k, hk, h⟩ := ((odd_card_iff l a).mp ho).exists_ne_two_pow (pos_of_mem_columnWord _)
  exact h (ha k hk)

/-- A combination of the cocycles that vanishes at all words of powers of `2` is trivial. -/
theorem eq_zero_of_binarySum {x : BinaryPartition (N + 1) j → F}
    (h : ∀ l : CellIndex 2 N j, IsBinary l.1 → binarySum N j x l = 0) : x = 0 := by
  funext s
  obtain ⟨l, hl, rfl⟩ := exists_exponents_eq s
  exact (binarySum_of_isBinary x hl).symm.trans (h l hl)

theorem binarySum_injective (N j : ℕ) : Function.Injective (binarySum N j) :=
  (injective_iff_map_eq_zero _).mpr fun x hx ↦ eq_zero_of_binarySum fun l _ ↦ by rw [hx]; rfl

theorem range_binarySum_le (N j : ℕ) :
    LinearMap.range (binarySum N j) ≤ LinearMap.ker (coboundary 2 N j) := by
  rintro _ ⟨x, rfl⟩
  exact coboundary_binarySum x

theorem finrank_range_binarySum (N j : ℕ) :
    finrank F (LinearMap.range (binarySum N j)) = Nat.card (BinaryPartition (N + 1) j) := by
  have := Fintype.ofFinite (BinaryPartition (N + 1) j)
  rw [LinearMap.finrank_range_of_inj (binarySum_injective N j), finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- The cocycles are linearly independent modulo the coboundaries. -/
theorem disjoint_range_binarySum (N j : ℕ) : Disjoint (LinearMap.range (binarySum N (j + 1)))
    (LinearMap.range (coboundary 2 N j)) := by
  refine Submodule.disjoint_def.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hx : x = 0 := eq_zero_of_binarySum fun l hl ↦ by
    rw [← hy]
    exact coboundary_eq_zero_of_isBinary y hl
  rw [hx, map_zero]

/-! ### The theorem of Fuks -/

/-- The lower bound for `n = N + 1`. -/
theorem card_binaryPartition_le (N i : ℕ) : Nat.card (BinaryPartition (N + 1) i) ≤
    finrank F (H (UnorderedEuclidean 2 (N + 1)) i) := by
  rw [← finrank_range_binarySum]
  cases i with
  | zero =>
    obtain ⟨e⟩ := nonempty_linearEquiv_cohomology_zero 2 N
    rw [e.finrank_eq]
    exact Submodule.finrank_mono (range_binarySum_le N 0)
  | succ i =>
    have h₁ := finrank_unordered_add_range 2 N i
    have h₂ := Submodule.finrank_mono
      (sup_le (range_binarySum_le N (i + 1)) (range_coboundary_le_ker 2 N i))
    have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (binarySum N (i + 1)))
      (LinearMap.range (coboundary 2 N i))
    rw [(disjoint_range_binarySum N i).eq_bot, finrank_bot] at h₃
    omega

/-- **The mod-2 Betti numbers of `F(ℝ², n)/𝔖_n`** (theorem of D. B. Fuks, *Cohomologies of the
group COS mod 2*, 1970; Theorem 1.3 (1) of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück
and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*, arXiv:2004.12350). The
dimension of `Hⁱ(F(ℝ², n)/𝔖_n; 𝔽₂)` is the number of multisets of powers of `2` with sum `n` and
with `n - i` elements. A multiset of powers of `2` is given by the multiset of the exponents. -/
theorem finrank_plane (n i : ℕ) : finrank F (H (UnorderedEuclidean 2 n) i) =
    Nat.card {s : Multiset ℕ // (s.map (2 ^ ·)).sum = n ∧ s.card + i = n} := by
  refine le_antisymm (finrank_plane_le n i) ?_
  cases n with
  | zero =>
    rw [(finrank_of_contractibleSpace i).2]
    split_ifs with hi
    · have : Subsingleton (BinaryPartition 0 i) := ⟨fun s t ↦ Subtype.ext (by
        rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right s.2.2),
          Multiset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right t.2.2)])⟩
      exact Finite.card_le_one_iff_subsingleton.mpr this
    · have : IsEmpty (BinaryPartition 0 i) := ⟨fun s ↦ hi (Nat.eq_zero_of_add_eq_zero_left s.2.2)⟩
      exact (Nat.card_of_isEmpty (α := BinaryPartition 0 i)).le
  | succ N => exact card_binaryPartition_le N i

/-- **The group of degree `n - 1`** (Theorem 1.3 (2) of arXiv:2004.12350, a theorem of
D. B. Fuks). For `n ≥ 1` the group `Hⁿ⁻¹(F(ℝ², n)/𝔖_n; 𝔽₂)` is not zero if and only if `n` is a
power of `2`. -/
theorem nontrivial_plane_iff {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (H (UnorderedEuclidean 2 n) (n - 1)) ↔ ∃ e, n = 2 ^ e := by
  rw [← finrank_pos_iff (R := F), finrank_plane]
  change 0 < Nat.card (BinaryPartition n (n - 1)) ↔ _
  rw [Finite.card_pos_iff]
  constructor
  · rintro ⟨s, hs, hc⟩
    obtain ⟨e, rfl⟩ := Multiset.card_eq_one.mp (by omega : s.card = 1)
    exact ⟨e, by simpa using hs.symm⟩
  · rintro ⟨e, he⟩
    exact ⟨{e}, by simpa using he.symm, by rw [Multiset.card_singleton]; omega⟩

end TopComb.ConfigurationCells
