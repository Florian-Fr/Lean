module

public import TopComb.ConfigurationCells.ColumnIncidence
public import TopComb.ConfigurationCells.Pairing
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

@[expose] public section

/-!
# The mod-2 Betti numbers of the space of unordered configurations in the plane

The dimension of `Hⁱ(F(ℝ², n)/𝔖_n; 𝔽₂)` is at most the number of multisets of powers of `2` with sum
`n` and with `n - i` elements (`finite_plane`, `finrank_plane_le`). For `n ≥ 1` the cells whose word
of column sizes is not a weakly decreasing word of powers of `2` are removed in pairs
(`planePairing`). In `card_binaryPartitions` the multisets are counted as partitions of `n`.

These are the numbers in the theorem of D. B. Fuks, *Cohomologies of the group COS mod 2* (1970),
which is quoted as Theorem 1.3 (1) in arXiv:2004.12350 and states equality. This file contains the
upper bound.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology
open TopComb.Height (F R H)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)

variable {N : ℕ}

/-! ### The pairs of cells -/

/-- If the word of `a` is the second word of a pair, then the first word is the word of a cell. -/
theorem exists_wordPair_columnWord {a : Fin N → Fin 2} {w : List ℕ}
    (h : WordPair (N + 1) w (columnWord a)) : ∃ l : Fin N → Fin 2, columnWord l = w :=
  exists_columnWord_eq (h.pos (pos_of_mem_columnWord a)) (h.sum_eq.trans (sum_columnWord a))

open Classical in
/-- The cells whose words are the second words of pairs. -/
def planeUpper (N : ℕ) : Finset (Fin N → Fin 2) :=
  Finset.univ.filter fun a ↦ ∃ w, WordPair (N + 1) w (columnWord a)

open Classical in
/-- The cell whose word is the first word of the pair of the word of `a`. -/
def planePartner (a : Fin N → Fin 2) : Fin N → Fin 2 :=
  if h : ∃ l : Fin N → Fin 2, WordPair (N + 1) (columnWord l) (columnWord a) then h.choose else a

theorem mem_planeUpper {a : Fin N → Fin 2} :
    a ∈ planeUpper N ↔ ∃ w, WordPair (N + 1) w (columnWord a) := by simp [planeUpper]

theorem wordPair_planePartner {a : Fin N → Fin 2} (ha : a ∈ planeUpper N) :
    WordPair (N + 1) (columnWord (planePartner a)) (columnWord a) := by
  obtain ⟨w, hw⟩ := mem_planeUpper.mp ha
  obtain ⟨l, rfl⟩ := exists_wordPair_columnWord hw
  have h : ∃ l : Fin N → Fin 2, WordPair (N + 1) (columnWord l) (columnWord a) := ⟨l, hw⟩
  rw [planePartner, dite_eq_left h]
  exact h.choose_spec

theorem codim_add_length (l : Fin N → Fin 2) : codim l + (columnWord l).length = N + 1 :=
  sum_add_length_columnWord l

theorem codim_eq_planePartner {a : Fin N → Fin 2} (ha : a ∈ planeUpper N) :
    codim a = codim (planePartner a) + 1 := by
  have h₁ := (wordPair_planePartner ha).length_eq
  have h₂ := codim_add_length a
  have h₃ := codim_add_length (planePartner a)
  omega

/-- The pairs of cells in the plane, removed in the decreasing lexicographic order of the words
of the cells of smaller codimension. -/
def planePairing (N : ℕ) : CellPairing 2 N (List ℕ)ᵒᵈ where
  upper := planeUpper N
  partner := planePartner
  key a := OrderDual.toDual (columnWord (planePartner a))
  one_le_codim a ha := by
    have h₁ := (wordPair_planePartner ha).length_lt_sum (pos_of_mem_columnWord _)
    have h₂ := codim_add_length (planePartner a)
    rw [sum_columnWord] at h₁
    omega
  codim_eq _ ha := codim_eq_planePartner ha
  partner_notMem _ ha h :=
    (wordPair_planePartner h).not_wordPair (wordPair_planePartner ha)
  injOn_partner a ha b hb h := by
    have h₁ := wordPair_planePartner ha
    rw [h] at h₁
    exact columnWord_injective (h₁.right_unique (wordPair_planePartner hb))
  odd_card _ ha :=
    (odd_card_rayPerms_iff (codim_eq_planePartner ha)).mpr (wordPair_planePartner ha).oddMerge
  key_lt a ha b hb hab hc ho := by
    have hm := (odd_card_rayPerms_iff (hc.trans (codim_eq_planePartner ha))).mp ho
    have h₁ := wordPair_planePartner ha
    have h₂ := wordPair_planePartner hb
    refine OrderDual.toDual_lt_toDual.mpr (lt_of_le_of_ne (h₁.le_of_oddMerge hm h₂) fun he ↦ hab ?_)
    rw [he] at h₂
    exact columnWord_injective (h₁.right_unique h₂)

/-- The word of a cell that belongs to no pair is a weakly decreasing word of powers of `2`. -/
theorem isGood_of_mem_unmatched {l : Fin N → Fin 2} (hl : l ∈ (planePairing N).unmatched) :
    IsGood (N + 1) (columnWord l) := by
  obtain ⟨h₁, h₂⟩ := (planePairing N).mem_unmatched.mp hl
  have h := isGood_or_wordPair (pos_of_mem_columnWord l)
  rw [sum_columnWord] at h
  rcases h with h | ⟨u, h⟩ | h
  · exact h
  · obtain ⟨a, rfl⟩ := exists_columnWord_eq (N := N) (h.pos_right (pos_of_mem_columnWord l))
      (h.sum_eq.symm.trans (sum_columnWord l))
    have ha : a ∈ planeUpper N := mem_planeUpper.mpr ⟨_, h⟩
    exact absurd (columnWord_injective ((wordPair_planePartner ha).left_unique h)) (h₂ a ha)
  · exact absurd (mem_planeUpper.mpr h) h₁

/-! ### The bound -/

/-- The multisets of exponents of powers of `2` with sum `n` and with `n - i` elements. -/
abbrev BinaryPartition (n i : ℕ) : Type :=
  {s : Multiset ℕ // (s.map (2 ^ ·)).sum = n ∧ s.card + i = n}

/-- The partition of `n` given by a multiset of exponents. -/
def BinaryPartition.toPartition {n i : ℕ} (s : BinaryPartition n i) : n.Partition where
  parts := s.1.map (2 ^ ·)
  parts_pos h := by
    obtain ⟨e, -, rfl⟩ := Multiset.mem_map.mp h
    positivity
  parts_sum := s.2.1

theorem BinaryPartition.toPartition_injective {n i : ℕ} :
    Function.Injective (BinaryPartition.toPartition (n := n) (i := i)) := fun _ _ h ↦
  Subtype.ext (Multiset.map_injective (Nat.pow_right_injective le_rfl)
    (congrArg Nat.Partition.parts h))

instance (n i : ℕ) : Finite (BinaryPartition n i) :=
  Finite.of_injective _ BinaryPartition.toPartition_injective

/-- The number of multisets of powers of `2` with sum `n` and `n - i` elements is the number of
partitions of `n` into `n - i` powers of `2`. -/
theorem card_binaryPartitions (n i : ℕ) : Nat.card (BinaryPartition n i) =
    ((Finset.univ : Finset n.Partition).filter fun p ↦
      (∀ k ∈ p.parts, 2 ^ Nat.log 2 k = k) ∧ p.parts.card + i = n).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun s ↦ ⟨s.toPartition, ?_⟩) ⟨fun s t h ↦ ?_, ?_⟩)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk ↦ ?_, ?_⟩
    · obtain ⟨e, -, rfl⟩ := Multiset.mem_map.mp hk
      rw [Nat.log_pow Nat.one_lt_two]
    · exact (congrArg (· + i) (Multiset.card_map _ _)).trans s.2.2
  · exact BinaryPartition.toPartition_injective (congrArg Subtype.val h)
  · rintro ⟨p, hp⟩
    obtain ⟨-, hp, hi⟩ := Finset.mem_filter.mp hp
    have h : (p.parts.map (Nat.log 2)).map (2 ^ ·) = p.parts := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl hp).trans (Multiset.map_id _)
    exact ⟨⟨p.parts.map (Nat.log 2), h.symm ▸ p.parts_sum, by rwa [Multiset.card_map]⟩,
      Subtype.ext (Nat.Partition.ext h)⟩

/-- The space of configurations of no points is contractible. -/
instance (d : ℕ) : ContractibleSpace (UnorderedEuclidean d 0) := by
  have : Unique (Conf d 0) :=
    { default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
      uniq := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
  have : Unique (UnorderedEuclidean d 0) := Quotient.instUniqueQuotient _
  infer_instance

/-- The groups `Hⁱ(F(ℝ², n)/𝔖_n; 𝔽₂)` have finite dimension. -/
instance finite_plane (n i : ℕ) : Module.Finite F (H (UnorderedEuclidean 2 n) i) := by
  cases n with
  | zero => exact (finrank_of_contractibleSpace i).1
  | succ N => exact finite_unordered 2 N i

/-- **Upper bounds for the mod-2 Betti numbers of `F(ℝ², n)/𝔖_n`.** The dimension of
`Hⁱ(F(ℝ², n)/𝔖_n; 𝔽₂)` is at most the number of multisets of powers of `2` with sum `n` and with
`n - i` elements. This is the upper bound in the theorem of D. B. Fuks (1970) that is quoted as
Theorem 1.3 (1) in arXiv:2004.12350. -/
theorem finrank_plane_le (n i : ℕ) : finrank F (H (UnorderedEuclidean 2 n) i) ≤
    Nat.card {s : Multiset ℕ // (s.map (2 ^ ·)).sum = n ∧ s.card + i = n} := by
  cases n with
  | zero =>
    rw [(finrank_of_contractibleSpace i).2]
    split_ifs with hi
    · subst hi
      have : Nonempty (BinaryPartition 0 0) := ⟨0, by simp⟩
      exact Nat.card_pos (α := BinaryPartition 0 0)
    · exact Nat.zero_le _
  | succ N =>
    refine ((planePairing N).finrank_unordered_le i).trans ?_
    rw [← Nat.card_eq_finsetCard]
    have hg (l : {l // l ∈ (planePairing N).unmatched.filter fun l ↦ codim l = i}) :
        IsGood (N + 1) (columnWord l.1) :=
      isGood_of_mem_unmatched (Finset.mem_filter.mp l.2).1
    refine Nat.card_le_card_of_injective (β := BinaryPartition (N + 1) i)
      (fun l ↦ ⟨((columnWord l.1).map (Nat.log 2) : Multiset ℕ), ?_, ?_⟩) fun l l' h ↦ ?_
    · rw [Multiset.map_coe, (hg l).map_log, Multiset.sum_coe, sum_columnWord]
    · have := codim_add_length l.1
      rw [(Finset.mem_filter.mp l.2).2] at this
      rw [Multiset.coe_card, List.length_map]
      omega
    · exact Subtype.ext (columnWord_injective ((hg l).eq_of_log_eq (hg l')
        (congrArg Subtype.val h)))

end TopComb.ConfigurationCells
