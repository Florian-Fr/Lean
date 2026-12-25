module

public import TopComb.ConfigurationCells.TreePairs

@[expose] public section

/-!
# The critical trees

The construction `TreePairing.word` is iterated, starting with the trees of level zero, which form
one critical tree. This gives critical trees and pairs of trees of every level `d` (`treePairing`).

* `Gen d`: the critical trees of level `d` with one part. There is one of them for `d = 0`, and
  those of level `d + 1` are the words of `2 ^ j` equal letters `z : Gen d`;
* the critical trees of level `d + 1` are given by the nonempty multisets in `Gen d`;
* `Gen.indices`: the element `⟨z, j⟩` of `Gen (d + 1)` is described by the sequence of indices
  `1, …, 1, i₁ + 1, …, i_s + 1` with `j` entries `1`, where `i₁, …, i_s` belongs to `z`. This is a
  bijection between `Gen d` and the weakly increasing sequences with entries in `1, …, d`
  (`Gen.equiv`);
* `lowerDegree`: the number `i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s`;
* `length_labels_critical`, `dim_critical`: the numbers of the labels and of the groups of a
  critical tree.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open CellTree

/-! ### Sequences of indices -/

/-- The degree `i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s` of a sequence of indices. -/
def lowerDegree : List ℕ → ℕ
  | [] => 0
  | i :: I => i + 2 * lowerDegree I

theorem lowerDegree_map_succ (I : List ℕ) :
    lowerDegree (I.map (· + 1)) + 1 = lowerDegree I + 2 ^ I.length := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [List.map_cons, lowerDegree, List.length_cons, pow_succ]
    omega

theorem lowerDegree_replicate_append (j : ℕ) (I : List ℕ) :
    lowerDegree (List.replicate j 1 ++ I) + 1 = 2 ^ j * (lowerDegree I + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, lowerDegree, pow_succ, mul_comm (2 ^ j) 2, mul_assoc,
      ← ih]
    omega

/-- The weakly increasing sequences of numbers between `1` and `d`. -/
abbrev IndexSequence (d : ℕ) : Type := {I : List ℕ // I.Pairwise (· ≤ ·) ∧ ∀ i ∈ I, 1 ≤ i ∧ i ≤ d}

/-! ### The critical trees with one part -/

/-- The critical trees with one part. -/
abbrev Gen : ℕ → Type
  | 0 => Unit
  | d + 1 => Part (Gen d)

namespace Gen

/-- The number of labels of the tree is `2 ^ exponent`. -/
def exponent : {d : ℕ} → Gen d → ℕ
  | 0, _ => 0
  | _ + 1, z => exponent (Part.base z) + Part.exp z

/-- The number of labels is compared first. -/
instance instLinearOrder : (d : ℕ) → LinearOrder (Gen d)
  | 0 => inferInstanceAs (LinearOrder Unit)
  | d + 1 =>
    have := instLinearOrder d
    LinearOrder.lift' (fun z : Part (Gen d) ↦
        toLex (exponent (d := d + 1) z, toLex (z.base, z.exp)))
      fun z z' h ↦ by
        have h := Prod.ext_iff.mp (Prod.ext_iff.mp h).2
        exact Part.ext h.1 h.2

instance instLinearOrderPart (d : ℕ) : LinearOrder (Part (Gen d)) := instLinearOrder (d + 1)

theorem strictMono_mk {d : ℕ} (z : Gen d) : StrictMono (Part.mk z) := fun _ _ h ↦
  Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.add_lt_add_left (k := exponent z) h))

theorem exponent_mono {d : ℕ} : Monotone (exponent (d := d)) := by
  cases d with
  | zero => exact fun _ _ _ ↦ le_rfl
  | succ d => exact fun z z' h ↦ (Prod.Lex.toLex_le_toLex.mp h).elim le_of_lt fun h ↦ h.1.le

/-- The sequence of indices of a critical tree with one part. -/
def indices : {d : ℕ} → Gen d → List ℕ
  | 0, _ => []
  | _ + 1, z => List.replicate (Part.exp z) 1 ++ (indices (Part.base z)).map (· + 1)

theorem indices_mk {d : ℕ} (z : Gen d) (j : ℕ) : indices (d := d + 1) ⟨z, j⟩ =
    List.replicate j 1 ++ (indices z).map (· + 1) := rfl

theorem length_indices {d : ℕ} (z : Gen d) : (indices z).length = exponent z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨z, j⟩ := z
    rw [indices_mk, List.length_append, List.length_replicate, List.length_map, ih, add_comm]
    rfl

theorem mem_indices {d : ℕ} (z : Gen d) :
    (indices z).Pairwise (· ≤ ·) ∧ ∀ i ∈ indices z, 1 ≤ i ∧ i ≤ d := by
  induction d with
  | zero => exact ⟨.nil, fun i h ↦ absurd h List.not_mem_nil⟩
  | succ d ih =>
    obtain ⟨z, j⟩ := z
    obtain ⟨h₁, h₂⟩ := ih z
    have h₃ (i) (hi : i ∈ (indices z).map (· + 1)) : 1 ≤ i ∧ i ≤ d + 1 := by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
      have := h₂ k hk
      omega
    refine ⟨List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),
      h₁.map _ fun _ _ h ↦ Nat.succ_le_succ h, fun i hi k hk ↦ ?_⟩, fun i hi ↦ ?_⟩
    · rw [List.eq_of_mem_replicate hi]
      exact (h₃ k hk).1
    · rcases List.mem_append.mp hi with hi | hi
      · rw [List.eq_of_mem_replicate hi]
        omega
      · exact h₃ i hi

theorem indices_injective (d : ℕ) : Function.Injective (indices (d := d)) := by
  induction d with
  | zero => exact fun _ _ _ ↦ rfl
  | succ d ih =>
    rintro ⟨z, j⟩ ⟨z', j'⟩ h
    have hc (z : Gen d) (j : ℕ) : (indices (d := d + 1) ⟨z, j⟩).count 1 = j := by
      rw [indices_mk, List.count_append, List.count_replicate_self, List.count_eq_zero.mpr,
        add_zero]
      intro h
      obtain ⟨k, hk, hk'⟩ := List.mem_map.mp h
      have := ((mem_indices z).2 k hk).1
      omega
    obtain rfl : j = j' := by rw [← hc z j, h, hc]
    rw [indices_mk, indices_mk] at h
    have h := List.map_injective_iff.mpr (Nat.succ_injective) (List.append_cancel_left h)
    rw [ih h]

theorem exists_indices_eq {d : ℕ} {I : List ℕ} (h : I.Pairwise (· ≤ ·))
    (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ d) : ∃ z : Gen d, indices z = I := by
  induction d generalizing I with
  | zero =>
    refine ⟨(), (List.eq_nil_iff_forall_not_mem.mpr fun i hi ↦ ?_).symm⟩
    have := hI i hi
    omega
  | succ d ih =>
    induction I with
    | nil =>
      obtain ⟨z, hz⟩ := ih (I := []) .nil (by simp)
      exact ⟨⟨z, 0⟩, by rw [indices_mk, hz]; rfl⟩
    | cons i I ih' =>
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
      obtain ⟨hi, hI'⟩ := List.forall_mem_cons.mp hI
      by_cases h₃ : i = 1
      · obtain ⟨⟨z, j⟩, hz⟩ := ih' h₂ hI'
        refine ⟨⟨z, j + 1⟩, ?_⟩
        rw [indices_mk] at hz ⊢
        rw [List.replicate_succ, List.cons_append, hz, h₃]
      · have h₄ : ∀ k ∈ i :: I, 2 ≤ k := List.forall_mem_cons.mpr ⟨by omega, fun k hk ↦ by
          have := h₁ k hk
          omega⟩
        obtain ⟨z, hz⟩ := ih (I := (i :: I).map (· - 1))
          (h.map _ fun _ _ h ↦ Nat.sub_le_sub_right h 1) fun k hk ↦ by
            obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
            have := h₄ k' hk'
            have := hI k' hk'
            omega
        refine ⟨⟨z, 0⟩, ?_⟩
        rw [indices_mk, hz, List.replicate_zero, List.nil_append, List.map_map]
        refine (List.map_congr_left fun k hk ↦ ?_).trans (List.map_id _)
        have := h₄ k hk
        simp only [Function.comp_apply, id_eq]
        omega

/-- The critical trees with one part correspond to the sequences of indices. -/
def equiv (d : ℕ) : Gen d ≃ IndexSequence d :=
  Equiv.ofBijective (fun z ↦ ⟨indices z, mem_indices z⟩)
    ⟨fun _ _ h ↦ indices_injective d (Subtype.ext_iff.mp h), fun I ↦ by
      obtain ⟨z, hz⟩ := exists_indices_eq I.2.1 I.2.2
      exact ⟨z, Subtype.ext hz⟩⟩

end Gen

/-! ### The pairs of trees -/

/-- The critical trees. -/
abbrev Critical : ℕ → Type
  | 0 => Unit
  | d + 1 => {s : Multiset (Gen d) // s ≠ 0}

/-- The critical trees as letters. -/
def criticalLetters : (d : ℕ) → LetterSystem (Critical d) (Gen d)
  | 0 =>
    { div := fun _ _ _ ↦ False
      el := id
      low := id
      low_el := fun _ ↦ rfl
      not_div_el := fun _ _ _ h ↦ h
      eq_el_or_exists_div := fun _ ↦ .inl rfl
      exists_div := fun _ _ h ↦ absurd h (lt_irrefl ())
      low_le := fun _ _ _ h ↦ h.elim
      right_unique := fun _ _ _ _ h ↦ h.elim
      whole_unique := fun _ _ _ _ h ↦ h.elim }
  | _ + 1 => multisetLetters Gen.strictMono_mk

theorem not_mem_boundary {d : ℕ} (x : CellTree Unit d) : x ∉ boundary x := fun h ↦ by
  have := dim_of_mem_boundary h
  omega

theorem fst_ne_of_mem_splitting {d : ℕ} (x : CellTree Unit d) (p) (h : p ∈ splitting x) :
    p.1 ≠ x := fun he ↦ by
  have h₁ := dim_of_mem_splitting h
  have h₂ := dim_pos_of_mem_splitting h
  rw [he] at h₁
  omega

/-- **The critical trees and the pairs of trees of level `d`.** -/
def treePairing : (d : ℕ) → TreePairing (boundary (α := Unit) (d := d)) splitting IsFull
    (criticalLetters d)
  | 0 =>
    { ι := id
      Pair := fun _ _ ↦ False
      κ := Unit
      order := inferInstance
      key := id
      ι_injective := Function.injective_id
      full_ι := fun _ ↦ trivial
      not_incident_ι := fun _ _ h ↦ List.not_mem_nil h.mem
      exists_div := fun _ _ _ h ↦ absurd h.mem List.not_mem_nil
      divides := fun _ _ _ h ↦ False.elim h
      full_iff := fun _ _ h ↦ h.elim
      left_unique := fun _ _ _ h ↦ h.elim
      right_unique := fun _ _ _ h ↦ h.elim
      not_pair := fun _ _ _ h ↦ h.elim
      not_pair_ι := fun _ _ ↦ ⟨id, id⟩
      total := fun x _ ↦ .inl ⟨x, rfl⟩
      incident := fun _ _ h ↦ h.elim
      key_eq := fun _ _ h ↦ h.elim
      key_lt := fun _ _ _ _ _ h ↦ h.elim
      key_ι_lt := fun _ _ _ h ↦ h.elim }
  | d + 1 => (treePairing d).word not_mem_boundary fst_ne_of_mem_splitting
      (fun _ _ h ↦ isFull_of_mem_boundary h) Gen.strictMono_mk

/-- The critical tree that belongs to an element of `Gen d`. -/
def genTree {d : ℕ} (z : Gen d) : CellTree Unit d :=
  (treePairing d).ι ((criticalLetters d).el z)

theorem treePairing_ι {d : ℕ} (s : Critical (d + 1)) :
    (treePairing (d + 1)).ι s = (decreasingWord s.1).map genTree :=
  List.map_map

theorem sum_map_decreasingWord {Z : Type} [LinearOrder Z] (s : Multiset Z) (f : Z → ℕ) :
    ((decreasingWord s).map f).sum = (s.map f).sum := by
  conv_rhs => rw [← coe_decreasingWord s, Multiset.map_coe, Multiset.sum_coe]

theorem length_labels_ι {d : ℕ} (s : Critical (d + 1)) :
    (labels ((treePairing (d + 1)).ι s)).length =
      (s.1.map fun z ↦ (labels (genTree z)).length).sum := by
  rw [treePairing_ι, labels_word, List.length_flatMap, List.map_map]
  exact sum_map_decreasingWord _ _

theorem dim_ι {d : ℕ} (s : Critical (d + 1)) :
    dim ((treePairing (d + 1)).ι s) = (s.1.map fun z ↦ dim (genTree z) + 1).sum := by
  rw [treePairing_ι, dim_word, List.map_map]
  exact sum_map_decreasingWord _ _

theorem genTree_properties {d : ℕ} (z : Gen d) :
    (labels (genTree z)).length = 2 ^ (Gen.indices z).length ∧
      dim (genTree z) + 1 + lowerDegree (Gen.indices z) =
        2 ^ (Gen.indices z).length * (d + 1) := by
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    obtain ⟨z, j⟩ := z
    obtain ⟨h₁, h₂⟩ := ih z
    have hs : ((criticalLetters (d + 1)).el ⟨z, j⟩).1 = Multiset.replicate (2 ^ j) z := rfl
    have hl : (labels (genTree (d := d + 1) ⟨z, j⟩)).length =
        2 ^ j * 2 ^ (Gen.indices z).length := by
      rw [genTree, length_labels_ι, hs, Multiset.map_replicate, Multiset.sum_replicate, h₁,
        smul_eq_mul]
    have hd : dim (genTree (d := d + 1) ⟨z, j⟩) = 2 ^ j * (dim (genTree z) + 1) := by
      rw [genTree, dim_ι, hs, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
    have hn : (Gen.indices (d := d + 1) ⟨z, j⟩).length = j + (Gen.indices z).length := by
      simp [Gen.indices_mk]
    refine ⟨by rw [hl, hn, pow_add], ?_⟩
    have h₃ := lowerDegree_replicate_append j ((Gen.indices z).map (· + 1))
    rw [lowerDegree_map_succ, ← Gen.indices_mk] at h₃
    rw [hd, hn, add_assoc, add_comm 1, h₃, ← mul_add, ← add_assoc, h₂, pow_add]
    ring

/-- The number of labels of a critical tree. -/
theorem length_labels_critical {d : ℕ} (s : Critical (d + 1)) :
    (labels ((treePairing (d + 1)).ι s)).length =
      (s.1.map fun z ↦ 2 ^ (Gen.indices z).length).sum := by
  rw [length_labels_ι]
  exact congrArg _ (Multiset.map_congr rfl fun z _ ↦ (genTree_properties z).1)

/-- The number of groups of a critical tree. -/
theorem dim_critical {d : ℕ} (s : Critical (d + 1)) :
    dim ((treePairing (d + 1)).ι s) + (s.1.map fun z ↦ lowerDegree (Gen.indices z)).sum =
      (s.1.map fun z ↦ 2 ^ (Gen.indices z).length).sum * (d + 1) := by
  rw [dim_ι, ← Multiset.sum_map_add, ← Multiset.sum_map_mul_right]
  exact congrArg _ (Multiset.map_congr rfl fun z _ ↦ (genTree_properties z).2)

end TopComb.ConfigurationCells
