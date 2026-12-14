module

public import FairSplittings.Defs
public import TopComb.Kneser.AFL
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Almost fair splittings and Kneser hypergraphs

The reduction from the chromatic number of path-stable Kneser hypergraphs to almost fair
splittings in Section 7 of arXiv:1809.03268. The coloring argument first gives exact quotas
for part sizes congruent to `q - 1` modulo `q`, followed by a restriction from an elongated path.
-/

@[expose] public section

noncomputable section

open Finset TopComb
open scoped BigOperators

namespace FairSplittings

/-- Conjecture 7.1 of arXiv:1809.03268. -/
def AMUnbalancedConjecture (q : ℕ) : Prop :=
  ∀ n m (c : Fin n → Fin m), (∀ j, q - 1 ≤ (part c j).card) →
    ∃ S : Fin q → Finset (Fin n), (∀ i, IsPathStable q (S i)) ∧
      IsAlmostFairSplitting c S

/-- Conjecture 6.1 of arXiv:1809.03268. -/
def AMConjecture (q : ℕ) : Prop :=
  ∀ n m (c : Fin n → Fin m), (∀ j, q - 1 ≤ (part c j).card) →
    ∃ S : Fin q → Finset (Fin n), (∀ i, IsPathStable q (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsBalanced S

/-- The path-stable Kneser chromatic formula in the hypothesis of Theorem 7.2. -/
def PathStableChromaticFormula (q : ℕ) : Prop :=
  ∀ k n, 1 ≤ k → q * k ≤ n →
    familyChromatic q {σ | σ ∈ kSets n k ∧ IsPathStable q σ} =
      (n - q * (k - 1) + q - 2) / (q - 1)

private theorem exists_quota_tuple {V : Type*} [Fintype V] [DecidableEq V]
    {q m : ℕ} (hq : 0 < q) (c : V → Fin m) (a : Fin m → ℕ)
    (F : Set (Finset V))
    (hpart : ∀ j, (part c j).card < q * (a j + 1))
    (hχ : ¬ FamilyColorable q (m + 1) F) :
    ∃ S : Fin q → Finset V, (∀ i, S i ∈ F) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      ∀ i j, (S i ∩ part c j).card ≤ a j := by
  classical
  by_contra h
  apply hχ
  apply (familyColorable_iff_cover hq).mpr
  let C : Fin (m + 1) → Set (Finset V) :=
    Fin.cases {σ | σ ∈ F ∧ ∀ j, (σ ∩ part c j).card ≤ a j}
      (fun j => {σ | σ ∈ F ∧ a j + 1 ≤ (σ ∩ part c j).card})
  refine ⟨C, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro S hS hd
      exact h ⟨S, fun i => (hS i).1, hd, fun i => (hS i).2⟩
    · intro S hS hd
      have hsum : q * (a j + 1) ≤ ∑ i, (S i ∩ part c j).card := by
        calc q * (a j + 1) = ∑ _i : Fin q, (a j + 1) := by simp
             _ ≤ ∑ i, (S i ∩ part c j).card := sum_le_sum fun i _ => (hS i).2
      have hupper : ∑ i, (S i ∩ part c j).card ≤ (part c j).card := by
        rw [← card_inter_biUnion S hd]
        exact card_le_card inter_subset_left
      exact (not_le_of_gt (hpart j)) (hsum.trans hupper)
  · intro σ hσ
    by_cases hb : ∃ j, a j + 1 ≤ (σ ∩ part c j).card
    · obtain ⟨j, hj⟩ := hb
      exact Set.mem_iUnion.mpr ⟨j.succ, hσ, hj⟩
    · exact Set.mem_iUnion.mpr ⟨0, hσ, fun j => by
        have := not_exists.mp hb j
        omega⟩

/-- Equal residue classes of part sizes give exact quotas by the coloring in Theorem 7.2. -/
theorem exact_splitting_of_chromatic {q n m : ℕ} (hq : 2 ≤ q)
    (hχ : PathStableChromaticFormula q) (c : Fin n → Fin m) (a : Fin m → ℕ)
    (hpart : ∀ j, (part c j).card = q * (a j + 1) - 1) :
    ∃ S : Fin q → Finset (Fin n), (∀ i, IsPathStable q (S i)) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      ∀ i j, (S i ∩ part c j).card = a j := by
  classical
  set k := ∑ j, a j with hkdef
  by_cases hk : k = 0
  · have ha : ∀ j, a j = 0 := by
      intro j
      have := single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ j)
      rw [← hkdef, hk] at this
      omega
    refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
    · simp [IsPathStable]
    · simp
    · simp [ha]
  have hk1 : 1 ≤ k := by omega
  have hn : n = q * k + m * (q - 1) := by
    have hparts (j : Fin m) : (part c j).card = q * a j + (q - 1) := by
      rw [hpart]
      have : 1 ≤ q := by omega
      have hq' := Nat.sub_add_cancel this
      have hprod : q * (a j + 1) = q * a j + q := by ring
      omega
    have hsum := sum_card_part c
    simp only [Fintype.card_fin, hparts, sum_add_distrib, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    exact hsum.symm
  have hqk : q * k ≤ n := by omega
  have hkrel : q * k = q * (k - 1) + q := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hnum : n - q * (k - 1) = m * (q - 1) + q := by omega
  have hceil : (n - q * (k - 1) + q - 2) / (q - 1) = m + 2 := by
    rw [hnum]
    have hqrel : q - 1 + 1 = q := by omega
    have he : m * (q - 1) + q + q - 2 = (m + 2) * (q - 1) := by
      rw [Nat.add_mul]
      omega
    rw [he, Nat.mul_div_cancel _ (by omega)]
  have hnc : ¬ FamilyColorable q (m + 1)
      {σ | σ ∈ kSets n k ∧ IsPathStable q σ} := by
    intro hc
    have hle := familyChromatic_le hc
    rw [hχ k n hk1 hqk, hceil] at hle
    omega
  obtain ⟨S, hS, hd, hquota⟩ := exists_quota_tuple (by omega) c a
    {σ | σ ∈ kSets n k ∧ IsPathStable q σ} (fun j => by
      rw [hpart]
      have : 0 < q * (a j + 1) := Nat.mul_pos (by omega) (by omega)
      omega) hnc
  refine ⟨S, fun i => (hS i).2, hd, ?_⟩
  intro i j
  apply (sum_eq_sum_iff_of_le (fun j _ => hquota i j)).mp
      (show ∑ j, (S i ∩ part c j).card = ∑ j, a j from ?_) j (mem_univ j)
  rw [sum_card_inter_part]
  exact (hS i).1

/-! ### Consecutive blocks appended to a path -/

/-- The coloring on a path after appending one block for each part. -/
def paddedColor {n m : ℕ} (c : Fin n → Fin m) (t : Fin m → ℕ) :
    Fin (n + ∑ j, t j) → Fin m :=
  fun v => Sum.elim c (fun w => (finSigmaFinEquiv.symm w).1) (finSumFinEquiv.symm v)

/-- The positions of the block appended for label `j`. -/
def paddingEmb (n : ℕ) {m : ℕ} (t : Fin m → ℕ) (j : Fin m) :
    Fin (t j) ↪ Fin (n + ∑ j, t j) :=
  ((Function.Embedding.sigmaMk j).trans finSigmaFinEquiv.toEmbedding).trans
    (Fin.natAddEmb n)

/-- The block appended for label `j`. -/
def paddingBlock (n : ℕ) {m : ℕ} (t : Fin m → ℕ) (j : Fin m) :
    Finset (Fin (n + ∑ j, t j)) := univ.map (paddingEmb n t j)

/-- Restriction of a set to the original path. -/
def restrictInitial {n M : ℕ} (S : Finset (Fin (n + M))) : Finset (Fin n) :=
  univ.filter fun v => Fin.castAdd M v ∈ S

@[simp] theorem mem_restrictInitial {n M : ℕ} {S : Finset (Fin (n + M))} {v : Fin n} :
    v ∈ restrictInitial S ↔ Fin.castAdd M v ∈ S := by simp [restrictInitial]

@[simp] theorem paddedColor_castAdd {n m : ℕ} (c : Fin n → Fin m)
    (t : Fin m → ℕ) (v : Fin n) : paddedColor c t (Fin.castAdd (∑ j, t j) v) = c v := by
  simp [paddedColor]

@[simp] theorem paddedColor_paddingEmb {n m : ℕ} (c : Fin n → Fin m)
    (t : Fin m → ℕ) (j : Fin m) (v : Fin (t j)) :
    paddedColor c t (paddingEmb n t j v) = j := by
  simp [paddedColor, paddingEmb]

@[simp] theorem card_paddingBlock (n : ℕ) {m : ℕ} (t : Fin m → ℕ) (j : Fin m) :
    (paddingBlock n t j).card = t j := by simp [paddingBlock]

theorem paddingEmb_val (n : ℕ) {m : ℕ} (t : Fin m → ℕ) (j : Fin m) (v : Fin (t j)) :
    (paddingEmb n t j v).val = n + (∑ i : Fin j.val, t (Fin.castLE j.isLt.le i)) + v.val := by
  simp [paddingEmb, finSigmaFinEquiv_apply, Nat.add_assoc]

private theorem castAdd_ne_paddingEmb {n m : ℕ} (t : Fin m → ℕ) (j : Fin m)
    (x : Fin n) (y : Fin (t j)) :
    Fin.castAdd (∑ j, t j) x ≠ paddingEmb n t j y := by
  intro h
  have hv := congrArg Fin.val h
  rw [paddingEmb_val] at hv
  have hx := x.isLt
  simp only [Fin.val_castAdd] at hv
  omega

theorem initial_part_disjoint_padding {n m : ℕ} (c : Fin n → Fin m)
    (t : Fin m → ℕ) (j : Fin m) :
    Disjoint ((part c j).map (Fin.castAddEmb (∑ j, t j))) (paddingBlock n t j) := by
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
  obtain ⟨y, hy, he⟩ := mem_map.mp hw
  exact castAdd_ne_paddingEmb t j x y he.symm

theorem part_paddedColor {n m : ℕ} (c : Fin n → Fin m) (t : Fin m → ℕ) (j : Fin m) :
    part (paddedColor c t) j =
      (part c j).map (Fin.castAddEmb (∑ j, t j)) ∪ paddingBlock n t j := by
  ext v
  obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective v
  cases w with
  | inl x =>
    simp only [finSumFinEquiv_apply_left, mem_part, paddedColor_castAdd, mem_union,
      mem_map, Fin.castAddEmb_apply, Fin.castAdd_inj, exists_eq_right]
    constructor
    · exact Or.inl
    · rintro (hx | hx)
      · exact hx
      · obtain ⟨y, -, hy⟩ := mem_map.mp hx
        exact False.elim (castAdd_ne_paddingEmb t j x y hy.symm)
  | inr w =>
    obtain ⟨⟨i, y⟩, rfl⟩ := finSigmaFinEquiv.surjective w
    change paddingEmb n t i y ∈ part (paddedColor c t) j ↔ _
    rw [mem_part, paddedColor_paddingEmb]
    constructor
    · rintro rfl
      exact mem_union_right _ (mem_map.mpr ⟨y, mem_univ _, rfl⟩)
    · intro hv
      rcases mem_union.mp hv with hv | hv
      · obtain ⟨x, -, hx⟩ := mem_map.mp hv
        exact False.elim (castAdd_ne_paddingEmb t i x y hx)
      · obtain ⟨z, -, hz⟩ := mem_map.mp hv
        have he := congrArg (paddedColor c t) hz
        change paddedColor c t (paddingEmb n t j z) =
          paddedColor c t (paddingEmb n t i y) at he
        simpa only [paddedColor_paddingEmb] using he.symm

theorem card_part_paddedColor {n m : ℕ} (c : Fin n → Fin m)
    (t : Fin m → ℕ) (j : Fin m) :
    (part (paddedColor c t) j).card = (part c j).card + t j := by
  rw [part_paddedColor, card_union_of_disjoint (initial_part_disjoint_padding c t j)]
  simp

theorem card_restrictInitial_inter {n m : ℕ} (c : Fin n → Fin m) (t : Fin m → ℕ)
    (S : Finset (Fin (n + ∑ j, t j))) (j : Fin m) :
    (restrictInitial S ∩ part c j).card + (S ∩ paddingBlock n t j).card =
      (S ∩ part (paddedColor c t) j).card := by
  have he : (restrictInitial S ∩ part c j).map (Fin.castAddEmb (∑ j, t j)) =
      S ∩ (part c j).map (Fin.castAddEmb (∑ j, t j)) := by
    ext v
    simp only [mem_map, mem_inter, mem_restrictInitial, Fin.castAddEmb_apply]
    constructor
    · rintro ⟨x, ⟨hx, hj⟩, rfl⟩
      exact ⟨hx, x, hj, rfl⟩
    · rintro ⟨hv, x, hj, rfl⟩
      exact ⟨x, ⟨hv, hj⟩, rfl⟩
  rw [part_paddedColor, inter_union_distrib_left,
    card_union_of_disjoint ((initial_part_disjoint_padding c t j).mono inter_subset_right
      inter_subset_right), ← he, card_map]

theorem pathStable_restrictInitial {n M q : ℕ} {S : Finset (Fin (n + M))}
    (hS : IsPathStable q S) : IsPathStable q (restrictInitial S) := by
  intro x hx y hy hxy
  exact hS _ (mem_restrictInitial.mp hx) _ (mem_restrictInitial.mp hy)
    (fun he => hxy (Fin.castAdd_injective _ _ he))

theorem disjoint_restrictInitial {n M : ℕ} {S T : Finset (Fin (n + M))}
    (hST : Disjoint S T) : Disjoint (restrictInitial S) (restrictInitial T) := by
  apply disjoint_left.mpr
  intro v hv hw
  exact disjoint_left.mp hST (mem_restrictInitial.mp hv) (mem_restrictInitial.mp hw)

theorem card_inter_paddingBlock_le_one {n m q : ℕ} (t : Fin m → ℕ) (j : Fin m)
    (ht : t j ≤ q) {S : Finset (Fin (n + ∑ j, t j))} (hS : IsPathStable q S) :
    (S ∩ paddingBlock n t j).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  obtain ⟨u, -, rfl⟩ := mem_map.mp (mem_inter.mp hx).2
  obtain ⟨v, -, rfl⟩ := mem_map.mp (mem_inter.mp hy).2
  have hs := hS _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 hxy
  rw [paddingEmb_val, paddingEmb_val, Nat.dist_add_add_left] at hs
  have hu := u.isLt
  have hv := v.isLt
  simp only [Nat.dist] at hs
  omega

theorem uncovered_restrictInitial_le {n m q : ℕ} (c : Fin n → Fin m)
    (t : Fin m → ℕ) (S : Fin q → Finset (Fin (n + ∑ j, t j))) (j : Fin m) :
    (part c j \ univ.biUnion (fun i => restrictInitial (S i))).card ≤
      (part (paddedColor c t) j \ univ.biUnion S).card := by
  rw [← card_map (Fin.castAddEmb (∑ j, t j))]
  apply card_le_card
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
  refine mem_sdiff.mpr ⟨?_, ?_⟩
  · simpa using (mem_sdiff.mp hx).1
  · intro hu
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hu
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i, mem_univ _, mem_restrictInitial.mpr hi⟩)

/-- The padding needed to make each part size congruent to `q - 1` modulo `q`. -/
def paddingSizes {n m : ℕ} (q : ℕ) (c : Fin n → Fin m) (j : Fin m) : ℕ :=
  q - 1 - (part c j).card % q

theorem padding_sizes_identity {n m q : ℕ} (hq : 1 ≤ q)
    (c : Fin n → Fin m) (j : Fin m) :
    (part c j).card + paddingSizes q c j = q * ((part c j).card / q + 1) - 1 := by
  have hdiv := Nat.div_add_mod (part c j).card q
  have hmod := Nat.mod_lt (part c j).card (by omega : 0 < q)
  dsimp [paddingSizes]
  have hmul : q * ((part c j).card / q + 1) = q * ((part c j).card / q) + q := by ring
  omega

private theorem quota_after_padding {b q a e u v : ℕ} (hq : 1 ≤ q)
    (ha : a = b / q) (he : e = q - 1 - b % q) (hsum : u + v = a)
    (hv : v ≤ 1) (hv0 : e = 0 → v = 0) : (b + 1) / q - 1 ≤ u := by
  have hdiv := Nat.div_add_mod b q
  have hdiva : q * a + b % q = b := by simpa only [ha] using hdiv
  have hmod := Nat.mod_lt b (by omega : 0 < q)
  by_cases hzero : e = 0
  · have hv' := hv0 hzero
    have heq : b % q + 1 = q := by omega
    have hbeq : b + 1 = q * (a + 1) := by nlinarith
    rw [hbeq, Nat.mul_div_right _ (by omega)]
    omega
  · have hlt : b % q + 1 < q := by omega
    have hbeq : b + 1 = q * a + (b % q + 1) := by omega
    rw [hbeq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt]
    omega

/-- Restricting an exact splitting of the elongated path gives the quotas in Theorem 7.2. -/
theorem almostFair_restrict_padding {n m q : ℕ} (hq : 1 ≤ q) (c : Fin n → Fin m)
    (S : Fin q → Finset (Fin (n + ∑ j, paddingSizes q c j)))
    (hstable : ∀ i, IsPathStable q (S i))
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hcount : ∀ i j, (S i ∩ part (paddedColor c (paddingSizes q c)) j).card =
      (part c j).card / q) :
    IsAlmostFairSplitting c (fun i => restrictInitial (S i)) := by
  have hpart : ∀ j, (part (paddedColor c (paddingSizes q c)) j).card =
      q * ((part c j).card / q + 1) - 1 := by
    intro j
    rw [card_part_paddedColor]
    exact padding_sizes_identity hq c j
  have hfair := (almostFair_balanced_of_exact hq (paddedColor c (paddingSizes q c))
    (fun j => (part c j).card / q) S hpart hd hcount).1
  refine ⟨fun i j hij => disjoint_restrictInitial (hd i j hij), ?_, ?_⟩
  · intro i j
    have hsum := card_restrictInitial_inter c (paddingSizes q c) (S i) j
    rw [hcount] at hsum
    apply quota_after_padding hq rfl rfl hsum
    · apply card_inter_paddingBlock_le_one _ _ _ (hstable i)
      dsimp [paddingSizes]
      omega
    · intro he
      have hblock : paddingBlock n (paddingSizes q c) j = ∅ := by
        apply card_eq_zero.mp
        exact (card_paddingBlock n (paddingSizes q c) j).trans he
      simp [hblock]
  · intro j
    exact (uncovered_restrictInitial_le c (paddingSizes q c) S j).trans (hfair.covers j)

/-- Theorem 7.2 of arXiv:1809.03268: the path-stable chromatic formula implies Conjecture 7.1. -/
theorem theorem_7_2 {q : ℕ} (hq : 2 ≤ q) (hχ : PathStableChromaticFormula q) :
    AMUnbalancedConjecture q := by
  intro n m c _
  obtain ⟨S, hs, hd, hc⟩ := exact_splitting_of_chromatic hq hχ
    (paddedColor c (paddingSizes q c)) (fun j => (part c j).card / q) (fun j => by
      rw [card_part_paddedColor]
      exact padding_sizes_identity (by omega) c j)
  exact ⟨fun i => restrictInitial (S i), fun i => pathStable_restrictInitial (hs i),
    almostFair_restrict_padding (by omega) c S hs hd hc⟩

end FairSplittings
