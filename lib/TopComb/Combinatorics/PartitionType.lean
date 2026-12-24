module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TopComb.Combinatorics.PairingPartition

/-!
# The type of a set partition

The type of a partition of a finite set `V` is the number partition of `|V|` whose parts are the
sizes of the blocks. This file describes the orbits of partitions, and of families of partitions,
under the permutations of `V`.

* `TopComb.partitionType`: the type of a partition.
* `TopComb.partitionType_eq_iff`: two partitions are mapped to each other by a permutation if and
  only if they have the same type; `TopComb.partitionType_surjective`: every number partition is the
  type of a partition.
* `TopComb.exists_perm_iff_exists_blockEquiv`: a permutation maps a chain `c₀ ≤ c₁ ≤ …` of
  partitions to a chain `d₀ ≤ d₁ ≤ …` if and only if there are bijections of the blocks of `cᵢ` and
  of `dᵢ` that preserve the sizes of the blocks and the inclusions between blocks.
* `TopComb.isMaxPairing_iff_partitionType`: a partition `σ` that refines `t` is a maximal pairing if
  and only if its type is `(2ˢ, 1ⁿ⁻²ˢ)`, where `s` is the sum of the numbers `⌊λᵢ / 2⌋` for the
  parts `λᵢ` of the type of `t`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: pp. 197–199.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb

variable {V : Type*}

/-! ### Sizes of blocks -/

/-- The number of elements of a block of a partition. -/
def blockSize (r : Setoid V) (q : Quotient r) : ℕ := Nat.card {x : V // Quotient.mk r x = q}

theorem blockSize_pos [Finite V] (r : Setoid V) (q : Quotient r) : 0 < blockSize r q := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  have : Nonempty {y : V // Quotient.mk r y = Quotient.mk r x} := ⟨⟨x, rfl⟩⟩
  exact Nat.card_pos

/-- A bijection of the blocks of two partitions that preserves the sizes of the blocks is induced by
a permutation of the points. -/
theorem exists_perm_of_blockEquiv [Finite V] {r s : Setoid V} (e : Quotient r ≃ Quotient s)
    (he : ∀ q, blockSize s (e q) = blockSize r q) :
    ∃ g : Equiv.Perm V, ∀ x, Quotient.mk s (g x) = e (Quotient.mk r x) := by
  have h : ∀ q : Quotient s, Nonempty ({x // e (Quotient.mk r x) = q} ≃
      {x // Quotient.mk s x = q}) := fun q => by
    refine Finite.card_eq.1 ?_
    obtain ⟨q, rfl⟩ := e.surjective q
    simp only [e.injective.eq_iff]
    exact (he q).symm
  exact ⟨Equiv.ofFiberEquiv fun q => (h q).some, fun x => Equiv.ofFiberEquiv_map _ x⟩

theorem blockSize_setoidCongr (g : Equiv.Perm V) (r : Setoid V) (x : V) :
    blockSize (setoidCongr g r) (Quotient.mk _ (g x)) = blockSize r (Quotient.mk r x) := by
  refine (Nat.card_congr (g.subtypeEquiv fun y => ?_)).symm
  rw [Quotient.eq, Quotient.eq, setoidCongr_apply_apply]

/-- The map from the blocks of a partition to the blocks of a coarser one that contain them. -/
abbrev setoidBlockMap {r s : Setoid V} (h : r ≤ s) : Quotient r → Quotient s := Setoid.map_of_le h

/-- **Orbits of chains of partitions.** Let `c` and `d` be monotone families of partitions of a
finite set, indexed by a poset with a smallest element. A permutation of the points maps `c i` to
`d i` for all `i` if and only if there are bijections of the blocks of `c i` and the blocks of
`d i`, for all `i`, that preserve the sizes of the blocks and the inclusions between blocks. -/
theorem exists_perm_iff_exists_blockEquiv [Finite V] {ι : Type*} [PartialOrder ι] [OrderBot ι]
    {c d : ι → Setoid V} (hc : Monotone c) (hd : Monotone d) :
    (∃ g : Equiv.Perm V, ∀ i, setoidCongr g (c i) = d i) ↔
      ∃ e : ∀ i, Quotient (c i) ≃ Quotient (d i),
        (∀ i q, blockSize (d i) (e i q) = blockSize (c i) q) ∧
        ∀ i j (h : i ≤ j) q, e j (setoidBlockMap (hc h) q) = setoidBlockMap (hd h) (e i q) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain rfl : (fun i => setoidCongr g (c i)) = d := funext hg
    refine ⟨fun i => Quotient.congr g fun x y => setoidCongr_apply_apply.symm, fun i q => ?_,
      fun i j h q => ?_⟩
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact blockSize_setoidCongr g (c i) x
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rfl
  · rintro ⟨e, he, hcomm⟩
    obtain ⟨g, hg⟩ := exists_perm_of_blockEquiv (e ⊥) (he ⊥)
    refine ⟨g, fun i => Setoid.ext fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := g.surjective x
    obtain ⟨y, rfl⟩ := g.surjective y
    have key : ∀ z, Quotient.mk (d i) (g z) = e i (Quotient.mk (c i) z) := fun z => by
      have := hcomm ⊥ i bot_le (Quotient.mk _ z)
      rw [← hg] at this
      exact this.symm
    rw [setoidCongr_apply_apply]
    refine Quotient.eq.symm.trans (Iff.trans ?_ Quotient.eq)
    rw [key, key, (e i).injective.eq_iff]

/-! ### The type of a partition -/

/-- The set of blocks of a partition of a finite set is finite. -/
@[instance_reducible]
def blockFintype [Finite V] (r : Setoid V) : Fintype (Quotient r) := Fintype.ofFinite _

/-- **The type of a partition** of a finite set `V`: the number partition of `|V|` whose parts are
the sizes of the blocks. -/
def partitionType [Finite V] (r : Setoid V) : Nat.Partition (Nat.card V) where
  parts := letI := blockFintype r; Finset.univ.val.map (blockSize r)
  parts_pos := by
    intro i hi
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hi
    exact blockSize_pos r q
  parts_sum := by
    let := blockFintype r
    change ∑ q, blockSize r q = _
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)), Nat.card_sigma]
    rfl

theorem partitionType_parts [Finite V] (r : Setoid V) :
    letI := blockFintype r
    (partitionType r).parts = Finset.univ.val.map (blockSize r) := rfl

/-- Two families of numbers with the same multiset of values agree up to a bijection of the indices.
-/
theorem exists_equiv_of_map_univ_eq {α β γ : Type*} [Fintype α] [Fintype β] {f : α → γ}
    {g : β → γ} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  have key : ∀ c, Nonempty ({a // f a = c} ≃ {b // g b = c}) := fun c => by
    refine Fintype.card_eq.1 ?_
    have h := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finset.card, Finset.filter, eq_comm] using h
  exact ⟨Equiv.ofFiberEquiv fun c => (key c).some, fun a => Equiv.ofFiberEquiv_map _ a⟩

/-- **The orbits of partitions are the number partitions**: a permutation maps `r` to `s` if and
only if `r` and `s` have the same type. -/
theorem partitionType_eq_iff [Finite V] {r s : Setoid V} :
    partitionType r = partitionType s ↔ ∃ g : Equiv.Perm V, setoidCongr g r = s := by
  let := blockFintype r
  let := blockFintype s
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_equiv_of_map_univ_eq (congrArg Nat.Partition.parts h)
    obtain ⟨g, hg⟩ := exists_perm_of_blockEquiv e he
    refine ⟨g, Setoid.ext fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := g.surjective x
    obtain ⟨y, rfl⟩ := g.surjective y
    refine setoidCongr_apply_apply.trans (Quotient.eq.symm.trans (Iff.trans ?_ Quotient.eq))
    rw [hg, hg, e.injective.eq_iff]
  · rintro ⟨g, rfl⟩
    refine Nat.Partition.ext ?_
    rw [partitionType_parts, partitionType_parts]
    let e : Quotient r ≃ Quotient (setoidCongr g r) :=
      Quotient.congr g fun x y => setoidCongr_apply_apply.symm
    have he : blockSize (setoidCongr g r) ∘ e = blockSize r := funext fun q => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact blockSize_setoidCongr g r x
    rw [← he, ← Multiset.map_map]
    refine congrArg _ ?_
    exact (Finset.map_val _ _).symm.trans (congrArg Finset.val (Finset.map_univ_equiv e))

/-- Every number partition of `|V|` is the type of a partition of `V`. -/
theorem partitionType_surjective [Finite V] :
    Function.Surjective (partitionType : Setoid V → Nat.Partition (Nat.card V)) := by
  intro p
  let L := p.parts.toList
  have hL : L.sum = Nat.card V := by
    rw [Multiset.sum_toList, p.parts_sum]
  obtain ⟨e⟩ : Nonempty (V ≃ Σ i : Fin L.length, Fin (L.get i)) := by
    refine Finite.card_eq.1 ?_
    rw [Nat.card_sigma, ← hL, ← Fin.sum_univ_getElem]
    exact Finset.sum_congr rfl fun i _ => (Nat.card_fin _).symm
  let f : V → Fin L.length := fun x => (e x).1
  have hf : Function.Surjective f := fun i => by
    have hi : 0 < L.get i := p.parts_pos (Multiset.mem_toList.1 (List.get_mem L i))
    exact ⟨e.symm ⟨i, ⟨0, hi⟩⟩, by simp [f]⟩
  let r : Setoid V := Setoid.ker f
  let E : Quotient r ≃ Fin L.length := Setoid.quotientKerEquivOfSurjective f hf
  have hE : ∀ x, E (Quotient.mk r x) = f x := fun x => rfl
  have hsize : L.get ∘ E = blockSize r := funext fun q => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have h₁ : {y // Quotient.mk r y = Quotient.mk r x} ≃
        {y : Σ i : Fin L.length, Fin (L.get i) // y.1 = f x} := e.subtypeEquiv fun y => by
      rw [Quotient.eq]
      exact Iff.rfl
    refine Eq.symm ((Nat.card_congr (h₁.trans (Equiv.sigmaSubtype (f x)))).trans ?_)
    exact Nat.card_fin _
  refine ⟨r, Nat.Partition.ext ?_⟩
  let := blockFintype r
  rw [partitionType_parts, ← hsize, ← Multiset.map_map]
  have h₂ : Finset.univ.val.map E = Finset.univ.val :=
    (Finset.map_val _ _).symm.trans (congrArg Finset.val (Finset.map_univ_equiv E))
  rw [h₂, Fin.univ_val_map, List.ofFn_get]
  exact Multiset.coe_toList _

/-! ### Pairings -/

/-- A partition is a pairing if and only if its blocks have at most two elements. -/
theorem isPairing_iff_blockSize_le [Finite V] {r : Setoid V} :
    IsPairing r ↔ ∀ q, blockSize r q ≤ 2 := by
  have key : ∀ x, blockSize r (Quotient.mk r x) = {y | r x y}.ncard := fun x =>
    Nat.card_congr (Equiv.subtypeEquivRight fun y => Quotient.eq.trans ⟨r.symm', r.symm'⟩)
  constructor
  · intro h q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rw [key]
    by_contra! h₂
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := (two_lt_ncard_iff (toFinite _)).1 h₂
    rcases h u v w (r.trans' (r.symm' hu) hv) (r.trans' (r.symm' hu) hw) with e | e | e
    exacts [huv e, huw e, hvw e]
  · intro h x y z hxy hxz
    by_contra! hne
    have := (two_lt_ncard_iff (toFinite {y | r x y})).2
      ⟨x, y, z, r.refl' x, hxy, hxz, hne.1, hne.2.1, hne.2.2⟩
    have := h (Quotient.mk r x)
    rw [key] at this
    omega

/-- The number partition `(2ᵏ, 1ⁿ⁻²ᵏ)` of `n`. -/
def pairPartition (n k : ℕ) (h : 2 * k ≤ n) : Nat.Partition n where
  parts := Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.1 hi with hi | hi <;> rw [Multiset.eq_of_mem_replicate hi] <;> decide
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul]
    omega

theorem pairPartition_congr {n k l : ℕ} (e : k = l) (hk : 2 * k ≤ n) (hl : 2 * l ≤ n) :
    pairPartition n k hk = pairPartition n l hl := by subst e; rfl

theorem pairPartition_injective {n k l : ℕ} {hk : 2 * k ≤ n} {hl : 2 * l ≤ n}
    (h : pairPartition n k hk = pairPartition n l hl) : k = l := by
  have := congrArg (fun p => Multiset.count 2 p.parts) h
  simpa [pairPartition, Multiset.count_replicate] using this

/-- The number `s₂(λ) = ∑ ⌊λᵢ / 2⌋` for a number partition `λ`. -/
def pairNumber {n : ℕ} (p : Nat.Partition n) : ℕ := (p.parts.map (· / 2)).sum

theorem two_mul_pairNumber_le {n : ℕ} (p : Nat.Partition n) : 2 * pairNumber p ≤ n := by
  have key : ∀ m : Multiset ℕ, 2 * (m.map (· / 2)).sum ≤ m.sum := fun m => by
    induction m using Multiset.induction with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
      omega
  exact (key p.parts).trans_eq p.parts_sum

/-- The number partition `μ₂(λ) = (2ˢ, 1ⁿ⁻²ˢ)` with `s = s₂(λ)`, for a number partition `λ` of `n`.
-/
def pairRefinement {n : ℕ} (p : Nat.Partition n) : Nat.Partition n :=
  pairPartition n (pairNumber p) (two_mul_pairNumber_le p)

variable [Finite V] {r s t σ : Setoid V}

theorem numBlocks_eq_card_parts (r : Setoid V) : numBlocks r = (partitionType r).parts.card := by
  let := blockFintype r
  rw [partitionType_parts, Multiset.card_map, numBlocks, Nat.card_eq_fintype_card]
  rfl

/-- The parts of the type of a pairing. -/
theorem exists_partitionType_parts_eq (h : IsPairing σ) :
    ∃ b, (partitionType σ).parts = Multiset.replicate (partitionRank σ) 2 + Multiset.replicate b 1 ∧
      2 * partitionRank σ + b = Nat.card V := by
  have key : ∀ m : Multiset ℕ, (∀ i ∈ m, i = 1 ∨ i = 2) →
      ∃ a b, m = Multiset.replicate a 2 + Multiset.replicate b 1 := fun m => by
    induction m using Multiset.induction with
    | empty => exact fun _ => ⟨0, 0, rfl⟩
    | cons i m ih =>
      intro hm
      obtain ⟨a, b, rfl⟩ := ih fun j hj => hm j (Multiset.mem_cons_of_mem hj)
      rcases hm i (Multiset.mem_cons_self i _) with rfl | rfl
      · exact ⟨a, b + 1, by rw [Multiset.replicate_succ, Multiset.add_cons]⟩
      · exact ⟨a + 1, b, by rw [Multiset.replicate_succ, Multiset.cons_add]⟩
  let := blockFintype σ
  obtain ⟨a, b, hab⟩ := key (partitionType σ).parts fun i hi => by
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hi
    have h₁ := isPairing_iff_blockSize_le.1 h q
    have h₂ := blockSize_pos σ q
    omega
  have hsum := (partitionType σ).parts_sum
  have hcard := numBlocks_eq_card_parts σ
  have hrank := partitionRank_add_numBlocks σ
  rw [hab, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
    smul_eq_mul] at hsum
  rw [hab, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hcard
  obtain rfl : a = partitionRank σ := by omega
  exact ⟨b, hab, by omega⟩

/-- The rank of a pairing is the number of its pairs, which is at most `|V| / 2`. -/
theorem two_mul_partitionRank_le (h : IsPairing σ) : 2 * partitionRank σ ≤ Nat.card V := by
  obtain ⟨b, -, hb⟩ := exists_partitionType_parts_eq h
  omega

/-- A partition is a pairing if and only if its type is `(2ᵏ, 1ⁿ⁻²ᵏ)` for some `k`. Here `k` is the
rank of the partition. -/
theorem partitionType_eq_pairPartition (h : IsPairing σ) :
    partitionType σ = pairPartition _ (partitionRank σ) (two_mul_partitionRank_le h) := by
  obtain ⟨b, hb, hb'⟩ := exists_partitionType_parts_eq h
  refine Nat.Partition.ext (hb.trans ?_)
  obtain rfl : b = Nat.card V - 2 * partitionRank σ := by omega
  rfl

theorem isPairing_of_partitionType_eq {k : ℕ} {hk : 2 * k ≤ Nat.card V}
    (h : partitionType σ = pairPartition _ k hk) : IsPairing σ := by
  let := blockFintype σ
  refine isPairing_iff_blockSize_le.2 fun q => ?_
  have : blockSize σ q ∈ (partitionType σ).parts :=
    Multiset.mem_map.2 ⟨q, Finset.mem_univ q, rfl⟩
  rw [h] at this
  rcases Multiset.mem_add.1 this with hi | hi <;> rw [Multiset.eq_of_mem_replicate hi]
  decide

open Classical in
/-- The size of a block of a partition is the sum of the sizes of the blocks of a finer partition
that it contains. -/
theorem blockSize_eq_sum (h : σ ≤ t) (B : Quotient t) :
    let := blockFintype σ
    blockSize t B = ∑ q with setoidBlockMap h q = B, blockSize σ q := by
  have := Fintype.ofFinite V
  intro
  have key : ∀ (r : Setoid V) (q : Quotient r),
      blockSize r q = (Finset.univ.filter fun x => Quotient.mk r x = q).card := fun r q => by
    rw [blockSize, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [key, Finset.card_eq_sum_card_fiberwise (f := Quotient.mk σ)
    (t := Finset.univ.filter fun q => setoidBlockMap h q = B)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [key, Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun x _ => and_iff_right_of_imp ?_)
    rintro rfl
    exact (Finset.mem_filter.1 hq).2
  · intro x hx
    exact Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2⟩)

open Classical in
/-- The rank of a partition `σ` that refines `t`, as a sum over the blocks of `t`. -/
theorem partitionRank_add_sum_eq (h : σ ≤ t) :
    let := blockFintype σ
    let := blockFintype t
    partitionRank σ + ∑ B : Quotient t, (Finset.univ.filter fun q => setoidBlockMap h q = B).card =
      ∑ B : Quotient t, blockSize t B := by
  intro _ _
  have h₁ : ∑ B, blockSize t B = Nat.card V := (partitionType t).parts_sum
  have h₂ : numBlocks σ = ∑ B, (Finset.univ.filter fun q => setoidBlockMap h q = B).card := by
    rw [numBlocks, Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [h₁, ← h₂, partitionRank_add_numBlocks]

theorem pairNumber_partitionType (t : Setoid V) :
    let := blockFintype t
    pairNumber (partitionType t) = ∑ B : Quotient t, blockSize t B / 2 := by
  intro
  rw [pairNumber, partitionType_parts, Multiset.map_map]
  rfl

/-- A pairing that refines `t` has at most `s₂(λ)` pairs, where `λ` is the type of `t`. -/
theorem partitionRank_le_pairNumber (h : IsPairing σ) (hσ : σ ≤ t) :
    partitionRank σ ≤ pairNumber (partitionType t) := by
  classical
  let := blockFintype σ
  let := blockFintype t
  have h₁ := partitionRank_add_sum_eq hσ
  dsimp only at h₁
  have h₂ : ∑ B : Quotient t, blockSize t B ≤ ∑ B : Quotient t, blockSize t B / 2 +
      ∑ B : Quotient t, (Finset.univ.filter fun q => setoidBlockMap hσ q = B).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun B _ => ?_
    have := Finset.sum_le_card_nsmul (Finset.univ.filter fun q => setoidBlockMap hσ q = B)
      (blockSize σ) 2 fun q _ => isPairing_iff_blockSize_le.1 h q
    rw [← blockSize_eq_sum, smul_eq_mul] at this
    omega
  rw [pairNumber_partitionType]
  omega

/-- A maximal pairing that refines `t` has `s₂(λ)` pairs, where `λ` is the type of `t`. -/
theorem IsMaxPairing.partitionRank_eq (h : IsMaxPairing t σ) :
    partitionRank σ = pairNumber (partitionType t) := by
  classical
  refine (partitionRank_le_pairNumber h.isPairing h.le).antisymm ?_
  let := blockFintype σ
  let := blockFintype t
  have h₁ := partitionRank_add_sum_eq h.le
  dsimp only at h₁
  -- A block of size one contains a point that is in no pair.
  have hsingle : ∀ x, blockSize σ (Quotient.mk σ x) = 1 → ∀ z, σ x z → z = x := by
    intro x hx z hz
    have := (Nat.card_eq_one_iff_unique.1 hx).1
    exact congrArg Subtype.val (this.elim (⟨z, Quotient.sound (σ.symm' hz)⟩ :
      {y // Quotient.mk σ y = Quotient.mk σ x}) ⟨x, rfl⟩)
  have h₂ : ∑ B : Quotient t, blockSize t B / 2 +
      ∑ B : Quotient t, (Finset.univ.filter fun q => setoidBlockMap h.le q = B).card ≤
        ∑ B : Quotient t, blockSize t B := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun B _ => ?_
    have hle : 2 * (Finset.univ.filter fun q => setoidBlockMap h.le q = B).card ≤
        blockSize t B + 1 := by
      rw [blockSize_eq_sum h.le B]
      change 2 * _ ≤ Finset.sum _ (blockSize σ) + 1
      by_cases he : ∃ q₀, setoidBlockMap h.le q₀ = B ∧ blockSize σ q₀ = 1
      · obtain ⟨q₀, hq₀, hs⟩ := he
        have hm : q₀ ∈ Finset.univ.filter fun q => setoidBlockMap h.le q = B :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hq₀⟩
        have := Finset.card_nsmul_le_sum
          ((Finset.univ.filter fun q => setoidBlockMap h.le q = B).erase q₀)
          (blockSize σ) 2 fun q hq => by
            obtain ⟨hne, hq'⟩ := Finset.mem_erase.1 hq
            have hpos := blockSize_pos σ q
            by_contra! hlt
            refine hne ?_
            obtain ⟨x, rfl⟩ := Quotient.exists_rep q
            obtain ⟨y, rfl⟩ := Quotient.exists_rep q₀
            have hxy : t x y := Quotient.exact ((Finset.mem_filter.1 hq').2.trans hq₀.symm)
            exact congrArg _ (h.rel_of_forall_eq hxy (hsingle x (by omega)) (hsingle y hs))
        rw [Finset.card_erase_of_mem hm, smul_eq_mul] at this
        have hsum : blockSize σ q₀ + Finset.sum _ (blockSize σ) = Finset.sum _ (blockSize σ) :=
          Finset.add_sum_erase _ (blockSize σ) hm
        omega
      · have := Finset.card_nsmul_le_sum (Finset.univ.filter fun q => setoidBlockMap h.le q = B)
          (blockSize σ) 2 fun q hq => by
            have hpos := blockSize_pos σ q
            by_contra! hlt
            exact he ⟨q, (Finset.mem_filter.1 hq).2, by omega⟩
        rw [smul_eq_mul] at this
        omega
    omega
  rw [pairNumber_partitionType]
  omega

/-- **The type of the maximal pairings** that refine a partition `t` of type `λ` is `μ₂(λ)`, and the
partitions of this type that refine `t` are maximal pairings. -/
theorem isMaxPairing_iff_partitionType :
    IsMaxPairing t σ ↔ σ ≤ t ∧ partitionType σ = pairRefinement (partitionType t) := by
  constructor
  · intro h
    exact ⟨h.le, (partitionType_eq_pairPartition h.isPairing).trans
      (pairPartition_congr h.partitionRank_eq _ _)⟩
  · rintro ⟨hle, h⟩
    have hp := isPairing_of_partitionType_eq h
    obtain ⟨τ, hτ, hmax⟩ := hp.exists_isMaxPairing hle
    have h₁ := pairPartition_injective ((partitionType_eq_pairPartition hp).symm.trans h)
    have h₂ := hmax.partitionRank_eq
    rcases hτ.eq_or_lt with rfl | hlt
    · exact hmax
    · have := partitionRank_strictMono hlt
      omega

end TopComb
