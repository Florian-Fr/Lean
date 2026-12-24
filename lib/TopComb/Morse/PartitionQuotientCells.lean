module

public import TopComb.Combinatorics.PartitionType
public import TopComb.Morse.PartitionQuotient

/-!
# The cells of the quotient of the partition lattice by the symmetric group

Let `V` be a finite set with `n ≥ 3` points. The cells of the quotient trisp
`TopComb.partitionQuotient V` are the orbits of the nonempty chains of partitions of `V` different
from `⊥` and `⊤`. This file compares the matching of `TopComb.Morse.PartitionQuotient` with number
partitions.

* `TopComb.isPairingPivot_iff_partitionType`: the pivots of a chain are the elements of type
  `μ₂(λ)`, where `λ` is the type of the smallest element of the chain that is not a pairing.
* `TopComb.pairingOrbits V`: the orbits of the chains that consist of pairings, the partitions of
  type `(2ᵏ, 1ⁿ⁻²ᵏ)`. They are the cells of a subcomplex, which is a simplex with the vertices
  `1, …, ⌊n / 2⌋` (`TopComb.pairingOrbitsOrderIso`).
* `TopComb.nonpairingMatching V`: the pairs of the matching outside this simplex; it is acyclic, and
  its critical cells are those of the simplex.
* `TopComb.pivotNumber`: the largest `k` such that a partition of type `(2ᵏ, 1ⁿ⁻²ᵏ)` belongs to the
  chain or can be added to it. This map is antitone and constant on the pairs of the matching.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: pp. 197–199.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory SSet TauCeti.SetLike TauCeti.AbstractSimplicialComplex Relation
open PreAbstractSimplicialComplex
open scoped Simplicial

namespace TopComb

universe u

/-! ### Some of the pairs of a matching -/

section Filter

variable {P : Type u} [PartialOrder P] (M : PosetMatching P) (S : Set P)

open Classical in
/-- The matching that consists of the pairs of `M` with the smaller element in `S`. -/
def PosetMatching.filterLower : PosetMatching P where
  lower := M.lower ∩ S
  up a := if a ∈ S then M.up a else a
  covBy_up a ha := by rw [ite_eq_left ha.2]; exact M.covBy_up ha.1
  up_notMem a ha h := by rw [ite_eq_left ha.2] at h; exact M.up_notMem ha.1 h.1
  injOn_up a ha b hb h := by
    dsimp only at h
    rw [ite_eq_left ha.2, ite_eq_left hb.2] at h
    exact M.injOn_up ha.1 hb.1 h
  up_of_notMem a ha := by
    by_cases h : a ∈ S
    · rw [ite_eq_left h]
      exact M.up_of_notMem fun h' => ha ⟨h', h⟩
    · rw [ite_eq_right h]

variable {M S}

theorem PosetMatching.mk_mem_pairs_filterLower {a b : P} :
    (a, b) ∈ (M.filterLower S).pairs ↔ (a, b) ∈ M.pairs ∧ a ∈ S := by
  classical
  constructor
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨h, (ite_eq_left h').symm.trans e⟩, h'⟩
  · rintro ⟨⟨h, e⟩, h'⟩
    exact ⟨⟨h, h'⟩, (ite_eq_left h').trans e⟩

theorem PosetMatching.IsAcyclic.filterLower (hM : M.IsAcyclic) :
    (M.filterLower S).IsAcyclic := by
  classical
  refine fun a ha => hM a (TransGen.mono ?_ _ _ ha)
  rintro x y ⟨hx, hy, hne, hlt⟩
  exact ⟨hx.1, hy.1, hne, hlt.trans_eq (ite_eq_left hy.2)⟩

/-- If the elements outside `S` contain all critical elements and form an invariant set, they are
the critical elements of the matching with the pairs in `S`. -/
theorem PosetMatching.critical_filterLower (hS : M.IsInvariant Sᶜ) (hcrit : M.critical ⊆ Sᶜ) :
    (M.filterLower S).critical = Sᶜ := by
  classical
  ext x
  rw [PosetMatching.mem_critical]
  constructor
  · rintro ⟨h₁, h₂⟩ hx
    rcases PosetMatching.mem_lower_or_upper_or_critical (M := M) x with h | ⟨a, ha, rfl⟩ | h
    · exact h₁ ⟨h, hx⟩
    · have haS : a ∈ S := by
        by_contra h
        exact (hS a ha).2 h hx
      exact h₂ ⟨a, ⟨ha, haS⟩, ite_eq_left haS⟩
    · exact hcrit h hx
  · intro hx
    refine ⟨fun h => hx h.2, ?_⟩
    rintro ⟨a, ha, rfl⟩
    rw [show (M.filterLower S).up a = M.up a from ite_eq_left ha.2] at hx
    exact (hS a ha.1).1 hx ha.2

end Filter

variable {V : Type u} [Finite V]

/-! ### Pivots and number partitions -/

theorem pairNumber_partitionType_top : pairNumber (partitionType (⊤ : Setoid V)) =
    Nat.card V / 2 := by
  let := blockFintype (⊤ : Setoid V)
  rw [pairNumber_partitionType]
  rcases isEmpty_or_nonempty V with h | ⟨⟨x⟩⟩
  · have : IsEmpty (Quotient (⊤ : Setoid V)) := ⟨fun q => h.false q.exists_rep.choose⟩
    simp
  · have : Subsingleton (Quotient (⊤ : Setoid V)) := Quotient.subsingleton_iff.2 rfl
    rw [Fintype.sum_subsingleton _ (Quotient.mk _ x)]
    refine congrArg (· / 2) (Nat.card_congr (Equiv.subtypeUnivEquiv fun y => ?_))
    exact Subsingleton.elim _ _

variable {c d : PartitionChain V} {r σ : ProperPartition V}

/-- **The pivots in terms of number partitions.** Let `σ` be a partition that is comparable to all
elements of the chain `c`, and let `λ` be the type of the smallest element of `c` that is not a
pairing, or `λ = (n)` if there is none. Then `σ` is a pivot of `c` if and only if its type is
`μ₂(λ)`. -/
theorem isPairingPivot_iff_partitionType (hσ : ∀ r ∈ c.1, r ≤ σ ∨ σ ≤ r) :
    IsPairingPivot c σ ↔
      partitionType σ.1 = pairRefinement (partitionType (pairingBound c)) := by
  refine isMaxPairing_iff_partitionType.trans (and_iff_right_of_imp fun h => ?_)
  rcases pairingBound_eq_top_or c with hb | ⟨r, hr, hrp, hb⟩
  · rw [hb]
    exact le_top
  · exact hb ▸ (hσ r hr).resolve_left fun hle =>
      hrp ((isPairing_of_partitionType_eq h).mono hle)

/-! ### The orbits of the chains of pairings -/

variable (V) in
/-- The orbits of the chains that consist of pairings. -/
def pairingOrbits : Set (PartitionChainOrbit V) :=
  {x | ∃ c : PartitionChain V, (∀ r ∈ c.1, IsPairing r.1) ∧ ChainOrbit.mk _ c = x}

open ChainOrbit

omit [Finite V] in
theorem mk_mem_pairingOrbits : ChainOrbit.mk _ c ∈ pairingOrbits V ↔ ∀ r ∈ c.1, IsPairing r.1 := by
  refine ⟨?_, fun h => ⟨c, h, rfl⟩⟩
  rintro ⟨d, hd, h⟩ r hr
  obtain ⟨g, rfl⟩ := mk_eq_mk_iff.1 h
  exact isPairing_setoidCongr_iff.1 (hd _ (mem_chainAct.1 hr))

omit [Finite V] in
theorem isLowerSet_pairingOrbits : IsLowerSet (pairingOrbits V) := by
  intro y x hxy hy
  obtain ⟨c, rfl⟩ := ChainOrbit.mk_surjective x
  obtain ⟨d, rfl⟩ := ChainOrbit.mk_surjective y
  rw [mk_mem_pairingOrbits] at hy ⊢
  obtain ⟨g, hg⟩ := hxy
  exact fun r hr => isPairing_setoidCongr_iff.1 (hy _ (hg (apply_mem_chainAct.2 hr)))

theorem isInvariant_pairingOrbits :
    (partitionOrbitMatching V).IsInvariant (pairingOrbits V) := by
  intro x hx
  obtain ⟨c, d, ⟨σ, hσ, -, hd⟩, rfl, h⟩ := mem_pairs_partitionOrbitMatching.1
    (PosetMatching.mk_mem_pairs.2 ⟨hx, rfl⟩)
  rw [h, mk_mem_pairingOrbits, mk_mem_pairingOrbits]
  refine ⟨fun H r hr => H r ((hd r).2 (.inr hr)), fun H r hr => ?_⟩
  rcases (hd r).1 hr with rfl | hr
  exacts [hσ.isPairing, H r hr]

theorem critical_subset_pairingOrbits (hV : 3 ≤ Nat.card V) :
    (partitionOrbitMatching V).critical ⊆ pairingOrbits V := by
  intro x hx
  obtain ⟨c, rfl⟩ := ChainOrbit.mk_surjective x
  obtain ⟨σ, hσ, hp⟩ := (mk_mem_critical_partitionOrbitMatching hV).1 hx
  rw [mk_mem_pairingOrbits, hσ]
  exact fun r hr => Finset.mem_singleton.1 hr ▸ hp.isPairing

variable (V) in
/-- **The matching outside the chains of pairings**: the pairs of `partitionOrbitMatching V` whose
chains contain an element that is not a pairing. -/
def nonpairingMatching : PosetMatching (PartitionChainOrbit V) :=
  (partitionOrbitMatching V).filterLower (pairingOrbits V)ᶜ

theorem isAcyclic_nonpairingMatching (hV : 3 ≤ Nat.card V) : (nonpairingMatching V).IsAcyclic :=
  (isAcyclic_partitionOrbitMatching hV).filterLower

/-- The critical elements of `nonpairingMatching V` are the orbits of the chains of pairings. -/
theorem critical_nonpairingMatching (hV : 3 ≤ Nat.card V) :
    (nonpairingMatching V).critical = pairingOrbits V := by
  have := PosetMatching.critical_filterLower (M := partitionOrbitMatching V)
    (S := (pairingOrbits V)ᶜ) (by rw [compl_compl]; exact isInvariant_pairingOrbits)
    (by rw [compl_compl]; exact critical_subset_pairingOrbits hV)
  rwa [compl_compl] at this

/-- The pairs of `nonpairingMatching V`: a chain `c` that contains an element that is not a pairing
is matched with `c ∪ {σ}`, where the type of `σ` is `μ₂(λ)` for the type `λ` of the smallest element
of `c` that is not a pairing. -/
theorem mk_mem_pairs_nonpairingMatching {x y : PartitionChainOrbit V} :
    (x, y) ∈ (nonpairingMatching V).pairs ↔ ∃ (c d : PartitionChain V) (σ t : ProperPartition V),
      x = ChainOrbit.mk _ c ∧ y = ChainOrbit.mk _ d ∧
      (t ∈ c.1 ∧ ¬ IsPairing t.1 ∧ ∀ s ∈ c.1, ¬ IsPairing s.1 → t ≤ s) ∧
      partitionType σ.1 = pairRefinement (partitionType t.1) ∧
      σ ∉ c.1 ∧ ∀ r, r ∈ d.1 ↔ r = σ ∨ r ∈ c.1 := by
  rw [nonpairingMatching, PosetMatching.mk_mem_pairs_filterLower, mem_pairs_partitionOrbitMatching]
  constructor
  · rintro ⟨⟨c, d, ⟨σ, hσ, hσc, hd⟩, rfl, rfl⟩, h⟩
    rw [mem_compl_iff, mk_mem_pairingOrbits] at h
    rcases pairingBound_eq_top_or c with hb | ⟨t, ht, htp, hb⟩
    · refine (h fun r hr => ?_).elim
      by_contra hr'
      exact r.2.2 (top_le_iff.1 (hb.symm.trans_le (pairingBound_le hr hr')))
    · refine ⟨c, d, σ, t, rfl, rfl, ⟨ht, htp, fun s hs hsp => ?_⟩, ?_, hσc, hd⟩
      · exact hb.trans_le (pairingBound_le hs hsp)
      · rw [hb]
        exact (isPairingPivot_iff_partitionType fun r hr =>
          d.total ((hd r).2 (.inr hr)) ((hd σ).2 (.inl rfl))).1 hσ
  · rintro ⟨c, d, σ, t, rfl, rfl, ⟨ht, htp, hmin⟩, hσ, hσc, hd⟩
    have hb : pairingBound c = t.1 := (pairingBound_le ht htp).antisymm (le_sInf (by
      rintro _ ⟨s, hs, rfl, hsp⟩
      exact hmin s hs hsp))
    refine ⟨⟨c, d, ⟨σ, ?_, hσc, hd⟩, rfl, rfl⟩, fun h => htp (mk_mem_pairingOrbits.1 h t ht)⟩
    refine (isPairingPivot_iff_partitionType fun r hr =>
      d.total ((hd r).2 (.inr hr)) ((hd σ).2 (.inl rfl))).2 ?_
    rw [hb, hσ]

/-! ### The simplex of the chains of pairings -/

open Classical in
/-- The set of the ranks of the elements of a chain, for an orbit of chains. The rank of a pairing
is the number of its pairs. -/
def orbitRanks : PartitionChainOrbit V → Finset ℕ :=
  Quotient.lift (fun c => c.1.image fun r => partitionRank r.1) (by
    rintro c _ ⟨g, rfl⟩
    ext k
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, apply_mem_chainAct.2 hr, by
        rw [coe_permPartitionAction, partitionRank, numBlocks_setoidCongr, partitionRank]⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r, rfl⟩ := (permPartitionAction V g).surjective r
      exact ⟨r, apply_mem_chainAct.1 hr, by
        rw [coe_permPartitionAction, partitionRank, partitionRank, numBlocks_setoidCongr]⟩)

omit [Finite V] in
theorem mem_orbitRanks_mk {k : ℕ} :
    k ∈ orbitRanks (ChainOrbit.mk _ c) ↔ ∃ r ∈ c.1, partitionRank r.1 = k := by
  classical
  exact Finset.mem_image

omit [Finite V] in
theorem orbitRanks_mono {x y : PartitionChainOrbit V} (h : x ≤ y) :
    orbitRanks x ⊆ orbitRanks y := by
  obtain ⟨c, rfl⟩ := ChainOrbit.mk_surjective x
  obtain ⟨d, rfl⟩ := ChainOrbit.mk_surjective y
  obtain ⟨g, hg⟩ := h
  rw [← mk_chainAct g]
  intro k hk
  obtain ⟨r, hr, rfl⟩ := mem_orbitRanks_mk.1 hk
  exact mem_orbitRanks_mk.2 ⟨r, hg hr, rfl⟩

/-- An orbit of chains of pairings is determined by the ranks. -/
theorem le_of_orbitRanks_subset {x y : PartitionChainOrbit V} (hx : x ∈ pairingOrbits V)
    (hy : y ∈ pairingOrbits V) (h : orbitRanks x ⊆ orbitRanks y) : x ≤ y := by
  classical
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  let s : Finset (Setoid V) := c.1.image Subtype.val
  let t : Finset (Setoid V) := (d.1.filter fun r => partitionRank r.1 ∈
    orbitRanks (ChainOrbit.mk _ c)).image Subtype.val
  have hs : ∀ r ∈ s, ∃ h, (⟨r, h⟩ : ProperPartition V) ∈ c.1 := by
    intro r hr
    obtain ⟨r, hr', rfl⟩ := Finset.mem_image.1 hr
    exact ⟨r.2, hr'⟩
  have ht : ∀ r ∈ t, ∃ h, (⟨r, h⟩ : ProperPartition V) ∈ d.1 ∧
      partitionRank r ∈ orbitRanks (ChainOrbit.mk _ c) := by
    intro r hr
    obtain ⟨r, hr', rfl⟩ := Finset.mem_image.1 hr
    exact ⟨r.2, Finset.mem_filter.1 hr'⟩
  obtain ⟨g, hg⟩ := exists_perm_of_image_partitionRank_eq (s := s) (t := t) (by
      intro a ha b hb _
      obtain ⟨_, ha⟩ := hs a ha
      obtain ⟨_, hb⟩ := hs b hb
      exact PartitionChain.total c ha hb) (by
      intro a ha b hb _
      obtain ⟨_, ha, -⟩ := ht a ha
      obtain ⟨_, hb, -⟩ := ht b hb
      exact PartitionChain.total d ha hb)
    (fun r hr => (hs r hr).elim fun _ h => hc _ h)
    (fun r hr => (ht r hr).elim fun _ h => hd _ h.1) (by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨r, hr, rfl⟩
        obtain ⟨hr', hr⟩ := hs r hr
        have hk := mem_orbitRanks_mk.2 ⟨_, hr, rfl⟩
        obtain ⟨r₁, hr₁, he⟩ := mem_orbitRanks_mk.1 (h hk)
        exact ⟨r₁.1, Finset.mem_image.2 ⟨r₁, Finset.mem_filter.2 ⟨hr₁, he ▸ hk⟩, rfl⟩, he⟩
      · rintro _ ⟨r, hr, rfl⟩
        obtain ⟨-, -, hk⟩ := ht r hr
        obtain ⟨r₁, hr₁, he⟩ := mem_orbitRanks_mk.1 hk
        exact ⟨r₁.1, Finset.mem_image.2 ⟨r₁, hr₁, rfl⟩, he⟩)
  refine ⟨g, fun r hr => ?_⟩
  obtain ⟨r, rfl⟩ := (permPartitionAction V g).surjective r
  have h₁ := (hg r.1).2 (Finset.mem_image.2 ⟨r, apply_mem_chainAct.1 hr, rfl⟩)
  exact (ht _ h₁).choose_spec.1

/-- The rank of a pairing different from `⊥` lies between `1` and `⌊n / 2⌋`. -/
theorem partitionRank_mem_Icc (h : IsPairing r.1) :
    partitionRank r.1 ∈ Finset.Icc 1 (Nat.card V / 2) := by
  have h₁ := two_mul_partitionRank_le h
  have h₂ := partitionRank_strictMono (bot_lt_iff_ne_bot.2 r.2.1)
  rw [partitionRank_bot] at h₂
  exact Finset.mem_Icc.2 ⟨h₂, by omega⟩

/-- Below a pairing with `m` pairs there are chains of pairings with all sets of ranks between `1`
and `m`. -/
theorem exists_chain_of_ranks (m : ℕ) : ∀ {σ : Setoid V}, IsPairing σ → partitionRank σ = m →
    ∀ s ⊆ Finset.Icc 1 m, ∃ c : Finset (Setoid V), IsChain (· ≤ ·) (c : Set (Setoid V)) ∧
      (∀ r ∈ c, r ≤ σ) ∧ ∀ k, k ∈ s ↔ ∃ r ∈ c, partitionRank r = k := by
  classical
  induction m with
  | zero =>
    intro σ _ _ s hs
    obtain rfl : s = ∅ := Finset.subset_empty.1 hs
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ m ih =>
    intro σ hσ hrank s hs
    have hbot : ⊥ < σ := bot_lt_iff_ne_bot.2 (by rintro rfl; simp at hrank)
    obtain ⟨τ, -, hτ⟩ := exists_le_covBy_of_lt hbot
    have hτrank := (covBy_iff_partitionRank.1 hτ).2
    obtain ⟨c, hc, hcτ, hck⟩ := ih (hσ.mono hτ.le) (by omega) (s.erase (m + 1)) (by
      intro k hk
      obtain ⟨hne, hk⟩ := Finset.mem_erase.1 hk
      have := Finset.mem_Icc.1 (hs hk)
      exact Finset.mem_Icc.2 ⟨this.1, by omega⟩)
    by_cases hm : m + 1 ∈ s
    · refine ⟨insert σ c, ?_, ?_, fun k => ?_⟩
      · rw [Finset.coe_insert]
        exact hc.insert fun r hr _ => .inr ((hcτ r hr).trans hτ.le)
      · intro r hr
        rcases Finset.mem_insert.1 hr with rfl | hr
        exacts [le_rfl, (hcτ r hr).trans hτ.le]
      · rw [Finset.exists_mem_insert, ← hck, hrank, Finset.mem_erase]
        by_cases hk : k = m + 1
        · subst hk
          simp [hm]
        · simp [hk, Ne.symm hk]
    · refine ⟨c, hc, fun r hr => (hcτ r hr).trans hτ.le, fun k => ?_⟩
      rw [← hck, Finset.mem_erase]
      refine (and_iff_right_of_imp ?_).symm
      rintro hk rfl
      exact hm hk

/-- **The subcomplex of the chains of pairings is a simplex.** For a set with `n ≥ 3` points, the
orbits of the nonempty chains of pairings correspond to the nonempty subsets of `{1, …, ⌊n / 2⌋}`:
an orbit corresponds to the set of the numbers `k` such that the chain contains a partition of type
`(2ᵏ, 1ⁿ⁻²ᵏ)`. -/
def pairingOrbitsOrderIso (hV : 3 ≤ Nat.card V) : pairingOrbits V ≃o
    {s : Finset ℕ // s.Nonempty ∧ s ⊆ Finset.Icc 1 (Nat.card V / 2)} :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun x : pairingOrbits V => ⟨orbitRanks x.1, by
      obtain ⟨_, c, hc, rfl⟩ := x
      refine ⟨?_, fun k hk => ?_⟩
      · obtain ⟨r, hr⟩ := PartitionChain.nonempty c
        exact ⟨_, mem_orbitRanks_mk.2 ⟨r, hr, rfl⟩⟩
      · obtain ⟨r, hr, rfl⟩ := mem_orbitRanks_mk.1 hk
        exact partitionRank_mem_Icc (hc r hr)⟩)
    fun x y => ⟨le_of_orbitRanks_subset x.2 y.2, orbitRanks_mono⟩) (by
    classical
    rintro ⟨s, hne, hs⟩
    obtain ⟨σ, -, hσ⟩ := (isPairing_bot (V := V)).exists_isMaxPairing (t := ⊤) bot_le
    obtain ⟨c, hc, hcσ, hck⟩ := exists_chain_of_ranks _ hσ.isPairing
      (hσ.partitionRank_eq.trans pairNumber_partitionType_top) s hs
    have hproper : ∀ r ∈ c, r ≠ ⊥ ∧ r ≠ ⊤ := by
      refine fun r hr => ⟨?_, (hσ.isPairing.mono (hcσ r hr)).ne_top hV⟩
      rintro rfl
      have := Finset.mem_Icc.1 (hs ((hck _).2 ⟨_, hr, rfl⟩))
      rw [partitionRank_bot] at this
      omega
    let c' : Finset (ProperPartition V) := c.subtype _
    have hc' : ∀ r : ProperPartition V, r ∈ c' ↔ r.1 ∈ c := fun r => Finset.mem_subtype
    have hface : c' ∈ orderComplex (ProperPartition V) := by
      refine mem_orderComplex_iff.2 ⟨?_, fun a ha b hb _ => hc.total ((hc' a).1 ha) ((hc' b).1 hb)⟩
      obtain ⟨k, hk⟩ := hne
      obtain ⟨r, hr, -⟩ := (hck k).1 hk
      exact ⟨⟨r, hproper r hr⟩, (hc' _).2 hr⟩
    refine ⟨⟨ChainOrbit.mk _ ⟨c', hface⟩, mk_mem_pairingOrbits.2 fun r hr =>
      hσ.isPairing.mono (hcσ _ ((hc' r).1 hr))⟩, Subtype.ext (Finset.ext fun k => ?_)⟩
    refine mem_orbitRanks_mk.trans (Iff.trans ?_ (hck k).symm)
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨r.1, (hc' r).1 hr, h⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨⟨r, hproper r hr⟩, (hc' _).2 hr, h⟩)

/-- The simplex with the vertices `1, …, ⌊n / 2⌋` that corresponds to an orbit of chains of pairings
consists of the ranks of the elements of the chains. -/
theorem coe_pairingOrbitsOrderIso (hV : 3 ≤ Nat.card V) (x : pairingOrbits V) :
    (pairingOrbitsOrderIso hV x).1 = orbitRanks x.1 := rfl

/-! ### The largest type of a pairing that can be added -/

/-- The number `s₂(λ)` for the type `λ` of the smallest element of a chain that is not a pairing,
with `λ = (n)` if there is none. -/
def pivotNumber : PartitionChainOrbit V → ℕ :=
  Quotient.lift (fun c => pairNumber (partitionType (pairingBound c))) (by
    rintro c _ ⟨g, rfl⟩
    refine congrArg pairNumber ?_
    rw [pairingBound_chainAct]
    exact partitionType_eq_iff.2 ⟨g, rfl⟩)

theorem pivotNumber_mk : pivotNumber (ChainOrbit.mk _ c) =
    pairNumber (partitionType (pairingBound c)) := rfl

/-- **The map `φ`**: the number `pivotNumber x` is the largest `k` such that a partition of type
`(2ᵏ, 1ⁿ⁻²ᵏ)` is an element of the chain or can be added to it. -/
theorem isGreatest_pivotNumber (hV : 3 ≤ Nat.card V) (c : PartitionChain V) :
    IsGreatest {k | ∃ σ : ProperPartition V, (∃ h, partitionType σ.1 = pairPartition _ k h) ∧
      ∀ r ∈ c.1, r ≤ σ ∨ σ ≤ r} (pivotNumber (ChainOrbit.mk _ c)) := by
  constructor
  · obtain ⟨σ, hσ, hcomp⟩ := exists_isPairingPivot hV c
    exact ⟨σ, ⟨two_mul_pairNumber_le _, (isPairingPivot_iff_partitionType hcomp).1 hσ⟩, hcomp⟩
  · rintro k ⟨σ, ⟨h, hσ⟩, hcomp⟩
    have hp := isPairing_of_partitionType_eq hσ
    have hk := pairPartition_injective ((partitionType_eq_pairPartition hp).symm.trans hσ)
    rw [← hk, pivotNumber_mk]
    refine partitionRank_le_pairNumber hp ?_
    rcases pairingBound_eq_top_or c with hb | ⟨r, hr, hrp, hb⟩
    · rw [hb]
      exact le_top
    · rw [← hb]
      exact (hcomp r hr).resolve_left fun hle => hrp (hp.mono hle)

/-- The map `φ` reverses the order. -/
theorem antitone_pivotNumber (hV : 3 ≤ Nat.card V) :
    Antitone (pivotNumber : PartitionChainOrbit V → ℕ) := by
  intro x y hxy
  obtain ⟨c, rfl⟩ := ChainOrbit.mk_surjective x
  obtain ⟨d, rfl⟩ := ChainOrbit.mk_surjective y
  obtain ⟨g, hg⟩ := hxy
  obtain ⟨σ, hσ, hcomp⟩ := (isGreatest_pivotNumber hV d).1
  rw [← mk_chainAct (c := c) g]
  exact (isGreatest_pivotNumber hV _).2 ⟨σ, hσ, fun r hr => hcomp r (hg hr)⟩

/-- The map `φ` is constant on the pairs of the matching. -/
theorem pivotNumber_up {x : PartitionChainOrbit V} (hx : x ∈ (partitionOrbitMatching V).lower) :
    pivotNumber ((partitionOrbitMatching V).up x) = pivotNumber x := by
  obtain ⟨c, d, h, rfl, hd⟩ := mem_pairs_partitionOrbitMatching.1
    (PosetMatching.mk_mem_pairs.2 ⟨hx, rfl⟩)
  rw [hd, pivotNumber_mk, pivotNumber_mk, h.pairingBound_eq]

/-- **The matching in the fibers of `φ`**: the pairs of the matching are given by the chains `c` and
`c ∪ {σ}`, where the type of `σ` is `(2ᵏ, 1ⁿ⁻²ᵏ)` for `k = φ([c])`. -/
theorem mk_mem_pairs_iff_pivotNumber {x y : PartitionChainOrbit V} :
    (x, y) ∈ (partitionOrbitMatching V).pairs ↔ ∃ (c d : PartitionChain V) (σ : ProperPartition V),
      x = ChainOrbit.mk _ c ∧ y = ChainOrbit.mk _ d ∧
      (∃ h, partitionType σ.1 = pairPartition _ (pivotNumber x) h) ∧
      σ ∉ c.1 ∧ ∀ r, r ∈ d.1 ↔ r = σ ∨ r ∈ c.1 := by
  rw [mem_pairs_partitionOrbitMatching]
  constructor
  · rintro ⟨c, d, ⟨σ, hσ, hσc, hd⟩, rfl, rfl⟩
    exact ⟨c, d, σ, rfl, rfl, ⟨two_mul_pairNumber_le _,
      (isPairingPivot_iff_partitionType fun r hr =>
        d.total ((hd r).2 (.inr hr)) ((hd σ).2 (.inl rfl))).1 hσ⟩, hσc, hd⟩
  · rintro ⟨c, d, σ, rfl, rfl, ⟨h, hσ⟩, hσc, hd⟩
    exact ⟨c, d, ⟨σ, (isPairingPivot_iff_partitionType fun r hr =>
      d.total ((hd r).2 (.inr hr)) ((hd σ).2 (.inl rfl))).2 hσ, hσc, hd⟩, rfl, rfl⟩

/-- **The critical cell**: the only critical element of the matching is the orbit of the vertices of
type `(2ᵏ, 1ⁿ⁻²ᵏ)` with `k = ⌊n / 2⌋`. -/
theorem mk_mem_critical_iff_partitionType (hV : 3 ≤ Nat.card V) :
    ChainOrbit.mk _ c ∈ (partitionOrbitMatching V).critical ↔ ∃ σ, c.1 = {σ} ∧
      partitionType σ.1 = pairPartition _ (Nat.card V / 2) (Nat.mul_div_le _ 2) := by
  rw [mk_mem_critical_partitionOrbitMatching hV]
  refine exists_congr fun σ => and_congr_right fun _ => isMaxPairing_iff_partitionType.trans ?_
  rw [and_iff_right (show σ.1 ≤ ⊤ from _root_.le_top), pairRefinement,
    pairPartition_congr pairNumber_partitionType_top _ (Nat.mul_div_le _ 2)]

end TopComb
