module

public import TopComb.Combinatorics.PairingPartition
public import TopComb.Trisp.ChainOrbits
public import TopComb.Trisp.Collapse

/-!
# The quotient of the order complex of the partition lattice by the symmetric group

Let `V` be a finite set with at least three points. The group of the permutations of `V` acts on the
poset `ProperPartition V` of the partitions of `V` different from `⊥` and `⊤`, and on its nerve.
This file shows that the quotient trisp is collapsible.

The simplices of the quotient are the orbits of the nonempty chains of partitions. For a chain `c`
let `TopComb.pairingBound c` be the smallest element of `c` that is not a pairing, or `⊤` if all
elements of `c` are pairings; here a pairing is a partition whose blocks have at most two elements.
The *pivots* of `c` are the maximal pairings that refine `pairingBound c`. If a chain contains no
pivot, there is a pivot `σ` such that `c ∪ {σ}` is a chain, and all such chains lie in one orbit.

* `TopComb.partitionOrbitMatching`: the matching that adds a pivot to the chain, or removes it, on
  the poset of the orbits of chains.
* `TopComb.isAcyclic_partitionOrbitMatching`: it is acyclic.
* `TopComb.critical_partitionOrbitMatching`: its only critical element is the orbit of the vertices
  that are maximal pairings of `V`.
* `TopComb.isCollapsibleTrisp_partitionQuotient`: the quotient trisp is collapsible; its realization
  is contractible (`TopComb.contractibleSpace_partitionQuotient`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 11.19, pp. 197–199.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory SSet TauCeti.SetLike TauCeti.AbstractSimplicialComplex
open PreAbstractSimplicialComplex
open scoped Simplicial

namespace TopComb

universe u

variable {V : Type u}

/-! ### The action of the symmetric group -/

variable (V) in
/-- The action of the group of the permutations of `V` on the poset of the partitions of `V`
different from `⊥` and `⊤`. -/
def permPartitionAction : Equiv.Perm V →* (ProperPartition V ≃o ProperPartition V) where
  toFun g := properPartitionCongr g
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_permPartitionAction (g : Equiv.Perm V) (r : ProperPartition V) :
    (permPartitionAction V g r).1 = setoidCongr g r.1 := rfl

/-- The nonempty chains of partitions of `V` different from `⊥` and `⊤`. -/
abbrev PartitionChain (V : Type u) : Type u :=
  Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex

theorem PartitionChain.total (c : PartitionChain V) {r s : ProperPartition V} (hr : r ∈ c.1)
    (hs : s ∈ c.1) : r ≤ s ∨ s ≤ r :=
  (mem_orderComplex_iff.1 c.2).2.total hr hs

theorem PartitionChain.nonempty (c : PartitionChain V) : c.1.Nonempty :=
  (mem_orderComplex_iff.1 c.2).1

/-! ### The smallest element that is not a pairing -/

/-- The smallest element of a chain that is not a pairing, or `⊤` if all elements are pairings. -/
def pairingBound (c : PartitionChain V) : Setoid V :=
  sInf {t | ∃ r ∈ c.1, r.1 = t ∧ ¬ IsPairing r.1}

variable {c d : PartitionChain V} {r σ σ' : ProperPartition V}

theorem pairingBound_le (hr : r ∈ c.1) (h : ¬ IsPairing r.1) : pairingBound c ≤ r.1 :=
  sInf_le ⟨r, hr, rfl, h⟩

theorem le_pairingBound (hr : r ∈ c.1) (h : IsPairing r.1) : r.1 ≤ pairingBound c := by
  refine le_sInf ?_
  rintro _ ⟨s, hs, rfl, h'⟩
  exact (c.total hr hs).resolve_right fun hle => h' (h.mono hle)

theorem pairingBound_congr (h : ∀ r : ProperPartition V, ¬ IsPairing r.1 → (r ∈ c.1 ↔ r ∈ d.1)) :
    pairingBound c = pairingBound d := by
  refine congrArg sInf (Set.ext fun t => exists_congr fun r => ?_)
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨(h r h₃).1 h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨(h r h₃).2 h₁, h₂, h₃⟩

theorem pairingBound_chainAct (g : Equiv.Perm V) (c : PartitionChain V) :
    pairingBound (chainAct (permPartitionAction V) g c) = setoidCongr g (pairingBound c) := by
  rw [pairingBound, pairingBound, OrderIso.map_sInf_eq_sInf_symm_preimage]
  refine congrArg sInf (Set.ext fun t => ?_)
  constructor
  · rintro ⟨r, hr, rfl, h⟩
    refine ⟨_, mem_chainAct.1 hr, rfl, fun h' => h (isPairing_setoidCongr_iff.1 h')⟩
  · rintro ⟨r, hr, h, h'⟩
    refine ⟨permPartitionAction V g r, apply_mem_chainAct.2 hr, ?_,
      fun h => h' (isPairing_setoidCongr_iff.1 h)⟩
    exact (setoidCongr g).symm_apply_eq.1 h.symm |>.symm

/-- The smallest element that is not a pairing exists, if there is one that is not a pairing. -/
theorem pairingBound_eq_top_or (c : PartitionChain V) : pairingBound c = ⊤ ∨
    ∃ r ∈ c.1, ¬ IsPairing r.1 ∧ r.1 = pairingBound c := by
  classical
  rcases (c.1.filter fun r => ¬ IsPairing r.1).eq_empty_or_nonempty with he | hne
  · refine .inl (sInf_eq_top.2 ?_)
    rintro _ ⟨r, hr, rfl, h⟩
    exact absurd (Finset.mem_filter.2 ⟨hr, h⟩) (he ▸ Finset.notMem_empty r)
  · obtain ⟨r, hr⟩ := Finset.exists_minimal hne
    obtain ⟨hrc, hrp⟩ := Finset.mem_filter.1 hr.prop
    refine .inr ⟨r, hrc, hrp, le_antisymm (le_sInf ?_) (pairingBound_le hrc hrp)⟩
    rintro _ ⟨s, hs, rfl, h⟩
    exact (c.total hrc hs).elim id fun hle => hr.2 (Finset.mem_filter.2 ⟨hs, h⟩) hle

/-- The largest element of a chain that is a pairing, or `⊥` if there is none. -/
theorem exists_pairing_ge (c : PartitionChain V) : ∃ a : Setoid V, IsPairing a ∧
    (a = ⊥ ∨ ∃ r ∈ c.1, r.1 = a) ∧ ∀ r ∈ c.1, IsPairing r.1 → r.1 ≤ a := by
  classical
  rcases (c.1.filter fun r => IsPairing r.1).eq_empty_or_nonempty with he | hne
  · refine ⟨⊥, isPairing_bot, .inl rfl, fun r hr h => ?_⟩
    exact absurd (Finset.mem_filter.2 ⟨hr, h⟩) (he ▸ Finset.notMem_empty r)
  · obtain ⟨r, hr⟩ := Finset.exists_maximal hne
    obtain ⟨hrc, hrp⟩ := Finset.mem_filter.1 hr.prop
    refine ⟨r.1, hrp, .inr ⟨r, hrc, rfl⟩, fun s hs h => ?_⟩
    exact (c.total hs hrc).elim id fun hle => hr.2 (Finset.mem_filter.2 ⟨hs, h⟩) hle

/-! ### Pivots -/

/-- The pivots of a chain `c` are the maximal pairings that refine the smallest element of `c` that
is not a pairing; if all elements of `c` are pairings, they are the maximal pairings of `V`. -/
def IsPairingPivot (c : PartitionChain V) (σ : ProperPartition V) : Prop :=
  IsMaxPairing (pairingBound c) σ.1

theorem IsPairingPivot.map_perm (h : IsPairingPivot c σ) (g : Equiv.Perm V) :
    IsPairingPivot (chainAct (permPartitionAction V) g c) (permPartitionAction V g σ) := by
  rw [IsPairingPivot, pairingBound_chainAct]
  exact h.setoidCongr g

/-- Two comparable pivots are equal. -/
theorem IsPairingPivot.eq (h : IsPairingPivot c σ) (h' : IsPairingPivot c σ')
    (hσ : σ ≤ σ' ∨ σ' ≤ σ) : σ = σ' := by
  rcases hσ with hle | hle
  · exact Subtype.ext (IsMaxPairing.eq_of_le h h'.isPairing h'.le hle)
  · exact Subtype.ext (IsMaxPairing.eq_of_le h' h.isPairing h.le hle).symm

/-- A pivot that is comparable to the pairings of the chain is coarser than all of them. -/
theorem IsPairingPivot.le_of_isPairing (h : IsPairingPivot c σ) (hr : r ∈ c.1) (hp : IsPairing r.1)
    (hσ : r ≤ σ ∨ σ ≤ r) : r ≤ σ := by
  rcases hσ with hle | hle
  · exact hle
  · exact (Subtype.ext (IsMaxPairing.eq_of_le h hp (le_pairingBound hr hp) hle)).ge

/-- **Existence of a pivot** that can be added to the chain. -/
theorem exists_isPairingPivot [Finite V] (hV : 3 ≤ Nat.card V) (c : PartitionChain V) :
    ∃ σ, IsPairingPivot c σ ∧ ∀ r ∈ c.1, r ≤ σ ∨ σ ≤ r := by
  obtain ⟨a, ha, haeq, hac⟩ := exists_pairing_ge c
  have hab : a ≤ pairingBound c := by
    rcases haeq with rfl | ⟨r, hr, rfl⟩
    exacts [bot_le, le_pairingBound hr ha]
  obtain ⟨σ, haσ, hσ⟩ := ha.exists_isMaxPairing hab
  have hbot : pairingBound c ≠ ⊥ := by
    rcases pairingBound_eq_top_or c with h | ⟨r, -, -, h⟩
    · obtain ⟨x, y, hne⟩ := Finite.one_lt_card_iff_nontrivial.1 (show 1 < Nat.card V by omega)
      rw [h]
      exact fun e => hne (show (⊥ : Setoid V) x y from e ▸ trivial)
    · exact h ▸ r.2.1
  refine ⟨⟨σ, hσ.ne_bot hbot, hσ.isPairing.ne_top hV⟩, hσ, fun r hr => ?_⟩
  by_cases h : IsPairing r.1
  · exact .inl ((hac r hr h).trans haσ)
  · exact .inr (hσ.le.trans (pairingBound_le hr h))

/-- **Uniqueness of the pivot up to symmetry.** Two pivots that can be added to a chain are mapped
to each other by a permutation that preserves all elements of the chain. -/
theorem IsPairingPivot.exists_perm [Finite V] (h : IsPairingPivot c σ) (h' : IsPairingPivot c σ')
    (hσ : ∀ r ∈ c.1, r ≤ σ ∨ σ ≤ r) (hσ' : ∀ r ∈ c.1, r ≤ σ' ∨ σ' ≤ r) :
    ∃ g : Equiv.Perm V, chainAct (permPartitionAction V) g c = c ∧
      permPartitionAction V g σ = σ' := by
  obtain ⟨a, ha, haeq, hac⟩ := exists_pairing_ge c
  have key : ∀ τ : ProperPartition V, IsPairingPivot c τ → (∀ r ∈ c.1, r ≤ τ ∨ τ ≤ r) →
      a ≤ τ.1 := by
    intro τ hτ hτ'
    rcases haeq with rfl | ⟨r, hr, rfl⟩
    exacts [bot_le, hτ.le_of_isPairing hr ha (hτ' r hr)]
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := IsMaxPairing.exists_perm h h' (key σ h hσ) (key σ' h' hσ')
  have hfix : ∀ r ∈ c.1, permPartitionAction V g r = r := fun r hr => by
    refine Subtype.ext ?_
    by_cases hp : IsPairing r.1
    · exact setoidCongr_eq_of_ge hg₂ (hac r hr hp)
    · exact setoidCongr_eq_of_le hg₁ (pairingBound_le hr hp)
  refine ⟨g, Subtype.ext (Finset.eq_of_subset_of_card_le (fun r hr => ?_) (card_chainAct g c).ge),
    Subtype.ext hg₃⟩
  obtain ⟨s, rfl⟩ := (permPartitionAction V g).surjective r
  have hs := apply_mem_chainAct.1 hr
  rwa [hfix s hs]

/-! ### The matching on the orbits -/

/-- The property of a chain to contain one of its pivots. -/
def HasPairingPivot (c : PartitionChain V) : Prop := ∃ σ ∈ c.1, IsPairingPivot c σ

theorem HasPairingPivot.map_perm (h : HasPairingPivot c) (g : Equiv.Perm V) :
    HasPairingPivot (chainAct (permPartitionAction V) g c) := by
  obtain ⟨σ, hσ, hp⟩ := h
  exact ⟨_, apply_mem_chainAct.2 hσ, hp.map_perm g⟩

/-- `d` is obtained from the chain `c` by adding a pivot of `c`. -/
def IsPivotExtension (c d : PartitionChain V) : Prop :=
  ∃ σ, IsPairingPivot c σ ∧ σ ∉ c.1 ∧ ∀ r, r ∈ d.1 ↔ r = σ ∨ r ∈ c.1

namespace IsPivotExtension

theorem le (h : IsPivotExtension c d) : c ≤ d := by
  obtain ⟨σ, -, -, hd⟩ := h
  exact fun r hr => (hd r).2 (.inr hr)

theorem card_eq (h : IsPivotExtension c d) : d.1.card = c.1.card + 1 := by
  classical
  obtain ⟨σ, -, hσ, hd⟩ := h
  rw [← Finset.card_insert_of_notMem hσ]
  exact congrArg Finset.card (Finset.ext fun r => (hd r).trans Finset.mem_insert.symm)

theorem pairingBound_eq (h : IsPivotExtension c d) : pairingBound d = pairingBound c := by
  obtain ⟨σ, hσ, -, hd⟩ := h
  refine pairingBound_congr fun r hr => (hd r).trans (or_iff_right ?_)
  rintro rfl
  exact hr hσ.isPairing

theorem hasPairingPivot (h : IsPivotExtension c d) : HasPairingPivot d := by
  have hb := h.pairingBound_eq
  obtain ⟨σ, hσ, -, hd⟩ := h
  exact ⟨σ, (hd σ).2 (.inl rfl), by rwa [IsPairingPivot, hb]⟩

theorem not_hasPairingPivot (h : IsPivotExtension c d) : ¬ HasPairingPivot c := by
  obtain ⟨σ, hσ, hσc, hd⟩ := h
  rintro ⟨σ', hσ', h'⟩
  refine hσc (hσ.eq h' ?_ ▸ hσ')
  exact d.total ((hd σ).2 (.inl rfl)) ((hd σ').2 (.inr hσ'))

theorem map_perm (h : IsPivotExtension c d) (g : Equiv.Perm V) : IsPivotExtension
    (chainAct (permPartitionAction V) g c) (chainAct (permPartitionAction V) g d) := by
  obtain ⟨σ, hσ, hσc, hd⟩ := h
  refine ⟨_, hσ.map_perm g, fun h => hσc (apply_mem_chainAct.1 h), fun r => ?_⟩
  obtain ⟨r, rfl⟩ := (permPartitionAction V g).surjective r
  rw [apply_mem_chainAct, apply_mem_chainAct, hd, (permPartitionAction V g).injective.eq_iff]

/-- A chain is determined by the chain with the pivot added. -/
theorem eq_of_eq {c' : PartitionChain V} (h : IsPivotExtension c d) (h' : IsPivotExtension c' d) :
    c = c' := by
  have hb := h.pairingBound_eq.symm.trans h'.pairingBound_eq
  obtain ⟨σ, hσ, hσc, hd⟩ := h
  obtain ⟨σ', hσ', hσc', hd'⟩ := h'
  have hσσ : σ = σ' := by
    refine hσ.eq (by rwa [IsPairingPivot, hb]) ?_
    exact d.total ((hd σ).2 (.inl rfl)) ((hd' σ').2 (.inl rfl))
  subst hσσ
  refine Subtype.ext (Finset.ext fun r => ?_)
  have := (hd r).symm.trans (hd' r)
  constructor
  · intro hr
    exact (this.1 (.inr hr)).resolve_left fun e => hσc (e ▸ hr)
  · intro hr
    exact (this.2 (.inr hr)).resolve_left fun e => hσc' (e ▸ hr)

/-- The orbit of the chain with the pivot added is determined by the chain. -/
theorem exists_chainAct_eq [Finite V] {d' : PartitionChain V} (h : IsPivotExtension c d)
    (h' : IsPivotExtension c d') : ∃ g, chainAct (permPartitionAction V) g d = d' := by
  obtain ⟨σ, hσ, hσc, hd⟩ := h
  obtain ⟨σ', hσ', hσc', hd'⟩ := h'
  obtain ⟨g, hg, hgσ⟩ := hσ.exists_perm hσ'
    (fun r hr => d.total ((hd r).2 (.inr hr)) ((hd σ).2 (.inl rfl)))
    (fun r hr => d'.total ((hd' r).2 (.inr hr)) ((hd' σ').2 (.inl rfl)))
  refine ⟨g, Subtype.ext (Finset.ext fun r => ?_)⟩
  rw [hd']
  obtain ⟨r, rfl⟩ := (permPartitionAction V g).surjective r
  rw [apply_mem_chainAct, hd, ← hgσ, (permPartitionAction V g).injective.eq_iff]
  refine or_congr_right ?_
  conv_rhs => rw [← hg]
  exact apply_mem_chainAct.symm

end IsPivotExtension

/-- A chain without a pivot has an extension by a pivot. -/
theorem exists_isPivotExtension [Finite V] (hV : 3 ≤ Nat.card V) (h : ¬ HasPairingPivot c) :
    ∃ d, IsPivotExtension c d := by
  classical
  obtain ⟨σ, hσ, hcomp⟩ := exists_isPairingPivot hV c
  refine ⟨⟨insert σ c.1, mem_orderComplex_iff.2 ⟨Finset.insert_nonempty _ _, ?_⟩⟩, σ, hσ,
    fun h' => h ⟨σ, h', hσ⟩, fun r => Finset.mem_insert⟩
  rw [Finset.coe_insert]
  exact (mem_orderComplex_iff.1 c.2).2.insert fun r hr _ => (hcomp r hr).symm

/-- A chain with more than one element that contains a pivot is the extension of a chain. -/
theorem HasPairingPivot.exists_isPivotExtension (h : HasPairingPivot d) (hd : d.1.card ≠ 1) :
    ∃ c, IsPivotExtension c d := by
  classical
  obtain ⟨σ, hσ, hp⟩ := h
  have hne : (d.1.erase σ).Nonempty := by
    have := Finset.card_erase_add_one hσ
    have := Finset.card_pos.2 ⟨σ, hσ⟩
    exact Finset.card_pos.1 (by omega)
  let c : PartitionChain V := ⟨d.1.erase σ, mem_orderComplex_iff.2 ⟨hne,
    (mem_orderComplex_iff.1 d.2).2.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))⟩⟩
  have hb : pairingBound c = pairingBound d := pairingBound_congr fun r hr =>
    Finset.mem_erase.trans (and_iff_right (by rintro rfl; exact hr hp.isPairing))
  refine ⟨c, σ, by rwa [IsPairingPivot, hb], Finset.notMem_erase _ _, fun r => ?_⟩
  refine ⟨fun hr => ?_, ?_⟩
  · exact (eq_or_ne r σ).imp id fun h => Finset.mem_erase.2 ⟨h, hr⟩
  · rintro (rfl | hr)
    exacts [hσ, Finset.mem_of_mem_erase hr]

variable (V) in
/-- **The orbits of the nonempty chains of partitions** of `V` different from `⊥` and `⊤`, under the
group of the permutations of `V`. -/
abbrev PartitionChainOrbit : Type u := ChainOrbit (permPartitionAction V)

open ChainOrbit

variable [Finite V]

variable (V) in
/-- **The matching on the orbits of chains.** The orbit of a chain `c` that contains none of its
pivots is matched with the orbit of `c ∪ {σ}`, where `σ` is a pivot of `c`. -/
def partitionOrbitMatching : PosetMatching (PartitionChainOrbit V) :=
  .ofPairs {p | ∃ c d : PartitionChain V, IsPivotExtension c d ∧
      p = (ChainOrbit.mk _ c, ChainOrbit.mk _ d)}
    (by
      rintro _ ⟨c, d, h, rfl⟩
      exact mk_covBy_mk h.le h.card_eq)
    (by
      rintro _ ⟨c, d, h, rfl⟩ _ ⟨c', d', h', rfl⟩ x hx hx'
      dsimp only at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with hx' | hx' <;>
        obtain ⟨g, rfl⟩ := mk_eq_mk_iff.1 hx'
      · obtain ⟨k, rfl⟩ := (h.map_perm g).exists_chainAct_eq h'
        rw [mk_chainAct, mk_chainAct, mk_chainAct]
      · exact ((h'.hasPairingPivot.map_perm g⁻¹ |> fun h₁ => h.not_hasPairingPivot (by
          rwa [← chainAct_mul, inv_mul_cancel, chainAct_one] at h₁))).elim
      · exact (h'.not_hasPairingPivot (h.hasPairingPivot.map_perm g)).elim
      · rw [← (h.map_perm g).eq_of_eq h', mk_chainAct, mk_chainAct])

theorem mem_pairs_partitionOrbitMatching {x y : PartitionChainOrbit V} :
    (x, y) ∈ (partitionOrbitMatching V).pairs ↔ ∃ c d : PartitionChain V, IsPivotExtension c d ∧
      x = ChainOrbit.mk _ c ∧ y = ChainOrbit.mk _ d := by
  rw [partitionOrbitMatching, PosetMatching.pairs_ofPairs]
  simp only [mem_ofPred_eq, Prod.mk.injEq]

/-- The lower elements of the pairs are the orbits of the chains without a pivot. -/
theorem mk_mem_lower_partitionOrbitMatching (hV : 3 ≤ Nat.card V) :
    ChainOrbit.mk _ c ∈ (partitionOrbitMatching V).lower ↔ ¬ HasPairingPivot c := by
  constructor
  · intro h
    obtain ⟨c', d, h', hc, -⟩ := mem_pairs_partitionOrbitMatching.1
      (PosetMatching.mk_mem_pairs.2 ⟨h, rfl⟩)
    obtain ⟨g, rfl⟩ := mk_eq_mk_iff.1 hc
    exact fun h => h'.not_hasPairingPivot (h.map_perm g)
  · intro h
    obtain ⟨d, hd⟩ := exists_isPivotExtension hV h
    exact (PosetMatching.mk_mem_pairs.1
      (mem_pairs_partitionOrbitMatching.2 ⟨c, d, hd, rfl, rfl⟩)).1

/-- The upper elements of the pairs are the orbits of the chains with at least two elements that
contain a pivot. -/
theorem mk_mem_upper_partitionOrbitMatching :
    ChainOrbit.mk _ d ∈ (partitionOrbitMatching V).upper ↔ HasPairingPivot d ∧ d.1.card ≠ 1 := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨c, d', h', rfl, hd⟩ := mem_pairs_partitionOrbitMatching.1
      (PosetMatching.mk_mem_pairs.2 ⟨hx, h⟩)
    obtain ⟨g, rfl⟩ := mk_eq_mk_iff.1 hd.symm
    refine ⟨h'.hasPairingPivot.map_perm g, ?_⟩
    rw [card_chainAct, h'.card_eq]
    have := Finset.card_pos.2 c.nonempty
    omega
  · rintro ⟨h, hd⟩
    obtain ⟨c, hc⟩ := h.exists_isPivotExtension hd
    have := PosetMatching.mk_mem_pairs.1
      (mem_pairs_partitionOrbitMatching.2 ⟨c, d, hc, rfl, rfl⟩)
    exact ⟨_, this.1, this.2⟩

/-- The critical orbits are those of the vertices that are maximal pairings of `V`. -/
theorem mk_mem_critical_partitionOrbitMatching (hV : 3 ≤ Nat.card V) :
    ChainOrbit.mk _ c ∈ (partitionOrbitMatching V).critical ↔
      ∃ σ, c.1 = {σ} ∧ IsMaxPairing ⊤ σ.1 := by
  rw [PosetMatching.mem_critical, mk_mem_lower_partitionOrbitMatching hV, not_not,
    mk_mem_upper_partitionOrbitMatching, not_and, not_not]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨σ, hσ⟩ := Finset.card_eq_one.1 (h' h)
    obtain ⟨σ', hσ', hp⟩ := h
    obtain rfl : σ' = σ := Finset.mem_singleton.1 (hσ ▸ hσ')
    refine ⟨σ', hσ, ?_⟩
    rcases pairingBound_eq_top_or c with hb | ⟨r, hr, hrp, -⟩
    · rw [IsPairingPivot, hb] at hp
      exact hp
    · rw [hσ, Finset.mem_singleton] at hr
      exact (hrp (hr ▸ hp.isPairing)).elim
  · rintro ⟨σ, hσ, hp⟩
    refine ⟨⟨σ, hσ ▸ Finset.mem_singleton_self σ, ?_⟩, fun _ => hσ ▸ Finset.card_singleton σ⟩
    have hb : pairingBound c = ⊤ := sInf_eq_top.2 (by
      rintro _ ⟨r, hr, rfl, h⟩
      rw [hσ, Finset.mem_singleton] at hr
      exact (h (hr ▸ hp.isPairing)).elim)
    rwa [IsPairingPivot, hb]

/-- **The matching has exactly one critical element**, the orbit of a vertex. -/
theorem critical_partitionOrbitMatching (hV : 3 ≤ Nat.card V) :
    ∃ v : PartitionChainOrbit V, v.card = 1 ∧ (partitionOrbitMatching V).critical = {v} := by
  have htop : (⊤ : Setoid V) ≠ ⊥ := by
    obtain ⟨x, y, hne⟩ := Finite.one_lt_card_iff_nontrivial.1 (show 1 < Nat.card V by omega)
    exact fun e => hne (show (⊥ : Setoid V) x y from e ▸ trivial)
  obtain ⟨σ, -, hσ⟩ := (isPairing_bot (V := V)).exists_isMaxPairing (t := ⊤) bot_le
  let v : ProperPartition V := ⟨σ, hσ.ne_bot htop, hσ.isPairing.ne_top hV⟩
  have hv : {v} ∈ orderComplex (ProperPartition V) := mem_orderComplex_iff.2
    ⟨Finset.singleton_nonempty v, by simp⟩
  refine ⟨ChainOrbit.mk _ ⟨{v}, hv⟩, Finset.card_singleton v, Set.ext fun x => ?_⟩
  obtain ⟨c, rfl⟩ := ChainOrbit.mk_surjective x
  rw [mk_mem_critical_partitionOrbitMatching hV, mem_singleton_iff, mk_eq_mk_iff]
  constructor
  · rintro ⟨τ, hc, hτ⟩
    obtain ⟨g, -, -, hg⟩ := hτ.exists_perm hσ bot_le bot_le
    refine ⟨g, Subtype.ext ?_⟩
    have : permPartitionAction V g τ = v := Subtype.ext hg
    exact (congrArg (Finset.map _) hc).trans ((Finset.map_singleton _ _).trans
      (congrArg singleton this))
  · rintro ⟨g, hg⟩
    have hvc : v ∈ (chainAct (permPartitionAction V) g c).1 := hg ▸ Finset.mem_singleton_self v
    refine ⟨permPartitionAction V g⁻¹ v, ?_, ?_⟩
    · have hcard : c.1.card = 1 := by
        rw [← card_chainAct (φ := permPartitionAction V) g c, hg]
        exact Finset.card_singleton v
      obtain ⟨τ, hτ⟩ := Finset.card_eq_one.1 hcard
      rw [mem_chainAct, hτ, Finset.mem_singleton] at hvc
      rw [hτ, hvc]
    · have h := hσ.setoidCongr g⁻¹
      rwa [map_top] at h

/-- **The matching is acyclic.** Along a step, the sum of the number of elements of a chain and of
the number of its elements that are not pairings decreases. -/
theorem isAcyclic_partitionOrbitMatching (hV : 3 ≤ Nat.card V) :
    (partitionOrbitMatching V).IsAcyclic := by
  let N : PartitionChain V → Set (ProperPartition V) := fun c => {r | r ∈ c.1 ∧ ¬ IsPairing r.1}
  have hN : ∀ g c, (N (chainAct (permPartitionAction V) g c)).ncard = (N c).ncard := by
    intro g c
    have : N (chainAct (permPartitionAction V) g c) = permPartitionAction V g '' N c := by
      ext r
      obtain ⟨r, rfl⟩ := (permPartitionAction V g).surjective r
      rw [(permPartitionAction V g).injective.mem_set_image]
      exact and_congr apply_mem_chainAct (not_congr isPairing_setoidCongr_iff)
    rw [this, ncard_image_of_injective _ (permPartitionAction V g).injective]
  let f : PartitionChainOrbit V → ℕ := Quotient.lift (fun c => c.1.card + (N c).ncard) (by
    rintro c _ ⟨g, rfl⟩
    rw [card_chainAct, hN])
  refine PosetMatching.isAcyclic_of_strictMono_step f fun x y hxy => ?_
  obtain ⟨hx, hy, hne, hlt⟩ := hxy
  obtain ⟨c, d, hcd, rfl, hd⟩ := mem_pairs_partitionOrbitMatching.1
    (PosetMatching.mk_mem_pairs.2 ⟨hy, rfl⟩)
  rw [hd] at hlt
  obtain ⟨e, rfl⟩ := ChainOrbit.mk_surjective x
  obtain ⟨g, hg⟩ := hlt.le
  rw [← mk_chainAct g] at hx hne hlt ⊢
  generalize chainAct (permPartitionAction V) g e = e at hx hne hlt hg ⊢
  have hcard := card_strictMono hlt
  rw [card_mk, card_mk, hcd.card_eq] at hcard
  have hpiv := (mk_mem_lower_partitionOrbitMatching hV).1 hx
  obtain ⟨σ, hσ, hσc, hσd⟩ := hcd
  have hsub : N e ⊆ N c := fun r hr =>
    ⟨((hσd r).1 (hg hr.1)).resolve_left fun h => hr.2 (h ▸ hσ.isPairing), hr.2⟩
  have hle := ncard_le_ncard hsub (toFinite _)
  change e.1.card + (N e).ncard < c.1.card + (N c).ncard
  by_cases hσe : σ ∈ e.1
  · have hss : N e ≠ N c := fun h => hpiv ⟨σ, hσe, by
      rwa [IsPairingPivot, pairingBound_congr (d := c) fun r hr => ?_]
      have := Set.ext_iff.1 h r
      exact ⟨fun h₁ => (this.1 ⟨h₁, hr⟩).1, fun h₁ => (this.2 ⟨h₁, hr⟩).1⟩⟩
    have := ncard_lt_ncard (hsub.ssubset_of_ne hss) (toFinite _)
    omega
  · have hec : e.1 ⊆ c.1 := fun r hr =>
      ((hσd r).1 (hg hr)).resolve_left fun h => hσe (h ▸ hr)
    have : e.1.card < c.1.card := (Finset.card_le_card hec).lt_of_ne fun h =>
      hne (congrArg _ (Subtype.ext (Finset.eq_of_subset_of_card_le hec h.ge)))
    omega

/-! ### The quotient trisp -/

variable (V) in
/-- **The quotient `Δ(Π̄)/S` of the order complex of the partition lattice**, without the partitions
`⊥` and `⊤`, by the group of all permutations of `V`. It is the quotient of the nerve by the group
action. -/
abbrev partitionQuotient : SSet.{u} := orbitSSet (posetNerveAction (permPartitionAction V))

/-- The quotient is a regular trisp. -/
instance nonsingular_partitionQuotient : (partitionQuotient V).Nonsingular :=
  nonsingular_orbitSSet_posetNerveAction _ fun g x h => apply_eq_of_le_apply _ g x h

instance finite_partitionQuotient_N : Finite (partitionQuotient V).N :=
  Finite.of_equiv _ (chainOrbitIsoN (permPartitionAction V)).toEquiv

/-- **The quotient of the order complex of the partition lattice is collapsible** if there are at
least three points. -/
theorem isCollapsibleTrisp_partitionQuotient (hV : 3 ≤ Nat.card V) :
    IsCollapsibleTrisp (partitionQuotient V) := by
  obtain ⟨v, hv, hcrit⟩ := critical_partitionOrbitMatching hV
  let e := (chainOrbitIsoN (permPartitionAction V)).symm
  refine isCollapsibleTrisp_iff_exists_isAcyclic.2 ⟨(partitionOrbitMatching V).comap
    e.toOrderEmbedding, (isAcyclic_partitionOrbitMatching hV).comap _, e.symm v, ?_,
    Set.ext fun x => ?_⟩
  · have := dim_chainOrbitIsoN (permPartitionAction V) v
    exact Nat.succ_injective (this.trans hv)
  · rw [PosetMatching.mem_critical_comap_orderIso, hcrit]
    exact e.eq_symm_apply.symm

/-- **The quotient of the order complex of the partition lattice is contractible** if there are at
least three points. -/
theorem contractibleSpace_partitionQuotient (hV : 3 ≤ Nat.card V) :
    ContractibleSpace |partitionQuotient V| :=
  (isCollapsibleTrisp_partitionQuotient hV).contractibleSpace

/-- For at most two points there are no partitions different from `⊥` and `⊤`, and the quotient has
no simplices. -/
theorem isEmpty_partitionQuotient_N (hV : Nat.card V ≤ 2) : IsEmpty (partitionQuotient V).N := by
  have := isEmpty_properPartition_iff.2 hV
  refine ⟨fun x => ?_⟩
  obtain ⟨c, -⟩ := ChainOrbit.mk_surjective ((chainOrbitIsoN (permPartitionAction V)).symm x)
  obtain ⟨r, -⟩ := PartitionChain.nonempty c
  exact this.false r

/-- The quotient is collapsible exactly if there are at least three points. -/
theorem isCollapsibleTrisp_partitionQuotient_iff :
    IsCollapsibleTrisp (partitionQuotient V) ↔ 3 ≤ Nat.card V := by
  refine ⟨fun h => ?_, isCollapsibleTrisp_partitionQuotient⟩
  by_contra! h'
  exact (isEmpty_partitionQuotient_N (by omega)).false h.nonempty.some

end TopComb
