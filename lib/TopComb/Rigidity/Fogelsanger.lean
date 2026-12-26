module

public import TopComb.FaceNumbers.EulerianSphere
public import TopComb.Rigidity.MinimalCycles

/-!
# Fogelsanger's theorem

A finite family `F` of sets with `d` elements is a *minimal cycle* (modulo two) if it is nonempty,
each set with `d - 1` elements lies in an even number of members of `F`, and no proper nonempty
subfamily has this property (`TopComb.Rigidity.IsMinimalCycle d F`). For instance the facets of a
strongly connected closed pseudomanifold of dimension `d - 1` form a minimal cycle.

* `TopComb.Rigidity.IsMinimalCycle.genericallyRigid`: **Fogelsanger's theorem**: for `d ≥ 3` the
  graph of a minimal cycle on sets with `d` elements is generically `d`-rigid over every infinite
  field.

## References

* A. Fogelsanger, *The generic rigidity of minimal cycles*, Ph.D. thesis, Cornell University, 1988.
-/

@[expose] public section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Rigidity

variable {V : Type*}

/-- A **minimal cycle** modulo two on sets with `d` elements: a nonempty finite family `F` of sets
with `d` elements such that each set with `d - 1` elements lies in an even number of members, and
`F` is the only nonempty subfamily with this property. -/
structure IsMinimalCycle [DecidableEq V] (d : ℕ) (F : Finset (Finset V)) : Prop where
  nonempty : F.Nonempty
  card_eq : ∀ s ∈ F, s.card = d
  even : ∀ r : Finset V, r.card + 1 = d → Even (F.filter (r ⊆ ·)).card
  eq_of_subset : ∀ E ⊆ F, E.Nonempty →
    (∀ r : Finset V, r.card + 1 = d → Even (E.filter (r ⊆ ·)).card) → E = F

/-- The value at `r` of the boundary modulo two of the sum of the members of a family is the parity
of the number of members that contain `r` and have one element more. -/
theorem bd_indicator_apply [LinearOrder V] {d : ℕ} {c : Finset V →₀ ZMod 2}
    (hc : ∀ s ∈ c.support, s.card = d) {r : Finset V} (hr : r.card + 1 = d) :
    bd (ZMod 2) c r = ((c.support.filter (r ⊆ ·)).card : ZMod 2) := by
  rw [bd, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finsupp.smul_apply, FaceNumbers.bdFace_zmod_two_apply, apply_eq_one hs, one_smul]
  have h : (r ⊆ s ∧ s.card = r.card + 1) ↔ r ⊆ s := and_iff_left (by rw [hc s hs, hr])
  simp only [h]
  split_ifs <;> simp

theorem bd_eq_zero_iff [LinearOrder V] {d : ℕ} {c : Finset V →₀ ZMod 2}
    (hc : ∀ s ∈ c.support, s.card = d) :
    bd (ZMod 2) c = 0 ↔
      ∀ r : Finset V, r.card + 1 = d → Even (c.support.filter (r ⊆ ·)).card := by
  constructor
  · intro h r hr
    rw [← ZMod.natCast_eq_zero_iff_even, ← bd_indicator_apply hc hr, h]
    rfl
  · intro h
    ext r
    by_cases hr : r.card + 1 = d
    · rw [bd_indicator_apply hc hr, (ZMod.natCast_eq_zero_iff_even).mpr (h r hr)]
      rfl
    · by_contra hcon
      obtain ⟨s, hs, w, hw, rfl⟩ := exists_of_mem_support_bd (Finsupp.mem_support_iff.mpr hcon)
      exact hr (by rw [Finset.card_erase_add_one hw, hc s hs])

/-- The sum of the members of a minimal cycle is a minimal cycle in the chain complex. -/
theorem IsMinimalCycle.isMinimalChain [LinearOrder V] {d : ℕ} {F : Finset (Finset V)}
    (h : IsMinimalCycle d F) :
    ∃ c : Finset V →₀ ZMod 2, c.support = F ∧ IsMinimalChain d c := by
  let c : Finset V →₀ ZMod 2 := Finsupp.indicator F fun _ _ => 1
  have hsupp : c.support = F := by
    ext s
    rw [Finsupp.mem_support_iff]
    by_cases hs : s ∈ F
    · simp [c, hs]
    · simp [c, hs]
  refine ⟨c, hsupp, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← Finsupp.support_nonempty_iff, hsupp]
    exact h.nonempty
  · rw [hsupp]
    exact h.card_eq
  · rw [bd_eq_zero_iff (d := d) (by rw [hsupp]; exact h.card_eq), hsupp]
    exact h.even
  · intro z hz hzc hbz
    rw [hsupp] at hzc
    have hE := h.eq_of_subset z.support hzc (Finsupp.support_nonempty_iff.mpr hz)
      ((bd_eq_zero_iff fun s hs => h.card_eq s (hzc hs)).mp hbz)
    ext s
    by_cases hs : s ∈ F
    · rw [apply_eq_one (hE ▸ hs), apply_eq_one (hsupp ▸ hs)]
    · rw [Finsupp.notMem_support_iff.mp (hE ▸ hs), Finsupp.notMem_support_iff.mp (hsupp ▸ hs)]

/-- A minimal cycle, as a family of subsets of a set that contains its vertices. -/
theorem IsMinimalCycle.preimage [DecidableEq V] {d : ℕ} {F : Finset (Finset V)}
    (h : IsMinimalCycle d F) {W : Type*}
    [Fintype W] [DecidableEq W] (e : W ↪ V) (he : ∀ s ∈ F, ∀ a ∈ s, a ∈ Set.range e) :
    IsMinimalCycle d (Finset.univ.filter fun s : Finset W => s.map e ∈ F) := by
  have hlift : ∀ s : Finset V, (∀ a ∈ s, a ∈ Set.range e) → ∃ s' : Finset W, s'.map e = s := by
    intro s hs
    refine ⟨s.preimage e e.injective.injOn, ?_⟩
    ext a
    simp only [Finset.mem_map, Finset.mem_preimage]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro ha
      obtain ⟨b, rfl⟩ := hs a ha
      exact ⟨b, ha, rfl⟩
  have hcount : ∀ (E : Finset (Finset W)) (r : Finset W),
      ((E.image fun s => s.map e).filter (r.map e ⊆ ·)).card = (E.filter (r ⊆ ·)).card := by
    intro E r
    rw [← Finset.card_image_of_injective (E.filter (r ⊆ ·)) (Finset.map_injective e)]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨s', hs', rfl⟩, h⟩
      exact ⟨s', ⟨hs', Finset.map_subset_map.mp h⟩, rfl⟩
    · rintro ⟨s', ⟨hs', h⟩, rfl⟩
      exact ⟨⟨s', hs', rfl⟩, Finset.map_subset_map.mpr h⟩
  have himage : (Finset.univ.filter fun s : Finset W => s.map e ∈ F).image (fun s => s.map e) =
      F := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s', hs', rfl⟩
      exact hs'
    · intro hs
      obtain ⟨s', rfl⟩ := hlift s (he s hs)
      exact ⟨s', hs, rfl⟩
  refine ⟨?_, fun s hs => ?_, fun r hr => ?_, fun E hE hne hev => ?_⟩
  · rw [← Finset.image_nonempty (f := fun s => s.map e), himage]
    exact h.nonempty
  · rw [← Finset.card_map e]
    exact h.card_eq _ (Finset.mem_filter.mp hs).2
  · rw [← hcount, himage]
    exact h.even _ (by rwa [Finset.card_map])
  · refine Finset.image_injective (Finset.map_injective e) ?_
    rw [himage]
    refine h.eq_of_subset _ ?_ (hne.image _) fun r hr => ?_
    · rw [← himage]
      exact Finset.image_subset_image hE
    · by_cases hrW : ∀ a ∈ r, a ∈ Set.range e
      · obtain ⟨r', rfl⟩ := hlift r hrW
        rw [hcount]
        exact hev r' (by rwa [Finset.card_map] at hr)
      · rw [Finset.card_eq_zero.mpr]
        · exact Even.zero
        · refine Finset.filter_eq_empty_iff.mpr fun s hs hrs => hrW fun a ha => ?_
          obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨b, -, hb⟩ := Finset.mem_map.mp (hrs ha)
          exact ⟨b, hb⟩

/-- **Fogelsanger's theorem** (A. Fogelsanger, *The generic rigidity of minimal cycles* (1988)), for
cycles modulo two. For `d ≥ 3` the graph of a minimal cycle on sets with `d` elements is generically
`d`-rigid over every infinite field. -/
theorem IsMinimalCycle.genericallyRigid [DecidableEq V] {K : Type*} [Field K] [Infinite K] {d : ℕ}
    (hd : 3 ≤ d) {F : Finset (Finset V)} (h : IsMinimalCycle d F) :
    GenericallyRigid K d ((facetGraph (F : Set (Finset V))).induce
      (vertexSet (F : Set (Finset V)))) := by
  classical
  let W := vertexSet (F : Set (Finset V))
  have hW : W.Finite := (F.biUnion id).finite_toSet.subset fun a ⟨s, hs, ha⟩ =>
    Finset.mem_biUnion.mpr ⟨s, hs, ha⟩
  have : Fintype W := hW.fintype
  let o : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  let e : W ↪ V := Function.Embedding.subtype _
  have h' : @IsMinimalCycle W o.toDecidableEq d
      (Finset.univ.filter fun s : Finset W => s.map e ∈ F) :=
    @IsMinimalCycle.preimage V _ d F h W _ o.toDecidableEq e fun s hs a ha => ⟨⟨a, s, hs, ha⟩, rfl⟩
  obtain ⟨c, hc, hmin⟩ := h'.isMinimalChain
  have hrig := genericallyRigid_of_isMinimalChain (K := K) hd hmin
  rw [hc] at hrig
  have hmem : ∀ w : W, ∃ s : Finset W, s.map e ∈ F ∧ w ∈ s := by
    rintro ⟨a, s, hs, ha⟩
    refine ⟨s.subtype (· ∈ W), ?_, Finset.mem_subtype.mpr ha⟩
    rwa [Finset.subtype_map_of_mem fun a ha => ⟨s, hs, ha⟩]
  refine hrig.of_equiv ((Equiv.subtypeUnivEquiv fun w => ?_)) ?_
  · obtain ⟨s, hs, hw⟩ := hmem w
    exact ⟨s, by simpa using hs, hw⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨hab, s, hs, has, hbs⟩
    refine ⟨fun h => hab (Subtype.ext h), s.map e, by simpa using hs, ?_, ?_⟩
    · exact Finset.mem_map_of_mem e has
    · exact Finset.mem_map_of_mem e hbs

end TopComb.Rigidity
