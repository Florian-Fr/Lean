module

public import TopComb.Rigidity.Stacked
public import TopComb.Rigidity.TightCycles

/-!
# Equality in the lower bound theorem

* `TopComb.Rigidity.IsMinimalCycle.isDTree`: if the graph of a minimal cycle on sets with `d ≥ 4`
  elements has the smallest possible number of edges, then it is a `d`-tree.
* `TopComb.Rigidity.isStacked_of_faceCount_one_eq`: **a closed pseudomanifold of dimension `n ≥ 3`
  with `f_1 + C(n + 2, 2) = (n + 1) f_0`, that is, `g_2 = 0`, is a stacked sphere** (G. Kalai).
* `TopComb.Rigidity.isStacked_iff_hNumber_eq`: for finite normal pseudomanifolds of dimension
  `n ≥ 3`, being stacked is equivalent to `h_2 = h_1`.
* `TopComb.Rigidity.isStacked_iff_faceCount_eq`,
  `TopComb.Rigidity.isStacked_iff_faceCount_facets_eq`: it is also equivalent to equality in the
  lower bound theorem for the faces of one dimension `j`, `1 ≤ j ≤ n`.

For `n = 2` each triangulated sphere has `f_1 + 6 = 3 f_0`, so that the assumption `n ≥ 3` is
needed.

## References

* G. Kalai, *Rigidity and the lower bound theorem 1*, Invent. Math. 88 (1987), 125–151.
* J. Cruickshank, B. Jackson and S. Tanigawa, *Global rigidity of triangulated manifolds*,
  arXiv:2204.02503.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.Pseudomanifold

namespace TopComb.Rigidity

/-! ### Minimal cycles on an arbitrary set of vertices -/

section Cycle

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **Minimal cycles with the smallest number of edges** (J. Cruickshank, B. Jackson and S.
Tanigawa, *Global rigidity of triangulated manifolds*, arXiv:2204.02503). If the graph of a minimal
cycle on sets with `d ≥ 4` elements has at most `d n - C(d + 1, 2)` edges, where `n` is the number
of vertices, then the graph is a `d`-tree. -/
theorem IsMinimalCycle.isDTree {F : Finset (Finset V)} (h : IsMinimalCycle d F) (hd : 4 ≤ d)
    (ht : adjacentPairs (facetGraph (F : Set (Finset V))) (F.biUnion id) + d * (d + 1) ≤
      2 * d * (F.biUnion id).card) :
    IsDTree (facetGraph (F : Set (Finset V))) d (F.biUnion id) := by
  let W := {a // a ∈ F.biUnion id}
  let o : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  let e : W ↪ V := Function.Embedding.subtype _
  have h' : @IsMinimalCycle W o.toDecidableEq d
      (Finset.univ.filter fun s : Finset W => s.map e ∈ F) :=
    @IsMinimalCycle.preimage V _ d F h W _ o.toDecidableEq e fun s hs a ha =>
      ⟨⟨a, Finset.mem_biUnion.mpr ⟨s, hs, ha⟩⟩, rfl⟩
  obtain ⟨c, hc, hmin⟩ := h'.isMinimalChain
  have hcF : ∀ s : Finset W, s ∈ c.support ↔ s.map e ∈ F := fun s => by simp [hc]
  -- faces of `F` come from faces of `c`
  have hlift : ∀ s ∈ F, ∃ s' ∈ c.support, s'.map e = s := fun s hs => by
    have h1 : (s.subtype (· ∈ F.biUnion id)).map e = s :=
      Finset.subtype_map_of_mem fun a ha => Finset.mem_biUnion.mpr ⟨s, hs, ha⟩
    exact ⟨_, (hcF _).mpr (h1.symm ▸ hs), h1⟩
  have hadj : ∀ a b : W, (facetGraph (c.support : Set (Finset W))).Adj a b ↔
      (facetGraph (F : Set (Finset V))).Adj (e a) (e b) := by
    intro a b
    constructor
    · rintro ⟨hab, s, hs, ha, hb⟩
      exact ⟨fun h => hab (e.injective h), _, (hcF s).mp hs, Finset.mem_map_of_mem e ha,
        Finset.mem_map_of_mem e hb⟩
    · rintro ⟨hab, s, hs, ha, hb⟩
      obtain ⟨s', hs', rfl⟩ := hlift s hs
      exact ⟨fun h => hab (by rw [h]), s', hs', (Finset.mem_map' e).mp ha,
        (Finset.mem_map' e).mp hb⟩
  have hV : (chainVertices c).map e = F.biUnion id := by
    ext a
    rw [Finset.mem_map]
    constructor
    · rintro ⟨b, -, rfl⟩
      exact b.2
    · intro ha
      obtain ⟨s, hs, has⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨s', hs', rfl⟩ := hlift s hs
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp has
      exact ⟨b, mem_chainVertices.mpr ⟨s', hs', hb⟩, hba⟩
  rw [← hV] at ht ⊢
  rw [adjacentPairs_map e hadj, Finset.card_map] at ht
  exact @IsDTree.map V _ W o.toDecidableEq _ _ d e hadj _
    (@isDTree_of_isMinimalChain W o d _ hd c hmin ht)

end Cycle

/-! ### Pseudomanifolds -/

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

theorem card_neighborsIn_oneSkeleton (hfin : K.faces.Finite) (v : ι) :
    (neighborsIn K.oneSkeleton (finite_vertices hfin).toFinset v).card =
      (link K {v}).faceCount 0 := by
  rw [← ncard_vertices, ← Set.ncard_coe_finset]
  congr 1
  ext a
  rw [Finset.mem_coe, mem_neighborsIn, Set.Finite.mem_toFinset, oneSkeleton_adj, mem_vertices,
    mem_vertices]
  constructor
  · rintro ⟨-, hva, h⟩
    exact mem_link_singleton_of (Finset.singleton_nonempty a) (by simpa using hva) h
  · intro h
    refine ⟨(mem_link.mp h).1, ?_, insert_mem_link_singleton h⟩
    simpa using notMem_of_mem_link_singleton h

/-- The number of ordered pairs of adjacent vertices of a complex is twice the number of its edges.
-/
theorem adjacentPairs_oneSkeleton (hfin : K.faces.Finite) :
    adjacentPairs K.oneSkeleton (finite_vertices hfin).toFinset = 2 * K.faceCount 1 := by
  rw [adjacentPairs_eq_sum, ← sum_faceCount_link hfin 0]
  exact Finset.sum_congr rfl fun v _ => card_neighborsIn_oneSkeleton hfin v

/-- A closed pseudomanifold of dimension `n ≥ 3` with the smallest possible number of edges has a
vertex with exactly `n + 1` neighbours. -/
theorem exists_degree_eq_of_faceCount_one_eq (hn : 3 ≤ n) (hK : IsClosedPseudomanifold K n)
    (hne : K ≠ ⊥) (h : K.faceCount 1 + (n + 2).choose 2 = (n + 1) * K.faceCount 0) :
    ∃ v, ({v} : Finset ι) ∈ K ∧ degree K v = n + 1 := by
  have hfin := hK.finite
  have hpure := hK.isWeakPseudomanifold.isPure
  have hF := isMinimalCycle_facets (by omega) hfin hK.isPseudomanifold hK.2 hne
  set F := hfin.toFinset.filter fun s => s.card = n + 1 with hFdef
  have hmem : ∀ {s}, s ∈ F ↔ s ∈ K ∧ s.card = n + 1 := by
    intro s
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  have hG : facetGraph (F : Set (Finset ι)) = K.oneSkeleton := by
    ext u v
    rw [oneSkeleton_adj]
    refine and_congr_right fun _ => ⟨fun ⟨s, hs, hu, hv⟩ => pair_mem_of_mem (hmem.mp hs).1 hu hv,
      fun huv => ?_⟩
    obtain ⟨t, ht, hsub, hc⟩ := isPure_iff.mp hpure _ huv
    exact ⟨t, hmem.mpr ⟨ht, hc⟩, hsub (by simp), hsub (by simp)⟩
  have hS : F.biUnion id = (finite_vertices hfin).toFinset := by
    ext v
    rw [Finset.mem_biUnion, Set.Finite.mem_toFinset, mem_vertices]
    constructor
    · rintro ⟨s, hs, hv⟩
      exact (K.isRelLowerSet_faces (hmem.mp hs).1).2 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    · intro hv
      obtain ⟨t, ht, hsub, hc⟩ := isPure_iff.mp hpure _ hv
      exact ⟨t, hmem.mpr ⟨ht, hc⟩, Finset.singleton_subset_iff.mp hsub⟩
  have hcard : (F.biUnion id).card = K.faceCount 0 := by rw [hS, card_toFinset_vertices hfin]
  have htree := hF.isDTree (by omega) (by
    rw [hcard, hS, hG, adjacentPairs_oneSkeleton hfin]
    have e : (n + 2).choose 2 * 2 = (n + 2) * (n + 1) := by
      have := Nat.add_one_mul_choose_eq (n + 1) 1
      rw [Nat.choose_one_right] at this
      exact this.symm
    nlinarith)
  -- there are more than `n + 1` vertices
  have hlt : n + 1 < (F.biUnion id).card := by
    obtain ⟨s, hs⟩ := hF.nonempty
    obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.mp (by rw [hF.card_eq s hs]; omega)
    have hc := hF.card_eq s hs
    obtain ⟨k, hk⟩ := hF.even (s.erase v) (Finset.card_erase_add_one hv ▸ hc)
    have hs' : s ∈ F.filter (s.erase v ⊆ ·) := Finset.mem_filter.mpr ⟨hs, Finset.erase_subset v s⟩
    have hpos := Finset.card_pos.mpr ⟨s, hs'⟩
    obtain ⟨t, ht, hts⟩ := Finset.exists_mem_ne (by omega : 1 < (F.filter (s.erase v ⊆ ·)).card) s
    have ht' := (Finset.mem_filter.mp ht).1
    rw [← hc]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha =>
      Finset.mem_biUnion.mpr ⟨s, hs, ha⟩, fun h => hts ?_⟩)
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [hc, hF.card_eq t ht'])
    rw [h]
    exact Finset.mem_biUnion.mpr ⟨t, ht', ha⟩
  obtain ⟨T, w, hTw, hwT, -, hc, -⟩ := htree.exists_eq_insert hlt
  have hwS : w ∈ F.biUnion id := hTw ▸ Finset.mem_insert_self w T
  refine ⟨w, (finite_vertices hfin).mem_toFinset.mp (hS ▸ hwS), ?_⟩
  change (vertices (link K {w})).ncard = n + 1
  rw [ncard_vertices, ← card_neighborsIn_oneSkeleton hfin, ← hS, hTw, ← hc, hG]
  congr 1
  ext a
  rw [mem_neighborsIn, mem_neighborsIn, Finset.mem_insert]
  exact ⟨fun h => ⟨h.1.resolve_left h.2.ne.symm, h.2⟩, fun h => ⟨.inr h.1, h.2⟩⟩

/-- **Equality in the lower bound theorem** (G. Kalai, *Rigidity and the lower bound theorem 1*
(1987)). A closed pseudomanifold of dimension `n ≥ 3` with `f_1 + C(n + 2, 2) = (n + 1) f_0` is a
stacked sphere. -/
theorem isStacked_of_faceCount_one_eq (hn : 3 ≤ n) (hK : IsClosedPseudomanifold K n) (hne : K ≠ ⊥)
    (h : K.faceCount 1 + (n + 2).choose 2 = (n + 1) * K.faceCount 0) : IsStacked n K := by
  induction hm : K.faceCount 0 using Nat.strong_induction_on generalizing K with | _ m ih => ?_
  by_cases hV : ∃ V : Finset ι, V.card = n + 2 ∧ K = simplexBoundary V
  · obtain ⟨V, hV, rfl⟩ := hV
    exact .simplexBoundary hV
  push Not at hV
  obtain ⟨v, hv, hdeg⟩ := exists_degree_eq_of_faceCount_one_eq hn hK hne h
  obtain ⟨B, σ, hB, hσ, hσc, hvB, rfl⟩ := isStackingVertex_of_degree_eq (by omega) hK hV hv hdeg
  have hpure := hB.isWeakPseudomanifold.isPure
  have h0 := faceCount_stellarSubdivision_facet hB.finite hpure hσ hσc hvB (j := 0) (by omega)
  have h1 := faceCount_stellarSubdivision_facet hB.finite hpure hσ hσc hvB (j := 1) (by omega)
  rw [Nat.choose_zero_right] at h0
  rw [Nat.choose_one_right] at h1
  refine .stack (ih (B.faceCount 0) (by omega) hB (fun h => ?_) ?_ rfl) hσ hσc hvB
  · rw [h] at hσ
    exact notMem_bot hσ
  · rw [h0, h1, mul_add] at h
    omega

/-- Finite normal pseudomanifolds are closed pseudomanifolds in the sense of
`TopComb.Pseudomanifold`. -/
theorem isClosedPseudomanifold_of_isNormalPseudomanifold (hfin : K.faces.Finite)
    (hK : IsNormalPseudomanifold K n) : IsClosedPseudomanifold K n :=
  ⟨⟨hfin, isPseudomanifold_of_isNormalPseudomanifold hK, hK.hasConnectedLinks⟩,
    (isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).2⟩

/-- For finite normal pseudomanifolds of dimension `n ≥ 3`, being a stacked sphere is equivalent to
`f_1 + C(n + 2, 2) = (n + 1) f_0`. -/
theorem isStacked_iff_faceCount_one_eq (hn : 3 ≤ n) (hfin : K.faces.Finite)
    (hK : IsNormalPseudomanifold K n) :
    IsStacked n K ↔ K.faceCount 1 + (n + 2).choose 2 = (n + 1) * K.faceCount 0 := by
  refine ⟨fun h => ?_, isStacked_of_faceCount_one_eq hn
    (isClosedPseudomanifold_of_isNormalPseudomanifold hfin hK) fun h => ?_⟩
  · have := faceCount_of_isStacked h (j := 1) (by omega)
    rwa [Nat.choose_one_right, one_mul] at this
  · obtain ⟨v, hv⟩ := hK.isConnectedComplex.1
    rw [h] at hv
    exact notMem_bot hv

/-- **The equality `h_1 = h_2`** (G. Kalai, *Rigidity and the lower bound theorem 1* (1987)). A
finite normal pseudomanifold of dimension `n ≥ 3` satisfies `h_1 = h_2` if and only if it is a
stacked sphere. -/
theorem isStacked_iff_hNumber_eq (hn : 3 ≤ n) (hfin : K.faces.Finite)
    (hK : IsNormalPseudomanifold K n) :
    IsStacked n K ↔ K.hNumber (n + 1) 2 = K.hNumber (n + 1) 1 := by
  refine ⟨hNumber_two_of_isStacked (by omega), fun h => ?_⟩
  rw [isStacked_iff_faceCount_one_eq hn hfin hK]
  rw [hNumber_two (by omega), hNumber_one (by omega)] at h
  have h3 : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
    rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, add_comm]
  rw [h3]
  zify at h ⊢
  linarith

/-- **Equality for the faces of one dimension.** Let `1 ≤ j < n` and `3 ≤ n`. A finite normal
pseudomanifold of dimension `n` satisfies `f_j + j C(n + 2, j + 1) = C(n + 1, j) f_0` if and only if
it is a stacked sphere. -/
theorem isStacked_iff_faceCount_eq (hn : 3 ≤ n) {j : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    (hfin : K.faces.Finite) (hK : IsNormalPseudomanifold K n) :
    IsStacked n K ↔
      K.faceCount j + j * (n + 2).choose (j + 1) = (n + 1).choose j * K.faceCount 0 := by
  refine ⟨fun h => faceCount_of_isStacked h hjn, fun h => ?_⟩
  rw [isStacked_iff_faceCount_one_eq hn hfin hK]
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rwa [zero_add, one_mul, Nat.choose_one_right] at h
  have h1 := mul_faceCount_zero_le (by omega) hfin (isPseudomanifold_of_isNormalPseudomanifold hK)
    (isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).2
  have h2 := two_mul_choose_mul_le hfin n j fun v hv => choose_mul_faceCount_zero_le hj0 (by omega)
    (finite_link hfin _) (hK.link_singleton (by omega) hv)
  have hB : (0 : ℤ) < 2 * (n + 1).choose j := by
    have := Nat.choose_pos (by omega : j ≤ n + 1)
    positivity
  refine le_antisymm ?_ h1
  zify at h ⊢
  have h3 : (2 * ((n + 1).choose j : ℤ)) *
      (K.faceCount 1 + (n + 3).choose 2 - (n + 2) * K.faceCount 0) ≤ 2 * (n + 1).choose j * 0 := by
    refine h2.trans (le_of_eq ?_)
    linear_combination (j + 2 : ℤ) * h
  have h4 := le_of_mul_le_mul_left h3 hB
  linarith

/-- **Equality for the number of facets.** A finite normal pseudomanifold of dimension `n ≥ 3`
satisfies `f_n + (n + 2) (n - 1) = n f_0` if and only if it is a stacked sphere. -/
theorem isStacked_iff_faceCount_facets_eq (hn : 3 ≤ n) (hfin : K.faces.Finite)
    (hK : IsNormalPseudomanifold K n) :
    IsStacked n K ↔ K.faceCount n + (n + 2) * (n - 1) = n * K.faceCount 0 := by
  refine ⟨fun h => faceCount_facets_of_isStacked (by omega) h, fun h => ?_⟩
  rw [isStacked_iff_faceCount_one_eq hn hfin hK]
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := mul_faceCount_zero_le (by omega) hfin (isPseudomanifold_of_isNormalPseudomanifold hK)
    (isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).2
  have h2 := two_mul_mul_le (n := n) hfin (by omega) fun v hv =>
    mul_faceCount_zero_le_facets (by omega)
    (finite_link hfin _) (hK.link_singleton (by omega) hv)
  have hB : (0 : ℤ) < 2 * n := by
    have : 0 < n := by omega
    positivity
  refine le_antisymm ?_ h1
  rw [Nat.add_sub_cancel] at h
  zify at h ⊢
  have h3 : (2 * (n : ℤ)) *
      (K.faceCount 1 + (n + 3).choose 2 - (n + 2) * K.faceCount 0) ≤ 2 * n * 0 := by
    refine h2.trans (le_of_eq ?_)
    linear_combination (n + 2 : ℤ) * h
  have h4 := le_of_mul_le_mul_left h3 hB
  linarith

end TopComb.Rigidity
