module

public import TopComb.Arrangement.OrlikSolomonAlgebra.ComplementRing

/-!
# Boolean and generic arrangements

A family of hyperplanes is Boolean if its linear forms are linearly independent. Then the
Orlik–Solomon algebra has no relations, and the cohomology ring of the complement is the exterior
algebra on the classes of the hyperplanes. A central arrangement in a space of dimension `r` is
generic if every set of at most `r` of the linear forms is independent. Its matroid is uniform, and
the relations of the cohomology ring are given by the sets of `r + 1` hyperplanes.

## Main results

* `booleanRingEquiv`: **the cohomology ring of the complement of a Boolean arrangement** is the
  exterior algebra, over every commutative ring.
* `isCircuit_iff_ncard_of_generic`: the circuits of the matroid of a generic arrangement are the
  sets with `r + 1` elements.
* `genericRingEquiv`: **the cohomology ring of the complement of a generic arrangement** is the
  quotient of the exterior algebra by the elements `∂ (e_{x_0} ⋯ e_{x_r})`.
* `card_nbcSets_uniform_of_lt`, `card_nbcSets_uniform`: the numbers of the nbc sets with `k`
  elements in a uniform matroid with `n` elements are `n choose k` for `k < r`, and `(n - 1) choose
  (r - 1)` for `k = r`.
* `finrank_cohomologyGroup_generic_of_lt`, `finrank_cohomologyGroup_generic`: the ranks of the
  cohomology.

## References

* P. Orlik, H. Terao, *Arrangements of Hyperplanes*, Springer, 1992, Chapters 3 and 5.
-/

@[expose] public section

noncomputable section

open Set Matroid Module

namespace TopComb.OrlikSolomon

variable {ι : Type}

/-! ### Boolean arrangements -/

section Boolean

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [Finite ι]
  {l : ι → V →ₗ[ℂ] ℂ} (R : Type) [CommRing R]

omit [FiniteDimensional ℂ V] in
/-- The ideal of the relations is zero for linearly independent forms. -/
theorem elementIdeal_eq_bot (hl : LinearIndependent ℂ l) :
    elementIdeal (linearMatroid (k := ℂ) l) R = ⊥ := by
  refine Ideal.span_eq_bot.2 ?_
  rintro a (⟨L, -, hC, -⟩ | ⟨x, hx, -⟩)
  · exact (hC.not_indep (linearMatroid_indep_iff.2 (hl.linearIndepOn _))).elim
  · exact (hx (mem_univ x)).elim

/-- **The cohomology ring of the complement of a Boolean arrangement**: for linearly independent
linear forms it is the exterior algebra on the classes of the forms. -/
def booleanRingEquiv (hl : LinearIndependent ℂ l) : ExteriorAlgebra R (ι →₀ R) ≃ₐ[R]
    CohomologyRing R (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) :=
  AlgEquiv.ofBijective (complementHom l R) (by
    have h : ⇑(complementHom l R) = toComplementRing R (fun i => hl.ne_zero i) ∘
        toElementAlgebra (linearMatroid (k := ℂ) l) R := rfl
    rw [h]
    refine (bijective_toComplementRing R _).comp ⟨?_, toElementAlgebra_surjective _ R⟩
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h1 := toElementAlgebra_eq_zero_iff.1 ha
    rwa [elementIdeal_eq_bot R hl, Ideal.mem_bot] at h1)

@[simp] theorem booleanRingEquiv_ι (hl : LinearIndependent ℂ l) (i : ι) :
    booleanRingEquiv R hl (ExteriorAlgebra.ι R (Finsupp.single i 1)) = hyperplaneClass l R i :=
  complementHom_ι l R i

end Boolean

/-! ### The nbc sets of a uniform matroid -/

section Uniform

variable {α : Type*} {M : Matroid α} {r : ℕ}

/-- The circuits of a uniform matroid. -/
theorem isCircuit_iff_ncard [Finite α] (hM : ∀ I : Set α, M.Indep I ↔ I.ncard ≤ r)
    (hE : M.E = univ) {C : Set α} : M.IsCircuit C ↔ C.ncard = r + 1 := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, Dep, hM, hE, and_iff_left (subset_univ _),
    not_le]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := (ncard_pos (toFinite C)).1 (Nat.zero_lt_of_lt h1)
    have h3 := (hM _).1 (h2 x hx)
    rw [ncard_sdiff_singleton_of_mem hx] at h3
    omega
  · intro h
    refine ⟨by omega, fun x hx => (hM _).2 ?_⟩
    rw [ncard_sdiff_singleton_of_mem hx]
    omega

/-- **The nbc sets of a uniform matroid** of rank `r`: the sets with fewer than `r` elements, and
the sets with `r` elements that contain the least element. -/
theorem isNBC_iff_of_uniform [Finite α] [LinearOrder α] (hM : ∀ I : Set α, M.Indep I ↔ I.ncard ≤ r)
    (hE : M.E = univ) {x : α} (hx : ∀ y, x ≤ y) {S : Finset α} :
    IsNBC M (S : Set α) ↔ S.card < r ∨ S.card = r ∧ x ∈ S := by
  constructor
  · intro h
    have h1 := (hM _).1 h.indep
    rw [ncard_coe_finset] at h1
    refine h1.lt_or_eq.imp_right fun h2 => ⟨h2, by_contra fun hxS => ?_⟩
    have h3 := (h.insert_isLeast (x := x) ⟨hE ▸ mem_univ x, fun y _ => hx y⟩).indep
    rw [hM, ← Finset.coe_insert, ncard_coe_finset, Finset.card_insert_of_notMem hxS] at h3
    omega
  · intro h
    refine isNBC_iff_forall_notMem_closure.2 ⟨hE ▸ subset_univ _, fun y hy => ?_⟩
    have hsub : (S : Set α) ∩ Ioi y ⊆ S := inter_subset_left
    have hI : M.Indep ((S : Set α) ∩ Ioi y) := (hM _).2 ((ncard_le_ncard hsub).trans (by
      rw [ncard_coe_finset]
      rcases h with h | h
      · exact h.le
      · exact h.1.le))
    have hyS : y ∉ (S : Set α) ∩ Ioi y := fun h => lt_irrefl y h.2
    refine (hI.notMem_closure_iff_of_notMem hyS (hE ▸ mem_univ y)).2 ((hM _).2 ?_) hy
    rw [ncard_insert_of_notMem hyS]
    rcases h with h | ⟨h, hxS⟩
    · have h2 := ncard_le_ncard hsub
      rw [ncard_coe_finset] at h2
      omega
    · have h2 : (S : Set α) ∩ Ioi y ⊂ S := by
        refine ssubset_of_subset_of_ne hsub fun h3 => ?_
        have h4 : x ∈ (S : Set α) ∩ Ioi y := h3.symm.subset hxS
        exact (hx y).not_gt h4.2
      have h3 := ncard_lt_ncard h2
      rw [ncard_coe_finset] at h3
      omega

variable [Fintype α] [LinearOrder α]

/-- The number of the nbc sets with fewer than `r` elements. -/
theorem card_nbcSets_uniform_of_lt (hM : ∀ I : Set α, M.Indep I ↔ I.ncard ≤ r) (hE : M.E = univ)
    [Nonempty α] {k : ℕ} (hk : k < r) :
    ((nbcSets M).filter fun S => S.card = k).card = (Fintype.card α).choose k := by
  classical
  obtain ⟨x, hx⟩ := Finite.exists_min (id : α → α)
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  congr 1
  ext S
  rw [Finset.mem_filter, mem_nbcSets, isNBC_iff_of_uniform hM hE hx, Finset.mem_powersetCard]
  constructor
  · exact fun h => ⟨Finset.subset_univ S, h.2⟩
  · exact fun h => ⟨.inl (h.2 ▸ hk), h.2⟩

/-- The number of the nbc sets with `r` elements. -/
theorem card_nbcSets_uniform (hM : ∀ I : Set α, M.Indep I ↔ I.ncard ≤ r + 1) (hE : M.E = univ)
    [Nonempty α] :
    ((nbcSets M).filter fun S => S.card = r + 1).card = (Fintype.card α - 1).choose r := by
  classical
  obtain ⟨x, hx⟩ := Finite.exists_min (id : α → α)
  have h1 : Fintype.card α - 1 = (Finset.univ.erase x : Finset α).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  rw [h1, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun S _ => S.erase x) (fun S _ => insert x S) (fun S hS => ?_)
    (fun S hS => ?_) (fun S hS => ?_) fun S hS => ?_
  · rw [Finset.mem_filter, mem_nbcSets, isNBC_iff_of_uniform hM hE hx] at hS
    have hxS : x ∈ S := (hS.1.resolve_left (by omega)).2
    rw [Finset.mem_powersetCard, Finset.card_erase_of_mem hxS, hS.2]
    exact ⟨Finset.erase_subset_erase x (Finset.subset_univ S), rfl⟩
  · rw [Finset.mem_powersetCard] at hS
    have hxS : x ∉ S := fun h => Finset.notMem_erase x _ (hS.1 h)
    rw [Finset.mem_filter, mem_nbcSets, isNBC_iff_of_uniform hM hE hx,
      Finset.card_insert_of_notMem hxS, hS.2]
    exact ⟨.inr ⟨rfl, Finset.mem_insert_self x S⟩, rfl⟩
  · rw [Finset.mem_filter, mem_nbcSets, isNBC_iff_of_uniform hM hE hx] at hS
    exact Finset.insert_erase (hS.1.resolve_left (by omega)).2
  · rw [Finset.mem_powersetCard] at hS
    exact Finset.erase_insert fun h => Finset.notMem_erase x _ (hS.1 h)

end Uniform

/-! ### Generic arrangements -/

section Generic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [Finite ι]
  {l : ι → V →ₗ[ℂ] ℂ}

/-- A family of linear forms is generic if every set of at most `dim V` of the forms is linearly
independent. -/
def IsGenericFamily (l : ι → V →ₗ[ℂ] ℂ) : Prop :=
  ∀ I : Set ι, I.ncard ≤ finrank ℂ V → LinearIndepOn ℂ l I

theorem IsGenericFamily.indep_iff (hl : IsGenericFamily l) (I : Set ι) :
    (linearMatroid (k := ℂ) l).Indep I ↔ I.ncard ≤ finrank ℂ V := by
  rw [linearMatroid_indep_iff]
  refine ⟨fun h => ?_, hl I⟩
  have := Fintype.ofFinite I
  have h1 := LinearIndependent.fintype_card_le_finrank h
  rwa [Subspace.dual_finrank_eq, ← Nat.card_eq_fintype_card] at h1

omit [FiniteDimensional ℂ V] [Finite ι] in
theorem IsGenericFamily.ne_zero (hl : IsGenericFamily l) (hV : finrank ℂ V ≠ 0) (i : ι) :
    l i ≠ 0 :=
  (hl {i} (by rw [ncard_singleton]; omega)).ne_zero (mem_singleton i)

/-- The circuits of a generic arrangement are the sets with `dim V + 1` elements. -/
theorem isCircuit_iff_ncard_of_generic (hl : IsGenericFamily l) {C : Set ι} :
    (linearMatroid (k := ℂ) l).IsCircuit C ↔ C.ncard = finrank ℂ V + 1 :=
  isCircuit_iff_ncard hl.indep_iff rfl

variable (R : Type) [CommRing R] (ι) in
/-- The ideal generated by the boundaries of the products of `r + 1` different generators. -/
def genericIdeal (r : ℕ) : Ideal (ExteriorAlgebra R (ι →₀ R)) :=
  Ideal.span {a | ∃ L : List ι, L.Nodup ∧ L.length = r + 1 ∧
    exteriorBoundary R ι (wedgeList R L) = a}

instance (R : Type) [CommRing R] (r : ℕ) : (genericIdeal ι R r).IsTwoSided :=
  isTwoSided_span_of_homogeneous R (by
    rintro _ ⟨L, -, -, rfl⟩
    exact ⟨_, exteriorBoundary_wedgeList_mem R L⟩)

theorem genericIdeal_eq (hl : IsGenericFamily l) (R : Type) [CommRing R] :
    genericIdeal ι R (finrank ℂ V) = elementIdeal (linearMatroid (k := ℂ) l) R := by
  classical
  refine congrArg Ideal.span (Set.ext fun a => ?_)
  have h : ∀ L : List ι, L.Nodup → ((linearMatroid (k := ℂ) l).IsCircuit {x | x ∈ L} ↔
      L.length = finrank ℂ V + 1) := fun L hL => by
    rw [isCircuit_iff_ncard_of_generic hl, ← List.coe_toFinset, ncard_coe_finset,
      List.toFinset_card_of_nodup hL]
  constructor
  · rintro ⟨L, hL, hr, rfl⟩
    exact .inl ⟨L, hL, (h L hL).2 hr, rfl⟩
  · rintro (⟨L, hL, hC, rfl⟩ | ⟨x, hx, -⟩)
    · exact ⟨L, hL, (h L hL).1 hC, rfl⟩
    · exact (hx (mem_univ x)).elim

/-- **The cohomology ring of the complement of a generic arrangement** in a space of dimension `r`:
the relations are the boundaries of the products of `r + 1` different generators. -/
def genericRingEquiv (hl : IsGenericFamily l) (hV : finrank ℂ V ≠ 0) (R : Type) [CommRing R] :
    (ExteriorAlgebra R (ι →₀ R) ⧸ genericIdeal ι R (finrank ℂ V)) ≃ₐ[R]
      CohomologyRing R (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) :=
  (Ideal.quotientEquivAlgOfEq R (genericIdeal_eq hl R)).trans
    (AlgEquiv.ofBijective _ (bijective_toComplementRing R (hl.ne_zero hV)))

@[simp] theorem genericRingEquiv_ι (hl : IsGenericFamily l) (hV : finrank ℂ V ≠ 0) (R : Type)
    [CommRing R] (i : ι) : genericRingEquiv hl hV R (Ideal.Quotient.mk _ (ExteriorAlgebra.ι R
      (Finsupp.single i 1))) = hyperplaneClass l R i :=
  toComplementRing_gen R (hl.ne_zero hV) i

variable [Nonempty ι]

/-- **The cohomology of a generic arrangement in low degrees**: the rank of `Hᵏ` is `n choose k` for
`k < dim V`. -/
theorem finrank_cohomologyGroup_generic_of_lt (hl : IsGenericFamily l) (R : Type) [CommRing R]
    [Nontrivial R] {k : ℕ} (hk : k < finrank ℂ V) : finrank R (CohomologyGroup R
      (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) k) =
        (Nat.card ι).choose k := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO (WellOrderingRel (α := ι))
  have := Fintype.ofFinite ι
  have h0 := hl.ne_zero (Nat.ne_zero_of_lt hk)
  have := loopless_linearMatroid (k := ℂ) h0
  rw [← (complementPieceEquiv R h0 k).finrank_eq, ← (elementPieceEquiv _ R k).finrank_eq,
    finrank_elementPiece, card_nbcSets_uniform_of_lt hl.indep_iff rfl hk, Nat.card_eq_fintype_card]

/-- **The cohomology of a generic arrangement in the top degree**: the rank of `Hʳ`, for
`r = dim V`, is `(n - 1) choose (r - 1)`. -/
theorem finrank_cohomologyGroup_generic (hl : IsGenericFamily l) (R : Type) [CommRing R]
    [Nontrivial R] {r : ℕ} (hr : finrank ℂ V = r + 1) : finrank R (CohomologyGroup R
      (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) (r + 1)) =
        (Nat.card ι - 1).choose r := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO (WellOrderingRel (α := ι))
  have := Fintype.ofFinite ι
  have h0 := hl.ne_zero (hr ▸ Nat.succ_ne_zero r)
  have := loopless_linearMatroid (k := ℂ) h0
  rw [← (complementPieceEquiv R h0 _).finrank_eq, ← (elementPieceEquiv _ R _).finrank_eq,
    finrank_elementPiece, card_nbcSets_uniform (hr ▸ hl.indep_iff) rfl, Nat.card_eq_fintype_card]

end Generic

end TopComb.OrlikSolomon
