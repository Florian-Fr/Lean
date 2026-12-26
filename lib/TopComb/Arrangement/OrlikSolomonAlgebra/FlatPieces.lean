module

public import TopComb.Arrangement.OrlikSolomonAlgebra.NbcBasis
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# The decomposition of the Orlik–Solomon algebra by flats

Let `M` be a finite matroid and `R` a commutative ring. For a flat `F` of `M` let `A_F` be the
submodule of the Orlik–Solomon algebra that is spanned by the products of the generators of the
lists of elements with the closure `F`. The algebra is the direct sum of the modules `A_F`, and the
product of `A_F` and `A_G` is contained in `A_H` for the join `H` of `F` and `G`. In the cohomology
of the complement of an arrangement this is the decomposition of E. Brieskorn.

## Main definitions and results

* `flatPiece M R F`: the submodule `A_F`.
* `mul_mem_flatPiece`: the products.
* `isInternal_flatPiece`: **the algebra is the direct sum of the modules `A_F`.**
* `elementPiece_eq_iSup_flatPiece`: the part of degree `k` is the sum of the modules `A_F` for the
  flats of rank `k`.
* `flatBasis`: **the products of the generators for the nbc sets with the closure `F` are a basis of
  `A_F`.**
* `mu_eq_card_nbcSets`: the number of these nbc sets is `|μ(0̂, F)|`, for the Möbius function of the
  lattice of flats; `natAbs_mu_eq_finrank`: this is the rank of `A_F`.

## References

* E. Brieskorn, *Sur les groupes de tresses (d'après V. I. Arnol'd)*, Séminaire Bourbaki 1971/72,
  exposé 401, Lecture Notes in Math. 317, Springer, 1973, 21–44.
* P. Orlik, L. Solomon, *Combinatorics and topology of complements of hyperplanes*, Invent. Math. 56
  (1980), 167–189.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368.
-/

@[expose] public section

open Set Matroid Module

namespace TopComb.OrlikSolomon

variable {α : Type*} (M : Matroid α) (R : Type*) [CommRing R]

/-- **The part of the Orlik–Solomon algebra for a flat `F`**: the submodule spanned by the products
of the generators of the lists of elements with the closure `F`. -/
noncomputable def flatPiece (F : Set α) : Submodule R (ElementAlgebra M R) :=
  Submodule.span R (mono M R '' {l : List α | M.closure {x | x ∈ l} = F})

variable {M}

theorem mono_mem_flatPiece (l : List α) : mono M R l ∈ flatPiece M R (M.closure {x | x ∈ l}) :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

variable {R}

/-- **The product of the parts for two flats** is contained in the part for the join. -/
theorem mul_mem_flatPiece {F G : Set α} {a b : ElementAlgebra M R} (ha : a ∈ flatPiece M R F)
    (hb : b ∈ flatPiece M R G) : a * b ∈ flatPiece M R (M.closure (F ∪ G)) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, rfl, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨l', rfl, rfl⟩ := hb
      rw [← mono_append, closure_closure_union_closure_eq_closure_union]
      have h : {x | x ∈ l} ∪ {x | x ∈ l'} = {x | x ∈ l ++ l'} := by
        ext x
        simp
      rw [h]
      exact mono_mem_flatPiece R _
    | zero => rw [mul_zero]; exact zero_mem _
    | add b b' _ _ hb hb' => rw [mul_add]; exact add_mem hb hb'
    | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hb
  | zero => rw [zero_mul]; exact zero_mem _
  | add a a' _ _ ha ha' => rw [add_mul]; exact add_mem ha ha'
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

section Order

variable [LinearOrder α] [M.Finite]

/-- The part for a flat is spanned by the products for the nbc sets with this closure. -/
theorem flatPiece_eq_span (F : Set α) : flatPiece M R F =
    Submodule.span R (nbcMono M R '' {S | IsNBC M (S : Set α) ∧ M.closure S = F}) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, hl, rfl⟩
    refine Submodule.span_mono (image_mono fun S hS => ?_) (mono_mem_span_nbcMono (M := M) R l)
    exact ⟨hS.1, hS.2.2.trans hl⟩
  · rintro _ ⟨S, hS, rfl⟩
    have h : {x | x ∈ S.sort} = (S : Set α) := by
      ext x
      simp
    refine Submodule.subset_span ⟨S.sort, ?_, rfl⟩
    rw [mem_ofPred_eq, h, hS.2]

variable (M) in
/-- The nbc sets with a given closure. -/
noncomputable def nbcSetsOver (F : Set α) : Finset (Finset α) :=
  open Classical in (nbcSets M).filter fun S => M.closure S = F

theorem mem_nbcSetsOver {F : Set α} {S : Finset α} :
    S ∈ nbcSetsOver M F ↔ IsNBC M (S : Set α) ∧ M.closure S = F := by
  classical
  rw [nbcSetsOver, Finset.mem_filter, mem_nbcSets]

variable (R) in
/-- **The basis of the part for a flat** `F`: the products of the generators for the nbc sets with
the closure `F`. -/
noncomputable def flatBasis [M.Loopless] (F : Set α) :
    Basis (nbcSetsOver M F) R (flatPiece M R F) :=
  Basis.mk (v := fun S : nbcSetsOver M F => (⟨nbcMono M R S.1, by
      rw [flatPiece_eq_span]
      exact Submodule.subset_span ⟨S.1, mem_nbcSetsOver.1 S.2, rfl⟩⟩ : flatPiece M R F))
    (LinearIndependent.of_comp (flatPiece M R F).subtype
      ((linearIndependent_nbcMono (M := M) R).comp (fun S : nbcSetsOver M F =>
        (⟨S.1, mem_nbcSets.2 (mem_nbcSetsOver.1 S.2).1⟩ : nbcSets M)) fun S T h =>
          Subtype.ext (congrArg (fun S : nbcSets M => S.1) h)))
    (by
      rw [← Submodule.map_le_map_iff_of_injective (flatPiece M R F).subtype_injective,
        Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← range_comp]
      conv_lhs => rw [flatPiece_eq_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨S, hS, rfl⟩
      exact ⟨⟨S, mem_nbcSetsOver.2 hS⟩, rfl⟩)

theorem finrank_flatPiece [Nontrivial R] [M.Loopless] (F : Set α) :
    finrank R (flatPiece M R F) = (nbcSetsOver M F).card := by
  rw [finrank_eq_card_basis (flatBasis R F), Fintype.card_coe]

end Order

/-! ### The direct sum -/

section Internal

variable [M.Finite] [M.Loopless]

variable (M R) in
/-- **The decomposition of the Orlik–Solomon algebra by flats** (E. Brieskorn; P. Orlik and
L. Solomon): the algebra is the direct sum of the parts for the flats of the matroid. -/
theorem isInternal_flatPiece [DecidableEq {F : Set α // M.IsFlat F}] :
    DirectSum.IsInternal fun F : {F : Set α // M.IsFlat F} => flatPiece M R F.1 := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO (WellOrderingRel (α := α))
  have key : ∀ F : Set α, flatPiece M R F = Submodule.span R ((fun S : nbcSets M =>
      nbcMono M R S.1) '' {S | M.closure S.1 = F}) := fun F => by
    rw [flatPiece_eq_span]
    congr 1
    ext a
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨⟨S, mem_nbcSets.2 hS.1⟩, hS.2, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨S.1, ⟨mem_nbcSets.1 S.2, hS⟩, rfl⟩
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun F => ?_) ?_
  · have h1 : ⨆ G, ⨆ (_ : G ≠ F), flatPiece M R G.1 ≤ Submodule.span R ((fun S : nbcSets M =>
        nbcMono M R S.1) '' {S | M.closure S.1 ≠ F.1}) := by
      refine iSup₂_le fun G hG => ?_
      rw [key]
      refine Submodule.span_mono (image_mono fun S hS => ?_)
      exact fun h => hG (Subtype.ext (hS.symm.trans h))
    refine Disjoint.mono_right h1 ?_
    change Disjoint (flatPiece M R F.1) _
    rw [key]
    refine (linearIndependent_nbcMono (M := M) R).disjoint_span_image ?_
    exact Set.disjoint_left.2 fun S hS hS' => hS' hS
  · refine top_le_iff.1 ((top_le_span_nbcMono R (M := M)).trans (Submodule.span_le.2 ?_))
    rintro _ ⟨S, rfl⟩
    refine Submodule.mem_iSup_of_mem (⟨M.closure S.1, M.isFlat_closure _⟩ :
      {F : Set α // M.IsFlat F}) ?_
    rw [key]
    exact Submodule.subset_span ⟨S, rfl, rfl⟩

omit [M.Loopless] in
/-- **The part of degree `k` is the sum of the parts for the flats of rank `k`.** -/
theorem elementPiece_eq_iSup_flatPiece (k : ℕ) : elementPiece M R k =
    ⨆ F : {F : Set α // M.IsFlat F ∧ M.eRk F = k}, flatPiece M R F.1 := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO (WellOrderingRel (α := α))
  have hrk : ∀ S : Finset α, IsNBC M (S : Set α) → M.eRk (M.closure S) = S.card := fun S hS => by
    rw [eRk_closure_eq, hS.indep.eRk_eq_encard, encard_coe_eq_coe_finsetCard]
  refine le_antisymm ?_ (iSup_le fun F => ?_)
  · rw [elementPiece_eq_span, Submodule.span_le]
    rintro _ ⟨S, ⟨hS, hk⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem (⟨M.closure S, M.isFlat_closure _, by rw [hrk S hS, hk]⟩ :
      {F : Set α // M.IsFlat F ∧ M.eRk F = k}) ?_
    rw [flatPiece_eq_span]
    exact Submodule.subset_span ⟨S, ⟨hS, rfl⟩, rfl⟩
  · rw [flatPiece_eq_span, elementPiece_eq_span]
    refine Submodule.span_mono (image_mono fun S hS => ⟨hS.1, ?_⟩)
    have h := hrk S hS.1
    rw [hS.2, F.2.2] at h
    exact_mod_cast h.symm

end Internal

/-! ### The Möbius function -/

section Moebius

variable [LinearOrder α] [M.Finite] {x : α}

omit [M.Finite] in
/-- The least element of a flat may be added to an nbc set in the flat. -/
theorem _root_.TopComb.IsNBC.insert_isLeast_flat {S F : Set α} (hS : IsNBC M S) (hF : M.IsFlat F)
    (hSF : S ⊆ F)
    (hx : IsLeast F x) : IsNBC M (insert x S) := by
  refine isNBC_iff_forall_notMem_closure.2
    ⟨insert_subset (hF.subset_ground hx.1) hS.1, fun y hy => ?_⟩
  have hyF : y ∈ F := by
    rw [← hF.closure]
    exact M.closure_subset_closure (inter_subset_left.trans (insert_subset hx.1 hSF)) hy
  rw [insert_inter_of_notMem fun h' => (hx.2 hyF).not_gt h'] at hy
  exact hS.notMem_closure y hy

/-- The alternating sum over the nbc sets in a nonempty flat vanishes. -/
theorem sum_nbcSets_subset_eq_zero {F : Set α} (hF : M.IsFlat F) (hne : F.Nonempty)
    [DecidablePred fun S : Finset α => (S : Set α) ⊆ F] :
    ∑ S ∈ (nbcSets M).filter (fun S : Finset α => (S : Set α) ⊆ F), (-1 : ℤ) ^ S.card = 0 := by
  classical
  obtain ⟨x, hx⟩ := exists_isLeast_of_finite (M.ground_finite.subset hF.subset_ground) hne
  refine Finset.sum_involution (fun S _ => if x ∈ S then S.erase x else insert x S)
    (fun S hS => ?_) (fun S hS _ h => ?_) (fun S hS => ?_) fun S hS => ?_
  · by_cases hxS : x ∈ S
    · rw [ite_eq_left hxS, ← Finset.card_erase_add_one hxS, pow_succ]
      ring
    · rw [ite_eq_right hxS, Finset.card_insert_of_notMem hxS, pow_succ]
      ring
  · by_cases hxS : x ∈ S
    · rw [ite_eq_left hxS] at h
      exact Finset.erase_ne_self.2 hxS h
    · rw [ite_eq_right hxS] at h
      exact hxS (h ▸ Finset.mem_insert_self x S)
  · obtain ⟨hS, hSF⟩ := Finset.mem_filter.1 hS
    rw [mem_nbcSets] at hS
    by_cases hxS : x ∈ S
    · rw [ite_eq_left hxS, Finset.mem_filter, mem_nbcSets]
      have h : ((S.erase x : Finset α) : Set α) ⊆ S := Finset.coe_subset.2 (Finset.erase_subset x S)
      exact ⟨hS.subset h, h.trans hSF⟩
    · rw [ite_eq_right hxS, Finset.mem_filter, mem_nbcSets, Finset.coe_insert]
      exact ⟨hS.insert_isLeast_flat hF hSF hx, insert_subset hx.1 hSF⟩
  · by_cases hxS : x ∈ S
    · simp [hxS]
    · simp [hxS]

open IncidenceAlgebra in
/-- **The Möbius function of the lattice of flats counts nbc sets** (G.-C. Rota): `μ(0̂, F)` is
`(-1) ^ r(F)` times the number of the nbc sets with the closure `F`. -/
theorem mu_eq_card_nbcSets [M.Loopless] [LocallyFiniteOrder {F : Set α // M.IsFlat F}]
    [DecidableEq {F : Set α // M.IsFlat F}] (F : {F : Set α // M.IsFlat F}) :
    mu ℤ (⟨M.closure ∅, M.isFlat_closure ∅⟩ : {F : Set α // M.IsFlat F}) F =
      (-1) ^ (M.eRk F.1).toNat * (nbcSetsOver M F.1).card := by
  classical
  have hfin : Finite {F : Set α // M.IsFlat F} :=
    Finite.to_subtype (s := {F | M.IsFlat F})
      (M.ground_finite.finite_subsets.subset fun F hF => IsFlat.subset_ground hF)
  let O : {F : Set α // M.IsFlat F} := ⟨M.closure ∅, M.isFlat_closure ∅⟩
  have hO : O.1 = ∅ := M.loops_eq_empty
  have hOle : ∀ G, O ≤ G := fun G => by
    change O.1 ⊆ G.1
    rw [hO]
    exact empty_subset _
  -- the alternating sum over the nbc sets with a given closure
  have hsum : ∀ G : {F : Set α // M.IsFlat F}, ∑ S ∈ nbcSetsOver M G.1, (-1 : ℤ) ^ S.card =
      (-1) ^ (M.eRk G.1).toNat * (nbcSetsOver M G.1).card := fun G => by
    have h : ∀ S ∈ nbcSetsOver M G.1, (-1 : ℤ) ^ S.card = (-1) ^ (M.eRk G.1).toNat := fun S hS => by
      obtain ⟨hS, hG⟩ := mem_nbcSetsOver.1 hS
      rw [← hG, eRk_closure_eq, hS.indep.eRk_eq_encard, encard_coe_eq_coe_finsetCard,
        ENat.toNat_natCast]
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hsum]
  change mu ℤ O F = _
  induction F using WellFoundedLT.induction with
  | ind F ih =>
  rcases eq_or_ne O F with rfl | hne
  · have h : nbcSetsOver M O.1 = {∅} := by
      ext S
      rw [mem_nbcSetsOver, Finset.mem_singleton]
      constructor
      · rintro ⟨hS, h⟩
        have h1 := M.subset_closure S hS.subset_ground
        rw [h, hO] at h1
        exact Finset.coe_eq_empty.1 (subset_empty_iff.1 h1)
      · rintro rfl
        rw [Finset.coe_empty]
        exact ⟨isNBC_empty_iff.2 inferInstance, rfl⟩
    rw [mu_self, h, Finset.sum_singleton, Finset.card_empty, pow_zero]
  · have hFne : F.1.Nonempty := by
      rw [nonempty_iff_ne_empty]
      exact fun h => hne (Subtype.ext (hO.trans h.symm))
    have h1 := sum_nbcSets_subset_eq_zero F.2 hFne
    have h2 : (nbcSets M).filter (fun S : Finset α => (S : Set α) ⊆ F.1) =
        (Finset.Icc O F).biUnion fun G => nbcSetsOver M G.1 := by
      ext S
      rw [Finset.mem_filter, mem_nbcSets, Finset.mem_biUnion]
      constructor
      · rintro ⟨hS, hSF⟩
        refine ⟨⟨M.closure S, M.isFlat_closure _⟩, Finset.mem_Icc.2 ⟨hOle _, ?_⟩,
          mem_nbcSetsOver.2 ⟨hS, rfl⟩⟩
        exact (M.closure_subset_closure hSF).trans F.2.closure.subset
      · rintro ⟨G, hG, hS⟩
        obtain ⟨hS, h⟩ := mem_nbcSetsOver.1 hS
        refine ⟨hS, (M.subset_closure S hS.subset_ground).trans ?_⟩
        rw [h]
        exact (Finset.mem_Icc.1 hG).2
    rw [h2, Finset.sum_biUnion fun G _ G' _ hGG' => Finset.disjoint_left.2 fun S hS hS' =>
        hGG' (Subtype.ext ((mem_nbcSetsOver.1 hS).2.symm.trans (mem_nbcSetsOver.1 hS').2)),
      ← Finset.insert_right_Ico (hOle F), Finset.sum_insert (by simp)] at h1
    rw [mu_eq_neg_sum_Ico_of_ne hne, eq_comm, ← add_eq_zero_iff_eq_neg, ← h1]
    congr 1
    exact Finset.sum_congr rfl fun G hG => ih G (Finset.mem_Ico.1 hG).2

open IncidenceAlgebra in
/-- **The rank of the part for a flat** `F` is `|μ(0̂, F)|`. -/
theorem natAbs_mu_eq_finrank [Nontrivial R] [M.Loopless]
    [LocallyFiniteOrder {F : Set α // M.IsFlat F}] [DecidableEq {F : Set α // M.IsFlat F}]
    (F : {F : Set α // M.IsFlat F}) :
    (mu ℤ (⟨M.closure ∅, M.isFlat_closure ∅⟩ : {F : Set α // M.IsFlat F}) F).natAbs =
      finrank R (flatPiece M R F.1) := by
  rw [mu_eq_card_nbcSets, finrank_flatPiece, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast]

end Moebius

end TopComb.OrlikSolomon
