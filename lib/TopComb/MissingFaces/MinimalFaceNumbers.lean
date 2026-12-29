module

public import TopComb.MissingFaces.CycleComplexes
public import TopComb.MissingFaces.FacePolynomials

/-!
# Minimal face numbers of complexes without large missing faces

Let `F` be a finite complex of dimension `d` with nonvanishing reduced homology in degree `d`, all
of whose missing faces have dimension at most `i`. Write `d + 1 = q i + r` with `r ≤ i`. Then `F`
has at least as many faces of each dimension as the join `S(i, d)` of `q` boundaries of
`i`-simplices and the boundary of an `r`-simplex, and `S(i, d)` is the only complex for which there
is equality in all dimensions.

This file has the statement for the face polynomials, `le_facePoly_and_isBoundaryJoin`; for the
numbers of the faces see `TopComb.MissingFaces.Overview`.

The proof is by induction on `d`. Every nonzero cycle may be assumed to meet the star of every small
face (`IsCycleComplex.exists_subset_forall_mem`). Let `M` be a missing face with `l + 1` elements.
For each `x ∈ M` the link of `M \ {x}` is a complex in the class of dimension `d - l`, and for a
proper subset `A` of `M` the sets `G` disjoint from `M` such that `A ∪ G` is a face contain the link
of `M \ {x}` for `x ∈ M \ A`. So the face polynomial of `F` is at least the product of those of
`∂M` and of `S(i, d - l)`, which is at least that of `S(i, d)` by `exists_boundaryPoly_mul_eq`.
-/

@[expose] public section

open Finset Polynomial TopComb.Leray

namespace TopComb.MissingFaces

variable {α R : Type*} [LinearOrder α] [CommRing R] {i n : ℕ} {F : Finset (Finset α)}

/-- The faces `G` disjoint from `M` such that `A ∪ G` is a face. -/
def sideFaces (F : Finset (Finset α)) (M A : Finset α) : Finset (Finset α) :=
  {G ∈ F | Disjoint G M ∧ A ∪ G ∈ F}

/-- The faces of `F` sorted by their intersections with a set `M` that is not a face. -/
theorem facePoly_eq_sum_sideFaces (hF : ∀ s ∈ F, ∀ t ⊆ s, t ∈ F) {M : Finset α} (hM : M ∉ F) :
    facePoly F = ∑ A ∈ M.ssubsets, X ^ #A * facePoly (sideFaces F M A) := by
  have hmaps : ∀ s ∈ F, s ∩ M ∈ M.ssubsets := fun s hs => by
    refine mem_ssubsets.mpr (inter_subset_right.ssubset_of_ne fun h => hM ?_)
    exact h ▸ hF s hs _ inter_subset_left
  rw [facePoly, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAM := (mem_ssubsets.mp hA).subset
  rw [facePoly, Finset.mul_sum]
  refine Finset.sum_bij' (fun s _ => s \ M) (fun G _ => A ∪ G) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsF, rfl⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨hF s hsF _ sdiff_subset, sdiff_disjoint, ?_⟩
    rwa [union_comm, sdiff_union_inter]
  · intro G hG
    obtain ⟨-, hd, hG⟩ := mem_filter.mp hG
    refine mem_filter.mpr ⟨hG, ?_⟩
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hd, union_empty,
      inter_eq_left.mpr hAM]
  · intro s hs
    obtain ⟨hs, rfl⟩ := mem_filter.mp hs
    rw [union_comm, sdiff_union_inter]
  · intro G hG
    obtain ⟨-, hd, hG⟩ := mem_filter.mp hG
    rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hAM, empty_union,
      sdiff_eq_self_of_disjoint hd]
  · intro s hs
    obtain ⟨hs, rfl⟩ := mem_filter.mp hs
    rw [← pow_add, add_comm, card_sdiff_add_card_inter]

/-- `F` is the join of the boundaries of the simplices with the vertex sets `B ∈ P`: the sets in
`P` are pairwise disjoint, and the faces are the sets of their elements that contain no `B ∈ P`. -/
structure IsBoundaryJoin (F P : Finset (Finset α)) : Prop where
  pairwiseDisjoint : (P : Set (Finset α)).PairwiseDisjoint id
  mem_iff : ∀ s, s ∈ F ↔ s ⊆ P.sup id ∧ ∀ B ∈ P, ¬ B ⊆ s

theorem CoeffLE.eq_and_eq {p q r : ℕ[X]} (h : CoeffLE p q) (h' : CoeffLE q r) (he : p = r) :
    p = q ∧ q = r := by
  subst he
  exact ⟨h.antisymm h', h'.antisymm h⟩

/-- **Minimal face polynomials of complexes without large missing faces.** Let `F` be a finite
complex whose faces have at most `n = q i + r` elements, `1 ≤ i`, `r ≤ i`, whose missing faces have
at most `i + 1` elements, and that has a nonzero cycle on the faces with `n` elements. Then the
coefficients of the face polynomial of `F` are at least those of the join of `q` boundaries of
simplices with `i + 1` vertices and one with `r + 1` vertices. If all of them are equal, then `F` is
such a join. -/
theorem IsCycleComplex.le_facePoly_and_isBoundaryJoin (hi : 1 ≤ i) (hF : IsCycleComplex R i n F)
    {q r : ℕ} (hr : r ≤ i) (hn : n = q * i + r) :
    CoeffLE (boundaryPoly (i + 1) ^ q * boundaryPoly (r + 1)) (facePoly F) ∧
      (boundaryPoly (i + 1) ^ q * boundaryPoly (r + 1) = facePoly F →
        ∃ P : Finset (Finset α), IsBoundaryJoin F P ∧ P.val.map card =
          Multiset.replicate q (i + 1) + if r = 0 then 0 else {r + 1}) := by
  induction n using Nat.strong_induction_on generalizing F q r with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · -- the complex whose only face is the empty set
    obtain ⟨hq, rfl⟩ : q * i = 0 ∧ r = 0 := by omega
    obtain rfl : q = 0 := (Nat.mul_eq_zero.mp hq).resolve_right (by omega)
    have h : F = {∅} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hF.empty_mem, fun s hs => ?_⟩
      exact card_eq_zero.mp (Nat.le_zero.mp (hF.card_le s hs))
    have h1 : facePoly F = 1 := by rw [h, facePoly, sum_singleton, card_empty, pow_zero]
    refine ⟨by rw [h1]; simpa using CoeffLE.refl _, fun _ => ⟨∅, ⟨by simp, fun s => ?_⟩, by simp⟩⟩
    simp [h]
  obtain ⟨T, hTF, hT, hmin⟩ := hF.exists_subset_forall_mem
  obtain ⟨M, hM, hM2⟩ := hT.exists_isMissingFace hpos.ne'
  have hMi := hT.card_le_of_isMissingFace M hM
  obtain ⟨c, hc⟩ := hT.exists_cycle
  obtain ⟨l, hl⟩ : ∃ l, #M = l + 1 := ⟨#M - 1, by omega⟩
  -- the links of the facets of the missing face
  have herase : ∀ x ∈ M, #(M.erase x) = l ∧ l ≤ n ∧
      IsCycleComplex R i (n - l) (linkFaces T (M.erase x)) := fun x hx => by
    have h1 : #(M.erase x) = l := by rw [card_erase_of_mem hx, hl, Nat.add_sub_cancel]
    obtain ⟨t, ht, hst⟩ := hmin _ (mem_coe.mp (hM.2 _ (erase_ssubset hx))) (by omega) c hc
    refine ⟨h1, ?_, h1 ▸ hT.link hc ht hst⟩
    rw [← h1, ← (hc.mem t ht).2]
    exact card_le_card hst
  have hside : ∀ x ∈ M, ∀ A ⊆ M.erase x, linkFaces T (M.erase x) ⊆ sideFaces T M A :=
    fun x hx A hA G hG => by
      have hG' := hG
      rw [hT.mem_linkFaces] at hG
      refine mem_filter.mpr ⟨(mem_filter.mp hG').1, ?_, ?_⟩
      · rw [← insert_erase hx, disjoint_insert_right]
        refine ⟨fun hxG => hM.1 (mem_coe.mpr (hT.subset_mem _ hG.2 _ fun y hy => ?_)), hG.1⟩
        rcases eq_or_ne y x with rfl | hne
        · exact mem_union_left _ hxG
        · exact mem_union_right _ (mem_erase.mpr ⟨hne, hy⟩)
      · exact hT.subset_mem _ hG.2 _ (union_subset (hA.trans subset_union_right) subset_union_left)
  obtain ⟨x₀, hx₀⟩ : M.Nonempty := card_pos.mp (by omega)
  obtain ⟨-, hln, -⟩ := herase x₀ hx₀
  obtain ⟨q', r', ρ, hr', hnl, hρ, hρ0⟩ :=
    exists_boundaryPoly_mul_eq (q := q) (r := r) (l := l) hr (by omega) (by omega) (by omega)
  have IH := fun x hx => ih (n - l) (by omega) (herase x hx).2.2 (q := q') (r := r') hr' (by omega)
  set S' := boundaryPoly (i + 1) ^ q' * boundaryPoly (r' + 1) with hS'
  set S := boundaryPoly (i + 1) ^ q * boundaryPoly (r + 1) with hS
  -- the comparison for a proper subset of the missing face
  have hsub : ∀ A ∈ M.ssubsets, ∃ x ∈ M, A ⊆ M.erase x := fun A hA => by
    obtain ⟨x, hx, hxA⟩ := exists_of_ssubset (mem_ssubsets.mp hA)
    exact ⟨x, hx, subset_erase.mpr ⟨(mem_ssubsets.mp hA).subset, hxA⟩⟩
  have hsideLE : ∀ A ∈ M.ssubsets, CoeffLE S' (facePoly (sideFaces T M A)) := fun A hA => by
    obtain ⟨x, hx, hA⟩ := hsub A hA
    exact (IH x hx).1.trans (facePoly_mono (hside x hx A hA))
  have hprod : boundaryPoly (l + 1) * S' = ∑ A ∈ M.ssubsets, X ^ #A * S' := by
    rw [← sum_mul, sum_ssubsets, hl]
  have h1 : CoeffLE S (boundaryPoly (l + 1) * S') := hρ ▸ coeffLE_add_right S ρ
  have h2 : CoeffLE (boundaryPoly (l + 1) * S') (facePoly T) := by
    rw [hprod, facePoly_eq_sum_sideFaces hT.subset_mem hM.1]
    exact CoeffLE.sum fun A hA => (hsideLE A hA).mul_left _
  have h3 : CoeffLE (facePoly T) (facePoly F) := facePoly_mono hTF
  refine ⟨h1.trans (h2.trans h3), fun he => ?_⟩
  obtain ⟨e1, e2⟩ := h1.eq_and_eq (h2.trans h3) he
  obtain ⟨e2, e3⟩ := h2.eq_and_eq h3 e2
  obtain rfl : T = F := eq_of_facePoly_eq hTF e3
  -- all links have the minimal face numbers
  have hsideEq : ∀ A ∈ M.ssubsets, S' = facePoly (sideFaces T M A) := fun A hA => by
    rw [hprod, facePoly_eq_sum_sideFaces hT.subset_mem hM.1] at e2
    have := eq_of_sum_eq_sum (fun A hA => (hsideLE A hA).mul_left _) e2 A hA
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) this
  have hlinkEq : ∀ x ∈ M, ∀ A ⊆ M.erase x, linkFaces T (M.erase x) = sideFaces T M A ∧
      S' = facePoly (linkFaces T (M.erase x)) := fun x hx A hA => by
    have hle := facePoly_mono (hside x hx A hA)
    have hA' : A ∈ M.ssubsets := mem_ssubsets.mpr (hA.trans_ssubset (erase_ssubset hx))
    obtain ⟨h4, h5⟩ := (IH x hx).1.eq_and_eq hle (hsideEq A hA')
    exact ⟨eq_of_facePoly_eq (hside x hx A hA) h5, h4⟩
  have hsideEq' : ∀ A ∈ M.ssubsets, sideFaces T M A = linkFaces T (M.erase x₀) := fun A hA => by
    obtain ⟨x, hx, hA⟩ := hsub A hA
    rw [← (hlinkEq x hx A hA).1, (hlinkEq x hx ∅ (empty_subset _)).1,
      (hlinkEq x₀ hx₀ ∅ (empty_subset _)).1]
  obtain ⟨P, hP, hPcard⟩ := (IH x₀ hx₀).2 (hlinkEq x₀ hx₀ ∅ (empty_subset _)).2
  have hρ' : ρ = 0 := by
    rw [hρ] at e1
    exact add_eq_left.mp e1.symm
  have hB2 : ∀ B ∈ P, 2 ≤ #B := fun B hB => by
    have : #B ∈ P.val.map card := Multiset.mem_map_of_mem _ hB
    rw [hPcard, Multiset.mem_add] at this
    rcases this with h | h
    · rw [Multiset.eq_of_mem_replicate h]
      omega
    · split_ifs at h with h0
      · simp at h
      · rw [Multiset.mem_singleton.mp h]
        omega
  -- the missing face is disjoint from the other blocks
  have hdisj : ∀ B ∈ P, Disjoint B M := fun B hB => disjoint_left.mpr fun b hb hbM => by
    have h : ({b} : Finset α) ∈ linkFaces T (M.erase x₀) := by
      rw [hP.mem_iff]
      refine ⟨singleton_subset_iff.mpr (mem_sup.mpr ⟨B, hB, hb⟩), fun B' hB' h => ?_⟩
      have := card_le_card h
      have := hB2 B' hB'
      rw [card_singleton] at *
      omega
    rw [← hsideEq' ∅ (mem_ssubsets.mpr (empty_ssubset.mpr ⟨x₀, hx₀⟩))] at h
    exact disjoint_singleton_left.mp (mem_filter.mp h).2.1 hbM
  have hMP : M ∉ P := fun h => by
    have := hdisj M h
    rw [disjoint_self_iff_empty] at this
    exact (this ▸ notMem_empty x₀) hx₀
  refine ⟨insert M P, ⟨?_, fun s => ?_⟩, ?_⟩
  · rw [coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hP.pairwiseDisjoint, fun B hB _ => (hdisj B hB).symm⟩
  · rw [sup_insert, id_eq, forall_mem_insert]
    have hPM : ∀ {G : Finset α}, G ⊆ P.sup id → Disjoint G M := fun hG =>
      (Finset.disjoint_sup_left.mpr hdisj).mono_left hG
    have hsplit : s ∩ M ∪ s \ M = s := by rw [union_comm, sdiff_union_inter]
    constructor
    · intro hs
      have hMs : ¬ M ⊆ s := fun h => hM.1 (mem_coe.mpr (hT.subset_mem s hs M h))
      have hA : s ∩ M ∈ M.ssubsets :=
        mem_ssubsets.mpr (inter_subset_right.ssubset_of_ne fun h => hMs (inter_eq_right.mp h))
      have h : s \ M ∈ linkFaces T (M.erase x₀) := by
        rw [← hsideEq' _ hA]
        exact mem_filter.mpr ⟨hT.subset_mem s hs _ sdiff_subset, sdiff_disjoint, hsplit.symm ▸ hs⟩
      rw [hP.mem_iff] at h
      refine ⟨?_, hMs, fun B hB hBs => h.2 B hB (subset_sdiff.mpr ⟨hBs, hdisj B hB⟩)⟩
      rw [← hsplit]
      exact union_subset_union inter_subset_right h.1
    · rintro ⟨hs, hMs, hB⟩
      have hA : s ∩ M ∈ M.ssubsets :=
        mem_ssubsets.mpr (inter_subset_right.ssubset_of_ne fun h => hMs (inter_eq_right.mp h))
      have h : s \ M ∈ linkFaces T (M.erase x₀) := by
        rw [hP.mem_iff]
        refine ⟨fun y hy => ?_, fun B hB' h => hB B hB' (h.trans sdiff_subset)⟩
        exact (mem_union.mp (hs (mem_sdiff.mp hy).1)).resolve_left (mem_sdiff.mp hy).2
      rw [← hsideEq' _ hA] at h
      exact hsplit ▸ (mem_filter.mp h).2.2
  · rw [insert_val_of_notMem hMP, Multiset.map_cons, hPcard, hl]
    rcases hρ0 hρ' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_left rfl, add_zero, ite_eq_right (by omega), ← Multiset.singleton_add,
        add_comm]
    · rw [Multiset.replicate_succ, Multiset.cons_add]

end TopComb.MissingFaces
