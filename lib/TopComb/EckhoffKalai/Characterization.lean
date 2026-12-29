module

public import TopComb.EckhoffKalai.ColexLevels
public import TopComb.EckhoffKalai.LerayFaceNumbers

/-!
# The numbers of faces of nerves of convex sets

**The theorem of Eckhoff and Kalai.** Let `F m` be the number of subfamilies of `m` sets with a
common point of a finite family of convex sets in `ℝ^d`. The sequences `F` that arise are
characterized by the conditions of Eckhoff (`TopComb.EckhoffKalai.IsEckhoffVector`), and the
`d`-collapsible and the `d`-Leray complexes have the same numbers of faces.

* `TopComb.EckhoffKalai.exists_convex_family`: a family of nonempty compact convex sets for given
  numbers (sufficiency).
* `TopComb.EckhoffKalai.isEckhoffVector_of_convex`: the conditions hold for every finite family of
  convex sets (necessity).
* `TopComb.EckhoffKalai.isEckhoffVector_tfae`: **the characterization**.

The necessity follows from Wegner's theorem, by which nerves of convex sets are `d`-collapsible and
so `d`-Leray, from Alexander duality, and from Macaulay's theorem on the h-vectors of Cohen–Macaulay
complexes. For the sufficiency the sets are intersections of boxes with slabs around hyperplanes in
general position (`TopComb.EckhoffKalai.slabSet`).

## References

* G. Kalai, *Characterization of f-vectors of families of convex sets in `ℝ^d`, Part I: Necessity
  of Eckhoff's conditions*, Israel J. Math. 48 (1984), 175–195.
* G. Kalai, *Characterization of f-vectors of families of convex sets in `ℝ^d`, Part II: Sufficiency
  of Eckhoff's conditions*, J. Combin. Theory Ser. A 41 (1986), 167–188.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 8.1.
-/

@[expose] public section

open Finset Module TopComb.SetChain TopComb.Leray TopComb.AlgebraicShifting

namespace TopComb.EckhoffKalai

/-- The nonempty sets of a sequence, of which only finitely many are nonempty, form a finite family
with the same numbers of subfamilies with a common point. -/
theorem exists_fin_family {X : Type*} {C : ℕ → Set X} (hC : {i | (C i).Nonempty}.Finite) :
    ∃ (n : ℕ) (e : Fin n → ℕ), (∀ i, (C (e i)).Nonempty) ∧ ∀ m,
      {s : Finset (Fin n) | #s = m ∧ (⋂ i ∈ s, C (e i)).Nonempty}.ncard =
        {U : Finset ℕ | (⋂ i ∈ U, C i).Nonempty ∧ #U = m}.ncard := by
  classical
  have := hC.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {i | (C i).Nonempty}
  let f : Fin n ↪ ℕ := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨n, f, fun i => (e.symm i).2, fun m => ?_⟩
  rw [← Set.ncard_image_of_injective _ (map_injective f)]
  congr 1
  have hinter : ∀ s : Finset (Fin n), ⋂ i ∈ s.map f, C i = ⋂ i ∈ s, C (f i) := fun s => by
    simp only [mem_map, Set.iInter_exists, Set.biInter_and', Set.iInter_iInter_eq_right]
  ext U
  constructor
  · rintro ⟨s, ⟨hs, hne⟩, rfl⟩
    exact ⟨by rwa [hinter], by rw [card_map, hs]⟩
  · rintro ⟨hne, hU⟩
    have hsub : U ⊆ univ.map f := fun i hi => by
      have h1 : (C i).Nonempty := hne.mono (Set.iInter₂_subset i hi)
      exact mem_map.2 ⟨e ⟨i, h1⟩, mem_univ _, by simp [f]⟩
    obtain ⟨s, -, rfl⟩ := subset_map_iff.1 hsub
    exact ⟨s, ⟨by rwa [card_map] at hU, by rwa [hinter] at hne⟩, rfl⟩

variable {N d : ℕ} {F : ℕ → ℕ}

/-- **The sufficiency of Eckhoff's conditions.** If the numbers `F m`, where `F m = 0` for `m ≥ N`,
satisfy the conditions of Eckhoff, then there is a finite family of nonempty compact convex sets in
`ℝ^d` with `F m` subfamilies of `m` sets with a common point, for all `m`. -/
theorem exists_convex_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hF : ∀ m, N ≤ m → F m = 0)
    (h : IsEckhoffVector N (finrank ℝ E) F) :
    ∃ (n : ℕ) (U : Fin n → Set E),
      (∀ i, Convex ℝ (U i) ∧ IsCompact (U i) ∧ (U i).Nonempty) ∧
        ∀ m, {s : Finset (Fin n) | #s = m ∧ (⋂ i ∈ s, U i).Nonempty}.ncard = F m := by
  classical
  obtain ⟨h0, hKK, a, ha⟩ := (isEckhoffVector_iff_exists_isLevelSequence hF).1 h
  set d := finrank ℝ E with hd
  have hsys := isLevelSystem_colex h0 hKK ha.zero ha.add_le
  obtain ⟨M, hM⟩ := ha.eventually_zero
  have hempty : ∀ s, M ≤ s → colexLevel d a s = ∅ := fun s hs => by
    rw [colexLevel, hM (s + 1) (by omega), colexSegment_zero_right, image_empty]
  -- a common bound for the numbers of members
  obtain ⟨B, hB⟩ : ∃ B, ∀ k ≤ d, #(colexSegment k (F k)) ≤ B :=
    ⟨(range (d + 1)).sup fun k => #(colexSegment k (F k)), fun k hk =>
      le_sup (f := fun k => #(colexSegment k (F k))) (mem_range.2 (Nat.lt_succ_iff.2 hk))⟩
  have hiff := slabSet_inter_nonempty_iff hsys hB
  let L : (Fin d → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun, hd])
  let C : ℕ → Set E := fun i =>
    L '' slabSet d (growth d B) (fun k => colexSegment k (F k)) (colexLevel d a) i
  have hC : ∀ U : Finset ℕ, (⋂ i ∈ U, C i).Nonempty ↔
      IsLevelFace d (fun k => colexSegment k (F k)) (colexLevel d a) U := fun U => by
    rw [← hiff U, ← Set.image_nonempty (f := L), Set.image_iInter₂ L.bijective]
  have hfin : {i | (C i).Nonempty}.Finite := by
    refine ((finite_toSet ((colexSegment 1 (F 1)).biUnion id)).union
      (Set.finite_lt_nat M)).subset fun i (hi : (C i).Nonempty) => ?_
    have h1 : (⋂ j ∈ ({i} : Finset ℕ), C j).Nonempty := by
      simpa only [mem_singleton, Set.iInter_iInter_eq_left] using hi
    rcases (hC _).1 h1 with ⟨-, h2⟩ | ⟨h2, T, hT, hTd, hTA⟩
    · rw [card_singleton] at h2
      exact .inl (mem_coe.2 (mem_biUnion.2 ⟨_, h2, mem_singleton_self i⟩))
    · refine .inr (show i < M from not_le.1 fun hMi => ?_)
      rw [card_singleton] at h2
      have h3 : T = ∅ := card_eq_zero.1 (by omega)
      have h4 := hTA i (by rw [h3, sdiff_empty]; exact mem_singleton_self i)
      rw [hempty i hMi] at h4
      exact notMem_empty _ h4
  obtain ⟨n, e, hne, hcount⟩ := exists_fin_family hfin
  refine ⟨n, fun i => C (e i), fun i => ⟨?_, ?_, hne i⟩, fun m => ?_⟩
  · exact (convex_slabSet _).linear_image L.toLinearMap
  · exact (isCompact_slabSet _).image L.continuous
  · rw [hcount]
    simp only [hC]
    rcases Nat.lt_or_ge d m with hm | hm
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show d.succ + r = d + 1 + r from rfl, ncard_isLevelFace_of_lt hsys hempty,
        ha.eq_sum M hM]
      refine sum_congr rfl fun s _ => ?_
      rw [card_colexLevel]
      intro hd0 j
      have hanti : Antitone a := antitone_nat_of_succ_le fun j =>
        (Nat.le_add_right _ _).trans (ha.add_le j)
      exact (hanti (Nat.zero_le j)).trans (by rw [ha.zero, hd0, h0])
    · rw [ncard_isLevelFace_of_le hsys hm]
      exact card_colexSegment fun hm0 => by rw [hm0, h0]

/-- **The necessity of Eckhoff's conditions** for finite families of convex sets in a real vector
space of dimension `d`. -/
theorem isEckhoffVector_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i))
    (hN : ∀ m, N ≤ m → {s : Finset ι | #s = m ∧ (⋂ i ∈ s, U i).Nonempty}.ncard = 0) :
    IsEckhoffVector N (finrank ℝ E) fun m =>
      {s : Finset ι | #s = m ∧ (⋂ i ∈ s, U i).Nonempty}.ncard := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨o⟩ := exists_linearOrder ι
  have h1 : ∀ m, {s : Finset ι | #s = m ∧ (⋂ i ∈ s, U i).Nonempty} = faces (nerveFaces U) m :=
    fun m => by
      ext s
      exact and_comm
  simp only [h1] at hN ⊢
  exact isEckhoffVector_of_isLeray (k := ℚ) (isLowerSet_nerveFaces U) ⟨∅, 0, by simp⟩
    (isLeray_nerveFaces_of_convex ℚ hU) hN

/-- **The theorem of Eckhoff and Kalai.** Let `F m`, `m ≥ 0`, be numbers with `F m = 0` for `m ≥
N`, let `E` be a real vector space of dimension `d`, and let `k` be a field. The following are
equivalent:

1. the numbers satisfy the conditions of Eckhoff;
2. there are finitely many nonempty compact convex sets in `E` such that `F m` of the subfamilies of
   `m` sets have a common point, for all `m`;
3. the same with convex sets;
4. there is a nonempty finite `d`-collapsible complex with `F m` faces with `m` elements, for all
   `m`;
5. the same with a complex that is `d`-Leray over `k`. -/
theorem isEckhoffVector_tfae (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : Type*) [Field k] (hF : ∀ m, N ≤ m → F m = 0) :
    List.TFAE [IsEckhoffVector N (finrank ℝ E) F,
      ∃ (n : ℕ) (U : Fin n → Set E),
        (∀ i, Convex ℝ (U i) ∧ IsCompact (U i) ∧ (U i).Nonempty) ∧
          ∀ m, {s : Finset (Fin n) | #s = m ∧ (⋂ i ∈ s, U i).Nonempty}.ncard = F m,
      ∃ (n : ℕ) (U : Fin n → Set E), (∀ i, Convex ℝ (U i)) ∧
        ∀ m, {s : Finset (Fin n) | #s = m ∧ (⋂ i ∈ s, U i).Nonempty}.ncard = F m,
      ∃ (n : ℕ) (S : Set (Finset (Fin n))), IsLowerSet S ∧ S.Nonempty ∧
        IsCollapsible (finrank ℝ E) S ∧ ∀ m, (faces S m).ncard = F m,
      ∃ (n : ℕ) (S : Set (Finset (Fin n))), IsLowerSet S ∧ S.Nonempty ∧
        IsLeray k (finrank ℝ E) S ∧ ∀ m, (faces S m).ncard = F m] := by
  tfae_have 1 → 2 := fun h => exists_convex_family hF h
  tfae_have 2 → 3 := fun ⟨n, U, hU, h⟩ => ⟨n, U, fun i => (hU i).1, h⟩
  tfae_have 3 → 4 := by
    rintro ⟨n, U, hU, h⟩
    refine ⟨n, nerveFaces U, isLowerSet_nerveFaces U, ⟨∅, 0, by simp⟩,
      isCollapsible_nerveFaces_of_convex hU, fun m => ?_⟩
    rw [← h m]
    congr 1
    ext s
    exact and_comm
  tfae_have 4 → 5 := fun ⟨n, S, hS, hne, hc, h⟩ => ⟨n, S, hS, hne, hc.isLeray hS, h⟩
  tfae_have 5 → 1 := by
    rintro ⟨n, S, hS, hne, hL, h⟩
    have h1 := isEckhoffVector_of_isLeray hS hne hL (N := N) fun m hm => by rw [h m, hF m hm]
    simpa only [h] using h1
  tfae_finish

end TopComb.EckhoffKalai
