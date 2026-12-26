module

public import TopComb.AlgebraicShifting.Betti
public import TopComb.AlgebraicShifting.KruskalKatona

/-!
# The theorem of Björner and Kalai on face numbers and Betti numbers

Let `k` be a field, and let `f = (f₀, f₁, …)` and `β = (β₀, β₁, …)` be sequences of nonnegative
integers with finitely many nonzero entries. For `d ≥ 0` put
`χ_d = ∑_{j ≥ 0} (-1)^j (f_{d+j} - β_{d+j})`.

* `TopComb.AlgebraicShifting.exists_complex_iff`: **the theorem of Björner and Kalai**. There is a
  nonempty finite simplicial complex with `f_d` faces of dimension `d` and `d`-th reduced Betti
  number `β_d` over `k` for all `d ≥ 0` if and only if `χ_0 = 1` and `∂_{d+1}(χ_{d+1} + β_d) ≤ χ_d`
  for all `d ≥ 0`. Here `∂_{d+1}` is the function of the theorem of Kruskal and Katona
  (`TopComb.AlgebraicShifting.lowerShadowBound`). The condition does not depend on the field.
* `TopComb.AlgebraicShifting.exists_apexNumbers`: necessity, with the interpretation of the number
  `χ_d` as the number of `d`-dimensional faces of the exterior algebraic shifting that contain the
  smallest vertex.
* `TopComb.AlgebraicShifting.compressedNearCone`: the near-cone that is used for sufficiency. Its
  faces are given by initial segments of the colexicographic order.

In the paper of Björner and Kalai the index is shifted: the number `χ_d` of this file is `χ_{d-1}`,
and the condition for `d = 0` is omitted, as it holds for all sequences with `χ_0 = 1`.

## References

* A. Björner and G. Kalai, *An extended Euler–Poincaré theorem*, Acta Math. 161 (1988), 279–303.
-/

@[expose] public section

open Module TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped FinsetFamily

namespace TopComb.AlgebraicShifting

open SetChain

/-! ### Necessity -/

section Necessity

variable {V : Type*} [LinearOrder V] [Finite V] {K : PreAbstractSimplicialComplex V} {v : V}

omit [LinearOrder V] [Finite V] in
theorem faceCount_eq_ncard_faces (d : ℕ) : K.faceCount d = (faces (augFaces K) (d + 1)).ncard :=
  faceCount_eq_ncard_augFaces K d

/-- The faces of a near-cone that contain the apex: the numbers of these faces satisfy the
inequality of Kruskal and Katona. -/
theorem IsNearCone.lowerShadowBound_le (hK : IsNearCone K v) (d : ℕ) :
    lowerShadowBound (d + 1) ({S | S ∈ faces (augFaces K) (d + 2) ∧ v ∈ S}.ncard +
      {S | S ∈ apexFreeFacets K v ∧ S.card = d + 1}.ncard) ≤
        {S | S ∈ faces (augFaces K) (d + 1) ∧ v ∈ S}.ncard := by
  classical
  have := Fintype.ofFinite V
  have hfin : {S | S ∈ faces (augFaces K) (d + 1) ∧ v ∉ S}.Finite := Set.toFinite _
  have h1 := ncard_apexFreeFacets_add_add (K := K) (v := v) d
  have h2 : {S | S ∈ faces (augFaces K) (d + 1) ∧ v ∈ S}.ncard +
      {S | S ∈ faces (augFaces K) (d + 1) ∧ v ∉ S}.ncard = (faces (augFaces K) (d + 1)).ncard := by
    have hd : Disjoint {S | S ∈ faces (augFaces K) (d + 1) ∧ v ∈ S}
        {S | S ∈ faces (augFaces K) (d + 1) ∧ v ∉ S} := Set.disjoint_left.mpr fun S h h' => h'.2 h.2
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
    congr 1
    ext S
    exact ⟨fun h => h.elim (·.1) (·.1), fun h => (em (v ∈ S)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have h3 := lowerShadowBound_le_card_shadow (r := d + 1) (𝒜 := hfin.toFinset)
    (m := {S | S ∈ faces (augFaces K) (d + 2) ∧ v ∈ S}.ncard +
      {S | S ∈ apexFreeFacets K v ∧ S.card = d + 1}.ncard)
    (fun S hS => ((Set.Finite.mem_toFinset hfin).mp hS).1.2) (by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      omega)
  refine h3.trans ?_
  rw [← Set.ncard_coe_finset]
  have hmem : ∀ T ∈ ∂ hfin.toFinset, v ∉ T ∧ insert v T ∈ faces (augFaces K) (d + 1) := by
    intro T hT
    obtain ⟨S, hS, u, hu, rfl⟩ := Finset.mem_shadow_iff.mp hT
    obtain ⟨hS, hvS⟩ := (Set.Finite.mem_toFinset hfin).mp hS
    have hv' : v ∉ S.erase u := fun h => hvS (Finset.mem_of_mem_erase h)
    refine ⟨hv', hK.insert_mem_augFaces hS.1 hvS hu, ?_⟩
    rw [Finset.card_insert_of_notMem hv', Finset.card_erase_add_one hu, hS.2]
  refine Set.ncard_le_ncard_of_injOn (fun T => insert v T)
    (fun T hT => ⟨(hmem T hT).2, Finset.mem_insert_self _ _⟩) ?_ (Set.toFinite _)
  intro S hS T hT h
  rw [← Finset.erase_insert (hmem S hS).1, ← Finset.erase_insert (hmem T hT).1]
  exact congrArg (·.erase v) h

omit [Finite V] in
/-- **Necessity in the theorem of Björner and Kalai.** Let `K` be a nonempty simplicial complex on a
finite linearly ordered set with smallest element `v`. The numbers `χ d` of `d`-dimensional faces of
the exterior algebraic shifting that contain `v` satisfy `χ 0 = 1`, `χ d + χ (d + 1) + β_d = f_d`,
and the inequality of Kruskal and Katona. -/
theorem exists_apexNumbers [Fintype V] (k : Type*) [Field k] (hv : IsBot v) (hne : K ≠ ⊥) :
    ∃ χ : ℕ → ℕ, (∀ d, χ d = {S | S ∈ faces (augFaces (algebraicShift k K)) (d + 1) ∧
      v ∈ S}.ncard) ∧
      χ 0 = 1 ∧
      (∀ d, χ d + χ (d + 1) + finrank k (RedHom k (augFaces K) d) = K.faceCount d) ∧
      ∀ d, lowerShadowBound (d + 1) (χ (d + 1) + finrank k (RedHom k (augFaces K) d)) ≤ χ d := by
  have hcone := (isShifted_algebraicShift k K).isNearCone hv
  have hne' : algebraicShift k K ≠ ⊥ := by
    intro h
    obtain ⟨S, hS⟩ := exists_mem_of_ne_bot hne
    obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces hS).1
    have h1 := faceCount_algebraicShift k K 0
    rw [h, faceCount_eq_ncard_faces, faceCount_eq_ncard_faces] at h1
    have h2 : faces (augFaces (⊥ : PreAbstractSimplicialComplex V)) (0 + 1) = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro T ⟨rfl | hT, hc⟩
      · exact absurd hc (by rw [Finset.card_empty]; omega)
      · exact hT
    rw [h2, Set.ncard_empty, eq_comm, Set.ncard_eq_zero (Set.toFinite _)] at h1
    exact Set.eq_empty_iff_forall_notMem.mp h1 {u}
      ⟨.inr (singleton_mem_of_mem hS hu), Finset.card_singleton u⟩
  refine ⟨_, fun _ => rfl, ?_, fun d => ?_, fun d => ?_⟩
  · rw [Set.ncard_eq_one]
    refine ⟨{v}, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨⟨.inr (hcone.singleton_mem hne'),
      Finset.card_singleton v⟩, Finset.mem_singleton_self v⟩, fun S hS => ?_⟩⟩
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hS.1.2
    rw [Finset.mem_singleton.mp hS.2]
  · rw [finrank_redHom_eq_ncard_apexFreeFacets k hv, ← faceCount_algebraicShift k K,
      faceCount_eq_ncard_faces, ← ncard_apexFreeFacets_add_add (v := v)]
    change _ + {S | S ∈ faces (augFaces (algebraicShift k K)) (d + 2) ∧ v ∈ S}.ncard + _ = _
    omega
  · rw [finrank_redHom_eq_ncard_apexFreeFacets k hv]
    exact hcone.lowerShadowBound_le d

end Necessity

/-! ### Sufficiency -/

section Sufficiency

/-- The family of the sets `T` of natural numbers that belong to the initial segment with `χ |T|`
elements of the colexicographic order. -/
def apexLinkFamily (χ : ℕ → ℕ) : Set (Finset ℕ) := {T | T ∈ colexSegment T.card (χ T.card)}

/-- The family of the sets `T` of natural numbers that are empty or belong to the initial segment
with `χ |T| + β (|T| - 1)` elements of the colexicographic order. -/
def apexDeletionFamily (χ β : ℕ → ℕ) : Set (Finset ℕ) :=
  {T | T = ∅ ∨ T ∈ colexSegment T.card (χ T.card + β (T.card - 1))}

variable {χ β : ℕ → ℕ}

theorem apexLinkFamily_subset : apexLinkFamily χ ⊆ apexDeletionFamily χ β := fun _ hT =>
  .inr (colexSegment_mono _ (Nat.le_add_right _ _) hT)

theorem mem_apexLinkFamily_of_ssubset
    (h : ∀ d, lowerShadowBound (d + 1) (χ (d + 1) + β d) ≤ χ d) {S T : Finset ℕ}
    (hT : T ∈ apexDeletionFamily χ β) (hST : S ⊂ T) : S ∈ apexLinkFamily χ := by
  induction hn : T.card generalizing T with
  | zero =>
    rw [Finset.card_eq_zero.mp hn] at hST
    exact absurd hST (Finset.not_ssubset_empty S)
  | succ n ih =>
    obtain ⟨u, huT, huS⟩ := Finset.exists_of_ssubset hST
    have hc : (T.erase u).card = n := by
      rw [Finset.card_erase_of_mem huT, hn]
      rfl
    have h1 : T.erase u ∈ apexLinkFamily χ := by
      have h2 := hT.resolve_left (Finset.ne_empty_of_mem huT)
      rw [hn] at h2
      change T.erase u ∈ colexSegment (T.erase u).card (χ (T.erase u).card)
      rw [hc]
      exact shadow_colexSegment_subset (h n) (Finset.erase_mem_shadow h2 huT)
    rcases (Finset.subset_erase.mpr ⟨hST.subset, huS⟩).eq_or_ssubset with rfl | h2
    · exact h1
    · exact ih (apexLinkFamily_subset h1) h2 hc

variable {b : ℕ}

/-- The set of the predecessors of the nonzero elements of a set of numbers `0, …, b`. -/
def predecessors (S : Finset (Fin (b + 1))) : Finset ℕ := (S.erase 0).image fun i : Fin (b + 1) =>
    i.val - 1

theorem mem_predecessors {S : Finset (Fin (b + 1))} {t : ℕ} :
    t ∈ predecessors S ↔ ∃ i ∈ S, (i : ℕ) = t + 1 := by
  rw [predecessors, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨h0, hi⟩ := Finset.mem_erase.mp hi
    have := Fin.val_ne_zero_iff.mpr h0
    exact ⟨i, hi, by omega⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨i, Finset.mem_erase.mpr ⟨?_, hi⟩, by omega⟩
    rintro rfl
    simp at h

theorem card_predecessors (S : Finset (Fin (b + 1))) : (predecessors S).card =
    (S.erase 0).card := by
  refine Finset.card_image_of_injOn fun i hi j hj h => Fin.ext ?_
  have h1 := Fin.val_ne_zero_iff.mpr (Finset.ne_of_mem_erase hi)
  have h2 := Fin.val_ne_zero_iff.mpr (Finset.ne_of_mem_erase hj)
  change (i : ℕ) - 1 = (j : ℕ) - 1 at h
  omega

theorem predecessors_mono {S T : Finset (Fin (b + 1))} (h : S ⊆ T) :
    predecessors S ⊆ predecessors T :=
  Finset.image_subset_image (Finset.erase_subset_erase _ h)

theorem predecessors_insert_zero (S : Finset (Fin (b + 1))) :
    predecessors (insert 0 S) = predecessors S := by
  rw [predecessors, predecessors, Finset.erase_insert_eq_erase]

theorem erase_eq_of_predecessors_eq {S T : Finset (Fin (b + 1))}
    (h : predecessors S = predecessors T) :
    S.erase 0 = T.erase 0 := by
  have key : ∀ {S T : Finset (Fin (b + 1))}, predecessors S = predecessors T →
      S.erase 0 ⊆ T.erase 0 := by
    intro S T h i hi
    obtain ⟨h0, hi⟩ := Finset.mem_erase.mp hi
    have h1 := Fin.val_ne_zero_iff.mpr h0
    have h2 : (i : ℕ) - 1 ∈ predecessors T := h ▸ mem_predecessors.mpr ⟨i, hi, by omega⟩
    obtain ⟨j, hj, h3⟩ := mem_predecessors.mp h2
    have h4 : j = i := Fin.ext (by omega)
    exact Finset.mem_erase.mpr ⟨h0, h4 ▸ hj⟩
  exact Finset.Subset.antisymm (key h) (key h.symm)

theorem exists_predecessors_eq {T : Finset ℕ} (hT : T ⊆ Finset.range b) :
    ∃ S : Finset (Fin (b + 1)), 0 ∉ S ∧ predecessors S = T := by
  refine ⟨Finset.univ.filter fun i => ∃ t ∈ T, (i : ℕ) = t + 1, fun h => ?_, ?_⟩
  · obtain ⟨t, -, h⟩ := (Finset.mem_filter.mp h).2
    simp at h
  · ext t
    rw [mem_predecessors]
    constructor
    · rintro ⟨i, hi, h⟩
      obtain ⟨s, hs, h'⟩ := (Finset.mem_filter.mp hi).2
      rwa [show t = s by omega]
    · intro ht
      have := Finset.mem_range.mp (hT ht)
      exact ⟨⟨t + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, rfl⟩, rfl⟩

variable (b) in
/-- The complex on the vertices `0, …, b` whose faces are the sets `{0} ∪ (T + 1)`, where `T` is in
the initial segment with `χ |T|` elements, and the sets `T + 1`, where `T` is in the initial segment
with `χ |T| + β (|T| - 1)` elements of the colexicographic order. -/
def compressedNearCone (h : ∀ d, lowerShadowBound (d + 1) (χ (d + 1) + β d) ≤ χ d) :
    PreAbstractSimplicialComplex (Fin (b + 1)) where
  faces := {S | S.Nonempty ∧ (0 ∈ S → predecessors S ∈ apexLinkFamily χ) ∧
    (0 ∉ S → predecessors S ∈ apexDeletionFamily χ β)}
  isRelLowerSet_faces := by
    rintro S ⟨hne, h1, h2⟩
    refine ⟨hne, fun T hTS hT => ⟨hT, fun h0 => ?_, fun h0 => ?_⟩⟩
    · rcases (predecessors_mono hTS).eq_or_ssubset with h3 | h3
      · rw [h3]
        exact h1 (hTS h0)
      · exact mem_apexLinkFamily_of_ssubset h (apexLinkFamily_subset (h1 (hTS h0))) h3
    · have h4 : predecessors S ∈ apexDeletionFamily χ β := by
        by_cases hS0 : 0 ∈ S
        · exact apexLinkFamily_subset (h1 hS0)
        · exact h2 hS0
      rcases (predecessors_mono hTS).eq_or_ssubset with h3 | h3
      · rwa [h3]
      · exact apexLinkFamily_subset (mem_apexLinkFamily_of_ssubset h h4 h3)

variable (h : ∀ d, lowerShadowBound (d + 1) (χ (d + 1) + β d) ≤ χ d)

theorem isNearCone_compressedNearCone : IsNearCone (compressedNearCone b h) 0 := by
  rintro S ⟨-, -, hS⟩ h0 u hu
  refine ⟨Finset.insert_nonempty _ _, fun _ => ?_, fun h' => absurd (Finset.mem_insert_self _ _) h'⟩
  refine mem_apexLinkFamily_of_ssubset h (hS h0) ?_
  rw [predecessors_insert_zero]
  refine (predecessors_mono (Finset.erase_subset _ _)).ssubset_of_ne fun h1 => ?_
  have h2 := erase_eq_of_predecessors_eq h1
  rw [Finset.erase_eq_of_notMem h0, Finset.erase_eq_of_notMem fun h =>
    h0 (Finset.mem_of_mem_erase h)] at h2
  exact Finset.notMem_erase u S (h2.symm ▸ hu)

theorem ncard_eq_of_predecessors {A : Set (Finset (Fin (b + 1)))} {m n : ℕ}
    (hb : m ≤ b.choose n) (hn : n = 0 → m ≤ 1) (hinj : ∀ S ∈ A, ∀ T ∈ A, (0 ∈ S ↔ 0 ∈ T))
    (hA : ∀ S ∈ A, predecessors S ∈ colexSegment n m)
    (hA' : ∀ S, 0 ∉ S → predecessors S ∈ colexSegment n m → S ∈ A ∨ insert 0 S ∈ A) : A.ncard =
      m := by
  refine Eq.trans ?_ (card_colexSegment hn)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun S _ => predecessors S) hA ?_ ?_
  · intro S T hS hT h1
    have h2 := erase_eq_of_predecessors_eq h1
    by_cases h0 : 0 ∈ S
    · rw [← Finset.insert_erase h0, h2, Finset.insert_erase ((hinj S hS T hT).mp h0)]
    · rwa [Finset.erase_eq_of_notMem h0,
        Finset.erase_eq_of_notMem fun h => h0 ((hinj S hS T hT).mpr h)] at h2
  · intro T hT
    obtain ⟨S, h0, rfl⟩ := exists_predecessors_eq (subset_range_of_mem_colexSegment hb hT)
    rcases hA' S h0 hT with h1 | h1
    · exact ⟨S, h1, rfl⟩
    · exact ⟨insert 0 S, h1, predecessors_insert_zero S⟩

/-- The number of faces of the compressed near-cone that contain the apex. -/
theorem ncard_compressedNearCone_mem {d : ℕ} (hχ : χ 0 = 1) (hb : χ d ≤ b.choose d) :
    {S | S ∈ faces (augFaces (compressedNearCone b h)) (d + 1) ∧ 0 ∈ S}.ncard = χ d := by
  have hcard : ∀ S : Finset (Fin (b + 1)), 0 ∈ S → S.card = d + 1 → (predecessors S).card = d := by
    intro S h0 hS
    rw [card_predecessors, Finset.card_erase_of_mem h0, hS]
    rfl
  refine ncard_eq_of_predecessors (n := d) hb (fun hd => by rw [hd, hχ])
    (fun S hS T hT => iff_of_true hS.2 hT.2) ?_ ?_
  · rintro S ⟨⟨hS, hc⟩, h0⟩
    have h1 : predecessors S ∈ colexSegment (predecessors S).card (χ (predecessors S).card) :=
      (hS.resolve_left (Finset.ne_empty_of_mem h0)).2.1 h0
    rwa [hcard S h0 hc] at h1
  · intro S h0 hS
    have h1 : (predecessors S).card = d := card_eq_of_mem_colexSegment hS
    refine .inr ⟨⟨.inr ⟨Finset.insert_nonempty _ _, fun _ => ?_, fun h' =>
      absurd (Finset.mem_insert_self _ _) h'⟩, ?_⟩, Finset.mem_insert_self _ _⟩
    · rw [predecessors_insert_zero]
      change predecessors S ∈ colexSegment (predecessors S).card (χ (predecessors S).card)
      rwa [h1]
    · rw [Finset.card_insert_of_notMem h0, ← Finset.erase_eq_of_notMem h0, ← card_predecessors, h1]

/-- The number of faces of the compressed near-cone that do not contain the apex. -/
theorem ncard_compressedNearCone_notMem {d : ℕ} (hb : χ (d + 1) + β d ≤ b.choose (d + 1)) :
    {S | S ∈ faces (augFaces (compressedNearCone b h)) (d + 1) ∧ 0 ∉ S}.ncard =
      χ (d + 1) + β d := by
  have hcard : ∀ S : Finset (Fin (b + 1)), 0 ∉ S → (predecessors S).card = S.card := fun S h0 => by
    rw [card_predecessors, Finset.erase_eq_of_notMem h0]
  refine ncard_eq_of_predecessors (n := d + 1) hb (fun hd => absurd hd (Nat.succ_ne_zero d))
    (fun S hS T hT => iff_of_false hS.2 hT.2) ?_ ?_
  · rintro S ⟨⟨hS, hc⟩, h0⟩
    have hne : S ≠ ∅ := by
      rintro rfl
      exact absurd hc (by rw [Finset.card_empty]; omega)
    have h2 : predecessors S ≠ ∅ := fun h => by
      have h3 := hcard S h0
      rw [h, Finset.card_empty, hc] at h3
      omega
    have h1 := ((hS.resolve_left hne).2.2 h0).resolve_left h2
    rwa [hcard S h0, hc] at h1
  · intro S h0 hS
    have h1 : S.card = d + 1 := (hcard S h0).symm.trans (card_eq_of_mem_colexSegment hS)
    refine .inl ⟨⟨.inr ⟨Finset.card_pos.mp (by omega), fun h' => absurd h' h0, fun _ => .inr ?_⟩,
      h1⟩, h0⟩
    rwa [hcard S h0, h1]

/-- **Sufficiency in the theorem of Björner and Kalai.** -/
theorem exists_complex_of_apexNumbers (k : Type*) [Field k] {f : ℕ → ℕ} {N : ℕ}
    (h : ∀ d, lowerShadowBound (d + 1) (χ (d + 1) + β d) ≤ χ d)
    (hN : ∀ d, N ≤ d → χ d = 0) (hβ : ∀ d, N ≤ d → β d = 0) (hχ : χ 0 = 1)
    (hf : ∀ d, χ d + χ (d + 1) + β d = f d) :
    ∃ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)), K ≠ ⊥ ∧ (∀ d, K.faceCount d = f d) ∧
      ∀ d, finrank k (RedHom k (augFaces K) d) = β d := by
  -- a bound for the vertices
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ d, χ (d + 1) + β d ≤ b.choose (d + 1) := by
    refine ⟨∑ d ∈ Finset.range N, (χ (d + 1) + β d + d + 1), fun d => ?_⟩
    rcases Nat.lt_or_ge d N with h1 | h1
    · refine (lt_choose_add d (χ (d + 1) + β d)).le.trans (Nat.choose_le_choose _ ?_)
      exact Finset.single_le_sum (f := fun d => χ (d + 1) + β d + d + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr h1)
    · rw [hN _ (by omega), hβ _ h1]
      exact Nat.zero_le _
  have hb' : ∀ d, χ d ≤ b.choose d := by
    rintro (_ | d)
    · rw [hχ, Nat.choose_zero_right]
    · exact (Nat.le_add_right _ _).trans (hb d)
  have hcone := isNearCone_compressedNearCone (b := b) h
  have h1 := fun d => ncard_compressedNearCone_mem (b := b) h hχ (hb' d)
  have h2 := fun d => ncard_compressedNearCone_notMem (b := b) h (hb d)
  have h3 : ∀ d, (faces (augFaces (compressedNearCone b h)) (d + 1)).ncard =
      χ d + (χ (d + 1) + β d) := by
    intro d
    have hd : Disjoint {S | S ∈ faces (augFaces (compressedNearCone b h)) (d + 1) ∧ 0 ∈ S}
        {S | S ∈ faces (augFaces (compressedNearCone b h)) (d + 1) ∧ 0 ∉ S} :=
      Set.disjoint_left.mpr fun S h h' => h'.2 h.2
    rw [← h1 d, ← h2 d, ← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
    congr 1
    ext S
    exact ⟨fun h => (em (0 ∈ S)).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim (·.1) (·.1)⟩
  refine ⟨b + 1, compressedNearCone b h, ?_, fun d => ?_, fun d => ?_⟩
  · intro h4
    have h5 := h1 0
    rw [hχ, Set.ncard_eq_one] at h5
    obtain ⟨S, hS⟩ := h5
    have h6 : S ∈ {S | S ∈ faces (augFaces (compressedNearCone b h)) (0 + 1) ∧ 0 ∈ S} :=
      hS ▸ Set.mem_singleton S
    have h7 := h6.1.1.resolve_left (Finset.ne_empty_of_mem h6.2)
    rw [h4] at h7
    exact h7
  · rw [faceCount_eq_ncard_faces, h3, ← hf d, add_assoc]
  · rw [hcone.finrank_redHom k]
    have h4 := ncard_apexFreeFacets_add_add (K := compressedNearCone b h) (v := 0) d
    have h5 := h1 (d + 1)
    change {S | S ∈ faces (augFaces (compressedNearCone b h)) (d + 2) ∧ 0 ∈ S}.ncard = _ at h5
    rw [h1, h5, h3] at h4
    omega

end Sufficiency

/-! ### The theorem -/

/-- The number `χ_d = ∑_{j < N} (-1)^j (f_{d+j} - β_{d+j})`. For sequences `f` and `β` with
`f_j = β_j = 0` for `j ≥ N` this is the sum over all `j ≥ 0`. -/
def alternatingTail (f β : ℕ → ℕ) (N d : ℕ) : ℤ :=
  ∑ j ∈ Finset.range N, (-1) ^ j * ((f (d + j) : ℤ) - β (d + j))

variable {f β : ℕ → ℕ} {N : ℕ}

theorem alternatingTail_eq_zero (hf : ∀ d, N ≤ d → f d = 0) (hβ : ∀ d, N ≤ d → β d = 0) {d : ℕ}
    (hd : N ≤ d) : alternatingTail f β N d = 0 :=
  Finset.sum_eq_zero fun j _ => by
    rw [hf _ (by omega), hβ _ (by omega), sub_self, mul_zero]

theorem alternatingTail_add (hf : ∀ d, N ≤ d → f d = 0) (hβ : ∀ d, N ≤ d → β d = 0) (d : ℕ) :
    alternatingTail f β N d + alternatingTail f β N (d + 1) = (f d : ℤ) - β d := by
  have h1 : alternatingTail f β N d =
      ∑ j ∈ Finset.range (N + 1), (-1) ^ j * ((f (d + j) : ℤ) - β (d + j)) := by
    rw [Finset.sum_range_succ, hf _ (by omega), hβ _ (by omega), sub_self, mul_zero, add_zero,
      alternatingTail]
  rw [h1, Finset.sum_range_succ', alternatingTail, pow_zero, one_mul, add_zero, add_right_comm,
    ← Finset.sum_add_distrib, Finset.sum_eq_zero, zero_add]
  intro j _
  rw [show d + (j + 1) = d + 1 + j by omega, pow_succ]
  ring

/-- **The theorem of Björner and Kalai** on the pairs of face numbers and Betti numbers of
simplicial complexes (A. Björner, G. Kalai, *An extended Euler–Poincaré theorem*, 1988). Let `k` be
a field, and let `f` and `β` be sequences of nonnegative integers with `f_d = β_d = 0` for `d ≥ N`.
There is a nonempty finite simplicial complex with `f_d` faces of dimension `d` and `d`-th reduced
Betti number `β_d` over `k` for all `d ≥ 0` if and only if the numbers
`χ_d = ∑_{j ≥ 0} (-1)^j (f_{d+j} - β_{d+j})` satisfy `χ_0 = 1` and `∂_{d+1}(χ_{d+1} + β_d) ≤ χ_d`
for all `d ≥ 0`. -/
theorem exists_complex_iff (k : Type*) [Field k] (hf : ∀ d, N ≤ d → f d = 0)
    (hβ : ∀ d, N ≤ d → β d = 0) :
    (∃ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)), K ≠ ⊥ ∧ (∀ d, K.faceCount d = f d) ∧
      ∀ d, finrank k (RedHom k (augFaces K) d) = β d) ↔
    alternatingTail f β N 0 = 1 ∧
      ∀ d, (lowerShadowBound (d + 1) ((alternatingTail f β N (d + 1)).toNat + β d) : ℤ) ≤
        alternatingTail f β N d := by
  constructor
  · rintro ⟨n, K, hne, hKf, hKβ⟩
    obtain ⟨S, hS⟩ := exists_mem_of_ne_bot hne
    have : Nonempty (Fin n) := ⟨(K.isRelLowerSet_faces hS).1.choose⟩
    obtain ⟨v, hv⟩ : ∃ v : Fin n, IsBot v := Finite.exists_min id
    obtain ⟨χ, hχ, h0, h1, h2⟩ := exists_apexNumbers k hv hne
    simp only [hKf, hKβ] at h1 h2
    have h3 : ∀ m d, N ≤ d + m → alternatingTail f β N d = χ d := by
      intro m
      induction m with
      | zero =>
        intro d hd
        have h4 := h1 d
        rw [hf d hd] at h4
        rw [add_zero] at hd
        rw [alternatingTail_eq_zero hf hβ hd]
        omega
      | succ m ih =>
        intro d hd
        have h4 := alternatingTail_add hf hβ d
        rw [ih (d + 1) (by omega)] at h4
        have h5 := h1 d
        omega
    have h4 : ∀ d, alternatingTail f β N d = χ d := fun d => h3 N d (Nat.le_add_left _ _)
    refine ⟨by rw [h4, h0]; rfl, fun d => ?_⟩
    rw [h4, h4, Int.toNat_natCast]
    exact_mod_cast h2 d
  · rintro ⟨h0, h1⟩
    have hnn : ∀ d, 0 ≤ alternatingTail f β N d := fun d => (Int.natCast_nonneg _).trans (h1 d)
    refine exists_complex_of_apexNumbers (χ := fun d => (alternatingTail f β N d).toNat) (β := β)
      (N := N) k (fun d => ?_) (fun d hd => ?_) hβ ?_ fun d => ?_
    · have h2 := h1 d
      have h3 := hnn d
      change lowerShadowBound (d + 1) _ ≤ _
      omega
    · rw [alternatingTail_eq_zero hf hβ hd]
      rfl
    · rw [h0]
      rfl
    · have h2 := alternatingTail_add hf hβ d
      have h3 := hnn d
      have h4 := hnn (d + 1)
      change (alternatingTail f β N d).toNat + (alternatingTail f β N (d + 1)).toNat + β d = f d
      omega

end TopComb.AlgebraicShifting
