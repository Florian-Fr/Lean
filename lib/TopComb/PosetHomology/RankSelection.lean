module

public import TopComb.PosetHomology.GroupAction

/-!
# Group actions and rank selection

Let `P` be a finite poset with a strictly monotone function `r : P → ℕ`, the rank, and let the
finite group `G` act on `P` by order automorphisms that preserve the rank. For a finite set `S` of
ranks let `P_S` be the poset of the elements with rank in `S`. For `g ∈ G` let `α_T(g)` be the
number of the chains with rank set `T` whose elements are fixed by `g`. This is the character of the
permutation representation of `G` on the chains with rank set `T`.

* `TopComb.rankChains r T`: the chains with rank set `T`.
* `TopComb.reducedEulerChar_eq_sum_rankChains`: `-χ̃(Δ(P)) = ∑_T (-1) ^ |T| α_T(1)`.
* `TopComb.character_rankSelected`: **the alternating sum formula of Stanley.** If the homology of
  `P_S` is concentrated in the top degree `|S| - 1`, then its character at `g` is
  `β_S(g) = ∑_{T ⊆ S} (-1) ^ (|S| - |T|) α_T(g)`.
* `TopComb.isAcyclicBelow_rankSelected`: the hypothesis holds for all `S` if `P` is
  Cohen–Macaulay and every chain is contained in a chain that contains elements of all ranks.
* `TopComb.finrank_rankSelected`: the dimension.

## References

* R. P. Stanley, *Some aspects of groups acting on finite posets*, J. Combin. Theory Ser. A 32
  (1982), 132–161.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.SetChain TopComb.Nerve

namespace TopComb

variable {P : Type*} [PartialOrder P]

/-- The chains of `P` in which the elements have the ranks in `T`, every rank once. The empty chain
is the only one for `T = ∅`. -/
def rankChains (r : P → ℕ) (T : Finset ℕ) : Set (Finset P) :=
  {s | (∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a) ∧ s.image r = T}

theorem mem_augFaces_orderComplex_iff {s : Finset P} :
    s ∈ augFaces (orderComplex P).toPreAbstractSimplicialComplex ↔
      ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a := by
  constructor
  · rintro (rfl | h)
    · simp
    · exact (mem_orderComplex_iff'.1 h).2
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | hne
    exacts [Or.inl rfl, Or.inr (mem_orderComplex_iff'.2 ⟨hne, h⟩)]

theorem card_eq_card_image_of_strictMono {r : P → ℕ} (hr : StrictMono r) {s : Finset P}
    (hs : ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a) : (s.image r).card = s.card := by
  refine card_image_of_injOn fun a ha b hb hab => ?_
  rcases hs a ha b hb with h | h
  · exact h.eq_of_not_lt fun h => (hr h).ne hab
  · exact (h.eq_of_not_lt fun h => (hr h).ne hab.symm).symm

/-- **The Euler characteristic of a ranked poset.** Let `r` be a strictly monotone function on the
finite poset `P` with values in the finite set `S`. The reduced Euler characteristic of the order
complex is, up to the sign, the alternating sum of the numbers of the chains with rank set `T` for
the subsets `T` of `S`. -/
theorem reducedEulerChar_eq_sum_rankChains [Finite P] {r : P → ℕ} (hr : StrictMono r)
    {S : Finset ℕ} (hS : ∀ p, r p ∈ S) : -(orderComplex P).reducedEulerChar =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * (rankChains r T).ncard := by
  classical
  have := Fintype.ofFinite P
  let F : Finset (Finset P) := univ.filter fun s => ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a
  have hF {s : Finset P} : s ∈ F ↔ ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a := by simp [F]
  have hsub {s : Finset P} : s.image r ⊆ S := image_subset_iff.2 fun p _ => hS p
  have h₁ (T : Finset ℕ) : (rankChains r T).ncard = (F.filter fun s => s.image r = T).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext s
    simp [rankChains, F]
  have h₂ (i : ℕ) : (faces (augFaces (orderComplex P).toPreAbstractSimplicialComplex) i).ncard =
      (F.filter fun s => s.card = i).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext s
    rw [coe_filter]
    exact and_congr (mem_augFaces_orderComplex_iff.trans hF.symm) Iff.rfl
  have hcard {s : Finset P} (hs : s ∈ F) : s.card ≤ S.card := by
    rw [← card_eq_card_image_of_strictMono hr (hF.1 hs)]
    exact card_le_card hsub
  rw [← toPreAbstractSimplicialComplex_reducedEulerChar,
    neg_reducedEulerChar_eq_sum_ncard (d := S.card) (Set.toFinite _) fun τ hτ =>
      (hcard (hF.2 (mem_orderComplex_iff'.1 hτ).2)).trans (Nat.le_succ _)]
  have e₁ : ∑ i ∈ range (S.card + 2), ∑ s ∈ F with s.card = i, (-1 : ℤ) ^ i =
      ∑ s ∈ F, (-1 : ℤ) ^ s.card := by
    rw [← sum_fiberwise_of_maps_to (s := F) (t := range (S.card + 2)) (g := Finset.card)
      fun s hs => mem_range.2 ((hcard hs).trans_lt (by omega))]
    exact sum_congr rfl fun i _ => sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]
  have e₂ : ∑ T ∈ S.powerset, ∑ s ∈ F with s.image r = T, (-1 : ℤ) ^ T.card =
      ∑ s ∈ F, (-1 : ℤ) ^ s.card := by
    rw [← sum_fiberwise_of_maps_to (s := F) (t := S.powerset) (g := fun s => s.image r)
      fun s _ => mem_powerset.2 hsub]
    refine sum_congr rfl fun T _ => sum_congr rfl fun s hs => ?_
    rw [← (mem_filter.1 hs).2, card_eq_card_image_of_strictMono hr (hF.1 (mem_filter.1 hs).1)]
  simp only [sum_const, nsmul_eq_mul] at e₁ e₂
  simp only [h₁, h₂, mul_comm ((-1 : ℤ) ^ _)]
  rw [e₁, e₂]

/-- The chains with rank set `T ⊆ S` in a subset of the elements with rank in `S`. -/
theorem ncard_rankChains_subtype (r : P → ℕ) {S T : Finset ℕ} (hT : T ⊆ S) (A : P → Prop) :
    (rankChains (fun p : {p : {p : P // r p ∈ S} // A p.1} => r p.1.1) T).ncard =
      {s ∈ rankChains r T | ∀ p ∈ s, A p}.ncard := by
  classical
  have hinj : Function.Injective fun p : {p : {p : P // r p ∈ S} // A p.1} => p.1.1 :=
    Subtype.val_injective.comp Subtype.val_injective
  refine Set.ncard_congr (fun s _ => s.image fun p => p.1.1) ?_ ?_ ?_
  · rintro s ⟨hs, hsT⟩
    refine ⟨⟨fun a ha b hb => ?_, ?_⟩, fun a ha => ?_⟩
    · obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
      obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
      exact hs a ha' b hb'
    · rw [image_image]
      exact hsT
    · obtain ⟨a, -, rfl⟩ := mem_image.1 ha
      exact a.2
  · exact fun s t _ _ h => image_injective hinj h
  · rintro s ⟨⟨hs, hsT⟩, hA⟩
    have hsS : ∀ p ∈ s, r p ∈ S := fun p hp => hT (hsT ▸ mem_image_of_mem r hp)
    obtain ⟨u, rfl⟩ : ∃ u : Finset {p : {p : P // r p ∈ S} // A p.1},
        u.image (fun p => p.1.1) = s := by
      refine ⟨s.attach.image fun p => ⟨⟨p.1, hsS p.1 p.2⟩, hA p.1 p.2⟩, ?_⟩
      rw [image_image]
      exact attach_image_val
    refine ⟨u, ⟨fun a ha b hb => ?_, ?_⟩, rfl⟩
    · exact hs _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
    · rw [image_image] at hsT
      exact hsT

/-! ### The homology of the rank-selected subposet -/

section Action

variable [Finite P] {r : P → ℕ}

omit [Finite P] in
/-- **Rank selection in Cohen–Macaulay posets.** Let `P` be a Cohen–Macaulay poset with a strictly
monotone function `r : P → ℕ` such that every chain is contained in a chain with rank set `C`. For
`S ⊆ C` the reduced homology of the poset `P_S` of the elements with rank in `S` vanishes in the
degrees below `|S| - 1`. -/
theorem isAcyclicBelow_rankSelected {R : Type*} [CommRing R] [DecidableEq P]
    (h : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex) (hr : StrictMono r)
    {C : Finset ℕ} (hne : Nonempty P) (hC : ∀ s ∈ orderComplex P, ∃ t ∈ orderComplex P, s ⊆ t ∧
      t.image r = C) {S : Finset ℕ} (hS : S ⊆ C) :
    IsAcyclicBelow R (orderComplex {p : P // r p ∈ S}).toPreAbstractSimplicialComplex S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hS'
  · exact isAcyclicBelow_zero
  have hCM := h.colorSelection (c := r) (C := C) (fun τ hτ a ha b hb hab => by
    rcases (mem_orderComplex_iff'.1 hτ).2 a ha b hb with h | h
    · exact h.eq_of_not_lt fun h => (hr h).ne hab
    · exact (h.eq_of_not_lt fun h => (hr h).ne hab.symm).symm) hC (S : Set ℕ)
  rw [restrict_orderComplex] at hCM
  obtain ⟨p⟩ := hne
  obtain ⟨t, ht, -, htC⟩ := hC {p} (mem_orderComplex_iff'.2 ⟨singleton_nonempty p, by simp⟩)
  have hch := (mem_orderComplex_iff'.1 ht).2
  let t' : Finset {p : P // r p ∈ S} := t.subtype fun p => r p ∈ S
  have himg : t'.image (fun p => r p.1) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, -, rfl⟩ := mem_image.1 hx
      exact p.2
    · intro hx
      obtain ⟨p, hp, rfl⟩ := mem_image.1 (htC.symm.subset (hS hx))
      exact mem_image.2 ⟨⟨p, hx⟩, mem_subtype.2 hp, rfl⟩
  have ht' : t' ∈ orderComplex {p : P // r p ∈ S} := by
    refine mem_orderComplex_iff'.2 ⟨image_nonempty.1 (himg.symm ▸ hS'), fun a ha b hb => ?_⟩
    exact hch a.1 (mem_subtype.1 ha) b.1 (mem_subtype.1 hb)
  have hcard : t'.card = S.card := by
    rw [← card_eq_card_image_of_strictMono (r := fun p : {p : P // r p ∈ S} => r p.1)
      (fun _ _ h => hr h) (mem_orderComplex_iff'.1 ht').2, himg]
  rw [← hcard]
  exact hCM.isAcyclicBelow ht'

omit [Finite P] in
theorem card_le_of_mem_orderComplex_rankSelected (hr : StrictMono r) (S : Finset ℕ) :
    ∀ s ∈ orderComplex {p : P // r p ∈ S}, s.card ≤ S.card := fun s hs => by
  rw [← card_eq_card_image_of_strictMono (r := fun p : {p : P // r p ∈ S} => r p.1)
    (fun _ _ h => hr h) (mem_orderComplex_iff'.1 hs).2]
  exact card_le_card (image_subset_iff.2 fun p _ => p.2)

omit [Finite P] in
private theorem neg_one_pow_sub_aux {R : Type*} [CommRing R] {a b d : ℕ} (h : b ≤ a)
    (ha : a = d + 1) (x : R) : (-1) ^ (a - b) * x = -((-1) ^ d * ((-1) ^ b * x)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  have h₁ : (-1 : R) ^ b * (-1) ^ b = 1 := by rw [← mul_pow]; simp
  have h₂ : (-1 : R) ^ d * -1 = (-1) ^ b * (-1) ^ j := by rw [← pow_succ, ← ha, pow_add]
  rw [Nat.add_sub_cancel_left]
  linear_combination (-(-1) ^ j * x) * h₁ - ((-1) ^ b * x) * h₂

/-- The reduced Euler characteristic of the poset of the elements with rank in `S` that have a given
property. -/
theorem neg_one_pow_mul_reducedEulerChar_rankSelected (hr : StrictMono r) {S : Finset ℕ} {d : ℕ}
    (hd : S.card = d + 1) (A : P → Prop) :
    (-1) ^ d * (orderComplex {p : {p : P // r p ∈ S} // A p.1}).reducedEulerChar =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) *
        {s ∈ rankChains r T | ∀ p ∈ s, A p}.ncard := by
  have hχ := reducedEulerChar_eq_sum_rankChains (S := S)
    (r := fun p : {p : {p : P // r p ∈ S} // A p.1} => r p.1.1) (fun _ _ h => hr h)
    fun p => p.1.2
  rw [← neg_neg (orderComplex _).reducedEulerChar, hχ, mul_neg, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun T hT => ?_
  have hT' := mem_powerset.1 hT
  rw [ncard_rankChains_subtype r hT' A, neg_one_pow_sub_aux (card_le_card hT') hd]

variable (k : Type*) [Field k] {G : Type*} [Group G] [Finite G] [MulAction G P]

/-- **The alternating sum formula for rank-selected subposets.** Let `P` be a finite poset with a
strictly monotone function `r : P → ℕ`, and let the finite group `G` act on `P` and by order
automorphisms on the poset `P_S` of the elements with rank in `S`, where `|S| = d + 1`. If the
reduced homology of `P_S` vanishes in the degrees below `d`, then for `g ∈ G`

`tr (g | H̃_d(Δ(P_S); k)) = ∑_{T ⊆ S} (-1) ^ (|S| - |T|) α_T(g)`,

where `α_T(g)` is the number of the chains with rank set `T` whose elements are fixed by `g`. -/
theorem character_rankSelected (hr : StrictMono r) {S : Finset ℕ} {d : ℕ} (hd : S.card = d + 1)
    [MulAction G {p : P // r p ∈ S}] [CovariantClass G {p : P // r p ∈ S} (· • ·) (· ≤ ·)]
    (hact : ∀ (g : G) (p : {p : P // r p ∈ S}), ((g • p : {p : P // r p ∈ S}) : P) = g • (p : P))
    (h : IsAcyclicBelow k (orderComplex {p : P // r p ∈ S}).toPreAbstractSimplicialComplex S.card)
    (g : G) : (posetHomologyRep k G {p : P // r p ∈ S} d).character g =
      ∑ T ∈ S.powerset, (-1 : k) ^ (S.card - T.card) *
        ({s ∈ rankChains r T | ∀ p ∈ s, g • p = p}.ncard : k) := by
  rw [character_posetHomologyRep k (fun s hs => hd ▸ card_le_of_mem_orderComplex_rankSelected hr S s
    hs) (hd ▸ h) g]
  have hiso : (orderComplex {p : {p : P // r p ∈ S} // g • p = p}).reducedEulerChar =
      (orderComplex {p : {p : P // r p ∈ S} // g • p.1 = p.1}).reducedEulerChar :=
    AcyclicCat.reducedEulerChar_orderComplex_congr
      { toFun := fun p => ⟨p.1, (hact g p.1).symm.trans (congrArg Subtype.val p.2)⟩
        invFun := fun p => ⟨p.1, Subtype.ext ((hact g p.1).trans p.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  have key := congrArg (Int.cast : ℤ → k) (neg_one_pow_mul_reducedEulerChar_rankSelected hr hd
    fun p => g • p = p)
  push_cast at key
  rw [hiso, key]

/-- **The dimension of the homology of the rank-selected subposet**: if it is concentrated in the
top degree `d = |S| - 1`, it is the alternating sum of the numbers of the chains with rank set
`T ⊆ S`. -/
theorem finrank_rankSelected (hr : StrictMono r) {S : Finset ℕ} {d : ℕ} (hd : S.card = d + 1)
    (h : IsAcyclicBelow k (orderComplex {p : P // r p ∈ S}).toPreAbstractSimplicialComplex S.card) :
    (Module.finrank k (RedHom k (augFaces (linearOrderComplex {p : P // r p ∈ S})) d) : ℤ) =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * (rankChains r T).ncard := by
  have : Finite (LinearExtension {p : P // r p ∈ S}) := inferInstanceAs (Finite {p : P // r p ∈ S})
  have h₁ := finrank_redHom_of_isAcyclicBelow (k := k) (d := d)
    (K := linearOrderComplex {p : P // r p ∈ S}) (Set.toFinite _)
    (fun s hs => hd ▸ card_le_of_mem_orderComplex_rankSelected hr S s hs) (hd ▸ h)
  have h₂ : (linearOrderComplex {p : P // r p ∈ S}).reducedEulerChar =
      (orderComplex {p : P // r p ∈ S}).reducedEulerChar :=
    toPreAbstractSimplicialComplex_reducedEulerChar _
  have h₃ : (orderComplex {p : P // r p ∈ S}).reducedEulerChar =
      (orderComplex {p : {p : P // r p ∈ S} // True}).reducedEulerChar :=
    AcyclicCat.reducedEulerChar_orderComplex_congr
      { toFun := fun p => ⟨p, trivial⟩
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  rw [h₁, h₂, h₃, neg_one_pow_mul_reducedEulerChar_rankSelected hr hd fun _ => True]
  simp

end Action

end TopComb
