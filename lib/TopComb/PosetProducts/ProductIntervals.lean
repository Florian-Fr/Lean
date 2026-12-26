module

public import TopComb.Connectivity.NerveConn
public import TopComb.PosetProducts.ChainSupremum

/-!
# The intervals of a product of posets

Let `P` and `Q` be finite posets. In the product `P × Q`,

* the elements above `(a, b)` have an order complex with the connectivity of the join
  `Δ(P_{> a}) * Δ(Q_{> b})` (`TopComb.PosetProducts.sameConnectivity_prod_Ioi`);
* for `a < p` and `b < q`, the order complex of the open interval from `(a, b)` to `(p, q)` has the
  connectivity of the join of `Δ(a, p)`, `Δ(b, q)` and two points
  (`TopComb.PosetProducts.sameConnectivity_prod_Ioo`).

Both follow from `TopComb.PosetProducts.sameConnectivity_of_isLUB`: an element `x > a` is sent to
`(x, b)` and `y > b` to `(a, y)`; the two points are sent to `(p, b)` and `(a, q)`. The dimensions
agree by `TopComb.PosetProducts.card_lt_card_image_fst_add_card_image_snd`. Hence the homology of
these posets vanishes below the dimension, if this holds for the factors.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
* J. W. Walker, *Canonical homeomorphisms of posets*, European J. Combin. 9 (1988), 97–107.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopComb.Nerve
  TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopologicalSpace

universe u w

namespace TopComb.PosetProducts

/-! ### Chains in products -/

section Chains

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- A nonempty chain `τ` in `P × Q` has fewer elements than its two projections together. -/
theorem card_lt_card_image_fst_add_card_image_snd [DecidableEq P] [DecidableEq Q]
    {τ : Finset (P × Q)} (hne : τ.Nonempty) (hτ : IsChain (· ≤ ·) (τ : Set (P × Q))) :
    τ.card < (τ.image Prod.fst).card + (τ.image Prod.snd).card := by
  classical
  induction h : τ.card generalizing τ with
  | zero => exact absurd (Finset.card_eq_zero.1 h) hne.ne_empty
  | succ n ih =>
    obtain ⟨m, hm, hmax⟩ := IsChain.exists_isGreatest hτ τ.finite_toSet hne
    have hm : m ∈ τ := hm
    have hcard : (τ.erase m).card = n := by rw [Finset.card_erase_of_mem hm, h]; rfl
    rcases (τ.erase m).eq_empty_or_nonempty with h0 | h1
    · rw [h0, Finset.card_empty] at hcard
      have h₁ := Finset.card_pos.2 (hne.image Prod.fst)
      have h₂ := Finset.card_pos.2 (hne.image Prod.snd)
      omega
    have hch : IsChain (· ≤ ·) ((τ.erase m : Finset _) : Set (P × Q)) :=
      hτ.mono (Finset.coe_subset.2 (Finset.erase_subset m τ))
    have key := ih h1 hch hcard
    obtain ⟨k, hk, hkmax⟩ := IsChain.exists_isGreatest hch (τ.erase m).finite_toSet h1
    have hkm : k < m := lt_of_le_of_ne (hmax (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)
    have hle₁ : ((τ.erase m).image Prod.fst).card ≤ (τ.image Prod.fst).card :=
      Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset m τ))
    have hle₂ : ((τ.erase m).image Prod.snd).card ≤ (τ.image Prod.snd).card :=
      Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset m τ))
    rcases lt_or_eq_of_le hkm.le.1 with h' | h'
    · have : ((τ.erase m).image Prod.fst).card < (τ.image Prod.fst).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨Finset.image_subset_image (Finset.erase_subset m τ), fun he => ?_⟩)
        have := Finset.mem_image_of_mem Prod.fst hm
        rw [← he] at this
        obtain ⟨l, hl, hlm⟩ := Finset.mem_image.1 this
        exact absurd (hlm ▸ (hkmax hl).1) (not_le_of_gt h')
      omega
    · have h'' : k.2 < m.2 := lt_of_le_of_ne hkm.le.2 fun he => hkm.ne (Prod.ext h' he)
      have : ((τ.erase m).image Prod.snd).card < (τ.image Prod.snd).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨Finset.image_subset_image (Finset.erase_subset m τ), fun he => ?_⟩)
        have := Finset.mem_image_of_mem Prod.snd hm
        rw [← he] at this
        obtain ⟨l, hl, hlm⟩ := Finset.mem_image.1 this
        exact absurd (hlm ▸ (hkmax hl).2) (not_le_of_gt h'')
      omega

/-- The supremum of a finite set of elements of a subset `Z` of `P × Q` with totally ordered
projections. -/
theorem exists_isLUB_of_isChain_fst_snd {Z : Set (P × Q)} {S : Set Z} (hS : S.Finite)
    (hne : S.Nonempty) (h₁ : IsChain (· ≤ ·) ((fun z : Z => z.1.1) '' S))
    (h₂ : IsChain (· ≤ ·) ((fun z : Z => z.1.2) '' S))
    (hZ : ∀ z ∈ S, ∀ z' ∈ S, z.1 ≤ (z.1.1, z'.1.2) → (z.1.1, z'.1.2) ∈ Z) :
    ∃ x : Z, IsLUB S x := by
  obtain ⟨-, ⟨z, hz, rfl⟩, hm⟩ := IsChain.exists_isGreatest h₁ (hS.image _) (hne.image _)
  obtain ⟨-, ⟨z', hz', rfl⟩, hm'⟩ := IsChain.exists_isGreatest h₂ (hS.image _) (hne.image _)
  refine ⟨⟨(z.1.1, z'.1.2), hZ z hz z' hz' ⟨le_rfl, hm' ⟨z, hz, rfl⟩⟩⟩,
    fun x hx => ⟨hm ⟨x, hx, rfl⟩, hm' ⟨x, hx, rfl⟩⟩, fun x hx => ⟨(hx hz).1, (hx hz').2⟩⟩

/-- The image of a chain under a function that maps comparable elements to comparable elements. -/
theorem isChain_image_of_comparable {W X : Type*} [PartialOrder W] [PartialOrder X] {f : W → X}
    (hf : ∀ w w', w ≤ w' → f w ≤ f w' ∨ f w' ≤ f w) {S : Set W} (hS : IsChain (· ≤ ·) S) :
    IsChain (· ≤ ·) (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  rcases hS hx hy fun h => hne (congrArg f h) with h | h
  · exact hf x y h
  · exact (hf y x h).symm

theorem finite_sumLex {A B : Type*} [Finite A] [Finite B] : Finite (A ⊕ₗ B) :=
  Finite.of_equiv (A ⊕ B) toLex

/-- A chain in an ordinal sum from a chain in each summand. -/
theorem exists_mem_orderComplex_sumLex {A B : Type*} [PartialOrder A] [PartialOrder B]
    {s : Finset A} {t : Finset B} (hs : IsChain (· ≤ ·) (s : Set A))
    (ht : IsChain (· ≤ ·) (t : Set B)) (hne : 0 < s.card + t.card) :
    ∃ σ ∈ orderComplex (A ⊕ₗ B), σ.card = s.card + t.card := by
  classical
  refine ⟨(s.disjSum t).map toLex.toEmbedding, mem_orderComplex_iff'.2 ⟨?_, ?_⟩, ?_⟩
  · rw [← Finset.card_pos, Finset.card_map, Finset.card_disjSum]
    exact hne
  · intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
    rcases x with x | x <;> rcases y with y | y
    · exact (hs.total (Finset.inl_mem_disjSum.1 hx') (Finset.inl_mem_disjSum.1 hy')).imp
        Sum.Lex.inl_le_inl_iff.2 Sum.Lex.inl_le_inl_iff.2
    · exact .inl (Sum.Lex.inl_le_inr _ _)
    · exact .inr (Sum.Lex.inl_le_inr _ _)
    · exact (ht.total (Finset.inr_mem_disjSum.1 hx') (Finset.inr_mem_disjSum.1 hy')).imp
        Sum.Lex.inr_le_inr_iff.2 Sum.Lex.inr_le_inr_iff.2
  · rw [Finset.card_map, Finset.card_disjSum]

/-- The elements of a chain in a subset. -/
theorem isChain_subtype {P : Type*} [PartialOrder P] {S : Set P} [DecidablePred (· ∈ S)]
    {s : Finset P} (hs : IsChain (· ≤ ·) (s : Set P)) :
    IsChain (· ≤ ·) ((s.subtype (· ∈ S) : Finset S) : Set S) :=
  fun _ hx _ hy h => hs (Finset.mem_subtype.1 hx) (Finset.mem_subtype.1 hy)
    fun h' => h (Subtype.ext h')

/-- The projections of a chain in `P × Q`. -/
theorem isChain_image_fst [DecidableEq P] {T : Finset (P × Q)}
    (hT : IsChain (· ≤ ·) (T : Set (P × Q))) :
    IsChain (· ≤ ·) ((T.image Prod.fst : Finset P) : Set P) := by
  rw [Finset.coe_image]
  exact isChain_image_of_comparable (fun _ _ h => .inl (monotone_fst h)) hT

theorem isChain_image_snd [DecidableEq Q] {T : Finset (P × Q)}
    (hT : IsChain (· ≤ ·) (T : Set (P × Q))) :
    IsChain (· ≤ ·) ((T.image Prod.snd : Finset Q) : Set Q) := by
  rw [Finset.coe_image]
  exact isChain_image_of_comparable (fun _ _ h => .inl (monotone_snd h)) hT

/-- A chain of elements above `(a, b)` has at most as many elements as its two projections without
`a` and `b`. -/
theorem card_le_card_erase_add_card_erase [DecidableEq P] [DecidableEq Q] {T : Finset (P × Q)}
    (hTc : IsChain (· ≤ ·) (T : Set (P × Q))) {a : P} {b : Q} (hT : ∀ z ∈ T, (a, b) < z) :
    T.card ≤ ((T.image Prod.fst).erase a).card + ((T.image Prod.snd).erase b).card := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  have hcard := card_lt_card_image_fst_add_card_image_snd hne hTc
  have h₃ := Finset.pred_card_le_card_erase (s := T.image Prod.fst) (a := a)
  have h₄ := Finset.pred_card_le_card_erase (s := T.image Prod.snd) (a := b)
  by_cases ha : a ∈ T.image Prod.fst
  · have hb : b ∉ T.image Prod.snd := fun hb => by
      obtain ⟨z, hz, hza⟩ := Finset.mem_image.1 ha
      obtain ⟨z', hz', hzb⟩ := Finset.mem_image.1 hb
      rcases hTc.total hz hz' with h | h
      · exact (hT z hz).ne' (Prod.ext hza (le_antisymm (hzb ▸ h.2) (hT z hz).le.2))
      · exact (hT z' hz').ne' (Prod.ext (le_antisymm (hza ▸ h.1) (hT z' hz').le.1) hzb)
    rw [Finset.erase_eq_of_notMem hb]
    omega
  · rw [Finset.erase_eq_of_notMem ha]
    omega

theorem isChain_map_subtype {X : Type*} [PartialOrder X] {S : Set X} {τ : Finset S}
    (h : IsChain (· ≤ ·) (τ : Set S)) :
    IsChain (· ≤ ·) ((τ.map (Function.Embedding.subtype _) : Finset X) : Set X) := by
  rw [Finset.coe_map]
  exact isChain_image_of_comparable (f := fun x : S => x.1) (fun x y (h : x ≤ y) => .inl h) h

end Chains

/-! ### The elements above an element -/

section Ioi

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] (a : P) (b : Q)

/-- The function `P_{> a} ⊕ Q_{> b} → (P × Q)_{> (a, b)}`. -/
def ioiEmb : Set.Ioi a ⊕ₗ Set.Ioi b → Set.Ioi (a, b) := fun w => Sum.elim
  (fun x => ⟨(x.1, b), Prod.mk_lt_mk.2 (.inl ⟨x.2, le_rfl⟩)⟩)
  (fun y => ⟨(a, y.1), Prod.mk_lt_mk.2 (.inr ⟨le_rfl, y.2⟩)⟩) (ofLex w)

/-- The order complex of `(P × Q)_{> (a, b)}` has the same connectivity as that of the ordinal sum
of `P_{> a}` and `Q_{> b}`, which is the join of the order complexes. -/
theorem sameConnectivity_prod_Ioi [Finite P] [Finite Q] : SameConnectivity.{u, u, w}
    (orderComplex (Set.Ioi a ⊕ₗ Set.Ioi b)).toPreAbstractSimplicialComplex
    (orderComplex (Set.Ioi (a, b))).toPreAbstractSimplicialComplex := by
  have := finite_sumLex (A := Set.Ioi a) (B := Set.Ioi b)
  refine sameConnectivity_of_isLUB (ioiEmb a b) (fun σ hσ => ?_) ?_
  · obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hσ
    refine exists_isLUB_of_isChain_fst_snd (σ.finite_toSet.image _) (Set.Nonempty.image _ hne) ?_ ?_
      fun z _ z' _ h => lt_of_lt_of_le z.2 h
    · rw [Set.image_image]
      refine isChain_image_of_comparable ?_ hch
      rintro (x | x) (y | y) h
      · exact .inl ((Sum.Lex.inl_le_inl_iff (α := Set.Ioi a) (β := Set.Ioi b)).1 h)
      · exact .inr x.2.le
      · exact absurd h Sum.Lex.not_inr_le_inl
      · exact .inl le_rfl
    · rw [Set.image_image]
      refine isChain_image_of_comparable ?_ hch
      rintro (x | x) (y | y) h
      · exact .inl le_rfl
      · exact .inl y.2.le
      · exact absurd h Sum.Lex.not_inr_le_inl
      · exact .inl ((Sum.Lex.inr_le_inr_iff (α := Set.Ioi a) (β := Set.Ioi b)).1 h)
  · rintro ⟨⟨x, y⟩, h⟩
    have hle : (a, b) ≤ (x, y) := le_of_lt h
    rcases lt_or_eq_of_le hle.1 with hx | rfl
    · refine ⟨toLex (.inl ⟨x, hx⟩), ⟨le_rfl, hle.2⟩, ?_⟩
      rintro (z | z) hz
      · exact .inl (Sum.Lex.inl_le_inl_iff.2 hz.1)
      · exact .inr (Sum.Lex.inl_le_inr _ _)
    · have hy : b < y := by simpa using h
      refine ⟨toLex (.inr ⟨y, hy⟩), le_rfl, ?_⟩
      rintro (z | z) hz
      · exact .inl (Sum.Lex.inl_le_inr _ _)
      · exact .inl (Sum.Lex.inr_le_inr_iff.2 hz.2)

/-- Every chain in `(P × Q)_{> (a, b)}` has at most as many elements as some chain in the ordinal
sum of `P_{> a}` and `Q_{> b}`. -/
theorem exists_card_le_prod_Ioi (τ : Finset (Set.Ioi (a, b)))
    (hτ : τ ∈ (orderComplex (Set.Ioi (a, b))).toPreAbstractSimplicialComplex) :
    ∃ σ ∈ (orderComplex (Set.Ioi a ⊕ₗ Set.Ioi b)).toPreAbstractSimplicialComplex,
      τ.card ≤ σ.card := by
  classical
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hτ
  let T : Finset (P × Q) := τ.map (Function.Embedding.subtype _)
  have hT (z : P × Q) (hz : z ∈ T) : (a, b) < z := by
    obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hz
    exact z.2
  have hTc : IsChain (· ≤ ·) (T : Set (P × Q)) := isChain_map_subtype hch
  have hTcard : T.card = τ.card := Finset.card_map _
  have hτ0 := Finset.card_pos.2 hne
  have h₁ : (T.image Prod.fst).filter (· ∈ Set.Ioi a) = (T.image Prod.fst).erase a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Set.mem_Ioi]
    refine and_comm.trans (and_congr_left fun hx => ?_)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (hT z hz).le.1 h.symm⟩
  have h₂ : (T.image Prod.snd).filter (· ∈ Set.Ioi b) = (T.image Prod.snd).erase b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Set.mem_Ioi]
    refine and_comm.trans (and_congr_left fun hx => ?_)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (hT z hz).le.2 h.symm⟩
  have hle := card_le_card_erase_add_card_erase hTc hT
  have hs := isChain_subtype (S := Set.Ioi a) (isChain_image_fst hTc)
  have ht := isChain_subtype (S := Set.Ioi b) (isChain_image_snd hTc)
  have hs' := Finset.card_subtype (· ∈ Set.Ioi a) (T.image Prod.fst)
  have ht' := Finset.card_subtype (· ∈ Set.Ioi b) (T.image Prod.snd)
  rw [h₁] at hs'
  rw [h₂] at ht'
  obtain ⟨σ, hσ, hσc⟩ := exists_mem_orderComplex_sumLex hs ht (by omega)
  exact ⟨σ, hσ, by omega⟩

variable [Finite P] [Finite Q]

/-- If the homology of the order complexes of `P_{> a}` and `Q_{> b}` vanishes below the dimension,
the same holds for `(P × Q)_{> (a, b)}`. -/
theorem isAcyclicBelowDim_prod_Ioi {R : Type w} [CommRing R]
    (hP : IsAcyclicBelowDim R (orderComplex (Set.Ioi a)).toPreAbstractSimplicialComplex)
    (hQ : IsAcyclicBelowDim R (orderComplex (Set.Ioi b)).toPreAbstractSimplicialComplex) :
    IsAcyclicBelowDim R (orderComplex (Set.Ioi (a, b))).toPreAbstractSimplicialComplex := by
  classical
  refine (sameConnectivity_prod_Ioi a b).isAcyclicBelowDim (exists_card_le_prod_Ioi a b) ?_
  rw [← map_join_orderComplex_sumLex, isAcyclicBelowDim_map_iff toLex.injective]
  exact hP.join hQ

/-- If the order complexes of `P_{> a}` and `Q_{> b}` are connected up to the dimension, the same
holds for `(P × Q)_{> (a, b)}`. -/
theorem isConnBelowDim_prod_Ioi
    (hP : IsConnBelowDim (orderComplex (Set.Ioi a)).toPreAbstractSimplicialComplex)
    (hQ : IsConnBelowDim (orderComplex (Set.Ioi b)).toPreAbstractSimplicialComplex) :
    IsConnBelowDim (orderComplex (Set.Ioi (a, b))).toPreAbstractSimplicialComplex := by
  classical
  refine (sameConnectivity_prod_Ioi.{u, 0} a b).isConnBelowDim (exists_card_le_prod_Ioi a b) ?_
  rw [← map_join_orderComplex_sumLex, isConnBelowDim_map_iff toLex.injective]
  exact hP.join hQ

end Ioi

/-! ### The elements below an element -/

section Iio

/-- The order complex of the dual poset. -/
theorem map_orderComplex_dual {X Y : Type*} [PartialOrder X] [PartialOrder Y] [DecidableEq Y]
    (e : X ≃o Yᵒᵈ) : (orderComplex X).toPreAbstractSimplicialComplex.map
      (fun x => OrderDual.ofDual (e x)) = (orderComplex Y).toPreAbstractSimplicialComplex := by
  classical
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 hσ
    refine mem_orderComplex_iff'.2 ⟨hne.image _, fun x hx y hy => ?_⟩
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    exact (hch x hx' y hy').symm.imp (fun h => e.monotone h) fun h => e.monotone h
  · intro hτ
    obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 hτ
    refine ⟨τ.image fun y => e.symm (OrderDual.toDual y), mem_orderComplex_iff'.2
      ⟨hne.image _, fun x hx y hy => ?_⟩, ?_⟩
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      exact (hch x hx' y hy').symm.imp (fun h => e.symm.monotone h) fun h => e.symm.monotone h
    · rw [Finset.image_image]
      simp [Function.comp_def]

theorem isAcyclicBelowDim_orderComplex_dual_iff {R X Y : Type*} [CommRing R] [PartialOrder X]
    [PartialOrder Y] (e : X ≃o Yᵒᵈ) :
    IsAcyclicBelowDim R (orderComplex X).toPreAbstractSimplicialComplex ↔
      IsAcyclicBelowDim R (orderComplex Y).toPreAbstractSimplicialComplex := by
  classical
  rw [← map_orderComplex_dual e]
  exact (isAcyclicBelowDim_map_iff (OrderDual.ofDual.injective.comp e.injective)).symm

theorem isConnBelowDim_orderComplex_dual_iff {X Y : Type*} [PartialOrder X]
    [PartialOrder Y] (e : X ≃o Yᵒᵈ) :
    IsConnBelowDim (orderComplex X).toPreAbstractSimplicialComplex ↔
      IsConnBelowDim (orderComplex Y).toPreAbstractSimplicialComplex := by
  classical
  rw [← map_orderComplex_dual e]
  exact (isConnBelowDim_map_iff (OrderDual.ofDual.injective.comp e.injective)).symm

/-- The elements above an element of the dual poset. -/
def ioiToDualIso {X : Type*} [PartialOrder X] (x : X) :
    Set.Ioi (OrderDual.toDual x) ≃o (Set.Iio x)ᵒᵈ where
  toFun y := OrderDual.toDual ⟨OrderDual.ofDual y.1, y.2⟩
  invFun y := ⟨OrderDual.toDual (OrderDual.ofDual y).1, (OrderDual.ofDual y).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The elements above an element of the product of the dual posets. -/
def ioiProdDualIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (a : P) (b : Q) :
    Set.Ioi (OrderDual.toDual a, OrderDual.toDual b) ≃o (Set.Iio (a, b))ᵒᵈ where
  toFun y := OrderDual.toDual ⟨(OrderDual.ofDual y.1.1, OrderDual.ofDual y.1.2), y.2⟩
  invFun y := ⟨(OrderDual.toDual (OrderDual.ofDual y).1.1,
    OrderDual.toDual (OrderDual.ofDual y).1.2), (OrderDual.ofDual y).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q] (a : P) (b : Q)

/-- If the homology of the order complexes of `P_{< a}` and `Q_{< b}` vanishes below the dimension,
the same holds for `(P × Q)_{< (a, b)}`. -/
theorem isAcyclicBelowDim_prod_Iio {R : Type w} [CommRing R]
    (hP : IsAcyclicBelowDim R (orderComplex (Set.Iio a)).toPreAbstractSimplicialComplex)
    (hQ : IsAcyclicBelowDim R (orderComplex (Set.Iio b)).toPreAbstractSimplicialComplex) :
    IsAcyclicBelowDim R (orderComplex (Set.Iio (a, b))).toPreAbstractSimplicialComplex := by
  exact (isAcyclicBelowDim_orderComplex_dual_iff (ioiProdDualIso a b)).1
    (isAcyclicBelowDim_prod_Ioi _ _
    ((isAcyclicBelowDim_orderComplex_dual_iff (ioiToDualIso a)).2 hP)
    ((isAcyclicBelowDim_orderComplex_dual_iff (ioiToDualIso b)).2 hQ))

/-- If the order complexes of `P_{< a}` and `Q_{< b}` are connected up to the dimension, the same
holds for `(P × Q)_{< (a, b)}`. -/
theorem isConnBelowDim_prod_Iio
    (hP : IsConnBelowDim (orderComplex (Set.Iio a)).toPreAbstractSimplicialComplex)
    (hQ : IsConnBelowDim (orderComplex (Set.Iio b)).toPreAbstractSimplicialComplex) :
    IsConnBelowDim (orderComplex (Set.Iio (a, b))).toPreAbstractSimplicialComplex := by
  exact (isConnBelowDim_orderComplex_dual_iff (ioiProdDualIso a b)).1 (isConnBelowDim_prod_Ioi _ _
    ((isConnBelowDim_orderComplex_dual_iff (ioiToDualIso a)).2 hP)
    ((isConnBelowDim_orderComplex_dual_iff (ioiToDualIso b)).2 hQ))

end Iio

/-! ### Open intervals -/

section Ioo

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {a p : P} {b q : Q}

/-- The function `((a, p) ⊕ (b, q)) ⊕ {0, 1} → ((a, b), (p, q))`, where `{0, 1}` is an antichain. -/
def iooEmb (hap : a < p) (hbq : b < q) :
    (Set.Ioo a p ⊕ₗ Set.Ioo b q) ⊕ₗ (PUnit.{u + 1} ⊕ PUnit.{u + 1}) → Set.Ioo (a, b) (p, q) :=
  fun w => Sum.elim (fun v => Sum.elim
    (fun x => ⟨(x.1, b), Prod.mk_lt_mk.2 (.inl ⟨x.2.1, le_rfl⟩),
      Prod.mk_lt_mk.2 (.inl ⟨x.2.2, hbq.le⟩)⟩)
    (fun y => ⟨(a, y.1), Prod.mk_lt_mk.2 (.inr ⟨le_rfl, y.2.1⟩),
      Prod.mk_lt_mk.2 (.inl ⟨hap, y.2.2.le⟩)⟩) (ofLex v))
    (Sum.elim (fun _ => ⟨(p, b), Prod.mk_lt_mk.2 (.inl ⟨hap, le_rfl⟩),
      Prod.mk_lt_mk.2 (.inr ⟨le_rfl, hbq⟩)⟩)
      fun _ => ⟨(a, q), Prod.mk_lt_mk.2 (.inr ⟨le_rfl, hbq⟩),
        Prod.mk_lt_mk.2 (.inl ⟨hap, le_rfl⟩)⟩) (ofLex w)

theorem fst_iooEmb (hap : a < p) (hbq : b < q)
    (w : (Set.Ioo a p ⊕ₗ Set.Ioo b q) ⊕ₗ (PUnit.{u + 1} ⊕ PUnit.{u + 1})) :
    (iooEmb hap hbq w).1.1 = a ∨ ((iooEmb hap hbq w).1.1 = p ∧ w = toLex (.inr (.inl ⟨⟩))) ∨
      ∃ x, w = toLex (.inl (toLex (.inl x))) := by
  rcases w with (x | x) | (x | x)
  · exact .inr (.inr ⟨x, rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inl rfl

theorem snd_iooEmb (hap : a < p) (hbq : b < q)
    (w : (Set.Ioo a p ⊕ₗ Set.Ioo b q) ⊕ₗ (PUnit.{u + 1} ⊕ PUnit.{u + 1})) :
    (iooEmb hap hbq w).1.2 = b ∨ ((iooEmb hap hbq w).1.2 = q ∧ w = toLex (.inr (.inr ⟨⟩))) ∨
      ∃ y, w = toLex (.inl (toLex (.inr y))) := by
  rcases w with (x | x) | (x | x)
  · exact .inl rfl
  · exact .inr (.inr ⟨x, rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl ⟨rfl, rfl⟩)

/-- The order complex of an open interval of a product has the same connectivity as that of the
ordinal sum of the intervals of the factors and of two incomparable points: this is the suspension
of the join of the order complexes of the intervals. -/
theorem sameConnectivity_prod_Ioo [Finite P] [Finite Q] (hap : a < p) (hbq : b < q) :
    SameConnectivity.{u, u, w} (orderComplex ((Set.Ioo a p ⊕ₗ Set.Ioo b q) ⊕ₗ
      (PUnit.{u + 1} ⊕ PUnit.{u + 1}))).toPreAbstractSimplicialComplex
      (orderComplex (Set.Ioo (a, b) (p, q))).toPreAbstractSimplicialComplex := by
  have := finite_sumLex (A := Set.Ioo a p) (B := Set.Ioo b q)
  have := finite_sumLex (A := Set.Ioo a p ⊕ₗ Set.Ioo b q) (B := PUnit.{u + 1} ⊕ PUnit.{u + 1})
  refine sameConnectivity_of_isLUB (iooEmb hap hbq) (fun σ hσ => ?_) ?_
  · obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hσ
    refine exists_isLUB_of_isChain_fst_snd (σ.finite_toSet.image _) (Set.Nonempty.image _ hne)
      ?_ ?_ ?_
    · rw [Set.image_image]
      refine isChain_image_of_comparable (fun w w' h => ?_) hch
      have hw := (iooEmb hap hbq w).2
      have hw' := (iooEmb hap hbq w').2
      rcases fst_iooEmb hap hbq w with h₁ | ⟨h₁, -⟩ | ⟨x, rfl⟩
      · exact .inl (h₁.le.trans hw'.1.le.1)
      · exact .inr (hw'.2.le.1.trans h₁.ge)
      · rcases fst_iooEmb hap hbq w' with h₁ | ⟨h₁, -⟩ | ⟨y, rfl⟩
        · exact .inr (h₁.le.trans hw.1.le.1)
        · exact .inl (hw.2.le.1.trans h₁.ge)
        · have h' : x ≤ y := Sum.Lex.inl_le_inl_iff.1 (Sum.Lex.inl_le_inl_iff.1 h)
          exact .inl h'
    · rw [Set.image_image]
      refine isChain_image_of_comparable (fun w w' h => ?_) hch
      have hw := (iooEmb hap hbq w).2
      have hw' := (iooEmb hap hbq w').2
      rcases snd_iooEmb hap hbq w with h₁ | ⟨h₁, -⟩ | ⟨x, rfl⟩
      · exact .inl (h₁.le.trans hw'.1.le.2)
      · exact .inr (hw'.2.le.2.trans h₁.ge)
      · rcases snd_iooEmb hap hbq w' with h₁ | ⟨h₁, -⟩ | ⟨y, rfl⟩
        · exact .inr (h₁.le.trans hw.1.le.2)
        · exact .inl (hw.2.le.2.trans h₁.ge)
        · have h' : x ≤ y := Sum.Lex.inr_le_inr_iff.1 (Sum.Lex.inl_le_inl_iff.1 h)
          exact .inl h'
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
      refine ⟨lt_of_lt_of_le (iooEmb hap hbq w).2.1 h, lt_of_le_of_ne
        ⟨(iooEmb hap hbq w).2.2.le.1, (iooEmb hap hbq w').2.2.le.2⟩ fun he => ?_⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
      rcases fst_iooEmb hap hbq w with h₃ | ⟨-, rfl⟩ | ⟨x, rfl⟩
      · exact hap.ne (h₃.symm.trans h₁)
      · rcases snd_iooEmb hap hbq w' with h₃ | ⟨-, rfl⟩ | ⟨y, rfl⟩
        · exact hbq.ne (h₃.symm.trans h₂)
        · rcases hch.total hw hw' with h | h
          · exact Sum.not_inl_le_inr (Sum.Lex.inr_le_inr_iff.1 h)
          · exact Sum.not_inr_le_inl (Sum.Lex.inr_le_inr_iff.1 h)
        · exact y.2.2.ne h₂
      · exact x.2.2.ne h₁
  · rintro ⟨⟨x, y⟩, h, h'⟩
    have hle : (a, b) ≤ (x, y) := le_of_lt h
    have hle' : (x, y) ≤ (p, q) := le_of_lt h'
    by_cases hy : b < y ∧ y < q
    · by_cases hx : a < x ∧ x < p
      · refine ⟨toLex (.inl (toLex (.inl ⟨x, hx⟩))), ⟨le_rfl, hle.2⟩, ?_⟩
        rintro ((z | z) | z) hz
        · exact .inl (Sum.Lex.inl_le_inl_iff.2 (Sum.Lex.inl_le_inl_iff.2 hz.1))
        · exact .inr (Sum.Lex.inl_le_inl_iff.2 (Sum.Lex.inl_le_inr _ _))
        · exact .inr (Sum.Lex.inl_le_inr _ _)
      · refine ⟨toLex (.inl (toLex (.inr ⟨y, hy⟩))), ⟨hle.1, le_rfl⟩, ?_⟩
        rintro ((z | z) | z) hz
        · exact .inl (Sum.Lex.inl_le_inl_iff.2 (Sum.Lex.inl_le_inr _ _))
        · exact .inl (Sum.Lex.inl_le_inl_iff.2 (Sum.Lex.inr_le_inr_iff.2 hz.2))
        · exact .inr (Sum.Lex.inl_le_inr _ _)
    · by_cases hx : a < x ∧ x < p
      · refine ⟨toLex (.inl (toLex (.inl ⟨x, hx⟩))), ⟨le_rfl, hle.2⟩, ?_⟩
        rintro ((z | z) | z) hz
        · exact .inl (Sum.Lex.inl_le_inl_iff.2 (Sum.Lex.inl_le_inl_iff.2 hz.1))
        · exact .inr (Sum.Lex.inl_le_inl_iff.2 (Sum.Lex.inl_le_inr _ _))
        · exact .inr (Sum.Lex.inl_le_inr _ _)
      · have hx' : x = a ∨ x = p := by
          by_contra h₀
          rw [not_or] at h₀
          exact hx ⟨lt_of_le_of_ne hle.1 (Ne.symm h₀.1), lt_of_le_of_ne hle'.1 h₀.2⟩
        have hy' : y = b ∨ y = q := by
          by_contra h₀
          rw [not_or] at h₀
          exact hy ⟨lt_of_le_of_ne hle.2 (Ne.symm h₀.1), lt_of_le_of_ne hle'.2 h₀.2⟩
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
        · exact absurd h (lt_irrefl _)
        · refine ⟨toLex (.inr (.inr ⟨⟩)), le_rfl, ?_⟩
          rintro (z | (z | z)) hz
          · exact .inl (Sum.Lex.inl_le_inr _ _)
          · exact absurd hz.1 (not_le_of_gt hap)
          · exact .inl le_rfl
        · refine ⟨toLex (.inr (.inl ⟨⟩)), le_rfl, ?_⟩
          rintro (z | (z | z)) hz
          · exact .inl (Sum.Lex.inl_le_inr _ _)
          · exact .inl le_rfl
          · exact absurd hz.2 (not_le_of_gt hbq)
        · exact absurd h' (lt_irrefl _)

/-- Every chain in `((a, b), (p, q))` has at most as many elements as some chain in the ordinal sum
of `(a, p)`, `(b, q)` and two incomparable points. -/
theorem exists_card_le_prod_Ioo (τ : Finset (Set.Ioo (a, b) (p, q)))
    (hτ : τ ∈ (orderComplex (Set.Ioo (a, b) (p, q))).toPreAbstractSimplicialComplex) :
    ∃ σ ∈ (orderComplex ((Set.Ioo a p ⊕ₗ Set.Ioo b q) ⊕ₗ
      (PUnit.{u + 1} ⊕ PUnit.{u + 1}))).toPreAbstractSimplicialComplex, τ.card ≤ σ.card := by
  classical
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hτ
  let T : Finset (P × Q) := τ.map (Function.Embedding.subtype _)
  have hT (z : P × Q) (hz : z ∈ T) : (a, b) < z ∧ z < (p, q) := by
    obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hz
    exact z.2
  have hTc : IsChain (· ≤ ·) (T : Set (P × Q)) := isChain_map_subtype hch
  have hTcard : T.card = τ.card := Finset.card_map _
  have hle := card_le_card_erase_add_card_erase hTc fun z hz => (hT z hz).1
  have h₁ : (T.image Prod.fst).filter (· ∈ Set.Ioo a p) = ((T.image Prod.fst).erase a).erase p := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Set.mem_Ioo]
    constructor
    · exact fun h => ⟨h.2.2.ne, h.2.1.ne', h.1⟩
    · rintro ⟨h, h', hx⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨hx, lt_of_le_of_ne (hT z hz).1.le.1 (Ne.symm h'), lt_of_le_of_ne (hT z hz).2.le.1 h⟩
  have h₂ : (T.image Prod.snd).filter (· ∈ Set.Ioo b q) = ((T.image Prod.snd).erase b).erase q := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Set.mem_Ioo]
    constructor
    · exact fun h => ⟨h.2.2.ne, h.2.1.ne', h.1⟩
    · rintro ⟨h, h', hx⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨hx, lt_of_le_of_ne (hT z hz).1.le.2 (Ne.symm h'), lt_of_le_of_ne (hT z hz).2.le.2 h⟩
  have hle' : ((T.image Prod.fst).erase a).card + ((T.image Prod.snd).erase b).card ≤
      (((T.image Prod.fst).erase a).erase p).card +
        (((T.image Prod.snd).erase b).erase q).card + 1 := by
    have h₃ := Finset.pred_card_le_card_erase (s := (T.image Prod.fst).erase a) (a := p)
    have h₄ := Finset.pred_card_le_card_erase (s := (T.image Prod.snd).erase b) (a := q)
    by_cases hp : p ∈ (T.image Prod.fst).erase a
    · have hq : q ∉ (T.image Prod.snd).erase b := fun hq => by
        obtain ⟨z, hz, hzp⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hp)
        obtain ⟨z', hz', hzq⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hq)
        rcases hTc.total hz hz' with h | h
        · exact (hT z' hz').2.ne (Prod.ext (le_antisymm (hT z' hz').2.le.1 (hzp ▸ h.1)) hzq)
        · exact (hT z hz).2.ne (Prod.ext hzp (le_antisymm (hT z hz).2.le.2 (hzq ▸ h.2)))
      rw [Finset.erase_eq_of_notMem hq]
      omega
    · rw [Finset.erase_eq_of_notMem hp]
      omega
  have hs := isChain_subtype (S := Set.Ioo a p) (isChain_image_fst hTc)
  have ht := isChain_subtype (S := Set.Ioo b q) (isChain_image_snd hTc)
  have hs' := Finset.card_subtype (· ∈ Set.Ioo a p) (T.image Prod.fst)
  have ht' := Finset.card_subtype (· ∈ Set.Ioo b q) (T.image Prod.snd)
  rw [h₁] at hs'
  rw [h₂] at ht'
  have h₀ : IsChain (· ≤ ·)
      (({Sum.inl ⟨⟩} : Finset (PUnit.{u + 1} ⊕ PUnit.{u + 1})) :
        Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) := by
    rw [Finset.coe_singleton]
    exact IsChain.singleton
  rcases Nat.eq_zero_or_pos (((T.image Prod.fst).subtype (· ∈ Set.Ioo a p)).card +
    ((T.image Prod.snd).subtype (· ∈ Set.Ioo b q)).card) with h0 | hpos
  · obtain ⟨σ, hσ, hσc⟩ := exists_mem_orderComplex_sumLex
      (s := (∅ : Finset (Set.Ioo a p ⊕ₗ Set.Ioo b q))) (by simp) h₀ (by simp)
    refine ⟨σ, hσ, ?_⟩
    rw [Finset.card_singleton] at hσc
    omega
  · obtain ⟨σ, hσ, hσc⟩ := exists_mem_orderComplex_sumLex hs ht hpos
    obtain ⟨ρ, hρ, hρc⟩ := exists_mem_orderComplex_sumLex (mem_orderComplex_iff.1 hσ).2 h₀
      (by simp)
    refine ⟨ρ, hρ, ?_⟩
    rw [Finset.card_singleton] at hρc
    omega

theorem card_le_one_of_mem_orderComplex_two {τ : Finset (PUnit.{u + 1} ⊕ PUnit.{u + 1})}
    (hτ : τ ∈ (orderComplex (PUnit.{u + 1} ⊕ PUnit.{u + 1})).toPreAbstractSimplicialComplex) :
    τ.card ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  have h := (mem_orderComplex_iff'.1 hτ).2 x hx y hy
  rcases x with x | x <;> rcases y with y | y <;> simp_all

variable [Finite P] [Finite Q]

/-- If the homology of the order complexes of the open intervals `(a, p)` and `(b, q)` vanishes
below the dimension, the same holds for the open interval from `(a, b)` to `(p, q)`. -/
theorem isAcyclicBelowDim_prod_Ioo {R : Type w} [CommRing R] (hap : a < p) (hbq : b < q)
    (hP : IsAcyclicBelowDim R (orderComplex (Set.Ioo a p)).toPreAbstractSimplicialComplex)
    (hQ : IsAcyclicBelowDim R (orderComplex (Set.Ioo b q)).toPreAbstractSimplicialComplex) :
    IsAcyclicBelowDim R (orderComplex (Set.Ioo (a, b) (p, q))).toPreAbstractSimplicialComplex := by
  classical
  refine (sameConnectivity_prod_Ioo hap hbq).isAcyclicBelowDim exists_card_le_prod_Ioo ?_
  rw [← map_join_orderComplex_sumLex, isAcyclicBelowDim_map_iff toLex.injective]
  refine IsAcyclicBelowDim.join ?_ fun τ hτ =>
    (isAcyclicBelow_one_of_mem hτ).mono (card_le_one_of_mem_orderComplex_two hτ)
  rw [← map_join_orderComplex_sumLex, isAcyclicBelowDim_map_iff toLex.injective]
  exact hP.join hQ

/-- If the order complexes of the open intervals `(a, p)` and `(b, q)` are connected up to the
dimension, the same holds for the open interval from `(a, b)` to `(p, q)`. -/
theorem isConnBelowDim_prod_Ioo (hap : a < p) (hbq : b < q)
    (hP : IsConnBelowDim (orderComplex (Set.Ioo a p)).toPreAbstractSimplicialComplex)
    (hQ : IsConnBelowDim (orderComplex (Set.Ioo b q)).toPreAbstractSimplicialComplex) :
    IsConnBelowDim (orderComplex (Set.Ioo (a, b) (p, q))).toPreAbstractSimplicialComplex := by
  classical
  refine (sameConnectivity_prod_Ioo.{u, 0} hap hbq).isConnBelowDim exists_card_le_prod_Ioo ?_
  rw [← map_join_orderComplex_sumLex, isConnBelowDim_map_iff toLex.injective]
  have := finite_sumLex (A := Set.Ioo a p) (B := Set.Ioo b q)
  refine IsConnBelowDim.join ?_ fun τ hτ => ?_
  · rw [← map_join_orderComplex_sumLex, isConnBelowDim_map_iff toLex.injective]
    exact hP.join hQ
  · rw [Nat.sub_eq_zero_of_le (card_le_one_of_mem_orderComplex_two hτ), isConnBelow_zero]
    exact NerveConn.nonempty_poly_of_mem hτ

end Ioo

end TopComb.PosetProducts
