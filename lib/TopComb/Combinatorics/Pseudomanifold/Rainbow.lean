module

public import TopComb.Combinatorics.Pseudomanifold.Stacking

/-!
# Many rainbow facets

Let `K` be a finite weak `(n + 1)`-pseudomanifold whose boundary is a carried subdivision `L` of
an `n`-pseudomanifold `B` with connected links (`n ≥ 1`), and let `c` be a Sperner coloring of `K`
with respect to `B` (colors are vertices of `B`). We show (arXiv:1701.04955, Theorem 4.7) that the
rainbow facets of `K` have at least `(f - 2) / n` pairwise distinct color sets, where `f` is the
number of facets of `B`, and at least `(f - 1) / n` of them unless `B` is stacked
(`numFacets_le_of_carriedSubdivision`).

The proof is by induction on the number of vertices of `B`.
* If `B` is the boundary of a simplex, Lemma 4.6 gives one rainbow facet.
* If `B` has a vertex `v` whose link is the boundary of a simplex `W` and `W ∉ B`, unstack `v`
  (`unstack B v W`). The subdivision `L` is a carried subdivision of the unstacked complex
  (`IsCarriedSubdivision.unstack`), and recoloring `v` by a suitable `w ∈ W` loses at least one
  color set; the unstacked complex has `n` facets fewer.
* Otherwise, by Lemma 4.3 every color set contains at most `n` facets of `B`, and by Lemma 4.6
  every facet of `B` lies in a color set.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.Pseudomanifold

variable {ι β : Type*} [DecidableEq β]

/-! ### The star of a vertex whose link is the boundary of a simplex -/

section Star

variable {B : PreAbstractSimplicialComplex β} {n : ℕ} {v : β} {W : Finset β}
  (hn : 1 ≤ n) (hW : W.card = n + 1) (hlink : link B {v} = simplexBoundary W) (hWB : W ∉ B)
include hn hW hlink hWB

/-- The faces of `B` inside `insert v W` are the nonempty subsets other than `W` and
`insert v W`. -/
theorem mem_restrictTo_insert_iff {μ : Finset β} :
    μ ∈ restrictTo B (insert v W) ↔
      μ.Nonempty ∧ μ ⊆ insert v W ∧ μ ≠ W ∧ μ ≠ insert v W := by
  have hvW := notMem_of_link_eq hn hW hlink
  rw [mem_restrictTo]
  constructor
  · rintro ⟨hμ, hμX⟩
    refine ⟨nonempty_of_mem hμ, hμX, fun h => hWB (h ▸ hμ), fun h => ?_⟩
    have hvμ : v ∈ μ := h ▸ Finset.mem_insert_self v W
    have := (erase_subset_of_link_eq hW hlink hμ hvμ).2
    rw [h, Finset.erase_insert hvW] at this
    exact this rfl
  · rintro ⟨hne, hμX, hμW, hμX'⟩
    refine ⟨?_, hμX⟩
    by_cases hvμ : v ∈ μ
    · have hsub : μ.erase v ⊆ W := Finset.subset_insert_iff.mp hμX
      have hne' : μ.erase v ≠ W := fun h => hμX' (by rw [← h, Finset.insert_erase hvμ])
      have := insert_mem_of_link_eq hn hW hlink hsub hne'
      rwa [Finset.insert_erase hvμ] at this
    · exact mem_of_link_eq hn hW hlink ((Finset.subset_insert_iff_of_notMem hvμ).mp hμX) hμW hne

/-- The faces of `B` inside `insert v W` form a weak `n`-pseudomanifold whose boundary ridges
are the `n`-subsets of `W`. -/
theorem isWeakPseudomanifold_restrictTo_insert :
    (restrictTo B (insert v W)).IsWeakPseudomanifold n ∧ ∀ μ,
      (restrictTo B (insert v W)).IsBoundaryRidge n μ ↔ μ ⊆ W ∧ μ.card = n := by
  have hvW := notMem_of_link_eq hn hW hlink
  set X := insert v W with hX
  have hXc : X.card = n + 2 := by rw [hX, Finset.card_insert_of_notMem hvW, hW]
  have hmem : ∀ {μ : Finset β}, μ ∈ restrictTo B X ↔
      μ.Nonempty ∧ μ ⊆ X ∧ μ ≠ W ∧ μ ≠ X := fun {μ} =>
    mem_restrictTo_insert_iff hn hW hlink hWB
  have hvX : v ∈ X := Finset.mem_insert_self v W
  have hXerase : X.erase v = W := Finset.erase_insert hvW
  -- the facets are the `X.erase y` with `y ∈ W`
  have hfacet : ∀ {y}, y ∈ X → y ≠ v → X.erase y ∈ restrictTo B X := by
    intro y hy hyv
    refine hmem.mpr ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy, hXc]; omega),
      Finset.erase_subset y X, fun h => hvW ?_, fun h => Finset.notMem_erase y X (by rw [h]; exact hy)⟩
    rw [← h]
    exact Finset.mem_erase.mpr ⟨fun h' => hyv h'.symm, hvX⟩
  have hinc : ∀ ρ : Finset β, ρ ⊆ X → ρ.card = n →
      (restrictTo B X).incidentFacets n ρ = (fun y => X.erase y) '' ↑((X \ ρ).erase v) := by
    intro ρ hρX hρc
    ext σ
    simp only [mem_incidentFacets_iff, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨hσ, hρσ, hσc⟩
      obtain ⟨-, hσX, hσW, -⟩ := hmem.mp hσ
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset hσX, hXc, hσc]; omega : (X \ σ).card = 1)
      have hyX : y ∈ X \ σ := hy ▸ Finset.mem_singleton_self y
      have hσeq : σ = X.erase y := by
        ext t
        constructor
        · intro ht
          refine Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hyX).2 (h ▸ ht), hσX ht⟩
        · intro ht
          obtain ⟨hty, htX⟩ := Finset.mem_erase.mp ht
          by_contra htσ
          have : t ∈ X \ σ := Finset.mem_sdiff.mpr ⟨htX, htσ⟩
          rw [hy] at this
          exact hty (Finset.mem_singleton.mp this)
      refine ⟨y, ⟨fun h => hσW ?_, (Finset.mem_sdiff.mp hyX).1,
        fun h => (Finset.mem_sdiff.mp hyX).2 (hρσ h)⟩, hσeq.symm⟩
      rw [hσeq, h, hXerase]
    · rintro ⟨y, ⟨hyv, hyX, hyρ⟩, rfl⟩
      refine ⟨hfacet hyX hyv, fun t ht => Finset.mem_erase.mpr ⟨fun h => hyρ (h ▸ ht), hρX ht⟩,
        ?_⟩
      rw [Finset.card_erase_of_mem hyX, hXc]
      rfl
  have hencard : ∀ ρ : Finset β, ρ ⊆ X → ρ.card = n →
      ((restrictTo B X).incidentFacets n ρ).encard = ((X \ ρ).erase v).card := by
    intro ρ hρX hρc
    rw [hinc ρ hρX hρc, (Finset.erase_injOn X).mono (fun y hy => ?_) |>.encard_image,
      Set.encard_coe_eq_coe_finsetCard]
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_coe.mp hy))).1
  have hdiff : ∀ ρ : Finset β, ρ ⊆ X → ρ.card = n → (X \ ρ).card = 2 := by
    intro ρ hρX hρc
    rw [Finset.card_sdiff_of_subset hρX, hXc, hρc]
    omega
  have hpure : (restrictTo B X).IsPure n := by
    refine isPure_iff.mpr fun μ hμ => ?_
    obtain ⟨-, hμX, hμW, hμX'⟩ := hmem.mp hμ
    obtain ⟨b, hbW, hbμ⟩ : ∃ b ∈ W, b ∉ μ := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      by_cases hvμ : v ∈ μ
      · exact hμX' (Finset.Subset.antisymm hμX (Finset.insert_subset hvμ h))
      · exact hμW (Finset.Subset.antisymm ((Finset.subset_insert_iff_of_notMem hvμ).mp hμX) h)
    have hbX : b ∈ X := Finset.mem_insert_of_mem hbW
    refine ⟨X.erase b, hfacet hbX (fun h => hvW (h ▸ hbW)),
      fun t ht => Finset.mem_erase.mpr ⟨fun h => hbμ (h ▸ ht), hμX ht⟩, ?_⟩
    rw [Finset.card_erase_of_mem hbX, hXc]
    rfl
  have hcardv : ∀ ρ : Finset β, ρ ⊆ X → ρ.card = n →
      (((X \ ρ).erase v).card = 1 ↔ v ∉ ρ) := by
    intro ρ hρX hρc
    have h2 := hdiff ρ hρX hρc
    by_cases hvρ : v ∈ ρ
    · rw [Finset.erase_eq_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 hvρ), h2]
      simp [hvρ]
    · rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hvX, hvρ⟩), h2]
      simp [hvρ]
  refine ⟨isWeakPseudomanifold_iff.mpr ⟨hpure, fun ρ hρ => ?_⟩, fun μ => ?_⟩
  · obtain ⟨hρB, hρc⟩ := isRidge_iff.mp hρ
    have hρX := (hmem.mp hρB).2.1
    rw [hencard ρ hρX hρc]
    have := Finset.card_erase_le (s := X \ ρ) (a := v)
    rw [hdiff ρ hρX hρc] at this
    exact_mod_cast this
  · rw [isBoundaryRidge_iff, isRidge_iff]
    constructor
    · rintro ⟨⟨hμ, hμc⟩, h1⟩
      have hμX := (hmem.mp hμ).2.1
      rw [hencard μ hμX hμc] at h1
      have hvμ := (hcardv μ hμX hμc).mp (by exact_mod_cast h1)
      exact ⟨(Finset.subset_insert_iff_of_notMem hvμ).mp hμX, hμc⟩
    · rintro ⟨hμW, hμc⟩
      have hμX : μ ⊆ X := hμW.trans (Finset.subset_insert v W)
      have hvμ : v ∉ μ := fun h => hvW (hμW h)
      refine ⟨⟨hmem.mpr ⟨Finset.card_pos.mp (by omega), hμX, fun h => by rw [h] at hμc; omega,
        fun h => by rw [h] at hμc; omega⟩, hμc⟩, ?_⟩
      rw [hencard μ hμX hμc]
      exact_mod_cast (hcardv μ hμX hμc).mpr hvμ

end Star

/-! ### Carried subdivisions and unstacking -/

section CarriedUnstack

variable {L : PreAbstractSimplicialComplex ι} {κ : ι → Finset β} {B : PreAbstractSimplicialComplex β}
  {n : ℕ} {v : β} {W : Finset β}

/-- The carrier map after unstacking `v`: faces of the star of `v` are replaced by `W`. -/
def unstackCarrier (κ : ι → Finset β) (v : β) (W : Finset β) (x : ι) : Finset β :=
  if v ∈ κ x then W else κ x

variable (hn : 1 ≤ n) (hW : W.card = n + 1) (hlink : link B {v} = simplexBoundary W)
  (hWB : W ∉ B)
include hn hW hlink hWB

omit hn hlink in
/-- Away from the star of `v` the pieces do not change. -/
theorem carriedSub_unstackCarrier_of_notMem {τ : Finset β} (hτ : τ ∈ B) (hvτ : v ∉ τ) :
    carriedSub L (unstackCarrier κ v W) τ = carriedSub L κ τ := by
  refine SetLike.ext fun ρ => ?_
  simp only [mem_carriedSub]
  refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
  unfold unstackCarrier
  split_ifs with h
  · refine iff_of_false (fun hWτ => hWB (mem_of_mem_of_subset hτ hWτ ?_)) (fun h' => hvτ (h' h))
    exact Finset.card_pos.mp (by omega)
  · exact Iff.rfl

omit hn hWB in
/-- The piece over `W` after unstacking is the piece over the star of `v`. -/
theorem carriedSub_unstackCarrier_self (hL : IsCarriedSubdivision L B κ) :
    carriedSub L (unstackCarrier κ v W) W = carriedSub L κ (insert v W) := by
  refine SetLike.ext fun ρ => ?_
  simp only [mem_carriedSub]
  refine and_congr_right fun hρ => forall₂_congr fun x hx => ?_
  have hκ := hL.carrier_mem x (singleton_mem_of_mem hρ hx)
  unfold unstackCarrier
  split_ifs with h
  · exact iff_of_true Finset.Subset.rfl
      (Finset.subset_insert_iff.mpr (erase_subset_of_link_eq hW hlink hκ h).1)
  · exact (Finset.subset_insert_iff_of_notMem h).symm

/-- A carried subdivision of `B` is a carried subdivision of the complex obtained by unstacking
`v`. -/
theorem IsCarriedSubdivision.unstack (hB : B.IsPure n) (hL : IsCarriedSubdivision L B κ) :
    IsCarriedSubdivision L (Pseudomanifold.unstack B v W) (unstackCarrier κ v W) := by
  have hvW := notMem_of_link_eq hn hW hlink
  have hmem : ∀ {ρ : Finset β}, ρ ∈ Pseudomanifold.unstack B v W ↔ (ρ ∈ B ∧ v ∉ ρ) ∨ ρ = W :=
    fun {ρ} => mem_unstack_iff hn hW hlink hWB ρ
  have hE1 : ∀ {τ}, τ ∈ B → v ∉ τ → carriedSub L (unstackCarrier κ v W) τ = carriedSub L κ τ :=
    fun hτ hvτ => carriedSub_unstackCarrier_of_notMem hW hWB hτ hvτ
  have hE2 := carriedSub_unstackCarrier_self hW hlink hL
  have hstar := isWeakPseudomanifold_restrictTo_insert hn hW hlink hWB
  have hglue := hL.isWeakPseudomanifold_carriedSub_restrictTo hB hstar.1
  have hWc : W.card - 1 = n := by omega
  -- the facets `W.erase b` of `W` are faces of `B` avoiding `v`
  have hWerase : ∀ b ∈ W, W.erase b ∈ B ∧ v ∉ W.erase b := by
    intro b hb
    refine ⟨mem_of_link_eq hn hW hlink (Finset.erase_subset b W)
      (fun h => Finset.notMem_erase b W (by rw [h]; exact hb)) (Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hb]; omega)), fun h => hvW (Finset.mem_of_mem_erase h)⟩
  refine ⟨hL.finite, fun x hx => ?_, fun ρ hρ => ?_, fun τ hτ => ?_, fun τ hτ h2 ρ => ?_,
    fun b hb => ?_⟩
  · unfold unstackCarrier
    split_ifs with h
    · exact hmem.mpr (Or.inr rfl)
    · exact hmem.mpr (Or.inl ⟨hL.carrier_mem x hx, h⟩)
  · obtain ⟨τ, hτ, hsub⟩ := hL.exists_carrier ρ hρ
    by_cases hvτ : v ∈ τ
    · refine ⟨W, hmem.mpr (Or.inr rfl), fun x hx => ?_⟩
      unfold unstackCarrier
      split_ifs with h
      · exact Finset.Subset.rfl
      · have := (hsub x hx).trans (Finset.subset_insert_iff.mpr
          (erase_subset_of_link_eq hW hlink hτ hvτ).1)
        exact (Finset.subset_insert_iff_of_notMem h).mp this
    · refine ⟨τ, hmem.mpr (Or.inl ⟨hτ, hvτ⟩), fun x hx => ?_⟩
      unfold unstackCarrier
      rw [ite_eq_right (fun h => hvτ (hsub x hx h))]
      exact hsub x hx
  · rcases hmem.mp hτ with ⟨hτB, hvτ⟩ | rfl
    · rw [hE1 hτB hvτ]
      exact hL.isWeakPseudomanifold τ hτB
    · rw [hE2, hWc]
      exact hglue.1
  · rcases hmem.mp hτ with ⟨hτB, hvτ⟩ | rfl
    · rw [hE1 hτB hvτ, hL.mem_boundary_iff τ hτB h2 ρ]
      refine exists_congr fun b => and_congr_right fun hb => ?_
      have hne : (τ.erase b).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hb]; omega)
      rw [hE1 (mem_of_mem_of_subset hτB (Finset.erase_subset b τ) hne)
        (fun h => hvτ (Finset.mem_of_mem_erase h))]
    · rw [hE2, hWc]
      have hE1' : ∀ b ∈ τ, carriedSub L (unstackCarrier κ v τ) (τ.erase b) =
          carriedSub L κ (τ.erase b) := fun b hb => hE1 (hWerase b hb).1 (hWerase b hb).2
      constructor
      · intro hρ
        obtain ⟨-, ρ', hρ', hρρ'⟩ := mem_pseudomanifoldBoundary_iff.mp hρ
        obtain ⟨hρ'M, hρ'c, hbr⟩ := (hglue.2 ρ').mp hρ'
        obtain ⟨hsubW, hcard⟩ := (hstar.2 _).mp hbr
        obtain ⟨b, hbW, hbnot⟩ : ∃ b ∈ τ, b ∉ ρ'.biUnion κ := by
          by_contra h
          simp only [not_exists, not_and, not_not] at h
          have := Finset.card_le_card h
          omega
        refine ⟨b, hbW, ?_⟩
        rw [hE1' b hbW]
        refine mem_of_mem_of_subset (mem_carriedSub_iff_biUnion.mpr ⟨(mem_carriedSub.mp
          hρ'M).1, fun y hy => Finset.mem_erase.mpr ⟨fun h => hbnot (h ▸ hy), hsubW hy⟩⟩)
          hρρ' (mem_pseudomanifoldBoundary_iff.mp hρ).1
      · rintro ⟨b, hb, hρ⟩
        rw [hE1' b hb] at hρ
        have hτb := (hWerase b hb).1
        obtain ⟨ρ', hρ', hρρ', hρ'c⟩ :=
          (hL.isWeakPseudomanifold _ hτb).isPure.exists_coface hρ
        have hτbc : (τ.erase b).card = n := by rw [Finset.card_erase_of_mem hb]; omega
        rw [hτbc] at hρ'c
        have hρ'c' : ρ'.card = n := by omega
        obtain ⟨hρ'L, hρ'sub⟩ := mem_carriedSub_iff_biUnion.mp hρ'
        have hbc : (ρ'.biUnion κ).card = n := by
          have h1 := hL.card_le_biUnion hρ'L
          have h2 := Finset.card_le_card hρ'sub
          omega
        have hbr : (restrictTo B (insert v τ)).IsBoundaryRidge n (ρ'.biUnion κ) :=
          (hstar.2 _).mpr ⟨hρ'sub.trans (Finset.erase_subset b τ), hbc⟩
        have hρ'M : ρ' ∈ carriedSub L κ (insert v τ) := mem_carriedSub_iff_biUnion.mpr
          ⟨hρ'L, hρ'sub.trans ((Finset.erase_subset b τ).trans (Finset.subset_insert v τ))⟩
        exact mem_pseudomanifoldBoundary_iff.mpr ⟨nonempty_of_mem hρ, ρ',
          (hglue.2 ρ').mpr ⟨hρ'M, hρ'c', hbr⟩, hρρ'⟩
  · rcases hmem.mp hb with ⟨hbB, hvb⟩ | h
    · rw [hE1 hbB hvb]
      exact hL.odd_vertices b hbB
    · rw [← h] at hW
      simp at hW
      omega

omit hn hWB in
/-- Recoloring `v` by `w ∈ W` gives a Sperner coloring for the unstacked complex. -/
theorem IsSpernerColoringWrt.unstack (hL : IsCarriedSubdivision L B κ) {c : ι → β}
    (hc : IsSpernerColoringWrt L κ c) {w : β} (hw : w ∈ W) :
    IsSpernerColoringWrt L (unstackCarrier κ v W) (fun x => if c x = v then w else c x) := by
  intro x hx
  have hcx := hc x hx
  show (if c x = v then w else c x) ∈ (if v ∈ κ x then W else κ x)
  by_cases h1 : v ∈ κ x
  · rw [ite_eq_left h1]
    by_cases h2 : c x = v
    · rw [ite_eq_left h2]
      exact hw
    · rw [ite_eq_right h2]
      have := (Finset.subset_insert_iff.mpr
        (erase_subset_of_link_eq hW hlink (hL.carrier_mem x hx) h1).1) hcx
      rcases Finset.mem_insert.mp this with h | h
      · exact absurd h h2
      · exact h
  · have h2 : c x ≠ v := fun h => h1 (by rw [← h]; exact hcx)
    rw [ite_eq_right h1, ite_eq_right h2]
    exact hcx

end CarriedUnstack

/-! ### Counting facets -/

section Count

variable {B : PreAbstractSimplicialComplex β} {n : ℕ} {v : β} {W : Finset β}
  (hn : 1 ≤ n) (hB : IsClosedPseudomanifold B n) (hW : W.card = n + 1)
  (hlink : link B {v} = simplexBoundary W) (hWB : W ∉ B)
include hn hB hW hlink hWB

/-- Unstacking a vertex of degree `n + 1` removes `n` facets. -/
theorem numFacets_unstack : numFacets (unstack B v W) n + n = numFacets B n := by
  have hvW := notMem_of_link_eq hn hW hlink
  have hmem : ∀ {ρ : Finset β}, ρ ∈ unstack B v W ↔ (ρ ∈ B ∧ v ∉ ρ) ∨ ρ = W :=
    fun {ρ} => mem_unstack_iff hn hW hlink hWB ρ
  set A := {σ : Finset β | (σ ∈ B ∧ σ.card = n + 1) ∧ v ∉ σ} with hA
  have hAfin : A.Finite := hB.finite.subset fun σ hσ => hσ.1.1
  set I := (fun b => insert v (W.erase b)) '' (W : Set β) with hI
  have hIfin : I.Finite := W.finite_toSet.image _
  have hWA : W ∉ A := fun h => hWB h.1.1
  have h0 : {σ | σ ∈ unstack B v W ∧ σ.card = n + 1} = insert W A := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, hA]
    rw [hmem]
    constructor
    · rintro ⟨⟨hσ, hvσ⟩ | h, hc⟩
      · exact Or.inr ⟨⟨hσ, hc⟩, hvσ⟩
      · exact Or.inl h
    · rintro (h | ⟨⟨hσ, hc⟩, hvσ⟩)
      · exact ⟨Or.inr h, h ▸ hW⟩
      · exact ⟨Or.inl ⟨hσ, hvσ⟩, hc⟩
  have h1 : {σ | σ ∈ B ∧ σ.card = n + 1} = A ∪ I := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_union, hA, hI, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hσ, hc⟩
      by_cases hvσ : v ∈ σ
      · refine Or.inr ?_
        obtain ⟨hsub, hne⟩ := erase_subset_of_link_eq hW hlink hσ hvσ
        obtain ⟨b, hbW, hbσ⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        have hsub' : σ.erase v ⊆ W.erase b := fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => hbσ (h ▸ ht), hsub ht⟩
        have heq : σ.erase v = W.erase b := Finset.eq_of_subset_of_card_le hsub' (by
          rw [Finset.card_erase_of_mem hbW, Finset.card_erase_of_mem hvσ, hW, hc])
        exact ⟨b, hbW, by rw [← heq, Finset.insert_erase hvσ]⟩
      · exact Or.inl ⟨⟨hσ, hc⟩, hvσ⟩
    · rintro (⟨h, -⟩ | ⟨b, hbW, rfl⟩)
      · exact h
      · refine ⟨insert_mem_of_link_eq hn hW hlink (Finset.erase_subset b W)
          (fun h => Finset.notMem_erase b W (by rw [h]; exact hbW)), ?_⟩
        rw [Finset.card_insert_of_notMem (fun h => hvW (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hbW, hW]
        rfl
  have hdisj : Disjoint A I := by
    refine Set.disjoint_left.mpr fun σ hσA hσI => ?_
    obtain ⟨b, -, rfl⟩ := hσI
    exact hσA.2 (Finset.mem_insert_self v _)
  have hinj : Set.InjOn (fun b => insert v (W.erase b)) (W : Set β) := by
    intro a ha b hb hab
    have := congrArg (fun s => Finset.erase s v) hab
    simp only at this
    rw [Finset.erase_insert (fun h => hvW (Finset.mem_of_mem_erase h)),
      Finset.erase_insert (fun h => hvW (Finset.mem_of_mem_erase h))] at this
    exact Finset.erase_injOn W ha hb this
  unfold numFacets
  rw [h0, h1, Set.ncard_insert_of_notMem hWA hAfin, Set.ncard_union_eq hdisj hAfin hIfin,
    hI, hinj.ncard_image, Set.ncard_coe_finset, hW]
  ring

end Count

/-! ### Theorem 4.7 -/

section Main

variable {K : PreAbstractSimplicialComplex ι} {n : ℕ}

theorem numFacets_le_aux (hn : 1 ≤ n) (hK : K.IsWeakPseudomanifold (n + 1))
    (hKfin : K.faces.Finite) (m : ℕ) :
    ∀ (B : PreAbstractSimplicialComplex β) (κ : ι → Finset β) (c : ι → β),
      Set.ncard {x | ({x} : Finset β) ∈ B} = m → IsClosedPseudomanifold B n →
      IsCarriedSubdivision (K.pseudomanifoldBoundary (n + 1)) B κ →
      IsSpernerColoringWrt (K.pseudomanifoldBoundary (n + 1)) κ c →
      numFacets B n ≤ n * (rainbowColorSets K (n + 1) c).ncard + 2 ∧
        (¬ IsStacked n B →
          numFacets B n + 1 ≤ n * (rainbowColorSets K (n + 1) c).ncard + 2) := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro B κ c hm hB hL hc
  set R := rainbowColorSets K (n + 1) c with hR
  have hRfin : R.Finite := finite_rainbowColorSets hKfin c
  have hpure := hB.isWeakPseudomanifold.isPure
  -- every facet of `B` lies in a color set (Lemma 4.6)
  have hcover : ∀ σ, σ ∈ B → σ.card = n + 1 → ∃ S ∈ R, σ ⊆ S := by
    intro σ hσ hσc
    obtain ⟨F, hF, hσF⟩ := exists_rainbowFacet_superset hK hKfin hpure hL hc hσ hσc
    exact ⟨F.image c, ⟨F, hF, rfl⟩, hσF⟩
  have hRcard : ∀ S ∈ R, S.card = n + 2 := by
    rintro S ⟨F, hF, rfl⟩
    exact hF.2.2
  by_cases hex : ∃ (v : β) (W : Finset β), W.card = n + 1 ∧ link B {v} = simplexBoundary W
  · obtain ⟨v, W, hW, hlink⟩ := hex
    have hvW := notMem_of_link_eq hn hW hlink
    by_cases hWB : W ∈ B
    · -- `B` is the boundary of a simplex
      obtain ⟨V, hVc, rfl⟩ : ∃ V : Finset β, V.card = n + 2 ∧ B = simplexBoundary V := by
        by_contra h
        simp only [not_exists, not_and] at h
        exact notMem_of_link_eq_of_ne hn hB.isPseudomanifold hW hlink h hWB
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
      have hσ : V.erase x ∈ simplexBoundary V := mem_simplexBoundary.mpr
        ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega), Finset.erase_ssubset hx⟩
      obtain ⟨S, hS, -⟩ := hcover _ hσ (by rw [Finset.card_erase_of_mem hx, hVc]; rfl)
      have hN : 1 ≤ R.ncard := (Set.ncard_pos hRfin).mpr ⟨S, hS⟩
      have := Nat.mul_le_mul_left n hN
      rw [mul_one] at this
      rw [numFacets_simplexBoundary hVc]
      exact ⟨by omega, fun h => absurd (IsStacked.simplexBoundary hVc) h⟩
    · -- unstack `v`
      have hmem : ∀ {ρ : Finset β}, ρ ∈ unstack B v W ↔ (ρ ∈ B ∧ v ∉ ρ) ∨ ρ = W :=
        fun {ρ} => mem_unstack_iff hn hW hlink hWB ρ
      have hB₀ := isClosedPseudomanifold_unstack hn hB hW hlink hWB
      have hlt := ncard_vertices_unstack_lt hn hB hW hlink hWB
      have hf := numFacets_unstack hn hB hW hlink hWB
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
      have hσ₀ : insert v (W.erase w₀) ∈ B := insert_mem_of_link_eq hn hW hlink
        (Finset.erase_subset w₀ W) (fun h => Finset.notMem_erase w₀ W (by rw [h]; exact hw₀))
      have hσ₀c : (insert v (W.erase w₀)).card = n + 1 := by
        rw [Finset.card_insert_of_notMem (fun h => hvW (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hw₀, hW]
        rfl
      obtain ⟨S₀, hS₀, hσS₀⟩ := hcover _ hσ₀ hσ₀c
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw₀]; omega :
        0 < (W.erase w₀).card)
      have hwW : w ∈ W := Finset.mem_of_mem_erase hw
      have hvS₀ : v ∈ S₀ := hσS₀ (Finset.mem_insert_self _ _)
      have hwS₀ : w ∈ S₀ := hσS₀ (Finset.mem_insert_of_mem hw)
      have hvw : v ≠ w := fun h => hvW (h ▸ hwW)
      set g' : β → β := fun y => if y = v then w else y with hg'
      have hL₀ := hL.unstack hn hW hlink hWB hpure
      have hc₀ := hc.unstack hW hlink hL hwW
      obtain ⟨ih1, ih2⟩ := ih _ (hm ▸ hlt) (unstack B v W) _ (g' ∘ c) rfl hB₀ hL₀ hc₀
      -- recoloring `v` by `w` loses the color set `S₀`
      have hsub : rainbowColorSets K (n + 1) (g' ∘ c) ⊆
          (fun S => S.image g') '' (R \ {S₀}) := by
        rintro S ⟨F, ⟨hFK, hFc, hFi⟩, rfl⟩
        have himg : F.image (g' ∘ c) = (F.image c).image g' := by rw [Finset.image_image]
        have hle : ((F.image c).image g').card ≤ (F.image c).card := Finset.card_image_le
        have hle2 : (F.image c).card ≤ F.card := Finset.card_image_le
        have hcF : (F.image c).card = n + 1 + 1 := by rw [himg] at hFi; omega
        refine ⟨F.image c, ⟨⟨F, ⟨hFK, hFc, hcF⟩, rfl⟩, fun h => ?_⟩, himg.symm⟩
        rw [Set.mem_singleton_iff] at h
        have hinj : Set.InjOn g' (S₀ : Set β) := by
          refine Finset.card_image_iff.mp ?_
          rw [← h, ← himg, hFi, h, hRcard S₀ hS₀]
        exact hvw (hinj hvS₀ hwS₀ (by simp [hg']))
      have hfin' : ((fun S => S.image g') '' (R \ {S₀})).Finite := (hRfin.sdiff).image _
      have h1 := Set.ncard_le_ncard hsub hfin'
      have h2 := Set.ncard_image_le (f := fun S => S.image g') (hRfin.sdiff (t := {S₀}))
      have h3 := Set.ncard_sdiff_singleton_of_mem hS₀
      have hN : 1 ≤ R.ncard := (Set.ncard_pos hRfin).mpr ⟨S₀, hS₀⟩
      have hkey : (rainbowColorSets K (n + 1) (g' ∘ c)).ncard + 1 ≤ R.ncard := by omega
      have hmul := Nat.mul_le_mul_left n hkey
      rw [mul_add, mul_one] at hmul
      rw [← hf]
      refine ⟨by omega, fun hns => ?_⟩
      have hns₀ : ¬ IsStacked n (unstack B v W) := by
        intro h
        apply hns
        have hv₀ : ({v} : Finset β) ∉ unstack B v W := by
          intro h'
          rcases hmem.mp h' with h'' | h''
          · exact h''.2 (Finset.mem_singleton_self v)
          · rw [← h''] at hW
            simp at hW
            omega
        have := IsStacked.stack h (hmem.mpr (Or.inr rfl)) hW hv₀
        rwa [stellarSubdivision_unstack hn hB hW hlink hWB] at this
      have := ih2 hns₀
      omega
  · -- no vertex has degree `n + 1`: each color set contains at most `n` facets (Lemma 4.3)
    have hsmall : ∀ S ∈ R, (S.filter fun x => S.erase x ∈ B).card ≤ n := by
      intro S hS
      by_contra hlt
      obtain ⟨v, hv, hlink⟩ := exists_link_eq_simplexBoundary hB.isWeakPseudomanifold
        hB.hasConnectedLinks (hRcard S hS) (by omega)
      exact hex ⟨v, S.erase v, by rw [Finset.card_erase_of_mem hv, hRcard S hS]; rfl, hlink⟩
    set RF := hRfin.toFinset with hRF
    set T := RF.biUnion fun S => (S.filter fun x => S.erase x ∈ B).image S.erase with hT
    have hsub : {σ | σ ∈ B ∧ σ.card = n + 1} ⊆ (T : Set (Finset β)) := by
      rintro σ ⟨hσ, hσc⟩
      obtain ⟨S, hS, hσS⟩ := hcover σ hσ hσc
      obtain ⟨x, hxS, hxσ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨hσS, fun h => by rw [h, hRcard S hS] at hσc; omega⟩)
      have hsub' : σ ⊆ S.erase x := fun t ht =>
        Finset.mem_erase.mpr ⟨fun h => hxσ (h ▸ ht), hσS ht⟩
      have hσeq : σ = S.erase x := Finset.eq_of_subset_of_card_le hsub'
        (by rw [Finset.card_erase_of_mem hxS, hRcard S hS, hσc]; omega)
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨S, hRfin.mem_toFinset.mpr hS,
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, ?_⟩, hσeq.symm⟩⟩)
      rw [← hσeq]
      exact hσ
    have hcount : numFacets B n ≤ n * R.ncard := by
      calc numFacets B n ≤ (T : Set (Finset β)).ncard := Set.ncard_le_ncard hsub T.finite_toSet
        _ = T.card := Set.ncard_coe_finset T
        _ ≤ ∑ S ∈ RF, ((S.filter fun x => S.erase x ∈ B).image S.erase).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ S ∈ RF, (S.filter fun x => S.erase x ∈ B).card :=
          Finset.sum_le_sum fun S _ => Finset.card_image_le
        _ ≤ RF.card • n := Finset.sum_le_card_nsmul _ _ _ fun S hS =>
          hsmall S (hRfin.mem_toFinset.mp hS)
        _ = n * R.ncard := by rw [smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card R hRfin]
    exact ⟨by omega, fun _ => by omega⟩

/-- **Theorem 4.7 of arXiv:1701.04955** (parts (i) and (ii)). Let `K` be a finite weak
`(n + 1)`-pseudomanifold (`n ≥ 1`) whose boundary is a carried subdivision of an
`n`-pseudomanifold `B` with connected links, and let `c` be a Sperner coloring. With `f` the number
of facets of `B` and `N` the number of distinct color sets of rainbow facets of `K`, we have
`f ≤ n N + 2`, and `f + 1 ≤ n N + 2` unless `B` is stacked. -/
theorem numFacets_le_of_carriedSubdivision (hn : 1 ≤ n) (hK : K.IsWeakPseudomanifold (n + 1))
    (hKfin : K.faces.Finite) {B : PreAbstractSimplicialComplex β} {κ : ι → Finset β}
    {c : ι → β} (hB : IsClosedPseudomanifold B n)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary (n + 1)) B κ)
    (hc : IsSpernerColoringWrt (K.pseudomanifoldBoundary (n + 1)) κ c) :
    numFacets B n ≤ n * (rainbowColorSets K (n + 1) c).ncard + 2 ∧
      (¬ IsStacked n B → numFacets B n + 1 ≤ n * (rainbowColorSets K (n + 1) c).ncard + 2) :=
  numFacets_le_aux hn hK hKfin _ B κ c rfl hB hL hc

/-- **Theorem 4.7 (iii) of arXiv:1701.04955**, combinatorial form: if `B` is not a combinatorial
sphere, then `f + 1 ≤ n N + 2`. -/
theorem succ_numFacets_le_of_not_isCombinatorialSphere (hn : 1 ≤ n)
    (hK : K.IsWeakPseudomanifold (n + 1)) (hKfin : K.faces.Finite)
    {B : PreAbstractSimplicialComplex β} {κ : ι → Finset β} {c : ι → β}
    (hB : IsClosedPseudomanifold B n)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary (n + 1)) B κ)
    (hc : IsSpernerColoringWrt (K.pseudomanifoldBoundary (n + 1)) κ c)
    (hsph : ¬ B.IsCombinatorialSphere n) :
    numFacets B n + 1 ≤ n * (rainbowColorSets K (n + 1) c).ncard + 2 :=
  (numFacets_le_of_carriedSubdivision hn hK hKfin hB hL hc).2 fun h =>
    hsph h.isCombinatorialSphere

end Main

end TopComb.Pseudomanifold
