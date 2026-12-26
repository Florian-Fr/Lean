module

public import TopComb.ComplexClasses.ShellingOrders
public import TopComb.SimplicialTopology.GradedPosets
public import PaperLib.Order.Interval.ShellablePoset

/-!
# Pure posets, rank functions, and the least and the greatest element

Let `P` be a finite poset.

* `TopComb.ShellableLattices.isPureOfRank_iff_isPure`: all maximal chains of `P` have `d + 1`
  elements if and only if the order complex of `P` is pure of dimension `d`.
* `TopComb.ShellableLattices.toNat_height_of_covBy`,
  `TopComb.ShellableLattices.exists_isPureOfRank_iff`: a finite poset with least and greatest
  element is pure if and only if it has a rank function, that is, a function `r` with
  `r y = r x + 1` whenever `y` covers `x`.
* `TopComb.ShellableLattices.isShellable_orderComplex_of_cone`,
  `TopComb.ShellableLattices.isPure_orderComplex_of_cone`: if the element `b` of `P` is comparable
  to all elements and `P ∖ {b}` is shellable (pure) of dimension `d`, then `P` is shellable (pure)
  of dimension `d + 1`.
* `TopComb.ShellableLattices.isPure_orderComplex_compl_of_cone`: the converse for pure posets.
* `TopComb.ShellableLattices.isShellable_orderComplex_of_properPart`,
  `TopComb.ShellableLattices.isPure_orderComplex_of_properPart`: the same for a poset with least and
  greatest element and its proper part, with `d + 2`.
* `TopComb.ShellableLattices.isPure_properPart_of_isPure`: the converse for pure posets.
* `TopComb.ShellableLattices.isShellable_orderComplex_of_total`: finite chains are shellable.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex
  TopComb.SimplicialTopology

namespace TopComb.ShellableLattices

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] {d : ℕ}

/-! ### Rank functions -/

/-- In a pure poset the height is a rank function: it increases by one in every covering relation.
-/
theorem toNat_height_of_covBy (h : IsPureOfRank P d) {x y : P} (hxy : x ⋖ y) :
    (Order.height y).toNat = (Order.height x).toNat + 1 := by
  have hc : IsChain (· ≤ ·) ({x, y} : Set P) := IsChain.pair hxy.le
  obtain ⟨C, hC, hxyC⟩ := hc.exists_maxChain
  have hxC : x ∈ C := hxyC (by simp)
  have hyC : y ∈ C := hxyC (by simp)
  have hb := h.bijOn_height hC
  obtain ⟨a, ha, hax⟩ := hb.mapsTo hxC
  obtain ⟨b, hb', hby⟩ := hb.mapsTo hyC
  have hlt : a < b := by
    have := Order.height_strictMono hxy.lt ((h.height_le x).trans_lt (ENat.natCast_lt_top d))
    rw [← hax, ← hby] at this
    exact_mod_cast this
  rw [← hax, ← hby, ENat.toNat_natCast, ENat.toNat_natCast]
  by_contra hne
  obtain ⟨z, hzC, hz⟩ := hb.surjOn (⟨a + 1, by simp only [Set.mem_ofPred_eq] at hb' ⊢; omega, rfl⟩ :
    ((a + 1 : ℕ) : ℕ∞) ∈ ((↑) '' {i : ℕ | i ≤ d} : Set ℕ∞))
  have hxz : x < z := by
    rcases hC.isChain.total hxC hzC with hle | hle
    · exact lt_of_le_of_ne hle (by
        rintro rfl
        rw [← hax] at hz
        have : a = a + 1 := by exact_mod_cast hz
        omega)
    · have := Order.height_mono hle
      rw [hz, ← hax] at this
      have : a + 1 ≤ a := by exact_mod_cast this
      omega
  have hzy : z < y := by
    rcases hC.isChain.total hzC hyC with hle | hle
    · exact lt_of_le_of_ne hle (by
        rintro rfl
        rw [← hby] at hz
        have : b = a + 1 := by exact_mod_cast hz
        exact hne this)
    · have := Order.height_mono hle
      rw [hz, ← hby] at this
      have : b ≤ a + 1 := by exact_mod_cast this
      omega
  exact hxy.2 hxz hzy

/-- Pure posets and pure order complexes: all maximal chains of a finite nonempty poset have `d + 1`
elements if and only if the order complex is pure of dimension `d`. -/
theorem isPureOfRank_iff_isPure [Finite P] [Nonempty P] :
    IsPureOfRank P d ↔ (orderComplex P).toPreAbstractSimplicialComplex.IsPure d := by
  constructor
  · intro h
    refine isPure_iff.2 fun σ hσ => ?_
    obtain ⟨hne, hc⟩ := mem_orderComplex_iff.1 hσ
    obtain ⟨C, hC, hσC⟩ := hc.exists_maxChain
    have hfin := h.finite hC
    refine ⟨hfin.toFinset, mem_orderComplex_iff.2 ⟨?_, by simpa using hC.isChain⟩, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, hfin.mem_toFinset.2 (hσC hx)⟩
    · exact fun x hx => hfin.mem_toFinset.2 (hσC hx)
    · rw [← Set.ncard_eq_toFinset_card C hfin, h C hC]
  · intro h C hC
    have hfin : C.Finite := C.toFinite
    have hne : C.Nonempty := by
      by_contra h0
      rw [Set.not_nonempty_iff_eq_empty] at h0
      obtain ⟨x⟩ := ‹Nonempty P›
      have := hC.2 (IsChain.singleton (a := x)) (by rw [h0]; exact Set.empty_subset _)
      rw [h0] at this
      exact (Set.singleton_nonempty x).ne_empty this.symm
    obtain ⟨τ, hτ, hle, hcard⟩ := isPure_iff.1 h hfin.toFinset
      (mem_orderComplex_iff.2 ⟨by simpa using hne, by simpa using hC.isChain⟩)
    have hτC : C = τ := hC.2 (mem_orderComplex_iff.1 hτ).2 fun x hx =>
      hle (hfin.mem_toFinset.2 hx)
    rw [hτC, Set.ncard_coe_finset, hcard]

/-- A rank function on a finite poset gives a grading with values in the natural numbers. -/
theorem exists_gradeOrder [Finite P] {r : P → ℕ} (hr : ∀ x y, x ⋖ y → r y = r x + 1) :
    ∃ g : GradeOrder ℕ P, ∀ x, g.grade x = r x := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.toLocallyFiniteOrder (α := P)
  exact ⟨{ grade := r
           grade_strictMono := (strictMono_iff_forall_covBy r).2 fun x y h => by
             rw [hr x y h]; omega
           covBy_grade := fun _ _ h => Order.covBy_iff_add_one_eq.2 (hr _ _ h).symm },
    fun _ => rfl⟩

/-- **Pure posets and rank functions.** Let `P` be a finite poset with least and greatest element.
All maximal chains of `P` have the same number of elements if and only if there is a function `r`
with `r y = r x + 1` whenever `y` covers `x`. -/
theorem exists_isPureOfRank_iff [Finite P] [BoundedOrder P] :
    (∃ d, IsPureOfRank P d) ↔ ∃ r : P → ℕ, ∀ x y, x ⋖ y → r y = r x + 1 := by
  refine ⟨fun ⟨d, h⟩ => ⟨_, fun x y => toNat_height_of_covBy h⟩, fun ⟨r, hr⟩ => ?_⟩
  obtain ⟨g, -⟩ := exists_gradeOrder hr
  exact ⟨_, isPureOfRank_iff_isPure.2 Order.isPure_orderComplex_of_boundedOrder⟩

/-! ### Elements that are comparable to all others -/

section Cone

variable {ι : Q ↪o P} {b : P} (hι : ∀ x, (∃ q, ι q = x) ↔ x ≠ b) (hb : ∀ x, x ≤ b ∨ b ≤ x)
include hι hb

/-- The chains of `P` are those of `P ∖ {b}`, possibly with `b` added. -/
theorem insert_map_mem_orderComplex [DecidableEq P] {τ : Finset Q} (hτ : τ ∈ orderComplex Q) :
    insert b (τ.map ι.toEmbedding) ∈ orderComplex P := by
  refine mem_orderComplex_iff'.2 ⟨insert_nonempty _ _, ?_⟩
  have hc := (mem_orderComplex_iff'.1 hτ).2
  intro x hx y hy
  rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
  · exact .inl le_rfl
  · exact (hb y).symm
  · exact hb x
  · obtain ⟨p, hp, rfl⟩ := mem_map.1 hx
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hy
    exact (hc p hp q hq).imp (fun h => ι.monotone h) fun h => ι.monotone h

omit hb in
/-- Every chain of `P` without `b` is a chain of `P ∖ {b}`. -/
theorem exists_subset_insert_map [DecidableEq P] [Nonempty Q] {σ : Finset P}
    (hσ : σ ∈ orderComplex P) : ∃ τ ∈ orderComplex Q, σ ⊆ insert b (τ.map ι.toEmbedding) := by
  have hc := (mem_orderComplex_iff'.1 hσ).2
  let τ : Finset Q := σ.preimage ι ι.injective.injOn
  have hsub : σ ⊆ insert b (τ.map ι.toEmbedding) := fun x hx => by
    by_cases hxb : x = b
    · exact mem_insert.2 (.inl hxb)
    · obtain ⟨q, rfl⟩ := (hι x).2 hxb
      exact mem_insert_of_mem (mem_map.2 ⟨q, mem_preimage.2 hx, rfl⟩)
  by_cases hτ : τ.Nonempty
  · refine ⟨τ, mem_orderComplex_iff'.2 ⟨hτ, fun p hp q hq => ?_⟩, hsub⟩
    exact (hc _ (mem_preimage.1 hp) _ (mem_preimage.1 hq)).imp ι.le_iff_le.1 ι.le_iff_le.1
  · obtain ⟨q⟩ := ‹Nonempty Q›
    refine ⟨{q}, mem_orderComplex_iff'.2 ⟨singleton_nonempty q, fun x hx y hy => ?_⟩,
      fun x hx => ?_⟩
    · rw [mem_singleton.1 hx, mem_singleton.1 hy]
      exact .inl le_rfl
    · have := hsub hx
      rw [not_nonempty_iff_eq_empty.1 hτ, map_empty] at this
      exact mem_insert.2 (.inl (by simpa using this))

omit hb in
theorem notMem_map (τ : Finset Q) : b ∉ τ.map ι.toEmbedding := fun h => by
  obtain ⟨q, -, hq⟩ := mem_map.1 h
  exact (hι b).1 ⟨q, hq⟩ rfl

/-- Let `b` be an element of `P` that is comparable to all elements. If the order complex of
`P ∖ {b}` is pure of dimension `d`, then that of `P` is pure of dimension `d + 1`. -/
theorem isPure_orderComplex_of_cone [Nonempty Q]
    (h : (orderComplex Q).toPreAbstractSimplicialComplex.IsPure d) :
    (orderComplex P).toPreAbstractSimplicialComplex.IsPure (d + 1) := by
  classical
  refine isPure_iff.2 fun σ hσ => ?_
  obtain ⟨τ, hτ, hsub⟩ := exists_subset_insert_map hι hσ
  obtain ⟨ρ, hρ, hτρ, hcard⟩ := isPure_iff.1 h τ hτ
  refine ⟨_, insert_map_mem_orderComplex hι hb hρ,
    hsub.trans (insert_subset_insert _ (map_subset_map.2 hτρ)), ?_⟩
  rw [card_insert_of_notMem (notMem_map hι ρ), card_map, hcard]

/-- Let `b` be an element of `P` that is comparable to all elements. If the order complex of `P` is
pure of dimension `d + 1`, then that of `P ∖ {b}` is pure of dimension `d`. -/
theorem isPure_orderComplex_compl_of_cone [Nonempty Q]
    (h : (orderComplex P).toPreAbstractSimplicialComplex.IsPure (d + 1)) :
    (orderComplex Q).toPreAbstractSimplicialComplex.IsPure d := by
  classical
  refine isPure_iff.2 fun σ hσ => ?_
  obtain ⟨ρ, hρ, hσρ, hcard⟩ := isPure_iff.1 h _ (insert_map_mem_orderComplex hι hb hσ)
  obtain ⟨τ, hτ, hsub⟩ := exists_subset_insert_map hι hρ
  have h₁ := card_le_card hsub
  have h₂ := h.card_le (insert_map_mem_orderComplex hι hb hτ)
  rw [card_insert_of_notMem (notMem_map hι τ), card_map] at h₁ h₂
  refine ⟨τ, hτ, fun q hq => ?_, by omega⟩
  have hq' : ι q ∈ insert b (τ.map ι.toEmbedding) :=
    hsub (hσρ (mem_insert_of_mem (mem_map_of_mem _ hq)))
  rcases mem_insert.1 hq' with e | hq'
  · exact absurd e ((hι _).1 ⟨q, rfl⟩)
  · obtain ⟨q', hq', e⟩ := mem_map.1 hq'
    exact ι.injective e ▸ hq'

/-- Let `b` be an element of `P` that is comparable to all elements. If the order complex of
`P ∖ {b}` is shellable of dimension `d`, then that of `P` is shellable of dimension `d + 1`. -/
theorem isShellable_orderComplex_of_cone [Nonempty Q]
    (h : (orderComplex Q).toPreAbstractSimplicialComplex.IsShellable d) :
    (orderComplex P).toPreAbstractSimplicialComplex.IsShellable (d + 1) := by
  classical
  obtain ⟨m, F, hF, hK⟩ := PreAbstractSimplicialComplex.isShellable_iff.1 h
  have hmem : ∀ σ : Finset Q, σ ∈ orderComplex Q ↔ σ.Nonempty ∧ ∃ i, σ ⊆ F i := fun σ => by
    rw [← mem_ofFacets_iff, ← hK]
    exact Iff.rfl
  have hcard := ((isShellingOrder_def d F).1 hF).1
  have hFmem : ∀ i, F i ∈ orderComplex Q := fun i =>
    (hmem _).2 ⟨card_pos.1 (by rw [hcard]; omega), i, Subset.rfl⟩
  have hcard' : ∀ i, (insert b ((F i).map ι.toEmbedding)).card = d + 1 + 1 := fun i => by
    rw [card_insert_of_notMem (notMem_map hι _), card_map, hcard]
  refine PreAbstractSimplicialComplex.isShellable_iff.2
    ⟨m, fun i => insert b ((F i).map ι.toEmbedding), ?_, ?_⟩
  · refine (ComplexClasses.isShellingOrder_iff_card_inter hcard').2 fun i k hik => ?_
    obtain ⟨j, hj, hsub, hc⟩ := (ComplexClasses.isShellingOrder_iff_card_inter hcard).1 hF i k hik
    refine ⟨j, hj, ?_, ?_⟩
    · rw [← insert_inter_distrib, ← insert_inter_distrib, ← map_inter, ← map_inter]
      exact insert_subset_insert _ (map_subset_map.2 hsub)
    · rw [← insert_inter_distrib, ← map_inter, card_insert_of_notMem (notMem_map hι _),
        card_map, hc]
  · refine SetLike.ext fun σ => ?_
    rw [mem_ofFacets_iff]
    constructor
    · intro hσ
      obtain ⟨τ, hτ, hsub⟩ := exists_subset_insert_map hι hσ
      obtain ⟨-, i, hi⟩ := (hmem τ).1 hτ
      exact ⟨(mem_orderComplex_iff'.1 hσ).1, i,
        hsub.trans (insert_subset_insert _ (map_subset_map.2 hi))⟩
    · rintro ⟨hne, i, hi⟩
      exact ((orderComplex P).toPreAbstractSimplicialComplex.isRelLowerSet_faces
        (insert_map_mem_orderComplex hι hb (hFmem i))).2 hi hne

end Cone

/-! ### Chains -/

/-- The order complex of a finite chain with `d + 1` elements is a simplex, so it is shellable of
dimension `d`. -/
theorem isShellable_orderComplex_of_total [Finite P] (hd : Nat.card P = d + 1)
    (h : ∀ x y : P, x ≤ y ∨ y ≤ x) :
    (orderComplex P).toPreAbstractSimplicialComplex.IsShellable d := by
  classical
  have := Fintype.ofFinite P
  refine PreAbstractSimplicialComplex.isShellable_iff.2 ⟨1, fun _ => univ, ?_, ?_⟩
  · refine (isShellingOrder_def _ _).2 ⟨fun _ => ?_, fun i j h => absurd h (by omega)⟩
    rw [card_univ, ← Nat.card_eq_fintype_card, hd]
  · refine SetLike.ext fun σ => ?_
    rw [mem_ofFacets_iff]
    exact ⟨fun hσ => ⟨(mem_orderComplex_iff'.1 hσ).1, 0, subset_univ _⟩,
      fun hσ => mem_orderComplex_iff'.2 ⟨hσ.1, fun x _ y _ => h x y⟩⟩

/-- The order complex of an empty poset is shellable of every dimension: there are no facets. -/
theorem isShellable_orderComplex_of_isEmpty [IsEmpty P] :
    (orderComplex P).toPreAbstractSimplicialComplex.IsShellable d := by
  classical
  refine PreAbstractSimplicialComplex.isShellable_iff.2 ⟨0, fun _ => ∅,
    (isShellingOrder_def _ _).2 ⟨fun i => i.elim0, fun i => i.elim0⟩, SetLike.ext fun σ => ?_⟩
  rw [mem_ofFacets_iff]
  exact ⟨fun hσ => isEmptyElim (mem_orderComplex_iff'.1 hσ).1.choose, fun hσ => hσ.2.choose.elim0⟩

/-! ### The proper part -/

section ProperPart

variable [BoundedOrder P] {ι : Q ↪o P} (hι : ∀ x, (∃ q, ι q = x) ↔ x ≠ ⊥ ∧ x ≠ ⊤) [Nonempty Q]
include hι

/-- The poset `P ∖ {⊥}` between the proper part `Q` of `P` and `P`. -/
theorem exists_embeddings : ∃ (j : Q ↪o {x : P // x ≠ ⊥}) (t : {x : P // x ≠ ⊥}),
    (∀ x, (∃ q, j q = x) ↔ x ≠ t) ∧ ∀ x, x ≤ t ∨ t ≤ x := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hq := (hι (ι q)).1 ⟨q, rfl⟩
  have ht : (⊤ : P) ≠ ⊥ := fun h => hq.1 (le_bot_iff.1 (h ▸ le_top))
  refine ⟨⟨⟨fun q => ⟨ι q, ((hι _).1 ⟨q, rfl⟩).1⟩, fun x y h =>
    ι.injective (congrArg Subtype.val h)⟩, ι.le_iff_le⟩, ⟨⊤, ht⟩, fun x => ?_, fun x => .inl le_top⟩
  constructor
  · rintro ⟨q, rfl⟩ h
    exact ((hι _).1 ⟨q, rfl⟩).2 (congrArg Subtype.val h)
  · intro h
    obtain ⟨q, hq⟩ := (hι x.1).2 ⟨x.2, fun e => h (Subtype.ext e)⟩
    exact ⟨q, Subtype.ext hq⟩

/-- If the proper part `Q` of the poset `P` is nonempty and its order complex is pure of dimension
`d`, then the order complex of `P` is pure of dimension `d + 2`. -/
theorem isPure_orderComplex_of_properPart
    (h : (orderComplex Q).toPreAbstractSimplicialComplex.IsPure d) :
    (orderComplex P).toPreAbstractSimplicialComplex.IsPure (d + 2) := by
  obtain ⟨j, t, h₁, h₂⟩ := exists_embeddings hι
  have : Nonempty {x : P // x ≠ ⊥} := ⟨t⟩
  exact isPure_orderComplex_of_cone (ι := OrderEmbedding.subtype fun x : P => x ≠ ⊥) (b := ⊥)
    (fun x => by simp) (fun x => .inr bot_le) (isPure_orderComplex_of_cone h₁ h₂ h)

/-- If the proper part `Q` of the poset `P` is nonempty and its order complex is shellable of
dimension `d`, then the order complex of `P` is shellable of dimension `d + 2`. -/
theorem isShellable_orderComplex_of_properPart
    (h : (orderComplex Q).toPreAbstractSimplicialComplex.IsShellable d) :
    (orderComplex P).toPreAbstractSimplicialComplex.IsShellable (d + 2) := by
  obtain ⟨j, t, h₁, h₂⟩ := exists_embeddings hι
  have : Nonempty {x : P // x ≠ ⊥} := ⟨t⟩
  exact isShellable_orderComplex_of_cone (ι := OrderEmbedding.subtype fun x : P => x ≠ ⊥) (b := ⊥)
    (fun x => by simp) (fun x => .inr bot_le) (isShellable_orderComplex_of_cone h₁ h₂ h)

/-- If the proper part `Q` of the poset `P` is nonempty and the order complex of `P` is pure of
dimension `d + 2`, then the order complex of `Q` is pure of dimension `d`. -/
theorem isPure_properPart_of_isPure
    (h : (orderComplex P).toPreAbstractSimplicialComplex.IsPure (d + 2)) :
    (orderComplex Q).toPreAbstractSimplicialComplex.IsPure d := by
  obtain ⟨j, t, h₁, h₂⟩ := exists_embeddings hι
  have : Nonempty {x : P // x ≠ ⊥} := ⟨t⟩
  exact isPure_orderComplex_compl_of_cone h₁ h₂ (isPure_orderComplex_compl_of_cone
    (ι := OrderEmbedding.subtype fun x : P => x ≠ ⊥) (b := ⊥) (fun x => by simp)
    (fun x => .inr bot_le) h)

end ProperPart

end TopComb.ShellableLattices
