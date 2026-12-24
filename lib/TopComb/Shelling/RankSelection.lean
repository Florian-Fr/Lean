module

public import Mathlib.Order.Interval.Finset.Basic
public import TopComb.AcyclicCat.Nerve
public import TopComb.Shelling.InducedSubcomplex
public import TopComb.Shelling.Realization

@[expose] public section

/-!
# Rank selection preserves shellability

Let `P` be a finite poset with a rank function `r : P → ℤ` that increases by `1` along each covering
relation, and let `R` be a set of ranks. The maximal chains of `P` may have different lengths, and
they may begin and end with elements of different ranks.

* `TopComb.IsNonpureShellable.rankSelection`: if the order complex of `P` is shellable, not
  necessarily pure, the order complex of the subposet of the elements with rank in `R` is shellable.
* `TopComb.AcyclicCat.isShellable_nerve_rankSelection`: the same for the nerve of an acyclic
  category that is graded in the sense of `TopComb.AcyclicCat.IsGradedBy` and its full subcategory
  of the objects with rank in `R`.

Both follow from the statement on induced subcomplexes, `TopComb.FaceLabeling.IsShellable.induced`:
if a maximal chain `ρ` contains all elements of a maximal chain `τ ≠ {x}` with the exception of `x`,
then `ρ` has an element of the same rank as `x`, since the element of `τ` next to `x` is not an end
of `ρ`. So `ρ` has at least as many elements with rank in `R` as `τ`
(`TopComb.FaceLabeling.hasExchange_of_rank`).

If all maximal chains have the same set of ranks, the elements of a maximal chain with rank in `R`
form a maximal chain of the subposet. In this case the sets `C_j ∩ r⁻¹(R)`, for a shelling
`C₁, …, C_t`, in the given order and without repetitions, are a shelling
(`TopComb.IsNonpureShellingOrder.filter_rank`). For acyclic categories see
`TopComb.AcyclicCat.tracesMaximal_nerve` and `TopComb.AcyclicCat.isShelling_nerve_fullSubcategory`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 12.6, p. 215.
* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183: Theorem 4.1, for pure posets.
-/

universe u v w

namespace TopComb

/-- **Vertices with ranks.** Let `r` be a function on the vertices that is injective on each maximal
simplex. Suppose that, whenever a maximal simplex `ρ` contains the face of a maximal simplex `τ`
opposite to `x`, and `x` is not the only vertex of `τ`, the simplex `ρ` has a vertex `y` with
`r y = r x`. Then the set of the vertices with `r x ∈ R` satisfies the exchange condition. -/
theorem FaceLabeling.hasExchange_of_rank {P : Type u} {V : Type v} [PartialOrder P]
    {L : FaceLabeling P V} {ρ : Type w} {r : V → ρ}
    (hinj : ∀ ⦃τ⦄, IsMax τ → Set.InjOn r (L.vert τ : Set V))
    (hr : ∀ ⦃τ σ⦄, IsMax τ → IsMax σ → ∀ x ∈ L.vert τ, L.vert τ ≠ {x} → L.OppositeLE τ x σ →
      ∃ y ∈ L.vert σ, r y = r x) (R : Set ρ) : L.HasExchange (r ⁻¹' R) := by
  classical
  intro τ σ hτ hσ x hx ho
  have hx' := mem_traceVert.mp hx
  by_cases h : L.vert τ = {x}
  · left
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => ?_⟩
    exact Finset.mem_singleton.mp (h ▸ traceVert_subset hy)
  · right
    obtain ⟨y, hy, hyx⟩ := hr hτ hσ x hx'.1 h ho
    have hy' : y ∉ (L.traceVert (r ⁻¹' R) τ).erase x := fun h' =>
      have h' := Finset.mem_erase.mp h'
      h'.1 (hinj hτ (Finset.mem_coe.mpr (traceVert_subset h'.2)) (Finset.mem_coe.mpr hx'.1) hyx)
    rw [← Finset.card_erase_add_one hx, ← Finset.card_insert_of_notMem hy']
    refine Finset.card_le_card (Finset.insert_subset (mem_traceVert.mpr ⟨hy, ?_⟩)
      (ho.erase_subset (S := r ⁻¹' R)))
    exact (congrArg (· ∈ R) hyx).mpr hx'.2

/-- **Vertices with ranks, equal sets of ranks.** Let `r` be a function on the vertices that is
injective on each maximal simplex and has the same set of values on all maximal simplices, and let
every simplex be a face of a maximal one. Then the traces of the maximal simplices on the set of the
vertices with `r x ∈ R` are maximal in the induced subcomplex. -/
theorem FaceLabeling.tracesMaximal_of_rank {P : Type u} {V : Type v} [PartialOrder P]
    {L : FaceLabeling P V} {ρ : Type w} {r : V → ρ} (hmax : ∀ σ : P, ∃ τ, IsMax τ ∧ σ ≤ τ)
    (hinj : ∀ ⦃τ⦄, IsMax τ → Set.InjOn r (L.vert τ : Set V))
    (hr : ∀ ⦃τ σ⦄, IsMax τ → IsMax σ → r '' (L.vert τ : Set V) ⊆ r '' (L.vert σ : Set V))
    (R : Set ρ) : L.TracesMaximal (r ⁻¹' R) := by
  intro τ hτ σ hσ hle
  obtain ⟨ω, hω, hσω⟩ := hmax σ
  -- a vertex of `τ` with rank in `R` is a vertex of `σ`
  have key : ∀ x ∈ L.vert τ, r x ∈ R → x ∈ L.vert σ := fun x hx hxR => by
    have hx' := Finset.singleton_subset_iff.mpr hx
    have h := hle _ (faceOn_le (Finset.singleton_nonempty x) hx') (by
      rw [vert_faceOn, Finset.coe_singleton]
      exact Set.singleton_subset_iff.mpr hxR)
    refine L.vert_mono h ?_
    rw [vert_faceOn]
    exact Finset.mem_singleton_self x
  have hsub : L.vert σ ⊆ L.vert τ := fun y hy => by
    have hyω := L.vert_mono hσω hy
    obtain ⟨x, hx, hxy⟩ := hr hω hτ ⟨y, hyω, rfl⟩
    have hxσ := key x hx ((congrArg (· ∈ R) hxy).mpr (hσ hy))
    obtain rfl := hinj hω (Finset.mem_coe.mpr (L.vert_mono hσω hxσ)) (Finset.mem_coe.mpr hyω) hxy
    exact hx
  -- so `σ` is the face of `τ` with the same vertices
  have h := hle _ (faceOn_le (L.vert_nonempty σ) hsub) (by rwa [vert_faceOn])
  rw [← eq_of_le_of_vert_subset h (vert_faceOn _ _).superset]
  exact faceOn_le _ _

/-- **Rank selection for vertices with equal sets of ranks.** Let `F` be a shelling of an abstract
simplicial complex, not necessarily pure, and let `r` be a function on the vertices that is
injective on each facet, with the same set of values on all facets; for instance the rank function
of a graded poset in which all maximal chains begin in rank `0` and end in rank `d`, and the
maximal chains. Then the sets of the vertices of the facets with `r x ∈ R`, in the given order and
without repetitions, form a shelling. -/
theorem IsNonpureShellingOrder.filter_rank {ι : Type u} {ρ : Type w} {r : ι → ρ} {I : Type v}
    [LinearOrder I] [WellFoundedLT I] {F : I → Finset ι} (hF : IsNonpureShellingOrder F)
    (hinj : ∀ j, Set.InjOn r (F j : Set ι))
    (hr : ∀ i j, r '' (F i : Set ι) = r '' (F j : Set ι)) (R : Set ρ)
    [DecidablePred (· ∈ r ⁻¹' R)] :
    IsNonpureShellingOrder fun j : {j // ((F j).filter (· ∈ r ⁻¹' R)).Nonempty ∧
      ∀ i < j, (F i).filter (· ∈ r ⁻¹' R) ≠ (F j).filter (· ∈ r ⁻¹' R)} =>
        (F j.1).filter (· ∈ r ⁻¹' R) := by
  refine hF.filter fun i j _ h => h.antisymm fun y hy => ?_
  obtain ⟨hy, hyR⟩ := Finset.mem_filter.mp hy
  obtain ⟨x, hx, hxy⟩ := (hr i j).superset ⟨y, hy, rfl⟩
  have hx' : x ∈ (F i).filter (· ∈ r ⁻¹' R) :=
    Finset.mem_filter.mpr ⟨hx, (congrArg (· ∈ R) hxy).mpr hyR⟩
  obtain rfl := hinj j (Finset.mem_filter.mp (h hx')).1 hy hxy
  exact hx'

/-! ### Posets -/

section Poset

open TauCeti.SetLike TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex

variable {P : Type u} [PartialOrder P]

/-- If an element `u` of a finite maximal chain is not maximal, the chain contains an element that
covers `u`. -/
theorem exists_covBy_mem_of_isMaxChain {c : Finset P} (hc : IsMaxChain (· ≤ ·) (c : Set P))
    {u x : P} (hu : u ∈ c) (hx : u < x) : ∃ y ∈ c, u ⋖ y := by
  classical
  -- an element that is comparable with all elements of the chain lies in the chain
  have hmem : ∀ z, (∀ y ∈ c, y ≤ z ∨ z ≤ y) → z ∈ c := fun z hz => by
    have := hc.2 (hc.isChain.insert (a := z) fun y hy _ => (hz y hy).symm) (Set.subset_insert _ _)
    exact Finset.mem_coe.mp (this ▸ Set.mem_insert z _)
  have hne : (c.filter (u < ·)).Nonempty := by
    by_contra h
    have hle : ∀ y ∈ c, y ≤ u := fun y hy => by
      by_contra h'
      have := (hc.isChain.total (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hu)).resolve_left h'
      exact h ⟨y, Finset.mem_filter.mpr ⟨hy, this.lt_of_not_ge h'⟩⟩
    exact (hle x (hmem x fun y hy => Or.inl ((hle y hy).trans hx.le))).not_gt hx
  obtain ⟨y, hy, hmin⟩ := (c.filter (u < ·)).exists_minimal hne
  obtain ⟨hyc, huy⟩ := Finset.mem_filter.mp hy
  have hmin' : ∀ z ∈ c, u < z → y ≤ z := fun z hz huz =>
    (hc.isChain.total (Finset.mem_coe.mpr hyc) (Finset.mem_coe.mpr hz)).elim id fun h =>
      hmin (Finset.mem_filter.mpr ⟨hz, huz⟩) h
  refine ⟨y, hyc, huy, fun z huz hzy => ?_⟩
  refine (hmin' z (hmem z fun w hw => ?_) huz).not_gt hzy
  by_cases h : u < w
  · exact Or.inr (hzy.le.trans (hmin' w hw h))
  · refine Or.inl (le_trans ?_ huz.le)
    exact (hc.isChain.total (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hu)).elim id fun h' =>
      (h'.eq_of_not_lt h).ge

/-- If an element `u` of a finite maximal chain is not minimal, the chain contains an element that
is covered by `u`. -/
theorem exists_covBy_mem_of_isMaxChain' {c : Finset P} (hc : IsMaxChain (· ≤ ·) (c : Set P))
    {u x : P} (hu : u ∈ c) (hx : x < u) : ∃ y ∈ c, y ⋖ u := by
  have hc' : IsMaxChain (· ≤ ·) ((c.map OrderDual.toDual.toEmbedding : Finset Pᵒᵈ) : Set Pᵒᵈ) := by
    rw [Finset.coe_map]
    exact hc.symm.image (s := ((· ≤ ·) : Pᵒᵈ → Pᵒᵈ → Prop)) ⟨OrderDual.toDual, Iff.rfl⟩
  obtain ⟨y, hy, h⟩ := exists_covBy_mem_of_isMaxChain hc' (u := OrderDual.toDual u)
    (x := OrderDual.toDual x) (Finset.mem_map_of_mem _ hu) hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
  exact ⟨z, hz, toDual_covBy_toDual_iff.mp h⟩

/-- The maximal faces of the order complex are the maximal chains. -/
theorem isMaxChain_of_isMax [Finite P] {τ : Face (orderComplex P).toPreAbstractSimplicialComplex}
    (hτ : IsMax τ) : IsMaxChain (· ≤ ·) (τ.1 : Set P) := by
  obtain ⟨-, c, hc, h⟩ := mem_orderComplex_iff_exists_isMaxChain.mp τ.2
  have hne := (mem_orderComplex_iff.mp τ.2).1.mono h
  have h' := hτ (b := ⟨c, mem_orderComplex_iff.mpr ⟨hne, hc.isChain⟩⟩) h
  rwa [Finset.Subset.antisymm h h']

/-- The restriction of an order complex to a set `S` is the order complex of `S`. -/
theorem restrict_orderComplex (S : Set P) :
    (orderComplex P).toPreAbstractSimplicialComplex.restrict S =
      (orderComplex S).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun σ => (mem_restrict_iff_map _ _ _).trans
    (mem_orderComplex_iff.trans (Iff.trans ?_ mem_orderComplex_iff.symm))
  refine and_congr Finset.map_nonempty ?_
  rw [Finset.coe_map]
  constructor
  · intro h x hx y hy hxy
    exact h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ fun e => hxy (Subtype.ext e)
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact h hx hy fun e => hxy (congrArg _ e)

variable {r : P → ℤ}

/-- Rank selections of a finite graded poset satisfy the exchange condition. -/
theorem hasExchange_orderComplex [Finite P] (hr : ∀ ⦃x y⦄, x ⋖ y → r y = r x + 1) (R : Set ℤ) :
    (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).HasExchange (r ⁻¹' R) := by
  have := Fintype.ofFinite P
  classical
  have := Fintype.toLocallyFiniteOrder (α := P)
  have hmono : StrictMono r := (strictMono_iff_forall_covBy r).mpr fun x y h => by
    rw [hr h]
    exact lt_add_one _
  refine FaceLabeling.hasExchange_of_rank (fun τ hτ x hx y hy hxy => ?_)
    (fun τ σ hτ hσ x hx hne ho => ?_) R
  · by_contra h
    rcases (isMaxChain_of_isMax hτ).isChain.total hx hy with h' | h'
    · exact (hmono (h'.lt_of_ne h)).ne hxy
    · exact (hmono (h'.lt_of_ne (Ne.symm h))).ne' hxy
  · have hτ := isMaxChain_of_isMax hτ
    have hσ := isMaxChain_of_isMax hσ
    have hx : x ∈ τ.1 := hx
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ τ.1, z ≠ x := by
      by_contra h
      push Not at h
      exact hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, h⟩)
    rcases hτ.isChain.total hz hx with h | h
    · obtain ⟨u, hu, hux⟩ := exists_covBy_mem_of_isMaxChain' hτ hx (h.lt_of_ne hzx)
      obtain ⟨y, hy, huy⟩ := exists_covBy_mem_of_isMaxChain hσ (ho.mem_vert hu hux.lt.ne) hux.lt
      exact ⟨y, hy, by rw [hr huy, hr hux]⟩
    · obtain ⟨u, hu, hxu⟩ := exists_covBy_mem_of_isMaxChain hτ hx (h.lt_of_ne hzx.symm)
      obtain ⟨y, hy, hyu⟩ := exists_covBy_mem_of_isMaxChain' hσ (ho.mem_vert hu hxu.lt.ne') hxu.lt
      exact ⟨y, hy, by have := hr hyu; have := hr hxu; omega⟩

/-- **Rank selection for posets.** Let `P` be a poset with a rank function `r` that increases by `1`
along the covering relations. If the order complex of `P` is shellable, not necessarily pure, the
order complex of the subposet of the elements with rank in `R` is shellable, for every set `R`. The
maximal chains of `P` need not have the same length. -/
theorem IsNonpureShellable.rankSelection
    (hP : IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex)
    (hr : ∀ ⦃x y⦄, x ⋖ y → r y = r x + 1) (R : Set ℤ) :
    IsNonpureShellable (orderComplex {x // r x ∈ R}).toPreAbstractSimplicialComplex := by
  have : Finite P := by
    have := hP.finite_faces.to_subtype
    refine .of_injective (β := (orderComplex P).toPreAbstractSimplicialComplex.faces)
      (fun x => ⟨{x}, mem_orderComplex_iff.mpr ⟨Finset.singleton_nonempty x, by simp⟩⟩)
      fun x y h => Finset.singleton_injective (congrArg Subtype.val h)
  have h := isNonpureShellable_restrict_iff.mpr
    ((isNonpureShellable_iff_isShellable.mp hP).induced (hasExchange_orderComplex hr R))
  rwa [restrict_orderComplex] at h

end Poset

/-! ### Acyclic categories -/

namespace AcyclicCat

open CategoryTheory Opposite SSet
open scoped Simplicial

variable {C : Type u} [Category.{v} C]

/-- **Insertion of an object into a chain.** Let `s` be a chain of `n` composable arrows, let
`f : s i ⟶ z`, and if `i` is not the last place, let `g : z ⟶ s (i + 1)` be such that `f ≫ g` is the
arrow of the chain. Then there is a chain with `z` at the place `i + 1` such that `s` arises from it
by removing `z`. -/
theorem exists_insert {n : ℕ} (s : ComposableArrows C n) (i : Fin (n + 1)) {z : C} (f : s.obj i ⟶ z)
    (h : ∀ j : Fin (n + 1), ∀ hij : i.val + 1 = j.val, ∃ g : z ⟶ s.obj j,
      f ≫ g = s.map (homOfLE (Fin.le_def.mpr (by omega)))) :
    ∃ t : (nerve C) _⦋n + 1⦌, (nerve C).δ i.succ t = s ∧ t.obj i.succ = z := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by omega)
    exact ⟨ComposableArrows.mk₁ f, ComposableArrows.ext₀ rfl, rfl⟩
  | succ n ih =>
    obtain ⟨s, x, k, rfl⟩ := ComposableArrows.precomp_surjective s
    induction i using Fin.cases with
    | zero =>
      obtain ⟨g, hg⟩ := h 1 rfl
      have hg : f ≫ g = k := hg
      refine ⟨(s.precomp g).precomp f, ComposableArrows.ext_succ rfl rfl ?_, rfl⟩
      exact hg.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
    | succ i =>
      obtain ⟨t, rfl, rfl⟩ := ih s i f fun j hij => by
        obtain ⟨g, hg⟩ := h j.succ (by rw [Fin.val_succ, Fin.val_succ, hij])
        exact ⟨g, hg⟩
      refine ⟨ComposableArrows.precomp (C := C) (n := n + 1) t k, ?_, rfl⟩
      have key (a b a' b' : Fin (n + 3)) (h : a ≤ b) (h' : a' ≤ b') (ha : a = a') (hb : b = b') :
          HEq ((ComposableArrows.precomp (C := C) (n := n + 1) t k).map (homOfLE h))
            ((ComposableArrows.precomp (C := C) (n := n + 1) t k).map (homOfLE h')) := by
        subst ha hb
        rfl
      refine ComposableArrows.ext_succ rfl ?_ ?_
      · exact ConcreteCategory.congr_hom ((nerve C).δ_comp_δ (Fin.zero_le i.succ))
          (ComposableArrows.precomp (C := C) (n := n + 1) t k)
      · refine (conj_eqToHom_iff_heq' _ _ _ _).mpr ?_
        refine HEq.trans (key (Fin.succAbove i.succ.succ 0) (Fin.succAbove i.succ.succ 1) 0 1
          ((Fin.strictMono_succAbove _).monotone (Fin.zero_le _)) (Fin.zero_le _) ?_ ?_) HEq.rfl
        · exact Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)
        · exact Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by
            change 1 < i.val + 1 + 1
            omega))

variable [IsAcyclicCat C]

/-- If an object can be inserted properly into a chain after the place `i`, the chain is not a
maximal simplex of the nerve. -/
theorem not_isMax_of_insert {n : ℕ} {s : (nerve C) _⦋n⦌} (hs : s ∈ (nerve C).nonDegenerate n)
    (i : Fin (n + 1)) {z : C} (f : s.obj i ⟶ z) (hf : s.obj i ≠ z)
    (h : ∀ j : Fin (n + 1), ∀ hij : i.val + 1 = j.val, z ≠ s.obj j ∧ ∃ g : z ⟶ s.obj j,
      f ≫ g = s.map (homOfLE (Fin.le_def.mpr (by omega)))) : ¬ IsMax (N.mk s hs) := by
  obtain ⟨t, rfl, rfl⟩ := exists_insert s i f fun j hij => (h j hij).2
  -- the new object is not an object of the chain
  have hne : ∀ b, t.obj i.succ ≠ ((nerve C).δ i.succ t).obj b := fun b e => by
    rcases le_or_gt b i with hb | hb
    · exact hf (IsAcyclicCat.obj_eq f (eqToHom e ≫ ((nerve C).δ i.succ t).map (homOfLE hb)))
    · have hj : i.val + 1 < n + 1 := lt_of_le_of_lt (Nat.succ_le_of_lt hb) b.2
      obtain ⟨hz, g, -⟩ := h ⟨i.val + 1, hj⟩ rfl
      exact hz (IsAcyclicCat.obj_eq g (((nerve C).δ i.succ t).map
        (homOfLE (Fin.le_def.mpr (Nat.succ_le_of_lt hb))) ≫ eqToHom e.symm))
  have ht : t ∈ (nerve C).nonDegenerate (n + 1) := by
    refine (mem_nonDegenerate_iff_injective t).mpr fun a b hab => ?_
    have hinj := (mem_nonDegenerate_iff_injective _).mp hs
    induction a using Fin.succAboveCases i.succ with
    | x =>
      induction b using Fin.succAboveCases i.succ with
      | x => rfl
      | p b => exact (hne b hab).elim
    | p a =>
      induction b using Fin.succAboveCases i.succ with
      | x => exact (hne a hab.symm).elim
      | p b => exact congrArg _ (hinj hab)
  exact (N_covBy_iff.mpr ⟨n, t, ht, i.succ, rfl, rfl⟩).lt.not_isMax

section Maximal

variable {n : ℕ} {s : (nerve C) _⦋n⦌} {hs : s ∈ (nerve C).nonDegenerate n}
  (hmax : IsMax (N.mk s hs))

include hmax

/-- The last object of a maximal chain has no arrow to another object. -/
theorem eq_of_isMax_last {z : C} (f : s.obj (Fin.last n) ⟶ z) : s.obj (Fin.last n) = z := by
  by_contra hf
  exact not_isMax_of_insert hs (Fin.last n) f hf (fun j hj => by
    have := j.2
    rw [Fin.val_last] at hj
    omega) hmax

/-- The first object of a maximal chain has no arrow from another object. -/
theorem eq_of_isMax_zero {z : C} (f : z ⟶ s.obj 0) : z = s.obj 0 := by
  by_contra hf
  have ht : ComposableArrows.precomp (C := C) (n := n) s f ∈ (nerve C).nonDegenerate (n + 1) := by
    refine (mem_nonDegenerate_iff_ne _).mpr fun i => ?_
    induction i using Fin.cases with
    | zero => exact hf
    | succ i =>
      cases n with
      | zero => exact i.elim0
      | succ n => exact (mem_nonDegenerate_iff_ne s).mp hs i
  exact (N_covBy_iff.mpr ⟨n, _, ht, 0, rfl, rfl⟩).lt.not_isMax hmax

/-- The arrows of a maximal chain are indecomposable. -/
theorem indecomposable_of_isMax (i : Fin n) :
    Indecomposable (s.map (homOfLE i.castSucc_le_succ)) := by
  refine ⟨(mem_nonDegenerate_iff s).mp hs i, fun z g h hgh => ?_⟩
  rw [identities_iff, identities_iff]
  by_contra hcon
  rw [not_or] at hcon
  refine not_isMax_of_insert hs i.castSucc g hcon.1 (fun j hj => ?_) hmax
  obtain rfl : j = i.succ := Fin.ext hj.symm
  exact ⟨hcon.2, h, hgh⟩

variable {r : C → ℤ} (hr : IsGradedBy C r)

include hr

/-- The ranks of the objects of a maximal chain in a graded acyclic category are consecutive. -/
theorem rank_of_isMax (i : Fin (n + 1)) : r (s.obj i) = r (s.obj 0) + i.val := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [hr _ (indecomposable_of_isMax hmax i), ih, Fin.val_castSucc, Fin.val_succ]
    push_cast
    ring

end Maximal

/-- The vertices of a simplex of the nerve, as a set of objects. -/
theorem mem_vert_nerve {x : (nerve C).N} {c : (nerve C) _⦋0⦌} :
    c ∈ (nFaceLabeling (nerve C)).vert x ↔ ∃ i, x.simplex.obj i = c.obj 0 := by
  rw [← Finset.mem_coe, coe_vert_nFaceLabeling]
  exact exists_congr fun i => ⟨fun h => congrArg (fun c : (nerve C) _⦋0⦌ => c.obj 0) h,
    fun h => ComposableArrows.ext₀ h⟩

/-- The objects of a maximal chain in a graded acyclic category have different ranks. -/
theorem injOn_rank_of_isMax {r : C → ℤ} (hr : IsGradedBy C r) {x : (nerve C).N} (hx : IsMax x) :
    Set.InjOn (fun c : (nerve C) _⦋0⦌ => r (c.obj 0))
      ((nFaceLabeling (nerve C)).vert x : Set _) := by
  intro a ha b hb hab
  obtain ⟨n, ⟨s, hs⟩, rfl⟩ := x.mk_surjective
  obtain ⟨i, hi⟩ := mem_vert_nerve.mp ha
  obtain ⟨j, hj⟩ := mem_vert_nerve.mp hb
  have hab : r (a.obj 0) = r (b.obj 0) := hab
  rw [← hi, ← hj] at hab
  have h₁ := rank_of_isMax hx hr i
  have h₂ := rank_of_isMax hx hr j
  obtain rfl : i = j := Fin.ext (by
    have := h₁.symm.trans (hab.trans h₂)
    omega)
  exact ComposableArrows.ext₀ (hi.symm.trans hj)

/-- Rank selections of a graded acyclic category satisfy the exchange condition. -/
theorem hasExchange_nerve {r : C → ℤ} (hr : IsGradedBy C r) (R : Set ℤ) :
    (nFaceLabeling (nerve C)).HasExchange {c | r (c.obj 0) ∈ R} := by
  refine FaceLabeling.hasExchange_of_rank (r := fun c : (nerve C) _⦋0⦌ => r (c.obj 0))
    (fun x hx => injOn_rank_of_isMax hr hx) (fun x y hx hy c hc hne ho => ?_) R
  obtain ⟨n, ⟨s, hs⟩, rfl⟩ := x.mk_surjective
  obtain ⟨m, ⟨t, ht⟩, rfl⟩ := y.mk_surjective
  obtain ⟨i, hi⟩ := mem_vert_nerve.mp hc
  have hi : s.obj i = c.obj 0 := hi
  have hsinj := (mem_nonDegenerate_iff_injective s).mp hs
  -- the objects of the chain `s` other than `c` lie in the chain `t`
  have hst : ∀ j, j ≠ i → ∃ k, t.obj k = s.obj j := fun j hj => by
    have hj' : (ComposableArrows.mk₀ (s.obj j) : (nerve C) _⦋0⦌) ∈
        (nFaceLabeling (nerve C)).vert (N.mk s hs) := mem_vert_nerve.mpr ⟨j, rfl⟩
    exact mem_vert_nerve.mp (ho.mem_vert hj' fun e => hj (hsinj
      ((congrArg (fun c : (nerve C) _⦋0⦌ => c.obj 0) e).trans hi.symm)))
  suffices h : ∃ k, r (t.obj k) = r (s.obj i) by
    obtain ⟨k, hk⟩ := h
    exact ⟨ComposableArrows.mk₀ (t.obj k), mem_vert_nerve.mpr ⟨k, rfl⟩,
      hk.trans (congrArg r hi)⟩
  induction i using Fin.cases with
  | zero =>
    cases n with
    | zero =>
      refine (hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, fun d hd => ?_⟩)).elim
      obtain ⟨j, hj⟩ := mem_vert_nerve.mp hd
      obtain rfl : j = 0 := Fin.ext (by
        have : j.val < 0 + 1 := j.2
        exact Nat.lt_one_iff.mp this)
      exact ComposableArrows.ext₀ (hj.symm.trans hi)
    | succ n =>
      have h10 : (1 : Fin (n + 2)) ≠ 0 := one_ne_zero
      obtain ⟨k, hk⟩ := hst 1 h10
      have h₁ : r (s.obj 1) = r (s.obj 0) + 1 := hr _ (indecomposable_of_isMax hx 0)
      induction k using Fin.cases with
      | zero =>
        have e := eq_of_isMax_zero hy (s.map (homOfLE (Fin.zero_le 1)) ≫ eqToHom hk.symm)
        exact (h10 (hsinj (e.trans hk)).symm).elim
      | succ k =>
        have h₂ : r (t.obj k.succ) = r (t.obj k.castSucc) + 1 :=
          hr _ (indecomposable_of_isMax hy k)
        exact ⟨k.castSucc, add_right_cancel (h₂.symm.trans ((congrArg r hk).trans h₁))⟩
  | succ i =>
    obtain ⟨k, hk⟩ := hst i.castSucc i.castSucc_lt_succ.ne
    have h₁ : r (s.obj i.succ) = r (s.obj i.castSucc) + 1 :=
      hr _ (indecomposable_of_isMax hx i)
    induction k using Fin.lastCases with
    | last =>
      have e := eq_of_isMax_last hy (eqToHom hk ≫ s.map (homOfLE i.castSucc_le_succ))
      exact (i.castSucc_lt_succ.ne (hsinj (hk.symm.trans e))).elim
    | cast k =>
      have h₂ : r (t.obj k.succ) = r (t.obj k.castSucc) + 1 :=
        hr _ (indecomposable_of_isMax hy k)
      exact ⟨k.succ, h₂.trans ((congrArg (r · + 1) hk).trans h₁.symm)⟩

section FullSubcategory

variable (p : ObjectProperty C)

omit [IsAcyclicCat C] in
/-- Chains in a full subcategory are determined by the chains in the category. -/
theorem comp_ι_injective {n : ℕ} {s t : Fin (n + 1) ⥤ p.FullSubcategory}
    (h : s ⋙ p.ι = t ⋙ p.ι) : s = t := by
  have key : ∀ (a b : Fin (n + 1) ⥤ C) (ha : ∀ i, p (a.obj i)) (hb : ∀ i, p (b.obj i)), a = b →
      p.lift a ha = p.lift b hb := by
    rintro a _ ha hb rfl
    rfl
  exact key _ _ (fun i => (s.obj i).property) (fun i => (t.obj i).property) h

/-- A simplex of the nerve of a full subcategory, as a simplex of the nerve of the category. -/
def nerveFullSubcategoryMap (x : (nerve p.FullSubcategory).N) : {x : (nerve C).N //
    ((nFaceLabeling (nerve C)).vert x : Set ((nerve C) _⦋0⦌)) ⊆ {c | p (c.obj 0)}} :=
  ⟨N.mk (X := nerve C) (n := x.dim) (x.simplex ⋙ p.ι)
    ((mem_nonDegenerate_iff_injective _).mpr fun _ _ h =>
      (mem_nonDegenerate_iff_injective _).mp x.nonDegenerate
        (ObjectProperty.FullSubcategory.ext h)),
    fun _ hc => by
      obtain ⟨i, hi⟩ := mem_vert_nerve.mp hc
      exact (congrArg p hi).mp (x.simplex.obj i).property⟩

theorem nerveFullSubcategoryMap_le_iff {x y : (nerve p.FullSubcategory).N} :
    nerveFullSubcategoryMap p x ≤ nerveFullSubcategoryMap p y ↔ x ≤ y :=
  N.le_iff_exists_mono.trans (Iff.trans (exists_congr fun f => exists_congr fun _ =>
    ⟨fun h => comp_ι_injective p (n := x.dim) (t := x.simplex)
      (s := (nerve p.FullSubcategory).map f.op y.simplex) h,
      fun h => congrArg (fun s : Fin (x.dim + 1) ⥤ p.FullSubcategory => s ⋙ p.ι) h⟩)
      (N.le_iff_exists_mono (x := x) (y := y)).symm)

theorem nerveFullSubcategoryMap_surjective : Function.Surjective (nerveFullSubcategoryMap p) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, ⟨s, hs⟩, rfl⟩ := x.mk_surjective
  have hp : ∀ i, p (s.obj i) := fun i =>
    hx (a := ComposableArrows.mk₀ (s.obj i)) (Finset.mem_coe.mpr (mem_vert_nerve.mpr ⟨i, rfl⟩))
  exact ⟨N.mk (X := nerve p.FullSubcategory) (n := n) (p.lift s hp)
    ((mem_nonDegenerate_iff_injective _).mpr fun i j h =>
      (mem_nonDegenerate_iff_injective _).mp hs
        (congrArg ObjectProperty.FullSubcategory.obj h)), rfl⟩

/-- The simplices of the nerve of a full subcategory are the simplices of the nerve with all
vertices in the subcategory. -/
noncomputable def nerveFullSubcategoryIso : (nerve p.FullSubcategory).N ≃o {x : (nerve C).N //
    ((nFaceLabeling (nerve C)).vert x : Set ((nerve C) _⦋0⦌)) ⊆ {c | p (c.obj 0)}} :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (nerveFullSubcategoryMap p)
    fun _ _ => nerveFullSubcategoryMap_le_iff p) (nerveFullSubcategoryMap_surjective p)

theorem dim_nerveFullSubcategoryIso (x : (nerve p.FullSubcategory).N) :
    (nerveFullSubcategoryIso p x).1.dim = x.dim := rfl

end FullSubcategory

/-- **Rank selection for acyclic categories.** Let `C` be an acyclic category with a rank function
`r` that increases by `1` along the indecomposable arrows. If the nerve of `C` is shellable, not
necessarily pure, the nerve of the full subcategory of the objects with rank in `R` is shellable,
for every set `R`. The maximal chains of `C` need not have the same length. -/
theorem isShellable_nerve_rankSelection {r : C → ℤ} (hr : IsGradedBy C r)
    (hC : (nFaceLabeling (nerve C)).IsShellable) (R : Set ℤ) :
    (nFaceLabeling (nerve (ObjectProperty.FullSubcategory fun x : C => r x ∈ R))).IsShellable := by
  refine (FaceLabeling.isShellable_iff_of_orderIso (nerveFullSubcategoryIso fun x : C => r x ∈ R)
    fun x => ?_).mpr (hC.induced (hasExchange_nerve hr R))
  rw [FaceLabeling.vert_induced, card_vert_nFaceLabeling, card_vert_nFaceLabeling,
    dim_nerveFullSubcategoryIso]

theorem mem_image_rank_vert {r : C → ℤ} {x : (nerve C).N} {k : ℤ} :
    k ∈ (fun c : (nerve C) _⦋0⦌ => r (c.obj 0)) '' ((nFaceLabeling (nerve C)).vert x : Set _) ↔
      ∃ i, r (x.simplex.obj i) = k := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨i, hi⟩ := mem_vert_nerve.mp hc
    exact ⟨i, congrArg r hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨ComposableArrows.mk₀ (x.simplex.obj i), mem_vert_nerve.mpr ⟨i, rfl⟩, rfl⟩

/-- Let `C` be an acyclic category with a rank function `r`, and let `F` be a list of the maximal
chains of `C`, all of them with the same set of ranks. Then every maximal chain meets the full
subcategory of the objects with rank in `R` in a maximal chain of this subcategory. -/
theorem tracesMaximal_nerve {r : C → ℤ} (hr : IsGradedBy C r) {I : Type w} [LinearOrder I]
    {F : I → (nerve C).N} (hF : (nFaceLabeling (nerve C)).IsShelling F)
    (h : ∀ i j a, ∃ b, r ((F j).simplex.obj b) = r ((F i).simplex.obj a)) (R : Set ℤ) :
    (nFaceLabeling (nerve C)).TracesMaximal {c | r (c.obj 0) ∈ R} := by
  refine FaceLabeling.tracesMaximal_of_rank (r := fun c : (nerve C) _⦋0⦌ => r (c.obj 0))
    (fun σ => ?_) (fun x hx => injOn_rank_of_isMax hr hx) (fun x y hx hy k hk => ?_) R
  · obtain ⟨j, hj⟩ := hF.exists_le σ
    exact ⟨F j, hF.isMax_iff.mpr ⟨j, rfl⟩, hj⟩
  · obtain ⟨i, rfl⟩ := hF.isMax_iff.mp hx
    obtain ⟨j, rfl⟩ := hF.isMax_iff.mp hy
    obtain ⟨a, rfl⟩ := mem_image_rank_vert.mp hk
    exact mem_image_rank_vert.mpr (h i j a)

/-- **Rank selection for acyclic categories, with an explicit order.** Let `F` be a shelling of the
nerve of `C`, let `p` be a property of objects, and assume that every maximal chain of `C` meets the
full subcategory given by `p` in a maximal chain of this subcategory, as in
`TopComb.AcyclicCat.tracesMaximal_nerve`. Then the restrictions of the chains `F j` to the
subcategory, in the given order and without repetitions, are a shelling of its nerve. -/
theorem isShelling_nerve_fullSubcategory {I : Type w} [LinearOrder I] [WellFoundedLT I]
    {F : I → (nerve C).N} (hF : (nFaceLabeling (nerve C)).IsShelling F) (p : ObjectProperty C)
    (h : (nFaceLabeling (nerve C)).TracesMaximal {c | p (c.obj 0)}) :
    (nFaceLabeling (nerve p.FullSubcategory)).IsShelling
      ((nerveFullSubcategoryIso p).symm ∘ (nFaceLabeling (nerve C)).traces {c | p (c.obj 0)} F) :=
  (hF.isShelling_induced h).map_orderIso _ fun x => by
    rw [card_vert_nFaceLabeling, ← dim_nerveFullSubcategoryIso, OrderIso.apply_symm_apply,
      FaceLabeling.vert_induced, card_vert_nFaceLabeling]

end AcyclicCat

end TopComb
