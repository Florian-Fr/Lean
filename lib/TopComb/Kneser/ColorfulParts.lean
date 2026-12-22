module

public import TopComb.Index.KneserHypergraphIndex
public import TopComb.Kneser.ColorabilityDefect

/-!
# Colorful parts in Kneser hypergraphs

Theorem 1 of Meunier, *Colorful hypergraphs in Kneser hypergraphs*
(arXiv:1306.1112). A face of the deleted join gives disjoint shores of the
ground set. We count the colors represented on each shore, capping each count
at one more than the minimum. The group index forces some face to have total
capped count at least the colorability defect.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open TopComb.PFoldDeletedJoin TopComb.PFoldPoints

namespace TopComb.ColorfulParts

variable {G : Type} [Group G] [Fintype G] [Nontrivial G] {n : ℕ}

private abbrev Assignment (G : Type) (n : ℕ) :=
  Face (GIndex.E G n).toPreAbstractSimplicialComplex

local instance : MulAction G (Face (GIndex.E G n).toPreAbstractSimplicialComplex) := (GIndex.E G n).faceMulAction G

local instance : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    (GIndex.E G n).toPreAbstractSimplicialComplex).IsSimplicialAction G :=
  IsSimplicialAction.barycentricSubdivision (K := GIndex.E G n) (G := G)

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

/-- Comparable assignments of equal rank must have the same sign. For an
equivariant labeling of this kind at least one rank is at least n+1. -/
private theorem high_rank (r : Assignment G n → ℕ) (s : Assignment G n → G)
    (hpos : ∀ σ, 0 < r σ)
    (hr : ∀ g : G, ∀ σ, r (g • σ) = r σ)
    (hs : ∀ g : G, ∀ σ, s (g • σ) = g * s σ)
    (hcmp : ∀ σ τ, σ ≤ τ → r σ = r τ → s σ = s τ) :
    ∃ σ, n + 1 ≤ r σ := by
  classical
  cases n with
  | zero => exact ⟨⟨{⟨0, 1⟩}, (GIndex.E G 0).singleton_mem _⟩, hpos _⟩
  | succ n =>
    by_contra! hl
    let K := GIndex.E G (n+1)
    let v : Assignment G (n+1) → (Σ _ : Fin (n+1), G) :=
      fun σ => ⟨⟨r σ - 1, by have := hl σ; omega⟩, s σ⟩
    have hv (σ τ : Assignment G (n+1)) (hστ : σ ≤ τ)
        (he : (v σ).1 = (v τ).1) : v σ = v τ := by
      have h : r σ - 1 = r τ - 1 := congrArg Fin.val he
      have heq : r σ = r τ := by have := hpos σ; have := hpos τ; omega
      exact Sigma.ext he (heq_of_eq (hcmp σ τ hστ heq))
    let f : PreAbstractSimplicialComplex.SimplicialMap
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
        (GIndex.E G n).toPreAbstractSimplicialComplex := {
      toFun := v
      map_face' := by
        intro t ht
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at ht
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.mem_indexedJoin_iff]
        refine ⟨ht.1.image _, ?_⟩
        intro i hi j hj h
        obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hi
        obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hj
        by_cases he : σ = τ
        · rw [he]
        rcases ht.2 hσ hτ he with hστ | hτσ
        · exact hv _ _ hστ h
        · exact (hv _ _ hτσ h.symm).symm }
    have hv' (g : G) (σ : Assignment G (n+1)) : f (g • σ) = g • f σ := by
      change v (g • σ) = g • v σ
      simp [v, hr, hs, Sigma.smul_mk]
    let F : EquivariantMap G (GIndex.EG G (n+1)) (GIndex.EG G n) := {
      toContinuousMap := f.realizationMap.comp
        ⟨(barycentricSubdivisionRealizationHomeomorph K).symm,
          (barycentricSubdivisionRealizationHomeomorph K).symm.continuous⟩
      map_smul' := by
        intro g x
        change f.realizationMap ((barycentricSubdivisionRealizationHomeomorph K).symm
          (g • x)) = _
        rw [barycentricSubdivisionRealizationHomeomorph_symm_smul,
          SimplicialJoin.realizationMap_smul _ _ f hv']
        rfl }
    have h := GIndex.gIndex_le_of_map F
    rw [GIndex.gIndex_E] at h
    have h' : n+1 ≤ n := by exact_mod_cast h
    omega


section Counts

variable {ι α : Type*} [Fintype ι] [Nonempty ι]

private def base (C : ι → Finset α) : ℕ :=
  univ.inf' univ_nonempty (fun i => (C i).card)

private theorem base_le (C : ι → Finset α) (i : ι) : base C ≤ (C i).card :=
  inf'_le (fun j => (C j).card) (mem_univ i)

private theorem base_eq (C : ι → Finset α) : ∃ i, base C = (C i).card := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty fun j => (C j).card
  exact ⟨i, hi⟩

private def extra (C : ι → Finset α) : Finset ι :=
  univ.filter fun i => base C < (C i).card

private theorem mem_extra {C : ι → Finset α} {i : ι} :
    i ∈ extra C ↔ base C < (C i).card := by simp [extra]

private theorem extra_lt (C : ι → Finset α) : (extra C).card < Fintype.card ι := by
  obtain ⟨i, hi⟩ := base_eq C
  exact card_lt_univ_of_notMem (x := i) (by simp [mem_extra, hi])

/-- Number of colors counted over the shores, capping the size of each shore at
one more than the smallest size. -/
private def capacity (C : ι → Finset α) : ℕ :=
  Fintype.card ι * base C + (extra C).card

private theorem capacity_div (C : ι → Finset α) :
    capacity C / Fintype.card ι = base C := by
  rw [capacity, Nat.mul_add_div Fintype.card_pos, Nat.div_eq_of_lt (extra_lt C), add_zero]

private theorem capacity_zero (C : ι → Finset α) :
    capacity C = 0 ↔ ∀ i, C i = ∅ := by
  constructor
  · intro hz i
    have hb : base C = 0 := by rw [← capacity_div, hz, Nat.zero_div]
    have he : extra C = ∅ := card_eq_zero.mp (by simpa [capacity, hb] using hz)
    have hi : i ∉ extra C := by simp [he]
    simpa [mem_extra, hb] using hi
  · intro h
    obtain ⟨i, hi⟩ := base_eq C
    have hb : base C = 0 := by simp [hi, h]
    simp [capacity, hb, extra, h]

/-- Choose one nonempty fiber of a tuple in a way independent of the order
of indexing. -/
private def picked {β : Type*} (A : ι → β) : β :=
  Classical.choose (Set.range_nonempty A)

private def fiber {β : Type*} (A : ι → β) : Finset ι :=
  open Classical in univ.filter fun i => A i = picked A

private theorem mem_fiber {β : Type*} {A : ι → β} {i : ι} :
    i ∈ fiber A ↔ A i = picked A := by
  classical
  simp [fiber]

private theorem fiber_ne {β : Type*} (A : ι → β) : (fiber A).Nonempty := by
  obtain ⟨i, hi⟩ := (show picked A ∈ Set.range A from Classical.choose_spec (Set.range_nonempty A))
  exact ⟨i, mem_fiber.mpr hi⟩

private theorem fiber_lt {β : Type*} {A : ι → β}
    (h : ¬ ∀ i j, A i = A j) : (fiber A).card < Fintype.card ι := by
  rw [card_lt_iff_ne_univ]
  intro he
  have hf (i : ι) : A i = picked A := mem_fiber.mp (by simp [he])
  exact h fun i j => (hf i).trans (hf j).symm

private theorem fiber_comp {β : Type*} (A : ι → β) (e : ι ≃ ι) :
    fiber (A ∘ e) = (fiber A).map e.symm.toEmbedding := by
  have hp : picked (A ∘ e) = picked A := by
    unfold picked
    have h : Set.range (A ∘ e) = Set.range A := by rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    congr 1
    rw [h]
  ext i
  rw [mem_fiber, hp, mem_map]
  exact ⟨fun h => ⟨e i, mem_fiber.mpr h, e.symm_apply_apply i⟩,
    by rintro ⟨j, hj, rfl⟩; simpa using mem_fiber.mp hj⟩

private def mark (C : ι → Finset α) : Finset ι :=
  open Classical in if extra C = ∅ then fiber C else extra C

private theorem mark_ne (C : ι → Finset α) : (mark C).Nonempty := by
  unfold mark
  split
  · exact fiber_ne _
  · exact nonempty_iff_ne_empty.mpr ‹_›

private theorem mark_lt {C : ι → Finset α} (h : ¬ ∀ i j, C i = C j) :
    (mark C).card < Fintype.card ι := by
  unfold mark
  split
  · exact fiber_lt h
  · exact extra_lt C

private theorem mark_eq {C D : ι → Finset α} (h : ∀ i, C i ⊆ D i)
    (he : capacity C = capacity D) : mark C = mark D := by
  have hb : base C = base D := by rw [← capacity_div, ← capacity_div D, he]
  have hx : extra C = extra D := by
    refine eq_of_subset_of_card_le (fun i hi => mem_extra.mpr ?_) ?_
    · rw [← hb]
      exact (mem_extra.mp hi).trans_le (card_le_card (h i))
    · unfold capacity at he
      rw [hb] at he
      omega
  by_cases h₀ : extra D = ∅
  · have hc : C = D := by
      funext i
      refine eq_of_subset_of_card_le (h i) ?_
      have hi : i ∉ extra D := by simp [h₀]
      rw [mem_extra, not_lt] at hi
      exact hi.trans (hb.ge.trans (base_le C i))
    rw [hc]
  · simp [mark, hx, h₀]

private theorem extra_comp (C : ι → Finset α) (e : ι ≃ ι) :
    base (C ∘ e) = base C ∧ extra (C ∘ e) = (extra C).map e.symm.toEmbedding := by
  obtain ⟨i, hi⟩ := base_eq C
  obtain ⟨j, hj⟩ := base_eq (C ∘ e)
  have hb : base (C ∘ e) = base C := by
    apply le_antisymm
    · simpa [hi] using base_le (C ∘ e) (e.symm i)
    · rw [hj]
      exact base_le C (e j)
  refine ⟨hb, ?_⟩
  ext l
  rw [mem_extra, hb, mem_map]
  exact ⟨fun h => ⟨e l, mem_extra.mpr h, e.symm_apply_apply l⟩,
    by rintro ⟨j, hj, rfl⟩; simpa using mem_extra.mp hj⟩

private theorem capacity_comp (C : ι → Finset α) (e : ι ≃ ι) :
    capacity (C ∘ e) = capacity C := by
  obtain ⟨hb, he⟩ := extra_comp C e
  rw [capacity, hb, he, card_map, capacity]

private theorem mark_comp (C : ι → Finset α) (e : ι ≃ ι) :
    mark (C ∘ e) = (mark C).map e.symm.toEmbedding := by
  rw [mark, (extra_comp C e).2, mark, fiber_comp]
  by_cases hx : extra C = ∅
  · simp [hx]
  · rw [ite_eq_right (mt Finset.map_eq_empty.mp hx), ite_eq_right hx]

end Counts

section Prime

variable {p : ℕ} [Fact p.Prime]

private abbrev Z (p : ℕ) := Multiplicative (ZMod p)

private theorem card_Z (p : ℕ) [Fact p.Prime] : Fintype.card (Z p) = p := by
  change Fintype.card (Multiplicative (ZMod p)) = p
  rw [Fintype.card_multiplicative, ZMod.card]

/-- A sign for a nonempty proper set of the p shores, by averaging indices modulo p. -/
private def sign (S : Finset (Z p)) : Z p :=
  Multiplicative.ofAdd ((∑ i ∈ S, i.toAdd) / (S.card : ZMod p))

private theorem sign_map (g : Z p) (S : Finset (Z p)) (hne : S.Nonempty)
    (hlt : S.card < Fintype.card (Z p)) :
    sign (S.map (Equiv.mulLeft g⁻¹).symm.toEmbedding) = g * sign S := by
  rw [card_Z] at hlt
  have h : (S.card : ZMod p) ≠ 0 := by
    intro hc
    exact (not_le.mpr hlt) (Nat.le_of_dvd (card_pos.mpr hne)
      ((ZMod.natCast_eq_zero_iff _ _).mp hc))
  change Multiplicative.ofAdd _ = Multiplicative.ofAdd
    (g.toAdd + (∑ i ∈ S, i.toAdd) / (S.card : ZMod p))
  congr 1
  rw [sum_map, card_map]
  have happ (i : Z p) : ((Equiv.mulLeft g⁻¹).symm.toEmbedding i).toAdd =
      g.toAdd + i.toAdd := by
    simp
  simp only [happ, sum_add_distrib, sum_const, nsmul_eq_mul, add_div]
  rw [mul_div_cancel_left₀ _ h]

end Prime

section Extraction

variable {ι α β : Type*} [Fintype ι] [Nonempty ι]

/-- Every total up to the capacity admits an equitable allocation of the
available colors among the shores. -/
private theorem balanced_counts (C : ι → Finset β) (t : ℕ) (h : t ≤ capacity C) :
    ∃ a : ι → ℕ, (∀ i, a i ≤ (C i).card) ∧ (∑ i, a i) = t ∧ ∀ i j, a i ≤ a j + 1 := by
  classical
  let k := Fintype.card ι
  have hq : t / k ≤ base C := (Nat.div_le_div_right h).trans (capacity_div C).le
  have hu : ∃ U : Finset ι, U.card = t % k ∧ ∀ i ∈ U, t / k < (C i).card := by
    rcases hq.eq_or_lt with hb | hb
    · have hx : t % k ≤ (extra C).card := by
        have ht := Nat.div_add_mod t k
        rw [hb] at ht
        change t ≤ k * base C + _ at h
        omega
      obtain ⟨U, hU, hu⟩ := Finset.exists_subset_card_eq hx
      exact ⟨U, hu, fun i hi => hb.trans_lt (mem_extra.mp (hU hi))⟩
    · have hx : t % k ≤ (univ : Finset ι).card := by
        rw [card_univ]
        exact (Nat.mod_lt _ Fintype.card_pos).le
      obtain ⟨U, _, hu⟩ := Finset.exists_subset_card_eq hx
      exact ⟨U, hu, fun i _ => hb.trans_le (base_le C i)⟩
  obtain ⟨U, hu, hh⟩ := hu
  refine ⟨fun i => t / k + if i ∈ U then 1 else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hh i ‹_›
    · exact hq.trans (base_le C i)
  · rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, sum_boole]
    simpa [hu, k] using Nat.div_add_mod t k
  · intro i j
    dsimp only
    split_ifs <;> omega

private def colors (F : Set (Finset α)) (c : Finset α → β) (A : Finset α) : Finset β :=
  open Classical in (A.powerset.filter (· ∈ F)).image c

private theorem mem_colors {F : Set (Finset α)} {c : Finset α → β}
    {A : Finset α} {b : β} :
    b ∈ colors F c A ↔ ∃ E ∈ F, E ⊆ A ∧ c E = b := by
  classical
  simp only [colors, mem_image, mem_filter, mem_powerset]
  aesop

private theorem rainbow_selection (F : Set (Finset α)) (c : Finset α → β)
    (A : Finset α) (n : ℕ) (h : n ≤ (colors F c A).card) :
    ∃ R : Finset (Finset α), (∀ E ∈ R, E ∈ F ∧ E ⊆ A) ∧ Set.InjOn c R ∧ R.card = n := by
  classical
  obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq h
  choose E hE he hc using fun i : T => mem_colors.mp (hT i.2)
  have hi : Function.Injective E :=
    fun _ _ h => Subtype.ext ((hc _).symm.trans ((congrArg c h).trans (hc _)))
  refine ⟨univ.image E, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨i, _, rfl⟩ := mem_image.mp hM
    exact ⟨hE i, he i⟩
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact congrArg E (Subtype.ext ((hc i).symm.trans (hab.trans (hc j))))
  · rw [card_image_of_injective _ hi, card_univ, Fintype.card_coe, ht]

end Extraction

section Coloring

variable {α β : Type*} [Fintype α] {p : ℕ} [Fact p.Prime]

private theorem many_colors (F : Set (Finset α)) (c : Finset α → β)
    (hc : ∀ u : Fin p → Finset α, (∀ i, u i ∈ F) →
      (∀ i j, i ≠ j → Disjoint (u i) (u j)) → ∃ i j, c (u i) ≠ c (u j))
    (e : Fin (n+1) ↪ α) (hn : Fintype.card α = n+1)
    (hp : 0 < colorabilityDefect p F) :
    ∃ A : Z p → Finset α, (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      colorabilityDefect p F ≤ capacity (fun i => colors F c (A i)) := by
  classical
  have hprime := (Fact.out : p.Prime)
  have : Nontrivial (Z p) := by
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hprime.one_lt.ne'
    exact inferInstanceAs (Nontrivial (Multiplicative (ZMod p)))
  let b : Fin p ≃ Z p := (Fintype.equivFinOfCardEq (card_Z p)).symm
  let A (σ : Assignment (Z p) n) (i : Z p) : Finset α := (slice σ.val i).map e
  let C (σ : Assignment (Z p) n) (i : Z p) := colors F c (A σ i)
  have hinj (σ : Assignment (Z p) n) :
      Set.InjOn Sigma.fst (σ.val : Set (Σ _ : Fin (n+1), Z p)) :=
    (TauCeti.mem_indexedJoin_iff.mp σ.property).2
  have hd (σ) (i j) (hij : i ≠ j) : Disjoint (A σ i) (A σ j) :=
    (disjoint_map e).mpr (disjoint_slice (hinj σ) hij)
  have hne (σ : Assignment (Z p) n) : σ.val.Nonempty :=
    (TauCeti.mem_indexedJoin_iff.mp σ.property).1
  have hA (σ) : ¬ ∀ i j, A σ i = A σ j := by
    intro he
    obtain ⟨⟨v,i⟩, hv⟩ := hne σ
    obtain ⟨j, hj⟩ := exists_ne i
    have ha : e v ∈ A σ i := mem_map_of_mem e (mem_slice.mpr hv)
    exact disjoint_left.mp (hd σ i j hj.symm) ha (he i j ▸ ha)
  have hC (σ) (h : capacity (C σ) ≠ 0) : ¬ ∀ i j, C σ i = C σ j := by
    intro he
    have hne : (C σ 1).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      exact fun hz => h ((capacity_zero _).mpr fun i => (he i 1).trans hz)
    obtain ⟨a, ha⟩ := hne
    have ha' (i : Fin p) : a ∈ colors F c (A σ (b i)) := by
      change a ∈ C σ (b i)
      rw [← he 1 (b i)]
      exact ha
    choose u hu hu' hcu using fun i => mem_colors.mp (ha' i)
    obtain ⟨i, j, hij⟩ := hc u hu fun i j h =>
      (hd σ _ _ (b.injective.ne h)).mono (hu' i) (hu' j)
    exact hij ((hcu i).trans (hcu j).symm)
  let m := n + 1 - colorabilityDefect p F
  have small (σ) (h : capacity (C σ) = 0) : σ.val.card ≤ m := by
    have hb : (∑ i : Fin p, (A σ (b i)).card) ≤ Fintype.card α - colorabilityDefect p F := by
      apply sum_card_le_card_sub_colorabilityDefect
        (A := fun i => A σ (b i)) (fun i j h => hd σ _ _ (b.injective.ne h))
      intro i E hE hsub
      have he : c E ∈ C σ (b i) := mem_colors.mpr ⟨E, hE, hsub, rfl⟩
      rw [(capacity_zero _).mp h (b i)] at he
      exact notMem_empty _ he
    rw [hn, Equiv.sum_comp b (fun i => (A σ i).card)] at hb
    have hsub : σ.val.image Sigma.fst ⊆ univ.biUnion (slice σ.val) := by
      intro v hv
      obtain ⟨⟨v, i⟩, hvi, rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_slice.mpr hvi⟩
    have hle := (card_le_card hsub).trans (card_biUnion_le (s := univ) (t := slice σ.val))
    rw [card_image_of_injOn (hinj σ)] at hle
    simp only [A, card_map] at hb
    exact hle.trans hb
  let r (σ) := if capacity (C σ) = 0 then σ.val.card else m + capacity (C σ)
  let s (σ) := if capacity (C σ) = 0 then sign (fiber (A σ)) else sign (mark (C σ))
  have ha (g : Z p) (σ) : A (g • σ) = A σ ∘ (Equiv.mulLeft g⁻¹) := by
    funext i
    change (slice (σ.val.map ⟨(g • ·), MulAction.injective g⟩) i).map e = _
    rw [slice_map_smul]
    rfl
  have hc' (g : Z p) (σ) : C (g • σ) = C σ ∘ (Equiv.mulLeft g⁻¹) := by
    funext i
    simp only [C, ha, Function.comp_apply]
  have hr (g : Z p) (σ) : r (g • σ) = r σ := by
    have hcard : (g • σ).val.card = σ.val.card := card_map _
    simp only [r, hc', capacity_comp, hcard]
  have hs (g : Z p) (σ) : s (g • σ) = g * s σ := by
    simp only [s, hc', capacity_comp, ha, fiber_comp, mark_comp]
    split
    · exact sign_map g _ (fiber_ne _) (fiber_lt (hA σ))
    · exact sign_map g _ (mark_ne _) (mark_lt (hC σ ‹_›))
  have hcmp (σ τ) (hst : σ ≤ τ) (he : r σ = r τ) : s σ = s τ := by
    have hsub : σ.val ⊆ τ.val := hst
    by_cases hσ : capacity (C σ) = 0 <;> by_cases hτ : capacity (C τ) = 0
    · simp only [r, hσ, hτ, ↓reduceIte] at he
      exact congrArg s (Subtype.ext (eq_of_subset_of_card_le hsub he.ge))
    · have := small σ hσ
      simp only [r, hσ, hτ, ↓reduceIte] at he
      omega
    · have := small τ hτ
      simp only [r, hσ, hτ, ↓reduceIte] at he
      omega
    · simp only [r, s, hσ, hτ, ↓reduceIte, Nat.add_right_inj] at he ⊢
      refine congrArg sign (mark_eq ?_ he)
      intro i a ha
      obtain ⟨E, hE, hEA, rfl⟩ := mem_colors.mp ha
      exact mem_colors.mpr ⟨E, hE, hEA.trans (map_subset_map.mpr (slice_mono hsub i)), rfl⟩
  have hpos (σ) : 0 < r σ := by
    have := card_pos.mpr (hne σ)
    unfold r
    split <;> omega
  obtain ⟨σ, hσ⟩ := high_rank r s hpos hr hs hcmp
  refine ⟨A σ, hd σ, ?_⟩
  change colorabilityDefect p F ≤ capacity (C σ)
  have hdle := colorabilityDefect_le_card p F
  unfold r m at hσ
  split at hσ
  · have := small σ ‹_›
    exact (Nat.not_lt_of_ge (hσ.trans this) (Nat.sub_lt (Nat.succ_pos _) hp)).elim
  · omega

end Coloring

/-- Theorem 1 of Meunier (arXiv:1306.1112). A proper coloring of the Kneser
p-hypergraph on F admits a colorful complete p-partite subhypergraph of order
equal to the p-colorability defect. The sizes of its parts differ by at most
one, and the colors within each part are distinct. -/
theorem colorful_parts {α β : Type*} [Fintype α] {p : ℕ} (hp : p.Prime)
    (F : Set (Finset α)) (hF : ∅ ∉ F) (c : Finset α → β)
    (hc : ∀ u : Fin p → Finset α, (∀ i, u i ∈ F) →
      (∀ i j, i ≠ j → Disjoint (u i) (u j)) → ∃ i j, c (u i) ≠ c (u j)) :
    ∃ R : Fin p → Finset (Finset α),
      (∀ i, ∀ E ∈ R i, E ∈ F) ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
      (∀ i j, i ≠ j → ∀ E ∈ R i, ∀ E' ∈ R j, Disjoint E E') ∧
      (∑ i, (R i).card) = colorabilityDefect p F ∧
      (∀ i j, (R i).card ≤ (R j).card + 1) ∧
      ∀ i, Set.InjOn c (R i) := by
  classical
  by_cases hz : colorabilityDefect p F = 0
  · exact ⟨fun _ => ∅, by simp [hz]⟩
  have hcard : 0 < Fintype.card α := lt_of_lt_of_le (Nat.pos_of_ne_zero hz)
    (colorabilityDefect_le_card p F)
  let n := Fintype.card α - 1
  have hn : Fintype.card α = n + 1 := by unfold n; omega
  have : Fact p.Prime := ⟨hp⟩
  let e := (Fintype.equivFinOfCardEq hn).symm.toEmbedding
  obtain ⟨A, hd, ha⟩ := many_colors F c hc e hn (Nat.pos_of_ne_zero hz)
  obtain ⟨a, hb, hsum, hbal⟩ := balanced_counts _ _ ha
  choose T hT hinj hcount using fun i => rainbow_selection F c (A i) (a i) (hb i)
  let b := (Fintype.equivFinOfCardEq (card_Z p)).symm
  have cross (i j : Fin p) (hij : i ≠ j) (E) (hE : E ∈ T (b i)) (E') (hE' : E' ∈ T (b j)) :
      Disjoint E E' :=
    (hd _ _ (b.injective.ne hij)).mono (hT _ _ hE).2 (hT _ _ hE').2
  refine ⟨fun i => T (b i), fun i E hE => (hT _ E hE).1, ?_, cross, ?_, ?_, fun i => hinj _⟩
  · intro i j hij
    refine disjoint_left.mpr fun E hi hj => ?_
    have he := disjoint_self.mp (cross i j hij E hi E hj)
    exact hF ((show E = ∅ from he) ▸ (hT _ E hi).1)
  · simpa only [hcount] using (Equiv.sum_comp b a).trans hsum
  · intro i j
    rw [hcount, hcount]
    exact hbal _ _
end TopComb.ColorfulParts
