module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

@[expose] public section

/-!
# The staircase square of a complex: dimension, marginals and the swap

For an abstract simplicial complex `K` with linearly ordered vertices, the ordered product
`K × K` (TauCeti's staircase triangulation) realizes `|K| × |K|`
(`AbstractSimplicialComplex.orderedProdRealizationHomeomorph`). This file records what the
antipodal coincidence theorem needs about it.

* `card_add_one_le_of_mem_orderedProd`: a staircase face `σ` has at most
  `#(fst σ) + #(snd σ) - 1` vertices.
* `support_mapDomain_of_nonneg`: for nonnegative coordinates, the support of a marginal is the
  image of the support; so the support of the staircase point over `(a, b)` projects onto the
  supports of `a` and of `b` (`image_fst_support_symm`, `image_snd_support_symm`).
* `swapMap`: the simplicial involution `(i, j) ↦ (j, i)` of `K × K`; under the homeomorphism it
  is the exchange of the two factors (`prodHomeo_swapMap`, `prodHomeo_symm_swap`).
-/

noncomputable section

open Set Finset AbstractSimplicialComplex

namespace TopComb.AntipodalCoincidence

/-- A face of a staircase product has at most `#(fst σ) + #(snd σ) - 1` vertices: the sum of the
ranks of the two coordinates strictly increases along the chain. -/
theorem card_add_one_le_of_mem_orderedProd {α β : Type*} [LinearOrder α] [LinearOrder β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {σ : Finset (α × β)}
    (hσ : σ ∈ K.orderedProd L) :
    σ.card + 1 ≤ (σ.image Prod.fst).card + (σ.image Prod.snd).card := by
  classical
  have hchain := isChain_of_mem_orderedProd hσ
  set A := σ.image Prod.fst
  set B := σ.image Prod.snd
  have hne : σ.Nonempty := (K.orderedProd L).isRelLowerSet_faces.prop_of_mem hσ
  let r : α × β → ℕ := fun p => (A.filter (· < p.1)).card + (B.filter (· < p.2)).card
  have hA : ∀ p ∈ σ, (A.filter (· < p.1)).card + 1 ≤ A.card := by
    intro p hp
    have hpA : p.1 ∈ A := mem_image_of_mem _ hp
    have : A.filter (· < p.1) ⊂ A :=
      (filter_ssubset).2 ⟨p.1, hpA, lt_irrefl _⟩
    exact card_lt_card this
  have hB : ∀ p ∈ σ, (B.filter (· < p.2)).card + 1 ≤ B.card := by
    intro p hp
    have hpB : p.2 ∈ B := mem_image_of_mem _ hp
    have : B.filter (· < p.2) ⊂ B :=
      (filter_ssubset).2 ⟨p.2, hpB, lt_irrefl _⟩
    exact card_lt_card this
  have hmono : ∀ p ∈ σ, ∀ q ∈ σ, p < q → r p < r q := by
    intro p hp q hq hpq
    have hle : p.1 ≤ q.1 ∧ p.2 ≤ q.2 := ⟨hpq.le.1, hpq.le.2⟩
    have h1 : (A.filter (· < p.1)).card ≤ (A.filter (· < q.1)).card :=
      card_le_card (monotone_filter_right _ fun a _ h => lt_of_lt_of_le h hle.1)
    have h2 : (B.filter (· < p.2)).card ≤ (B.filter (· < q.2)).card :=
      card_le_card (monotone_filter_right _ fun a _ h => lt_of_lt_of_le h hle.2)
    rcases lt_or_eq_of_le hle.1 with h | h
    · have h1' : (A.filter (· < p.1)).card < (A.filter (· < q.1)).card := by
        refine card_lt_card ((Finset.ssubset_iff_of_subset
          (monotone_filter_right _ fun a _ ha => lt_trans ha h)).2 ⟨p.1, ?_, ?_⟩)
        · exact mem_filter.2 ⟨mem_image_of_mem _ hp, h⟩
        · simp
      simp only [r]
      omega
    · have h2' : p.2 < q.2 := by
        refine lt_of_le_of_ne hle.2 fun h' => ?_
        exact hpq.ne (Prod.ext h h')
      have h2'' : (B.filter (· < p.2)).card < (B.filter (· < q.2)).card := by
        refine card_lt_card ((Finset.ssubset_iff_of_subset
          (monotone_filter_right _ fun a _ ha => lt_trans ha h2')).2 ⟨p.2, ?_, ?_⟩)
        · exact mem_filter.2 ⟨mem_image_of_mem _ hp, h2'⟩
        · simp
      simp only [r]
      omega
  have hinj : Set.InjOn r σ := by
    intro p hp q hq hpq
    by_contra hne
    rcases hchain.total (mem_coe.2 hp) (mem_coe.2 hq) with h | h
    · exact (hmono p hp q hq (lt_of_le_of_ne h hne)).ne hpq
    · exact (hmono q hq p hp (lt_of_le_of_ne h (Ne.symm hne))).ne hpq.symm
  have hrange : ∀ p ∈ σ, r p ∈ range (A.card + B.card - 1) := by
    intro p hp
    have := hA p hp
    have := hB p hp
    rw [Finset.mem_range]
    simp only [r]
    omega
  have := card_le_card_of_injOn r hrange hinj
  rw [card_range] at this
  have hA0 := hA _ hne.choose_spec
  omega

/-- For nonnegative coordinates the support of `mapDomain g z` is the image of the support. -/
theorem support_mapDomain_of_nonneg {α β : Type*} [DecidableEq β] (g : α → β) (z : α →₀ ℝ)
    (hz : ∀ a, 0 ≤ z a) : (Finsupp.mapDomain g z).support = z.support.image g := by
  classical
  refine Subset.antisymm Finsupp.mapDomain_support fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
  rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_eq_sum]
  have hpos : 0 < z a := lt_of_le_of_ne (hz a) (Ne.symm (Finsupp.mem_support_iff.1 ha))
  refine ne_of_gt (lt_of_lt_of_le hpos ?_)
  exact single_le_sum (f := fun i => z i) (fun i _ => hz i) (mem_filter.2 ⟨ha, rfl⟩)

variable {ι : Type} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- The square `K × K` has finitely many faces when `K` has finitely many vertices. -/
theorem finite_faces_orderedProd_self [Fintype ι] : (K.orderedProd K).faces.Finite :=
  Set.toFinite _

/-- The staircase realization homeomorphism `|K × K| ≃ |K| × |K|` for finite `K`. -/
abbrev prodHomeo [Fintype ι] : (K.orderedProd K).Realization ≃ₜ K.Realization × K.Realization :=
  K.orderedProdRealizationHomeomorph K (finite_faces_orderedProd_self K)

variable {K}

theorem image_fst_support [Fintype ι] (z : (K.orderedProd K).Realization) :
    z.1.support.image Prod.fst = ((prodHomeo K z).1.1).support := by
  classical
  rw [orderedProdRealizationHomeomorph_apply, orderedProdRealizationMap_fst_val,
    support_mapDomain_of_nonneg _ _ (Realization.nonneg _ z)]

theorem image_snd_support [Fintype ι] (z : (K.orderedProd K).Realization) :
    z.1.support.image Prod.snd = ((prodHomeo K z).2.1).support := by
  classical
  rw [orderedProdRealizationHomeomorph_apply, orderedProdRealizationMap_snd_val,
    support_mapDomain_of_nonneg _ _ (Realization.nonneg _ z)]

/-- The supports of the staircase point over `(a, b)` project onto the supports of `a` and `b`. -/
theorem image_fst_support_symm [Fintype ι] (p : K.Realization × K.Realization) :
    ((prodHomeo K).symm p).1.support.image Prod.fst = p.1.1.support := by
  rw [image_fst_support, Homeomorph.apply_symm_apply]

theorem image_snd_support_symm [Fintype ι] (p : K.Realization × K.Realization) :
    ((prodHomeo K).symm p).1.support.image Prod.snd = p.2.1.support := by
  rw [image_snd_support, Homeomorph.apply_symm_apply]

variable (K)

/-- The swap `(i, j) ↦ (j, i)` is a simplicial map of `K × K`. -/
def swapSimplicial :
    PreAbstractSimplicialComplex.SimplicialMap (K.orderedProd K).toPreAbstractSimplicialComplex
      (K.orderedProd K).toPreAbstractSimplicialComplex where
  toFun := Prod.swap
  map_face' σ hσ := by
    classical
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderedProd_iff] at hσ ⊢
    obtain ⟨h1, h2, h3⟩ := hσ
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.image_image]; exact h2
    · rw [Finset.image_image]; exact h1
    · rw [coe_image]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      rcases h3.total hp hq with h | h
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨h.2, h.1⟩

/-- The involution of `|K × K|` induced by the swap of coordinates. -/
def swapMap : C((K.orderedProd K).Realization, (K.orderedProd K).Realization) :=
  (swapSimplicial K).realizationMap

variable {K}

theorem swapMap_val (z : (K.orderedProd K).Realization) :
    (swapMap K z).1 = Finsupp.mapDomain Prod.swap z.1 :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ z

theorem swapMap_apply_val (z : (K.orderedProd K).Realization) (p : ι × ι) :
    (swapMap K z).1 p = z.1 p.swap := by
  have h := Finsupp.mapDomain_apply_of_injective Prod.swap_injective z.1 p.swap
  rw [Prod.swap_swap] at h
  rw [swapMap_val, h]

theorem support_swapMap (z : (K.orderedProd K).Realization) :
    (swapMap K z).1.support = z.1.support.image Prod.swap := by
  classical
  rw [swapMap_val, Finsupp.mapDomain_support_of_injective Prod.swap_injective]

/-- Under the staircase homeomorphism the swap exchanges the two factors. -/
theorem prodHomeo_swapMap [Fintype ι] (z : (K.orderedProd K).Realization) :
    prodHomeo K (swapMap K z) = (prodHomeo K z).swap := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [orderedProdRealizationHomeomorph_apply, orderedProdRealizationMap_fst_val,
      Prod.fst_swap, orderedProdRealizationMap_snd_val, swapMap_val]
    rw [← Finsupp.mapDomain_comp]
    rfl
  · simp only [orderedProdRealizationHomeomorph_apply, orderedProdRealizationMap_snd_val,
      Prod.snd_swap, orderedProdRealizationMap_fst_val, swapMap_val]
    rw [← Finsupp.mapDomain_comp]
    rfl

theorem prodHomeo_symm_swap [Fintype ι] (p : K.Realization × K.Realization) :
    (prodHomeo K).symm p.swap = swapMap K ((prodHomeo K).symm p) := by
  apply (prodHomeo K).injective
  rw [prodHomeo_swapMap, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

end TopComb.AntipodalCoincidence
