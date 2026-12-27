module

public import TopComb.BoundedIndependence.Basic
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Rainbow independent sets in disjoint unions of graphs

Let `G` be the disjoint union of two graphs `G₁`, `G₂` with independence numbers `t₁`, `t₂`. Then
`f_G(t₁ + t₂) ≤ max (f_{G₁}(t₁)) (f_{G₂}(t₂) + t₁)`.

* `TopComb.BoundedIndependence.HasRainbowIndepSets.of_embeddings`: the statement for a graph that is
  covered by two induced subgraphs without edges between them;
* `TopComb.BoundedIndependence.rainbowIndepNumber_sum_le`: the statement for `G₁ ⊕g G₂`.

An independent set of `G` with `t₁ + t₂` elements has `t₁` elements in `G₁` and `t₂` elements in
`G₂`. A rainbow independent set `R₁` of `G₁` uses `t₁` members of the family, and the other members
have a rainbow independent set `R₂` in `G₂`. The union of `R₁` and `R₂` is a rainbow set.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Proposition 7.6.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray

namespace TopComb.BoundedIndependence

variable {V V₁ V₂ : Type*} {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- A family with at least `t` members has a rainbow independent set if every family with `t`
members has one. -/
theorem HasRainbowIndepSets.exists_of_le_card {n t : ℕ} (h : HasRainbowIndepSets G n t)
    {ι : Type*} [Fintype ι] (hι : t ≤ Fintype.card ι) (J : ι → Finset V)
    (hJ : ∀ i, G.IsIndepSet (J i : Set V)) (hJn : ∀ i, #(J i) = n) :
    ∃ I, IsRainbow J I ∧ G.IsIndepSet (I : Set V) ∧ #I = n := by
  let e : Fin t → ι := fun i => (Fintype.equivFin ι).symm (Fin.castLE hι i)
  have he : Function.Injective e :=
    (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective hι)
  obtain ⟨I, hI, hI'⟩ := h (J ∘ e) (fun i => hJ _) fun i => hJn _
  exact ⟨I, hI.of_comp he, hI'⟩

/-- The preimage of an independent set under an embedding of graphs is independent. -/
theorem isIndepSet_preimage (e : G₁ ↪g G) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G₁.IsIndepSet (I.preimage e e.injective.injOn : Set V₁) := fun _ ha _ hb hab h =>
  hI (mem_preimage.1 (mem_coe.1 ha)) (mem_preimage.1 (mem_coe.1 hb)) (e.injective.ne hab)
    (e.map_adj_iff.2 h)

/-- **Rainbow independent sets in a union of two graphs without edges between them.** Let `G` be
covered by disjoint induced subgraphs `G₁` and `G₂` without edges between them, whose independent
sets have at most `t₁` and `t₂` elements. If families of `s₁` independent sets of `G₁` with `t₁`
elements and families of `s₂` independent sets of `G₂` with `t₂` elements have rainbow independent
sets of the same size, then families of `T` independent sets of `G` with `t₁ + t₂` elements have
rainbow independent sets of this size for all `T ≥ max s₁ (s₂ + t₁)`. -/
theorem HasRainbowIndepSets.of_embeddings (e₁ : G₁ ↪g G) (e₂ : G₂ ↪g G)
    (hcov : ∀ v, v ∈ Set.range e₁ ∨ v ∈ Set.range e₂) (hdisj : ∀ a b, e₁ a ≠ e₂ b)
    (hadj : ∀ a b, ¬ G.Adj (e₁ a) (e₂ b)) {t₁ t₂ s₁ s₂ T : ℕ}
    (ht₁ : ∀ I : Finset V₁, G₁.IsIndepSet (I : Set V₁) → #I ≤ t₁)
    (ht₂ : ∀ I : Finset V₂, G₂.IsIndepSet (I : Set V₂) → #I ≤ t₂)
    (h₁ : HasRainbowIndepSets G₁ t₁ s₁) (h₂ : HasRainbowIndepSets G₂ t₂ s₂) (hT₁ : s₁ ≤ T)
    (hT₂ : s₂ + t₁ ≤ T) : HasRainbowIndepSets G (t₁ + t₂) T := by
  classical
  intro J hJ hJc
  let A : Fin T → Finset V₁ := fun i => (J i).preimage e₁ e₁.injective.injOn
  let B : Fin T → Finset V₂ := fun i => (J i).preimage e₂ e₂.injective.injOn
  have hA := fun i => isIndepSet_preimage e₁ (hJ i)
  have hB := fun i => isIndepSet_preimage e₂ (hJ i)
  have hdisj' : ∀ (I : Finset V₁) (I' : Finset V₂), Disjoint (I.image e₁) (I'.image e₂) :=
    fun I I' => disjoint_left.2 fun x hx hx' => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      obtain ⟨b, -, hb⟩ := mem_image.1 hx'
      exact hdisj a b hb.symm
  -- the members of the family have `t₁` elements in `G₁` and `t₂` elements in `G₂`
  have hAB : ∀ i, #(A i) = t₁ ∧ #(B i) = t₂ := fun i => by
    have h3 : J i ⊆ (A i).image e₁ ∪ (B i).image e₂ := fun x hx => by
      rcases hcov x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact mem_union_left _ (mem_image_of_mem _ (mem_preimage.2 hx))
      · exact mem_union_right _ (mem_image_of_mem _ (mem_preimage.2 hx))
    have h4 := (card_le_card h3).trans (card_union_le _ _)
    rw [card_image_of_injective _ e₁.injective, card_image_of_injective _ e₂.injective, hJc] at h4
    have h5 := ht₁ _ (hA i)
    have h6 := ht₂ _ (hB i)
    change #(A i) ≤ t₁ at h5
    change #(B i) ≤ t₂ at h6
    omega
  obtain ⟨R₁, ⟨c₁, hc₁, hcA⟩, hR₁, hR₁c⟩ :=
    h₁.exists_of_le_card (by simpa using hT₁) A hA fun i => (hAB i).1
  -- the members that are not used
  let κ := {i // i ∉ univ.image c₁}
  have hκ : s₂ ≤ Fintype.card κ := by
    have h3 : Fintype.card κ = T - t₁ := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, card_image_of_injective _ hc₁,
        card_univ, Fintype.card_coe, hR₁c, Fintype.card_fin]
    omega
  obtain ⟨R₂, ⟨c₂, hc₂, hcB⟩, hR₂, hR₂c⟩ :=
    h₂.exists_of_le_card hκ (fun i => B i) (fun i => hB _) fun i => (hAB i).2
  have hx₁ : ∀ x ∈ R₁.image e₁ ∪ R₂.image e₂, (∃ a ∈ R₁, e₁ a = x) ∨ ∃ b ∈ R₂, e₂ b = x :=
    fun x hx => (mem_union.1 hx).imp mem_image.1 mem_image.1
  refine ⟨R₁.image e₁ ∪ R₂.image e₂, ?_, ?_, ?_⟩
  · -- the assignment of the members of the family
    have h3 : ∀ x : (R₁.image e₁ ∪ R₂.image e₂ : Finset V), ∃ i : Fin T, (x : V) ∈ J i ∧
        ((∃ a : R₁, e₁ a = x ∧ c₁ a = i) ∨ ∃ b : R₂, e₂ b = x ∧ (c₂ b : Fin T) = i) := by
      intro x
      rcases hx₁ x x.2 with ⟨a, ha, hax⟩ | ⟨b, hb, hbx⟩
      · exact ⟨c₁ ⟨a, ha⟩, hax ▸ mem_preimage.1 (hcA ⟨a, ha⟩), .inl ⟨⟨a, ha⟩, hax, rfl⟩⟩
      · exact ⟨c₂ ⟨b, hb⟩, hbx ▸ mem_preimage.1 (hcB ⟨b, hb⟩), .inr ⟨⟨b, hb⟩, hbx, rfl⟩⟩
    choose c hc hc' using h3
    refine ⟨c, fun x y hxy => Subtype.ext ?_, hc⟩
    rcases hc' x with ⟨a, hax, ha⟩ | ⟨a, hax, ha⟩ <;> rcases hc' y with ⟨b, hby, hb⟩ | ⟨b, hby, hb⟩
    · rw [← hax, ← hby, hc₁ (ha.trans (hxy.trans hb.symm))]
    · exact absurd (mem_image.2 ⟨a, mem_univ _, ha.trans (hxy.trans hb.symm)⟩) (c₂ b).2
    · exact absurd (mem_image.2 ⟨b, mem_univ _, hb.trans (hxy.symm.trans ha.symm)⟩) (c₂ a).2
    · rw [← hax, ← hby, hc₂ (Subtype.ext (ha.trans (hxy.trans hb.symm)))]
  · intro x hx y hy hxy h
    rcases hx₁ x hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases hx₁ y hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hR₁ ha hb (fun h => hxy (congrArg e₁ h)) (e₁.map_adj_iff.1 h)
    · exact hadj a b h
    · exact hadj b a h.symm
    · exact hR₂ ha hb (fun h => hxy (congrArg e₂ h)) (e₂.map_adj_iff.1 h)
  · rw [card_union_of_disjoint (hdisj' _ _), card_image_of_injective _ e₁.injective,
      card_image_of_injective _ e₂.injective, hR₁c, hR₂c]

/-- **Rainbow independent sets in disjoint unions** (Proposition 7.6 of arXiv:1912.12605): for the
disjoint union of two finite graphs `G₁`, `G₂` with independence numbers `t₁`, `t₂`,
`f(t₁ + t₂) ≤ max (f_{G₁}(t₁)) (f_{G₂}(t₂) + t₁)`. -/
theorem rainbowIndepNumber_sum_le [Finite V₁] [Finite V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) :
    rainbowIndepNumber (G₁ ⊕g G₂) (G₁.indepNum + G₂.indepNum) ≤
      max (rainbowIndepNumber G₁ G₁.indepNum)
        (rainbowIndepNumber G₂ G₂.indepNum + (G₁.indepNum : ℕ∞)) := by
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  by_cases h1 : rainbowIndepNumber G₁ G₁.indepNum = ⊤
  · simp [h1]
  by_cases h2 : rainbowIndepNumber G₂ G₂.indepNum = ⊤
  · simp [h2]
  obtain ⟨s₁, hs₁⟩ := ENat.ne_top_iff_exists.1 h1
  obtain ⟨s₂, hs₂⟩ := ENat.ne_top_iff_exists.1 h2
  rw [← hs₁, ← hs₂]
  have h3 : HasRainbowIndepSets (G₁ ⊕g G₂) (G₁.indepNum + G₂.indepNum)
      (max s₁ (s₂ + G₁.indepNum)) :=
    .of_embeddings SimpleGraph.Embedding.sumInl SimpleGraph.Embedding.sumInr
      (fun v => by cases v <;> simp) (fun a b => by simp) (fun a b => by simp)
      (fun I hI => hI.card_le_indepNum) (fun I hI => hI.card_le_indepNum)
      (rainbowIndepNumber_le_iff.1 hs₁.ge) (rainbowIndepNumber_le_iff.1 hs₂.ge)
      (le_max_left _ _) (le_max_right _ _)
  exact_mod_cast rainbowIndepNumber_le_iff.2 h3

end TopComb.BoundedIndependence
