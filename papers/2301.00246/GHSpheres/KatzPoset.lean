module

public import GHSpheres.KatzInclusion
public import TopComb.Nerve.MappingCylinder
public import TopComb.Nerve.OrderComplex

/-!
# A join splitting for the poset in Remark 5.7

Split a poset at a lower set. Suppose that for each point of the upper part,
the lower points below it include into the whole lower part by a homotopy
equivalence. Then the realization of the order complex is homotopy equivalent
to the realization of the join of the two order complexes.

For a chain meeting the upper part with greatest upper element q, the carrier
in the original complex is the union of the lower part and the principal ideal
of q. Their intersection is exactly the subposet occurring in the hypothesis.
-/

@[expose] public section

noncomputable section

namespace GHSpheres.Katz

open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace Split

variable {P : Type*} [PartialOrder P] (H : Set P)

/-- The order complex of a subset on the ambient vertex type. -/
def chains := fullSub (orderComplex P).toPreAbstractSimplicialComplex H

/-- The condition on the lower part under each vertex of the upper part. -/
def Under : Prop :=
  ∀ q ∉ H, InclusionHomotopyEquiv (chains (Set.Iic q ∩ H)) (chains H)

private def mixed : AbstractSimplicialComplex P where
  faces := {s | s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, (a ∈ H ↔ b ∈ H) → a ≤ b ∨ b ≤ a}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t ht hn => ⟨hn, fun a ha b hb => hs.2 a (ht ha) b (ht hb)⟩⟩
  singleton_mem := by
    intro x
    refine ⟨Finset.singleton_nonempty x, ?_⟩
    simp

private theorem le_mixed : orderComplex P ≤ mixed H := by
  intro s hs
  obtain ⟨hn, hc⟩ := mem_orderComplex_iff'.mp hs
  exact ⟨hn, fun a ha b hb _ => hc a ha b hb⟩

private def down (s : Finset P) : Set P := {x | ∃ q ∈ s, q ∉ H ∧ x ≤ q}

private theorem down_eq {s : Finset P} (hs : s ∈ mixed H) (hu : ¬ ↑s ⊆ H) :
    ∃ q ∉ H, down H s = Set.Iic q := by
  classical
  have hn : (s.filter fun a => a ∉ H).Nonempty := by
    by_contra h
    exact hu fun a ha => by
      by_contra ha'
      exact h ⟨a, Finset.mem_filter.mpr ⟨ha, ha'⟩⟩
  obtain ⟨q, hq, hm⟩ := Finset.exists_maximal hn
  obtain ⟨hq, hh⟩ := Finset.mem_filter.mp hq
  refine ⟨q, hh, Set.Subset.antisymm ?_ (fun _ hx => ⟨q, hq, hh, hx⟩)⟩
  rintro x ⟨r, hr, he, hx⟩
  apply hx.trans
  exact (hs.2 r hr q hq (iff_of_false he hh)).elim id
    (hm (Finset.mem_filter.mpr ⟨hr, he⟩))

private theorem pure {s : Finset P} (hs : s ∈ mixed H) (hl : ↑s ⊆ H) :
    s ∈ chains H := by
  exact mem_fullSub_orderComplex.mpr
    ⟨hs.1, fun x hx y hy => hs.2 x hx y hy (iff_of_true (hl hx) (hl hy)), fun _ h => hl h⟩

open Classical in
private def small (s : Finset P) : PreAbstractSimplicialComplex P :=
  if ↑s ⊆ H then simplex s else chains (down H s) ⊔ chains H

open Classical in
private def large (s : Finset P) : PreAbstractSimplicialComplex P :=
  if ↑s ⊆ H then simplex s
  else fullSub (mixed H).toPreAbstractSimplicialComplex (down H s ∪ H)

omit [PartialOrder P] in
private theorem simplex_le_of_mem {s : Finset P} {K : PreAbstractSimplicialComplex P}
    (hs : s ∈ K) : simplex s ≤ K := by
  intro t ht
  exact (K.isRelLowerSet_faces hs).2 (mem_simplex.mp ht).2 (mem_simplex.mp ht).1

private theorem small_le (s : Finset P) (hs : s ∈ mixed H) :
    small H s ≤ (orderComplex P).toPreAbstractSimplicialComplex := by
  unfold small
  split
  · rename_i h
    exact simplex_le_of_mem (pure H hs h).1
  exact sup_le (fullSub_le ..) (fullSub_le ..)

private theorem large_le (s : Finset P) (hs : s ∈ mixed H) :
    large H s ≤ (mixed H).toPreAbstractSimplicialComplex := by
  unfold large
  split
  · exact simplex_le_of_mem hs
  exact fullSub_le ..

private theorem sub (s : Finset P) (_ : s ∈ mixed H) : small H s ≤ large H s := by
  unfold small large
  split
  · exact le_rfl
  refine sup_le ?_ ?_
  · exact fun _ h => ⟨le_mixed H h.1, h.2.trans Set.subset_union_left⟩
  · exact fun _ h => ⟨le_mixed H h.1, h.2.trans Set.subset_union_right⟩


private theorem down_mono {s t : Finset P} (h : s ⊆ t) : down H s ⊆ down H t := by
  rintro x ⟨q, hq, h', hx⟩
  exact ⟨q, h hq, h', hx⟩

private theorem small_mono (s : Finset P) (hs : s ∈ mixed H) (t : Finset P)
    (_ : t ∈ mixed H) (h : s ⊆ t) : small H s ≤ small H t := by
  unfold small
  by_cases ht : ↑t ⊆ H
  · rw [ite_eq_left ht, ite_eq_left ((Finset.coe_subset.mpr h).trans ht)]
    exact simplex_le_of_mem (mem_simplex.mpr ⟨hs.1, h⟩)
  rw [ite_eq_right ht]
  split
  · rename_i hh
    exact (simplex_le_of_mem (pure H hs hh)).trans le_sup_right
  exact sup_le_sup (fullSub_mono _ (down_mono H h)) le_rfl

private theorem large_mono (s : Finset P) (hs : s ∈ mixed H) (t : Finset P)
    (ht : t ∈ mixed H) (h : s ⊆ t) : large H s ≤ large H t := by
  by_cases hh : ↑s ⊆ H
  · have e : large H s = small H s := by simp [large, small, hh]
    exact e.le.trans ((small_mono H s hs t ht h).trans (sub H t ht))
  have h' : ¬ ↑t ⊆ H := fun he => hh ((Finset.coe_subset.mpr h).trans he)
  rw [large, large, ite_eq_right hh, ite_eq_right h']
  exact fullSub_mono _ (Set.union_subset_union_left _ (down_mono H h))

private theorem contract_small (h : Under H) (s : Finset P) (hs : s ∈ mixed H) :
    ContractibleSpace (Poly (small H s)) := by
  classical
  unfold small
  by_cases hu : ↑s ⊆ H
  · rw [ite_eq_left hu]
    obtain ⟨x, hx⟩ := hs.1
    exact contractibleSpace_poly_top_of_isCone (isCone_simplex hx)
  rw [ite_eq_right hu]
  obtain ⟨q, hq, he⟩ := down_eq H hs hu
  rw [he]
  apply contractible_union
  · exact contractibleSpace_poly_top_of_isCone (isCone_fullSub_orderComplex
      (show q ∈ Set.Iic q from le_rfl) (fun _ hs' => .inl hs'))
  have hcap : chains (Set.Iic q) ⊓ chains H = chains (Set.Iic q ∩ H) := by
    refine SetLike.ext fun t => ?_
    simp only [chains, mem_inf, mem_fullSub, Set.subset_inter_iff]
    tauto
  rw [hcap]
  exact h q hq

private theorem contract_large (s : Finset P) (hs : s ∈ mixed H) :
    ContractibleSpace (Poly (large H s)) := by
  classical
  unfold large
  by_cases hu : ↑s ⊆ H
  · rw [ite_eq_left hu]
    obtain ⟨x, hx⟩ := hs.1
    exact contractibleSpace_poly_top_of_isCone (isCone_simplex hx)
  rw [ite_eq_right hu]
  obtain ⟨q, hq, he⟩ := down_eq H hs hu
  rw [he]
  apply contractibleSpace_poly_top_of_isCone (v := q)
  have hq' : q ∈ Set.Iic q ∪ H := .inl le_rfl
  refine ⟨⟨(mixed H).singleton_mem q, ?_⟩, ?_⟩
  · simp
  intro t ht
  have ltq (a : P) (ha : a ∈ t) (hh : a ∉ H) : a ≤ q :=
    (ht.2 ha).resolve_right hh
  refine ⟨⟨Finset.insert_nonempty .., ?_⟩, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl le_rfl
    · exact Or.inr (ltq b hb (mt hab.mpr hq))
    · exact Or.inl (ltq a ha' (mt hab.mp hq))
    exact ht.1.2 a ha' b hb hab
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hq'
  exact ht.2 ha

private theorem mem_small (hl : IsLowerSet H) (s : Finset P) (hs : s ∈ orderComplex P) :
    s ∈ small H s := by
  unfold small
  split
  · exact mem_simplex.mpr ⟨(mem_orderComplex_iff'.mp hs).1, Finset.Subset.refl _⟩
  rename_i hu
  obtain ⟨q, hq, he⟩ := Set.not_subset.mp hu
  refine Or.inl ⟨hs, ?_⟩
  intro a ha
  rcases (mem_orderComplex_iff'.mp hs).2 a ha q hq with h | h
  · exact ⟨q, hq, he, h⟩
  exact ⟨a, ha, fun hh => he (hl h hh), le_rfl⟩

private theorem mem_large (s : Finset P) (hs : s ∈ mixed H) : s ∈ large H s := by
  unfold large
  split
  · exact mem_simplex.mpr ⟨hs.1, Finset.Subset.refl _⟩
  refine ⟨hs, fun a ha => ?_⟩
  by_cases h : a ∈ H
  · exact Or.inr h
  exact Or.inl ⟨a, ha, h, le_rfl⟩


open Classical in
private theorem compare (a b : H ⊕ (Hᶜ : Set P)) :
    let f := Equiv.sumCompl (· ∈ H)
    (toLex a ≤ toLex b ∨ toLex b ≤ toLex a) ↔
      ((f a ∈ H ↔ f b ∈ H) → f a ≤ f b ∨ f b ≤ f a) := by
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      rw [Sum.Lex.inl_le_inl_iff, Sum.Lex.inl_le_inl_iff]
      exact (imp_iff_right (iff_of_true x.property y.property)).symm
    | inr y =>
      exact iff_of_true (.inl (Sum.Lex.inl_le_inr ..))
        (fun h => False.elim (y.property (h.mp x.property)))
  | inr x =>
    cases b with
    | inl y =>
      exact iff_of_true (.inr (Sum.Lex.inl_le_inr ..))
        (fun h => False.elim (x.property (h.mpr y.property)))
    | inr y =>
      rw [Sum.Lex.inr_le_inr_iff, Sum.Lex.inr_le_inr_iff]
      exact (imp_iff_right (iff_of_false x.property y.property)).symm

private theorem identify :
    Nonempty ((mixed H).Realization ≃ₜ
      ((orderComplex H).join (orderComplex (Hᶜ : Set P))).Realization) := by
  classical
  let e : H ⊕ (Hᶜ : Set P) ≃ P := Equiv.sumCompl (· ∈ H)
  let J := (orderComplex H).join (orderComplex (Hᶜ : Set P))
  have he : J.toPreAbstractSimplicialComplex.map e.toEmbedding =
      (mixed H).toPreAbstractSimplicialComplex := by
    unfold J
    rw [← orderComplex_sumLex]
    refine SetLike.ext fun s => ?_
    rw [mem_map_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨hn, hc⟩ := (mem_orderComplex_iff' (P := H ⊕ₗ (Hᶜ : Set P))).mp ht
      refine ⟨hn.image _, fun x hx y hy => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact (compare H a b).mp (hc a ha b hb)
    · intro hs
      refine ⟨s.image e.symm,
        (mem_orderComplex_iff' (P := H ⊕ₗ (Hᶜ : Set P))).mpr ⟨hs.1.image _, ?_⟩, ?_⟩
      · intro a ha b hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        apply (compare H _ _).mpr
        change (e (e.symm x) ∈ H ↔ e (e.symm y) ∈ H) →
          e (e.symm x) ≤ e (e.symm y) ∨ e (e.symm y) ≤ e (e.symm x)
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact hs.2 x hx y hy
      · rw [Finset.image_image]
        simp
  exact ⟨((realizationHomeomorph J).trans
    ((relabelHomeomorph _ e.toEmbedding).trans
      ((congrHomeomorph he).trans (realizationHomeomorph (mixed H)).symm))).symm⟩

/-- Split a poset at a lower set, up to homotopy, when every upper vertex sees a
homotopy equivalent part of the lower set beneath it. -/
theorem join (hl : IsLowerSet H) (h : Under H) :
    Nonempty ((orderComplex P).Realization ≃ₕ
      ((orderComplex H).join (orderComplex (Hᶜ : Set P))).Realization) := by
  obtain ⟨e, -⟩ := inclusion_of_carriers (le_mixed H) (small H) (large H)
    (small_le H) (large_le H) (sub H) (small_mono H) (large_mono H)
    (contract_small H h) (contract_large H) (mem_small H hl) (mem_large H)
  exact ⟨e.trans (identify H).some.toHomotopyEquiv⟩

end Split

end GHSpheres.Katz
