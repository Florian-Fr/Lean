module

public import TopComb.Evasive.MonotoneMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.BingsHouse
import Mathlib.Data.Finset.Grade

/-!
# Barycentric subdivisions, collapses and NE-reductions

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.3.1, pp. 238–239 (the house with two
rooms). That the barycentric subdivision of a collapsible complex is nonevasive is a result of
V. Welker, *Constructions preserving evasiveness and collapsibility*, Discrete Math. 207 (1999),
243–255.

The barycentric subdivision of a complex `K` is the order complex of its poset of faces.

* `TopComb.neReducesTo_barycentricSubdivision`: if `K` collapses to `L`, the barycentric subdivision
  of `K` NE-reduces to that of `L`. If `(σ, τ)` is a free pair, first the vertex `σ` of the
  subdivision is removed, whose link is a cone with apex `τ`, and then the vertex `τ`: the map
  `ρ ↦ ρ ∪ (τ ∖ σ)` shows that its link is nonevasive.
* `TopComb.isNonevasive_barycentricSubdivision`: the barycentric subdivision of a collapsible
  complex is nonevasive.
* `TopComb.not_isFreePair_barycentricSubdivision`: if `K` has no free pair, neither has its
  barycentric subdivision.
* `TopComb.exists_neReducesTo_bingsHouse`: the barycentric subdivision of the house with two rooms
  is evasive, but there is a nonevasive complex that NE-reduces to it.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open TauCeti.PreAbstractSimplicialComplex TopComb TopComb.Nerve

namespace TopComb

variable {ι : Type*}

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-! ### Collapses become NE-reductions -/

/-- The set of proper nonempty subsets of `σ ∪ {a}` different from `σ` has a nonevasive order
complex, if `σ` is nonempty and `a ∉ σ`. -/
theorem isNonevasive_fullSub_facets_erase [DecidableEq ι] {σ : Finset ι} {a : ι}
    (hσ : σ.Nonempty) (ha : a ∉ σ) :
    IsNonevasive (Δ[{ρ : Finset ι | ρ.Nonempty ∧ ρ ⊂ insert a σ ∧ ρ ≠ σ}]) := by
  have hfin : {ρ : Finset ι | ρ.Nonempty ∧ ρ ⊂ insert a σ ∧ ρ ≠ σ}.Finite :=
    ((insert a σ).powerset.finite_toSet).subset fun ρ hρ =>
      Finset.mem_coe.2 (Finset.mem_powerset.2 hρ.2.1.subset)
  refine Nerve.isNonevasive_fullSub_of_increasing hfin (ψ := fun ρ => insert a ρ)
    (fun _ _ _ _ h => Finset.insert_subset_insert a h) ?_ (fun ρ _ => Finset.subset_insert a ρ)
    (c := {a}) ⟨Finset.singleton_nonempty a, ?_, ?_⟩
    fun ρ _ => Finset.singleton_subset_iff.2 (Finset.mem_insert_self a ρ)
  · rintro ρ ⟨-, hlt, hne⟩
    refine ⟨Finset.insert_nonempty _ _, ⟨Finset.insert_subset (Finset.mem_insert_self _ _)
      hlt.subset, fun h => ?_⟩, fun e => ha (e ▸ Finset.mem_insert_self a ρ)⟩
    have hsub : σ ⊆ ρ := fun x hx => by
      refine (Finset.mem_insert.1 (h (Finset.mem_insert_of_mem hx))).resolve_left fun e => ?_
      exact ha (e ▸ hx)
    by_cases haρ : a ∈ ρ
    · exact hlt.2 (Finset.insert_subset haρ hsub)
    · exact hne (Finset.Subset.antisymm (fun x hx => (Finset.mem_insert.1
        (hlt.subset hx)).resolve_left fun e => haρ (e ▸ hx)) hsub)
  · refine ⟨Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _), fun h => ?_⟩
    obtain ⟨x, hx⟩ := hσ
    exact ha (Finset.mem_singleton.1 (h (Finset.mem_insert_of_mem hx)) ▸ hx)
  · exact fun e => ha (e ▸ Finset.mem_singleton_self a)

/-- **Collapses become NE-reductions after barycentric subdivision**, for the order complexes of the
sets of faces in the poset of all finite sets. -/
theorem neReducesTo_fullSub_faces {K L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L) :
    NEReducesTo (Δ[{σ : Finset ι | σ ∈ K}]) (Δ[{σ : Finset ι | σ ∈ L}]) := by
  classical
  induction h using CollapsesTo.trans_induction_on with
  | refl => exact .refl _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @single M N hMN =>
    obtain ⟨σ, τ, hfree, hcov, hN⟩ := hMN.exists_pair
    obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 hcov
    have hσ : σ.Nonempty := (M.isRelLowerSet_faces hfree.lower_mem).1
    have hτM : ∀ ρ : Finset ι, ρ.Nonempty → ρ ⊆ insert a σ → ρ ∈ M := fun ρ hρ hsub =>
      (M.isRelLowerSet_faces hfree.upper_mem).2 hsub hρ
    have hup : ∀ ρ ∈ M, insert a σ ⊆ ρ → ρ = insert a σ := fun ρ hρ hsub =>
      (hfree.eq_lower_or_eq_upper hρ ((Finset.subset_insert _ _).trans hsub)).resolve_left
        fun e => ha (hsub.trans e.subset (Finset.mem_insert_self _ _))
    -- the vertex `σ` of the subdivision
    have h₁ : NEReducesTo (Δ[{ρ : Finset ι | ρ ∈ M}]) (Δ[{ρ : Finset ι | ρ ∈ M} \ {σ}]) := by
      refine Nerve.neReducesTo_fullSub_diff_singleton hfree.lower_mem ?_
      have hsub : ∀ ρ ∈ {ρ : Finset ι | ρ ∈ {ρ : Finset ι | ρ ∈ M} ∧ (ρ < σ ∨ σ < ρ)},
          ρ ⊆ insert a σ := by
        rintro ρ ⟨hρ, hlt | hlt⟩
        · exact hlt.subset.trans (Finset.subset_insert _ _)
        · exact ((hfree.eq_lower_or_eq_upper hρ hlt.subset).resolve_left hlt.ne').subset
      exact Nerve.isNonevasive_fullSub_of_comparable
        (((insert a σ).powerset.finite_toSet).subset fun ρ hρ =>
          Finset.mem_coe.2 (Finset.mem_powerset.2 (hsub ρ hρ)))
        (c := insert a σ) ⟨hfree.upper_mem, Or.inr hcov.lt⟩ fun ρ hρ => Or.inl (hsub ρ hρ)
    -- the vertex `σ ∪ {a}` of the subdivision
    refine h₁.trans ?_
    have h₂ : NEReducesTo (Δ[{ρ : Finset ι | ρ ∈ M} \ {σ}])
        (Δ[({ρ : Finset ι | ρ ∈ M} \ {σ}) \ {insert a σ}]) := by
      refine Nerve.neReducesTo_fullSub_diff_singleton ⟨hfree.upper_mem, hcov.lt.ne'⟩ ?_
      convert isNonevasive_fullSub_facets_erase hσ ha using 2
      ext ρ
      constructor
      · rintro ⟨⟨hρ, hne⟩, hlt | hlt⟩
        · exact ⟨(M.isRelLowerSet_faces hρ).1, hlt, hne⟩
        · exact absurd (hup ρ hρ hlt.subset) hlt.ne'
      · rintro ⟨hρ, hlt, hne⟩
        exact ⟨⟨hτM ρ hρ hlt.subset, hne⟩, Or.inl hlt⟩
    convert h₂ using 2
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, hN, and_assoc]

/-- The barycentric subdivision of a subcomplex, as a subcomplex of the order complex of the poset
of all finite sets. -/
theorem map_subdivisionSubcomplex_eq_fullSub [DecidableEq (Finset ι)]
    {K L : PreAbstractSimplicialComplex ι} (h : L ≤ K) :
    (subdivisionSubcomplex K L).map (Subtype.val : Face K → Finset ι) =
      Δ[{σ : Finset ι | σ ∈ L}] := by
  classical
  refine SetLike.ext fun ρ => ?_
  rw [mem_map_iff, Nerve.mem_fullSub_orderComplex]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨⟨hne, hch⟩, hL⟩ := (mem_subdivisionSubcomplex_iff.trans
      (and_congr_left' mem_barycentricSubdivision_iff')).1 hτ
    refine ⟨hne.image _, fun x hx y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      exact hch x hx' y hy'
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      exact hL x hx'
  · rintro ⟨hne, hch, hL⟩
    have himage : (ρ.subtype (· ∈ K)).image Subtype.val = ρ := by
      ext x
      rw [Finset.mem_image]
      exact ⟨fun ⟨y, hy, e⟩ => e ▸ Finset.mem_subtype.1 hy, fun hx =>
        ⟨⟨x, h (hL x hx)⟩, Finset.mem_subtype.2 hx, rfl⟩⟩
    refine ⟨ρ.subtype (· ∈ K), mem_subdivisionSubcomplex_iff.2
      ⟨mem_barycentricSubdivision_iff'.2 ⟨?_, fun x hx y hy => ?_⟩, fun x hx => ?_⟩, himage⟩
    · rw [← Finset.image_nonempty (f := Subtype.val), himage]
      exact hne
    · exact hch x.1 (Finset.mem_subtype.1 hx) y.1 (Finset.mem_subtype.1 hy)
    · exact hL _ (Finset.mem_subtype.1 hx)

/-- **Collapses become NE-reductions after barycentric subdivision.** If `K` collapses to `L`, then
the barycentric subdivision of `K` NE-reduces to that of `L`. -/
theorem neReducesTo_barycentricSubdivision {K L : PreAbstractSimplicialComplex ι}
    (h : CollapsesTo K L) :
    NEReducesTo (barycentricSubdivision K).toPreAbstractSimplicialComplex
      (subdivisionSubcomplex K L) := by
  classical
  rw [← subdivisionSubcomplex_self, ← NEReducesTo.map_iff_of_injective Subtype.val_injective,
    map_subdivisionSubcomplex_eq_fullSub le_rfl, map_subdivisionSubcomplex_eq_fullSub h.le]
  exact neReducesTo_fullSub_faces h

/-- **The barycentric subdivision of a collapsible complex is nonevasive** (V. Welker). -/
theorem isNonevasive_barycentricSubdivision {K : PreAbstractSimplicialComplex ι}
    (h : Collapsible K) :
    IsNonevasive (barycentricSubdivision K).toPreAbstractSimplicialComplex := by
  obtain ⟨v, hv⟩ := collapsible_iff.1 h
  refine (neReducesTo_barycentricSubdivision hv).isNonevasive ?_
  rw [subdivisionSubcomplex_point (point_le_iff.1 hv.le)]
  exact .point _

/-! ### Free pairs of the barycentric subdivision -/

/-- **If a complex has no free pair, neither has its barycentric subdivision.** -/
theorem not_isFreePair_barycentricSubdivision {K : PreAbstractSimplicialComplex ι}
    (h : ∀ σ τ, ¬ IsFreePair K σ τ) (ρ τ : Finset (Face K)) :
    ¬ IsFreePair (barycentricSubdivision K).toPreAbstractSimplicialComplex ρ τ := by
  classical
  intro hfree
  obtain ⟨x, hx, rfl⟩ := Finset.covBy_iff_exists_insert.1 hfree.covBy
  obtain ⟨hρne, hρ⟩ := mem_barycentricSubdivision_iff'.1 hfree.lower_mem
  have hxρ : ∀ y ∈ ρ, x ≤ y ∨ y ≤ x := fun y hy =>
    (mem_barycentricSubdivision_iff'.1 hfree.upper_mem).2 x (Finset.mem_insert_self _ _) y
      (Finset.mem_insert_of_mem hy)
  -- a face comparable to all elements of `ρ` is `x` or an element of `ρ`
  have key : ∀ y : Face K, (∀ z ∈ ρ, y ≤ z ∨ z ≤ y) → y ∈ ρ ∨ y = x := by
    intro y hy
    have hmem : insert y ρ ∈ (barycentricSubdivision K).toPreAbstractSimplicialComplex := by
      refine mem_barycentricSubdivision_iff'.2 ⟨Finset.insert_nonempty _ _, fun z hz w hw => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz' <;> rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact Or.inl le_rfl
      · exact hy w hw'
      · exact (hy z hz').symm
      · exact hρ z hz' w hw'
    rcases hfree.eq_lower_or_eq_upper hmem (Finset.subset_insert _ _) with e | e
    · exact Or.inl (e ▸ Finset.mem_insert_self y ρ)
    · exact (Finset.mem_insert.1 (e ▸ Finset.mem_insert_self y ρ : y ∈ insert x ρ)).symm
  by_cases htop : ∀ y ∈ ρ, y ≤ x
  · -- `x` is the largest element: use another face that contains the largest element of `ρ`
    obtain ⟨g, hg, hmax⟩ := ρ.exists_maximal hρne
    have hgmax : ∀ y ∈ ρ, y ≤ g := fun y hy => (hρ y hy g hg).elim id fun h => hmax hy h
    have hgx : g < x := lt_of_le_of_ne (htop g hg) fun e => hx (e ▸ hg)
    refine h g.1 x.1 ⟨g.2, x.2, hgx, fun ω hω hsub => ?_⟩
    rcases key ⟨ω, hω⟩ (fun z hz => Or.inr ((hgmax z hz).trans hsub)) with hωρ | e
    · exact Or.inl (Finset.Subset.antisymm (hgmax _ hωρ) hsub)
    · exact Or.inr (congrArg Subtype.val e)
  · -- `b` is the smallest element of `ρ` above `x`
    push Not at htop
    obtain ⟨b₀, hb₀, hb₀x⟩ := htop
    obtain ⟨b, hb, hbmin⟩ := (ρ.filter fun y => ¬ y ≤ x).exists_minimal
      ⟨b₀, Finset.mem_filter.2 ⟨hb₀, hb₀x⟩⟩
    rw [Finset.mem_filter] at hb
    have hxb : x ≤ b := (hxρ b hb.1).resolve_right hb.2
    have hbmin' : ∀ y ∈ ρ, ¬ y ≤ x → b ≤ y := fun y hy hyx =>
      (hρ b hb.1 y hy).elim id fun h => hbmin (Finset.mem_filter.2 ⟨hy, hyx⟩) h
    -- `a` is the union of the elements of `ρ` below `x`; it is the largest one or empty
    obtain ⟨a, hax, hale, haρ⟩ : ∃ a : Finset ι,
        a ⊂ x.1 ∧ (∀ y ∈ ρ, y ≤ x → y.1 ⊆ a) ∧ a ⊆ b.1 := by
      by_cases hlow : (ρ.filter fun y => y ≤ x).Nonempty
      · obtain ⟨a, ha, hamax⟩ := (ρ.filter fun y => y ≤ x).exists_maximal hlow
        rw [Finset.mem_filter] at ha
        refine ⟨a.1, lt_of_le_of_ne (b := x) ha.2 fun e => hx (e ▸ ha.1), fun y hy hyx => ?_,
          Finset.Subset.trans ha.2 hxb⟩
        exact (hρ y hy a ha.1).elim id fun h => hamax (Finset.mem_filter.2 ⟨hy, hyx⟩) h
      · refine ⟨∅, Finset.empty_ssubset.2 (K.isRelLowerSet_faces x.2).1, fun y hy hyx => ?_,
          Finset.empty_subset _⟩
        exact (hlow ⟨y, Finset.mem_filter.2 ⟨hy, hyx⟩⟩).elim
    obtain ⟨c, hcb, hcx⟩ := Finset.not_subset.1 hb.2
    have hsub : a ∪ (b.1 \ x.1) ⊆ b.1 := Finset.union_subset haρ Finset.sdiff_subset
    have hcy : c ∈ a ∪ (b.1 \ x.1) := Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hcb, hcx⟩)
    have hyK : a ∪ (b.1 \ x.1) ∈ K := (K.isRelLowerSet_faces b.2).2 hsub ⟨c, hcy⟩
    have hyx : ¬ (⟨_, hyK⟩ : Face K) ≤ x := fun h => hcx (h hcy)
    have hcomp : ∀ z ∈ ρ, (⟨_, hyK⟩ : Face K) ≤ z ∨ z ≤ ⟨_, hyK⟩ := fun z hz => by
      by_cases hzx : z ≤ x
      · exact Or.inr ((hale z hz hzx).trans Finset.subset_union_left)
      · exact Or.inl (Finset.Subset.trans hsub (hbmin' z hz hzx))
    rcases key ⟨_, hyK⟩ hcomp with hyρ | e
    · -- the new face is not an element of `ρ`, since it does not contain `x`
      obtain ⟨d, hdx, hda⟩ := Finset.not_subset.1 hax.2
      rcases Finset.mem_union.1 ((hxρ _ hyρ).resolve_right hyx hdx) with hd | hd
      · exact hda hd
      · exact (Finset.mem_sdiff.1 hd).2 hdx
    · exact hyx e.le

/-- If a complex without free pairs has a face with more than one element, then its barycentric
subdivision is not collapsible. -/
theorem not_collapsible_barycentricSubdivision {K : PreAbstractSimplicialComplex ι}
    (h : ∀ σ τ, ¬ IsFreePair K σ τ) {σ : Finset ι} (hσ : σ ∈ K) (hcard : 1 < σ.card) :
    ¬ Collapsible (barycentricSubdivision K).toPreAbstractSimplicialComplex := by
  classical
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  have hvK : ({v} : Finset ι) ∈ K := (K.isRelLowerSet_faces hσ).2
    (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hne : (⟨{v}, hvK⟩ : Face K) ≠ ⟨σ, hσ⟩ := fun e => by
    have : ({v} : Finset ι) = σ := congrArg Subtype.val e
    simp [← this] at hcard
  refine not_collapsible_of_forall_not_isFreePair (not_isFreePair_barycentricSubdivision h)
    (σ := {⟨{v}, hvK⟩, ⟨σ, hσ⟩}) (mem_barycentricSubdivision_iff'.2
      ⟨Finset.insert_nonempty _ _, ?_⟩) (by rw [Finset.card_pair hne]; exact one_lt_two)
  have hle : (⟨{v}, hvK⟩ : Face K) ≤ ⟨σ, hσ⟩ := Finset.singleton_subset_iff.2 hv
  intro x hx y hy
  rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
  · exact Or.inl le_rfl
  · exact Or.inl (Finset.mem_singleton.1 hy ▸ hle)
  · exact Or.inr (Finset.mem_singleton.1 hx ▸ hle)
  · exact Or.inl (Finset.mem_singleton.1 hx ▸ Finset.mem_singleton.1 hy ▸ le_rfl)

/-! ### The house with two rooms -/

/-- **The house with two rooms.** There is a complex `K` that contains the triangulated house with
two rooms such that the barycentric subdivision of `K` is nonevasive and NE-reduces to that of the
house. -/
theorem exists_neReducesTo_bingsHouse :
    ∃ K : PreAbstractSimplicialComplex (Fin 11),
      TauCeti.bingsHouse.toPreAbstractSimplicialComplex ≤ K ∧
      IsNonevasive (barycentricSubdivision K).toPreAbstractSimplicialComplex ∧
      NEReducesTo (barycentricSubdivision K).toPreAbstractSimplicialComplex
        (subdivisionSubcomplex K TauCeti.bingsHouse.toPreAbstractSimplicialComplex) :=
  let ⟨K, hK, h⟩ := TauCeti.exists_collapsible_collapsesTo_bingsHouse
  ⟨K, h.le, isNonevasive_barycentricSubdivision hK, neReducesTo_barycentricSubdivision h⟩

end TopComb
