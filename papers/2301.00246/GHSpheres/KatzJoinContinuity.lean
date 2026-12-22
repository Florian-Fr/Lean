module

public import GHSpheres.KatzJoinParameters

/-!
# Continuity on the weak join in Remark 5.7

Compact families of points in a weak simplicial realization have uniformly
finite support. Interpolation is therefore continuous on compact families.
Conversely, each closed simplex of the join lies in the image of a compact
family of interpolation parameters, so maps out of the join and homotopies
can be tested on those families.
-/

@[expose] public section

noncomputable section

namespace GHSpheres.Katz.Join

open TopComb AbstractSimplicialComplex Topology
open scoped unitInterval

variable {α β : Type*} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

/-- Continuity of interpolation in a compact family. -/
theorem continuous_interpolate {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {x : T → K.Realization} {y : T → L.Realization} {t : T → I}
    (hx : Continuous x) (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun p => interpolate (x p) (y p) (t p)) := by
  obtain ⟨a, ha⟩ := exists_finset_support_subset_of_isCompact (isCompact_range hx)
  obtain ⟨b, hb⟩ := exists_finset_support_subset_of_isCompact (isCompact_range hy)
  let S := {w : (K.join L).Realization | (↑w.1.support : Set (α ⊕ β)) ⊆ ↑(a.disjSum b)}
  have hS : IsCompact S := isCompact_setOf_support_subset _ _ (a.disjSum b).finite_toSet
  have hm (p : T) : interpolate (x p) (y p) (t p) ∈ S := by
    apply Finset.coe_subset.mpr
    exact Finset.disjSum_mono
      (Finsupp.support_smul.trans (ha _ (Set.mem_range_self p)))
      (Finsupp.support_smul.trans (hb _ (Set.mem_range_self p)))
  have hc : Continuous (fun p => (⟨interpolate (x p) (y p) (t p), hm p⟩ : S)) := by
    apply ((K.join L).isClosedEmbedding_realization_coe_restrict hS).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    rintro (i | j)
    · exact (continuous_subtype_val.comp ht).mul
        (((continuous_apply i).comp (continuous_realization_coe K)).comp hx)
    exact (continuous_const.sub (continuous_subtype_val.comp ht)).mul
      (((continuous_apply j).comp (continuous_realization_coe L)).comp hy)
  exact continuous_subtype_val.comp hc

private def bounded (K : AbstractSimplicialComplex α) (a : Finset α) :=
  {x : K.Realization | (↑x.1.support : Set α) ⊆ ↑a}

private def family (a : Finset α) (b : Finset β)
    (p : bounded K a × bounded L b × I) : (K.join L).Realization :=
  interpolate p.1.1 p.2.1.1 p.2.2

variable [Nonempty α] [Nonempty β]

private theorem wide (s : Finset (α ⊕ β)) :
    ∃ (a : Finset α) (b : Finset β), ∀ z : (K.join L).Realization,
      z.1.support ⊆ s → z ∈ Set.range (family (K := K) (L := L) a b) := by
  classical
  obtain ⟨u⟩ := ‹Nonempty α›
  obtain ⟨v⟩ := ‹Nonempty β›
  let a := insert u s.toLeft
  let b := insert v s.toRight
  refine ⟨a, b, fun z hs => ?_⟩
  obtain ⟨x, y, t, rfl⟩ := representation z
  have hl : ∃ w ∈ bounded K a, interpolate w y t = interpolate x y t := by
    by_cases ht : t = 0
    · subst t
      exact ⟨K.vertex u, by simp [bounded, support_vertex, a], interpolate_zero ..⟩
    refine ⟨x, fun i hi => ?_, rfl⟩
    have h : Sum.inl i ∈ (interpolate x y t).1.support :=
      Finsupp.mem_support_iff.mpr (mul_ne_zero
        (show t.val ≠ 0 from fun h => ht (Subtype.ext h)) (Finsupp.mem_support_iff.mp hi))
    exact Finset.mem_insert_of_mem (Finset.mem_toLeft.mpr (hs h))
  obtain ⟨w, hw, he⟩ := hl
  by_cases ht : t = 1
  · subst t
    exact ⟨(⟨w, hw⟩, ⟨L.vertex v, by simp [bounded, support_vertex, b]⟩, 1),
      (interpolate_one w _ _).trans he⟩
  refine ⟨(⟨w, hw⟩, ⟨y, fun j hj => ?_⟩, t), he⟩
  have h : Sum.inr j ∈ (interpolate x y t).1.support :=
    Finsupp.mem_support_iff.mpr (mul_ne_zero
      (show 1 - t.val ≠ 0 from fun h => ht (Subtype.ext (sub_eq_zero.mp h).symm))
      (Finsupp.mem_support_iff.mp hj))
  exact Finset.mem_insert_of_mem (Finset.mem_toRight.mpr (hs h))


/-- Test continuity on join representatives with compact factors. -/
theorem continuous_test {Y : Type*} [TopologicalSpace Y]
    {f : I × (K.join L).Realization → Y}
    (hc : ∀ (A : Set K.Realization) (B : Set L.Realization)
      [CompactSpace A] [CompactSpace B], Continuous (fun p : I × A × B × I =>
        f (p.1, interpolate p.2.1.1 p.2.2.1.1 p.2.2.2))) :
    Continuous f := by
  apply continuous_prod_iff_faceInclusion.mpr
  intro s
  obtain ⟨a, b, hm⟩ := wide (K := K) (L := L) s.1
  have ha : IsCompact (bounded K a) := isCompact_setOf_support_subset _ _ a.finite_toSet
  have hb : IsCompact (bounded L b) := isCompact_setOf_support_subset _ _ b.finite_toSet
  let := isCompact_iff_compactSpace.mp ha
  let := isCompact_iff_compactSpace.mp hb
  let F := family (K := K) (L := L) a b
  have hF : Continuous F :=
    continuous_interpolate (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd.fst) continuous_snd.snd
  have hq : IsQuotientMap (Set.rangeFactorization F) :=
    hF.rangeFactorization.isClosedMap.isQuotientMap hF.rangeFactorization
      Set.rangeFactorization_surjective
  have hg : Continuous (fun p : I × Set.range F => f (p.1, p.2.1)) :=
    hq.continuous_lift_prod_right (hc (bounded K a) (bounded L b))
  have hi (z : StandardSimplex s.1) : faceInclusion (K.join L) s z ∈ Set.range F := by
    apply hm
    rw [faceInclusion_val]
    exact StandardSimplex.support_subset z
  exact hg.comp (continuous_fst.prodMk
    (((continuous_faceInclusion _ s).comp continuous_snd).subtype_mk fun p => hi p.2))

/-- Continuity from the weak realization to the ordinary topological join. -/
theorem continuous_extract :
    Continuous (extract (K := K) (L := L)) := by
  have h : Continuous (fun z : I × (K.join L).Realization => extract z.2) := by
    apply continuous_test
    intro A B _ _
    simp only [extract_interpolate]
    exact QuotientJoin.continuous_mk.comp ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      ((continuous_subtype_val.comp continuous_snd.snd.fst).prodMk continuous_snd.snd.snd))
  exact h.comp ((continuous_const (y := (0 : I))).prodMk continuous_id)

end GHSpheres.Katz.Join
