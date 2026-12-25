module

public import TopComb.Cech.DiskThom

/-!
# The suspension isomorphism of the segment and products

For a closed subset `S` of a compact Hausdorff space `E` there are isomorphisms
`σ : Ȟⁿ(E, S; k) ≅ Ȟⁿ⁺¹(E × [-1, 1], E × {±1} ∪ S × [-1, 1]; k)` with
`σ(x ∪ i^* b) = σ(x) ∪ b` for `b ∈ Ȟ^*(E × [-1, 1]; k)`, where `i(e) = (e, -1)`
(`TopComb.Cech.exists_segSuspension_cup`). They are the connecting maps of the triples
`(E × [-1, 1], E × {±1} ∪ S × [-1, 1], E × {1} ∪ S × [-1, 1])`, as in Bredon, *Introduction to
Compact Transformation Groups*, p. 162.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

namespace TopComb.Cech

universe u v

variable {E : Type u} [TopologicalSpace E] {S : Set E}

/-- `E × {1} ∪ S × [-1, 1]` in `E × [-1, 1]`. -/
def segTopRel (S : Set E) : Set (E × Seg) := segTop ∪ Prod.fst ⁻¹' S

omit [TopologicalSpace E] in
theorem segTopRel_subset (S : Set E) : segTopRel S ⊆ segRel S :=
  union_subset_union_left _ segTop_subset_segEnds

omit [TopologicalSpace E] in
theorem segBot_preimage_segTopRel (S : Set E) : segBot ⁻¹' segTopRel S = S := by
  rw [segTopRel, preimage_union, segBot_preimage_segTop, empty_union]
  rfl

omit [TopologicalSpace E] in
theorem segBot_mem_segRel (S : Set E) (e : E) : segBot e ∈ segRel S :=
  Or.inl (range_segBot_subset ⟨e, rfl⟩)

theorem subsingleton_cohomology_segTopRel [ParacompactSpace E] [T2Space E] (S : Set E)
    {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} (E × Seg) (segTopRel S) M n) :=
  subsingleton_cohomology_of_homotopy segShiftHomotopy (fun _ => Or.inl rfl) (fun t q hq => by
    rcases hq with hq | hq
    · refine Or.inl ?_
      change (1 - (t : ℝ)) * (q.2 : ℝ) + t = 1
      rw [show (q.2 : ℝ) = 1 from hq]
      ring
    · exact Or.inr hq) .rel M n

/-- **The suspension isomorphism of the segment commutes with products**: there are isomorphisms
`σ : Ȟⁿ(E, S; k) ≅ Ȟⁿ⁺¹(E × [-1, 1], E × {±1} ∪ S × [-1, 1]; k)` with `σ(x ∪ i^* b) = σ(x) ∪ b` for
`b ∈ Ȟ^q(E × [-1, 1]; k)` and `i(e) = (e, -1)`. -/
theorem exists_segSuspension_cup [ParacompactSpace E] [T2Space E] (hS : IsClosed S)
    (k : Type v) [CommRing k] :
    ∃ σ : ∀ n, cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} k) n ≃ₗ[k]
        cohomology PUnit.{1} (E × Seg) (segRel S) (Smith.fieldCoeff.{v, u} k) (n + 1),
      ∀ (p q n : ℕ) (h : p + q = n) (h' : p + 1 + q = n + 1)
        (x : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} k) p)
        (b : cohomology PUnit.{1} (E × Seg) ∅ (Smith.fieldCoeff.{v, u} k) q),
        σ n (cup (Smith.smulPairing k (Smith.fieldCoeff.{v, u} k)) (subset_union_left) h x
          ((cohomologyMap .rel _ q continuous_segBot (punit_equivariant _)
            (empty_subset _)).hom b)) =
        cup (Smith.smulPairing k (Smith.fieldCoeff.{v, u} k)) (subset_union_left) h' (σ p x) b := by
  let N := Smith.fieldCoeff.{v, u} k
  have hmap : ∀ n, Function.Bijective (cohomologyInMap .rel N n continuous_segBot
      (punit_equivariant (segBot (C := E))) (subset_univ S) (segTopRel_subset S)
      (fun e _ => segBot_mem_segRel S e) (segBot_preimage_segTopRel S).ge).hom := fun n =>
    bijective_cohomologyInMap_of_isClosedEmbedding_of_subset N n isClosedEmbedding_segBot
      (isClosed_segTop.union (hS.preimage continuous_fst)) (segTopRel_subset S)
      (by rintro _ ⟨e, rfl⟩; exact segBot_mem_segRel S e) (by
        rintro p (hp | hp)
        · exact (segEnds_subset hp).imp_right Or.inl
        · exact Or.inr (Or.inr hp)) (segBot_preimage_segTopRel S)
  have hδ : ∀ n, Function.Bijective (cohomologyInConnecting PUnit.{1} .rel
      (segTopRel_subset S) N n).hom := fun n =>
    bijective_cohomologyInConnecting N _ (subsingleton_cohomology_segTopRel S N) n
  have hi : ∀ n, Function.Bijective (cohomologyToIn PUnit.{1} .rel (subset_univ S) N n).hom :=
    fun n => (ConcreteCategory.isIso_iff_bijective _).1
      (isIso_cohomologyToIn_univ PUnit.{1} .rel N n _)
  let e n := LinearEquiv.ofBijective _ (hmap n)
  refine ⟨fun n => (LinearEquiv.ofBijective _ (hi n)).trans ((e n).symm.trans
    (LinearEquiv.ofBijective _ (hδ n))), fun p q n h h' x b => ?_⟩
  let j := (e p).symm ((cohomologyToIn PUnit.{1} .rel (subset_univ S) N p).hom x)
  have hj : (cohomologyInMap .rel N p continuous_segBot
      (punit_equivariant (segBot (C := E))) (subset_univ S) (segTopRel_subset S)
      (fun e _ => segBot_mem_segRel S e) (segBot_preimage_segTopRel S).ge).hom j =
      (cohomologyToIn PUnit.{1} .rel (subset_univ S) N p).hom x := (e p).apply_symm_apply _
  have h1 := cohomologyInMap_cupIn (Smith.smulPairing k N) continuous_segBot
    (punit_equivariant (segBot (C := E))) (subset_union_left : segTopRel S ⊆ segTopRel S ∪ ∅)
    (subset_union_left : S ⊆ S ∪ ∅) (segTopRel_subset S) (segTopRel_subset S) subset_rfl
    (subset_univ S) (subset_univ S) subset_rfl (fun e _ => segBot_mem_segRel S e)
    (segBot_preimage_segTopRel S).ge (empty_subset _) (fun e _ => segBot_mem_segRel S e)
    (segBot_preimage_segTopRel S).ge h j b
  rw [hj, ← cohomologyToIn_cup (Smith.smulPairing k N) (subset_union_left : S ⊆ S ∪ ∅)
    (subset_univ S) (subset_univ S) subset_rfl h] at h1
  have h2 := (LinearEquiv.symm_apply_eq (e n)).2 h1.symm
  refine (congrArg (cohomologyInConnecting PUnit.{1} .rel (segTopRel_subset S) N n).hom h2).trans ?_
  exact cohomologyInConnecting_cupIn (Smith.smulPairing k N) _ _ _ _ h h' j b

end TopComb.Cech
