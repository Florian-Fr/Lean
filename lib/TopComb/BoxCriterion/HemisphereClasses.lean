module

public import TopComb.Cech.ClosedMapLocal
public import TopComb.Cech.VietorisBegle

/-!
# Classes that do not come from the base

Let `q : Y' → Y` be a map of compact Hausdorff spaces over a space `B`. For a closed set `C ⊆ Y`
this module studies classes in `Ȟⁿ(C; M)` whose pullback to `q⁻¹(C)` does not come from `Ȟⁿ(B; M)`
(`TopComb.BoxCriterion.HasClass`). By the Mayer–Vietoris sequence such classes pass from `P ∩ Q` to
`P ∪ Q`, with the degree raised by one, if `q⁻¹(P)` and `q⁻¹(Q)` have the cohomology of `B`. In the
application `Y` is the Borel construction of the unit sphere of a representation, `Y'` the one of
the unit sphere of the fixed vectors, and `P`, `Q` are given by hemispheres. The class obtained in
the top degree is the class `Θ` of Lemma 3.5 of arXiv:2610.32086.

## Main results

* `TopComb.BoxCriterion.HasClass.union`: the step from `P ∩ Q` to `P ∪ Q`.
* `TopComb.BoxCriterion.hasClass_union_of_ne_zero`: the start, from a class of the base that
  vanishes on `P ∩ Q`.
* `TopComb.BoxCriterion.HasClass.of_sequence`: the result for a sequence of hemispheres.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TopComb.Cech

universe u v

namespace TopComb.BoxCriterion

variable {Y Y' B : Type u} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace B]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- The map `Ȟⁿ(B; M) → Ȟⁿ(C; M)` of a map `π : Y → B`, for a subset `C` of `Y`. -/
def baseMap {π : Y → B} (hπ : Continuous π) (C : Set Y) (n : ℕ) :
    cohomology PUnit.{1} B ∅ M n →ₗ[R] cohomology PUnit.{1} C (Subtype.val ⁻¹' ∅) M n :=
  (cohomologyMap .rel M n (hπ.comp continuous_subtype_val) (punit_equivariant _)
    (empty_subset _)).hom

/-- The map `TopComb.BoxCriterion.baseMap` depends only on the function `π`. -/
theorem bijective_baseMap_congr {M : ModuleCat.{max u v} R} {π π' : Y → B} (h : π = π')
    (hπ : Continuous π)
    (hπ' : Continuous π') {C : Set Y} {n : ℕ} (hb : Function.Bijective (baseMap M hπ C n)) :
    Function.Bijective (baseMap M hπ' C n) := by
  subst h
  exact hb

variable {M} {n : ℕ} {π : Y → B} (hπ : Continuous π) {q : Y' → Y} (hq : Continuous q)

/-- The maps of the base are compatible with restrictions. -/
theorem subsetRestrict_baseMap {C C' : Set Y} (h : C' ⊆ C) (b : cohomology PUnit.{1} B ∅ M n) :
    (subsetRestrict ∅ M n h).hom (baseMap M hπ C n b) = baseMap M hπ C' n b :=
  cohomologyMap_apply_comp (continuous_inclusion h) (hπ.comp continuous_subtype_val)
    (hπ.comp continuous_subtype_val) (fun _ => rfl) _ _ _ b

/-- The maps of the base are compatible with maps over the base. -/
theorem overMap_baseMap (C : Set Y) (b : cohomology PUnit.{1} B ∅ M n) :
    overMap M hq ∅ C n (baseMap M hπ C n b) = baseMap M (hπ.comp hq) (q ⁻¹' C) n b :=
  cohomologyMap_apply_comp (hq.restrictPreimage (s := C)) (hπ.comp continuous_subtype_val)
    ((hπ.comp hq).comp continuous_subtype_val) (fun _ => rfl) _ _ _ b

variable (M) in
/-- There is a class in `Ȟⁿ(C; M)` whose pullback to `q⁻¹(C)` does not come from `Ȟⁿ(B; M)`. -/
def HasClass (C : Set Y) (n : ℕ) : Prop :=
  ∃ t : cohomology PUnit.{1} C (Subtype.val ⁻¹' ∅) M n,
    overMap M hq ∅ C n t ∉ LinearMap.range (baseMap M (hπ.comp hq) (q ⁻¹' C) n)

variable [T2Space Y] [ParacompactSpace Y] {P Q : Set Y}

/-- **Gluing a class of the base with zero.** If a nonzero class `c` of the base vanishes on `P ∩ Q`
and the base classes in this degree are not zero on `q⁻¹(P)` and `q⁻¹(Q)`, the class that is `c` on
`P` and `0` on `Q` does not come from the base. -/
theorem hasClass_union_of_ne_zero (hP : IsClosed P) (hQ : IsClosed Q)
    (hiP : Function.Injective (baseMap M (hπ.comp hq) (q ⁻¹' P) n))
    (hiQ : Function.Injective (baseMap M (hπ.comp hq) (q ⁻¹' Q) n))
    {c : cohomology PUnit.{1} B ∅ M n} (hc : c ≠ 0) (h0 : baseMap M hπ (P ∩ Q) n c = 0) :
    HasClass M hπ hq (P ∪ Q) n := by
  have h1 : prodToInter ∅ M n P Q (baseMap M hπ P n c, 0) = 0 := by
    change (subsetRestrict ∅ M n inter_subset_left).hom (baseMap M hπ P n c) +
      -(subsetRestrict ∅ M n inter_subset_right).hom 0 = 0
    rw [map_zero, neg_zero, add_zero]
    exact (subsetRestrict_baseMap hπ _ c).trans h0
  obtain ⟨t, ht⟩ := (exact_unionToProd_prodToInter isClosed_empty hP hQ M n _).1 h1
  have htP : (subsetRestrict ∅ M n subset_union_left).hom t = baseMap M hπ P n c :=
    congrArg Prod.fst ht
  have htQ : (subsetRestrict ∅ M n subset_union_right).hom t = 0 := congrArg Prod.snd ht
  refine ⟨t, ?_⟩
  rintro ⟨b, hb⟩
  have hbQ : baseMap M (hπ.comp hq) (q ⁻¹' Q) n b = 0 := by
    have e := overMap_subsetRestrict hq (subset_union_right : Q ⊆ P ∪ Q) t
    rw [htQ, map_zero] at e
    refine (subsetRestrict_baseMap (hπ.comp hq)
      (preimage_mono (subset_union_right : Q ⊆ P ∪ Q)) b).symm.trans ?_
    rw [hb]
    exact e.symm
  have hbP : baseMap M (hπ.comp hq) (q ⁻¹' P) n b = baseMap M (hπ.comp hq) (q ⁻¹' P) n c := by
    have e := overMap_subsetRestrict hq (subset_union_left : P ⊆ P ∪ Q) t
    rw [htP, overMap_baseMap] at e
    refine (subsetRestrict_baseMap (hπ.comp hq)
      (preimage_mono (subset_union_left : P ⊆ P ∪ Q)) b).symm.trans ?_
    rw [hb]
    exact e.symm
  exact hc ((hiP hbP).symm.trans (hiQ (hbQ.trans (map_zero _).symm)))

variable [T2Space Y'] [ParacompactSpace Y']

/-- **The step of the construction.** Let `P` and `Q` be closed. If all classes of degree `n` on
`q⁻¹(P)` and `q⁻¹(Q)` come from the base, and the classes of the base in the degree `n + 1` are not
zero on `q⁻¹(P)`, then the connecting map of the Mayer–Vietoris sequence takes a class on `P ∩ Q`
that does not come from the base over `q⁻¹(P ∩ Q)` to a class on `P ∪ Q` with this property. -/
theorem HasClass.union (hP : IsClosed P) (hQ : IsClosed Q)
    (hsP : Function.Surjective (baseMap M (hπ.comp hq) (q ⁻¹' P) n))
    (hsQ : Function.Surjective (baseMap M (hπ.comp hq) (q ⁻¹' Q) n))
    (hiP : Function.Injective (baseMap M (hπ.comp hq) (q ⁻¹' P) (n + 1)))
    (h : HasClass M hπ hq (P ∩ Q) n) : HasClass M hπ hq (P ∪ Q) (n + 1) := by
  obtain ⟨t, ht⟩ := h
  have hP' := hP.preimage hq
  have hQ' := hQ.preimage hq
  have h0 : IsClosed (∅ : Set Y) := isClosed_empty
  have h0' : IsClosed (q ⁻¹' (∅ : Set Y)) := h0.preimage hq
  refine ⟨(unionConnecting h0 hP hQ M n).hom t, ?_⟩
  have key : overMap M hq ∅ (P ∪ Q) (n + 1) ((unionConnecting h0 hP hQ M n).hom t) =
      (unionConnecting h0' hP' hQ' M n).hom (overMap M hq ∅ (P ∩ Q) n t) :=
    cohomologyMap_unionConnecting hq h0 hP hQ h0' hP' hQ' n t
  rintro ⟨b, hb⟩
  have hz := (exact_unionConnecting_unionToProd h0' hP' hQ' M n _).2 ⟨_, key.symm⟩
  have hb0 : b = 0 := by
    refine hiP (((subsetRestrict_baseMap (hπ.comp hq)
      (preimage_mono (subset_union_left : P ⊆ P ∪ Q)) b).symm.trans ?_).trans (map_zero _).symm)
    rw [hb]
    exact congrArg Prod.fst hz
  rw [hb0, map_zero] at hb
  obtain ⟨⟨x, y⟩, hxy⟩ :=
    (exact_prodToInter_unionConnecting h0' hP' hQ' M n _).1 (key.symm.trans hb.symm)
  obtain ⟨a, rfl⟩ := hsP x
  obtain ⟨a', rfl⟩ := hsQ y
  refine ht ⟨a - a', ?_⟩
  rw [sub_eq_add_neg, map_add, map_neg, ← hxy]
  exact (congrArg₂ (fun u w => u + -w)
    (subsetRestrict_baseMap (hπ.comp hq) (inter_subset_left : q ⁻¹' P ∩ q ⁻¹' Q ⊆ _) a)
    (subsetRestrict_baseMap (hπ.comp hq) (inter_subset_right : q ⁻¹' P ∩ q ⁻¹' Q ⊆ _) a')).symm

/-- **Classes from a sequence of hemispheres.** Let `P i`, `Q i` be closed sets with
`P (i + 1) ∩ Q (i + 1) = P i ∪ Q i` such that `q⁻¹(P i)` and `q⁻¹(Q i)` have the cohomology of the
base. If a nonzero class of the base in degree `m` vanishes on `P 0 ∩ Q 0`, then for every `i` there
is a class on `P i ∪ Q i` in degree `m + i` whose pullback to the inverse image does not come from
the base. -/
theorem HasClass.of_sequence {P Q : ℕ → Set Y} {f m : ℕ} (hP : ∀ i < f, IsClosed (P i))
    (hQ : ∀ i < f, IsClosed (Q i)) (hs : ∀ i, i + 1 < f → P (i + 1) ∩ Q (i + 1) = P i ∪ Q i)
    (hbP : ∀ i < f, ∀ n, Function.Bijective (baseMap M (hπ.comp hq) (q ⁻¹' P i) n))
    (hbQ : ∀ i < f, ∀ n, Function.Bijective (baseMap M (hπ.comp hq) (q ⁻¹' Q i) n))
    {c : cohomology PUnit.{1} B ∅ M m} (hc : c ≠ 0) (h0 : baseMap M hπ (P 0 ∩ Q 0) m c = 0) :
    ∀ i < f, HasClass M hπ hq (P i ∪ Q i) (m + i)
  | 0, hi => hasClass_union_of_ne_zero hπ hq (hP 0 hi) (hQ 0 hi) (hbP 0 hi m).1 (hbQ 0 hi m).1 hc h0
  | i + 1, hi => by
    have h := HasClass.of_sequence hP hQ hs hbP hbQ hc h0 i (by omega)
    rw [← hs i hi] at h
    exact h.union hπ hq (hP _ hi) (hQ _ hi) (hbP _ hi _).2 (hbQ _ hi _).2 (hbP _ hi _).1

end TopComb.BoxCriterion
