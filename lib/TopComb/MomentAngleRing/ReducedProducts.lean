module

public import TopComb.MomentAngleRing.JoinProducts

/-!
# The products on the reduced cohomology of the full subcomplexes

Let `K` be a simplicial complex on a finite set and let `I` and `J` be disjoint sets of vertices.
The multiplication of the cohomology ring of the moment-angle complex `Z_K` gives a bilinear map
from the reduced cohomology groups of the polyhedra of the full subcomplexes `K_I` and `K_J` in the
degrees `p - 1` and `q - 1` to the reduced cohomology group of the polyhedron of `K_{I ∪ J}` in the
degree `p + q - 1`. These maps are natural for subcomplexes. Since the join of `K_I` and `K_J`
has the full subcomplexes `K_I` and `K_J`, the map for `K` is the map for the join followed by the
restriction along the inclusion of `K_{I ∪ J}` into the join. The coefficients are any commutative
ring.

## Main definitions and statements

* `TopComb.MomentAngleRing.reducedProduct`: the bilinear map.
* `TopComb.MomentAngleRing.cohomologyOf_mul_cohomologyOf_eq`: the multiplication of the cohomology
  ring of the moment-angle complex in terms of these maps.
* `TopComb.MomentAngleRing.augmentedMap_reducedProduct`: the maps are natural for subcomplexes.
* `TopComb.MomentAngleRing.reducedProduct_eq_partialJoin`: the description by the join.

## References

* I. V. Baskakov, *Cohomology of K-powers of spaces and the combinatorics of simplicial
  subdivisions*, 2002.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts Module

namespace TopComb.MomentAngleRing

variable {ι : Type} [DecidableEq ι]

/-! ### Products of homogeneous classes -/

section Degree

variable {X : ι → Type} [∀ i, TopologicalSpace (X i)] {a : ∀ i, X i} {P Q : Set (∀ i, X i)}
  (R : Type) [CommRing R]

/-- The product of classes of the parts for `I` and `J` in the degrees `p` and `q`, as a class of
the part for `I ∪ J`. The degree `n` is `p + q` in the applications. -/
def degreeMul (hP : ResetClosed a P) (I J : Finset ι) {p q n : ℕ} :
    degreePart R hP I p →ₗ[R] degreePart R hP J q →ₗ[R] degreePart R hP (I ∪ J) n :=
  LinearMap.mk₂ R (fun y z => ⟨(cohomologyOf p y.1 * cohomologyOf q z.1) n,
      cohomologyOf_mem_cohomologyPart.mp (mem_cohomologyPart_iff_forall_degree.mp
        (mul_mem_cohomologyPart (cohomologyOf_mem_cohomologyPart.mpr y.2)
          (cohomologyOf_mem_cohomologyPart.mpr z.2)) n)⟩)
    (fun y y' z => Subtype.ext (by
      change (cohomologyOf p (y.1 + y'.1) * cohomologyOf q z.1) n = _
      rw [map_add, add_mul]
      rfl))
    (fun c y z => Subtype.ext (by
      change (cohomologyOf p (c • y.1) * cohomologyOf q z.1) n = _
      rw [map_smul, smul_mul_assoc]
      rfl))
    (fun y z z' => Subtype.ext (by
      change (cohomologyOf p y.1 * cohomologyOf q (z.1 + z'.1)) n = _
      rw [map_add, mul_add]
      rfl))
    (fun c y z => Subtype.ext (by
      change (cohomologyOf p y.1 * cohomologyOf q (c • z.1)) n = _
      rw [map_smul, mul_smul_comm]
      rfl))

variable {R} {hP : ResetClosed a P} {hQ : ResetClosed a Q} {I J : Finset ι} {p q n : ℕ}
  (h : p + q = n)

include h in
theorem cohomologyOf_degreeMul (y : degreePart R hP I p) (z : degreePart R hP J q) :
    cohomologyOf n (degreeMul R hP I J y z).1 = cohomologyOf p y.1 * cohomologyOf q z.1 := by
  subst h
  obtain ⟨w, hw⟩ : ∃ w : CohomologyGroup R (TopCat.of P) (p + q),
      cohomologyOf p y.1 * cohomologyOf q z.1 = cohomologyOf (p + q) w :=
    ⟨_, DirectSum.of_mul_of y.1 z.1⟩
  change cohomologyOf (p + q) ((cohomologyOf p y.1 * cohomologyOf q z.1) (p + q)) = _
  rw [hw]
  exact congrArg (cohomologyOf (p + q)) (DirectSum.of_eq_same (p + q) w)

include h in
/-- The products of homogeneous classes are compatible with restrictions. -/
theorem restrictPart_degreeMul (hPQ : P ⊆ Q) (y : degreePart R hQ I p) (z : degreePart R hQ J q) :
    restrictPart R hQ hP hPQ (I ∪ J) n (degreeMul R hQ I J y z) =
      degreeMul R hP I J (restrictPart R hQ hP hPQ I p y) (restrictPart R hQ hP hPQ J q z) := by
  have hof : Function.Injective (cohomologyOf (K := R) (X := TopCat.of P) n) :=
    DirectSum.of_injective n
  refine Subtype.ext (hof ?_)
  rw [cohomologyOf_degreeMul h, restrictPart_apply, restrictPart_apply, restrictPart_apply,
    ← ringPull_cohomologyOf, ← ringPull_cohomologyOf, ← ringPull_cohomologyOf,
      cohomologyOf_degreeMul h, map_mul]

end Degree

/-! ### Products of reduced cohomology groups -/

variable [Fintype ι] (K : PreAbstractSimplicialComplex ι) (R : Type) [CommRing R] {I J : Finset ι}

omit [Fintype ι] in
theorem add_card_add_eq (hIJ : Disjoint I J) (p q : ℕ) :
    p + I.card + (q + J.card) = p + q + (I ∪ J).card := by
  rw [Finset.card_union_of_disjoint hIJ]
  omega

/-- **The product of the reduced cohomology groups of `K_I` and `K_J`** with values in the reduced
cohomology of `K_{I ∪ J}`, for disjoint sets `I` and `J`: the bilinear map given by the
multiplication of the cohomology ring of the moment-angle complex. The indices `p`, `q` stand for
the degrees `p - 1`, `q - 1` and `p + q - 1`. -/
def reducedProduct (I J : Finset ι) (p q : ℕ) :
    AugmentedCohomology (fullSubcomplexOn K I) R p →ₗ[R]
      AugmentedCohomology (fullSubcomplexOn K J) R q →ₗ[R]
        AugmentedCohomology (fullSubcomplexOn K (I ∪ J)) R (p + q) :=
  ((degreeMul R (resetClosed_momentAngleComplex K) I J).compl₁₂
    (momentAnglePartEquiv K R I p).symm.toLinearMap
      (momentAnglePartEquiv K R J q).symm.toLinearMap).compr₂
        (momentAnglePartEquiv K R (I ∪ J) (p + q)).toLinearMap

theorem reducedProduct_apply (p q : ℕ)
    (y : degreePart R (resetClosed_momentAngleComplex K) I (p + I.card))
    (z : degreePart R (resetClosed_momentAngleComplex K) J (q + J.card)) :
    reducedProduct K R I J p q (momentAnglePartEquiv K R I p y) (momentAnglePartEquiv K R J q z) =
      momentAnglePartEquiv K R (I ∪ J) (p + q)
        (degreeMul R (resetClosed_momentAngleComplex K) I J y z) := by
  refine congrArg (momentAnglePartEquiv K R (I ∪ J) (p + q)) ?_
  exact congrArg₂ (fun y z => degreeMul R (resetClosed_momentAngleComplex K) I J y z)
    ((momentAnglePartEquiv K R I p).symm_apply_apply y)
      ((momentAnglePartEquiv K R J q).symm_apply_apply z)

/-- **The multiplication in terms of the full subcomplexes.** The classes of the cohomology ring of
the moment-angle complex that correspond to reduced cohomology classes `y` of `K_I` and `z` of
`K_J`, for disjoint sets `I` and `J`, have the product that corresponds to
`reducedProduct K R I J p q y z`. For sets that are not disjoint the products vanish
(`mul_eq_zero_of_not_disjoint`). -/
theorem cohomologyOf_mul_cohomologyOf_eq (hIJ : Disjoint I J) (p q : ℕ)
    (y : AugmentedCohomology (fullSubcomplexOn K I) R p)
    (z : AugmentedCohomology (fullSubcomplexOn K J) R q) :
    cohomologyOf (p + I.card) ((momentAnglePartEquiv K R I p).symm y).1 *
      cohomologyOf (q + J.card) ((momentAnglePartEquiv K R J q).symm z).1 =
        cohomologyOf (p + q + (I ∪ J).card) ((momentAnglePartEquiv K R (I ∪ J) (p + q)).symm
          (reducedProduct K R I J p q y z)).1 := by
  refine (cohomologyOf_degreeMul (add_card_add_eq hIJ p q) _ _).symm.trans ?_
  refine congrArg (fun w : degreePart R (resetClosed_momentAngleComplex K) (I ∪ J) _ =>
    cohomologyOf (p + q + (I ∪ J).card) w.1) ?_
  exact ((momentAnglePartEquiv K R (I ∪ J) (p + q)).symm_apply_apply _).symm

variable {K} {L : PreAbstractSimplicialComplex ι}

/-- **The products are natural for subcomplexes.** -/
theorem augmentedMap_reducedProduct (h : K ≤ L) (hIJ : Disjoint I J) (p q : ℕ)
    (y : AugmentedCohomology (fullSubcomplexOn L I) R p)
    (z : AugmentedCohomology (fullSubcomplexOn L J) R q) :
    augmentedMap R (fullSubcomplexOn_mono h (I ∪ J)) (p + q) (reducedProduct L R I J p q y z) =
      reducedProduct K R I J p q (augmentedMap R (fullSubcomplexOn_mono h I) p y)
        (augmentedMap R (fullSubcomplexOn_mono h J) q z) := by
  obtain ⟨y, rfl⟩ := (momentAnglePartEquiv L R I p).surjective y
  obtain ⟨z, rfl⟩ := (momentAnglePartEquiv L R J q).surjective z
  rw [reducedProduct_apply, ← momentAnglePartEquiv_restrictPart R h,
    ← momentAnglePartEquiv_restrictPart R h, ← momentAnglePartEquiv_restrictPart R h,
      reducedProduct_apply]
  exact congrArg _ (restrictPart_degreeMul (add_card_add_eq hIJ p q) _ y z)

omit [Fintype ι] in
/-- The join of `K_I` and `K_J` has the full subcomplex `K_I` on `I`. -/
theorem fullSubcomplexOn_partialJoin_left :
    fullSubcomplexOn (partialJoin K I J) I = fullSubcomplexOn K I := by
  ext σ
  constructor
  · intro hσ
    obtain ⟨h₁, h₂, -⟩ := mem_partialJoin.mp (show σ.map (Function.Embedding.subtype _) ∈
      partialJoin K I J from hσ)
    rw [Finset.inter_eq_left.mpr fun i hi => ?_] at h₂
    · exact (mem_augFaces_of_nonempty h₁).mp h₂
    · exact Finset.property_of_mem_map_subtype σ hi
  · exact fun hσ => fullSubcomplexOn_mono (le_partialJoin K I J) I hσ

omit [Fintype ι] in
/-- The join of `K_I` and `K_J` has the full subcomplex `K_J` on `J`. -/
theorem fullSubcomplexOn_partialJoin_right :
    fullSubcomplexOn (partialJoin K I J) J = fullSubcomplexOn K J := by
  ext σ
  constructor
  · intro hσ
    obtain ⟨h₁, -, h₂⟩ := mem_partialJoin.mp (show σ.map (Function.Embedding.subtype _) ∈
      partialJoin K I J from hσ)
    rw [Finset.inter_eq_left.mpr fun i hi => ?_] at h₂
    · exact (mem_augFaces_of_nonempty h₁).mp h₂
    · exact Finset.property_of_mem_map_subtype σ hi
  · exact fun hσ => fullSubcomplexOn_mono (le_partialJoin K I J) J hσ

/-- For equal complexes the restriction is bijective. -/
theorem bijective_augmentedMap_of_eq {κ : Type} {M N : PreAbstractSimplicialComplex κ} (h : M ≤ N)
    (h' : N = M) (j : ℕ) : Function.Bijective (augmentedMap R h j) := by
  subst h'
  have hid : augmentedMap R h j = LinearMap.id := by
    cases j with
    | zero => rfl
    | succ n =>
      refine LinearMap.ext fun z => ?_
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact congrArg Submodule.Quotient.mk (degPull_id R n z)
  rw [hid]
  exact Function.bijective_id

/-- **The products come from the join.** The restrictions from the join of `K_I` and `K_J` to `K_I`
and to `K_J` are bijective in reduced cohomology, and the product of the restrictions of the classes
`y` and `z` is the restriction to `K_{I ∪ J}` of their product in the reduced cohomology of the
join. -/
theorem reducedProduct_eq_partialJoin (hIJ : Disjoint I J) (p q : ℕ) :
    Function.Bijective (augmentedMap R (fullSubcomplexOn_mono (le_partialJoin K I J) I) p) ∧
      Function.Bijective (augmentedMap R (fullSubcomplexOn_mono (le_partialJoin K I J) J) q) ∧
        ∀ y z, reducedProduct K R I J p q
          (augmentedMap R (fullSubcomplexOn_mono (le_partialJoin K I J) I) p y)
            (augmentedMap R (fullSubcomplexOn_mono (le_partialJoin K I J) J) q z) =
          augmentedMap R (fullSubcomplexOn_mono (le_partialJoin K I J) (I ∪ J)) (p + q)
            (reducedProduct (partialJoin K I J) R I J p q y z) :=
  ⟨bijective_augmentedMap_of_eq R _ (fullSubcomplexOn_partialJoin_left) p,
    bijective_augmentedMap_of_eq R _ (fullSubcomplexOn_partialJoin_right) q,
      fun y z => (augmentedMap_reducedProduct R (le_partialJoin K I J) hIJ p q y z).symm⟩

end TopComb.MomentAngleRing
