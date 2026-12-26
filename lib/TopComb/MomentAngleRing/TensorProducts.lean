module

public import TopComb.MomentAngleRing.JoinProducts

/-!
# The multiplication as a tensor product followed by a restriction

Let `K` be a simplicial complex on a finite set, let `I` and `J` be disjoint sets of vertices, and
let the coefficients be a field. The products of classes of the moment-angle complex of the join
`K_I * K_J` define an isomorphism from the tensor product of the parts for `I` and `J` of the
cohomology ring of `Z_K` onto the part for `I ∪ J` of the cohomology ring of the join. The
multiplication of the two parts in the cohomology ring of `Z_K` is this isomorphism followed by the
restriction along the inclusion of `K_{I ∪ J}` into the join. Together with the vanishing for sets
that are not disjoint (`TopComb.MomentAngleRing.mul_eq_zero_of_not_disjoint`) this describes the
whole multiplication of the cohomology ring.

## Main definitions and statements

* `TopComb.MomentAngleRing.bijective_mulPart`: the multiplication of parts is bijective if the
  section for `I ∪ J` is a product.
* `TopComb.MomentAngleRing.joinTensorEquiv`: the isomorphism for the join.
* `TopComb.MomentAngleRing.ringPull_joinTensorEquiv`: the multiplication of `Z_K` is this
  isomorphism followed by the restriction.

## References

* I. V. Baskakov, *Cohomology of K-powers of spaces and the combinatorics of simplicial
  subdivisions*, 2002.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts Module TensorProduct

namespace TopComb.MomentAngleRing

/-! ### Multiplication of parts -/

section Parts

variable {ι : Type} [DecidableEq ι] {X : ι → Type} [∀ i, TopologicalSpace (X i)]
  {a : ∀ i, X i} {P Q : Set (∀ i, X i)} {I J : Finset ι}

/-- The multiplication of the parts for `I` and `J`. -/
def mulPart (R : Type) [CommRing R] (hQ : ResetClosed a Q) (I J : Finset ι) :
    cohomologyPart R hQ I ⊗[R] cohomologyPart R hQ J →ₗ[R] cohomologyPart R hQ (I ∪ J) :=
  (TensorProduct.lift ((LinearMap.mul R _).compl₁₂ (cohomologyPart R hQ I).subtype
    (cohomologyPart R hQ J).subtype)).codRestrict _ fun t => by
      induction t with
      | tmul y z => exact mul_mem_cohomologyPart y.2 z.2
      | add s t hs ht => rw [map_add]; exact add_mem hs ht

theorem mulPart_tmul {R : Type} [CommRing R] (hQ : ResetClosed a Q) (y : cohomologyPart R hQ I)
    (z : cohomologyPart R hQ J) : (mulPart R hQ I J (y ⊗ₜ z)).1 = y.1 * z.1 := rfl

variable [Fintype ι]

theorem injective_ringPull_sectionInclusion {R : Type} [CommRing R] (hQ : ResetClosed a Q)
    (J : Finset ι) : Function.Injective ((ringPull R (sectionInclusion a Q J)).toLinearMap ∘ₗ
      (cohomologyPart R hQ J).subtype) :=
  fun _ _ h => (cohomologyPartEquiv R hQ J).injective (Subtype.ext h)

/-- **The multiplication of the parts for disjoint sets is bijective** on the tensor product, over a
field, if the section for `I ∪ J` is the product of the sections for `I` and `J`. -/
theorem bijective_mulPart {F : Type} [Field F] (hQ : ResetClosed a Q) (hIJ : Disjoint I J)
    (hG : ∀ x, Iᶜ.piecewise a x ∈ Q → Jᶜ.piecewise a x ∈ Q → (I ∪ J)ᶜ.piecewise a x ∈ Q)
    (hfin : ∀ p, Module.Finite F (CohomologyGroup F (TopCat.of (coordinateSection a Q J)) p)) :
    Function.Bijective (mulPart F hQ I J) := by
  constructor
  · let i := (ringPull F (sectionInclusion a Q I)).toLinearMap ∘ₗ (cohomologyPart F hQ I).subtype
    let j := (ringPull F (sectionInclusion a Q J)).toLinearMap ∘ₗ (cohomologyPart F hQ J).subtype
    let g : CohomologyRing F (TopCat.of Q) →ₗ[F]
        CohomologyRing F (TopCat.of (coordinateSection a Q I × coordinateSection a Q J)) :=
      (ringPull F ((sectionInclusion a Q (I ∪ J)).comp (glueSections hIJ hG))).toLinearMap
    have hinj : Function.Injective (crossMap F _ _ ∘ₗ TensorProduct.map i j) :=
      (injective_crossMap F hfin).comp (TensorProduct.map_injective_of_flat_flat _ _
        (injective_ringPull_sectionInclusion hQ I) (injective_ringPull_sectionInclusion hQ J))
    have h : g ∘ₗ (cohomologyPart F hQ (I ∪ J)).subtype ∘ₗ mulPart F hQ I J =
        crossMap F _ _ ∘ₗ TensorProduct.map i j := by
      refine TensorProduct.ext' fun y z => ?_
      have hy : ringPull F (sectionProjection hQ I) (ringPull F (sectionInclusion a Q I) y.1) =
          y.1 := by
        rw [← ringPull_comp, sectionInclusion_comp_sectionProjection]
        exact ringPull_resetOn_of_mem y.2 disjoint_compl_left
      have hz : ringPull F (sectionProjection hQ J) (ringPull F (sectionInclusion a Q J) z.1) =
          z.1 := by
        rw [← ringPull_comp, sectionInclusion_comp_sectionProjection]
        exact ringPull_resetOn_of_mem z.2 disjoint_compl_left
      change ringPull F _ (y.1 * z.1) = ringPull F ContinuousMap.fst
        (ringPull F (sectionInclusion a Q I) y.1) * ringPull F ContinuousMap.snd
          (ringPull F (sectionInclusion a Q J) z.1)
      conv_lhs => rw [← hy, ← hz, pull_mul_pull_eq, ringPull_comp]
      rw [← ringPull_comp F (sectionProjection hQ (I ∪ J)),
        sectionProjection_comp_sectionInclusion, ringPull_id, ← ringPull_comp,
          sectionToProd_comp_glueSections, ringPull_id]
    rw [← h] at hinj
    exact Function.Injective.of_comp (f := g ∘ₗ (cohomologyPart F hQ (I ∪ J)).subtype) hinj
  · rintro ⟨w, hw⟩
    have h : cohomologyPart F hQ I * cohomologyPart F hQ J ≤
        (LinearMap.range (mulPart F hQ I J)).map (cohomologyPart F hQ (I ∪ J)).subtype :=
      Submodule.mul_le.mpr fun y hy z hz => ⟨_, ⟨⟨y, hy⟩ ⊗ₜ ⟨z, hz⟩, rfl⟩, rfl⟩
    rw [cohomologyPart_mul_cohomologyPart hIJ hG hfin] at h
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h hw
    exact ⟨t, Subtype.ext ht⟩

/-- The restriction to a subspace with the same section for `I`, on the parts for `I`. -/
def partExtensionEquiv (R : Type) [CommRing R] (hP : ResetClosed a P) (hQ : ResetClosed a Q)
    (h : P ⊆ Q) (hI : ∀ x ∈ Q, Iᶜ.piecewise a x ∈ P) :
    cohomologyPart R hQ I ≃ₗ[R] cohomologyPart R hP I :=
  LinearEquiv.ofBijective ((ringPull R (ContinuousMap.inclusion h)).toLinearMap.restrict
    fun _ hw => ringPull_mem_cohomologyPart (ContinuousMap.inclusion h) (fun _ => rfl) hw) (by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun w hw => Subtype.ext ?_
      have hw' : ringPull R (ContinuousMap.inclusion h) w.1 = 0 := congrArg Subtype.val hw
      have h₁ := congrArg (ringPull R (foldMap hI)) hw'
      rw [map_zero, ← ringPull_comp] at h₁
      exact (ringPull_resetOn_of_mem w.2 disjoint_compl_left).symm.trans h₁
    · rintro ⟨z, hz⟩
      rw [← map_cohomologyPart_inclusion (hQ := hQ) h hI] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨⟨w, hw⟩, rfl⟩)

theorem partExtensionEquiv_apply {R : Type} [CommRing R] (hP : ResetClosed a P)
    (hQ : ResetClosed a Q) (h : P ⊆ Q) (hI : ∀ x ∈ Q, Iᶜ.piecewise a x ∈ P)
    (w : cohomologyPart R hQ I) :
    (partExtensionEquiv R hP hQ h hI w).1 = ringPull R (ContinuousMap.inclusion h) w.1 := rfl

end Parts

/-! ### Moment-angle complexes -/

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J : Finset ι} (F : Type) [Field F]
  (K : PreAbstractSimplicialComplex ι)

/-- **The cohomology of the join.** For disjoint sets `I` and `J` of vertices and coefficients in a
field, the tensor product of the parts for `I` and `J` of the cohomology ring of `Z_K` is isomorphic
to the part for `I ∪ J` of the cohomology ring of the moment-angle complex of the join of `K_I` and
`K_J`. The isomorphism extends the classes to the join and multiplies them. -/
def joinTensorEquiv (hIJ : Disjoint I J) :
    cohomologyPart F (resetClosed_momentAngleComplex K) I ⊗[F]
      cohomologyPart F (resetClosed_momentAngleComplex K) J ≃ₗ[F]
        cohomologyPart F (resetClosed_momentAngleComplex (partialJoin K I J)) (I ∪ J) :=
  (TensorProduct.congr
    (partExtensionEquiv F (resetClosed_momentAngleComplex K) (resetClosed_momentAngleComplex _)
      (diskSphereProduct_mono (le_partialJoin K I J))
        fun _ hx => piecewise_mem_of_partialJoin_left (E := ℂ) norm_one hx).symm
    (partExtensionEquiv F (resetClosed_momentAngleComplex K) (resetClosed_momentAngleComplex _)
      (diskSphereProduct_mono (le_partialJoin K I J))
        fun _ hx => piecewise_mem_of_partialJoin_right (E := ℂ) norm_one hx).symm).trans
    (LinearEquiv.ofBijective _ (bijective_mulPart (resetClosed_momentAngleComplex _) hIJ
      (piecewise_mem_partialJoin (E := ℂ) norm_one hIJ)
        (finite_cohomologyGroup_coordinateSection F _ J)))

/-- **The multiplication in the cohomology ring of the moment-angle complex.** The product of
classes of the parts for the disjoint sets `I` and `J` is the image of their tensor product under
the isomorphism with the cohomology of the join of `K_I` and `K_J`, restricted to `Z_K`. In terms of
the full subcomplexes the restriction is induced by the inclusion of `K_{I ∪ J}` into the join
(`TopComb.MomentAngleRing.momentAnglePartEquiv_restrictPart`). -/
theorem ringPull_joinTensorEquiv (hIJ : Disjoint I J)
    (y : cohomologyPart F (resetClosed_momentAngleComplex K) I)
    (z : cohomologyPart F (resetClosed_momentAngleComplex K) J) :
    ringPull F (ContinuousMap.inclusion (diskSphereProduct_mono (le_partialJoin K I J)))
      (joinTensorEquiv F K hIJ (y ⊗ₜ z)).1 = y.1 * z.1 := by
  let e₁ := partExtensionEquiv F (resetClosed_momentAngleComplex K)
    (resetClosed_momentAngleComplex _) (diskSphereProduct_mono (le_partialJoin K I J))
      fun _ hx => piecewise_mem_of_partialJoin_left (E := ℂ) norm_one hx
  let e₂ := partExtensionEquiv F (resetClosed_momentAngleComplex K)
    (resetClosed_momentAngleComplex _) (diskSphereProduct_mono (le_partialJoin K I J))
      fun _ hx => piecewise_mem_of_partialJoin_right (E := ℂ) norm_one hx
  refine (map_mul (ringPull F _) (e₁.symm y).1 (e₂.symm z).1).trans ?_
  exact congrArg₂ (· * ·) (congrArg Subtype.val (e₁.apply_symm_apply y))
    (congrArg Subtype.val (e₂.apply_symm_apply z))

end TopComb.MomentAngleRing
