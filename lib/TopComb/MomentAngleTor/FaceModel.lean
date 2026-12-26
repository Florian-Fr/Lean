module

public import TopComb.MomentAngleTor.Differential
public import TopComb.MomentAngleTor.ModelProduct

/-!
# The finite differential graded algebra of a simplicial complex

For a simplicial complex `K` on the finite linearly ordered set `ι` let `R*(K)` be the quotient of
the finite Koszul model by the ideal of `K`: the algebra with the generators `u i`, `v i` and the
relations of the exterior algebra for the `u i`, `v i ^ 2 = u i * v i = 0`, and `∏ v i = 0` for the
nonfaces of `K`, with the differential `d (u i) = v i`. Its cohomology ring is the singular
cohomology ring of the moment-angle complex of `K`, over every commutative ring `R`.

## Main definitions and statements

* `TopComb.MomentAngleTor.koszulDG`: the Koszul algebra as a differential algebra.
* `TopComb.MomentAngleTor.FaceModel R K`, `TopComb.MomentAngleTor.faceModelDG`: the algebra `R*(K)`.
* `TopComb.MomentAngleTor.faceModelComplementEquiv`,
  `TopComb.MomentAngleTor.faceModelCohomologyEquiv`: the ring isomorphisms.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
* I. V. Baskakov, V. M. Buchstaber, T. E. Panov, *Algebras of cellular cochains, and torus actions*,
  2004.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PolyhedralProducts CategoryTheory

namespace TopComb.MomentAngleTor

/-! ### The Koszul algebra as a differential algebra -/

section Koszul

variable {ι : Type*} [LinearOrder ι] (R : Type*) {B : Type*} [CommRing R] [CommRing B] [Algebra R B]

variable (ι B) in
/-- The sign of the exterior degree as a map of algebras. -/
def extEpsHom : ExtAlgebra ι B →ₐ[R] ExtAlgebra ι B where
  toFun := extEps
  map_one' := by
    refine TwistedAlgebra.ext fun J => ?_
    rw [extEps_apply, TwistedAlgebra.one_apply]
    split_ifs with h
    · rw [h, card_empty, pow_zero, one_mul]
    · rw [mul_zero]
  map_mul' f g := by
    refine TwistedAlgebra.ext fun J => ?_
    rw [extEps_apply, ext_mul_apply, ext_mul_apply, Finset.mul_sum]
    refine sum_congr rfl fun I hI => ?_
    have h : (-1 : B) ^ #J = (-1) ^ #I * (-1) ^ #(J \ I) := by
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card (mem_powerset.mp hI)]
    rw [extEps_apply, extEps_apply, h]
    ring
  map_zero' := by
    refine TwistedAlgebra.ext fun J => ?_
    exact mul_zero _
  map_add' f g := by
    refine TwistedAlgebra.ext fun J => ?_
    exact mul_add _ _ _
  commutes' r := by
    refine TwistedAlgebra.ext fun J => ?_
    have h : algebraMap R (ExtAlgebra ι B) r = r • 1 := Algebra.algebraMap_eq_smul_one r
    rw [h, extEps_apply, TwistedAlgebra.smul_apply, TwistedAlgebra.one_apply]
    split_ifs with h
    · rw [h, card_empty, pow_zero, one_mul]
    · rw [smul_zero, mul_zero]

variable [Fintype ι]

/-- **The Koszul algebra** for elements `v i` of `B` as a differential algebra over `R`. -/
def koszulDG (v : ι → B) : DGData R (ExtAlgebra ι B) where
  d :=
    { toFun := koszulD v
      map_add' := map_add _
      map_smul' := fun r f => by
        refine TwistedAlgebra.ext fun J => ?_
        change ∑ i ∈ Jᶜ, low B i J * (v i * (r • f (insert i J))) =
          r • ∑ i ∈ Jᶜ, low B i J * (v i * f (insert i J))
        simp only [mul_smul_comm, Finset.smul_sum] }
  ε := extEpsHom ι R B
  d_mul := koszulD_mul v
  d_d := koszulD_koszulD v
  d_ε f := by
    refine TwistedAlgebra.ext fun J => ?_
    change ∑ i ∈ Jᶜ, low B i J * (v i * ((-1) ^ #(insert i J) * f (insert i J))) =
      -((-1) ^ #J * ∑ i ∈ Jᶜ, low B i J * (v i * f (insert i J)))
    rw [Finset.mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [card_insert_of_notMem (mem_compl.mp hi), pow_succ]
    ring
  ε_ε f := by
    refine TwistedAlgebra.ext fun J => ?_
    change (-1) ^ #J * ((-1) ^ #J * f J) = f J
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

theorem koszulDG_d (v : ι → B) (f : ExtAlgebra ι B) : (koszulDG R v).d f = koszulD v f := rfl

theorem koszulDG_ε (v : ι → B) (f : ExtAlgebra ι B) : (koszulDG R v).ε f = extEps f := rfl

end Koszul

/-! ### The finite model -/

section Model

variable {ι : Type*} [LinearOrder ι] (R : Type*) [CommRing R] (K : PreAbstractSimplicialComplex ι)

/-- The ideal of `K` in the finite Koszul model. -/
def faceModelIdeal : Ideal (KoszulModel ι R) where
  carrier := modelIdeal R (augFaces K)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' a _ hb := mul_mem_modelIdeal (x := a)
    (fun _ τ h hσ => augFaces_down _ hσ τ h) (Or.inr hb)

variable {R K} in
theorem mem_faceModelIdeal {x : KoszulModel ι R} :
    x ∈ faceModelIdeal R K ↔ x ∈ modelIdeal R (augFaces K) := Iff.rfl

instance : (faceModelIdeal R K).IsTwoSided := ⟨fun b ha => mul_mem_modelIdeal (y := b)
  (fun _ τ h hσ => augFaces_down _ hσ τ h) (Or.inl ha)⟩

/-- **The finite differential graded algebra `R*(K)`.** -/
abbrev FaceModel : Type _ := KoszulModel ι R ⧸ faceModelIdeal R K

variable [Fintype ι]

/-- The differential algebra `R*(K)`. -/
def faceModelDG : DGData R (FaceModel R K) :=
  (koszulDG R (SquarefreeAlgebra.gen R)).quotient (faceModelIdeal R K)
    (fun _ ha => modelD_mem_modelIdeal (fun _ τ h hσ => augFaces_down _ hσ τ h) ha)
    (fun a ha α ρ hρ h => by
      have h' : (koszulDG R (SquarefreeAlgebra.gen R)).ε a α ρ = ((-1 : ℤ) ^ #α) • a α ρ := by
        rw [koszulDG_ε, extEps_apply]
        have : ((-1 : SquarefreeAlgebra ι R) ^ #α * a α) = ((-1 : ℤ) ^ #α) • a α := by
          rw [zsmul_eq_mul]
          push_cast
          rfl
        rw [this, zsmul_squarefree_apply, zsmul_eq_mul]
      rw [h', ha α ρ hρ h, smul_zero])

theorem faceModelDG_d_mk (a : KoszulModel ι R) : (faceModelDG R K).d
    (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk (faceModelIdeal R K) (modelD a) := rfl

end Model

/-! ### The ring isomorphism -/

variable (R : Type) [CommRing R] {ι : Type} [Fintype ι] [LinearOrder ι]
  (K : PreAbstractSimplicialComplex ι)

variable {R K} in
theorem mk_mem_cocycles {a : KoszulModel ι R} :
    Ideal.Quotient.mk (faceModelIdeal R K) a ∈ (faceModelDG R K).cocycles ↔
      a ∈ modelCocycles R K := by
  rw [DGData.mem_cocycles, faceModelDG_d_mk, Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- The lift of a cocycle to the model. -/
def cocycleLift (x : (faceModelDG R K).cocycles) : modelCocycles R K :=
  ⟨(Ideal.Quotient.mk_surjective x.1).choose, mk_mem_cocycles.mp
    ((Ideal.Quotient.mk_surjective x.1).choose_spec.symm ▸ x.2)⟩

theorem mk_cocycleLift (x : (faceModelDG R K).cocycles) :
    Ideal.Quotient.mk (faceModelIdeal R K) (cocycleLift R K x).1 = x.1 :=
  (Ideal.Quotient.mk_surjective x.1).choose_spec

variable {R K} in
theorem modelClass_congr {a b : modelCocycles R K} (h : Ideal.Quotient.mk (faceModelIdeal R K) a.1 =
    Ideal.Quotient.mk (faceModelIdeal R K) b.1) : modelClass R K a = modelClass R K b := by
  rw [← sub_eq_zero, ← map_sub]
  refine (modelClass_eq_zero_iff _).mpr ⟨0, ?_⟩
  rw [map_zero, zero_sub]
  exact Submodule.neg_mem _ (Ideal.Quotient.eq.mp h)

/-- The class of a cocycle of `R*(K)` in the cohomology ring of the complement. -/
def faceModelClass : (faceModelDG R K).cocycles →ₐ[R] CohomologyRing R (Complement K) :=
  AlgHom.ofLinearMap
    { toFun := fun x => modelClass R K (cocycleLift R K x)
      map_add' := fun x y => by
        rw [← map_add]
        refine modelClass_congr ?_
        rw [mk_cocycleLift, Submodule.coe_add, map_add, mk_cocycleLift, mk_cocycleLift]
        rfl
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← map_smul]
        refine modelClass_congr ?_
        rw [mk_cocycleLift]
        change r • x.1 = r • Ideal.Quotient.mk (faceModelIdeal R K) (cocycleLift R K x).1
        rw [mk_cocycleLift] }
    (by
      have h : (1 : KoszulModel ι R) ∈ modelCocycles R K :=
        mk_mem_cocycles.mp (one_mem (faceModelDG R K).cocycles)
      refine Eq.trans (modelClass_congr (b := ⟨1, h⟩) ?_) (modelClass_eq h represents_one)
      rw [mk_cocycleLift]
      rfl)
    (fun x y => by
      refine Eq.trans (modelClass_congr ?_) (modelClass_mul _ _)
      rw [mk_cocycleLift, map_mul, mk_cocycleLift, mk_cocycleLift]
      rfl)

variable {R K} in
theorem faceModelClass_mk {a : KoszulModel ι R} (ha : a ∈ modelCocycles R K) :
    faceModelClass R K ⟨Ideal.Quotient.mk _ a, mk_mem_cocycles.mpr ha⟩ = modelClass R K ⟨a, ha⟩ :=
  modelClass_congr (mk_cocycleLift R K _)

/-- **The cohomology ring of `R*(K)` is the cohomology ring of the complement of the coordinate
subspaces** for the nonfaces of `K`, over every commutative ring `R`. -/
def faceModelComplementEquiv :
    (faceModelDG R K).Cohomology ≃ₐ[R] CohomologyRing R (Complement K) :=
  (faceModelDG R K).lift (faceModelClass R K)
    (fun x => by
      refine (modelClass_eq_zero_iff _).trans ⟨?_, ?_⟩
      · rintro ⟨y, hy⟩
        refine ⟨Ideal.Quotient.mk _ y, ?_⟩
        rw [faceModelDG_d_mk, ← mk_cocycleLift R K x]
        exact Ideal.Quotient.eq.mpr hy
      · rintro ⟨y, hy⟩
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [faceModelDG_d_mk, ← mk_cocycleLift R K x] at hy
        exact ⟨y, Ideal.Quotient.eq.mp hy⟩)
    (fun c => by
      obtain ⟨a, rfl⟩ := exists_modelClass_eq c
      exact ⟨_, faceModelClass_mk a.2⟩)

/-- The restriction from the complement to the moment-angle complex. -/
def complementRestrictEquiv : CohomologyRing R (Complement K) ≃ₐ[R]
    CohomologyRing R (TopCat.of (momentAngleComplex K)) :=
  AlgEquiv.ofBijective _ (bijective_ringPull_complement (R := R) (K := K))

/-- **The cohomology ring of the moment-angle complex** `Z_K` is the cohomology ring of the finite
differential graded algebra `R*(K)`, over every commutative ring `R`
(I. V. Baskakov, V. M. Buchstaber and T. E. Panov, 2004). -/
def faceModelCohomologyEquiv : (faceModelDG R K).Cohomology ≃ₐ[R]
    CohomologyRing R (TopCat.of (momentAngleComplex K)) :=
  (faceModelComplementEquiv R K).trans (complementRestrictEquiv R K)

end TopComb.MomentAngleTor
