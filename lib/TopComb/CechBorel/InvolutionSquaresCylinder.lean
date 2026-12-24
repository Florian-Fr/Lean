module

public import TopComb.Cech.Gysin
public import TopComb.Cech.MappingCylinderSequence
public import TopComb.CechBorel.DualitySpheres
public import TopComb.CechBorel.Ranks
public import TopComb.CechBorel.SquaresCech

/-!
# The mapping cylinder of a map between spheres, relative to its source

Let `f : S → Y` be a map of compact Hausdorff spaces with mapping cylinder `M`, and identify `S`
with the face `{0} × S` of `M`.

* `Cech.exact_cylinder₁`, `Cech.exact_cylinder₂`, `Cech.exact_cylinder₃`: the exact sequence
  `Ȟⁿ(M, S) → Ȟⁿ(Y) → Ȟⁿ(S) → Ȟⁿ⁺¹(M, S) → Ȟⁿ⁺¹(Y)`, where the map in the middle is `f^*`;
* `Cech.sq_eq_zero_of_subsingleton`: a Steenrod square on `Ȟⁿ⁺¹(X, A; ℤ₂)` is zero if
  `Ȟⁿ⁺¹(X; ℤ₂) = 0` and the square on `Ȟⁿ(A; ℤ₂)` has values in the group zero;
* `Cech.finrank_cylinder_le`: if `S` and `Y` are homeomorphic to the unit spheres of `ℝᵉ` and
  `ℝ^{e'}`, then `dim Ȟⁱ(M, S; ℤ₂)` is at most one for `i = e` and at most one for `i = e' - 1`, or
  at most two if these degrees are equal, and zero otherwise. The empty sphere `e = 0` is allowed.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Module Set
open TauCeti TauCeti.MappingCylinder

namespace TopComb.Cech

universe u v

section Sequence

variable {S Y : Type u} [TopologicalSpace S] [TopologicalSpace Y] (f : C(S, Y))
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- The map `Ȟⁿ(M, S) → Ȟⁿ(Y)`, the restriction to the base of the mapping cylinder. -/
def cylinderBase : cohomology PUnit.{1} (MappingCylinder f) (range (incl f)) M n ⟶
    cohomology PUnit.{1} Y ∅ M n :=
  cohomologyMapOfSubset PUnit.{1} .rel (empty_subset _) M n ≫
    cohomologyMap .rel M n (mkBase f).continuous (punit_equivariant _) (empty_subset _)

variable [T2Space S] [ParacompactSpace S] [T2Space Y] [ParacompactSpace Y]

/-- The homeomorphism of `S` with the face `{0} × S` of the mapping cylinder. -/
def faceHomeomorph : S ≃ₜ range (incl f) :=
  (isClosedEmbedding_incl (f := f)).isEmbedding.toHomeomorph

/-- **The connecting map** `Ȟⁿ(S) → Ȟⁿ⁺¹(M, S)` of the mapping cylinder. -/
def cylinderConnecting : cohomology PUnit.{1} S ∅ M n ⟶
    cohomology PUnit.{1} (MappingCylinder f) (range (incl f)) M (n + 1) :=
  cohomologyMap .rel M n (faceHomeomorph f).symm.continuous (punit_equivariant _)
    (empty_subset _) ≫ closedConnecting (range (incl f)) M n isClosedEmbedding_incl.isClosed_range

omit [T2Space S] [ParacompactSpace S] [T2Space Y] [ParacompactSpace Y] in
theorem bijective_faceHomeomorph_symm : Function.Bijective (cohomologyMap .rel M n
    (faceHomeomorph f).symm.continuous (punit_equivariant _) (empty_subset (_ ⁻¹' ∅))).hom :=
  (cohomologyIsoOfHomeomorph .rel M n (faceHomeomorph f).symm
    (A := (∅ : Set (range (incl f)))) (B := (∅ : Set S)) rfl).toLinearEquiv.bijective

theorem bijective_mkBase : Function.Bijective (cohomologyMap .rel M n
    (mkBase f).continuous (punit_equivariant _) (empty_subset (_ ⁻¹' ∅))).hom := by
  have h := isIso_cohomologyMap_of_retraction M (mkBase f) (proj f) proj_mkBase
    (deformation f).toHomotopy.symm n
  have e : cohomologyMap .rel M n (proj f).continuous (punit_equivariant _)
      (empty_subset (_ ⁻¹' ∅)) ≫ cohomologyMap .rel M n (mkBase f).continuous
        (punit_equivariant _) (empty_subset (_ ⁻¹' ∅)) = 𝟙 _ := by
    rw [← cohomologyMap_comp (mkBase f).continuous (punit_equivariant _) (proj f).continuous
      (punit_equivariant _) ((proj f).comp (mkBase f)).continuous (punit_equivariant _)
      (empty_subset _) (empty_subset _) (empty_subset _)]
    exact cohomologyMap_eq_id .rel M n _ _ (funext proj_mkBase) _
  have h' : IsIso (cohomologyMap .rel M n (mkBase f).continuous (punit_equivariant _)
      (empty_subset (_ ⁻¹' ∅))) := by
    rw [← IsIso.inv_eq_of_hom_inv_id e]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).1 h'

/-- The restriction to the face is the map `f^*`. -/
theorem restriction_face_eq (x : cohomology PUnit.{1} (MappingCylinder f) ∅ M n) :
    (cohomologyRestriction (range (incl f)) M n).hom x =
      (cohomologyMap .rel M n (faceHomeomorph f).symm.continuous (punit_equivariant _)
        (empty_subset _)).hom ((cohomologyMap .rel M n f.continuous (punit_equivariant _)
          (empty_subset _)).hom ((cohomologyMap .rel M n (mkBase f).continuous
            (punit_equivariant _) (empty_subset _)).hom x)) := by
  have h := isIso_cohomologyMap_of_retraction M (mkBase f) (proj f) proj_mkBase
    (deformation f).toHomotopy.symm n
  obtain ⟨y, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 h).2 x
  have e₁ := cohomologyMap_comp (k := .rel) (M := M) (n := n) (G := PUnit.{1})
    (A := (∅ : Set Y)) (B := (∅ : Set (MappingCylinder f))) (C := (∅ : Set Y))
    (mkBase f).continuous (punit_equivariant _) (proj f).continuous
    (punit_equivariant _) ((proj f).comp (mkBase f)).continuous (punit_equivariant _)
    (empty_subset _) (empty_subset _) (empty_subset _)
  rw [cohomologyMap_eq_id .rel M n _ _ (funext proj_mkBase) _] at e₁
  have e₁' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e₁) y
  have e₂ := cohomologyMap_comp (k := .rel) (M := M) (n := n) (G := PUnit.{1})
    (A := (∅ : Set (range (incl f)))) (B := (∅ : Set (MappingCylinder f))) (C := (∅ : Set Y))
    (continuous_subtype_val (p := (· ∈ range (incl f)))) (punit_equivariant _)
    (proj f).continuous (punit_equivariant _)
    ((proj f).continuous.comp continuous_subtype_val) (punit_equivariant _)
    (empty_subset _) (empty_subset _) (empty_subset _)
  have e₃ := cohomologyMap_comp (k := .rel) (M := M) (n := n) (G := PUnit.{1})
    (A := (∅ : Set (range (incl f)))) (B := (∅ : Set S)) (C := (∅ : Set Y))
    (faceHomeomorph f).symm.continuous (punit_equivariant _)
    f.continuous (punit_equivariant _)
    (f.continuous.comp (faceHomeomorph f).symm.continuous) (punit_equivariant _)
    (empty_subset _) (empty_subset _) (empty_subset _)
  have hfun : (proj f ∘ Subtype.val : range (incl f) → Y) = f ∘ (faceHomeomorph f).symm := by
    funext a
    obtain ⟨s, rfl⟩ := (faceHomeomorph f).surjective a
    rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply]
    change proj f (incl f s) = _
    rw [incl_apply, proj_mkCyl]
  have e₄ : ∀ {g g' : range (incl f) → Y} (_ : g = g') (hg : Continuous g) (hg' : Continuous g'),
      cohomologyMap (G := PUnit.{1}) .rel M n hg (punit_equivariant g) (empty_subset (g ⁻¹' ∅)) =
        cohomologyMap .rel M n hg' (punit_equivariant g') (empty_subset _) := by
    rintro g _ rfl _ _
    rfl
  have e₅ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e₂.symm.trans ((e₄ hfun _ _).trans
    e₃))) y
  exact e₅.trans (congrArg (fun z => (cohomologyMap .rel M n (faceHomeomorph f).symm.continuous
    (punit_equivariant _) (empty_subset _)).hom ((cohomologyMap .rel M n f.continuous
      (punit_equivariant _) (empty_subset (f ⁻¹' ∅))).hom z)) e₁')

/-- **The exact sequence of the mapping cylinder** at `Ȟⁿ(Y)`. -/
theorem exact_cylinder₁ : Function.Exact (cylinderBase f M n).hom
    (cohomologyMap .rel M n f.continuous (punit_equivariant _) (empty_subset (f ⁻¹' ∅))).hom := by
  intro y
  obtain ⟨x, rfl⟩ := (bijective_mkBase f M n).2 y
  have h := exact_closedPair₁ (range (incl f)) M n isClosedEmbedding_incl.isClosed_range x
  rw [restriction_face_eq] at h
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := h.1 ((congrArg _ h0).trans (map_zero _))
    exact ⟨z, congrArg _ hz⟩
  · rintro ⟨z, hz⟩
    have hz' := h.2 ⟨z, (bijective_mkBase f M n).1 hz⟩
    exact (bijective_faceHomeomorph_symm f M n).1 (hz'.trans (map_zero _).symm)

/-- **The exact sequence of the mapping cylinder** at `Ȟⁿ(S)`. -/
theorem exact_cylinder₂ : Function.Exact
    (cohomologyMap .rel M n f.continuous (punit_equivariant _) (empty_subset (f ⁻¹' ∅))).hom
    (cylinderConnecting f M n).hom := by
  intro s
  have h := exact_closedPair₂ (range (incl f)) M n isClosedEmbedding_incl.isClosed_range
    ((cohomologyMap .rel M n (faceHomeomorph f).symm.continuous (punit_equivariant _)
        (empty_subset _)).hom s)
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    rw [restriction_face_eq] at hx
    exact ⟨_, (bijective_faceHomeomorph_symm f M n).1 hx⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (bijective_mkBase f M n).2 y
    exact ⟨x, restriction_face_eq f M n x⟩

/-- **The exact sequence of the mapping cylinder** at `Ȟⁿ⁺¹(M, S)`. -/
theorem exact_cylinder₃ : Function.Exact (cylinderConnecting f M n).hom
    (cylinderBase f M (n + 1)).hom := by
  intro z
  have h := exact_closedPair₃ (range (incl f)) M n isClosedEmbedding_incl.isClosed_range z
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h.1 ((bijective_mkBase f M (n + 1)).1 (h0.trans (map_zero _).symm))
    obtain ⟨s, rfl⟩ := (bijective_faceHomeomorph_symm f M n).2 a
    exact ⟨s, ha⟩
  · rintro ⟨s, rfl⟩
    exact (congrArg (cohomologyMap .rel M (n + 1) (mkBase f).continuous (punit_equivariant _)
      (empty_subset _)).hom (h.2 ⟨_, rfl⟩)).trans (map_zero _)

/-- **The exact sequence of the mapping cylinder** starts with an injective map
`Ȟ⁰(M, S) → Ȟ⁰(Y)`. -/
theorem injective_cylinderBase_zero : Function.Injective (cylinderBase f M 0).hom :=
  (bijective_mkBase f M 0).1.comp
    (injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel (empty_subset _) M)

end Sequence

section Stability

/-- **Vanishing of squares by stability**: let `A` be closed in the Hausdorff space `X`. If
`Ȟⁿ⁺¹(X; ℤ₂) = 0` and `Ȟⁱ⁺ⁿ(A; ℤ₂) = 0`, then `Sqⁱ` is zero on `Ȟⁿ⁺¹(X, A; ℤ₂)`, because all these
classes are images of classes of `Ȟⁿ(A; ℤ₂)` under the connecting map. -/
theorem sq_eq_zero_of_subsingleton {X : Type u} [TopologicalSpace X] [T2Space X] {A : Set X}
    (hA : IsClosed A) {i n m : ℕ} (h : i + (n + 1) = m + 1)
    (h₁ : Subsingleton (cohomology PUnit.{1} X ∅ (fieldCoeff.{0, u} (ZMod 2)) (n + 1)))
    (h₂ : Subsingleton (cohomology PUnit.{1} A ∅ (fieldCoeff.{0, u} (ZMod 2)) m)) :
    sq A i (n + 1) (m + 1) h = 0 := by
  have hA' : ∀ g : PUnit.{1}, @HSMul.hSMul PUnit.{1} (Set X) (Set X)
      (@instHSMul PUnit.{1} (Set X) Set.smulSet) g A ⊆ A := fun g => by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  let A' : SubMulAction PUnit.{1} X := ⟨A, fun _ {_} hx => hx⟩
  have : ContinuousConstSMul PUnit.{1} X := ⟨fun _ => continuous_id⟩
  have h₃ : Subsingleton (CechBorel.cohomologyIn (G := PUnit.{1}) A ∅
      (CechBorel.twoCoeff.{u} PUnit.{1}) m) := by
    have e := (ConcreteCategory.isIso_iff_bijective _).1 (CechBorel.isIso_restrictSubspace A'
      hA ∅ (empty_subset _) (CechBorel.twoCoeff.{u} PUnit.{1}) m)
    have e' := (CechBorel.trivialGroupIso (∅ : Set A) (fieldCoeff.{0, u} (ZMod 2))
      m).toLinearEquiv.injective
    exact ⟨fun x y => e.1 (e' (@Subsingleton.elim _ h₂ _ _))⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨z, rfl⟩ := exists_trivialGroupIso_eq x
  rw [← trivialGroupIso_sq_apply]
  have h₄ : (CechBorel.cohomologyInRestrict (CechBorel.twoCoeff.{u} PUnit.{1}) (n + 1)
      (subset_refl univ) (empty_subset A)).hom z = 0 :=
    (CechBorel.trivialGroupIso (∅ : Set X) (fieldCoeff.{0, u} (ZMod 2))
      (n + 1)).toLinearEquiv.injective (@Subsingleton.elim _ h₁ _ _)
  obtain ⟨a, rfl⟩ := (CechBorel.exact_pair₁ (CechBorel.twoCoeff.{u} PUnit.{1}) hA' n z).1 h₄
  have h₅ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (CechBorel.sq_connecting
    (subset_univ A) (empty_subset A) hA' i n m (by omega) h)) a
  refine (congrArg _ (h₅.symm.trans ?_)).trans (map_zero _)
  have h₆ : (CechBorel.sq A ∅ i n m (by omega)).hom a = 0 := @Subsingleton.elim _ h₃ _ _
  exact (congrArg (CechBorel.cohomologyInConnecting (CechBorel.twoCoeff.{u} PUnit.{1})
    (subset_univ A) (empty_subset A) hA' m).hom h₆).trans (map_zero _)

end Stability

section Ranks

/-- The dimension of `Ȟⁱ` of the unit sphere of `ℝᵉ`; the sphere is empty for `e = 0`. -/
def sphereRank (e i : ℕ) : ℕ :=
  if e = 0 then 0 else (if i = 0 then 1 else 0) + if i + 1 = e then 1 else 0

theorem finrank_sphere {S : Type} [TopologicalSpace S] {e : ℕ}
    (h : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin e)) 1) (i : ℕ) :
    FiniteDimensional (ZMod 2) (PairGroup (ZMod 2) S ∅ i) ∧
      finrank (ZMod 2) (PairGroup (ZMod 2) S ∅ i) = sphereRank e i := by
  let ε : PairGroup (ZMod 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin e)) 1) ∅ i ≃ₗ[ZMod 2]
      PairGroup (ZMod 2) S ∅ i :=
    (cohomologyIsoOfHomeomorph .rel (fieldCoeff.{0, 0} (ZMod 2)) i h
      (A := (∅ : Set S)) (B := ∅) rfl).toLinearEquiv
  rcases e with - | e
  · have h0 : IsEmpty S := ⟨fun x => by
      have h1 := mem_sphere_zero_iff_norm.1 (h x).2
      rw [Subsingleton.elim ((h x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :
        EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h1
      exact zero_ne_one h1⟩
    have : Subsingleton (PairGroup (ZMod 2) S ∅ i) :=
      subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) ∅ .rel (fieldCoeff.{0, 0} (ZMod 2)) i
    exact ⟨inferInstance, finrank_zero_of_subsingleton⟩
  · obtain ⟨s, hs, -⟩ := hasSphereBasis_sphere 2 e
    have h1 := finrank_of_homogeneous_basis (d := ![0, e]) (fun j => by
      fin_cases j
      · exact degreePart_of_same (R := ZMod 2) (V := CohomologyGroup (ZMod 2) _) 0
          (one PUnit.{1} _ (ZMod 2))
      · exact degreePart_of_same (R := ZMod 2) e s) hs i
    have := h1.1
    refine ⟨Module.Finite.equiv ε, ε.finrank_eq.symm.trans (h1.2.trans ?_)⟩
    rw [Fin.sum_univ_two, sphereRank, ite_eq_right (Nat.succ_ne_zero e)]
    simp only [Matrix.cons_val, eq_comm (a := 0), eq_comm (a := e), Nat.succ.injEq]

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y] [T2Space S] [ParacompactSpace S]
  [T2Space Y] [ParacompactSpace Y] (f : C(S, Y)) {e e' : ℕ}
  (hS : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin e)) 1)
  (hY : Y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin e')) 1)

include hS hY in
/-- **The cohomology of the mapping cylinder of a map between spheres relative to the source**: its
dimension in the degree `i` is at most the number of the equations `i = e`, `i + 1 = e'` that hold,
where `S` and `Y` are the unit spheres of `ℝᵉ` and `ℝ^{e'}`. -/
theorem finrank_cylinder_le (i : ℕ) :
    FiniteDimensional (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder f) (range (incl f)) i) ∧
      finrank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder f) (range (incl f)) i) ≤
        (if i = e then 1 else 0) + if i + 1 = e' then 1 else 0 := by
  have hs := finrank_sphere hS
  have hy := finrank_sphere hY
  have := fun i => (hs i).1
  have := fun i => (hy i).1
  have he : e' = 0 → e = 0 := fun h => by
    subst h
    by_contra h0
    have h1 := (hs 0).2
    have h2 : IsEmpty S := ⟨fun x => by
      have h1 := mem_sphere_zero_iff_norm.1 (hY (f x)).2
      rw [Subsingleton.elim ((hY (f x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :
        EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h1
      exact zero_ne_one h1⟩
    have h3 : Subsingleton (PairGroup (ZMod 2) S ∅ 0) :=
      subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) ∅ .rel (fieldCoeff.{0, 0} (ZMod 2)) 0
    rw [finrank_zero_of_subsingleton, sphereRank, ite_eq_right h0, ite_eq_left rfl] at h1
    omega
  -- the map `f^*` in degree zero is not zero for nonempty `S`
  let φ : ∀ i, PairGroup (ZMod 2) Y ∅ i →ₗ[ZMod 2] PairGroup (ZMod 2) S ∅ i := fun i =>
    (cohomologyMap .rel (fieldCoeff.{0, 0} (ZMod 2)) i f.continuous (punit_equivariant _)
      (empty_subset (f ⁻¹' ∅))).hom
  have hφ : e ≠ 0 → 1 ≤ finrank (ZMod 2) (LinearMap.range (φ 0)) := fun h0 => by
    have hne : Nonempty S := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      exact ⟨hS.symm ⟨EuclideanSpace.single 0 1, by simp⟩⟩
    have h1 : one PUnit.{1} S (ZMod 2) ∈ LinearMap.range (φ 0) :=
      ⟨one PUnit.{1} Y (ZMod 2), groupMap_one f.continuous⟩
    have : Nontrivial (LinearMap.range (φ 0)) :=
      ⟨⟨_, h1⟩, 0, fun h => one_ne_zero_of_nonempty (k := ZMod 2) (Y := S)
        (congrArg Subtype.val h)⟩
    exact Module.finrank_pos
  rcases i with - | i
  · have hinj := injective_cylinderBase_zero f (fieldCoeff.{0, 0} (ZMod 2))
    have hle : LinearMap.range (cylinderBase f (fieldCoeff.{0, 0} (ZMod 2)) 0).hom ≤
        LinearMap.ker (φ 0) := by
      rintro _ ⟨x, rfl⟩
      exact (exact_cylinder₁ f (fieldCoeff.{0, 0} (ZMod 2)) 0 _).2 ⟨x, rfl⟩
    refine ⟨Module.Finite.of_injective _ hinj, ?_⟩
    have h1 : finrank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder f) (range (incl f)) 0) ≤
        finrank (ZMod 2) (LinearMap.ker (φ 0)) :=
      (LinearMap.finrank_range_of_inj hinj).symm.le.trans (Submodule.finrank_mono hle)
    have h2 : finrank (ZMod 2) (LinearMap.range (φ 0)) + finrank (ZMod 2) (LinearMap.ker (φ 0)) =
        sphereRank e' 0 := (φ 0).finrank_range_add_finrank_ker.trans (hy 0).2
    rw [sphereRank] at h2
    by_cases h0 : e = 0
    · split_ifs at h2 ⊢ <;> omega
    · have := hφ h0
      split_ifs at h2 ⊢ <;> omega
  · have hex := exact_cylinder₃ f (fieldCoeff.{0, 0} (ZMod 2)) i
    have hex₂ := exact_cylinder₂ f (fieldCoeff.{0, 0} (ZMod 2)) i
    obtain ⟨hfin, -, -⟩ := CechBorel.finrank_le_of_exact hex
    refine ⟨hfin, ?_⟩
    let δ : PairGroup (ZMod 2) S ∅ i →ₗ[ZMod 2]
        PairGroup (ZMod 2) (MappingCylinder f) (range (incl f)) (i + 1) :=
      (cylinderConnecting f (fieldCoeff.{0, 0} (ZMod 2)) i).hom
    let β : PairGroup (ZMod 2) (MappingCylinder f) (range (incl f)) (i + 1) →ₗ[ZMod 2]
        PairGroup (ZMod 2) Y ∅ (i + 1) :=
      (cylinderBase f (fieldCoeff.{0, 0} (ZMod 2)) (i + 1)).hom
    have h3 : LinearMap.ker β = LinearMap.range δ := hex.linearMap_ker_eq
    have h4 : LinearMap.ker δ = LinearMap.range (φ i) := hex₂.linearMap_ker_eq
    have h1 : finrank (ZMod 2) (LinearMap.range β) + finrank (ZMod 2) (LinearMap.range δ) =
        finrank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder f) (range (incl f)) (i + 1)) :=
      h3 ▸ β.finrank_range_add_finrank_ker
    have h2 : finrank (ZMod 2) (LinearMap.range δ) + finrank (ZMod 2) (LinearMap.range (φ i)) =
        sphereRank e i := h4 ▸ δ.finrank_range_add_finrank_ker.trans (hs i).2
    have h5 : finrank (ZMod 2) (LinearMap.range β) ≤ sphereRank e' (i + 1) :=
      (Submodule.finrank_le (LinearMap.range β)).trans (hy (i + 1)).2.le
    rw [sphereRank] at h2 h5
    generalize finrank (ZMod 2) (LinearMap.range β) = x at h1 h5
    generalize finrank (ZMod 2) (LinearMap.range δ) = y at h1 h2
    rcases i with - | i
    · by_cases h0 : e = 0
      · split_ifs at h2 h5 ⊢ <;> first | contradiction | omega
      · have := hφ h0
        split_ifs at h2 h5 ⊢ <;> first | contradiction | omega
    · split_ifs at h2 h5 ⊢ <;> first | contradiction | omega

end Ranks

end TopComb.Cech
