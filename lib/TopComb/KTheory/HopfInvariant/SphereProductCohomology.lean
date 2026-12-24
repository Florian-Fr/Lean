module

public import TopComb.Cech.InvolutionParity.CoefficientSequence
public import TopComb.Cech.ManifoldSingularIso
public import TopComb.CechBorel.DualitySpheres
public import TopComb.LensSpace.MapDegree
public import TopComb.TransformationGroups.BrieskornRoundSphere

/-!
# The integral cohomology of the product of two unit spheres of the same dimension

Let `S = Sⁿ` be the unit sphere of `ℝⁿ⁺¹`, `n ≥ 2`.

* `TopComb.KTheory.groupMap_eq_sphereDegree_smul`: a map `f : S → S` acts on the integral Čech
  cohomology group `Ȟⁿ(S; ℤ)` as multiplication by its degree `ContinuousMap.sphereDegree`.
* `TopComb.KTheory.algHom_ext_of_surjective_crossMap`: a homomorphism on the ring
  `Ȟ^*(S × S; ℤ)` is determined by its values on the classes `pr₁^* u` and `pr₂^* u`,
  `u ∈ Ȟⁿ(S; ℤ)`.
* `TopComb.KTheory.groupMap_sphereProduct`: for a map `h : S × S → S` and `u ∈ Ȟⁿ(S; ℤ)`,
  `h^* u = d₁ pr₁^* u + d₂ pr₂^* u`, where `d₁` and `d₂` are the degrees of `h(·, s)` and
  `h(s, ·)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Metric Module Set TensorProduct DirectSum

namespace TopComb.KTheory

open TopComb.Cech

/-- The unit sphere of `ℝⁿ⁺¹`. -/
local notation "𝕊" n:max => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

variable {n : ℕ}

section Degree

/-- The comparison of the integral Čech cohomology of a space with its singular cohomology. -/
def cechToIntegral (X : Type) [TopologicalSpace X] (n : ℕ) :
    CohomologyGroup ℤ X n →ₗ[ℤ] integralCohomology X n :=
  (coefficientMap (G := PUnit.{1}) .rel (∅ : Set X)
      (LinearEquiv.toModuleIso (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ)).hom n ≫
    cechToSingular (TopCat.of X) ℤ (ModuleCat.of ℤ ℤ) n).hom

theorem cechToIntegral_groupMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (u : CohomologyGroup ℤ Y n) :
    cechToIntegral X n (groupMap f.continuous n u) =
      integralPullback f n (cechToIntegral Y n u) := by
  have h₁ := cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel) (n := n)
    (g := (LinearEquiv.toModuleIso (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ)).hom)
    f.continuous (fun _ _ => rfl) (empty_subset (f ⁻¹' (∅ : Set Y)))
  have h₂ := cechMap_comp_cechToSingular ℤ (ModuleCat.of ℤ ℤ) n (TopCat.ofHom f)
  have h := (congrArg (· ≫ cechToSingular (TopCat.of X) ℤ (ModuleCat.of ℤ ℤ) n) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm))
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((Category.assoc _ _ _).symm.trans h)) u

theorem cechToIntegral_sphere_injective (q : ℕ) :
    Function.Injective (cechToIntegral (𝕊 n) q) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have h₁ : IsIso (cechToSingular (TopCat.of (𝕊 n)) ℤ (ModuleCat.of ℤ ℤ) q) :=
    isIso_cechToSingular_of_chartedSpace ℤ (ModuleCat.of ℤ ℤ) (EuclideanSpace ℝ (Fin n)) q
  have h₂ : Function.Injective (cechToSingular (TopCat.of (𝕊 n)) ℤ (ModuleCat.of ℤ ℤ) q).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  let e := LinearEquiv.toModuleIso (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ)
  have h₃ : coefficientMap (G := PUnit.{1}) .rel (∅ : Set (𝕊 n)) e.hom q ≫
      coefficientMap (G := PUnit.{1}) .rel (∅ : Set (𝕊 n)) e.inv q = 𝟙 _ := by
    rw [← coefficientMap_comp, e.hom_inv_id, ← one_smul ℕ (𝟙 _), coefficientMap_nsmul_id, one_smul]
  exact h₂.comp (Function.LeftInverse.injective fun x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₃) x)

/-- **The degree of a map of spheres in Čech cohomology**: a map `f : Sⁿ → Sⁿ`, `n ≥ 2`, acts on
`Ȟⁿ(Sⁿ; ℤ)` as multiplication by its degree. -/
theorem groupMap_eq_sphereDegree_smul (hn : 2 ≤ n) (f : C(𝕊 n, 𝕊 n))
    (u : CohomologyGroup ℤ (𝕊 n) n) : groupMap f.continuous n u = f.sphereDegree • u := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  apply cechToIntegral_sphere_injective
  rw [cechToIntegral_groupMap, map_zsmul]
  exact integralPullback_eq_sphereDegree_smul finrank_euclideanSpace_fin f _

end Degree

section Product

variable {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]

/-- The cross product of homogeneous classes. -/
theorem crossMap_of (i j : ℕ) (a : CohomologyGroup R Y i) (b : CohomologyGroup R Y j) :
    crossMap R Y (∅ : Set Y) (DirectSum.lof R ℕ _ i a ⊗ₜ DirectSum.lof R ℕ _ j b) =
      cohomologyRingMap (continuous_fst : Continuous (Prod.fst : Y × Y → Y))
          (.of (CohomologyGroup R Y) i a) *
        cohomologyRingMap (continuous_snd : Continuous (Prod.snd : Y × Y → Y))
          (.of (CohomologyGroup R Y) j b) := by
  refine (absLhMap_lof _ _ i j a b).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· * ·) (cohomologyRingMap_of continuous_fst i a)
    (cohomologyRingMap_of continuous_snd j b)).symm
  exact (of_mul_of_eq rfl _ _).symm

theorem of_smul_one (r : R) : DirectSum.of (CohomologyGroup R Y) 0 (r • one PUnit.{1} Y R) =
    r • (1 : CohomologyRing R Y) :=
  (map_smul (DirectSum.lof R ℕ (CohomologyGroup R Y) 0) r _).trans rfl

variable (h0 : Function.Surjective
    (LinearMap.toSpanSingleton R (CohomologyGroup R Y 0) (one PUnit.{1} Y R)))
  (hn : ∀ i, i ≠ 0 → i ≠ n → Subsingleton (CohomologyGroup R Y i))
  (hs : Function.Surjective (crossMap R Y (∅ : Set Y)))

include h0 hn hs

/-- Let `Ȟ⁰(Y; R) = R · 1` and `Ȟⁱ(Y; R) = 0` for `i ≠ 0, n`, and let the cross product for `Y × Y`
be onto. Then a homomorphism on `Ȟ^*(Y × Y; R)` is determined by its values on the classes
`pr₁^* u` and `pr₂^* u`, `u ∈ Ȟⁿ(Y; R)`. -/
theorem algHom_ext_of_surjective_crossMap {A : Type*} [Ring A] [Algebra R A]
    {φ ψ : CohomologyRing R (Y × Y) →ₐ[R] A}
    (h₁ : ∀ u, φ (.of _ n (groupMap (R := R) continuous_fst n u)) =
      ψ (.of _ n (groupMap (R := R) continuous_fst n u)))
    (h₂ : ∀ u, φ (.of _ n (groupMap (R := R) continuous_snd n u)) =
      ψ (.of _ n (groupMap (R := R) continuous_snd n u))) : φ = ψ := by
  have key (f : Y × Y → Y) (hf : Continuous f)
      (h : ∀ u, φ (.of _ n (groupMap (R := R) hf n u)) = ψ (.of _ n (groupMap (R := R) hf n u)))
      (i : ℕ) (a : CohomologyGroup R Y i) :
      φ (cohomologyRingMap hf (.of _ i a)) = ψ (cohomologyRingMap hf (.of _ i a)) := by
    by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨r, rfl⟩ := h0 a
      rw [LinearMap.toSpanSingleton_apply, of_smul_one, map_smul, map_one, map_smul, map_smul,
        map_one, map_one]
    by_cases hi : i = n
    · subst hi
      rw [cohomologyRingMap_of]
      exact h a
    have := hn i hi0 hi
    rw [Subsingleton.elim a 0, map_zero, map_zero, map_zero, map_zero]
  refine AlgHom.ext fun x => ?_
  obtain ⟨t, rfl⟩ := hs x
  refine LinearMap.congr_fun (f := φ.toLinearMap ∘ₗ crossMap R Y ∅)
    (g := ψ.toLinearMap ∘ₗ crossMap R Y ∅) (tensor_total_ext fun i j a b => ?_) t
  refine (congrArg φ (crossMap_of i j a b)).trans
    (Eq.trans ?_ (congrArg ψ (crossMap_of i j a b)).symm)
  rw [map_mul, map_mul, key _ _ h₁, key _ _ h₂]

/-- In the situation of `TopComb.KTheory.algHom_ext_of_surjective_crossMap`, the
classes of degree `n` of `Y × Y` are the sums `pr₁^* a + pr₂^* b`. -/
theorem exists_eq_add_of_surjective_crossMap (v : CohomologyGroup R (Y × Y) n) :
    ∃ a b : CohomologyGroup R Y n,
      v = groupMap (R := R) continuous_fst n a + groupMap (R := R) continuous_snd n b := by
  let P : Submodule R (CohomologyGroup R (Y × Y) n) :=
    LinearMap.range (groupMap (R := R) (continuous_fst : Continuous (Prod.fst : Y × Y → _)) n) ⊔
      LinearMap.range (groupMap (R := R) (continuous_snd : Continuous (Prod.snd : Y × Y → _)) n)
  suffices h : v ∈ P by
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩ := Submodule.mem_sup.1 h
    exact ⟨a, b, h.symm⟩
  obtain ⟨t, ht⟩ := hs (.of _ n v)
  have h : P.mkQ ∘ₗ DirectSum.component R ℕ (CohomologyGroup R (Y × Y)) n ∘ₗ
      crossMap R Y ∅ = 0 := tensor_total_ext fun i j a b => by
    refine (congrArg (fun z : CohomologyRing R (Y × Y) => P.mkQ (z n))
      (crossMap_of i j a b)).trans ((Submodule.Quotient.mk_eq_zero P).2 ?_)
    by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨r, rfl⟩ := h0 a
      rw [LinearMap.toSpanSingleton_apply, of_smul_one, map_smul, map_one, smul_one_mul]
      exact P.smul_mem r (Submodule.mem_sup_right ⟨_, (cohomologyRingMap_apply _ _ n).symm⟩)
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨r, rfl⟩ := h0 b
      rw [LinearMap.toSpanSingleton_apply, of_smul_one, map_smul, map_one, mul_smul_one]
      exact P.smul_mem r (Submodule.mem_sup_left ⟨_, (cohomologyRingMap_apply _ _ n).symm⟩)
    by_cases hi : i = n
    · rw [cohomologyRingMap_of, cohomologyRingMap_of, of_mul_of_eq rfl,
        DirectSum.of_eq_of_ne _ _ _ (by omega)]
      exact P.zero_mem
    have := hn i hi0 hi
    rw [Subsingleton.elim a 0, map_zero, map_zero, zero_mul]
    exact P.zero_mem
  refine (Submodule.Quotient.mk_eq_zero P).1 (Eq.trans ?_ (LinearMap.congr_fun h t))
  refine congrArg P.mkQ (Eq.trans ?_ (congrArg (fun z : CohomologyRing R _ => z n) ht).symm)
  exact (DirectSum.of_eq_same n v).symm

end Product

section Spheres

/-- The classes of degree `0` of a sphere are the integral multiples of `1`. -/
theorem surjective_smul_one_sphere (hn : n ≠ 0) : Function.Surjective
    (LinearMap.toSpanSingleton ℤ (CohomologyGroup ℤ (𝕊 n) 0) (one PUnit.{1} (𝕊 n) ℤ)) := by
  have h := isIntCohomologySphere_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) hn (by simp)
  exact (bijective_smul_one (R := ℤ) ((h.zeroEquiv hn).trans
    (LinearEquiv.funUnique (Fin 1) ℤ ℤ))).2

theorem subsingleton_sphere (hn : n ≠ 0) (i : ℕ) (h0 : i ≠ 0) (hi : i ≠ n) :
    Subsingleton (CohomologyGroup ℤ (𝕊 n) i) :=
  (isIntCohomologySphere_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) hn (by simp)).subsingleton
    h0 hi

theorem surjective_crossMap_sphere (hn : n ≠ 0) :
    Function.Surjective (crossMap ℤ (𝕊 n) (∅ : Set (𝕊 n))) := by
  have h := isIntCohomologySphere_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) hn (by simp)
  have (j : ℕ) : Module.Free ℤ (RelCohomology ℤ (𝕊 n) ∅ j) := .of_equiv (h j).some.symm
  exact (bijective_crossMap_sphere ℤ (n + 1) isClosed_empty).2

/-- The restrictions of a class `pr₁^* a + pr₂^* b` to the axes `Sⁿ × {s}` and `{s} × Sⁿ` are `a`
and `b`. -/
theorem groupMap_axes (hn : 2 ≤ n) (s : 𝕊 n) (a b : CohomologyGroup ℤ (𝕊 n) n) :
    groupMap ((ContinuousMap.id (𝕊 n)).prodMk (.const _ s)).continuous n
        (groupMap (R := ℤ) continuous_fst n a + groupMap (R := ℤ) continuous_snd n b) = a ∧
      groupMap ((ContinuousMap.const (𝕊 n) s).prodMk (.id _)).continuous n
        (groupMap (R := ℤ) continuous_fst n a + groupMap (R := ℤ) continuous_snd n b) = b := by
  have hc (v : CohomologyGroup ℤ (𝕊 n) n) :
      groupMap (ContinuousMap.const (𝕊 n) s).continuous n v = 0 := by
    rw [groupMap_eq_sphereDegree_smul hn, ContinuousMap.sphereDegree_const, zero_smul]
  let i₁ : C(𝕊 n, 𝕊 n × 𝕊 n) := (ContinuousMap.id (𝕊 n)).prodMk (.const _ s)
  let i₂ : C(𝕊 n, 𝕊 n × 𝕊 n) := (ContinuousMap.const (𝕊 n) s).prodMk (.id _)
  have h₁₁ : groupMap i₁.continuous n (groupMap (R := ℤ) continuous_fst n a) = a :=
    (groupMap_comp i₁.continuous continuous_fst continuous_id a).symm.trans (groupMap_id _ a)
  have h₁₂ : groupMap i₁.continuous n (groupMap (R := ℤ) continuous_snd n b) = 0 :=
    (groupMap_comp i₁.continuous continuous_snd (ContinuousMap.const (𝕊 n) s).continuous
      b).symm.trans (hc b)
  have h₂₁ : groupMap i₂.continuous n (groupMap (R := ℤ) continuous_fst n a) = 0 :=
    (groupMap_comp i₂.continuous continuous_fst (ContinuousMap.const (𝕊 n) s).continuous
      a).symm.trans (hc a)
  have h₂₂ : groupMap i₂.continuous n (groupMap (R := ℤ) continuous_snd n b) = b :=
    (groupMap_comp i₂.continuous continuous_snd continuous_id b).symm.trans (groupMap_id _ b)
  exact ⟨by rw [map_add, h₁₁, h₁₂, add_zero], by rw [map_add, h₂₁, h₂₂, zero_add]⟩

/-- **The action of a map `Sⁿ × Sⁿ → Sⁿ` on cohomology**, `n ≥ 2`: for a map `h` and a class
`u ∈ Ȟⁿ(Sⁿ; ℤ)`, `h^* u = d₁ pr₁^* u + d₂ pr₂^* u`, where `d₁` and `d₂` are the degrees of `h(·, s)`
and `h(s, ·)` for a point `s`. -/
theorem groupMap_sphereProduct (hn : 2 ≤ n) (h : C(𝕊 n × 𝕊 n, 𝕊 n)) (s : 𝕊 n)
    (u : CohomologyGroup ℤ (𝕊 n) n) :
    groupMap h.continuous n u =
      (h.comp ((ContinuousMap.id _).prodMk (.const _ s))).sphereDegree •
          groupMap (R := ℤ) continuous_fst n u +
        (h.comp ((ContinuousMap.const _ s).prodMk (.id _))).sphereDegree •
          groupMap (R := ℤ) continuous_snd n u := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨a, b, e⟩ := exists_eq_add_of_surjective_crossMap (surjective_smul_one_sphere hn0)
    (subsingleton_sphere hn0) (surjective_crossMap_sphere hn0) (groupMap h.continuous n u)
  have h₁ : (h.comp ((ContinuousMap.id _).prodMk (.const _ s))).sphereDegree • u = a := by
    rw [← groupMap_eq_sphereDegree_smul hn]
    refine (groupMap_comp (ContinuousMap.continuous _) h.continuous _ u).trans ?_
    rw [e, (groupMap_axes hn s a b).1]
  have h₂ : (h.comp ((ContinuousMap.const _ s).prodMk (.id _))).sphereDegree • u = b := by
    rw [← groupMap_eq_sphereDegree_smul hn]
    refine (groupMap_comp (ContinuousMap.continuous _) h.continuous _ u).trans ?_
    rw [e, (groupMap_axes hn s a b).2]
  rw [e, ← h₁, ← h₂, map_zsmul, map_zsmul]

/-- The group `Ȟⁿ(Sⁿ; ℤ)`, `n > 0`, is torsion-free. -/
theorem eq_zero_or_eq_zero_of_zsmul_sphere (hn : n ≠ 0) {k : ℤ} {u : CohomologyGroup ℤ (𝕊 n) n}
    (h : k • u = 0) : k = 0 ∨ u = 0 := by
  obtain ⟨e⟩ := isIntCohomologySphere_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) hn (by simp) n
  have h' := congrArg e h
  rw [map_zsmul, map_zero] at h'
  refine or_iff_not_imp_left.2 fun hk => e.injective (Eq.trans ?_ (map_zero e).symm)
  funext i
  simpa [hk] using congrFun h' i

end Spheres

end TopComb.KTheory
