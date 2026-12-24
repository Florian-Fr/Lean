module

public import TopComb.EquivariantHomotopy.DegreeCongruences.BottCoefficients
public import TopComb.KTheory.EquivariantMapDegrees.PointedCoefficients
public import TopComb.KTheory.HopfInvariant.PointedSpaces

/-!
# Bott classes in the K-theory of even spheres

Let `S^V` be the one-point compactification of a finite-dimensional complex vector space `V`. This
file states the properties of the Bott class `b_V ∈ K(S^V)` in K-theory without group actions.

* `TopComb.KTheory.sphereBottK V`: the Bott class `b_V`.
* `TopComb.KTheory.exists_eq_smul_sphereBottK`: an element of `K(S^V)` of rank zero is an integral
  multiple of `b_V`, and the multiple is unique by `TopComb.KTheory.smul_sphereBottK_injective`.
* `TopComb.KTheory.pull_sphereAdd_sphereBottK`: the pullback of `b_W`, `W = U ⊕ V`, to
  `S^V × S^U` is the product `β` of the pullbacks of `b_V` and `b_U`; by
  `TopComb.KTheory.smul_mul_sphereBottK_injective` the multiples `m β` are different for
  different integers `m`.
* `TopComb.KTheory.pull_radialMap_sphereBottK`: `F^* b_V = deg(F) b_V` for a radial map `F`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Topology
open scoped OnePoint

namespace TopComb.KTheory

open BurnsideRing EquivariantStable EquivariantThom UnitaryRep

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The complex vector space `V` with the action of the group with one element. -/
abbrev UnitSpace : Type := RepSpace (1 : OneElementGroup →* (V ≃ₗᵢ[ℂ] V))

variable [FiniteDimensional ℂ V]

/-- **The Bott class** `b_V ∈ K(S^V)` of a finite-dimensional complex vector space `V`. -/
def sphereBottK : K (OnePoint V) :=
  unitKEquiv OneElementGroup (OnePoint (UnitSpace V)) (repBottK OneElementGroup (UnitSpace V))

/-- An integer in the K-theory of a space, as the image of an element of the representation ring of
the group with one element. -/
theorem exists_unitKEquiv_smul (X : Type) [TopologicalSpace X] [CompactSpace X]
    [MulAction OneElementGroup X] (r : repRing ℂ OneElementGroup) : ∃ m : ℤ,
      ∀ x : ContinuousK OneElementGroup X, unitKEquiv OneElementGroup X (r • x) =
        m • unitKEquiv OneElementGroup X x := by
  let P := TrivialGSpace OneElementGroup PUnit.{1}
  have : CompactSpace P := inferInstanceAs (CompactSpace PUnit.{1})
  let a : K PUnit.{1} := unitKEquiv OneElementGroup P (productBundleK OneElementGroup P r)
  obtain ⟨m, hm⟩ := K.exists_eq_intCast_of_contractible a
  refine ⟨m, fun x ↦ ?_⟩
  let q : X →[OneElementGroup] P := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  have hq : Continuous q := continuous_const
  rw [Algebra.smul_def, map_mul, zsmul_eq_mul]
  refine congrArg (· * _) ?_
  refine (congrArg _ (pullContinuousK_productBundleK q hq r).symm).trans ?_
  refine (unitKEquiv_pull q hq _).trans ?_
  exact (congrArg (pull (⟨q, hq⟩ : C(X, PUnit.{1}))) hm).trans (map_intCast _ _)

variable {V}

theorem rankAt_infty_sphereBottK : K.rankAt (∞ : OnePoint V) (sphereBottK V) = 0 := by
  let P := TrivialGSpace OneElementGroup PUnit.{1}
  have : CompactSpace P := inferInstanceAs (CompactSpace PUnit.{1})
  have h := congrArg (unitKEquiv OneElementGroup P)
    (pull_infty_repBottK (G := OneElementGroup) (V := UnitSpace V) P)
  exact (rankAt_eq_zero_iff _ _).2 ((unitKEquiv_pull (constInfty (UnitSpace V) P)
    continuous_const _).symm.trans (h.trans (map_zero _)))

/-- The Bott class has rank zero at every point. -/
theorem rankAt_sphereBottK [Nontrivial V] (u : OnePoint V) :
    K.rankAt u (sphereBottK V) = 0 := by
  have : NormedSpace ℝ V := NormedSpace.complexToReal
  have : NoncompactSpace V := NormedSpace.noncompactSpace ℝ V
  rw [K.rankAt_eq_rankAt u ∞, rankAt_infty_sphereBottK]

/-- **Every element of `K(S^V)` of rank zero is an integral multiple of the Bott class.** -/
theorem exists_eq_smul_sphereBottK {u : K (OnePoint V)} (hu : K.rankAt (∞ : OnePoint V) u = 0) :
    ∃ m : ℤ, u = m • sphereBottK V := by
  let P := TrivialGSpace OneElementGroup PUnit.{1}
  have : CompactSpace P := inferInstanceAs (CompactSpace PUnit.{1})
  let E := unitKEquiv OneElementGroup (OnePoint (UnitSpace V))
  obtain ⟨r, hr⟩ := exists_smul_repBottK_eq (V := UnitSpace V) (u := E.symm u)
    ((unitKEquiv OneElementGroup P).injective (by
      rw [map_zero]
      refine (unitKEquiv_pull (constInfty (UnitSpace V) P) continuous_const _).trans ?_
      refine (congrArg (pull _) (E.apply_symm_apply u)).trans ?_
      exact (rankAt_eq_zero_iff (∞ : OnePoint V) u).1 hu))
  obtain ⟨m, hm⟩ := exists_unitKEquiv_smul (OnePoint (UnitSpace V)) r
  exact ⟨m, (E.apply_symm_apply u).symm.trans ((congrArg E hr).trans (hm _))⟩

theorem intCast_smul_eq (X : Type) [TopologicalSpace X] [CompactSpace X]
    [MulAction OneElementGroup X] (m : ℤ) (x : ContinuousK OneElementGroup X) :
    unitKEquiv OneElementGroup X ((m : repRing ℂ OneElementGroup) • x) =
      m • unitKEquiv OneElementGroup X x := by
  rw [Int.cast_smul_eq_zsmul, map_zsmul]

theorem intCast_repRing_injective :
    Function.Injective fun m : ℤ ↦ (m : repRing ℂ OneElementGroup) := by
  intro m n h
  have h2 := congrFun (congrArg (repRingCharacter ℂ OneElementGroup) h) 1
  simp only [map_intCast, Pi.intCast_apply] at h2
  exact_mod_cast h2

/-- An integral multiple of the Bott class determines the integer. -/
theorem smul_sphereBottK_injective : Function.Injective fun m : ℤ ↦ m • sphereBottK V := by
  intro m n h
  exact intCast_repRing_injective (smul_repBottK_injective (V := UnitSpace V)
    ((unitKEquiv OneElementGroup (OnePoint (UnitSpace V))).injective
      ((intCast_smul_eq _ m _).trans (h.trans (intCast_smul_eq _ n _).symm))))

/-! ### Sums -/

section Sum

variable {U W : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (φ : (U × V) ≃ₗ[ℂ] W)

/-- The map `S^V × S^U → S^W`, `(v, u) ↦ φ(u, v)`, of an isomorphism `φ : U ⊕ V ≅ W`. -/
def sphereAddMap : C(OnePoint V × OnePoint U, OnePoint W) :=
  ⟨fun p ↦ sphereAdd (φ.restrictScalars ℝ) p.swap,
    (continuous_sphereAdd (φ.restrictScalars ℝ)).comp continuous_swap⟩

/-- The product of the pullbacks of the Bott classes to `S^V × S^U`, in equivariant K-theory. -/
theorem unitKEquiv_thomProd : unitKEquiv OneElementGroup
    (OnePoint (UnitSpace V) × OnePoint (UnitSpace U))
      (pullContinuousK (baseFst OneElementGroup (OnePoint (UnitSpace V)) (OnePoint (UnitSpace U)))
        continuous_baseFst (repBottK OneElementGroup (UnitSpace V)) *
      pullContinuousK (baseSnd OneElementGroup (OnePoint (UnitSpace V)) (OnePoint (UnitSpace U)))
        continuous_baseSnd (repBottK OneElementGroup (UnitSpace U))) =
    pull ContinuousMap.fst (sphereBottK V) * pull ContinuousMap.snd (sphereBottK U) := by
  rw [map_mul, unitKEquiv_pull, unitKEquiv_pull]
  rfl

/-- **The Bott class of a sum**: the pullback of `b_W` to `S^V × S^U` is `pr₁^* b_V · pr₂^* b_U`. -/
theorem pull_sphereAdd_sphereBottK : pull (sphereAddMap φ) (sphereBottK W) =
    pull ContinuousMap.fst (sphereBottK V) * pull ContinuousMap.snd (sphereBottK U) := by
  let φ' : (UnitSpace U × UnitSpace V) ≃ₗ[ℂ] UnitSpace W := φ
  have hφ : ∀ (g : OneElementGroup) p, φ' (g • p) = g • φ' p := fun _ _ ↦ rfl
  have h := congrArg (unitKEquiv OneElementGroup (OnePoint (UnitSpace V) × OnePoint (UnitSpace U)))
    (pull_sphereSumHom_repBottK φ' hφ)
  exact (unitKEquiv_pull (sphereSumHom φ' hφ) (continuous_sphereSumHom φ' hφ) _).symm.trans
    (h.trans unitKEquiv_thomProd)

/-- The multiples of the product of two Bott classes on `S^V × S^U` are different. -/
theorem smul_mul_sphereBottK_injective : Function.Injective fun m : ℤ ↦
    m • (pull (ContinuousMap.fst : C(OnePoint V × OnePoint U, OnePoint V)) (sphereBottK V) *
      pull ContinuousMap.snd (sphereBottK U)) := by
  intro m n h
  have key (m : ℤ) := (intCast_smul_eq (OnePoint (UnitSpace V) × OnePoint (UnitSpace U)) m _).trans
    (congrArg (m • ·) (unitKEquiv_thomProd (U := U) (V := V)))
  exact intCast_repRing_injective (smul_thomProd_repBottK_injective (G := OneElementGroup)
    (U := UnitSpace U) (V := UnitSpace V) ((unitKEquiv OneElementGroup _).injective
      ((key m).trans (h.trans (key n).symm))))

end Sum

/-! ### Maps of spheres -/

/-- The map of one-point compactifications of a radial map. -/
def onePointRadialMap {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (F : RadialMap V W) : C(OnePoint V, OnePoint W) := ⟨OnePoint.map F, continuous_onePointMap F⟩

/-- **The degree in K-theory of a radial map** `F : V → V` is its homological degree. -/
theorem pull_radialMap_sphereBottK (F : RadialMap V V) :
    pull (onePointRadialMap F) (sphereBottK V) = F.degree • sphereBottK V := by
  let ρ : OneElementGroup →* (V ≃ₗᵢ[ℂ] V) := 1
  have hF : ∀ g v, F (ρ g v) = ρ g (F v) := fun _ _ ↦ rfl
  have h1 : bottCoefficient ρ ρ F hF = (F.degree : repRing ℂ OneElementGroup) := by
    refine repRingCharacter_injective (funext fun g ↦ ?_)
    rw [map_intCast, Pi.intCast_apply, ← RadialMap.complexDegree_eq_degree,
      ← bottCoefficients.degree_eq_complexDegree rfl]
    exact bottCoefficients.val_eq_degree_of_trivial hF (fun _ ↦ rfl) (fun _ ↦ rfl) g
  have h2 := congrArg (unitKEquiv OneElementGroup (OnePoint (UnitSpace V))) (pull_repBottK ρ ρ F hF)
  rw [h1, intCast_smul_eq] at h2
  exact (unitKEquiv_pull (onePointHom ρ ρ F hF) (continuous_onePointHom ρ ρ F hF) _).symm.trans h2

end TopComb.KTheory
