module

public import TopComb.EquivariantHomotopy.StableStemSplitting.StemModule
public import TopComb.EquivariantHomotopy.DegreeCongruences.BottNaturality
public import TopComb.KTheory.EquivariantStable.DegreeSuspensions

/-!
# Self-maps of representation spheres and Bott classes

Let `V` be a complex representation of a finite group `G` and `f : S^V → S^V` a pointed `G`-map. The
class `f^* b_V ∈ K_G(S^V)` is a multiple `r b_V` of the Bott class for a unique element `r ∈ R(G)`
(`TopComb.EquivariantStable.exists_pull_selfMap_complexBottK`,
`TopComb.EquivariantStable.smul_complexBottK_injective`). For each pointed compact Hausdorff
`G`-space `Y` the map `f ∧ id : S^V ∧ Y → S^V ∧ Y` then corresponds under the Thom isomorphism
`K̃_G^{-n}(Y) ≅ K̃_G^{-n}(S^V ∧ Y)` to the multiplication by `r`
(`TopComb.EquivariantStable.reducedKMap_smash_complexDegreeThom`).

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV, Section 10, pp. 291–292.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology OnePoint

namespace TopComb.EquivariantStable

open BurnsideRing EquivariantThom PointedGSpace

universe u v

variable {G : Type u} [Group G]

/-! ### Multiples of the Bott class -/

section Coefficients

/-- A pointed `G`-map `S^V → S^V` as an equivariant function. -/
def selfMapHom {V : ComplexRep G} (f : SphereSelfMap G V) : OnePoint V →[G] OnePoint V :=
  ⟨f.1, f.1.map_smul⟩

theorem continuous_selfMapHom {V : ComplexRep G} (f : SphereSelfMap G V) :
    Continuous (selfMapHom f) := f.1.continuous

/-- Pullbacks are linear over `R(G)`. -/
theorem pull_smul {X Y : Type*} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
    [MulAction G Y] (f : X →[G] Y) (hf : Continuous f) (r : repRing ℂ G) (z : ContinuousK G Y) :
    pullContinuousK f hf (r • z) = r • pullContinuousK f hf z :=
  map_smul (pullContinuousKAlg f hf) r z

variable [Finite G] (V : ComplexRep G)

/-- The Bott class restricts to zero at the point at infinity. -/
theorem pull_infty_complexBottK (X : Type v) [TopologicalSpace X] [MulAction G X] :
    pullContinuousK (constInfty V X) continuous_const (complexBottK V) = 0 :=
  (pull_pull (by exact fun _ ↦ rfl) _).trans (pull_infty_repBottK (V := UnitaryModel V) X)

/-- The restriction of the Bott class of `V` to the origin is `λ₋₁(V)`. -/
theorem pull_origin_complexBottK (X : Type v) [TopologicalSpace X] [MulAction G X] :
    pullContinuousK (constZero V X) continuous_const (complexBottK V) =
      productBundleK G X (ExteriorCharacters.lambda
        (FDRep.of (Representation.ofDistribMulAction ℂ G V))) :=
  (pull_pull (by exact fun _ ↦ rfl) _).trans (pull_origin_repBottK (V := UnitaryModel V) X)

/-- **A class of `K_G(S^V)` with restriction zero to the point at infinity is a multiple of the Bott
class.** -/
theorem exists_smul_complexBottK_eq {u : ContinuousK G (OnePoint V)}
    (hu : pullContinuousK (constInfty V (TrivialGSpace G PUnit.{1})) continuous_const u = 0) :
    ∃ r : repRing ℂ G, u = r • complexBottK V := by
  let e := linSphereHom (UnitaryModel.equiv V) (UnitaryModel.equiv_smul V)
  let e' := linSphereHom (G := G) (UnitaryModel.equiv V).symm (fun _ _ ↦ rfl)
  have he : Continuous e := continuous_linSphereHom _ _
  have he' : Continuous e' := continuous_linSphereHom _ _
  obtain ⟨r, hr⟩ := exists_smul_repBottK_eq (V := UnitaryModel V) (u := pullContinuousK e' he' u)
    ((pull_pull (by exact fun _ ↦ rfl) _).trans hu)
  refine ⟨r, ?_⟩
  have h := (congrArg (pullContinuousK e he) hr).trans (pull_smul e he r _)
  refine Eq.trans ?_ h
  refine (pullContinuousK_id u).symm.trans ?_
  exact (pull_pull (fun x ↦ by cases x <;> rfl) u).symm

/-- The coefficient of a multiple of the Bott class is unique. -/
theorem smul_complexBottK_injective :
    Function.Injective fun r : repRing ℂ G ↦ r • complexBottK V := by
  intro r s h
  let e' := linSphereHom (G := G) (UnitaryModel.equiv V).symm (fun _ _ ↦ rfl)
  have he' : Continuous e' := continuous_linSphereHom _ _
  have h1 : pullContinuousK e' he' (complexBottK V) = repBottK G (UnitaryModel V) := by
    refine Eq.trans ?_ (pullContinuousK_id _)
    exact pull_pull (fun x ↦ by cases x <;> rfl) _
  have h2 (r : repRing ℂ G) : pullContinuousK e' he' (r • complexBottK V) =
      r • repBottK G (UnitaryModel V) := (pull_smul e' he' r _).trans (congrArg (r • ·) h1)
  exact smul_repBottK_injective (V := UnitaryModel V)
    ((h2 r).symm.trans ((congrArg (pullContinuousK e' he') h).trans (h2 s)))

variable {V}

/-- **The coefficient of a self-map.** For a pointed `G`-map `f : S^V → S^V` there is an element
`r ∈ R(G)` with `f^* b_V = r b_V`. -/
theorem exists_pull_selfMap_complexBottK (f : SphereSelfMap G V) : ∃ r : repRing ℂ G,
    pullContinuousK (selfMapHom f) (continuous_selfMapHom f) (complexBottK V) =
      r • complexBottK V :=
  exists_smul_complexBottK_eq V ((pull_pull (by exact fun _ ↦ f.2) _).trans
    (pull_infty_complexBottK V _))

/-! ### The maps `f ∧ id` -/

variable {f : SphereSelfMap G V} {r : repRing ℂ G}
  (hr : pullContinuousK (selfMapHom f) (continuous_selfMapHom f) (complexBottK V) =
    r • complexBottK V) {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y)

/-- The map `f ∧ id : S^V ∧ Y → S^V ∧ Y`. -/
abbrev selfMapSmash (f : SphereSelfMap G V) (Y : PointedGSpace.{v} G) :
    (suspension V).obj Y ⟶ (suspension V).obj Y := sphereSmashSpace Y.smul_pt f

include hr in
/-- **The map `f ∧ id` and the Thom isomorphism.** If `f^* b_V = r b_V`, then `f ∧ id` corresponds
under the Thom isomorphism `K̃_G(Y) ≅ K̃_G(S^V ∧ Y)` to the multiplication by `r`. -/
theorem reducedKMap_smash_complexThom (y : reducedContinuousK Y) :
    reducedKMap (selfMapSmash f Y) (complexThom V hY y) = complexThom V hY (r • y) := by
  refine ((complexThom_eq_iff hY V _ _).2 ?_).symm
  let i : Y × OnePoint V →[G] Y × OnePoint V :=
    ⟨fun p ↦ (p.1, selfMapHom f p.2), fun g p ↦ Prod.ext rfl ((selfMapHom f).map_smul g p.2)⟩
  have hi : Continuous i :=
    continuous_fst.prodMk ((continuous_selfMapHom f).comp continuous_snd)
  have h1 : pullContinuousK i hi (complexProd V Y y.1) = complexProd V Y (r • y).1 := by
    rw [complexProd, map_mul, complexProd]
    have h2 : pullContinuousK i hi (pullContinuousK (baseSnd G Y (OnePoint V)) continuous_baseSnd
        (complexBottK V)) = r • pullContinuousK (baseSnd G Y (OnePoint V)) continuous_baseSnd
          (complexBottK V) := by
      rw [← pull_smul, ← hr]
      exact pull_square (by exact fun _ ↦ rfl) _
    refine (congrArg₂ (· * ·) (pull_pull (k := baseFst G Y (OnePoint V)) (hk := continuous_baseFst)
      (by exact fun _ ↦ rfl) _) h2).trans ?_
    refine (mul_smul_comm _ _ _).trans ((smul_mul_assoc _ _ _).symm.trans ?_)
    exact congrArg (· * _) (pull_smul _ _ r y.1).symm
  rw [← h1, (complexThom_eq_iff hY V y _).1 rfl]
  exact pull_square (by exact fun _ ↦ rfl) _

variable (n : ℕ)

include hr in
/-- **The map `f ∧ id` and the Thom isomorphism in the degree `-n`.** -/
theorem reducedKMap_smash_complexDegreeThom
    (y : reducedContinuousK ((suspension (TrivialRep G n)).obj Y)) :
    reducedKMap ((suspension (TrivialRep G n)).map (selfMapSmash f Y))
        (complexDegreeThom V n hY y) =
      complexDegreeThom V n hY (r • y) := by
  have h : (suspension (TrivialRep G n)).map (selfMapSmash f Y) ≫ repTwist (TrivialRep G n) V Y =
      repTwist (TrivialRep G n) V Y ≫ selfMapSmash f ((suspension (TrivialRep G n)).obj Y) := by
    refine Smash.map_ext fun a z ↦ ?_
    induction z using Smash.mk_induction with
    | h v y =>
      have h1 := repTwist_mk (TrivialRep G n) V Y a v y
      have h2 := repTwist_mk (TrivialRep G n) V Y a (f.1 v) y
      refine Eq.trans h2 ?_
      exact (congrArg (map (selfMapSmash f ((suspension (TrivialRep G n)).obj Y))).1 h1).symm
  rw [complexDegreeThom_apply, complexDegreeThom_apply, reducedKMap_comp_apply, h,
    ← reducedKMap_comp_apply, reducedKMap_smash_complexThom hr (hY.suspension n)]

end Coefficients

end TopComb.EquivariantStable
