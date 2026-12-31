module

public import TopComb.EquivariantHomotopy.DegreeCongruences.OrderTwo
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CircleMaps
public import TopComb.Index.BrouwerMappings

/-!
# Equivariant maps between the spheres of `ℂ ⊕ kℂσ`

Let `σ` be the sign representation of the group `{1, -1}` and `signRep k` the representation
`ℂ ⊕ kℂσ`. An equivariant map `S(ℂ ⊕ (k+s)ℂσ) → S(ℂ ⊕ kℂσ)` with `s > 0` has a degree on the fixed
circles that is divisible by `2 ^ (s + 1)` (`two_pow_dvd_circleDegree`). This is tom Dieck,
*Transformation Groups*, II(5.12), with the degree of a circle map as winding number.

`sphereDegree_eq_circleDegree` compares the homological degree of a self-map of the circle with its
winding number.
-/

@[expose] public section

noncomputable section
open Metric Module TauCeti
open TopComb.UnitaryRep

namespace TopComb.Hedetniemi.KU

/-- The degree of a self-map of the unit circle of `ℂ` as a sphere is its winding number. -/
theorem sphereDegree_eq_circleDegree (u : C(Circle, Circle)) :
    ContinuousMap.sphereDegree (E := ℂ) (show C(sphere (0 : ℂ) 1, sphere (0 : ℂ) 1) from u) =
      u.circleDegree := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (sphere (0 : ℂ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle)
  let o : HomologicalOrientation Circle (EuclideanSpace ℝ (Fin 1)) 1 :=
    circleOrientation.toHomologicalOrientation hE
  rw [← EquivHopf.degree_circle_eq_circleDegree o u]
  exact (BrouwerMappings.degree_eq_sphereDegree (E := ℂ) (m := 0) Complex.finrank_real_complex hE
    o _).symm

/-- The sign character of the group `{1, -1}`. -/
def signCharacter : ℤˣ →* Circle where
  toFun u := ⟨((u : ℤ) : ℂ), by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Submonoid.unitSphere]⟩
  map_one' := by ext; simp
  map_mul' u v := Circle.ext (by
    change (((u * v : ℤˣ) : ℤ) : ℂ) = ((u : ℤ) : ℂ) * ((v : ℤ) : ℂ)
    simp)

theorem coe_signCharacter_neg_one : (signCharacter (-1) : ℂ) = -1 := by
  change (((-1 : ℤˣ) : ℤ) : ℂ) = -1
  simp

/-- The representation `ℂ ⊕ kℂσ` of the group `{1, -1}`. -/
def signRep (k : ℕ) :
    ℤˣ →* (EuclideanSpace ℂ (Fin (k + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (k + 1))) :=
  diagRep (Fin.cons 1 fun _ => signCharacter)

theorem signRep_apply_zero (k : ℕ) (g : ℤˣ) (x : EuclideanSpace ℂ (Fin (k + 1))) :
    signRep k g x 0 = x 0 := one_mul (x 0)

theorem signRep_neg_one_apply_succ (k : ℕ) (x : EuclideanSpace ℂ (Fin (k + 1))) (i : Fin k) :
    signRep k (-1) x i.succ = -x i.succ := by
  change (signCharacter (-1) : ℂ) * x i.succ = _
  rw [coe_signCharacter_neg_one, neg_one_mul]

theorem mem_fixed_signRep {k : ℕ} {x : EuclideanSpace ℂ (Fin (k + 1))} :
    x ∈ fixed (signRep k) ⊤ ↔ ∀ i : Fin k, x i.succ = 0 := by
  constructor
  · intro h i
    have h1 := congrArg (fun y : EuclideanSpace ℂ (Fin (k + 1)) => y i.succ)
      (h (-1) (Subgroup.mem_top _))
    dsimp only at h1
    rw [signRep_neg_one_apply_succ] at h1
    exact self_eq_neg.mp h1.symm
  · intro h g _
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one]
      rfl
    · refine PiLp.ext fun i => ?_
      refine Fin.cases (signRep_apply_zero k _ x) (fun i => ?_) i
      rw [signRep_neg_one_apply_succ, h i, neg_zero]

/-- The inclusion of the trivial summand of `ℂ ⊕ kℂσ`. -/
def firstVector (k : ℕ) (z : ℂ) : EuclideanSpace ℂ (Fin (k + 1)) := EuclideanSpace.single 0 z

theorem norm_firstVector (k : ℕ) (z : ℂ) : ‖firstVector k z‖ = ‖z‖ :=
  PiLp.norm_single 2 (fun _ : Fin (k + 1) => ℂ) 0 z

theorem firstVector_mem (k : ℕ) (z : ℂ) : firstVector k z ∈ fixed (signRep k) ⊤ :=
  mem_fixed_signRep.mpr fun i => by simp [firstVector]

/-- The fixed space of `ℂ ⊕ kℂσ` is the first summand. -/
def fixedLine (k : ℕ) : fixed (signRep k) ⊤ ≃ₗᵢ[ℂ] ℂ :=
  LinearIsometryEquiv.symm
    { toFun := fun z => ⟨firstVector k z, firstVector_mem k z⟩
      invFun := fun x => x.val 0
      map_add' := fun x y => Subtype.ext (PiLp.ext fun i => by
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [firstVector])
      map_smul' := fun c y => Subtype.ext (PiLp.ext fun i => by
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [firstVector])
      left_inv := fun z => by simp [firstVector]
      right_inv := fun x => Subtype.ext (PiLp.ext fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [firstVector]
        · rw [mem_fixed_signRep.mp x.2 i]
          simp [firstVector])
      norm_map' := fun z => norm_firstVector k _ }

theorem fixedLine_symm_apply (k : ℕ) (z : ℂ) : ((fixedLine k).symm z).val = firstVector k z := rfl

theorem fixedLine_apply (k : ℕ) (x : fixed (signRep k) ⊤) : fixedLine k x = x.val 0 := rfl

theorem finrank_fixed_signRep (k : ℕ) : finrank ℂ (fixed (signRep k) ⊤) = 1 := by
  rw [(fixedLine k).toLinearEquiv.finrank_eq, finrank_self]

/-- An equivariant map of the unit spheres of `ℂ ⊕ kℂσ` and `ℂ ⊕ lℂσ` given by a map that commutes
with the reflections. -/
def signMap {k l : ℕ} (f : C(sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1,
    sphere (0 : EuclideanSpace ℂ (Fin (l + 1))) 1))
    (hf : ∀ x y, y.val = signRep k (-1) x.val → (f y).val = signRep l (-1) (f x).val) :
    EquivariantMap ℤˣ (Sphere (signRep k)) (Sphere (signRep l)) where
  toFun := f
  continuous_toFun := f.continuous
  map_smul' g x := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · exact Sphere.ext (hf x _ rfl)

/-- The degree of an equivariant map on the first summands is its degree on the fixed points. -/
theorem fixedDegree_signMap {k l : ℕ} (f : EquivariantMap ℤˣ (Sphere (signRep k))
    (Sphere (signRep l))) (u : C(Circle, Circle))
    (hu : ∀ (z : Circle) (x : Sphere (signRep k)), (x : EuclideanSpace ℂ (Fin (k + 1))) =
      firstVector k z → (f x : EuclideanSpace ℂ (Fin (l + 1))) = firstVector l (u z)) :
    fixedDegree f ⊤ = u.circleDegree := by
  rw [fixedDegree_eq, RadialMap.complexDegree_eq ((fixedLine k).trans (fixedLine l).symm)
    (realIsometry (fixedLine k)) (realIsometry (fixedLine l)) (fun v => by simp),
    RadialMap.degree_eq_sphereDegree, ← sphereDegree_eq_circleDegree]
  congr 1
  ext z
  let x : Sphere (signRep k) := ⟨firstVector k z.val, by
    rw [mem_sphere_zero_iff_norm]
    exact (norm_firstVector k _).trans (norm_eq_of_mem_sphere z)⟩
  change (UnitaryRep.radial f (firstVector k z.val)) 0 = (u z).val
  have h := (radial_coe f x).trans (hu z x rfl)
  rw [show UnitaryRep.radial f (firstVector k z.val) = firstVector l (u z) from h]
  simp [firstVector]

/-- An equivariant map of the unit spheres of `ℂ ⊕ (k+s)ℂσ` and `ℂ ⊕ kℂσ` with `s > 0` has a degree
on the fixed circles that is divisible by `2 ^ (s + 1)`. -/
theorem two_pow_dvd_circleDegree {k s : ℕ} (hs : 0 < s)
    (f : C(sphere (0 : EuclideanSpace ℂ (Fin (k + s + 1))) 1,
      sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1))
    (hf : ∀ x y, y.val = signRep (k + s) (-1) x.val → (f y).val = signRep k (-1) (f x).val)
    (u : C(Circle, Circle)) (hu : ∀ (z : Circle) x, x.val = firstVector (k + s) z →
      (f x).val = firstVector k (u z)) : (2 : ℤ) ^ (s + 1) ∣ u.circleDegree := by
  rw [← fixedDegree_signMap (signMap f hf) u hu]
  refine two_pow_dvd_fixedDegree ?_ _ hs ?_ ?_
  · rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  · rw [finrank_fixed_signRep, finrank_fixed_signRep]
  · rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega

end TopComb.Hedetniemi.KU
