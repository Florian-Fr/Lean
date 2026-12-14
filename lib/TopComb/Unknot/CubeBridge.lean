module

public import TopComb.PLMfd.PLEquiv
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-!
# Cube bridge: `[0,1]^n` and the sup-norm unit ball

The PL balls and spheres of the PL library are modelled on `unitCube n = [0,1]^n` and its frontier
(`TopComb.IsPLBallE`, `TopComb.IsPLSphere`). The unknotting statements (U1–U3) use the sup-norm unit
ball `closedBall 0 1 = [-1,1]^n` and its `sphere 0 1`, in `Fin n → ℝ` and in products
`(Fin m → ℝ) × (Fin k → ℝ)`. This file provides the explicit affine and linear PL homeomorphisms
between these models:

* `TopComb.plEquivCubeBall`, `TopComb.plEquivCubeFrontierSphere`: `x ↦ 2x − 1`;
* `TopComb.plEquivBallProd`, `TopComb.plEquivSphereProd`: `(x, y) ↦ Fin.append x y`;
* `TopComb.isPLSphere_sphere`, `TopComb.isPLBall_closedBall_prod`.

(`TopComb.isPLBall_closedBall` itself is in `CubeForms.lean`.)
-/

noncomputable section

open Set Metric TauCeti TopComb

namespace TopComb

/-! ### Membership in the models -/

theorem mem_unitCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitCube n ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  simp only [unitCube, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem mem_closedBall_pi_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ closedBall (0 : Fin n → ℝ) 1 ↔ ∀ i, |y i| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs]

/-- An ambient homeomorphism carrying `X` onto `Y` carries `frontier X` onto `frontier Y`. -/
theorem image_frontier_of_homeomorph {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (h : E ≃ₜ F) {X : Set E} {Y : Set F} (hXY : h '' X = Y) : h '' frontier X = frontier Y := by
  rw [h.image_frontier, hXY]

/-! ### `[0,1]^n` and `[-1,1]^n` -/

/-- The affine map `x ↦ 2x − 1`. -/
def cubeAff (n : ℕ) : (Fin n → ℝ) →ᴬ[ℝ] (Fin n → ℝ) :=
  ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (Fin n → ℝ) 1

/-- The affine map `y ↦ (y + 1) / 2`. -/
def cubeAffInv (n : ℕ) : (Fin n → ℝ) →ᴬ[ℝ] (Fin n → ℝ) :=
  ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Fin n → ℝ) (fun _ => (1 / 2 : ℝ) : Fin n → ℝ)

theorem cubeAff_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : cubeAff n x i = 2 * x i - 1 := by
  simp [cubeAff, ContinuousAffineMap.sub_apply]

theorem cubeAffInv_apply {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    cubeAffInv n y i = 1 / 2 * y i + 1 / 2 := by
  simp [cubeAffInv]

theorem cubeAffInv_cubeAff {n : ℕ} (x : Fin n → ℝ) : cubeAffInv n (cubeAff n x) = x := by
  funext i
  rw [cubeAffInv_apply, cubeAff_apply]
  ring

theorem cubeAff_cubeAffInv {n : ℕ} (y : Fin n → ℝ) : cubeAff n (cubeAffInv n y) = y := by
  funext i
  rw [cubeAff_apply, cubeAffInv_apply]
  ring

/-- `x ↦ 2x − 1` as an ambient homeomorphism. -/
def cubeHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun := cubeAff n
  invFun := cubeAffInv n
  left_inv := cubeAffInv_cubeAff
  right_inv := cubeAff_cubeAffInv
  continuous_toFun := (cubeAff n).continuous
  continuous_invFun := (cubeAffInv n).continuous

theorem mapsTo_cubeAff (n : ℕ) : MapsTo (cubeAff n) (unitCube n) (closedBall 0 1) := by
  intro x hx
  rw [mem_unitCube_iff] at hx
  rw [mem_closedBall_pi_iff]
  intro i
  rw [cubeAff_apply, abs_le]
  constructor <;> linarith [(hx i).1, (hx i).2]

theorem mapsTo_cubeAffInv (n : ℕ) : MapsTo (cubeAffInv n) (closedBall 0 1) (unitCube n) := by
  intro y hy
  rw [mem_closedBall_pi_iff] at hy
  rw [mem_unitCube_iff]
  intro i
  rw [cubeAffInv_apply]
  have := abs_le.1 (hy i)
  constructor <;> linarith [this.1, this.2]

theorem image_cubeHomeomorph (n : ℕ) : cubeHomeomorph n '' unitCube n = closedBall 0 1 := by
  refine Subset.antisymm (mapsTo_cubeAff n).image_subset fun y hy => ?_
  exact ⟨cubeAffInv n y, mapsTo_cubeAffInv n hy, cubeAff_cubeAffInv y⟩

/-- **`[0,1]^n ≅ [-1,1]^n`**, by `x ↦ 2x − 1`. -/
def plEquivCubeBall (n : ℕ) : PLEquiv (unitCube n) (closedBall (0 : Fin n → ℝ) 1) :=
  PLEquiv.ofInverse (cubeAff n) (cubeAffInv n) (isPLOn_continuousAffineMap _ _)
    (isPLOn_continuousAffineMap _ _) (mapsTo_cubeAff n) (mapsTo_cubeAffInv n)
    (fun x _ => cubeAffInv_cubeAff x) (fun y _ => cubeAff_cubeAffInv y)

theorem image_frontier_cubeHomeomorph (n : ℕ) :
    cubeHomeomorph n '' frontier (unitCube n) = sphere 0 1 := by
  rw [image_frontier_of_homeomorph _ (image_cubeHomeomorph n), frontier_closedBall _ one_ne_zero]

/-- **`∂[0,1]^n ≅ sphere 0 1`** (sup norm), by `x ↦ 2x − 1`. -/
def plEquivCubeFrontierSphere (n : ℕ) :
    PLEquiv (frontier (unitCube n)) (sphere (0 : Fin n → ℝ) 1) :=
  PLEquiv.ofInverse (cubeAff n) (cubeAffInv n) (isPLOn_continuousAffineMap _ _)
    (isPLOn_continuousAffineMap _ _)
    (fun x hx => image_frontier_cubeHomeomorph n ▸ mem_image_of_mem (cubeHomeomorph n) hx)
    (fun y hy => by
      rw [← image_frontier_cubeHomeomorph n] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (cubeAffInv_cubeAff x).symm ▸ hx)
    (fun x _ => cubeAffInv_cubeAff x) (fun y _ => cubeAff_cubeAffInv y)

theorem isPLSphere_sphere (n : ℕ) : IsPLSphere n (sphere (0 : Fin (n + 1) → ℝ) 1) :=
  ⟨plEquivCubeFrontierSphere (n + 1)⟩

/-! ### Products -/

/-- `(x, y) ↦ Fin.append x y`, as a continuous linear map. -/
def appendCLM (m k : ℕ) : ((Fin m → ℝ) × (Fin k → ℝ)) →L[ℝ] (Fin (m + k) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Fin.append p.1 p.2
      map_add' := fun p q => by
        funext i
        cases i using Fin.addCases <;> simp
      map_smul' := fun a p => by
        funext i
        cases i using Fin.addCases <;> simp }

/-- The inverse split `z ↦ (z ∘ castAdd, z ∘ natAdd)`. -/
def splitCLM (m k : ℕ) : (Fin (m + k) → ℝ) →L[ℝ] ((Fin m → ℝ) × (Fin k → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (fun i => z (Fin.castAdd k i), fun j => z (Fin.natAdd m j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem appendCLM_apply {m k : ℕ} (p : (Fin m → ℝ) × (Fin k → ℝ)) :
    appendCLM m k p = Fin.append p.1 p.2 := rfl

theorem splitCLM_appendCLM {m k : ℕ} (p : (Fin m → ℝ) × (Fin k → ℝ)) :
    splitCLM m k (appendCLM m k p) = p := by
  ext i <;> simp [splitCLM, appendCLM]

theorem appendCLM_splitCLM {m k : ℕ} (z : Fin (m + k) → ℝ) :
    appendCLM m k (splitCLM m k z) = z := by
  funext i
  cases i using Fin.addCases <;> simp [splitCLM, appendCLM]

theorem mem_closedBall_prod_iff {m k : ℕ} {p : (Fin m → ℝ) × (Fin k → ℝ)} :
    p ∈ closedBall (0 : (Fin m → ℝ) × (Fin k → ℝ)) 1 ↔
      (∀ i, |p.1 i| ≤ 1) ∧ ∀ j, |p.2 j| ≤ 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, ← mem_closedBall_zero_iff,
    ← mem_closedBall_zero_iff, mem_closedBall_pi_iff, mem_closedBall_pi_iff]

theorem mem_closedBall_append_iff {m k : ℕ} (p : (Fin m → ℝ) × (Fin k → ℝ)) :
    appendCLM m k p ∈ closedBall (0 : Fin (m + k) → ℝ) 1 ↔
      p ∈ closedBall (0 : (Fin m → ℝ) × (Fin k → ℝ)) 1 := by
  rw [mem_closedBall_pi_iff, mem_closedBall_prod_iff, appendCLM_apply]
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd k i), fun j => by simpa using h (Fin.natAdd m j)⟩
  · rintro ⟨h1, h2⟩ i
    cases i using Fin.addCases with
    | left i => simpa using h1 i
    | right j => simpa using h2 j

/-- `(x, y) ↦ Fin.append x y` as an ambient homeomorphism. -/
def appendHomeomorph (m k : ℕ) : ((Fin m → ℝ) × (Fin k → ℝ)) ≃ₜ (Fin (m + k) → ℝ) where
  toFun := appendCLM m k
  invFun := splitCLM m k
  left_inv := splitCLM_appendCLM
  right_inv := appendCLM_splitCLM
  continuous_toFun := (appendCLM m k).continuous
  continuous_invFun := (splitCLM m k).continuous

theorem image_appendHomeomorph (m k : ℕ) :
    appendHomeomorph m k '' closedBall 0 1 = closedBall 0 1 := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (mem_closedBall_append_iff p).2 hp
  · intro hz
    refine ⟨splitCLM m k z, ?_, appendCLM_splitCLM z⟩
    rw [← mem_closedBall_append_iff, appendCLM_splitCLM]
    exact hz

/-- **`[-1,1]^m × [-1,1]^k ≅ [-1,1]^(m+k)`**, by `Fin.append`. -/
def plEquivBallProd (m k : ℕ) :
    PLEquiv (closedBall (0 : (Fin m → ℝ) × (Fin k → ℝ)) 1) (closedBall (0 : Fin (m + k) → ℝ) 1) :=
  PLEquiv.ofInverse (appendCLM m k) (splitCLM m k)
    (isPLOn_continuousAffineMap (appendCLM m k).toContinuousAffineMap _)
    (isPLOn_continuousAffineMap (splitCLM m k).toContinuousAffineMap _)
    (fun p hp => (mem_closedBall_append_iff p).2 hp)
    (fun z hz => by rw [← mem_closedBall_append_iff, appendCLM_splitCLM]; exact hz)
    (fun p _ => splitCLM_appendCLM p) (fun z _ => appendCLM_splitCLM z)

/-- **`∂([-1,1]^m × [-1,1]^k) ≅ ∂[-1,1]^(m+k)`**, by `Fin.append`. -/
def plEquivSphereProd (m k : ℕ) :
    PLEquiv (sphere (0 : (Fin m → ℝ) × (Fin k → ℝ)) 1) (sphere (0 : Fin (m + k) → ℝ) 1) := by
  have himg : appendHomeomorph m k '' sphere 0 1 = sphere 0 1 := by
    rw [← frontier_closedBall _ one_ne_zero, ← frontier_closedBall _ one_ne_zero]
    exact image_frontier_of_homeomorph _ (image_appendHomeomorph m k)
  exact PLEquiv.ofInverse (appendCLM m k) (splitCLM m k)
    (isPLOn_continuousAffineMap (appendCLM m k).toContinuousAffineMap _)
    (isPLOn_continuousAffineMap (splitCLM m k).toContinuousAffineMap _)
    (fun p hp => himg ▸ mem_image_of_mem (appendHomeomorph m k) hp)
    (fun z hz => by
      rw [← himg] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      exact (splitCLM_appendCLM p).symm ▸ hp)
    (fun p _ => splitCLM_appendCLM p) (fun z _ => appendCLM_splitCLM z)

theorem isPLBall_closedBall_prod (m k : ℕ) :
    IsPLBallE (m + k) (closedBall (0 : (Fin m → ℝ) × (Fin k → ℝ)) 1) :=
  ⟨(plEquivCubeBall (m + k)).trans (plEquivBallProd m k).symm⟩

end TopComb
