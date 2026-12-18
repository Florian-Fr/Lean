module

public import TopComb.Planar.Angle
public import TauCeti.Topology.Circle.Normalize

@[expose] public section

/-!
# Winding about a point for continuous planar paths
-/

namespace TopComb.Planar

open scoped unitInterval
noncomputable section

/-- The unit direction of a nonzero complex number. -/
def direction (z : ℂ) (h : z ≠ 0) : Circle :=
  (ContinuousMap.const Unit z |>.normalizeToCircle (fun _ => h)) ()

@[simp]
theorem coe_direction (z : ℂ) (h : z ≠ 0) : (direction z h : ℂ) = z / ‖z‖ :=
  ContinuousMap.coe_normalizeToCircle_apply (ContinuousMap.const Unit z) (fun _ => h) ()

theorem direction_eq_normalize {X : Type*} [TopologicalSpace X] (f : C(X, ℂ))
    (hf : ∀ x, f x ≠ 0) (x : X) :
    direction (f x) (hf x) = f.normalizeToCircle hf x :=
  Circle.ext ((coe_direction _ _).trans (ContinuousMap.coe_normalizeToCircle_apply f hf x).symm)

/-- The circle path of directions from `p` to a path avoiding `p`. -/
def directionPath {x y : ℂ} (γ : Path x y) (p : ℂ) (h : ∀ t, γ t ≠ p) :
    Path (direction (x - p) (sub_ne_zero.mpr (γ.source ▸ h 0)))
      (direction (y - p) (sub_ne_zero.mpr (γ.target ▸ h 1))) where
  toFun t := direction (γ t - p) (sub_ne_zero.mpr (h t))
  continuous_toFun := by
    let f : C(I, ℂ) := ⟨fun t => γ t - p, γ.continuous.sub continuous_const⟩
    exact (f.normalizeToCircle (fun t => sub_ne_zero.mpr (h t))).continuous.congr
      (fun t => (direction_eq_normalize f (fun t => sub_ne_zero.mpr (h t)) t).symm)
  source' := by
    apply Circle.ext
    simp only [coe_direction]
    rw [γ.source]
  target' := by
    apply Circle.ext
    simp only [coe_direction]
    rw [γ.target]

@[simp] theorem coe_directionPath_apply {x y : ℂ} (γ : Path x y) (p : ℂ)
    (h : ∀ t, γ t ≠ p) (t : I) : ((directionPath γ p h t : Circle) : ℂ) = (γ t - p) / ‖γ t - p‖ :=
  coe_direction _ _

theorem directionPath_trans {x y z p : ℂ} (γ : Path x y) (η : Path y z)
    (hγ : ∀ t, γ t ≠ p) (hη : ∀ t, η t ≠ p) (h : ∀ t, (γ.trans η) t ≠ p) :
    directionPath (γ.trans η) p h = (directionPath γ p hγ).trans (directionPath η p hη) := by
  apply Path.ext
  funext t
  apply Circle.ext
  rw [coe_directionPath_apply, Path.trans_apply, Path.trans_apply]
  split_ifs <;> rw [coe_directionPath_apply]

/-- The circle path of directions to a point `x` from a moving point along `η`. -/
def movingDirectionPath {p q : ℂ} (η : Path p q) (x : ℂ) (h : ∀ t, x ≠ η t) :
    Path (direction (x - p) (sub_ne_zero.mpr (η.source ▸ h 0)))
      (direction (x - q) (sub_ne_zero.mpr (η.target ▸ h 1))) where
  toFun t := direction (x - η t) (sub_ne_zero.mpr (h t))
  continuous_toFun := by
    let f : C(I, ℂ) := ⟨fun t => x - η t, continuous_const.sub η.continuous⟩
    exact (f.normalizeToCircle (fun t => sub_ne_zero.mpr (h t))).continuous.congr
      (fun t => (direction_eq_normalize f (fun t => sub_ne_zero.mpr (h t)) t).symm)
  source' := by
    apply Circle.ext
    simp only [coe_direction]
    rw [η.source]
  target' := by
    apply Circle.ext
    simp only [coe_direction]
    rw [η.target]

@[simp]
theorem coe_movingDirectionPath_apply {p q : ℂ} (η : Path p q) (x : ℂ)
    (h : ∀ t, x ≠ η t) (t : I) : (movingDirectionPath η x h t : ℂ) = (x - η t) / ‖x - η t‖ :=
  coe_direction _ _

/-- Avoidance by a moving point gives a square identity for a drawn edge and its endpoints. -/
theorem angleIncrement_of_disjoint_paths {x y p q : ℂ} (γ : Path x y) (η : Path p q)
    (h : ∀ s t, γ s ≠ η t)
    (a : AngleLift (direction (x - p) (sub_ne_zero.mpr (γ.source ▸ η.source ▸ h 0 0))))
    (b : AngleLift (direction (y - p) (sub_ne_zero.mpr (γ.target ▸ η.source ▸ h 1 0))))
    (c : AngleLift (direction (x - q) (sub_ne_zero.mpr (γ.source ▸ η.target ▸ h 0 1))))
    (d : AngleLift (direction (y - q) (sub_ne_zero.mpr (γ.target ▸ η.target ▸ h 1 1)))) :
    angleIncrement (directionPath γ p (fun s => η.source ▸ h s 0)) a b +
        angleIncrement (movingDirectionPath η y (fun t => γ.target ▸ h 1 t)) b d =
      angleIncrement (movingDirectionPath η x (fun t => γ.source ▸ h 0 t)) a c +
        angleIncrement (directionPath γ q (fun s => η.target ▸ h s 1)) c d := by
  let diff : C(I × I, ℂ) := ⟨fun st => γ st.1 - η st.2, by fun_prop⟩
  let F := diff.normalizeToCircle (fun st => sub_ne_zero.mpr (h st.1 st.2))
  have hF (s t : I) : (F (s, t) : ℂ) = (γ s - η t) / ‖γ s - η t‖ :=
    ContinuousMap.coe_normalizeToCircle_apply diff _ (s, t)
  let a' : AngleLift (F (0, 0)) := ⟨a.val, a.prop.trans (Circle.ext (by
    rw [coe_direction, hF, γ.source, η.source]))⟩
  let b' : AngleLift (F (1, 0)) := ⟨b.val, b.prop.trans (Circle.ext (by
    rw [coe_direction, hF, γ.target, η.source]))⟩
  let c' : AngleLift (F (0, 1)) := ⟨c.val, c.prop.trans (Circle.ext (by
    rw [coe_direction, hF, γ.source, η.target]))⟩
  let d' : AngleLift (F (1, 1)) := ⟨d.val, d.prop.trans (Circle.ext (by
    rw [coe_direction, hF, γ.target, η.target]))⟩
  have hab : angleIncrement (directionPath γ p (fun s => η.source ▸ h s 0)) a b =
      angleIncrement (horizontal F 0) a' b' :=
    angleIncrement_congr (fun s => Circle.ext (by simp [hF, η.source])) rfl rfl
  have hbd : angleIncrement (movingDirectionPath η y (fun t => γ.target ▸ h 1 t)) b d =
      angleIncrement (vertical F 1) b' d' :=
    angleIncrement_congr (fun t => Circle.ext (by simp [hF, γ.target])) rfl rfl
  have hac : angleIncrement (movingDirectionPath η x (fun t => γ.source ▸ h 0 t)) a c =
      angleIncrement (vertical F 0) a' c' :=
    angleIncrement_congr (fun t => Circle.ext (by simp [hF, γ.source])) rfl rfl
  have hcd : angleIncrement (directionPath γ q (fun s => η.target ▸ h s 1)) c d =
      angleIncrement (horizontal F 1) c' d' :=
    angleIncrement_congr (fun s => Circle.ext (by simp [hF, η.target])) rfl rfl
  rw [hab, hbd, hac, hcd]
  exact angleIncrement_square F a' b' c' d'

/-- The integer winding number of a continuous loop about a point outside its trace. -/
noncomputable def winding {x : ℂ} (γ : Path x x) (p : ℂ) (h : ∀ t, γ t ≠ p) : ℤ :=
  Circle.degree (directionPath γ p h)

@[simp]
theorem winding_symm {x : ℂ} (γ : Path x x) (p : ℂ) (h : ∀ t, γ t ≠ p) :
    winding γ.symm p (fun t => h (unitInterval.symm t)) = -winding γ p h := by
  have heq : directionPath γ.symm p (fun t => h (unitInterval.symm t)) =
      (directionPath γ p h).symm := Path.ext rfl
  change Circle.degree (directionPath γ.symm p _) = -Circle.degree (directionPath γ p h)
  rw [heq, Circle.degree_symm]

/-- Winding is invariant under continuous homotopies through loops that avoid `p`. -/
theorem winding_eq_of_homotopy {x y p : ℂ} (γ : Path x x) (η : Path y y)
    (hγ : ∀ t, γ t ≠ p) (hη : ∀ t, η t ≠ p) (F : C(I × I, ℂ))
    (hF : ∀ st, F st ≠ p) (h₀ : ∀ t, F (0, t) = γ t) (h₁ : ∀ t, F (1, t) = η t)
    (hloop : ∀ s, F (s, 0) = F (s, 1)) :
    winding γ p hγ = winding η p hη := by
  apply Circle.degree_eq_of_homotopy_div_norm _ _
    ⟨fun st => F st - p, F.continuous.sub continuous_const⟩ (fun st => sub_ne_zero.mpr (hF st))
  · intro t
    rw [coe_directionPath_apply]
    exact congrArg (fun z : ℂ => (z - p) / ‖z - p‖) (h₀ t).symm
  · intro t
    rw [coe_directionPath_apply]
    exact congrArg (fun z : ℂ => (z - p) / ‖z - p‖) (h₁ t).symm
  · exact fun s => congrArg (· - p) (hloop s)

end

end TopComb.Planar
