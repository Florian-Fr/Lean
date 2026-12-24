module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.DiskLiftingHomotopy
public import TopComb.EquivariantHomotopy.Suspension.Excision

/-!
# Excision for spaces of paths which end at the base point

For a subset `A` of a space `Y` and a point `y₀` of `A` the homotopy groups of the space
`P(Y, A)` of paths which begin in `A` and end in `y₀` are the relative homotopy groups of `(Y, A)`.
Let `Y₁`, `Y₂` be open subsets which cover `Y`. The theorem of Blakers and Massey in the form
`TopComb.isNConnected_constPath` says that the map from `Y₁ ∩ Y₂` to the space of paths from `Y₁`
to `Y₂` is highly connected. This module deduces that the map `P(Y₂, Y₁ ∩ Y₂) → P(Y, Y₁)` is highly
connected (`TopComb.hasDiskLifting_pathInclusion_of_constPath`).

* `TopComb.pathsFromToMap`: the map of path spaces induced by a map of spaces.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti

namespace TopComb

section Functoriality

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map of spaces of paths from `A` to `B` which is induced by a continuous map `f` with
`f(A) ⊆ A'` and `f(B) ⊆ B'`. -/
def pathsFromToMap (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (hA : MapsTo f A A')
    (hB : MapsTo f B B') : C(PathsFromTo A B, PathsFromTo A' B') where
  toFun w := ⟨f.comp w.1, hA w.2.1, hB w.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val) _

@[simp]
theorem pathsFromToMap_apply (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (hA : MapsTo f A A')
    (hB : MapsTo f B B') (w : PathsFromTo A B) (t : I) :
    (pathsFromToMap f hA hB w).1 t = f (w.1 t) := rfl

/-- Two paths in a space of paths are equal if they agree at all times. -/
theorem pathsFromTo_ext {A B : Set X} {w w' : PathsFromTo A B} (h : ∀ t, w.1 t = w'.1 t) :
    w = w' := Subtype.ext (ContinuousMap.ext h)

/-- A path in the space of paths from `A` to `x` ends at `x`. -/
theorem pathsFromTo_end {A : Set X} {x : X} (w : PathsFromTo A {x}) : w.1 1 = x := w.2.2

/-- The value of a path depends continuously on the path and the time. -/
theorem continuous_pathsFromTo_eval {T : Type*} [TopologicalSpace T] {A B : Set X}
    {w : T → PathsFromTo A B} (hw : Continuous w) {t : T → I} (ht : Continuous t) :
    Continuous fun x ↦ (w x).1 (t x) :=
  continuous_eval.comp ((continuous_subtype_val.comp hw).prodMk ht)

end Functoriality

variable {Y : Type*} [TopologicalSpace Y] {Y₁ Y₂ : Set Y} {y₀ : Y}

variable (Y₁ Y₂) in
/-- The inclusion of the space of paths in `Y₂` from `Y₁ ∩ Y₂` to `y₀` into the space of paths in
`Y` from `Y₁` to `y₀`. -/
def pathInclusion (h₂ : y₀ ∈ Y₂) :
    C(PathsFromTo ((↑) ⁻¹' Y₁ : Set Y₂) {(⟨y₀, h₂⟩ : Y₂)}, PathsFromTo Y₁ {y₀}) :=
  pathsFromToMap (ContinuousMap.subtypeVal Y₂) (fun _ h ↦ h) fun _ h ↦ congrArg Subtype.val h

@[simp]
theorem pathInclusion_apply (h₂ : y₀ ∈ Y₂)
    (w : PathsFromTo ((↑) ⁻¹' Y₁ : Set Y₂) {(⟨y₀, h₂⟩ : Y₂)}) (t : I) :
    (pathInclusion Y₁ Y₂ h₂ w).1 t = w.1 t := rfl

/-- A family of paths in `Y` from `Y₁` to `y₀` which stay in `Y₂`, as a family of paths in
`Y₂`. -/
def pathCodRestrict (h₂ : y₀ ∈ Y₂) {T : Type*} [TopologicalSpace T] (φ : C(T, PathsFromTo Y₁ {y₀}))
    (h : ∀ x t, (φ x).1 t ∈ Y₂) :
    C(T, PathsFromTo ((↑) ⁻¹' Y₁ : Set Y₂) {(⟨y₀, h₂⟩ : Y₂)}) :=
  pathsCurry ⟨fun p ↦ ⟨(φ p.2).1 p.1, h _ _⟩,
    (continuous_pathsFromTo_eval (φ.continuous.comp continuous_snd) continuous_fst).subtype_mk _⟩
    (fun x ↦ (φ x).2.1) fun x ↦ Subtype.ext (φ x).2.2

@[simp]
theorem pathInclusion_pathCodRestrict (h₂ : y₀ ∈ Y₂) {T : Type*} [TopologicalSpace T]
    (φ : C(T, PathsFromTo Y₁ {y₀})) (h : ∀ x t, (φ x).1 t ∈ Y₂) (x : T) :
    pathInclusion Y₁ Y₂ h₂ (pathCodRestrict h₂ φ h x) = φ x :=
  pathsFromTo_ext fun _ ↦ rfl

theorem pathInclusion_injective (h₂ : y₀ ∈ Y₂) :
    Function.Injective (pathInclusion Y₁ Y₂ h₂) := fun _ _ h ↦
  pathsFromTo_ext fun t ↦ Subtype.ext (congrArg (fun w : PathsFromTo Y₁ {y₀} ↦ w.1 t) h)

section Track

variable {T : Type*}

/-- The rescaled time `t / (1 - s/2)`, cut off at `1`. -/
def fastTime (s t : I) : I := projIcc 0 1 zero_le_one ((t : ℝ) / (1 - (s : ℝ) / 2))

/-- The time `2 - 2t`, cut off at `1`. -/
def backTime (t : I) : I := projIcc 0 1 zero_le_one (2 - 2 * (t : ℝ))

theorem continuous_fastTime : Continuous fun p : I × I ↦ fastTime p.1 p.2 :=
  continuous_projIcc.comp ((continuous_subtype_val.comp continuous_snd).div (by fun_prop)
    fun p ↦ by linarith [p.1.2.2])

theorem continuous_backTime : Continuous backTime := continuous_projIcc.comp (by fun_prop)

theorem fastTime_zero_left (t : I) : fastTime 0 t = t := by simp [fastTime]

theorem fastTime_zero_right (s : I) : fastTime s 0 = 0 := by simp [fastTime]

theorem backTime_one : backTime 1 = 0 := by simp [backTime]

/-- Let `K` be a homotopy of paths with free end point. The path which first runs through `K(s, x)`
and then returns along the end points of `K(s', x)`, `s' ≤ s`, to the end point of `K(0, x)`. -/
def returnPath (K : I × T → C(I, Y)) (s : I) (x : T) (t : I) : Y :=
  if (t : ℝ) ≤ 1 - (s : ℝ) / 2 then K (s, x) (fastTime s t) else K (backTime t, x) 1

theorem continuous_returnPath [TopologicalSpace T] {K : I × T → C(I, Y)} (hK : Continuous K) :
    Continuous fun p : I × (I × T) ↦ returnPath K p.2.1 p.2.2 p.1 := by
  have hKe : Continuous fun p : (I × T) × I ↦ K p.1 p.2 :=
    continuous_eval.comp ((hK.comp continuous_fst).prodMk continuous_snd)
  have h1 : Continuous fun p : I × (I × T) ↦ fastTime p.2.1 p.1 :=
    continuous_fastTime.comp (by fun_prop : Continuous fun p : I × (I × T) ↦ (p.2.1, p.1))
  have h2 : Continuous fun p : I × (I × T) ↦ backTime p.1 := continuous_backTime.comp continuous_fst
  refine Continuous.if_le
    (hKe.comp (by fun_prop : Continuous fun p : I × (I × T) ↦ (p.2, fastTime p.2.1 p.1)))
    (hKe.comp (by fun_prop : Continuous fun p : I × (I × T) ↦ ((backTime p.1, p.2.2), (1 : I))))
    (by fun_prop) (by fun_prop) fun p hp ↦ ?_
  have hs := p.2.1.2.2
  have h3 : fastTime p.2.1 p.1 = 1 := by
    have : (p.1 : ℝ) / (1 - (p.2.1 : ℝ) / 2) = 1 := by
      rw [hp, div_self (by linarith)]
    simp [fastTime, this]
  have h4 : backTime p.1 = p.2.1 := by
    have : 2 - 2 * (p.1 : ℝ) = p.2.1 := by linarith
    simp [backTime, this]
  rw [h3, h4]

theorem returnPath_zero_left (K : I × T → C(I, Y)) (x : T) (t : I) :
    returnPath K 0 x t = K (0, x) t := by
  have : (t : ℝ) ≤ 1 - ((0 : I) : ℝ) / 2 := by simpa using t.2.2
  rw [returnPath, ite_eq_left this, fastTime_zero_left]

theorem returnPath_start (K : I × T → C(I, Y)) (s : I) (x : T) :
    returnPath K s x 0 = K (s, x) 0 := by
  have : ((0 : I) : ℝ) ≤ 1 - (s : ℝ) / 2 := by
    have := s.2.2
    simp only [Icc.coe_zero]
    linarith
  rw [returnPath, ite_eq_left this, fastTime_zero_right]

theorem returnPath_end (K : I × T → C(I, Y)) (s : I) (x : T) :
    returnPath K s x 1 = K (0, x) 1 := by
  rw [returnPath]
  split_ifs with h
  · have : s = 0 := Subtype.ext (le_antisymm (by simp only [Icc.coe_one] at h; simp; linarith)
      s.2.1)
    rw [this, fastTime_zero_left]
  · rw [backTime_one]

end Track

/-- **From the space of paths between `Y₁` and `Y₂` to the relative path spaces.** If the map
`Y₁ ∩ Y₂ → P(Y₁, Y₂)`, `y ↦` constant path, has the disk lifting property in dimension `q`, then so
does the inclusion of the space of paths in `Y₂` from `Y₁ ∩ Y₂` to `y₀` into the space of paths in
`Y` from `Y₁` to `y₀`. -/
theorem hasDiskLifting_pathInclusion_of_constPath {q : ℕ}
    (h : HasDiskLifting (constPath Y₁ Y₂) q) (h₂ : y₀ ∈ Y₂) :
    HasDiskLifting (pathInclusion Y₁ Y₂ h₂) q := by
  intro a b hab
  have ha : Continuous fun p : I × CubeDisk.boundary q ↦ ((a p.2).1 p.1 : Y) :=
    continuous_subtype_val.comp
      (continuous_pathsFromTo_eval (a.continuous.comp continuous_snd) continuous_fst)
  -- The paths `b x`, with free end point in `Y₂`.
  let b' : C(CubeDisk q, PathsFromTo Y₁ Y₂) :=
    pathsCurry ⟨fun p ↦ (b p.2).1 p.1,
      continuous_pathsFromTo_eval (b.continuous.comp continuous_snd) continuous_fst⟩
      (fun x ↦ (b x).2.1) fun x ↦ by
        have := (b x).2.2
        change (b x).1 1 = y₀ at this
        change (b x).1 1 ∈ Y₂
        rw [this]
        exact h₂
  -- Shrink the paths over the sphere to their starting points.
  let α : C(I × CubeDisk.boundary q, PathsFromTo Y₁ Y₂) :=
    pathsCurry ⟨fun p ↦ ((a p.2.2).1 (p.1 * σ p.2.1) : Y),
      ha.comp (by fun_prop : Continuous fun p : I × (I × CubeDisk.boundary q) ↦
        (p.1 * σ p.2.1, p.2.2))⟩ (fun p ↦ by simpa using (a p.2).2.1) fun p ↦ Subtype.coe_prop _
  have hα : ∀ s x t, (α (s, x)).1 t = (a x).1 (t * σ s) := fun _ _ _ ↦ rfl
  obtain ⟨K₁, hK₁0, hK₁b⟩ := (IsDiskPair.cubeDisk q).exists_homotopy_extension b' α fun x ↦ by
    refine pathsFromTo_ext fun t ↦ ?_
    rw [hα]
    change _ = (b x).1 t
    simpa using (congrArg (fun w : PathsFromTo Y₁ {y₀} ↦ w.1 t) (hab x)).symm
  -- Lift the end of this homotopy.
  let a₀ : C(CubeDisk.boundary q, (Y₁ ∩ Y₂ : Set Y)) :=
    ⟨fun x ↦ ⟨(a x).1 0, (a x).2.1, Subtype.coe_prop _⟩,
      (ha.comp (by fun_prop : Continuous fun x : CubeDisk.boundary q ↦ ((0 : I), x))).subtype_mk _⟩
  let b₀ : C(CubeDisk q, PathsFromTo Y₁ Y₂) := ⟨fun x ↦ K₁ (1, x), by fun_prop⟩
  have hb₀ : ∀ x : CubeDisk.boundary q, b₀ x = constPath Y₁ Y₂ (a₀ x) := fun x ↦
    (hK₁b 1 x).trans (pathsFromTo_ext fun t ↦ by
      rw [hα, constPath_apply]
      simp [a₀])
  obtain ⟨a', ha', L, hL0, hL1, hLb⟩ := h a₀ b₀ hb₀
  let H₁ : b'.Homotopy b₀ := ⟨K₁, hK₁0, fun _ ↦ rfl⟩
  let H₂ : b₀.Homotopy ((constPath Y₁ Y₂).comp a') := ⟨L, hL0, hL1⟩
  let K : b'.Homotopy ((constPath Y₁ Y₂).comp a') := H₁.trans H₂
  -- Over the sphere the paths stay in `Y₂`.
  have hKY : ∀ (s : I) (x : CubeDisk.boundary q) (t : I), (K (s, x)).1 t ∈ Y₂ := fun s x t ↦ by
    change ((H₁.trans H₂) (s, x)).1 t ∈ Y₂
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · change (K₁ (_, x)).1 t ∈ Y₂
      rw [hK₁b, hα]
      exact Subtype.coe_prop _
    · change (L (_, x)).1 t ∈ Y₂
      rw [hLb, hb₀, constPath_apply]
      exact (a₀ x).2.2
  let K' : I × CubeDisk q → C(I, Y) := fun p ↦ (K p).1
  have hK' : Continuous K' := continuous_subtype_val.comp K.continuous
  let Ψ : C(I × CubeDisk q, PathsFromTo Y₁ {y₀}) :=
    pathsCurry ⟨fun p ↦ returnPath K' p.2.1 p.2.2 p.1, continuous_returnPath hK'⟩
      (fun p ↦ by
        change returnPath K' p.1 p.2 0 ∈ Y₁
        rw [returnPath_start]
        exact (K _).2.1)
      fun p ↦ by
        change returnPath K' p.1 p.2 1 = y₀
        rw [returnPath_end]
        change (K (0, p.2)).1 1 = y₀
        rw [K.apply_zero]
        exact (b p.2).2.2
  have hΨ : ∀ s x t, (Ψ (s, x)).1 t = returnPath K' s x t := fun _ _ _ ↦ rfl
  have hΨ0 : ∀ x, Ψ (0, x) = b x := fun x ↦ pathsFromTo_ext fun t ↦ by
    rw [hΨ, returnPath_zero_left]
    change (K (0, x)).1 t = _
    rw [K.apply_zero]
    rfl
  have hΨb : ∀ s (x : CubeDisk.boundary q) t, (Ψ (s, x)).1 t ∈ Y₂ := fun s x t ↦ by
    rw [hΨ, returnPath]
    split_ifs
    · exact hKY _ _ _
    · exact (K _).2.2
  have hΨ1 : ∀ x t, (Ψ (1, x)).1 t ∈ Y₂ := fun x t ↦ by
    rw [hΨ, returnPath]
    split_ifs
    · change (K (1, x)).1 _ ∈ Y₂
      rw [K.apply_one]
      exact (a' x).2.2
    · exact (K _).2.2
  refine exists_disk_lift_of_homotopy Ψ
    (pathCodRestrict h₂ ⟨fun p : I × CubeDisk.boundary q ↦ Ψ (p.1, p.2), by fun_prop⟩
      fun p t ↦ hΨb p.1 p.2 t) hΨ0 (fun x ↦ ?_) (fun t x ↦ ?_)
    (pathCodRestrict h₂ ⟨fun x ↦ Ψ (1, x), by fun_prop⟩ hΨ1) (fun x ↦ ?_) fun x ↦ ?_
  · refine pathInclusion_injective h₂ ?_
    rw [pathInclusion_pathCodRestrict, ← hab]
    exact hΨ0 x
  · rw [pathInclusion_pathCodRestrict]
    rfl
  · rfl
  · rw [pathInclusion_pathCodRestrict]
    rfl

end TopComb
