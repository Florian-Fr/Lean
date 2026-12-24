module

public import TopComb.EquivariantHopf.SuspensionMaps.Unreduced
public import TopComb.EquivariantHomotopy.FamilyHomology.FamilyPair

/-!
# Iterated suspensions of `G`-spaces

Let `G` be a group and `X` a `G`-space. The pole of height `0` is a base point of the unreduced
suspension `σX`, and it has an invariant neighbourhood which contracts to it. The iterated reduced
suspensions `Σⁿ(σX)` have the same property. T. tom Dieck, *Transformation Groups*, p. 129.

* `TopComb.GWellPointing G a₀`: an invariant function `u : A → I` with `u⁻¹(0) = {a₀}` and a
  pointed `G`-homotopy from the identity to a map which sends `{u < 1}` to `a₀`.
* `TopComb.GWellPointing.isGCofibration`: then `{a₀} ⊆ A` is a `G`-cofibration.
* `TopComb.GUSuspension.wellPointing`, `TopComb.GSuspension.wellPointing`.
* `TopComb.WellPointedGSpace G`, `TopComb.WellPointedGSpace.suspension`,
  `TopComb.iteratedSuspension G n X`: the pointed `G`-space `Σⁿ(σX)`.
* `TopComb.iteratedSuspensionMap`: the pointed `G`-map `Σⁿ(σf)`, and
  `TopComb.suspensionMap`: the map `[X, Y]_G → [Σⁿ(σX), Σⁿ(σY)]⁰_G`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type} [Group G]

/-- An invariant neighbourhood of the fixed point `a₀` which contracts to `a₀`: an invariant
function `u : A → I` with `u⁻¹(0) = {a₀}` and a pointed homotopy `h` through `G`-maps from the
identity to a map which sends `{u < 1}` to `a₀`. -/
structure GWellPointing (G : Type) [Group G] {A : Type} [TopologicalSpace A] [MulAction G A]
    (a₀ : A) where
  /-- The function `u`. -/
  dist : C(A, I)
  dist_smul : ∀ (g : G) a, dist (g • a) = dist a
  dist_eq_zero_iff : ∀ a, dist a = 0 ↔ a = a₀
  /-- The homotopy. -/
  homotopy : C(I × A, A)
  homotopy_smul : ∀ (g : G) s a, homotopy (s, g • a) = g • homotopy (s, a)
  homotopy_zero : ∀ a, homotopy (0, a) = a
  homotopy_base : ∀ s, homotopy (s, a₀) = a₀
  homotopy_one : ∀ a, dist a ≠ 1 → homotopy (1, a) = a₀

namespace GWellPointing

variable {A : Type} [TopologicalSpace A] [MulAction G A] {a₀ : A} (w : GWellPointing G a₀)
include w

/-- The base point is fixed. -/
theorem smul_base (g : G) : g • a₀ = a₀ := by
  rw [← w.dist_eq_zero_iff, w.dist_smul, w.dist_eq_zero_iff]

theorem dist_base : w.dist a₀ = 0 := (w.dist_eq_zero_iff a₀).2 rfl

/-- The inclusion of the base point is a `G`-cofibration. -/
theorem isGCofibration [TopologicalSpace G] : IsGCofibration G ({a₀} : Set A) :=
  isGCofibration_of_deformation (A := ⟨{a₀}, fun g a h ↦ by
      rw [mem_singleton_iff.1 h]
      exact w.smul_base g⟩) ⟨fun a ↦ (w.dist a : ℝ), by fun_prop⟩ w.homotopy
    (fun g a ↦ congrArg Subtype.val (w.dist_smul g a)) (fun a ↦ (w.dist a).2.1)
    (fun a ↦ (w.dist_eq_zero_iff a).symm.trans Subtype.ext_iff)
    (fun s g a ↦ w.homotopy_smul g s a) w.homotopy_zero
    (fun s a h ↦ by
      rw [mem_singleton_iff.1 (show a ∈ ({a₀} : Set A) from h)]
      exact w.homotopy_base s)
    fun a h ↦ w.homotopy_one a fun h1 ↦ by
      have h2 : ((w.dist a : I) : ℝ) < 1 := h
      rw [h1] at h2
      exact lt_irrefl _ h2

end GWellPointing

/-! ### The two suspensions -/

/-- The function `t ↦ min(1, 2t)` on `I`. -/
def doubleUp : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one (2 * (t : ℝ)),
  continuous_projIcc.comp (by fun_prop)⟩

/-- The function `t ↦ max(0, 2t - 1)` on `I`. -/
def doubleDown : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1),
  continuous_projIcc.comp (by fun_prop)⟩

theorem doubleUp_eq_zero_iff {t : I} : doubleUp t = 0 ↔ t = 0 := by
  refine (projIcc_eq_zero (x := 2 * (t : ℝ))).trans ⟨fun h ↦ Subtype.ext ?_, fun h ↦ ?_⟩
  · exact le_antisymm (by linarith : (t : ℝ) ≤ 0) t.2.1
  · rw [h]
    simp

theorem doubleUp_eq_one_iff {t : I} : doubleUp t = 1 ↔ (1 : ℝ) / 2 ≤ t :=
  (projIcc_eq_one (x := 2 * (t : ℝ))).trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem doubleDown_eq_zero {t : I} (h : (t : ℝ) ≤ 1 / 2) : doubleDown t = 0 :=
  projIcc_of_le_left zero_le_one (by linarith)

theorem doubleDown_one : doubleDown 1 = 1 := projIcc_of_right_le zero_le_one (by norm_num)

/-- The function `t ↦ max(0, min(1, 3t - 1))` on `I`. -/
def middleStretch : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1),
  continuous_projIcc.comp (by fun_prop)⟩

/-- The function `t ↦ min(1, 3t, 3 - 3t)` on `I`. -/
def endDistance : C(I, I) :=
  ⟨fun t ↦ min (projIcc 0 1 zero_le_one (3 * (t : ℝ))) (projIcc 0 1 zero_le_one (3 - 3 * (t : ℝ))),
    (continuous_projIcc.comp (by fun_prop)).min (continuous_projIcc.comp (by fun_prop))⟩

theorem min_eq_zero_iff_unitInterval {x y : I} : min x y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    rcases min_choice x y with h' | h'
    · exact .inl (h'.symm.trans h)
    · exact .inr (h'.symm.trans h)
  · rintro (rfl | rfl)
    · exact min_eq_left y.2.1
    · exact min_eq_right x.2.1

theorem endDistance_eq_zero_iff {t : I} : endDistance t = 0 ↔ t = 0 ∨ t = 1 := by
  refine min_eq_zero_iff_unitInterval.trans (or_congr ?_ ?_)
  · refine (projIcc_eq_zero (x := 3 * (t : ℝ))).trans ⟨fun h ↦ Subtype.ext ?_, fun h ↦ ?_⟩
    · exact le_antisymm (by linarith : (t : ℝ) ≤ 0) t.2.1
    · rw [h]
      simp
  · refine (projIcc_eq_zero (x := 3 - 3 * (t : ℝ))).trans ⟨fun h ↦ Subtype.ext ?_, fun h ↦ ?_⟩
    · exact le_antisymm t.2.2 (by linarith : (1 : ℝ) ≤ t)
    · rw [h]
      simp

theorem middleStretch_of_endDistance {t : I} (h : endDistance t ≠ 1) :
    middleStretch t = 0 ∨ middleStretch t = 1 := by
  by_contra hc
  rw [not_or] at hc
  have h0 : (1 : ℝ) < 3 * t := by
    by_contra h0
    exact hc.1 (projIcc_of_le_left zero_le_one (by linarith))
  have h1 : 3 * (t : ℝ) < 2 := by
    by_contra h1
    exact hc.2 (projIcc_of_right_le zero_le_one (by linarith))
  refine h ?_
  change min (projIcc 0 1 zero_le_one (3 * (t : ℝ))) (projIcc 0 1 zero_le_one (3 - 3 * (t : ℝ))) = 1
  rw [projIcc_of_right_le zero_le_one h0.le, projIcc_of_right_le zero_le_one (by linarith)]
  exact min_self 1

theorem middleStretch_zero : middleStretch 0 = 0 := projIcc_of_le_left zero_le_one (by simp)

theorem middleStretch_one : middleStretch 1 = 1 := projIcc_of_right_le zero_le_one (by norm_num)

/-- The pole of height `0` of `σX` has a contractible invariant neighbourhood. -/
def GUSuspension.wellPointing (G X : Type) [Group G] [MulAction G X] [TopologicalSpace X] :
    GWellPointing G (GUSuspension.pole X false) where
  dist := doubleUp.comp GUSuspension.height
  dist_smul g z := congrArg doubleUp (GUSuspension.height_smul g z)
  dist_eq_zero_iff z := doubleUp_eq_zero_iff.trans GUSuspension.height_eq_zero_iff
  homotopy := GUSuspension.lift₂
    ⟨fun p ↦ GUSuspension.mk (convexI (p.1, p.2.1, doubleDown p.2.1)) p.2.2, by fun_prop⟩
    (fun b ↦ .const _ (GUSuspension.pole X b))
    (fun s x ↦ by
      change GUSuspension.mk (convexI (s, 0, doubleDown 0)) x = _
      rw [doubleDown_eq_zero (by norm_num), convexI_self]
      exact GUSuspension.mk_zero x)
    fun s x ↦ by
      change GUSuspension.mk (convexI (s, 1, doubleDown 1)) x = _
      rw [doubleDown_one, convexI_self]
      exact GUSuspension.mk_one x
  homotopy_smul g s z := by
    rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩ <;> rfl
  homotopy_zero z := by
    rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · change GUSuspension.mk (convexI (0, t, doubleDown t)) x = _
      rw [convexI_zero]
    · rfl
  homotopy_base _ := rfl
  homotopy_one z h := by
    rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · have ht : ¬ (1 : ℝ) / 2 ≤ t := fun h' ↦ h (doubleUp_eq_one_iff.2 h')
      change GUSuspension.mk (convexI (1, t, doubleDown t)) x = _
      rw [convexI_one, doubleDown_eq_zero (not_le.1 ht).le, GUSuspension.mk_zero]
    · cases b
      · rfl
      · refine absurd ?_ h
        change doubleUp 1 = 1
        exact doubleUp_eq_one_iff.2 (by norm_num)

/-- If the base point of `A` has a contractible invariant neighbourhood, so has the base point of
the suspension `ΣA`. -/
def GSuspension.wellPointing {A : Type} [TopologicalSpace A] [MulAction G A] {a₀ : A}
    (w : GWellPointing G a₀) : GWellPointing G (GSuspension.pt w.smul_base) where
  dist := GSuspension.lift w.smul_base
    ⟨fun p ↦ min (w.dist p.2) (endDistance p.1), by fun_prop⟩ 0 fun t a h ↦
      min_eq_zero_iff_unitInterval.2 (h.symm.imp (w.dist_eq_zero_iff a).2
        endDistance_eq_zero_iff.2)
  dist_smul g z := by
    obtain ⟨t, a, rfl⟩ := GSuspension.exists_q _ z
    change min (w.dist (g • a)) _ = min (w.dist a) _
    rw [w.dist_smul]
    rfl
  dist_eq_zero_iff z := by
    obtain ⟨t, a, rfl⟩ := GSuspension.exists_q _ z
    refine min_eq_zero_iff_unitInterval.trans ?_
    rw [GSuspension.q_eq_pt_iff, w.dist_eq_zero_iff, or_comm]
    exact or_congr endDistance_eq_zero_iff Iff.rfl
  homotopy := GSuspension.lift₂ w.smul_base
    ⟨fun p ↦ GSuspension.q w.smul_base (convexI (p.1, p.2.1, middleStretch p.2.1))
      (w.homotopy (p.1, p.2.2)), by fun_prop⟩ (GSuspension.pt _) (by
      rintro s t a ((rfl | rfl) | rfl)
      · change GSuspension.q _ (convexI (s, 0, middleStretch 0)) _ = _
        rw [middleStretch_zero, convexI_self, GSuspension.q_zero]
      · change GSuspension.q _ (convexI (s, 1, middleStretch 1)) _ = _
        rw [middleStretch_one, convexI_self, GSuspension.q_one]
      · change GSuspension.q _ _ (w.homotopy (s, a)) = _
        rw [w.homotopy_base, GSuspension.q_base])
  homotopy_smul g s z := by
    obtain ⟨t, a, rfl⟩ := GSuspension.exists_q _ z
    exact congrArg (GSuspension.q _ _) (w.homotopy_smul g s a)
  homotopy_zero z := by
    obtain ⟨t, a, rfl⟩ := GSuspension.exists_q _ z
    change GSuspension.q _ (convexI (0, t, middleStretch t)) (w.homotopy (0, a)) = _
    rw [convexI_zero, w.homotopy_zero]
  homotopy_base _ := rfl
  homotopy_one z h := by
    obtain ⟨t, a, rfl⟩ := GSuspension.exists_q _ z
    change GSuspension.q _ (convexI (1, t, middleStretch t)) (w.homotopy (1, a)) = _
    rw [convexI_one, GSuspension.q_eq_pt_iff]
    by_cases h1 : w.dist a = 1
    · refine .inl (middleStretch_of_endDistance fun h2 ↦ h ?_)
      change min (w.dist a) (endDistance t) = 1
      rw [h1, h2, min_self]
    · exact .inr (w.homotopy_one a h1)

/-! ### Iterated suspensions -/

/-- A `G`-space with a base point which has a contractible invariant neighbourhood. -/
structure WellPointedGSpace (G : Type) [Group G] [TopologicalSpace G] where
  /-- The underlying space. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [mulAction : MulAction G carrier]
  [continuousSMul : ContinuousSMul G carrier]
  /-- The base point. -/
  base : carrier
  /-- The contraction of a neighbourhood. -/
  wellPointing : GWellPointing G base

namespace WellPointedGSpace

variable [TopologicalSpace G]

attribute [instance] topologicalSpace mulAction continuousSMul

/-- The base point is fixed. -/
theorem smul_base (A : WellPointedGSpace G) : ∀ g : G, g • A.base = A.base :=
  A.wellPointing.smul_base

/-- Pointed `G`-maps. -/
abbrev Hom (A B : WellPointedGSpace G) : Type := PointedGMap G A.base B.base

/-- The set `[A, B]⁰_G` of pointed `G`-homotopy classes. -/
abbrev HomotopySet (A B : WellPointedGSpace G) : Type := PointedGHomotopySet G A.base B.base

variable [LocallyCompactSpace G]

/-- The unreduced suspension `σX` with the pole of height `0` as base point. -/
def unreduced (G : Type) [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (X : Type)
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] : WellPointedGSpace G where
  carrier := GUSuspension X
  base := GUSuspension.pole X false
  wellPointing := GUSuspension.wellPointing G X

/-- The suspension `ΣA = S¹ ∧ A`. -/
def suspension (A : WellPointedGSpace G) : WellPointedGSpace G where
  carrier := GSuspension A.smul_base
  base := GSuspension.pt A.smul_base
  wellPointing := GSuspension.wellPointing A.wellPointing

/-- The map `Σf` for a pointed `G`-map `f`. -/
def Hom.suspension {A B : WellPointedGSpace G} (f : A.Hom B) : A.suspension.Hom B.suspension :=
  (GSuspension.map B.smul_base A.smul_base f.toGMap f.2.2).toPointed rfl

theorem Hom.isPointedGHomotopic_suspension {A B : WellPointedGSpace G} {f f' : A.Hom B}
    (h : IsPointedGHomotopic G A.base B.base f.1 f'.1) :
    IsPointedGHomotopic G A.suspension.base B.suspension.base f.suspension.1 f'.suspension.1 := by
  obtain ⟨F, hG, hF, h0, h1⟩ := h
  exact GSuspension.isPointedGHomotopic_of_lift A.smul_base
    ⟨fun p ↦ GSuspension.q B.smul_base p.2.1 (F (p.1, p.2.2)), by fun_prop⟩
    (fun s t a h ↦ (GSuspension.q_eq_pt_iff _).2 (h.imp id fun h ↦
      (congrArg (fun a ↦ F (s, a)) h).trans (hF s)))
    (fun g s t a ↦ congrArg (GSuspension.q _ t) (hG g s a))
    (fun t a ↦ congrArg (GSuspension.q _ t) (h0 a)) fun t a ↦ congrArg (GSuspension.q _ t) (h1 a)

end WellPointedGSpace

variable [TopologicalSpace G] [LocallyCompactSpace G]

/-- The iterated suspension `Σⁿ(σX)` of a `G`-space `X`. -/
def iteratedSuspension (G : Type) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    ℕ → WellPointedGSpace G
  | 0 => .unreduced G X
  | n + 1 => (iteratedSuspension G X n).suspension

section Maps

variable {X Y : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- The pointed `G`-map `Σⁿ(σf) : Σⁿ(σX) → Σⁿ(σY)` for a `G`-map `f : X → Y`. -/
def iteratedSuspensionMap (f : GMap G X Y) :
    ∀ n, (iteratedSuspension G X n).Hom (iteratedSuspension G Y n)
  | 0 => (GUSuspension.map f).toPointed rfl
  | n + 1 => (iteratedSuspensionMap f n).suspension

theorem isPointedGHomotopic_iteratedSuspensionMap {f f' : GMap G X Y}
    (h : IsGHomotopic G f.1 f'.1) : ∀ n,
    IsPointedGHomotopic G (iteratedSuspension G X n).base (iteratedSuspension G Y n).base
      (iteratedSuspensionMap f n).1 (iteratedSuspensionMap f' n).1
  | 0 => GUSuspension.isPointedGHomotopic_map h
  | n + 1 => WellPointedGSpace.Hom.isPointedGHomotopic_suspension
      (isPointedGHomotopic_iteratedSuspensionMap h n)

variable (G X Y) in
/-- **The suspension map** `[X, Y]_G → [Σⁿ(σX), Σⁿ(σY)]⁰_G` of tom Dieck, p. 129. -/
def suspensionMap (n : ℕ) : GHomotopySet G X Y →
    (iteratedSuspension G X n).HomotopySet (iteratedSuspension G Y n) :=
  Quotient.map (fun f ↦ iteratedSuspensionMap f n) fun _ _ h ↦
    isPointedGHomotopic_iteratedSuspensionMap h n

end Maps

end TopComb
