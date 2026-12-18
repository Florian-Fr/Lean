module

public import TopComb.Cohomology.Grassmann.BundleInjective
public import TopComb.Cohomology.Grassmann.FlagPower
public import TopComb.Cohomology.Grassmann.HeightMono
public import TopComb.Cohomology.Grassmann.PairIncidence
public import TopComb.Cohomology.Grassmann.PlaneLine
public import TopComb.Cohomology.Grassmann.ProjectiveChart
public import TopComb.Cohomology.Grassmann.SplitClass
import all TopComb.Cohomology.Grassmann.BundleInjective

public section

/-!
# Vanishing powers of the tautological orientation class

Pullback to the space of planes with a marked line is injective. There, the two
summands of the orientation class split under Frobenius. Induction reduces vanishing
to projective space. In rank two, the sharper flag-space calculation saves one degree.
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti ProjectiveConf Examples Height CategoryTheory
open TopComb.Postnikov (pull)

/-- Marking a line in a plane gives an injective pullback in mod-two cohomology. -/
theorem planeBase_injective (r n d : ℕ) :
    Function.Injective (pull (planeBase r n) Height.R d) := by
  refine projective_pull_injective (planeBase r n) r (pull (planeLine r n) Height.R 1 (rpClass n))
    (ProjectiveChart.exists_chart (ContinuousMap.id _) (planeBase r n) (planeLine r n) ?_ ?_) d
  · intro x y h
    exact Subtype.ext h
  · intro V u
    constructor
    · intro h
      exact ⟨⟨(V, projection n u), u, rfl, h⟩, rfl, rfl⟩
    · rintro ⟨x, rfl, hx⟩
      exact (planeLine_mem x u hx.symm).1

/-- The bundle of ordered orthogonal line pairs over two-planes detects cohomology. -/
theorem flagPlaneIn_injective (n d : ℕ) :
    Function.Injective (pull (flagPlaneIn (n := n) (N := n+1) le_rfl) Height.R d) := by
  let f := flagPlaneIn (n := n) (N := n+1) le_rfl
  let l : C(Fl n, RP n) := ContinuousMap.fst.comp (ContinuousMap.subtypeVal (Fl n))
  obtain ⟨hi, hm⟩ := pair_incidence f flagPlaneIn_proj₂
  exact projective_pull_injective f 1 (pull l Height.R 1 (rpClass n))
    (ProjectiveChart.exists_chart (d := 1) (ContinuousMap.id _) f l hi hm) d

/-- Every power of two at least the ambient dimension kills the orientation class. -/
theorem grassmannOrientationClass_pow_two_zero (r : ℕ+) {n t : ℕ} (hn : n < 2 ^ t) :
    Height.mono (grassmannOrientationClass r (n+1)) (2 ^ t) = 0 := by
  rcases r with ⟨r, hr⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  induction r with
  | zero =>
    by_contra hz
    have h := (le_grassmannOrientationHeight_iff (r := 1) (N := n+1) (by simp)).mpr hz
    have he : grassmannOrientationHeight 1 (n+1) = n := grassmann_orientation_ht_lines n
    rw [he] at h
    exact hn.not_ge (by exact_mod_cast h)
  | succ r ih =>
    let s : ℕ+ := ⟨r+1, Nat.succ_pos _⟩
    have hz : Height.mono (grassmannOrientationClass s (n+1)) (2 ^ t) = 0 := ih (Nat.succ_pos _)
    have hl : Height.mono (rpClass n) (2 ^ t) = 0 := by
      have := RealProjectiveSpace.subsingleton_singularCohomology_of_lt (N := n) (k := Height.F)
        (.inl (by decide)) Height.R hn
      exact Subsingleton.elim _ _
    apply planeBase_injective s.val n (2 ^ t)
    refine Eq.trans ?_ (map_zero _).symm
    refine (pull_mono (planeBase s.val n)
      (grassmannOrientationClass ⟨s.val+1, Nat.succ_pos _⟩ (n+1)) (2 ^ t)).trans ?_
    rw [pull_orientation_split (r := s)
      (planeBase s.val n) (planeLine s.val n) (planeRest s.val n) planeRest_le planeLine_mem]
    apply cupAction_injective
    rw [cupAction_mono, cupAction_add, cupAction_frobenius, ← cupAction_mono,
      ← cupAction_mono, ← pull_mono, ← pull_mono, hl, hz, map_zero, map_zero,
      cupAction_zero, zero_add]

/-- In rank two, the power one below a power of two already vanishes. -/
theorem grassmannOrientationClass_two_pow_pred_zero {n s : ℕ} (hn : n < 2 ^ (s+1)) :
    Height.mono (grassmannOrientationClass 2 (n+1)) (2 ^ (s+1) - 1) = 0 := by
  apply flagPlaneIn_injective n (2 ^ (s+1) - 1)
  refine Eq.trans ?_ (map_zero _).symm
  exact (Height.pull_mono (flagPlaneIn (n := n) (N := n+1) le_rfl)
    (grassmannOrientationClass 2 (n+1)) _).trans
      ((congrArg (fun x => Height.mono x _) (pull_flagPlaneIn le_rfl)).trans
        (power_eq_zero_fl hn))

end TopComb.Geometry
