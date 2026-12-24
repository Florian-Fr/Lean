module

public import TopComb.EquivariantHopf.SimpleTargets.PairValue
public import TauCeti.AlgebraicTopology.Cellular.Incidence
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression

/-!
# Deformation of cubes into the skeleta of a relative CW complex

T. tom Dieck, *Transformation Groups*, p. 115. For a relative CW complex with skeleta `Xₘ`, cubes of
dimension at most `m` in `Xₘ₊₁` with boundary in `Xₘ` can be deformed into `Xₘ` relative to the
boundary, by cellular approximation. This is the hypothesis of
`TopComb.SimpleTarget.exists_pairValue` for the pair `(Xₘ₊₁, Xₘ)`.
-/

@[expose] public section

noncomputable section

open Set Topology Topology.RelCWComplex TauCeti unitInterval CategoryTheory Module
open scoped Topology.Homotopy

namespace TopComb.SimpleTarget

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]

/-- Maps of the cube of dimension at most `m` to `Xₘ₊₁` can be deformed into `Xₘ`, relative to the
points sent to `Xₘ`. -/
theorem exists_homotopicRel_skeletonPair {m k : ℕ} (hk : k ≤ m)
    (c : C(Fin k → I, (skeletonPair C (m + 1)).fst)) :
    ∃ c' : C(Fin k → I, (skeletonPair C (m + 1)).fst),
      c.HomotopicRel c' (c ⁻¹' range (skeletonPair C (m + 1)).map) ∧
        range c' ⊆ range (skeletonPair C (m + 1)).map := by
  let E : Set X := skeletonLT C ((m + 1 + 1 : ℕ) : ℕ∞)
  have hE : (skeletonLT E ((m + 1 : ℕ) : ℕ∞) : Set X) = skeletonLT C ((m + 1 : ℕ) : ℕ∞) := by
    rw [coe_skeletonLT_skeletonLT, min_eq_left (by exact_mod_cast Nat.le_succ _)]
  have hr (x : (skeletonPair C (m + 1)).fst) : x ∈ range (skeletonPair C (m + 1)).map ↔
      (x.1 : X) ∈ (skeletonLT E ((m + 1 : ℕ) : ℕ∞) : Set X) := by
    rw [hE]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
  let e := cubeHomeomorphClosedBall (Fin k)
  obtain ⟨g, ⟨H⟩, hg⟩ := exists_homotopicRel_skeletonLT_finrank (C := E)
    (isCompact_closedBall (0 : Fin k → ℝ) 1) (by simpa using hk) (c.comp (e.symm : C(_, _)))
  refine ⟨g.comp (e : C(_, _)), ⟨{
    toHomotopy := (H.toHomotopy.compContinuousMap (e : C(_, _))).cast
      (ContinuousMap.ext fun y ↦ congrArg c (e.symm_apply_apply y)) rfl
    prop' := fun t y hy ↦ ?_ }⟩, ?_⟩
  · have h1 : c (e.symm (e y)) = c y := congrArg c (e.symm_apply_apply y)
    refine (H.prop t (e y) ?_).trans h1
    change ((c (e.symm (e y))).1 : X) ∈ (skeletonLT E ((m + 1 : ℕ) : ℕ∞) : Set X)
    rw [h1]
    exact (hr _).1 hy
  · rintro _ ⟨y, rfl⟩
    exact (hr _).2 (hg (e y))

/-- Cubes in `Xₘ₊₁` with boundary in `Xₘ` of dimension at most `m` can be deformed into `Xₘ`. -/
theorem nonempty_subspaceCubeDeformation_skeletonPair (m : ℕ) :
    Nonempty (SubspaceCubeDeformation (range (skeletonPair C (m + 1)).map) (m + 1 : ℕ)) := by
  refine nonempty_subspaceCubeDeformation_iff.2 fun k hk c hc ↦ ?_
  obtain ⟨c', h1, h2⟩ := exists_homotopicRel_skeletonPair C (m := m) (k := k)
    (Nat.lt_succ_iff.1 (by exact_mod_cast hk)) c
  exact ⟨c', h1.mono hc, h2⟩

/-- The points of `Xₘ₊₁` are joined to `Xₘ` by paths. -/
theorem exists_joined_skeletonPair (m : ℕ) (x : (skeletonPair C (m + 1)).fst) :
    ∃ b, Joined x ((skeletonPair C (m + 1)).map b) := by
  obtain ⟨c', ⟨H⟩, h2⟩ := exists_homotopicRel_skeletonPair C (m := m) (k := 0) (Nat.zero_le _)
    (.const _ x)
  obtain ⟨b, hb⟩ := h2 ⟨0, rfl⟩
  exact ⟨b, ⟨(H.evalAt 0).cast rfl hb⟩⟩

end TopComb.SimpleTarget
