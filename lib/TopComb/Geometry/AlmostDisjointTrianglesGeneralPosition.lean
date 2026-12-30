module

public import TopComb.Geometry.AlmostDisjointTriangles
public import TopComb.Geometry.AlmostDisjointTrianglesDensity
public import TopComb.Geometry.AlmostDisjointTrianglesStability
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Quadratically many almost disjoint triangles in general position

The final remark in the proof of Theorem 1.1 of I. Pak,
*Quadratically many almost disjoint triangles in three dimensions*,
[Hexagon 2612.06757v2](https://hexagonmath.org/pdf/2612.06757v2).
The strict angle bounds and almost disjointness hold on a common neighborhood
of the original configuration. It contains a configuration in general position.
-/

@[expose] public section

open Filter Topology
open scoped Real EuclideanGeometry

namespace TopComb.AlmostDisjointTriangles

private theorem eventually_angle {A B C : Point} {ε : ℝ} (hab : A ≠ B) (hcb : C ≠ B)
    (hlt : |∠ A B C - π / 3| < ε) :
    ∀ᶠ g in 𝓝 (id : Point → Point), |∠ (g A) (g B) (g C) - π / 3| < ε := by
  have h : ContinuousAt (fun g : Point → Point => ∠ (g A) (g B) (g C)) id := by
    have hd : ‖A -ᵥ B‖ * ‖C -ᵥ B‖ ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mpr (mt vsub_eq_zero_iff_eq.mp hab))
        (norm_ne_zero_iff.mpr (mt vsub_eq_zero_iff_eq.mp hcb))
    unfold EuclideanGeometry.angle InnerProductGeometry.angle
    fun_prop (disch := exact hd)
  exact (h.sub continuousAt_const).abs.tendsto.eventually_lt_const hlt

/-- The angle and nondegeneracy conditions are open in the three vertices. -/
theorem NearEquilateral.eventually {A B C : Point} {ε : ℝ}
    (h : NearEquilateral ε A B C) :
    ∀ᶠ g in 𝓝 (id : Point → Point), NearEquilateral ε (g A) (g B) (g C) := by
  have hi := affineIndependent_iff_not_collinear_set.mpr h.1
  have hab : A ≠ B := hi.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have hbc : B ≠ C := hi.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have hca : C ≠ A := hi.injective.ne (show (2 : Fin 3) ≠ 0 by decide)
  have hc : Continuous (fun g : Point → Point => ![g A, g B, g C]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply A
    · exact continuous_apply B
    · exact continuous_apply C
  have ho : IsOpen {p : Fin 3 → Point | AffineIndependent ℝ p} :=
    isOpen_setOfPred_affineIndependent
  have hp : ∀ᶠ g in 𝓝 (id : Point → Point), AffineIndependent ℝ ![g A, g B, g C] :=
    (ho.preimage hc).mem_nhds hi
  filter_upwards [hp, eventually_angle hab hbc.symm h.2.1,
    eventually_angle hbc hca.symm h.2.2.1, eventually_angle hca hab.symm h.2.2.2]
    with g hgi h₁ h₂ h₃
  exact ⟨affineIndependent_iff_not_collinear_set.mp hgi, h₁, h₂, h₃⟩

/-- The general-position strengthening of Theorem 1.1 of Hexagon 2612.06757v2.
The same number of triangles with the same angle bounds is possible on n points
with every subset of at most four affinely independent. -/
theorem exists_almostDisjoint_triangles_generalPosition
    (n : ℕ) (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset Point) (A B C : Fin ((n ^ 2 + 3) / 12) → Point), S.card = n ∧
      GeneralPosition S ∧
      (∀ i, A i ∈ S ∧ B i ∈ S ∧ C i ∈ S ∧ NearEquilateral ε (A i) (B i) (C i)) ∧
      (∀ i i', i ≠ i' → AlmostDisjoint {A i, B i, C i} {A i', B i', C i'}) ∧
      Function.Injective (fun i => convexHull ℝ ({A i, B i, C i} : Set Point)) := by
  obtain ⟨S, A, B, C, hS, hnear, hd, -⟩ := exists_almostDisjoint_triangles n hn hε
  have h₁ : ∀ᶠ g in 𝓝 (id : Point → Point),
      ∀ i, NearEquilateral ε (g (A i)) (g (B i)) (g (C i)) :=
    eventually_all.mpr fun i => (hnear i).2.2.2.eventually
  have h₂ : ∀ᶠ g in 𝓝 (id : Point → Point),
      ∀ i j, i ≠ j → AlmostDisjoint {g (A i), g (B i), g (C i)}
        {g (A j), g (B j), g (C j)} := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_imp_distrib_left.mpr fun hij => ?_
    exact (hd i j hij).eventually (hnear i).2.2.2.1 (hnear j).2.2.2.1
  obtain ⟨g, S', ⟨hg₁, hg₂⟩, -, hS', hmem, hgp⟩ := exists_generalPosition S (h₁.and h₂)
  refine ⟨S', g ∘ A, g ∘ B, g ∘ C, hS'.trans hS, hgp, ?_, hg₂, ?_⟩
  · intro i
    obtain ⟨ha, hb, hc, -⟩ := hnear i
    exact ⟨hmem _ ha, hmem _ hb, hmem _ hc, hg₁ i⟩
  · intro i j he
    by_contra hne
    exact (hg₂ i j hne).hulls_ne (hg₁ i).1 he

end TopComb.AlmostDisjointTriangles
