module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import MetricReconstruction.OpenCoverWeakEquivalence
public import MetricReconstruction.Persistence
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Weak realization and metric thickening at open Rips and Čech scales

At every positive scale the barycentric map is a weak homotopy equivalence.
Its induced homology isomorphisms commute with the scale inclusions.
-/

noncomputable section

open TopComb AbstractSimplicialComplex TauCeti.SetLike CategoryTheory AlgebraicTopology
open Set Metric
open scoped ContinuousMap Classical

namespace MetricReconstruction

universe u v

variable {X : Type u} [MetricSpace X]

/-- At any positive open Vietoris–Rips scale, the barycentric map from the weak
realization to the metric thickening is a weak homotopy equivalence. -/
theorem toThickening_openRips_isWeakHomotopyEquivalence {r : ℝ} (hr : 0 < r) :
    (ComplexThickening.toThickening (vietorisRipsLtComplex X hr)).IsWeakHomotopyEquivalence := by
  refine toThickening_isWeakHomotopyEquivalence_of_open_face_cover _ hr.le
    (fun _ hσ => dist_le_of_mem_vietorisRipsLt hσ) ?_
  intro A hA
  have hA : A ∈ vietorisRipsLt X r := hA
  let t := (A ×ˢ A).sup' (hA.1.product hA.1) (fun p => dist p.1 p.2)
  have ht : t < r := (Finset.sup'_lt_iff _).2 fun p hp =>
    hA.2 _ (Finset.mem_product.mp hp).1 _ (Finset.mem_product.mp hp).2
  let ε := (r - t) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  let U : Set X := ⋃ x ∈ A, ball x ε
  refine ⟨U, isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball,
    fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hε⟩, fun B hB hBU => ?_⟩
  change B ∈ vietorisRipsLt X r
  refine ⟨hB, fun a ha b hb => ?_⟩
  obtain ⟨x, hx, hax⟩ := mem_iUnion₂.mp (hBU ha)
  obtain ⟨y, hy, hby⟩ := mem_iUnion₂.mp (hBU hb)
  have hxy : dist x y ≤ t :=
    Finset.le_sup' (s := A ×ˢ A) (b := (x, y)) (fun p : X × X => dist p.1 p.2)
      (Finset.mem_product.mpr ⟨hx, hy⟩)
  have heq : ε = (r - t) / 3 := rfl
  linarith [mem_ball.mp hax, mem_ball.mp hby, dist_triangle4 a x y b, dist_comm y b]

/-- At any positive open Čech scale, the barycentric map from the weak
realization to the metric thickening is a weak homotopy equivalence. -/
theorem toThickening_openCech_isWeakHomotopyEquivalence {r : ℝ} (hr : 0 < r) :
    (ComplexThickening.toThickening (cechLtComplex X hr)).IsWeakHomotopyEquivalence := by
  refine toThickening_isWeakHomotopyEquivalence_of_open_face_cover _ (show 0 ≤ 2 * r by positivity)
    (fun _ hσ => dist_le_of_mem_cechLt hσ) ?_
  intro A hA
  obtain ⟨_, c, hc⟩ := (mem_cechLt.mp (show A ∈ cechLt X r from hA))
  refine ⟨ball c r, isOpen_ball, fun x hx => ?_, fun B hB hBU => ?_⟩
  · simpa only [mem_ball, dist_comm c x] using hc x hx
  · exact mem_cechLt.mpr ⟨hB, c, fun x hx => by
      simpa only [mem_ball, dist_comm x c] using hBU hx⟩

/-- Pointwise weak equivalences of barycentric maps induce a natural isomorphism in
singular homology with module coefficients. -/
def weakEquivalencePersistentHomologyIso {P : Type*} [Preorder P]
    (K : P → AbstractSimplicialComplex X) (hK : Monotone K)
    (h : ∀ p, (ComplexThickening.toThickening (K p)).IsWeakHomotopyEquivalence)
    (R : Type v) [Ring R] (M : ModuleCat.{u} R) (n : ℕ) :
    realizationFunctor K hK ⋙ (singularHomologyFunctor (ModuleCat.{u} R) n).obj M ≅
    thickeningFunctor K hK ⋙ (singularHomologyFunctor (ModuleCat.{u} R) n).obj M := by
  let F := (singularHomologyFunctor (ModuleCat.{u} R) n).obj M
  let b (p : P) : (realizationFunctor K hK).obj p ⟶ (thickeningFunctor K hK).obj p :=
    TopCat.ofHom (ComplexThickening.toThickening (K p))
  have hb (p : P) : IsIso (F.map (b p)) := (h p).isIso_singularHomologyMap M n
  refine NatIso.ofComponents (fun p => asIso (F.map (b p))) (fun {p q} h => ?_)
  change F.map ((realizationFunctor K hK).map h) ≫ F.map (b q) =
    F.map (b p) ≫ F.map ((thickeningFunctor K hK).map h)
  rw [← F.map_comp, ← F.map_comp]
  congr 1
  ext x
  exact Subtype.ext (FiniteProbability.ext (realizationMap_val _ x))

/-- The ordinary and metric open Rips filtrations have naturally isomorphic
persistent homology at positive scales, for any metric space. -/
def openRipsRealizationPersistentHomologyIso (X : Type u) [MetricSpace X]
    (R : Type v) [Ring R] (M : ModuleCat.{u} R) (n : ℕ) :
    realizationFunctor _ (monotone_vietorisRipsLtFiltration X) ⋙
        (singularHomologyFunctor (ModuleCat.{u} R) n).obj M ≅
      thickeningFunctor _ (monotone_vietorisRipsLtFiltration X) ⋙
        (singularHomologyFunctor (ModuleCat.{u} R) n).obj M :=
  weakEquivalencePersistentHomologyIso _ _ (fun r =>
    toThickening_openRips_isWeakHomotopyEquivalence r.2) R M n

/-- The ordinary and metric open Čech filtrations have naturally isomorphic
persistent homology at positive scales, for any metric space. -/
def openCechRealizationPersistentHomologyIso (X : Type u) [MetricSpace X]
    (R : Type v) [Ring R] (M : ModuleCat.{u} R) (n : ℕ) :
    realizationFunctor _ (monotone_cechLtFiltration X) ⋙
        (singularHomologyFunctor (ModuleCat.{u} R) n).obj M ≅
      thickeningFunctor _ (monotone_cechLtFiltration X) ⋙
        (singularHomologyFunctor (ModuleCat.{u} R) n).obj M :=
  weakEquivalencePersistentHomologyIso _ _ (fun r =>
    toThickening_openCech_isWeakHomotopyEquivalence r.2) R M n

end MetricReconstruction
