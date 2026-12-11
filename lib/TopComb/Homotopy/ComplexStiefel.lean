module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.Grassmannian.StiefelFibration.Unitary
public import TauCeti.Topology.Grassmannian.ForgetLast
public import TauCeti.Topology.Algebra.GroupAction.OrbitTrivialization
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

public section

/-!
# Connectivity of complex Stiefel manifolds

The complex Stiefel manifold of orthonormal k-frames in ℂⁿ is 2(n−k)-connected.
Forgetting one vector has sphere fibers and local sections supplied by unitary frames.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ComplexStiefel.lean`. It adapts the forgetful fibration of TauCeti's
`Topology/Grassmannian/StiefelFibration/ForgetLast.lean` to complex frames (TauCetiProject/TauCeti @
d91980bd, Apache-2.0, copyright (c) 2026 the Tau Ceti contributors).
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti TauCeti.finiteOrthonormalFrame

/-- Forgetting the last complex frame vector is a Serre fibration. -/
theorem complex_frame_forget_serre {r n : ℕ} (h : r < n) :
    TauCeti.TopCat.serreFibrations (_root_.TopCat.ofHom ⟨forgetLast, continuous_forgetLast⟩ :
      _root_.TopCat.of (finiteOrthonormalFrame ℂ (r+1) n) ⟶ _root_.TopCat.of (finiteOrthonormalFrame ℂ r n)) := by
  apply TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
    (F := Metric.sphere (0 : EuclideanSpace ℂ (Fin (n-r))) 1)
  intro b
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h.le
  obtain ⟨chart, hb⟩ := exists_trivialization_unitaryFrameMap (r := r) (m := m) b
  let := unitaryMulAction ℂ (r+1) (r+m)
  let := unitaryMulAction ℂ r (r+m)
  have : ContinuousSMul (Matrix.unitaryGroup (Fin (r+m)) ℂ)
    (finiteOrthonormalFrame ℂ (r+1) (r+m)) := ⟨continuous_unitaryMap⟩
  have : ContinuousSMul (Matrix.unitaryGroup (Fin (r+m)) ℂ)
    (finiteOrthonormalFrame ℂ r (r+m)) := ⟨continuous_unitaryMap⟩
  obtain ⟨a, ha⟩ := forgetLast_surjective h (standard ℂ h.le)
  have hmap (A : Matrix.unitaryGroup (Fin (r+m)) ℂ) :
      A • standard ℂ (Nat.le_add_right r m) = unitaryFrameMap r m A := by
    change unitaryMap A _ = _
    simpa only [unitaryFrameMap_one, mul_one] using (unitaryFrameMap_mul (r := r) A 1).symm
  let t := equivariantLocalSectionTrivialization forgetLast continuous_forgetLast
    (fun A g => forgetLast_unitaryMap A g) _ ⟨a, ha⟩ chart.baseSet chart.open_baseSet
    (fun f => chart.toOpenPartialHomeomorph.symm (f, 1)) chart.continuousOn_symm_prodMk_left
    (fun _ hf => (hmap _).trans (chart.proj_symm_apply' hf))
  refine ⟨t.transFiberHomeomorph (forgetLastFiberSphere _), ?_⟩
  simpa only [Bundle.Trivialization.transFiberHomeomorph, t, equivariantLocalSectionTrivialization_baseSet] using hb

/-- The complex frame-forgetting map is (2(n−r)−1)-connected. -/
theorem complex_frame_forget_connected {r n : ℕ} (h : r < n) :
    (⟨forgetLast, continuous_forgetLast⟩ :
      C(finiteOrthonormalFrame ℂ (r+1) n, finiteOrthonormalFrame ℂ r n)).IsNConnected (2*(n-r)-1) := by
  apply (TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations (complex_frame_forget_serre h) _).2
  intro b
  obtain ⟨g, hg⟩ := forgetLast_surjective h b
  refine ⟨⟨⟨g, hg⟩⟩, fun e k hk => ?_⟩
  let φ := ((Homeomorph.refl _).subtype fun _ => Iff.rfl).trans (forgetLastFiberSphere b)
  have dim : Module.finrank ℝ (EuclideanSpace ℂ (Fin (n-r))) = (2*(n-r)-1)+1 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    omega
  have := subsingleton_homotopyGroup_sphere_of_lt dim (N := Fin k) (by simpa using hk) (φ e)
  exact (HomotopyGroup.homeomorphEquiv φ e).subsingleton

/-- Vanishing through degree 2(n−r) on the actual complex Stiefel manifold. -/
theorem complex_stiefel_homotopy_vanishes {r n : ℕ} {M : Type*} [Finite M] (hr : r ≤ n)
    (hk : Nat.card M ≤ 2*(n-r)) (f : finiteOrthonormalFrame ℂ r n) :
    Subsingleton (HomotopyGroup M (finiteOrthonormalFrame ℂ r n) f) := by
  induction r with
  | zero => infer_instance
  | succ r ih =>
    have := ih (by omega) (by omega) (forgetLast f)
    exact ((complex_frame_forget_connected (by omega : r < n)).map_injective M (by omega) f).subsingleton

end TopComb.Geometry
