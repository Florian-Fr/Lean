module

public import TopComb.Cohomology.Projective.Segre
public import TopComb.Cohomology.Projective.LinearTest
public import TopComb.Cohomology.Projective.ProductAxes
public import TopComb.Cohomology.Flags.OrthogonalFlags
import all TopComb.Cohomology.Projective.Segre
import all TopComb.Cohomology.Projective.LinearTest
import all TopComb.Cohomology.Projective.ProductAxes
public import TopComb.Cohomology.Flags.OrthogonalCuts
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Singular
public import TopComb.Homotopy.GrassmannHomotopy

public section

/-!
# Pullback of the Plücker class to orthogonal lines

Pullback of the Plücker class to the ordered orthogonal-line space.
The Segre point and the Plücker point are joined by linear interpolation in
a common projective space. On a coordinate copy of projective space the
Segre map is a linear inclusion.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannPluckerPullback.lean`.
-/

noncomputable section
namespace TopComb.Geometry.Segre
open Projectivization ContinuousMap TauCeti TauCeti.finiteGrassmannian
open CategoryTheory Postnikov IntegralCup LineConfigurations
open scoped LinearAlgebra.Projectivization InnerProductSpace unitInterval
attribute [local instance 1500] ModuleCat.instLinear

variable {N r : ℕ}
private abbrev P (N r : ℕ) := Fin r → ComplexLines N

/-- The continuous Plücker embedding of the ordinary complex Grassmannian. -/
def plucker (N r : ℕ) : C(CGr r N,ℙ ℂ (WedgeCoords N r)) :=
  ⟨finiteGrassmannian.pluckerMap,finiteGrassmannian.continuous_pluckerMap⟩

private abbrev left (N r : ℕ) := LinearMap.inl ℂ (TensorCoords N r) (WedgeCoords N r)
private abbrev right (N r : ℕ) := LinearMap.inr ℂ (TensorCoords N r) (WedgeCoords N r)
private def segre (N r : ℕ) : C(P N r,ℙ ℂ (Ambient N r)) :=
  (projectiveLinear (left N r) (LinearMap.inl_injective ..)).comp ⟨point,continuous_point⟩
private abbrev wedgeIn (N r : ℕ) := projectiveLinear (right N r) (LinearMap.inr_injective ..)

private def frame (p : OrthogonalLines N r) : finiteFullRankFrame ℂ r N := by
  let v (i : Fin r) := (p.val i).rep
  have mem (i : Fin r) : v i ∈ (p.val i).submodule := by
    rw [submodule_eq]; exact Submodule.mem_span_singleton_self _
  have orth {i j : Fin r} (h : i<j) : ⟪v i,v j⟫_ℂ = 0 :=
    (p.val i).submodule.inner_right_of_mem_orthogonal (mem i) ((p.property i j h) (mem j))
  have hv := linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (v := v)
    (fun i => (p.val i).rep_ne_zero) (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact orth h
      · exact inner_eq_zero_symm.mp (orth h))
  let e := EuclideanSpace.equiv (Fin N) ℂ
  exact ⟨fun i => e (v i),hv.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)⟩

private theorem span_frame (p : OrthogonalLines N r) :
    spanPlane N r p = frameSpan (frame p) := by
  apply toEuclidean_injective
  rw [toEuclidean_spanPlane,toEuclidean_frameSpan,Submodule.span_range_eq_iSup]
  apply iSup_congr
  intro i
  exact submodule_eq _

private theorem plucker_frame (p : OrthogonalLines N r) :
    plucker N r (spanPlane N r p) = mk ℂ (alternating (tensor fun i => (p.val i).rep))
      (by rw [alternating_tensor]; exact (plucker_ne_zero_iff _).mpr (frame p).property) := by
  change pluckerMap _ = _
  rw [span_frame,pluckerMap_frameSpan]
  congr 1
  exact (alternating_tensor _).symm

private theorem segre_span [Nonempty (ℙ ℂ (Ambient N r))] :
    ((segre N r).comp (LineConfigurations.forget N r (· < ·))).Homotopic
      ((wedgeIn N r).comp ((plucker N r).comp (spanPlane N r))) := by
  let f : C(OrthogonalLines N r,ℙ ℂ (TensorCoords N r)) :=
    (⟨point,continuous_point⟩ : C(P N r,_)).comp (LineConfigurations.forget N r (· < ·))
  let w (p : OrthogonalLines N r) := tensor (fun i => (p.val i).rep)
  have nw (p : OrthogonalLines N r) : w p ≠ 0 := tensor_ne _ fun i => (p.val i).rep_ne_zero
  have nb (p : OrthogonalLines N r) : alternating (w p) ≠ 0 := by
    rw [show w p = tensor _ from rfl,alternating_tensor]
    exact (plucker_ne_zero_iff _).mpr (frame p).property
  apply homotopic_linear f w nw (fun _ => rfl) (left N r).toContinuousLinearMap
    ((right N r).comp alternating).toContinuousLinearMap
  · intro t p h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change (1-(t.val:ℂ)) • w p + (t.val:ℂ) • 0 = 0 at h₁
    change (1-(t.val:ℂ)) • 0 + (t.val:ℂ) • alternating (w p) = 0 at h₂
    simp [nw p] at h₁
    simp [nb p] at h₂
    simp [h₂] at h₁
  · intro p _; rfl
  · intro p _
    change _ = wedgeIn N r (plucker N r (spanPlane N r p))
    rw [plucker_frame]
    rfl

private def ones (N : ℕ) : ComplexEuclidean N := WithLp.toLp 2 (fun _ => 1)
private theorem ones_ne (hN : 0<N) : ones N ≠ 0 := by
  intro h
  have := congrArg (fun v : ComplexEuclidean N => v ⟨0,hN⟩) h
  exact one_ne_zero (α := ℂ) this
private abbrev bpt (hN : 0<N) := mk ℂ (ones N) (ones_ne hN)

private def axisLinear (i : Fin r) : ComplexEuclidean N →ₗ[ℂ] Ambient N r where
  toFun v := (fun J => v (J i),0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private theorem axis_inj (i : Fin r) : Function.Injective (axisLinear (N := N) i) := by
  intro v w e
  ext j
  exact congrArg (fun z : Ambient N r => z.1 (fun _ => j)) e

private theorem axis_segre (hN : 0<N) (i : Fin r) :
    (segre N r).comp (axisMap (bpt hN) i) = projectiveLinear (axisLinear i) (axis_inj i) := by
  ext p : 1
  induction p using ind with | h v hv =>
    let u (k : Fin r) := if k=i then v else ones N
    have hu (k) : u k ≠ 0 := by by_cases h : k=i <;> simp [u,h,hv,ones_ne hN]
    have eq : axisMap (bpt hN) i (mk ℂ v hv) = fun k => mk ℂ (u k) (hu k) := by
      funext k; by_cases h : k=i <;> simp [axisMap,bpt,u,h]
    change projectiveLinear (left N r) (LinearMap.inl_injective ..) (point (axisMap _ i _)) = _
    rw [eq,point_mk]
    apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨1,?_⟩
    rw [one_smul]
    refine Prod.ext ?_ ?_
    swap; rfl
    funext J
    change v (J i) = ∏ k, u k (J k)
    rw [Finset.prod_eq_single i]
    · simp [u]
    · intro k _ hki; simp [u,hki,ones]
    · simp

/-- All coordinate restrictions of the Segre map are homotopic. Diagonal
evaluation is a common left inverse of their interpolating linear maps. -/
private theorem axes_homotopic [Nonempty (ℙ ℂ (Ambient N r))] (i j : Fin r) :
    (projectiveLinear (axisLinear (N := N) i) (axis_inj i)).Homotopic
      (projectiveLinear (axisLinear j) (axis_inj j)) := by
  apply homotopic_linear (ContinuousMap.id _) (fun p => p.rep) rep_ne_zero (fun p => (mk_rep p).symm)
    (axisLinear i).toContinuousLinearMap (axisLinear j).toContinuousLinearMap
  · intro t p he
    apply p.rep_ne_zero
    ext k
    have h := congrArg (fun z : Ambient N r => z.1 (fun _ => k)) he
    change (1-(t.val:ℂ))*p.rep k + (t.val:ℂ)*p.rep k = 0 at h
    change p.rep k = 0
    linear_combination h
  · intro p _
    exact congrArg (projectiveLinear (axisLinear i) (axis_inj i)) (mk_rep p)
  · intro p _
    exact congrArg (projectiveLinear (axisLinear j) (axis_inj j)) (mk_rep p)

/-- Every integral projective class of degree two is the restriction of a
Plücker class whose pullback to the ordered orthogonal lines is its coordinate sum. -/
theorem plucker_root_sum (hN : 1<N) (hr : 0<r) (x : IH (ComplexLines N) 2) :
    ∃ u : IH (ℙ ℂ (WedgeCoords N r)) 2,
      pull (spanPlane N r) integers 2 (pull (plucker N r) integers 2 u) =
        ∑ i : Fin r, cls (· < ·) x i := by
  let i : Fin r := ⟨0,hr⟩
  let lin := projectiveLinear (axisLinear (N := N) i) (axis_inj i)
  let b := bpt (by omega : 0<N)
  have : Nonempty (ℙ ℂ (Ambient N r)) := ⟨lin b⟩
  have hi := projective_linear_connected (axisLinear i) (axis_inj i) hN
  have : IsIso (pull lin integers 2) := hi.isIso_singularCohomologyMap ℤ ℤ integers (by decide : 2<3)
  obtain ⟨y,hy⟩ := (asIso (pull lin integers 2)).toLinearEquiv.surjective x
  change pull lin integers 2 y = x at hy
  have axis_eq (j : Fin r) : pull (axisMap b j) integers 2 (pull (segre N r) integers 2 y) = x := by
    rw [←pull_comp,axis_segre,pull_homotopic (axes_homotopic j i)]
    exact hy
  have sc := complex_grassmannian_simply_connected (r := 1) (n := N) hN
  have : SimplyConnectedSpace (ComplexLines N) :=
    (euclideanLinesHomeomorph N).toHomotopyEquiv.simplyConnectedSpace
  refine ⟨pull (wedgeIn N r) integers 2 y,?_⟩
  rw [←pull_comp,←pull_comp,←pull_homotopic (segre_span (N := N) (r := r)),pull_comp,
    degree_two_axis_sum b integers (pull (segre N r) integers 2 y)]
  simp only [axis_eq,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←pull_comp]; rfl

end TopComb.Geometry.Segre
