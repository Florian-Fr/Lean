module

public import TauCeti.AlgebraicTopology.NotSimplyConnected
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TopComb.Homotopy.GrassmannFrames
public import TopComb.Homotopy.UnitaryStability
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Powers
public import TopComb.Homotopy.ComplexStiefel

public section

/-!
# Homotopy groups of complex Grassmannians

The boundary of the tautological Stiefel fibration identifies homotopy
groups of a finite complex Grassmannian with those of the unitary fiber
in the stable range. In particular the Grassmannian is simply connected
and its second homotopy group is infinite cyclic at positive rank and corank.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannHomotopy.lean`. It adapts the boundary-isomorphism argument of TauCeti's
`Topology/ComplexProjectiveSpace/Hopf/Exact.lean` to the tautological frame bundle
(TauCetiProject/TauCeti @ d91980bd, Apache-2.0, copyright (c) 2026 the Tau Ceti contributors).
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti ContinuousMap
open scoped Topology.Homotopy

private def operatorUnitary (r : ℕ) : Unitary r ≃ₜ
    _root_.unitary (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) where
  toEquiv := (_root_.Unitary.mapEquiv (.ofClass (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)))).toEquiv
  continuous_toFun := (Matrix.continuous_toEuclideanCLM.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Matrix.continuous_toEuclideanCLM_symm.comp continuous_subtype_val).subtype_mk _

abbrev grassmannFrameProjection (r n : ℕ) : _root_.TopCat.of (GrassFrameBundle r n) ⟶ _root_.TopCat.of (CGr r n) :=
  _root_.TopCat.ofHom ⟨OrthonormalFrameBundle.proj, OrthonormalFrameBundle.continuous_proj⟩

/-- The fiber over a plane is the unitary group of its rank. -/
def grassmannFrameFiber {r n : ℕ} (b : CGr r n) : (grassmannFrameProjection r n).fiber b ≃ₜ Unitary r := by
  let t := OrthonormalFrameBundle.exists_trivialization (𝕜 := ℂ) (V := EuclideanSpace ℂ (Fin r))
    (F := Fin r → ℂ) (E := finiteGrassmannian.Tautological ℂ r n) (by simp) b
  exact (t.choose.preimageSingletonHomeomorph t.choose_spec.1).trans (operatorUnitary r).symm

/-- Homotopy groups of the total tautological frame bundle vanish in the Stiefel stable range. -/
theorem grassmannFrame_groups_vanish {r n : ℕ} (hr : r ≤ n) (p : GrassFrameBundle r n) {M : Type*} [Finite M]
    (h : Nat.card M ≤ 2*(n-r)) : Subsingleton (HomotopyGroup M (GrassFrameBundle r n) p) := by
  let f := grassmannFrameHomeomorph r n
  have := complex_stiefel_homotopy_vanishes hr h (f p)
  exact (HomotopyGroup.homeomorphEquiv f p).subsingleton

/-- A finite complex Grassmannian of positive corank is simply connected. -/
theorem complex_grassmannian_simply_connected {r n : ℕ} (h : r < n) : SimplyConnectedSpace (CGr r n) := by
  let p := grassmannFrameProjection r n
  have surj : Function.Surjective p := fun b => ⟨_, ((grassmannFrameFiber b).symm 1).property⟩
  let f := (grassmannFrameHomeomorph r n).symm (finiteOrthonormalFrame.standard ℂ h.le)
  have : PathConnectedSpace (GrassFrameBundle r n) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero f).2 (grassmannFrame_groups_vanish h.le f (by simp))
  refine simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.2
    ⟨surj.pathConnectedSpace p.hom.continuous, fun b => ?_⟩
  let e := (grassmannFrameFiber b).symm 1
  have : PathConnectedSpace (p.fiber b) := (grassmannFrameFiber b).symm.surjective.pathConnectedSpace
    (grassmannFrameFiber b).symm.continuous
  have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e).1 inferInstance
  have := grassmannFrame_groups_vanish h.le e.val (M := Option (Fin 0)) (by simp; omega)
  have hs := TauCeti.TopCat.surjective_homotopyGroupMap_of_subsingleton (N := Fin 0) (grassmann_frame_serre r n) (e := e)
  exact (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).subsingleton_congr.1 hs.subsingleton

/-- The connecting isomorphism π_(j+1) Gr(r,n) ≅ π_j U(r) for 1 ≤ j < 2(n−r). -/
def complexGrassmannBoundary {r n : ℕ} (b : CGr r n) (M : Type*) [Fintype M] [DecidableEq M] [Nonempty M]
    (hk : Nat.card M < 2*(n-r)) :
    HomotopyGroup (Option M) (CGr r n) b ≃* HomotopyGroup M (Unitary r) 1 := by
  let p := grassmannFrameProjection r n
  let φ := grassmannFrameFiber b
  let e := φ.symm 1
  have hp := grassmann_frame_serre r n
  have ht := grassmannFrame_groups_vanish (by omega : r ≤ n) e.val (M := Option M) (by
    simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hk ⊢; omega)
  have hf := grassmannFrame_groups_vanish (by omega : r ≤ n) e.val hk.le
  let δ := TauCeti.TopCat.fibrationBoundaryHom (N := M) hp e
  have coeδ : ⇑δ = TauCeti.TopCat.fibrationBoundary (N := M) hp e :=
    TauCeti.TopCat.coe_fibrationBoundaryHom hp e
  have inj : Function.Injective δ := by
    apply (injective_iff_map_eq_one δ).2
    intro a ha
    rw [coeδ] at ha
    rw [_root_.HomotopyGroup.one_def] at ha
    obtain ⟨c, rfl⟩ := (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).2 ha
    rw [Subsingleton.elim c 1, HomotopyGroup.map_one]
  have surj : Function.Surjective δ := by
    rw [coeδ]
    intro c
    exact (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp (e := e) (a := c)).2 (Subsingleton.elim _ _)
  exact (MulEquiv.ofBijective δ ⟨inj, surj⟩).trans (HomotopyGroup.homeomorphMulEquivOfEq φ (φ.apply_symm_apply 1))

private def unitaryPiOneSucc (r : ℕ) : HomotopyGroup (Fin 1) (Unitary (r+1)) 1 ≃* Multiplicative ℤ := by
  let f := unitaryBlockMap r 1
  let h := unitary_blocks_connected r 1
  have h1 : f 1 = 1 := unitaryBlockMap_one r 1
  let g := HomotopyGroup.mapHom (N := Fin 1) f (rfl : f 1 = f 1)
  have hb : Function.Bijective g := ⟨h.map_injective _ (by simp) 1, h.map_surjective _ (by simp) 1⟩
  let c := (Matrix.UnitaryGroup.detCircleEquivOfUnique (Fin 1)).toHomeomorph
  let z : Circle := c (1 : Unitary 1)
  let E₁ : HomotopyGroup (Fin 1) (Unitary 1) 1 ≃* HomotopyGroup (Fin 1) Circle z :=
    HomotopyGroup.homeomorphMulEquivOfEq c (x := (1 : Unitary 1)) (y := z) rfl
  let E₂ : HomotopyGroup (Fin 1) Circle z ≃* FundamentalGroup Circle z :=
    _root_.HomotopyGroup.pi1MulEquivFundamentalGroup (X := Circle) (x := z)
  let P (x : Unitary (r+1)) := HomotopyGroup (Fin 1) (Unitary (r+1)) x ≃* Multiplicative ℤ
  have E : P (f 1) := (MulEquiv.ofBijective g hb).symm.trans (E₁.trans (E₂.trans (Circle.fundamentalGroupMulEquiv z)))
  exact (congrArg P h1).mp E

/-- The first homotopy group of every positive-rank unitary group is infinite cyclic. -/
def unitaryPiOne (n : ℕ) (hn : 0 < n) : HomotopyGroup (Fin 1) (Unitary n) 1 ≃* Multiplicative ℤ := by
  cases n with
  | zero => omega
  | succ r => exact unitaryPiOneSucc r

/-- Every nontrivial finite complex Grassmannian has infinite cyclic second homotopy group. -/
def complexGrassmannPiTwo {r n : ℕ} (hr : 0 < r) (hn : r < n) (b : CGr r n) :
    HomotopyGroup (Fin 2) (CGr r n) b ≃* Multiplicative ℤ := by
  let E := complexGrassmannBoundary b (Fin 1) (by simp; omega)
  exact (HomotopyGroup.congrMulEquiv (finSuccEquiv 1)).trans (E.trans (unitaryPiOne r hr))

end TopComb.Geometry
