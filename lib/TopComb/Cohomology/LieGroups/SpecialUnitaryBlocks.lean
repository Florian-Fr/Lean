module

public import TopComb.Cohomology.LieGroups.UnitaryLowDegrees
import all TopComb.Homotopy.UnitaryStability
import all TopComb.Cohomology.LieGroups.UnitaryDeterminant
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.LieGroups.ChernSuspension
public import TopComb.Cohomology.LieGroups.UnitaryDeterminant
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Singular
public import TopComb.Homotopy.UnitaryStability

public section

/-!
# Restriction between special unitary groups

Restriction between special unitary groups. Removing a diagonal determinant
factor in the smaller block commutes with the inclusion of that block.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/SpecialUnitaryBlocks.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory Matrix.UnitaryGroup TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear

@[simp] theorem det_unitaryBlockMap (r m : ℕ) (A : Unitary m) :
    detCircle (unitaryBlockMap r m A) = detCircle A := by
  apply Circle.ext
  simp only [coe_detCircle]
  change (fromBlocksOne ℂ r m A).val.det = _
  simp [coe_fromBlocksOne, Matrix.det_fromBlocks_zero₂₁]

/-- The special unitary inclusion with an identity block in the first coordinates. -/
def specialUnitaryBlockMap (r m : ℕ) : C(SU m, SU (r+m)) := by
  let f := (unitaryBlockMap r m).comp (suInclusion m)
  have h (A : SU m) : detCircle (f A) = 1 := by
    rw [ContinuousMap.comp_apply, det_unitaryBlockMap, det_suInclusion]
  refine ⟨fun A => ⟨(f A).val, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨(f A).property, ?_⟩⟩,
    (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  simpa only [coe_detCircle, Circle.coe_one] using congrArg (fun z : Circle => (z : ℂ)) (h A)

private theorem block_section (r m : ℕ) (i : Fin m) (z : Circle) :
    unitaryBlockMap r m (unitaryDetSection i z) = unitaryDetSection (Fin.natAdd r i) z := by
  apply Subtype.ext
  ext a b
  change (fromBlocksOne ℂ r m (unitaryTorusHom (Fin m) (fun j => if j = i then z else 1))).val a b =
    (unitaryTorusHom (Fin (r+m)) (fun j => if j = Fin.natAdd r i then z else 1)).val a b
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;> refine Fin.addCases (fun k => ?_) (fun k => ?_) b
  all_goals simp [coe_unitaryTorusHom, Matrix.diagonal_apply, Fin.ext_iff,
    show ∀ (u : Fin r) (v : Fin m), (u : ℕ) ≠ r + (v : ℕ) from fun u v => by omega,
    show ∀ (u : Fin r) (v : Fin m), r + (v : ℕ) ≠ (u : ℕ) from fun u v => by omega]

private theorem inclusion_block (r m : ℕ) : (suInclusion (r+m)).comp (specialUnitaryBlockMap r m) =
    (unitaryBlockMap r m).comp (suInclusion m) := by
  ext x : 1
  rfl

private theorem retraction_block (r m : ℕ) (i : Fin m) :
    (specialUnitaryRetraction (Fin.natAdd r i)).comp (unitaryBlockMap r m) =
      (specialUnitaryBlockMap r m).comp (specialUnitaryRetraction i) := by
  ext x : 1
  have hi : Function.Injective (suInclusion (r+m)) := fun _ _ h => Subtype.ext (congrArg (fun A : Unitary (r+m) => A.val) h)
  apply hi
  simp only [ContinuousMap.comp_apply, inclusion_specialPart, det_unitaryBlockMap]
  change _ = unitaryBlockMap r m (suInclusion m (specialUnitaryRetraction i x))
  rw [inclusion_specialPart]
  have hmul (u v : Unitary m) : unitaryBlockMap r m (u⁻¹ * v) =
      (unitaryBlockMap r m u)⁻¹ * unitaryBlockMap r m v := by
    exact (map_mul (fromBlocksOne ℂ r m) u⁻¹ v).trans
      (congrArg (· * fromBlocksOne ℂ r m v) (map_inv (fromBlocksOne ℂ r m) u))
  rw [hmul]
  exact congrArg (fun A => A⁻¹ * unitaryBlockMap r m x) (block_section r m i (detCircle x)).symm

private theorem retraction_inclusion_id {m : ℕ} (i : Fin m) :
    (specialUnitaryRetraction i).comp (suInclusion m) = ContinuousMap.id _ :=
  ContinuousMap.ext (specialPart_inclusion i)

private theorem pi_map_eq {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {a : A} {b : B}
    {f g : C(A,B)} (h : f = g) (hf : f a = b) (hg : g a = b) {M : Type} (v : HomotopyGroup M A a) :
    HomotopyGroup.map f hf v = HomotopyGroup.map g hg v := by subst g; rfl

private theorem pi_retraction {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (i : C(A,X)) (p : C(X,A)) (h : p.comp i = ContinuousMap.id A)
    {a : A} {M : Type} (v : HomotopyGroup M A a) :
    HomotopyGroup.map p (DFunLike.congr_fun h a) (HomotopyGroup.map i rfl v) = v := by
  rw [HomotopyGroup.map_comp_apply]
  exact (pi_map_eq h _ rfl v).trans (HomotopyGroup.map_id_apply v)

private theorem pi_square {A B X Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] (i : C(A,X)) (j : C(B,Y))
    (f : C(A,B)) (g : C(X,Y)) (h : j.comp f = g.comp i) {a : A} {M : Type}
    (v : HomotopyGroup M A a) :
    HomotopyGroup.map j rfl (HomotopyGroup.map f rfl v) =
      HomotopyGroup.map g (DFunLike.congr_fun h.symm a) (HomotopyGroup.map i rfl v) := by
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  simp only [h]

/-- A retract of an `n`-connected map is `n`-connected. -/
private theorem connected_retract {A B X Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] (i : C(A,X)) (p : C(X,A)) (j : C(B,Y))
    (q : C(Y,B)) (f : C(A,B)) (g : C(X,Y)) (hp : p.comp i = ContinuousMap.id A)
    (hq : q.comp j = ContinuousMap.id B) (hi : j.comp f = g.comp i) (hr : q.comp g = f.comp p)
    {n : ℕ} (hg : g.IsNConnected n) : f.IsNConnected n := by
  have hpa (a : A) : p (i a) = a := DFunLike.congr_fun hp a
  have hqb (b : B) : q (j b) = b := DFunLike.congr_fun hq b
  have hia (a : A) : j (f a) = g (i a) := DFunLike.congr_fun hi a
  have hrx (x : X) : q (g x) = f (p x) := DFunLike.congr_fun hr x
  constructor
  · intro b
    obtain ⟨x, hx⟩ := hg.exists_joined (j b)
    exact ⟨p x, hrx x ▸ hqb b ▸ hx.map q.continuous⟩
  · intro k hk a v w hv
    have inj (y : Y) (hy : g (i a) = y) : Function.Injective (HomotopyGroup.map (N := Fin k) g hy) := by
      subst y; exact hg.injective k hk (i a)
    have same := congrArg (HomotopyGroup.map j rfl) hv
    rw [pi_square i j f g hi, pi_square i j f g hi] at same
    have t := inj _ (hia a).symm same
    exact (pi_retraction i p hp v).symm.trans ((congrArg (HomotopyGroup.map p (hpa a)) t).trans
      (pi_retraction i p hp w))
  · intro k hk a v
    have hz : j (f a) = g (i a) := hia a
    obtain ⟨w, hw⟩ := hg.surjective k hk (i a) (HomotopyGroup.map j hz v)
    refine ⟨HomotopyGroup.map p (hpa a) w, ?_⟩
    have t := congrArg (HomotopyGroup.map q (hz ▸ hqb (f a))) hw
    rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply] at t
    rw [HomotopyGroup.map_comp_apply]
    exact (pi_map_eq hr.symm _ _ w).trans (t.trans
      ((pi_map_eq hq _ rfl v).trans (HomotopyGroup.map_id_apply v)))

/-- The block inclusion `SU(m) → SU(r+m)` is `2m`-connected for every positive `m`. -/
theorem special_unitary_blocks_connected (r m : ℕ) (hm : 0 < m) :
    (specialUnitaryBlockMap r m).IsNConnected (2*m) := by
  let i : Fin m := ⟨0, hm⟩
  exact connected_retract (suInclusion m) (specialUnitaryRetraction i)
    (suInclusion (r+m)) (specialUnitaryRetraction (Fin.natAdd r i)) _ _
    (retraction_inclusion_id i) (retraction_inclusion_id _) (inclusion_block r m)
    (retraction_block r m i) (unitary_blocks_connected r m)

/-- Restriction to the smaller special unitary group is an isomorphism in every degree below
`2m`, with arbitrary abelian coefficients. -/
theorem special_unitary_block_cohomology (r m k : ℕ) (hk : k < 2*m) (M : ModuleCat.{0} ℤ) :
    IsIso (pull (specialUnitaryBlockMap r m) M k) :=
  (special_unitary_blocks_connected r m (by omega)).isIso_singularCohomologyMap ℤ ℤ M hk

/-- The endpoint injection into `H⁴(SU(2); M)` shows that `H⁴(SU(n); M) = 0`. -/
theorem special_unitary_degree_four_vanishes (n : ℕ) (hn : 2 ≤ n) (M : ModuleCat.{0} ℤ) :
    Subsingleton (H (SU n) M 4) := by
  let e := (Homeomorph.ulift.trans specialUnitaryTwoSphere.symm :
    _root_.TopCat.sphere.{0} 3 ≃ₜ SU 2).toHomotopyEquiv
  have h₄ : Subsingleton (H (_root_.TopCat.sphere.{0} 3) M 4) := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_topCatSphere_of_ne ℤ M 3 3 (by decide))
  have : IsIso (pull e.toFun M 4) := e.isIso_singularCohomologyMap integers ℤ M 4
  have h₂ : Subsingleton (H (SU 2) M 4) := ⟨fun _ _ => (asIso (pull e.toFun M 4)).toLinearEquiv.injective (h₄.elim _ _)⟩
  let r := n-2
  have inj := (ModuleCat.mono_iff_injective _).mp
    ((special_unitary_blocks_connected r 2 (by decide)).mono_singularCohomologyMap ℤ ℤ M (by decide : 4 ≤ 2*2))
  have hz : Subsingleton (H (SU (r+2)) M 4) := inj.subsingleton
  exact (congrArg (fun j => Subsingleton (H (SU j) M 4)) (show r+2=n by dsimp [r]; omega)).mp hz

/-- The determinant-circle product gives `H⁴(U(n); M) ≅ M` for every rank at least two. -/
theorem unitary_degree_four (n : ℕ) (hn : 2 ≤ n) (M : ModuleCat.{0} ℤ) :
    Nonempty (H (Unitary n) M 4 ≃ₗ[ℤ] M) := by
  let c := EuclideanSpace.sphereHomeomorphCircle.symm.trans Homeomorph.ulift.symm
  let e := ((unitaryDetHomeomorph (⟨0, by omega⟩ : Fin n)).trans (c.prodCongr (Homeomorph.refl (SU n)))).toHomotopyEquiv
  let Y := _root_.TopCat.of (SU n)
  let x₀ : _root_.TopCat.sphere.{0} 1 := ⟨⟨EuclideanSpace.single 0 1,by simp⟩⟩
  have : IsIso (pull e.toFun M 4) := e.isIso_singularCohomologyMap integers ℤ M 4
  have := special_unitary_degree_four_vanishes n hn M
  obtain ⟨t⟩ := special_unitary_degree_three n hn M
  let p :=
    LinearEquiv.ofBijective (LinearMap.snd ℤ (H (SU n) M 4) (H (SU n) M 3)) ⟨fun a b h => Prod.ext (Subsingleton.elim _ _) h,
      fun y => ⟨(0,y), rfl⟩⟩
  exact ⟨(asIso (pull e.toFun M 4)).toLinearEquiv.symm ≪≫ₗ
    _root_.TopCat.singularCohomologySphereProdSlantEquiv M Y x₀ 3 ≪≫ₗ p ≪≫ₗ t⟩

end TopComb.Geometry
