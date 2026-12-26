module

public import TopComb.SimpleHomotopyTypes.Extensions
public import TopComb.TransformationGroups.OverHigherDisksSpheres
import TopComb.MiddleDimension.SphereProducts
import TopComb.Homotopy.Backport.Deps

/-!
# The group of classes of maps of a sphere

Let `X` be a simply connected space and let `S = |∂Δⁿ⁺³|`, a sphere of dimension `n + 2`. The set
`Cls S X` of homotopy classes of maps `S → X` is in bijection with `πₙ₊₂(X, x)` for all points `x`,
and it carries the structure of an abelian group.

* `TopComb.SimpleHomotopy.sphClass`, `TopComb.SimpleHomotopy.sphGroup`: the bijection and the group
  structure;
* `TopComb.SimpleHomotopy.sphClass_mul`: the bijections are isomorphisms for all base points;
* `TopComb.SimpleHomotopy.postHom`: the composition with a class `X → Y` is a homomorphism;
* `TopComb.SimpleHomotopy.eq_zero_iff_isNull`: the zero is the class of the constant maps;
* `TopComb.SimpleHomotopy.exists_eq_zsmul_one`, `TopComb.SimpleHomotopy.zsmul_one_injective`: the
  group `Cls S S` is infinite cyclic with the class of the identity as a generator.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike Topology
open Set TauCeti
open scoped Topology.Homotopy

/-- The unit sphere of dimension `n`. -/
local notation "UnitSphere" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

namespace TopComb.SimpleHomotopy

variable {n : ℕ}

variable (n) in
/-- A homeomorphism from the boundary of a simplex to the unit sphere. -/
def sphHomeo : SphPoly (n + 1) ≃ₜ UnitSphere n := (nonempty_homeomorph_sph n).some

variable (n) in
/-- The class of the homeomorphism from the boundary of a simplex to the unit sphere. -/
def toUnit : Cls (SphPoly (n + 1)) (UnitSphere n) := cls (sphHomeo n : C(SphPoly (n + 1), _))

variable (n) in
/-- The class of the inverse homeomorphism. -/
def ofUnit : Cls (UnitSphere n) (SphPoly (n + 1)) :=
  cls ((sphHomeo n).symm : C(_, SphPoly (n + 1)))

theorem ofUnit_comp_toUnit : ofUnit n ⊚ toUnit n = one _ := symm_comp_homeomorph _

theorem toUnit_comp_ofUnit : toUnit n ⊚ ofUnit n = one _ := comp_symm_homeomorph _

instance simplyConnectedSpace_sphPoly : SimplyConnectedSpace (SphPoly (n + 3)) :=
  have := simplyConnectedSpace_euclideanSphere (m := n + 2) (by omega)
  (sphHomeo (n + 2)).toHomotopyEquiv.simplyConnectedSpace

section Group

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of maps of a sphere that belongs to an element of a homotopy group. -/
def sphClass (x : X) (a : HomotopyGroup (Fin (n + 2)) X x) : Cls (SphPoly (n + 3)) X :=
  (sphereClass x a : Cls (UnitSphere (n + 2)) X) ⊚ toUnit (n + 2)

theorem sphClass_mk (x : X) (p : Ω^ (Fin (n + 2)) X x) :
    sphClass x ⟦p⟧ = cls (GenLoop.toSphere p) ⊚ toUnit (n + 2) := rfl

theorem sphClass_map {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y)
    (a : HomotopyGroup (Fin (n + 2)) X x) :
    sphClass y (HomotopyGroup.map f hf a) = cls f ⊚ sphClass x a := by
  induction a using Quotient.inductionOn with | h p =>
  rw [HomotopyGroup.map_mk, sphClass_mk, sphClass_mk, GenLoop.toSphere_map, ← cls_comp,
    comp_assoc]

theorem sphClass_transport {x y : X} (γ : Path x y) (a : HomotopyGroup (Fin (n + 2)) X x) :
    sphClass y (homotopyGroupMulEquivOfPath γ a) = sphClass x a := by
  induction a using Quotient.inductionOn with | h p =>
  refine (congrArg (sphClass y) ((homotopyGroupMulEquivOfPath_apply γ _).trans
    (homotopyGroupTransport_mk γ p))).trans ?_
  exact congrArg (· ⊚ toUnit (n + 2)) (SimpleHomotopy.cls_eq.2
    (TauCeti.GenLoop.collarHomotopyAlong γ p).homotopic_toSphere).symm

theorem isNull_sphClass_iff {x : X} {a : HomotopyGroup (Fin (n + 2)) X x} :
    IsNull (sphClass x a) ↔ a = 1 := by
  induction a using Quotient.inductionOn with | h p =>
  refine Iff.trans ?_ (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).symm
  rw [← isNull_cls]
  change IsNull (cls (GenLoop.toSphere p) ⊚ toUnit (n + 2)) ↔ _
  refine ⟨fun h => ?_, fun h => h.comp_right _⟩
  have h₁ := h.comp_right (ofUnit (n + 2))
  rwa [comp_assoc, toUnit_comp_ofUnit, comp_one] at h₁

variable [SimplyConnectedSpace X] [SimplyConnectedSpace Y]

theorem bijective_sphClass (x : X) : Function.Bijective (sphClass (n := n) x) := by
  have h : Function.Bijective fun φ : Cls (UnitSphere (n + 2)) X => φ ⊚ toUnit (n + 2) :=
    Function.bijective_iff_has_inverse.2 ⟨fun φ => φ ⊚ ofUnit (n + 2), fun φ => by
      change (φ ⊚ _) ⊚ _ = φ
      rw [comp_assoc, toUnit_comp_ofUnit, comp_one], fun φ => by
      change (φ ⊚ _) ⊚ _ = φ
      rw [comp_assoc, ofUnit_comp_toUnit, comp_one]⟩
  exact h.comp (bijective_sphereClass x)

/-- The bijection between a homotopy group and the classes of maps of a sphere. -/
def sphEquiv (x : X) : Additive (HomotopyGroup (Fin (n + 2)) X x) ≃ Cls (SphPoly (n + 3)) X :=
  Additive.toMul.trans (Equiv.ofBijective _ (bijective_sphClass x))

/-- **The abelian group of classes of maps of a sphere** of dimension at least `2` to a simply
connected space. -/
@[instance_reducible]
def sphGroup : AddCommGroup (Cls (SphPoly (n + 3)) X) :=
  (sphEquiv (Classical.arbitrary X)).symm.addCommGroup

attribute [local instance] sphGroup

theorem sphClass_mul (x : X) (a b : HomotopyGroup (Fin (n + 2)) X x) :
    sphClass x (a * b) = sphClass x a + sphClass x b := by
  let x₀ := Classical.arbitrary X
  have h₀ : ∀ a b : HomotopyGroup (Fin (n + 2)) X x₀,
      sphClass x₀ (a * b) = sphClass x₀ a + sphClass x₀ b := fun a b => by
    have h := (sphEquiv (n := n) x₀).symm_apply_apply
    change _ = sphEquiv x₀ ((sphEquiv x₀).symm (sphEquiv x₀ (.ofMul a)) +
      (sphEquiv x₀).symm (sphEquiv x₀ (.ofMul b)))
    rw [h, h]
    rfl
  let γ := PathConnectedSpace.somePath x x₀
  rw [← sphClass_transport γ, ← sphClass_transport γ a, ← sphClass_transport γ b, map_mul, h₀]

/-- The isomorphism from a homotopy group to the group of classes of maps of a sphere. -/
def sphHom (x : X) : Additive (HomotopyGroup (Fin (n + 2)) X x) →+ Cls (SphPoly (n + 3)) X :=
  AddMonoidHom.mk' (fun a => sphClass x a.toMul) fun a b => sphClass_mul x a.toMul b.toMul

theorem sphHom_apply (x : X) (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    sphHom x a = sphClass x a.toMul := rfl

/-- The composition with a class `X → Y`. -/
def postHom (χ : Cls X Y) : Cls (SphPoly (n + 3)) X →+ Cls (SphPoly (n + 3)) Y :=
  AddMonoidHom.mk' (fun φ => χ ⊚ φ) fun φ ψ => by
    obtain ⟨f, rfl⟩ := exists_cls χ
    let x := Classical.arbitrary X
    obtain ⟨a, rfl⟩ := (bijective_sphClass x).2 φ
    obtain ⟨b, rfl⟩ := (bijective_sphClass x).2 ψ
    rw [← sphClass_mul, ← sphClass_map f rfl, ← sphClass_map f rfl, ← sphClass_map f rfl,
      ← sphClass_mul]
    exact congrArg _ (map_mul (HomotopyGroup.mapHom f rfl) a b)

theorem postHom_apply (χ : Cls X Y) (φ : Cls (SphPoly (n + 3)) X) : postHom χ φ = χ ⊚ φ := rfl

theorem comp_add (χ : Cls X Y) (φ ψ : Cls (SphPoly (n + 3)) X) :
    χ ⊚ (φ + ψ) = χ ⊚ φ + χ ⊚ ψ := (postHom χ).map_add φ ψ

theorem comp_zero (χ : Cls X Y) : χ ⊚ (0 : Cls (SphPoly (n + 3)) X) = 0 := (postHom χ).map_zero

theorem comp_neg (χ : Cls X Y) (φ : Cls (SphPoly (n + 3)) X) : χ ⊚ (-φ) = -(χ ⊚ φ) :=
  (postHom χ).map_neg φ

theorem comp_zsmul (χ : Cls X Y) (a : ℤ) (φ : Cls (SphPoly (n + 3)) X) :
    χ ⊚ (a • φ) = a • χ ⊚ φ := (postHom χ).map_zsmul a φ

/-- **The zero is the class of the constant maps.** -/
theorem eq_zero_iff_isNull {φ : Cls (SphPoly (n + 3)) X} : φ = 0 ↔ IsNull φ := by
  let x := Classical.arbitrary X
  have h : IsNull (0 : Cls (SphPoly (n + 3)) X) := by
    rw [← map_zero (sphHom x)]
    exact isNull_sphClass_iff.2 rfl
  exact ⟨fun h' => h' ▸ h, fun h' => h'.eq h⟩

theorem sphHom_sphereGenLoop :
    haveI := simplyConnectedSpace_euclideanSphere (m := n + 2) (by omega)
    sphHom (TauCeti.sphereNorthPole (n + 2)) (.ofMul ⟦sphereGenLoop (n + 2)⟧) =
      toUnit (n + 2) := by
  have h : GenLoop.toSphere (sphereGenLoop (n + 2)) = .id _ := by
    ext y : 1
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective (n + 2) y
    rw [GenLoop.toSphere_cubeToSphere]
    exact sphereGenLoop_apply z
  exact (congrArg (fun f => cls f ⊚ toUnit (n + 2)) h).trans (one_comp _)

/-- The class of the identity generates the group of classes of maps of a sphere to itself. -/
theorem exists_eq_zsmul_one (φ : Cls (SphPoly (n + 3)) (SphPoly (n + 3))) :
    ∃ a : ℤ, φ = a • one _ := by
  have := simplyConnectedSpace_euclideanSphere (m := n + 2) (by omega)
  let N := TauCeti.sphereNorthPole (n + 2)
  obtain ⟨b, hb⟩ := (bijective_sphClass N).2 (toUnit (n + 2) ⊚ φ)
  obtain ⟨a, ha⟩ := MiddleDimension.exists_zsmul_sphereGen
    (MiddleDimension.hur N (n + 1) (.ofMul b))
  have hb' := (MiddleDimension.bijective_hur (MiddleDimension.isNConnected_unitSphere n) N).1
    (ha.trans (map_zsmul (MiddleDimension.hur N (n + 1)) a
      (.ofMul ⟦sphereGenLoop (n + 2)⟧)).symm)
  have h₁ := sphHom_sphereGenLoop (n := n)
  have h₂ : toUnit (n + 2) ⊚ φ = a • toUnit (n + 2) := by
    rw [← hb, ← h₁, ← map_zsmul, ← hb']
    rfl
  refine ⟨a, ?_⟩
  rw [← one_comp φ, ← ofUnit_comp_toUnit, comp_assoc, h₂, comp_zsmul]

/-- The class of the identity of a sphere has infinite order. -/
theorem zsmul_one_injective {a b : ℤ}
    (h : a • one (SphPoly (n + 3)) = b • one (SphPoly (n + 3))) : a = b := by
  have := simplyConnectedSpace_euclideanSphere (m := n + 2) (by omega)
  have h₁ := congrArg (toUnit (n + 2) ⊚ ·) h
  simp only [comp_zsmul, comp_one] at h₁
  rw [← sphHom_sphereGenLoop, ← map_zsmul, ← map_zsmul] at h₁
  have h₂ : sphereGenLoopClass (n + 2) ^ a = sphereGenLoopClass (n + 2) ^ b :=
    (bijective_sphClass (TauCeti.sphereNorthPole (n + 2))).1 h₁
  exact injective_zpow_iff_not_isOfFinOrder.2
    (orderOf_eq_zero_iff.1 (orderOf_sphereGenLoopClass (n + 1))) h₂

/-- The precomposition with a class of maps of the sphere is the multiplication by an integer. -/
theorem exists_comp_eq_zsmul (c : Cls (SphPoly (n + 3)) (SphPoly (n + 3))) :
    ∃ a : ℤ, ∀ {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
      (φ : Cls (SphPoly (n + 3)) X), φ ⊚ c = a • φ := by
  obtain ⟨a, rfl⟩ := exists_eq_zsmul_one c
  exact ⟨a, fun φ => by rw [comp_zsmul, comp_one]⟩

end Group

end TopComb.SimpleHomotopy
