module

public import TopComb.MW.Main.LMLTubeBelt
public import TopComb.MW.LML.AssemblyProduct
public import TopComb.MW.LML.FixedAngularModel
public import TopComb.MW.LML.TubeStableWallCoordinates

@[expose] public section

/-! # The angular cap and its marked wall in the stabilized cubical belt -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ

/-- The cap of the belt with its closed centered normal cube. -/
def beltCap (k s : ℕ) (t : ℝ) : Set (BeltParam k s) :=
  {u | u.1.1 ∈ angularSide k t true ∧ (u.1.2,u.2) ∈ closedBall (0 : ℝ × V s) 1}

theorem beltCap_subset_sphere (k s : ℕ) (t : ℝ) : beltCap k s t ⊆ beltSphere k s := by
  intro u hu
  have eq := mem_sphere_zero_iff_norm.1 hu.1.1
  obtain ⟨time,normal⟩ := max_le_iff.1 (mem_closedBall_zero_iff.1 hu.2)
  change ‖u.1.1‖=1 at eq
  exact mem_sphere_zero_iff_norm.2 (by
    simp only [Prod.norm_def,eq,max_eq_left time,max_eq_left normal])

/-- The central marked point over an angular parameter in the belt sphere. -/
def beltZero {k : ℕ} (s : ℕ) (x : CubeBd (k+1)) : beltSphere k s :=
  ⟨((x.val,0),0),mem_sphere_zero_iff_norm.2 (by
    simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg x.val)]
    exact mem_sphere_zero_iff_norm.1 x.2)⟩

theorem beltZero_center {k s : ℕ} (x : CubeBd (k+1)) : (beltZero s x).val ∈ beltCenter k s :=
  ⟨mem_sphere_zero_iff_norm.2 (by
    change max ‖x.val‖ ‖(0 : ℝ)‖ = 1
    rw [norm_zero,max_eq_left (norm_nonneg x.val)]
    exact mem_sphere_zero_iff_norm.1 x.2),rfl⟩

/-- The two angular inequalities agree under a sphere map near each marked
point of the wall. The strict inequality also detects points on the wall. -/
def BeltWallSides {k s : ℕ} (G : PLEquiv (beltSphere k s) (beltSphere k s)) (t : ℝ) : Prop :=
  ∀ (x : V (k+1)) (hx : x ∈ CubeBd (k+1)), angularHeight k x=t →
    ∀ᶠ y : beltSphere k s in 𝓝 (beltZero s ⟨x,hx⟩),
      (angularHeight k y.val.1.1 ≤ t ↔ angularHeight k (G.toHomeomorph y).val.1.1 ≤ t) ∧
      (angularHeight k y.val.1.1 < t ↔ angularHeight k (G.toHomeomorph y).val.1.1 < t)

/-- The chosen angular cap parametrization and the transverse coordinates
of its full closed product. The boundary parametrization uses the same
literal wall embedding as repeated stabilization. -/
structure BeltCapChart (k p r : ℕ) (t : ℝ) where
  angular : PLEquiv (Cube k) (angularSide k t true)
  angular_edge : ∀ (x : Cube k), x.val ∈ CubeBd k → (angular.toHomeomorph x).val = Fin.snoc x.val t
  angular_wall : ∀ x : Cube k, angularHeight k (angular.toHomeomorph x).val=t ↔ x.val ∈ CubeBd k
  chart : PLEquiv (Cube k ×ˢ Cube ((p+1)+r)) (beltCap k (p+r) t)
  eval : ∀ z : Cube k ×ˢ Cube ((p+1)+r), (chart.toHomeomorph z).val =
    (((angular.toHomeomorph ⟨z.val.1,z.2.1⟩).val,(TubeStableWall.normal p r z.val.2).1),(TubeStableWall.normal p r z.val.2).2)

namespace BeltCapChart

variable {k p r : ℕ} {t : ℝ}

/-- Tensor the prescribed cap disk with the isometry of centered normals. -/
theorem nonempty (k p r : ℕ) (ht : t ∈ Ioo (-1) 1) : Nonempty (BeltCapChart k p r t) := by
  obtain ⟨a,ae,ah⟩ := exists_angularDisk k true ht
  let L := TubeStableWall.normal p r
  have norm (w : V ((p+1)+r)) : ‖L w‖=‖w‖ := TubeStableWall.normal_norm w
  let b : PLEquiv (Cube ((p+1)+r)) (closedBall (0 : ℝ × V (p+r)) 1) := PLEquiv.ofInverse L L.symm
    (isPLOn_continuousAffineMap L.toContinuousLinearMap.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap L.symm.toContinuousLinearMap.toContinuousAffineMap _)
    (fun w hw => mem_closedBall_zero_iff.2 ((norm w).symm ▸ mem_closedBall_zero_iff.1 hw))
    (fun w hw => mem_closedBall_zero_iff.2 (by rw [←norm,L.apply_symm_apply]; exact mem_closedBall_zero_iff.1 hw))
    (fun w _ => L.symm_apply_apply w) (fun w _ => L.apply_symm_apply w)
  obtain ⟨m,hm⟩ := exists_product_map a b
  let T := (ContinuousLinearEquiv.prodAssoc ℝ (V (k+1)) ℝ (V (p+r))).symm
  let c : PLEquiv (angularSide k t true ×ˢ closedBall (0 : ℝ × V (p+r)) 1) (beltCap k (p+r) t) :=
    PLEquiv.ofInverse T T.symm
      (isPLOn_continuousAffineMap T.toContinuousLinearMap.toContinuousAffineMap _)
      (isPLOn_continuousAffineMap T.symm.toContinuousLinearMap.toContinuousAffineMap _)
      (fun _ h => h) (fun _ h => h) (fun z _ => T.symm_apply_apply z) (fun z _ => T.apply_symm_apply z)
  refine ⟨a,fun x hx => ae x.val hx,ah,m.trans c,fun z => ?_⟩
  change T (m.toHomeomorph z).val = _
  rw [hm]
  rfl

/-- View a cap coordinate directly as a point of the ambient belt sphere. -/
def sphereMap (C : BeltCapChart k p r t) (z : Cube k ×ˢ Cube ((p+1)+r)) : beltSphere k (p+r) :=
  ⟨(C.chart.toHomeomorph z).val,beltCap_subset_sphere _ _ _ (C.chart.toHomeomorph z).2⟩

theorem continuous_sphereMap (C : BeltCapChart k p r t) : Continuous C.sphereMap :=
  (continuous_subtype_val.comp C.chart.toHomeomorph.continuous).subtype_mk _

/-- The boundary cylinder agrees pointwise with the stabilized wall. -/
theorem edge (C : BeltCapChart k p r t) (z : Cube k ×ˢ Cube ((p+1)+r)) (hz : z.val.1 ∈ CubeBd k) :
    (C.chart.toHomeomorph z).val = TubeStableWall.embed p r t z.val := by
  rw [C.eval,C.angular_edge _ hz]
  rfl

theorem wall (C : BeltCapChart k p r t) (z : Cube k ×ˢ Cube ((p+1)+r)) :
    angularHeight k (C.chart.toHomeomorph z).val.1.1=t ↔ z.val.1 ∈ CubeBd k := by
  rw [C.eval]
  exact C.angular_wall _

end BeltCapChart

end TopComb.MW.LinearFrame.LML
