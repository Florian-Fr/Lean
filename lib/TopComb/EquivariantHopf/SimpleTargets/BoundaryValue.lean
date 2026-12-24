module

public import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.FreeHomotopy
public import PaperLib.AlgebraicTopology.Homotopy.RelativeHurewicz.FaceRelation
public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
import all PaperLib.AlgebraicTopology.Homotopy.RelativeHurewicz.FaceRelation
import TopComb.Polytope.Cube

/-!
# Values of the boundaries of cubes in an `n`-simple space

T. tom Dieck, *Transformation Groups*, Section II.3, pp. 114–116. Let `Z` be a path connected
`n`-simple space, so that `πₙ(Z) = [Sⁿ, Z]` (`TopologicalSpace.IsNSimpleAt.freeSphereEquiv`), let
`B ⊆ Y` and let `h : B → Z` be a map. A cube `c : (Iⁿ⁺¹, ∂Iⁿ⁺¹) → (Y, B)` has a value in `πₙ(Z)`:
the class of `h ∘ c` on `∂Iⁿ⁺¹` (`TopComb.SimpleTarget.cubeValue`). Here `n ≥ 2` and `B` need not be
simply connected.

The main result is the relation between the faces of an `(n + 2)`-cube whose faces of codimension
two go to `B`: the alternating sum of the values of the faces is zero
(`TopComb.SimpleTarget.sum_faceValue_eq_zero`). It follows from the corresponding relation for
relative homotopy groups, applied to the union of the faces of codimension two of the cube, which is
simply connected.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti TauCeti.RelHomotopyGroup unitInterval CategoryTheory
open scoped Topology.Homotopy

namespace TopComb.SimpleTarget

/-! ### Skeleta of the cube -/

/-- The points of the cube with at most `r ≥ 1` coordinates different from `0` and `1` form an
`(r - 1)`-connected space. -/
theorem isNConnected_cubeSkeleton {m r : ℕ} (hr : 1 ≤ r) {A : Set (Fin m → I)}
    (hA : ∀ x, x ∈ A ↔ (Finset.univ.filter fun j ↦ ¬ (x j = 0 ∨ x j = 1)).card ≤ r) :
    TopologicalSpace.IsNConnected (r - 1) A := by
  classical
  have h1 : TopologicalSpace.IsNConnected (r - 1) (Polytope.skeleton (Polytope.cube m) r) := by
    have := Polytope.connGE_skeleton (Polytope.isPolytope_cube m) ⟨0, Polytope.zero_mem_cube m⟩ r
    rw [show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega] at this
    exact connGE_natCast_iff.1 this
  have h3 (t : I) : |2 * (t : ℝ) - 1| < 1 ↔ ¬ (t = 0 ∨ t = 1) := by
    rw [abs_lt, not_or, ← ne_eq, ← ne_eq, ← unitInterval.pos_iff_ne_zero,
      ← unitInterval.lt_one_iff_ne_one, ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe]
    simp only [Icc.coe_zero, Icc.coe_one]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  let e : A ≃ₜ Polytope.skeleton (Polytope.cube m) r :=
    { toFun := fun x ↦ ⟨fun j ↦ 2 * (x.1 j : ℝ) - 1, Polytope.mem_skeleton_cube.2
        ⟨Polytope.mem_cube.2 fun j ↦ abs_le.2 ⟨by linarith [(x.1 j).2.1],
          by linarith [(x.1 j).2.2]⟩,
          by simpa only [h3] using (hA x).1 x.2⟩⟩
      invFun := fun y ↦ ⟨fun j ↦ ⟨(y.1 j + 1) / 2, by
          have := abs_le.1 (Polytope.mem_cube.1 (Polytope.mem_skeleton_cube.1 y.2).1 j)
          constructor <;> linarith⟩, (hA _).2 (by
          refine le_of_eq_of_le ?_ (Polytope.mem_skeleton_cube.1 y.2).2
          congr 1
          refine Finset.filter_congr fun j _ ↦ ?_
          rw [← h3]
          congr! 2
          simp only
          ring)⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp only; ring
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun j ↦ by
        have := (continuous_apply j).comp (continuous_subtype_val (p := (· ∈ A)))
        exact (continuous_const.mul (continuous_subtype_val.comp this)).sub continuous_const) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun j ↦ Continuous.subtype_mk (by
        have := (continuous_apply j).comp
          (continuous_subtype_val (p := (· ∈ Polytope.skeleton (Polytope.cube m) r)))
        exact (this.add continuous_const).div_const 2) _) _ }
  exact e.isNConnected_space_iff.2 h1

/-- The boundary of the cube `Iⁿ⁺¹`, `n = d + 2`, is `(n - 1)`-connected. -/
theorem isNConnected_cubeBoundary (d : ℕ) :
    TopologicalSpace.IsNConnected (d + 1) (Cube.boundary (Fin (d + 3))) := by
  refine isNConnected_cubeSkeleton (r := d + 2) (by omega) fun x ↦ ?_
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ (α := Fin (d + 3)))
    fun j ↦ x j = 0 ∨ x j = 1
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h1 : x ∈ Cube.boundary (Fin (d + 3)) ↔
      0 < (Finset.univ.filter fun j ↦ x j = 0 ∨ x j = 1).card := by
    simp [Finset.card_pos, Finset.Nonempty, Cube.boundary]
  rw [h1]
  omega

/-- The boundary of the cube of dimension at least `3` is simply connected. -/
instance simplyConnectedSpace_cubeBoundary (d : ℕ) :
    SimplyConnectedSpace (Cube.boundary (Fin (d + 3))) :=
  (isNConnected_cubeBoundary d).simplyConnectedSpace (by omega)

/-- The union of the faces of codimension two of the cube. -/
def ridges (m : ℕ) : Set (Fin m → I) :=
  {x | ∃ i j, i ≠ j ∧ (x i = 0 ∨ x i = 1) ∧ (x j = 0 ∨ x j = 1)}

instance simplyConnectedSpace_ridges (d : ℕ) : SimplyConnectedSpace (ridges (d + 4)) := by
  refine (isNConnected_cubeSkeleton (r := d + 2) (by omega) fun x ↦ ?_).simplyConnectedSpace
    (by omega)
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ (α := Fin (d + 4)))
    fun j ↦ x j = 0 ∨ x j = 1
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h1 : x ∈ ridges (d + 4) ↔ 1 < (Finset.univ.filter fun j ↦ x j = 0 ∨ x j = 1).card := by
    simp only [Finset.one_lt_card, Finset.mem_filter, Finset.mem_univ, true_and, ridges,
      mem_ofPred_eq]
    exact ⟨fun ⟨i, j, h, hi, hj⟩ ↦ ⟨i, hi, j, hj, h⟩, fun ⟨i, hi, j, hj, h⟩ ↦ ⟨i, j, h, hi, hj⟩⟩
  rw [h1]
  omega

/-! ### Classes of spheres and boundaries of relative classes -/

section Value

variable {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] {n : ℕ} [NeZero n]
  (hZ : TopologicalSpace.IsNSimple n Z) (z₀ : Z)

/-- The class in `πₙ(Z, z₀)` of a free homotopy class of maps `Sⁿ → Z`, for `n`-simple `Z`. -/
def sphereValue : ContinuousMap.FreeHomotopySet
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) Z ≃ π_ n Z z₀ :=
  (TopologicalSpace.IsNSimpleAt.freeSphereEquiv (hZ z₀)).symm

theorem toFreeSphere_transport {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    (a : π_ n X x) :
    HomotopyGroup.toFreeSphere (homotopyGroupTransport γ a) = HomotopyGroup.toFreeSphere a := by
  induction a using Quotient.inductionOn with
  | h f =>
    rw [homotopyGroupTransport_mk, HomotopyGroup.toFreeSphere_mk, HomotopyGroup.toFreeSphere_mk,
      ContinuousMap.FreeHomotopySet.mk_eq_mk_iff]
    exact (TauCeti.GenLoop.collarHomotopyAlong γ f).homotopic_toSphere.symm

theorem sphereValue_eq_one_iff {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Z)} :
    sphereValue hZ z₀ (.mk f) = 1 ↔ f.Nullhomotopic := by
  rw [sphereValue, Equiv.symm_apply_eq, TopologicalSpace.IsNSimpleAt.freeSphereEquiv_apply,
    HomotopyGroup.toFreeSphere_one, ContinuousMap.FreeHomotopySet.mk_eq_mk_iff]
  refine ⟨fun h ↦ ⟨z₀, h⟩, fun ⟨z, h⟩ ↦ h.trans ?_⟩
  exact ⟨{
    toFun := fun p ↦ PathConnectedSpace.somePath z z₀ p.1
    map_zero_left := by simp
    map_one_left := by simp }⟩

theorem sphereValue_toFreeSphere {z : Z} (a : π_ n Z z) :
    sphereValue hZ z₀ (HomotopyGroup.toFreeSphere a) = hZ.homotopyGroupMulEquiv z z₀ a := by
  let γ : Path z z₀ := PathConnectedSpace.somePath z z₀
  rw [hZ.homotopyGroupMulEquiv_apply_of_path γ, sphereValue, Equiv.symm_apply_eq,
    TopologicalSpace.IsNSimpleAt.freeSphereEquiv_apply, toFreeSphere_transport]

/-- The value of a class of the relative homotopy group `πₙ₊₁(Y, B, b)` under a map `h : B → Z`: the
image of its boundary in `πₙ(Z, z₀)`. -/
def boundaryValue (X : BasedTopPair.{0}) (h : C(X.pair.snd, Z)) :
    RelHomotopyGroup (Fin n) X →* π_ n Z z₀ :=
  (hZ.homotopyGroupMulEquiv _ _).toMonoidHom.comp ((HomotopyGroup.mapHom h rfl).comp boundaryHom)

theorem boundaryValue_apply (X : BasedTopPair.{0}) (h : C(X.pair.snd, Z))
    (a : RelHomotopyGroup (Fin n) X) :
    boundaryValue hZ z₀ X h a = sphereValue hZ z₀
      (.mapRight h (HomotopyGroup.toFreeSphere (boundary a))) := by
  rw [← HomotopyGroup.toFreeSphere_map h rfl, sphereValue_toFreeSphere,
    ← boundaryHom_apply a]
  rfl

end Value

/-! ### Values of cubes -/

/-- The free homotopy class of the map `Sⁿ → ∂Iⁿ⁺¹`, `n = d + 2`, which is the boundary of the class
of the identity in `πₙ₊₁(Iⁿ⁺¹, ∂Iⁿ⁺¹)`. -/
def cubeSphere (d : ℕ) : ContinuousMap.FreeHomotopySet
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2 + 1))) 1) (Cube.boundary (Fin (d + 3))) :=
  HomotopyGroup.toFreeSphere (boundary (pairClass (Y := TopCat.of (Fin (d + 3) → I))
    (B := Cube.boundary (Fin (d + 3))) ⟨0, 0, .inl rfl⟩ (toProdCube (.id _))
    (mapsTo_toProdCube (mapsTo_id _))))

section Cube

variable {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] {d : ℕ}
  (hZ : TopologicalSpace.IsNSimple (d + 2) Z) (z₀ : Z)

/-- The value in `πₙ(Z, z₀)` of a map `∂Iⁿ⁺¹ → Z`, where `n = d + 2`. -/
def cubeBoundaryValue (f : C(Cube.boundary (Fin (d + 3)), Z)) : π_ (d + 2) Z z₀ :=
  sphereValue hZ z₀ (.mapRight f (cubeSphere d))

theorem cubeBoundaryValue_congr {f f' : C(Cube.boundary (Fin (d + 3)), Z)} (h : f.Homotopic f') :
    cubeBoundaryValue hZ z₀ f = cubeBoundaryValue hZ z₀ f' := by
  rw [cubeBoundaryValue, cubeBoundaryValue,
    ContinuousMap.FreeHomotopySet.mapRight_eq_of_homotopic h]

theorem cubeBoundaryValue_const (z : Z) :
    cubeBoundaryValue hZ z₀ (.const _ z) = 1 := by
  have h : ContinuousMap.FreeHomotopySet.mapRight (.const _ z) (cubeSphere d) =
      HomotopyGroup.toFreeSphere (1 : π_ (d + 2) Z z) := by
    rw [HomotopyGroup.toFreeSphere_one]
    induction cubeSphere d using ContinuousMap.FreeHomotopySet.ind with
    | h f => rfl
  rw [cubeBoundaryValue, h, sphereValue_toFreeSphere, _root_.map_one]

theorem cubeBoundaryValue_of_nullhomotopic {f : C(Cube.boundary (Fin (d + 3)), Z)}
    (h : f.Nullhomotopic) : cubeBoundaryValue hZ z₀ f = 1 := by
  obtain ⟨z, hz⟩ := h
  rw [cubeBoundaryValue_congr hZ z₀ hz, cubeBoundaryValue_const]

variable {Y : TopCat.{0}} {B : Set Y}

/-- The restriction of a cube `c : (Iᵐ, ∂Iᵐ) → (Y, B)` to `∂Iᵐ`. -/
def restrictBoundary {m : ℕ} (c : SingularCube Y m) (hc : MapsTo c (Cube.boundary (Fin m)) B) :
    C(Cube.boundary (Fin m), B) :=
  ⟨hc.restrict, c.continuous.restrict hc⟩

/-- For simply connected `B` the value of a cube is the value of its class in `πₙ₊₁(Y, B, b)`. -/
theorem boundaryValue_pairClass [SimplyConnectedSpace B] (b : B) (h : C(B, Z))
    (c : SingularCube Y (d + 3)) (hc : MapsTo c (Cube.boundary (Fin (d + 3))) B) :
    boundaryValue hZ z₀ ⟨TopPair.ofSubset B, b⟩ h (pairClass b (toProdCube c)
        (mapsTo_toProdCube hc)) =
      cubeBoundaryValue hZ z₀ (h.comp (restrictBoundary c hc)) := by
  refine (boundaryValue_apply hZ z₀ ⟨TopPair.ofSubset B, b⟩ h _).trans
    (congrArg (sphereValue hZ z₀) ?_)
  rw [ContinuousMap.FreeHomotopySet.mapRight_comp, Function.comp_apply]
  congr 1
  let b₁ : Cube.boundary (Fin (d + 3)) := ⟨0, 0, .inl rfl⟩
  let Q : BasedTopPair := ⟨TopPair.ofSubset (X := TopCat.of (Fin (d + 3) → I))
    (Cube.boundary (Fin (d + 3))), b₁⟩
  let b₂ : B := ⟨c 0, hc b₁.2⟩
  let φ : Q ⟶ (⟨TopPair.ofSubset B, b₂⟩ : BasedTopPair) :=
    { toTopPairHom := TopPair.ofSubsetMap (TopCat.ofHom c) hc
      map_basepoint := Subtype.ext (TopPair.ofSubsetMap_snd_apply (TopCat.ofHom c) hc b₁) }
  obtain ⟨p, hp⟩ := mk_surjective (pairClass (Y := TopCat.of (Fin (d + 3) → I)) b₁
    (toProdCube (.id _)) (mapsTo_toProdCube (mapsTo_id _)))
  obtain ⟨F⟩ := pairClass_eq_mk_iff.1 hp.symm
  have h1 : pairClass b₂ (toProdCube c) (mapsTo_toProdCube hc) = mk (RelGenLoop.map φ p) := by
    have e : c.comp p.1 = (RelGenLoop.map φ p).1 := ContinuousMap.ext fun x ↦
      ((RelGenLoop.map_apply φ p x).trans
        (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom c) hc _)).symm
    refine pairClass_eq_mk_iff.2 (e ▸ ⟨⟨(ContinuousMap.Homotopy.refl c).comp F.toHomotopy, ?_⟩⟩)
    exact fun t x hx ↦ hc (F.prop' t hx)
  have γ : Path b₂ b := PathConnectedSpace.somePath _ _
  have h2 : (TopPair.Hom.snd φ.toTopPairHom).hom = restrictBoundary c hc :=
    ContinuousMap.ext fun x ↦ Subtype.ext (TopPair.ofSubsetMap_snd_apply (TopCat.ofHom c) hc x)
  have h3 := boundary_transport (X := ⟨TopPair.ofSubset B, b₂⟩) γ
    (pairClass b₂ (toProdCube c) (mapsTo_toProdCube hc))
  rw [transport_pairClass] at h3
  refine (congrArg HomotopyGroup.toFreeSphere h3).trans
    ((toFreeSphere_transport (n := d + 2) γ _).trans ?_)
  rw [h1, ← map_mk, boundary_map]
  refine (HomotopyGroup.toFreeSphere_map (n := d + 2) _ φ.map_basepoint _).trans ?_
  exact congrArg₂ ContinuousMap.FreeHomotopySet.mapRight h2
    (congrArg (fun a ↦ HomotopyGroup.toFreeSphere (n := d + 2) (boundary a)) hp)

variable (h : C(B, Z))

open scoped Classical in
/-- The value in `πₙ(Z, z₀)`, written additively, of an `(n + 1)`-cube of `Y`: the class of `h ∘ c`
on the boundary if `c` sends the boundary to `B`, and `0` otherwise. -/
def cubeValue (c : SingularCube Y (d + 3)) : Additive (π_ (d + 2) Z z₀) :=
  if hc : MapsTo c (Cube.boundary (Fin (d + 3))) B then
    .ofMul (cubeBoundaryValue hZ z₀ (h.comp (restrictBoundary c hc)))
  else 0

theorem cubeValue_of_mapsTo {c : SingularCube Y (d + 3)}
    (hc : MapsTo c (Cube.boundary (Fin (d + 3))) B) :
    cubeValue hZ z₀ h c = .ofMul (cubeBoundaryValue hZ z₀ (h.comp (restrictBoundary c hc))) :=
  dite_eq_left hc

/-- Cubes with values in `B` have the value zero. -/
theorem cubeValue_of_range_subset {c : SingularCube Y (d + 3)} (hc : range c ⊆ B) :
    cubeValue hZ z₀ h c = 0 := by
  rw [cubeValue_of_mapsTo hZ z₀ h fun x _ ↦ hc ⟨x, rfl⟩]
  refine congrArg Additive.ofMul (cubeBoundaryValue_of_nullhomotopic hZ z₀ ?_)
  let c' : C(Fin (d + 3) → I, B) := ⟨fun x ↦ ⟨c x, hc ⟨x, rfl⟩⟩, by fun_prop⟩
  obtain ⟨z, hz⟩ := (id_nullhomotopic (Fin (d + 3) → I)).comp_right (h.comp c')
  exact ⟨z, hz.comp (.refl (ContinuousMap.subtypeVal (Cube.boundary (Fin (d + 3)))))⟩

/-- Degenerate cubes have the value zero. -/
theorem cubeValue_of_isDegenerate {c : SingularCube Y (d + 3)} (hd : c.IsDegenerate) :
    cubeValue hZ z₀ h c = 0 := by
  by_cases hc : MapsTo c (Cube.boundary (Fin (d + 3))) B
  · refine cubeValue_of_range_subset hZ z₀ h ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨i, hi⟩ := SingularCube.isDegenerate_iff.1 hd
    rw [← hi.apply_update z 0]
    exact hc ⟨i, .inl (Function.update_self ..)⟩
  · exact dite_eq_right hc

/-- **The relation between the faces.** If the faces of codimension two of the `(n + 2)`-cube `c` go
to `B`, then the alternating sum of the values of its faces is zero in `πₙ(Z, z₀)`. -/
theorem sum_faceValue_eq_zero {c : SingularCube Y (d + 4)} (hc : FacesBoundaryIn B c) :
    ∑ j : Fin (d + 4), (-1 : ℤ) ^ (j : ℕ) • (cubeValue hZ z₀ h (SingularCube.face j 0 c) -
      cubeValue hZ z₀ h (SingularCube.face j 1 c)) = 0 := by
  let Q : TopCat := TopCat.of (Fin (d + 4) → I)
  let b : ridges (d + 4) := ⟨0, 0, 1, by simp, .inl rfl, .inl rfl⟩
  let c₀ : SingularCube Q (d + 4) := .id _
  have h0 : FacesBoundaryIn (ridges (d + 4)) c₀ := by
    rintro j t ht z ⟨r, hr⟩
    refine ⟨j, j.succAbove r, (Fin.succAbove_ne j r).symm, ?_, ?_⟩
    · simpa [c₀] using ht
    · simpa [c₀] using hr
  have h1 : MapsTo c (ridges (d + 4)) B := fun x ⟨i, j, hij, hi, hj⟩ ↦ hc.apply_mem hij hi hj
  let k : C(ridges (d + 4), Z) := h.comp ⟨h1.restrict, c.continuous.restrict h1⟩
  let Ψ := (boundaryValue hZ z₀ ⟨TopPair.ofSubset (X := Q) (ridges (d + 4)), b⟩ k).toAdditive
  have h2 (j : Fin (d + 4)) (t : I) (ht : t = 0 ∨ t = 1) :
      Ψ (.ofMul (relCubeClass b (SingularCube.face j t c₀))) =
        cubeValue hZ z₀ h (SingularCube.face j t c) := by
    refine (congrArg (fun a ↦ Ψ (.ofMul a)) (relCubeClass_of_mapsTo b
      (c := SingularCube.face j t c₀) (h0 j t ht))).trans ?_
    rw [cubeValue_of_mapsTo hZ z₀ h (hc j t ht)]
    refine congrArg Additive.ofMul ((boundaryValue_pairClass (Y := Q) hZ z₀ b k
      (SingularCube.face j t c₀) (h0 j t ht)).trans (congrArg (cubeBoundaryValue hZ z₀) ?_))
    refine ContinuousMap.ext fun x ↦ congrArg h (Subtype.ext ?_)
    exact (congrArg c (SingularCube.face_apply j t c₀ x)).trans
      (SingularCube.face_apply j t c x).symm
  have h3 := congrArg Ψ (sum_relFaceTerm_eq_zero b h0)
  rw [map_zero, map_sum] at h3
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h3
  rw [← h2 j 0 (.inl rfl), ← h2 j 1 (.inr rfl), ← map_sub, ← map_zsmul]
  rfl

end Cube

end TopComb.SimpleTarget
