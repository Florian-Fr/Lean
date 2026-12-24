module

public import TopComb.EquivariantHomotopy.RelativeHomotopySets.PointedSquares
import all TopComb.EquivariantHomotopy.RelativeHomotopySets.PointedSquares
public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.MapSequence
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Disk

/-!
# The homotopy sets of a map as homotopy classes of pointed squares

Let `h : B → Y` be a map and `b ∈ B`. The set `π_{n+1}(h, b)` has two descriptions: the relative
homotopy group of the mapping cylinder of `h` and the copy of `B` in it
(`TopComb.MapHomotopyGroup`), and the homotopy classes of commutative squares of pointed maps
`Sⁿ → B`, `Dⁿ⁺¹ → Y` (`TopComb.SquareHomotopySet`), see T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, II(2.2), p. 105. This module contains the natural bijection between them
(`TopComb.mapSquareEquiv`), and with it the group structure and the exact homotopy sequence for the
classes of squares.

A map of pairs `g : (Dⁿ⁺¹, Sⁿ) → (Z_h, B)` defines the square `(g|Sⁿ, p g)`, where `p` is the
projection of the mapping cylinder `Z_h` to `Y`. Since `p` is a homotopy equivalence, every square
arises in this way up to homotopy, and homotopies of squares lift to homotopies of maps of pairs.
The passage from pointed maps of pairs to maps which are constant on all faces of the cube except
one uses a deformation of the cube which keeps the base point fixed
(`TopComb.exists_cubeDisk_deformation`).
-/

@[expose] public section

noncomputable section

open Set TauCeti unitInterval
open scoped Topology.Homotopy

universe u v

namespace TopComb

/-! ### A deformation of the cube -/

/-- The part `{1} × Iⁿ ∪ I × ∂Iⁿ` of the boundary of the cube `Dⁿ⁺¹ = I × Iⁿ`. -/
def CubeDisk.openBox (n : ℕ) : Set (CubeDisk (n + 1)) :=
  {x | (closedBallHomeomorphProd n x).1 = 1 ∨
    (closedBallHomeomorphProd n x).2 ∈ Cube.boundary (Fin n)}

theorem CubeDisk.mem_boundary_iff_prodBoundary {n : ℕ} (x : CubeDisk (n + 1)) :
    x ∈ CubeDisk.boundary (n + 1) ↔
      closedBallHomeomorphProd n x ∈ Cube.prodBoundary (Fin n) := by
  rw [closedBallHomeomorphProd_mem_prodBoundary_iff, mem_sphere_zero_iff_norm]
  rfl

theorem CubeDisk.openBox_subset_boundary (n : ℕ) :
    CubeDisk.openBox n ⊆ CubeDisk.boundary (n + 1) := fun x hx ↦
  (CubeDisk.mem_boundary_iff_prodBoundary x).2 (Cube.mk_mem_prodBoundary hx)

theorem CubeDisk.corner_fst (n : ℕ) :
    (closedBallHomeomorphProd n (CubeDisk.corner (n + 1)).1).1 = 1 := by
  rw [closedBallHomeomorphProd_apply]
  refine Subtype.ext ?_
  rw [coe_cubeHomeomorphClosedBall_symm_apply]
  change ((1 : ℝ) + 1) / 2 = 1
  norm_num

theorem CubeDisk.corner_mem_openBox (n : ℕ) :
    (CubeDisk.corner (n + 1)).1 ∈ CubeDisk.openBox n := .inl (CubeDisk.corner_fst n)

/-- The deformation of `{1} × Iⁿ ∪ I × ∂Iⁿ` into the point `(1, v)`: first the points move in the
direction of `I` to `{1} × Iⁿ`, then on straight lines to `(1, v)`. -/
def openBoxSlide {n : ℕ} (v : Fin n → I) (t : I) (z : I × (Fin n → I)) : I × (Fin n → I) :=
  (max z.1 (projIcc 0 1 zero_le_one (2 * (t : ℝ))),
    fun i ↦ Icc.convexComb (z.2 i) (v i) (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)))

section Slide

variable {n : ℕ} (v : Fin n → I)

theorem continuous_openBoxSlide :
    Continuous fun q : I × (I × (Fin n → I)) ↦ openBoxSlide v q.1 q.2 := by
  refine Continuous.prodMk ((continuous_fst.comp continuous_snd).max
    (continuous_projIcc.comp (by fun_prop))) (continuous_pi fun i ↦ ?_)
  have h1 : Continuous fun q : I × (I × (Fin n → I)) ↦
      projIcc (0 : ℝ) 1 zero_le_one (2 * (q.1 : ℝ) - 1) := continuous_projIcc.comp (by fun_prop)
  have h2 : Continuous fun q : I × (I × (Fin n → I)) ↦ q.2.2 i := by fun_prop
  exact Icc.continuous_convexComb_prod.comp (h2.prodMk ((continuous_const (y := v i)).prodMk h1))

theorem openBoxSlide_zero (z : I × (Fin n → I)) : openBoxSlide v 0 z = z := by
  have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 :=
    projIcc_of_le_left _ (by simp)
  have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ) - 1) = 0 :=
    projIcc_of_le_left _ (by simp)
  unfold openBoxSlide
  rw [h1, h2]
  refine Prod.ext (max_eq_left z.1.2.1) (funext fun i ↦ Icc.convexComb_zero _ _)

theorem openBoxSlide_one (z : I × (Fin n → I)) : openBoxSlide v 1 z = (1, v) := by
  have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ)) = 1 :=
    projIcc_of_right_le _ (by norm_num)
  have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1 :=
    projIcc_of_right_le _ (by norm_num)
  unfold openBoxSlide
  rw [h1, h2]
  exact Prod.ext (max_eq_right z.1.2.2) (funext fun i ↦ Icc.convexComb_one _ _)

theorem openBoxSlide_base (t : I) : openBoxSlide v t (1, v) = (1, v) :=
  Prod.ext (max_eq_left (projIcc (0 : ℝ) 1 zero_le_one _).2.2)
    (funext fun _ ↦ Icc.convexComb_eq _ _)

theorem openBoxSlide_mem {z : I × (Fin n → I)} (hz : z.1 = 1 ∨ z.2 ∈ Cube.boundary (Fin n))
    (t : I) : (openBoxSlide v t z).1 = 1 ∨ (openBoxSlide v t z).2 ∈ Cube.boundary (Fin n) := by
  rcases hz with h | h
  · refine .inl ?_
    unfold openBoxSlide
    rw [h]
    exact max_eq_left (projIcc (0 : ℝ) 1 zero_le_one _).2.2
  · rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · refine .inr ?_
      have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) = 0 :=
        projIcc_of_le_left _ (by linarith)
      unfold openBoxSlide
      rw [h2]
      have h3 : (fun i ↦ Icc.convexComb (z.2 i) (v i) 0) = z.2 :=
        funext fun i ↦ Icc.convexComb_zero _ _
      exact mem_of_eq_of_mem h3 h
    · refine .inl ?_
      have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) = 1 :=
        projIcc_of_right_le _ (by linarith)
      unfold openBoxSlide
      rw [h1]
      exact max_eq_right z.1.2.2

end Slide

/-- **A deformation of the cube.** There is a homotopy `T` of the identity of `Dⁿ⁺¹ = I × Iⁿ` which
maps the boundary and the part `J = {1} × Iⁿ ∪ I × ∂Iⁿ` of the boundary into themselves, keeps the
corner fixed, and sends `J` to the corner at the end. -/
theorem exists_cubeDisk_deformation (n : ℕ) :
    ∃ T : C(I × CubeDisk (n + 1), CubeDisk (n + 1)), (∀ x, T (0, x) = x) ∧
      (∀ t, ∀ x ∈ CubeDisk.boundary (n + 1), T (t, x) ∈ CubeDisk.boundary (n + 1)) ∧
      (∀ t, ∀ x ∈ CubeDisk.openBox n, T (t, x) ∈ CubeDisk.openBox n) ∧
      (∀ t, T (t, (CubeDisk.corner (n + 1)).1) = (CubeDisk.corner (n + 1)).1) ∧
      ∀ x ∈ CubeDisk.openBox n, T (1, x) = (CubeDisk.corner (n + 1)).1 := by
  let e := closedBallHomeomorphProd n
  let c : CubeDisk (n + 1) := (CubeDisk.corner (n + 1)).1
  let v : Fin n → I := (e c).2
  have hc : e c = (1, v) := Prod.ext (CubeDisk.corner_fst n) rfl
  obtain ⟨_, _, _, G', hG⟩ := exists_homotopyWith_relGenLoop_of_openBox (N := Fin n)
    (Y := TopCat.of (I × (Fin n → I))) (B := Cube.prodBoundary (Fin n)) (openBoxSlide v)
    (continuous_openBoxSlide v) (openBoxSlide_zero v)
    (fun hz t ↦ Cube.mk_mem_prodBoundary (openBoxSlide_mem v hz t))
    (fun _ ↦ openBoxSlide_one v _) (ContinuousMap.id _) (mapsTo_id _)
  let G : C(I × (I × (Fin n → I)), I × (Fin n → I)) := G'.toContinuousMap
  have hG0 : ∀ z, G (0, z) = z := G'.map_zero_left
  have hG' : ∀ t z, (z.1 = 1 ∨ z.2 ∈ Cube.boundary (Fin n)) → G (t, z) = openBoxSlide v t z :=
    fun t z hz ↦ hG t hz
  refine ⟨⟨fun p ↦ e.symm (G (p.1, e p.2)), e.symm.continuous.comp
    (G.continuous.comp (by fun_prop))⟩, fun x ↦ ?_, fun t x hx ↦ ?_, fun t x hx ↦ ?_,
    fun t ↦ ?_, fun x hx ↦ ?_⟩
  · change e.symm (G (0, e x)) = x
    rw [hG0]
    exact e.symm_apply_apply x
  · refine (CubeDisk.mem_boundary_iff_prodBoundary _).2 ?_
    change e (e.symm (G (t, e x))) ∈ _
    rw [e.apply_symm_apply]
    exact G'.prop' t ((CubeDisk.mem_boundary_iff_prodBoundary x).1 hx)
  · change (e (e.symm (G (t, e x)))).1 = 1 ∨ (e (e.symm (G (t, e x)))).2 ∈ _
    rw [e.apply_symm_apply, hG' t _ hx]
    exact openBoxSlide_mem v hx t
  · change e.symm (G (t, e c)) = c
    rw [hG' t _ (CubeDisk.corner_mem_openBox n), hc, openBoxSlide_base, ← hc]
    exact e.symm_apply_apply c
  · change e.symm (G (1, e x)) = c
    rw [hG' 1 _ hx, openBoxSlide_one, ← hc]
    exact e.symm_apply_apply c

/-! ### Maps to the mapping cylinder and squares -/

variable {B : Type u} {Y : Type v} [TopologicalSpace B] [TopologicalSpace Y] {h : C(B, Y)} {b : B}
  {n : ℕ}

/-- The projection of the mapping cylinder to `Y` has the disk lifting property in all
dimensions. -/
theorem hasDiskLifting_mappingCylinder_proj (h : C(B, Y)) (q : ℕ) :
    HasDiskLifting (MappingCylinder.proj h) q :=
  MappingCylinder.homotopyEquiv_toFun (f := h) ▸
    ((MappingCylinder.homotopyEquiv h).isWeakHomotopyEquivalence.isNConnected q).hasDiskLifting
      le_rfl

/-- The inverse of the inclusion of `B` in the mapping cylinder, on its image. -/
theorem incl_sourceCopyInv (z : range (MappingCylinder.incl h)) :
    MappingCylinder.incl h (MapHomotopyGroup.sourceCopyInv h z) = z := by
  obtain ⟨_, x, rfl⟩ := z
  exact congrArg _ (MapHomotopyGroup.sourceCopyInv_apply x)

theorem h_sourceCopyInv (z : range (MappingCylinder.incl h)) :
    h (MapHomotopyGroup.sourceCopyInv h z) = MappingCylinder.proj h z := by
  rw [← MapHomotopyGroup.proj_incl, incl_sourceCopyInv]

/-- A pointed map of pairs `(Dⁿ⁺¹, Sⁿ) → (Z_h, B)`, where `Z_h` is the mapping cylinder. -/
structure IsCylinderMap (b : B) (g : C(CubeDisk (n + 1), MappingCylinder h)) : Prop where
  /-- The boundary is mapped to the copy of `B`. -/
  boundary : ∀ x : CubeDisk.boundary (n + 1), g x ∈ range (MappingCylinder.incl h)
  /-- The corner is mapped to the base point. -/
  corner : g (CubeDisk.corner (n + 1)).1 = MappingCylinder.incl h b

/-- The square `(g|Sⁿ, p g)` which belongs to a pointed map of pairs
`g : (Dⁿ⁺¹, Sⁿ) → (Z_h, B)`. -/
def squareOfCylinderMap (g : C(CubeDisk (n + 1), MappingCylinder h)) (hg : IsCylinderMap b g) :
    PointedSquare h b (n + 1) :=
  ⟨(⟨fun x ↦ MapHomotopyGroup.sourceCopyInv h ⟨g x, hg.boundary x⟩, by fun_prop⟩,
    (MappingCylinder.proj h).comp g),
      fun x ↦ (h_sourceCopyInv ⟨g x, hg.boundary x⟩).symm, by
      refine Eq.trans ?_ (MapHomotopyGroup.sourceCopyInv_apply (h := h) b)
      exact congrArg (MapHomotopyGroup.sourceCopyInv h) (Subtype.ext hg.corner)⟩

theorem incl_squareOfCylinderMap (g : C(CubeDisk (n + 1), MappingCylinder h))
    (hg : IsCylinderMap b g) (x : CubeDisk.boundary (n + 1)) :
    MappingCylinder.incl h ((squareOfCylinderMap g hg).1.1 x) = g x := incl_sourceCopyInv _

theorem squareOfCylinderMap_snd (g : C(CubeDisk (n + 1), MappingCylinder h))
    (hg : IsCylinderMap b g) (x : CubeDisk (n + 1)) :
    (squareOfCylinderMap g hg).1.2 x = MappingCylinder.proj h (g x) := rfl

/-- A homotopy of pointed maps of pairs defines a homotopy of squares. -/
theorem joined_squareOfCylinderMap (H : C(I × CubeDisk (n + 1), MappingCylinder h))
    (hH : ∀ t, IsCylinderMap b (H.comp ⟨fun x ↦ (t, x), by fun_prop⟩))
    {g g' : C(CubeDisk (n + 1), MappingCylinder h)} (hg : IsCylinderMap b g)
    (hg' : IsCylinderMap b g') (h0 : ∀ x, H (0, x) = g x) (h1 : ∀ x, H (1, x) = g' x) :
    Joined (squareOfCylinderMap g hg) (squareOfCylinderMap g' hg') := by
  refine (PointedSquare.joined_iff _ _).2
    ⟨⟨fun p ↦ MapHomotopyGroup.sourceCopyInv h ⟨H (p.1, p.2.1), (hH p.1).boundary p.2⟩,
      by fun_prop⟩, (MappingCylinder.proj h).comp H,
      fun t x ↦ (h_sourceCopyInv ⟨H (t, x.1), (hH t).boundary x⟩).symm,
      fun t ↦ (squareOfCylinderMap _ (hH t)).2.2, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact congrArg (MapHomotopyGroup.sourceCopyInv h) (Subtype.ext (h0 x))
  · exact congrArg (MapHomotopyGroup.sourceCopyInv h) (Subtype.ext (h1 x))
  · exact congrArg (MappingCylinder.proj h) (h0 x)
  · exact congrArg (MappingCylinder.proj h) (h1 x)

/-- **Every square comes from a map of pairs**, up to a homotopy which is constant on `Sⁿ`. -/
theorem exists_cylinderMap_of_square (s : PointedSquare h b (n + 1)) :
    ∃ (g : C(CubeDisk (n + 1), MappingCylinder h)) (hg : IsCylinderMap b g),
      (∀ x : CubeDisk.boundary (n + 1), g x = MappingCylinder.incl h (s.1.1 x)) ∧
        Joined s (squareOfCylinderMap g hg) := by
  obtain ⟨g, hg, L, hL0, hL1, hLs⟩ := hasDiskLifting_mappingCylinder_proj h (n + 1)
    ((MappingCylinder.incl h).comp s.1.1) s.1.2
    fun x ↦ (s.2.1 x).trans (MapHomotopyGroup.proj_incl _).symm
  have hg' : IsCylinderMap b g := ⟨fun x ↦ ⟨_, (hg x).symm⟩,
    (hg _).trans (congrArg (MappingCylinder.incl h) s.2.2)⟩
  refine ⟨g, hg', hg, (PointedSquare.joined_iff _ _).2 ⟨s.1.1.comp ContinuousMap.snd, L,
    fun t x ↦ (hLs t x).trans (s.2.1 x), fun _ ↦ s.2.2, fun _ ↦ rfl, fun x ↦ ?_, hL0, hL1⟩⟩
  refine (MappingCylinder.isClosedEmbedding_incl (f := h)).injective ?_
  exact (hg x).symm.trans (incl_squareOfCylinderMap g hg' x).symm

/-- **Homotopies of squares lift to homotopies of maps of pairs.** -/
theorem exists_cylinderHomotopy {g g' : C(CubeDisk (n + 1), MappingCylinder h)}
    (hg : IsCylinderMap b g) (hg' : IsCylinderMap b g')
    (hj : Joined (squareOfCylinderMap g hg) (squareOfCylinderMap g' hg')) :
    ∃ H : C(I × CubeDisk (n + 1), MappingCylinder h),
      (∀ t, IsCylinderMap b (H.comp ⟨fun x ↦ (t, x), by fun_prop⟩)) ∧ (∀ x, H (0, x) = g x) ∧
        ∀ x, H (1, x) = g' x := by
  classical
  obtain ⟨a, c, hac, hab, ha0, ha1, hc0, hc1⟩ := (PointedSquare.joined_iff _ _).1 hj
  let e := cubeSuccHomeomorph (n + 1)
  -- The map on the boundary of `I × Dⁿ⁺¹` which is given by `g`, `g'` and the homotopy on `Sⁿ`.
  let F : I × CubeDisk (n + 1) → MappingCylinder h := fun p ↦
    if p.1 = 0 then g p.2 else if p.1 = 1 then g' p.2 else
      if hp : p.2 ∈ CubeDisk.boundary (n + 1) then MappingCylinder.incl h (a (p.1, ⟨p.2, hp⟩))
        else g p.2
  have hFs : ∀ t (x : CubeDisk.boundary (n + 1)), F (t, x) = MappingCylinder.incl h (a (t, x)) :=
    fun t x ↦ by
      change (if t = 0 then g x else if t = 1 then g' x else _) = _
      split_ifs with h0 h1 h2
      · rw [h0, ha0, incl_squareOfCylinderMap]
      · rw [h1, ha1, incl_squareOfCylinderMap]
      · rfl
      · exact absurd x.2 h2
  have hF0 : ∀ x, F (0, x) = g x := fun x ↦ ite_eq_left rfl
  have hF1 : ∀ x, F (1, x) = g' x := fun x ↦ (ite_eq_right one_ne_zero).trans (ite_eq_left rfl)
  have hFc : ContinuousOn F (cubeSuccBoundary (n + 1)) := by
    have hcov : cubeSuccBoundary (n + 1) = ({p | p.1 = 0} ∪ {p | p.1 = 1}) ∪
        {p : I × CubeDisk (n + 1) | p.2 ∈ CubeDisk.boundary (n + 1)} := by
      ext p
      exact or_assoc.symm
    have c0 : IsClosed {p : I × CubeDisk (n + 1) | p.1 = 0} :=
      isClosed_eq continuous_fst continuous_const
    have c1 : IsClosed {p : I × CubeDisk (n + 1) | p.1 = 1} :=
      isClosed_eq continuous_fst continuous_const
    have c2 : IsClosed {p : I × CubeDisk (n + 1) | p.2 ∈ CubeDisk.boundary (n + 1)} :=
      (CubeDisk.isClosed_boundary _).preimage continuous_snd
    rw [hcov]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ c0 c1) ?_
      (c0.union c1) c2
    · refine (g.continuous.comp continuous_snd).continuousOn.congr ?_
      rintro ⟨t, x⟩ (rfl : t = 0)
      exact hF0 x
    · refine (g'.continuous.comp continuous_snd).continuousOn.congr ?_
      rintro ⟨t, x⟩ (rfl : t = 1)
      exact hF1 x
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have : Continuous fun p : {p : I × CubeDisk (n + 1) | p.2 ∈ CubeDisk.boundary (n + 1)} ↦
          MappingCylinder.incl h (a (p.1.1, ⟨p.1.2, p.2⟩)) := by fun_prop
      exact this.congr fun p ↦ (hFs p.1.1 ⟨p.1.2, p.2⟩).symm
  have hFp : ∀ p ∈ cubeSuccBoundary (n + 1), c p = MappingCylinder.proj h (F p) := by
    rintro ⟨t, x⟩ (h0 | h1 | hx)
    · obtain rfl : t = 0 := h0
      rw [hF0, hc0]
      rfl
    · obtain rfl : t = 1 := h1
      rw [hF1, hc1]
      rfl
    · rw [hFs t ⟨x, hx⟩, MapHomotopyGroup.proj_incl]
      exact hac t ⟨x, hx⟩
  obtain ⟨H, hH, -⟩ := hasDiskLifting_mappingCylinder_proj h (n + 1 + 1)
    ⟨fun y ↦ F (e y), hFc.comp_continuous (e.continuous.comp continuous_subtype_val)
      fun y ↦ (cubeSuccHomeomorph_mem_iff _).2 y.2⟩ (c.comp e)
    fun y ↦ hFp _ ((cubeSuccHomeomorph_mem_iff _).2 y.2)
  have hH' : ∀ p ∈ cubeSuccBoundary (n + 1), H (e.symm p) = F p := fun p hp ↦ by
    have h1 : e.symm p ∈ CubeDisk.boundary (n + 1 + 1) :=
      (cubeSuccHomeomorph_mem_iff _).1 (by rwa [e.apply_symm_apply])
    exact (hH ⟨_, h1⟩).trans (congrArg F (e.apply_symm_apply p))
  have hHs : ∀ t (x : CubeDisk.boundary (n + 1)),
      H (e.symm (t, x.1)) = MappingCylinder.incl h (a (t, x)) := fun t x ↦
    (hH' _ (.inr (.inr x.2))).trans (hFs t x)
  exact ⟨H.comp e.symm, fun t ↦ ⟨fun x ↦ ⟨_, (hHs t x).symm⟩,
    (hHs t _).trans (congrArg _ (hab t))⟩, fun x ↦ (hH' _ (.inl rfl)).trans (hF0 x),
    fun x ↦ (hH' _ (.inr (.inl rfl))).trans (hF1 x)⟩

end TopComb
