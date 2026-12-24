module

public import TopComb.EquivariantHomotopy.WirthmullerLie.CompactExtension
public import TopComb.EquivariantHomotopy.StableTheory.Restriction
public import TopComb.TransformationGroups.PointedInduction
public import TopComb.TransformationGroups.OnePointAction

/-!
# Tubular neighbourhoods of orbits in representations, and the collapse map

Let `H` be a closed subgroup of a compact group `G`. For the equivariant stable homotopy of
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.6 (pp. 147–151), one uses a
representation `V` of `G` with an orbit `G/H ⊂ V`, its tangent representation `L`, its normal
representation `W` and the collapse map `S^V → G₊ ∧_H S^W` of a tubular neighbourhood. This file
fixes the data and constructs the collapse map.

* `TopComb.LocalSection H L`: a **local section** `s : L → G` of `G → G/H` on an `H`-representation
  `L` with invariant norm; `s(0) = 1`, `s(h l) = h s(l) h⁻¹`, `s(-l) = s(l)⁻¹`, and the map
  `(l, h) ↦ s(l) h` is injective on the closed unit ball and has open image on the open unit ball.
  For a compact Lie group, `L` is the tangent representation of `G/H` and `s` the exponential
  map.
* `TopComb.OrbitTube s V W`: a point `v ∈ V` with isotropy group `H` and an `H`-isomorphism
  `L ⊕ W ≅ V` such that `(g, w) ↦ g(v + w)` is a tube on the unit ball of `W`. The norms of `L` and
  `W` are normalized in such a way that the radii of the tubes are `1`.
* `TopComb.OrbitTube.collapse : S^V → G₊ ∧_H S^W`, the pointed `G`-map which sends `g(v + w)` to
  `[g, w / (1 - ‖w‖)]` for `‖w‖ < 1` and the complement of the tube to the base point.
* `TopComb.OrbitTube.transferMap`: a pointed `H`-map `q : S^W ∧ Z → B` for pointed `G`-spaces `Z`
  and `B` defines the pointed `G`-map `S^V ∧ Z → (G₊ ∧_H S^W) ∧ Z ≅ G₊ ∧_H (S^W ∧ Z) → B`,
  `g(v + w) ∧ z ↦ g q(w / (1 - ‖w‖) ∧ g⁻¹ z)`; the relation with the collapse map is
  `TopComb.OrbitTube.transferMap_of_collapse`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint

namespace TopComb

/-! ### Closed unit balls -/

/-- The closed unit ball. -/
abbrev UnitBall (V : Type*) [NormedAddCommGroup V] : Type _ := {v : V // ‖v‖ ≤ 1}

instance compactSpace_unitBall (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : CompactSpace (UnitBall V) := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have h : IsCompact {v : V | ‖v‖ ≤ 1} := by
    convert isCompact_closedBall (0 : V) 1 using 1
    ext v
    exact mem_closedBall_zero_iff.symm
  exact isCompact_iff_compactSpace.1 h

/-- A function on `G × X` which is constant on the orbits of `H` and on `G × {x₀}` has the same
value on pairs which represent the same point of `G₊ ∧_H X`. -/
theorem PointedInduced.apply_eq_of_mk_eq {G : Type*} [Group G] {H : Subgroup G} {X C : Type*}
    [MulAction H X] {x₀ : X} {F : G → X → C} {c₀ : C}
    (hF : ∀ (g : G) (h : H) x, F (g * h) x = F g (h • x)) (h₀ : ∀ g, F g x₀ = c₀) {g g' : G}
    {x x' : X} (h : (mk g x : PointedInduced (H := H) x₀) = mk g' x') : F g x = F g' x' := by
  have key : ∀ {g g' : G} {x x' : X},
      (TwistedProduct.mk g x : TwistedProduct H X) = TwistedProduct.mk g' x' →
        F g x = F g' x' := fun {g g' x x'} h ↦ by
    obtain ⟨k, rfl, rfl⟩ := TwistedProduct.mk_eq_mk_iff.1 h
    exact (hF _ _ _).symm
  have key' : ∀ {g : G} {x : X}, (mk g x : PointedInduced (H := H) x₀) = base → F g x = c₀ :=
    fun {g x} h ↦ by
      obtain ⟨g', h'⟩ := Collapse.mk_eq_pt_iff.1 h
      rw [key h', h₀]
  by_cases h1 : TwistedProduct.mk g x ∈ basepointOrbit (H := H) x₀
  · have h2 : (mk g x : PointedInduced (H := H) x₀) = base := Collapse.mk_of_mem h1
    rw [key' h2, key' (h.symm.trans h2)]
  · exact key ((Collapse.mk_eq_mk_iff h1).1 h)

/-! ### Local sections -/

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **An equivariant local section** of `G → G/H` on an `H`-representation `L`, normalized to the
unit ball of an invariant norm on `L`. -/
structure LocalSection (H : Subgroup G) (L : Type*) [NormedAddCommGroup L] [DistribMulAction H L]
    where
  /-- The map `s : L → G`. -/
  toFun : L → G
  continuous_toFun : Continuous toFun
  map_zero : toFun 0 = 1
  map_smul : ∀ (h : H) (l : L), toFun (h • l) = h * toFun l * (h : G)⁻¹
  map_neg : ∀ l : L, toFun (-l) = (toFun l)⁻¹
  norm_smul : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖
  eq_of_mem : ∀ l l' : L, ‖l‖ ≤ 1 → ‖l'‖ ≤ 1 → (toFun l)⁻¹ * toFun l' ∈ H → l = l'
  isOpen_image : IsOpen {g : G | ∃ (l : L) (h : H), ‖l‖ < 1 ∧ g = toFun l * h}

namespace LocalSection

variable {H : Subgroup G} {L : Type*} [NormedAddCommGroup L] [DistribMulAction H L]

instance : CoeFun (LocalSection H L) fun _ ↦ L → G := ⟨toFun⟩

variable (s : LocalSection H L)

theorem continuous : Continuous s := s.continuous_toFun

theorem map_smul_mul (h : H) (l : L) : s (h • l) * h = h * s l := by
  rw [s.map_smul, inv_mul_cancel_right]

/-- The representation of an element as `s(l) h` is unique. -/
theorem eq_and_eq {l l' : L} (hl : ‖l‖ ≤ 1) (hl' : ‖l'‖ ≤ 1) {h h' : H}
    (e : s l * h = s l' * h') : l = l' ∧ h = h' := by
  have h1 : l = l' := s.eq_of_mem l l' hl hl' <| by
    have h2 : (s l)⁻¹ * s l' = h * (h' : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
    rw [h2]
    exact H.mul_mem h.2 (H.inv_mem h'.2)
  subst h1
  exact ⟨rfl, Subtype.ext (mul_left_cancel e)⟩

end LocalSection

/-! ### Tubes -/

/-- **A tubular neighbourhood of an orbit** `G/H` in a representation `V` of `G`, with respect to a
local section `s : L → G`: a point `v` which is fixed by `H` and an `H`-isomorphism `L ⊕ W ≅ V`,
such that `(g, w) ↦ g(v + w)` is injective on `G ×_H W` for `‖w‖ ≤ 1` and open for `‖w‖ < 1`. The
last condition says that `s(l)(v + w) - v` is close to `l + w`: the segment between these two
vectors does not contain `0` for `(l, w) ≠ 0`. -/
structure OrbitTube {H : Subgroup G} {L : Type*} [NormedAddCommGroup L] [DistribMulAction H L]
    [NormedSpace ℝ L] (s : LocalSection H L) (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction G V] [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction H W] where
  /-- The point `v` of the orbit. -/
  point : V
  smul_point : ∀ h : H, (h : G) • point = point
  /-- The isomorphism `L ⊕ W ≅ V`. -/
  sum : (L × W) ≃ₗ[ℝ] V
  sum_smul : ∀ (h : H) (p : L × W), sum (h • p) = (h : G) • sum p
  norm_smul : ∀ (h : H) (w : W), ‖h • w‖ = ‖w‖
  mem_of_smul_eq : ∀ (g : G) (w w' : W), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 →
    g • (point + sum (0, w)) = point + sum (0, w') → g ∈ H
  isOpen_image : ∀ O : Set G, IsOpen O →
    IsOpen {x : V | ∃ g ∈ O, ∃ w : W, ‖w‖ < 1 ∧ x = g • (point + sum (0, w))}
  segment_ne : ∀ (l : L) (w : W), ‖l‖ ≤ 1 → ‖w‖ ≤ 1 → (l, w) ≠ 0 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (1 - t) • sum (l, w) + t • (s l • (point + sum (0, w)) - point) ≠ 0

namespace OrbitTube

variable {H : Subgroup G} {L : Type*} [NormedAddCommGroup L] [DistribMulAction H L]
  [NormedSpace ℝ L] {s : LocalSection H L} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction H W]
  (T : OrbitTube s V W)

/-- The points `v + w` of the slice. -/
def slice (w : W) : V := T.point + T.sum (0, w)

theorem smul_slice (h : H) (w : W) : (h : G) • T.slice w = T.slice (h • w) := by
  rw [slice, slice, smul_add, T.smul_point, ← T.sum_smul]
  congr 3
  exact Prod.ext (smul_zero h) rfl

theorem slice_injective : Function.Injective T.slice := fun _ _ h ↦
  congrArg Prod.snd (T.sum.injective (add_left_cancel h))

theorem continuous_slice [FiniteDimensional ℝ W] [FiniteDimensional ℝ L] : Continuous T.slice :=
  continuous_const.add (T.sum.toContinuousLinearEquiv.continuous.comp
    (continuous_const.prodMk continuous_id))

/-- The fibres of `(g, w) ↦ g(v + w)` are the orbits of `H`. -/
theorem exists_of_smul_slice_eq {g g' : G} {w w' : W} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (e : g • T.slice w = g' • T.slice w') : ∃ h : H, g' = g * h ∧ w = h • w' := by
  have h1 : (g⁻¹ * g') • T.slice w' = T.slice w := by rw [mul_smul, ← e, inv_smul_smul]
  have h2 := T.mem_of_smul_eq _ _ _ hw' hw h1
  refine ⟨⟨_, h2⟩, (mul_inv_cancel_left g g').symm, T.slice_injective ?_⟩
  rw [← T.smul_slice]
  exact h1.symm

/-- The representation of a point as `s(l)(v + w)` is unique. -/
theorem eq_and_eq {l l' : L} {w w' : W} (hl : ‖l‖ ≤ 1) (hl' : ‖l'‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hw' : ‖w'‖ ≤ 1) (e : s l • T.slice w = s l' • T.slice w') : l = l' ∧ w = w' := by
  obtain ⟨h, h1, h2⟩ := T.exists_of_smul_slice_eq hw hw' e
  obtain ⟨h3, h4⟩ := s.eq_and_eq hl' hl (h := 1) (h' := h) (by rw [H.coe_one, mul_one]; exact h1)
  exact ⟨h3.symm, by rw [h2, ← h4, one_smul]⟩

/-! ### Functions defined on the tube -/

/-- The parametrization `(g, w) ↦ g(v + w)` of the closed tube. -/
def param (p : G × UnitBall W) : OnePoint V := ((p.1 • T.slice p.2 : V) : OnePoint V)

/-- The parametrization `(l, w) ↦ s(l)(v + w)` of the part of the closed tube over the image of the
unit ball of `L`. -/
def localParam (p : UnitBall L × UnitBall W) : OnePoint V :=
  ((s (p.1 : L) • T.slice p.2 : V) : OnePoint V)

theorem isOpen_param_image {O : Set G} (hO : IsOpen O) :
    IsOpen (T.param '' {p | p.1 ∈ O ∧ ‖(p.2 : W)‖ < 1}) := by
  convert isOpenEmbedding_coe.isOpenMap _ (T.isOpen_image O hO) using 1
  ext a
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p.1, hp.1, p.2, hp.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, hg, w, hw, rfl⟩, rfl⟩
    exact ⟨(g, ⟨w, hw.le⟩), ⟨hg, hw⟩, rfl⟩

theorem isOpen_localParam_image :
    IsOpen (T.localParam '' {p | ‖(p.1 : L)‖ < 1 ∧ ‖(p.2 : W)‖ < 1}) := by
  convert T.isOpen_param_image s.isOpen_image using 1
  ext a
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(s (p.1 : L), p.2), ⟨⟨p.1, 1, hp.1, (mul_one _).symm⟩, hp.2⟩, rfl⟩
  · rintro ⟨⟨_, w⟩, ⟨⟨l, h, hl, rfl⟩, hw⟩, rfl⟩
    refine ⟨(⟨l, hl.le⟩, ⟨h • (w : W), (T.norm_smul h w).trans_le w.2⟩), ⟨hl, ?_⟩, ?_⟩
    · exact (T.norm_smul h w).trans_lt hw
    · refine congrArg OnePoint.some ?_
      change s l • T.slice (h • (w : W)) = (s l * (h : G)) • T.slice (w : W)
      rw [← T.smul_slice, mul_smul]

variable {B : Type*} {b₀ : B}

/-- The function on `S^V` with the value `F(g, w)` in `g(v + w)` and the value `b₀` outside of the
tube. -/
def tubeExtend (F : G → W → B) (b₀ : B) : OnePoint V → B :=
  extendBy T.param {p | p.1 ∈ univ ∧ ‖(p.2 : W)‖ < 1} (fun p ↦ F p.1 p.2) b₀

/-- The function on `S^V` with the value `F(l, w)` in `s(l)(v + w)` and the value `b₀` outside of
these points. -/
def localExtend (F : L → W → B) (b₀ : B) : OnePoint V → B :=
  extendBy T.localParam {p | ‖(p.1 : L)‖ < 1 ∧ ‖(p.2 : W)‖ < 1} (fun p ↦ F p.1 p.2) b₀

theorem fibre_param {F : G → W → B} (hF : ∀ g (h : H) w, F (g * h) w = F g (h • w))
    (p p' : G × UnitBall W) (e : T.param p = T.param p') : F p.1 p.2 = F p'.1 p'.2 := by
  obtain ⟨h, h1, h2⟩ := T.exists_of_smul_slice_eq p.2.2 p'.2.2 (OnePoint.coe_injective e)
  rw [h1, h2, hF]

theorem fibre_localParam (F : L → W → B) (p p' : UnitBall L × UnitBall W)
    (e : T.localParam p = T.localParam p') : F p.1 p.2 = F p'.1 p'.2 := by
  obtain ⟨h1, h2⟩ := T.eq_and_eq p.1.2 p'.1.2 p.2.2 p'.2.2 (OnePoint.coe_injective e)
  rw [h1, h2]

theorem tubeExtend_apply {F : G → W → B} (h₀ : ∀ g w, 1 ≤ ‖w‖ → F g w = b₀)
    (hF : ∀ g (h : H) w, F (g * h) w = F g (h • w)) (g : G) {w : W} (hw : ‖w‖ ≤ 1) :
    T.tubeExtend F b₀ ((g • T.slice w : V) : OnePoint V) = F g w :=
  extendBy_apply (j := T.param) (F := fun p : G × UnitBall W ↦ F p.1 p.2)
    (fun _ hp ↦ h₀ _ _ (not_lt.1 fun h ↦ hp (And.intro (mem_univ _) h))) (T.fibre_param hF)
    (g, ⟨w, hw⟩)

theorem localExtend_apply {F : L → W → B} (h₀ : ∀ l w, 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → F l w = b₀) {l : L}
    {w : W} (hl : ‖l‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    T.localExtend F b₀ ((s l • T.slice w : V) : OnePoint V) = F l w :=
  extendBy_apply (j := T.localParam) (F := fun p : UnitBall L × UnitBall W ↦ F p.1 p.2)
    (fun p hp ↦ h₀ _ _ (by
      rw [mem_ofPred_eq, not_and_or, not_lt, not_lt] at hp
      exact hp)) (T.fibre_localParam F) (⟨l, hl⟩, ⟨w, hw⟩)

/-- The two kinds of points of `S^V`: the points `g(v + w)` with `‖w‖ < 1`, and the points outside
of the tube, where the functions `tubeExtend` are constant. -/
theorem tube_cases (a : OnePoint V) :
    (∃ (g : G) (w : W), ‖w‖ < 1 ∧ a = ((g • T.slice w : V) : OnePoint V)) ∨
      ((∀ (g : G) (w : W), ‖w‖ < 1 → a ≠ ((g • T.slice w : V) : OnePoint V)) ∧
        ∀ (F : G → W → B) (b₀ : B), T.tubeExtend F b₀ a = b₀) := by
  by_cases h : a ∈ T.param '' {p | p.1 ∈ univ ∧ ‖(p.2 : W)‖ < 1}
  · obtain ⟨p, hp, rfl⟩ := h
    exact .inl ⟨p.1, p.2, hp.2, rfl⟩
  · exact .inr ⟨fun g w hw e ↦ h ⟨(g, ⟨w, hw.le⟩), ⟨mem_univ _, hw⟩, e.symm⟩,
      fun F b₀ ↦ extendBy_of_notMem h⟩

/-- The two kinds of points of `S^V`: the points `s(l)(v + w)` with `‖l‖ < 1` and `‖w‖ < 1`, and the
other points, where the functions `localExtend` are constant. -/
theorem local_cases (a : OnePoint V) :
    (∃ (l : L) (w : W), ‖l‖ < 1 ∧ ‖w‖ < 1 ∧ a = ((s l • T.slice w : V) : OnePoint V)) ∨
      ((∀ (l : L) (w : W), ‖l‖ < 1 → ‖w‖ < 1 → a ≠ ((s l • T.slice w : V) : OnePoint V)) ∧
        ∀ (F : L → W → B) (b₀ : B), T.localExtend F b₀ a = b₀) := by
  by_cases h : a ∈ T.localParam '' {p | ‖(p.1 : L)‖ < 1 ∧ ‖(p.2 : W)‖ < 1}
  · obtain ⟨p, hp, rfl⟩ := h
    exact .inl ⟨p.1, p.2, hp.1, hp.2, rfl⟩
  · exact .inr ⟨fun l w hl hw e ↦ h ⟨(⟨l, hl.le⟩, ⟨w, hw.le⟩), ⟨hl, hw⟩, e.symm⟩,
      fun F b₀ ↦ extendBy_of_notMem h⟩

theorem tubeExtend_infty (F : G → W → B) (b₀ : B) : T.tubeExtend F b₀ ∞ = b₀ := by
  refine extendBy_of_notMem ?_
  rintro ⟨p, -, h⟩
  exact OnePoint.coe_ne_infty _ h

theorem localExtend_infty (F : L → W → B) (b₀ : B) : T.localExtend F b₀ ∞ = b₀ := by
  refine extendBy_of_notMem ?_
  rintro ⟨p, -, h⟩
  exact OnePoint.coe_ne_infty _ h

/-- The function `tubeExtend F` is equivariant if `F(g g', w) = g F(g', w)`. -/
theorem tubeExtend_smul {F F' : G → W → B} {g : G} {k : B → B}
    (h₀ : ∀ g w, 1 ≤ ‖w‖ → F g w = b₀) (h₀' : ∀ g w, 1 ≤ ‖w‖ → F' g w = b₀)
    (hF : ∀ g (h : H) w, F (g * h) w = F g (h • w))
    (hF' : ∀ g (h : H) w, F' (g * h) w = F' g (h • w)) (hk : k b₀ = b₀)
    (h : ∀ g' w, F' (g * g') w = k (F g' w)) (a : OnePoint V) :
    T.tubeExtend F' b₀ (g • a) = k (T.tubeExtend F b₀ a) := by
  rcases T.tube_cases (B := B) a with ⟨g', w, hw, rfl⟩ | ⟨h1, h2⟩
  · rw [T.tubeExtend_apply h₀ hF g' hw.le, onePoint_smul_coe, ← mul_smul,
      T.tubeExtend_apply h₀' hF' _ hw.le, h]
  · rw [h2, hk]
    rcases T.tube_cases (B := B) (g • a) with ⟨g', w, hw, h3⟩ | ⟨-, h3⟩
    · refine (h1 (g⁻¹ * g') w hw ?_).elim
      rw [mul_smul, ← onePoint_smul_coe, ← h3, inv_smul_smul]
    · exact h3 _ _

/-- The function `localExtend F` is `H`-equivariant if `F(h l, h w) = h F(l, w)`. -/
theorem localExtend_smul {F F' : L → W → B} {h : H} {k : B → B}
    (h₀ : ∀ l w, 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → F l w = b₀) (h₀' : ∀ l w, 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → F' l w = b₀)
    (hk : k b₀ = b₀) (hF : ∀ l w, F' (h • l) (h • w) = k (F l w)) (a : OnePoint V) :
    T.localExtend F' b₀ ((h : G) • a) = k (T.localExtend F b₀ a) := by
  have key : ∀ (h : H) (l : L) (w : W), (h : G) • ((s l • T.slice w : V) : OnePoint V) =
      ((s (h • l) • T.slice (h • w) : V) : OnePoint V) := fun h l w ↦ by
    rw [onePoint_smul_coe, ← mul_smul, ← s.map_smul_mul, mul_smul, T.smul_slice]
  rcases T.local_cases (B := B) a with ⟨l, w, hl, hw, rfl⟩ | ⟨h1, h2⟩
  · rw [T.localExtend_apply h₀ hl.le hw.le, key, T.localExtend_apply h₀'
      ((s.norm_smul h l).trans_le hl.le) ((T.norm_smul h w).trans_le hw.le), hF]
  · rw [h2, hk]
    rcases T.local_cases (B := B) ((h : G) • a) with ⟨l, w, hl, hw, h3⟩ | ⟨-, h3⟩
    · refine (h1 (h⁻¹ • l) (h⁻¹ • w) ((s.norm_smul _ l).trans_lt hl)
        ((T.norm_smul _ w).trans_lt hw) ?_).elim
      rw [← key, ← h3, H.coe_inv, inv_smul_smul]
    · exact h3 _ _

/-! ### Continuity -/

section Continuity

variable [FiniteDimensional ℝ L] [FiniteDimensional ℝ W]
  [ContinuousSMul G V] [TopologicalSpace B] {S : Type*} [TopologicalSpace S]

omit [ContinuousSMul G V] in
include T in
theorem t2Space_onePoint : T2Space (OnePoint V) := by
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  have : ProperSpace V := FiniteDimensional.proper_real V
  infer_instance

theorem continuous_tubeExtend [CompactSpace G] {F : S → G → W → B}
    (hF : Continuous fun p : S × (G × UnitBall W) ↦ F p.1 p.2.1 p.2.2)
    (h₀ : ∀ t g w, 1 ≤ ‖w‖ → F t g w = b₀)
    (hw : ∀ t g (h : H) w, F t (g * h) w = F t g (h • w)) :
    Continuous fun p : S × OnePoint V ↦ T.tubeExtend (F p.1) b₀ p.2 := by
  have := T.t2Space_onePoint
  refine continuous_extendBy (j := T.param) (F := fun t (p : G × UnitBall W) ↦ F t p.1 p.2) ?_
    (T.isOpen_param_image isOpen_univ) hF
    (fun t p hp ↦ h₀ _ _ _ (not_lt.1 fun h ↦ hp ⟨mem_univ _, h⟩)) fun t ↦ T.fibre_param (hw t)
  exact OnePoint.continuous_coe.comp (continuous_fst.smul
    (T.continuous_slice.comp (continuous_subtype_val.comp continuous_snd)))

theorem continuous_localExtend {F : S → L → W → B}
    (hF : Continuous fun p : S × (UnitBall L × UnitBall W) ↦ F p.1 p.2.1 p.2.2)
    (h₀ : ∀ t l w, 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → F t l w = b₀) :
    Continuous fun p : S × OnePoint V ↦ T.localExtend (F p.1) b₀ p.2 := by
  have := T.t2Space_onePoint
  refine continuous_extendBy (j := T.localParam)
    (F := fun t (p : UnitBall L × UnitBall W) ↦ F t p.1 p.2) ?_ T.isOpen_localParam_image hF
    (fun t p hp ↦ h₀ _ _ _ ?_) fun t ↦ T.fibre_localParam (F t)
  · exact OnePoint.continuous_coe.comp ((s.continuous.comp (continuous_subtype_val.comp
      continuous_fst)).smul (T.continuous_slice.comp (continuous_subtype_val.comp continuous_snd)))
  · rw [mem_ofPred_eq, not_and_or, not_lt, not_lt] at hp
    exact hp

end Continuity

/-! ### The collapse map -/

section Collapse

variable [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ W]
  [ContinuousSMul G V] [SMulCommClass H ℝ W]

/-- **The collapse map** `S^V → G₊ ∧_H S^W` of the tube: `g(v + w) ↦ [g, w / (1 - ‖w‖)]` for
`‖w‖ < 1`, and the complement of the tube is sent to the base point (T. tom Dieck, *Transformation
Groups*, p. 148). -/
def collapse : PointedEquivariantMap G (OnePoint V) (PointedInduced (H := H) (∞ : OnePoint W)) ∞
    PointedInduced.base := by
  have h₀ : ∀ (g : G) (w : W), 1 ≤ ‖w‖ →
      (PointedInduced.mk g (ballExpand w) : PointedInduced (H := H) (∞ : OnePoint W)) =
        PointedInduced.base := fun g w hw ↦ by
    rw [ballExpand_of_le hw, PointedInduced.mk_basepoint]
  have hF : ∀ (g : G) (h : H) (w : W), (PointedInduced.mk (g * h) (ballExpand w) :
      PointedInduced (H := H) (∞ : OnePoint W)) = PointedInduced.mk g (ballExpand (h • w)) :=
    fun g h w ↦ by rw [PointedInduced.mk_mul_smul, ballExpand_smul (T.norm_smul h w)]
  refine ⟨⟨⟨T.tubeExtend (fun g w ↦ PointedInduced.mk g (ballExpand w)) PointedInduced.base, ?_⟩,
    fun g a ↦ ?_⟩, T.tubeExtend_infty (fun g w ↦ PointedInduced.mk g (ballExpand w)) _⟩
  · refine (T.continuous_tubeExtend (S := Unit) (F := fun _ g w ↦ PointedInduced.mk g
      (ballExpand w)) ?_ (fun _ ↦ h₀) fun _ ↦ hF).comp (f := fun a ↦ ((), a))
      (continuous_const.prodMk continuous_id)
    refine Collapse.continuous_mk.comp (TwistedProduct.continuous_mk'.comp
      ((continuous_fst.comp continuous_snd).prodMk (continuous_ballExpand.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))
  · exact T.tubeExtend_smul (k := (g • ·)) h₀ h₀ hF hF (PointedInduced.smul_base g)
      (fun g' w ↦ (PointedInduced.smul_mk g g' _).symm) a

theorem collapse_apply (g : G) {w : W} (hw : ‖w‖ ≤ 1) :
    T.collapse.1 ((g • T.slice w : V) : OnePoint V) = PointedInduced.mk g (ballExpand w) :=
  T.tubeExtend_apply (F := fun g w ↦ PointedInduced.mk g (ballExpand w))
    (fun g w hw ↦ by rw [ballExpand_of_le hw, PointedInduced.mk_basepoint])
    (fun g h w ↦ by rw [PointedInduced.mk_mul_smul, ballExpand_smul (T.norm_smul h w)]) g hw

theorem collapse_of_forall_ne {a : OnePoint V}
    (h : ∀ (g : G) (w : W), ‖w‖ < 1 → a ≠ ((g • T.slice w : V) : OnePoint V)) :
    T.collapse.1 a = PointedInduced.base := by
  rcases T.tube_cases (B := PointedInduced (H := H) (∞ : OnePoint W)) a with
    ⟨g, w, hw, h1⟩ | ⟨-, h2⟩
  · exact (h g w hw h1).elim
  · exact h2 (fun g w ↦ PointedInduced.mk g (ballExpand w)) _

/-! ### The transfer of an `H`-map -/

variable {Z : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] {z₀ : Z}
  (hz₀ : ∀ g : G, g • z₀ = z₀) [TopologicalSpace B] [MulAction G B] [ContinuousSMul G B]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℝ W]
  [SMulCommClass H ℝ W] [ContinuousSMul G Z] [ContinuousSMul G B] [NormedSpace ℝ W] in
theorem map_mk_infty (hb₀ : ∀ g : G, g • b₀ = b₀)
    (q : PointedEquivariantMap H (RepSuspension H W (resFix H hz₀)) B Smash.base b₀) (g : G)
    (z : Z) : g • q.1 (Smash.mk ∞ z) = b₀ := by
  rw [Smash.map_mk_left, hb₀]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℝ W]
  [SMulCommClass H ℝ W] [ContinuousSMul G Z] [ContinuousSMul G B] [NormedSpace ℝ W] in
theorem smul_map_mul
    (q : PointedEquivariantMap H (RepSuspension H W (resFix H hz₀)) B Smash.base b₀)
    (g : G) (h : H) (y : OnePoint W) (z : Z) :
    (g * (h : G)) • q.1 (Smash.mk y ((g * (h : G))⁻¹ • z)) =
      g • q.1 (Smash.mk (h • y) (g⁻¹ • z)) := by
  have h1 : (h : G) • (g * (h : G))⁻¹ • z = g⁻¹ • z := by
    rw [← mul_smul]
    congr 1
    group
  have h2 := q.1.map_smul h (Smash.mk y ((g * (h : G))⁻¹ • z))
  rw [Smash.smul_mk] at h2
  rw [mul_smul, ← h1]
  exact congrArg (g • ·) h2.symm

/-- **The `G`-map `S^V ∧ Z → B` of an `H`-map** `q : S^W ∧ Z → B` for pointed `G`-spaces `Z` and
`B`: the composite of the collapse `S^V ∧ Z → (G₊ ∧_H S^W) ∧ Z ≅ G₊ ∧_H (S^W ∧ Z)` with the `G`-map
`G₊ ∧_H (S^W ∧ Z) → B`, `[g, y] ↦ g q(y)`. -/
def transferMap (hb₀ : ∀ g : G, g • b₀ = b₀)
    (q : PointedEquivariantMap H (RepSuspension H W (resFix H hz₀)) B Smash.base b₀) :
    PointedEquivariantMap G (RepSuspension G V hz₀) B Smash.base b₀ := by
  have h₀ : ∀ z (g : G) (w : W), 1 ≤ ‖w‖ → g • q.1 (Smash.mk (ballExpand w) (g⁻¹ • z)) = b₀ :=
    fun z g w hw ↦ by rw [ballExpand_of_le hw, map_mk_infty hz₀ hb₀]
  have hF : ∀ z (g : G) (h : H) (w : W), (g * (h : G)) •
      q.1 (Smash.mk (ballExpand w) ((g * (h : G))⁻¹ • z)) =
        g • q.1 (Smash.mk (ballExpand (h • w)) (g⁻¹ • z)) := fun z g h w ↦ by
    rw [smul_map_mul hz₀, ballExpand_smul (T.norm_smul h w)]
  refine Smash.desc _ hz₀ hb₀ (fun a z ↦ T.tubeExtend
    (fun g w ↦ g • q.1 (Smash.mk (ballExpand w) (g⁻¹ • z))) b₀ a) ?_ (fun g a z ↦ ?_)
    (fun z ↦ T.tubeExtend_infty _ _) fun a ↦ ?_
  · refine (T.continuous_tubeExtend (S := Z) (F := fun z g w ↦ g • q.1 (Smash.mk (ballExpand w)
      (g⁻¹ • z))) ?_ h₀ hF).comp continuous_swap
    refine (continuous_fst.comp continuous_snd).smul ((Smash.continuous_map_mk q).comp
      ((continuous_ballExpand.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_snd))).prodMk
        ((continuous_fst.comp continuous_snd).inv.smul continuous_fst)))
  · refine T.tubeExtend_smul (k := (g • ·)) (h₀ z) (h₀ _) (hF z) (hF _) (hb₀ g) (fun g' w ↦ ?_) a
    rw [mul_smul, mul_inv_rev, mul_smul, inv_smul_smul]
  · rcases T.tube_cases (B := B) a with ⟨g, w, hw, rfl⟩ | ⟨-, h⟩
    · rw [T.tubeExtend_apply (h₀ z₀) (hF z₀) g hw.le, hz₀, Smash.map_mk_right, hb₀]
    · exact h _ _

theorem transferMap_mk (hb₀ : ∀ g : G, g • b₀ = b₀)
    (q : PointedEquivariantMap H (RepSuspension H W (resFix H hz₀)) B Smash.base b₀) (g : G) {w : W}
    (hw : ‖w‖ ≤ 1) (z : Z) :
    (T.transferMap hz₀ hb₀ q).1 (Smash.mk ((g • T.slice w : V) : OnePoint V) z) =
      g • q.1 (Smash.mk (ballExpand w) (g⁻¹ • z)) := by
  refine T.tubeExtend_apply (F := fun g w ↦ g • q.1 (Smash.mk (ballExpand w) (g⁻¹ • z)))
    (fun g w hw ↦ by rw [ballExpand_of_le hw, map_mk_infty hz₀ hb₀]) (fun g h w ↦ ?_) g hw
  rw [smul_map_mul hz₀, ballExpand_smul (T.norm_smul h w)]

theorem transferMap_of_forall_ne (hb₀ : ∀ g : G, g • b₀ = b₀)
    (q : PointedEquivariantMap H (RepSuspension H W (resFix H hz₀)) B Smash.base b₀)
    {a : OnePoint V} (h : ∀ (g : G) (w : W), ‖w‖ < 1 → a ≠ ((g • T.slice w : V) : OnePoint V))
    (z : Z) : (T.transferMap hz₀ hb₀ q).1 (Smash.mk a z) = b₀ := by
  rcases T.tube_cases (B := B) a with ⟨g, w, hw, h1⟩ | ⟨-, h2⟩
  · exact (h g w hw h1).elim
  · exact h2 (fun g w ↦ g • q.1 (Smash.mk (ballExpand w) (g⁻¹ • z))) b₀

/-- **The transfer in terms of the collapse map**: if the collapse map sends `a ∈ S^V` to
`[g, y] ∈ G₊ ∧_H S^W`, then the `G`-map of `q` sends `a ∧ z` to `g q(y ∧ g⁻¹ z)`. -/
theorem transferMap_of_collapse (hb₀ : ∀ g : G, g • b₀ = b₀)
    (q : PointedEquivariantMap H (RepSuspension H W (resFix H hz₀)) B Smash.base b₀)
    {a : OnePoint V} {g : G} {y : OnePoint W} (h : T.collapse.1 a = PointedInduced.mk g y) (z : Z) :
    (T.transferMap hz₀ hb₀ q).1 (Smash.mk a z) = g • q.1 (Smash.mk y (g⁻¹ • z)) := by
  have hF : ∀ (g : G) (h : H) (y : OnePoint W), (g * (h : G)) •
      q.1 (Smash.mk y ((g * (h : G))⁻¹ • z)) = g • q.1 (Smash.mk (h • y) (g⁻¹ • z)) :=
    fun g h y ↦ smul_map_mul hz₀ q g h y z
  rcases T.tube_cases (B := B) a with ⟨g', w, hw, rfl⟩ | ⟨h1, -⟩
  · rw [T.collapse_apply g' hw.le] at h
    rw [T.transferMap_mk hz₀ hb₀ q g' hw.le]
    exact PointedInduced.apply_eq_of_mk_eq (F := fun g y ↦ g • q.1 (Smash.mk y (g⁻¹ • z))) hF
      (fun g ↦ map_mk_infty hz₀ hb₀ q g _) h
  · rw [T.transferMap_of_forall_ne hz₀ hb₀ q h1]
    rw [T.collapse_of_forall_ne h1, ← PointedInduced.mk_basepoint 1] at h
    exact (map_mk_infty hz₀ hb₀ q 1 (1⁻¹ • z)).symm.trans (PointedInduced.apply_eq_of_mk_eq
      (F := fun g y ↦ g • q.1 (Smash.mk y (g⁻¹ • z))) hF (fun g ↦ map_mk_infty hz₀ hb₀ q g _) h)

end Collapse

end OrbitTube

end TopComb
