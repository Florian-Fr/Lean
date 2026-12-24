module

public import TopComb.EquivariantHomotopy.WirthmullerLie.OrbitTube
public import TopComb.EquivariantHomotopy.Stable.SuspensionIsomorphism

/-!
# Maps out of induced spaces `G₊ ∧_H Y`

Let `H` be a closed subgroup of a compact group `G`, let `Y` be a pointed `H`-space, and let
`s : L → G` be a local section of `G → G/H` on an `H`-representation `L` (`TopComb.LocalSection`).

* `TopComb.PointedInduced.lift` is the function on `G₊ ∧_H Y` of an `H`-invariant function on
  `G × Y`, with a criterion for continuity.
* `TopComb.LocalSection.inducedMap`: functions `F : L × Y → B` which are constant for `‖l‖ ≥ 1`
  define pointed `H`-maps `G₊ ∧_H Y → B`, `[s(l) h, y] ↦ F(l, h y)`; the points outside of the image
  of the unit ball are sent to the base point.
* `TopComb.LocalSection.project`: **the pointed `H`-map** `p : G₊ ∧_H Y → S^L ∧ Y`,
  `[s(l) h, y] ↦ l / (1 - ‖l‖) ∧ h y` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
  p. 149).
* `TopComb.smashInducedExtend`: the pointed `G`-map `S^V ∧ (G₊ ∧_H Y) → B`,
  `a ∧ [g, y] ↦ g k(g⁻¹ a ∧ y)`, of a pointed `H`-map `k : S^V ∧ Y → B`. The homotopy class of a
  `G`-map on `S^V ∧ (G₊ ∧_H Y)` is determined by the restriction to `S^V ∧ Y`
  (`TopComb.homotopic_of_smashInduced`).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval

namespace TopComb

variable {G : Type*} [Group G] {H : Subgroup G}

/-! ### Functions on induced spaces -/

namespace PointedInduced

variable {Y : Type*} [MulAction H Y] {y₀ : Y} {B : Type*}

theorem exists_mk_eq (z : PointedInduced (H := H) y₀) : ∃ p : G × Y, mk p.1 p.2 = z := by
  induction z using Collapse.induction with
  | hmk z =>
    induction z using TwistedProduct.ind with
    | hp g y => exact ⟨(g, y), rfl⟩
  | hpt => exact ⟨(1, y₀), mk_basepoint 1⟩

/-- The function on `G₊ ∧_H Y` of a function `F` on `G × Y` with `F(g h, y) = F(g, h y)` and
`F(g, y₀) = b₀`. -/
def lift (F : G → Y → B) (z : PointedInduced (H := H) y₀) : B :=
  F (exists_mk_eq z).choose.1 (exists_mk_eq z).choose.2

theorem lift_mk {F : G → Y → B} {b₀ : B} (hF : ∀ g (h : H) y, F (g * h) y = F g (h • y))
    (h₀ : ∀ g, F g y₀ = b₀) (g : G) (y : Y) :
    lift F (mk g y : PointedInduced (H := H) y₀) = F g y :=
  apply_eq_of_mk_eq hF h₀ (exists_mk_eq (mk g y : PointedInduced (H := H) y₀)).choose_spec

theorem lift_base {F : G → Y → B} {b₀ : B} (hF : ∀ g (h : H) y, F (g * h) y = F g (h • y))
    (h₀ : ∀ g, F g y₀ = b₀) : lift F (base : PointedInduced (H := H) y₀) = b₀ := by
  rw [← mk_basepoint 1, lift_mk hF h₀, h₀]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] [TopologicalSpace B]
  {S : Type*} [TopologicalSpace S]

/-- Continuity of functions on `S × (G₊ ∧_H Y)` for a locally compact space `S`. -/
theorem continuous_prod_iff [ContinuousConstSMul H Y] [LocallyCompactSpace S]
    {f : S × PointedInduced (H := H) y₀ → B} :
    Continuous f ↔ Continuous fun p : S × (G × Y) ↦ f (p.1, mk p.2.1 p.2.2) := by
  refine ⟨fun h ↦ h.comp (continuous_fst.prodMk (Collapse.continuous_mk.comp
    (TwistedProduct.continuous_mk'.comp continuous_snd))), fun h ↦ ?_⟩
  refine AdjunctionSpace.continuous_prod_iff.2 ⟨TwistedProduct.continuous_prod_iff.2 h, ?_⟩
  refine (h.comp (f := fun p : S × PUnit ↦ (p.1, ((1 : G), y₀))) (by fun_prop)).congr fun p ↦ ?_
  exact congrArg (fun z ↦ f (p.1, z)) (mk_basepoint 1)

theorem continuous_lift_prod [ContinuousConstSMul H Y] [LocallyCompactSpace S]
    {F : S → G → Y → B} {b₀ : B}
    (hc : Continuous fun p : S × (G × Y) ↦ F p.1 p.2.1 p.2.2)
    (hF : ∀ t g (h : H) y, F t (g * h) y = F t g (h • y)) (h₀ : ∀ t g, F t g y₀ = b₀) :
    Continuous fun p : S × PointedInduced (H := H) y₀ ↦ lift (F p.1) p.2 :=
  continuous_prod_iff.2 (hc.congr fun p ↦ (lift_mk (hF p.1) (h₀ p.1) _ _).symm)

/-- The pointed `H`-map `Y → G₊ ∧_H Y`, `y ↦ [e, y]`. -/
def unit (y₀ : Y) : PointedEquivariantMap H Y (PointedInduced (H := H) y₀) y₀ base :=
  ⟨⟨⟨fun y ↦ mk 1 y, continuous_mk_one⟩, fun h y ↦ mk_one_smul h y⟩, mk_basepoint 1⟩

theorem unit_apply (y : Y) : (unit (H := H) y₀).1 y = mk 1 y := rfl

end PointedInduced

/-! ### Maps defined by a local section -/

namespace LocalSection

variable [TopologicalSpace G] {L : Type*} [NormedAddCommGroup L] [DistribMulAction H L]
  (s : LocalSection H L) {Y : Type*} [MulAction H Y] {y₀ : Y} {B : Type*} {b₀ : B}

/-- The map `(l, h) ↦ s(l) h`. -/
def param (p : UnitBall L × H) : G := s (p.1 : L) * (p.2 : G)

/-- The function on `G × Y` with the value `F(l, h y)` in `(s(l) h, y)`. -/
def sectionExtend (F : L → Y → B) (b₀ : B) (g : G) (y : Y) : B :=
  extendBy s.param {p | ‖(p.1 : L)‖ < 1} (fun p ↦ F p.1 (p.2 • y)) b₀ g

theorem fibre_param (F : L → Y → B) (y : Y) (p p' : UnitBall L × H) (e : s.param p = s.param p') :
    F p.1 (p.2 • y) = F p'.1 (p'.2 • y) := by
  obtain ⟨h1, h2⟩ := s.eq_and_eq p.1.2 p'.1.2 e
  rw [h1, h2]

theorem sectionExtend_apply {F : L → Y → B} (h₀ : ∀ l y, 1 ≤ ‖l‖ → F l y = b₀) {l : L}
    (hl : ‖l‖ ≤ 1) (h : H) (y : Y) : s.sectionExtend F b₀ (s l * h) y = F l (h • y) :=
  extendBy_apply (j := s.param) (F := fun p : UnitBall L × H ↦ F p.1 (p.2 • y))
    (fun _ hp ↦ h₀ _ _ (not_lt.1 hp)) (s.fibre_param F y) (⟨l, hl⟩, h)

/-- The two kinds of elements of `G`: the products `s(l) h` with `‖l‖ < 1`, and the other elements,
where the functions `sectionExtend` are constant. -/
theorem section_cases (g : G) : (∃ (l : L) (h : H), ‖l‖ < 1 ∧ g = s l * h) ∨
    ((∀ (l : L) (h : H), ‖l‖ < 1 → g ≠ s l * h) ∧
      ∀ (F : L → Y → B) (b₀ : B) (y : Y), s.sectionExtend F b₀ g y = b₀) := by
  by_cases h : g ∈ s.param '' {p | ‖(p.1 : L)‖ < 1}
  · obtain ⟨p, hp, rfl⟩ := h
    exact .inl ⟨p.1, p.2, hp, rfl⟩
  · exact .inr ⟨fun l k hl e ↦ h ⟨(⟨l, hl.le⟩, k), hl, e.symm⟩,
      fun F b₀ y ↦ extendBy_of_notMem h⟩

theorem sectionExtend_mul {F : L → Y → B} (h₀ : ∀ l y, 1 ≤ ‖l‖ → F l y = b₀) (g : G) (h : H)
    (y : Y) : s.sectionExtend F b₀ (g * h) y = s.sectionExtend F b₀ g (h • y) := by
  rcases s.section_cases (Y := Y) (B := B) g with ⟨l, k, hl, rfl⟩ | ⟨h1, h2⟩
  · rw [s.sectionExtend_apply h₀ hl.le, mul_assoc, ← H.coe_mul, s.sectionExtend_apply h₀ hl.le,
      mul_smul]
  · rw [h2]
    rcases s.section_cases (Y := Y) (B := B) (g * h) with ⟨l, k, hl, h3⟩ | ⟨-, h3⟩
    · refine (h1 l (k * h⁻¹) hl ?_).elim
      rw [H.coe_mul, ← mul_assoc, ← h3, H.coe_inv, mul_inv_cancel_right]
    · exact h3 _ _ _

theorem sectionExtend_smul {F F' : L → Y → B} (h₀ : ∀ l y, 1 ≤ ‖l‖ → F l y = b₀)
    (h₀' : ∀ l y, 1 ≤ ‖l‖ → F' l y = b₀) {h : H} {k : B → B} (hk : k b₀ = b₀)
    (hF : ∀ l y, F (h • l) (h • y) = k (F' l y))
    (g : G) (y : Y) : s.sectionExtend F b₀ (h * g) y = k (s.sectionExtend F' b₀ g y) := by
  have key : ∀ (h h' : H) (l : L), (h : G) * (s l * (h' : G)) = s (h • l) * ((h * h' : H) : G) :=
    fun h h' l ↦ by rw [H.coe_mul, ← mul_assoc, ← mul_assoc, s.map_smul_mul]
  rcases s.section_cases (Y := Y) (B := B) g with ⟨l, k', hl, rfl⟩ | ⟨h1, h2⟩
  · rw [s.sectionExtend_apply h₀' hl.le, key, s.sectionExtend_apply h₀
      ((s.norm_smul h l).trans_le hl.le), mul_smul, hF]
  · rw [h2, hk]
    rcases s.section_cases (Y := Y) (B := B) (h * g) with ⟨l, k', hl, h3⟩ | ⟨-, h3⟩
    · refine (h1 (h⁻¹ • l) (h⁻¹ * k') ((s.norm_smul _ l).trans_lt hl) ?_).elim
      rw [← key, ← h3, H.coe_inv, inv_mul_cancel_left]
    · exact h3 _ _ _

theorem sectionExtend_base (hy₀ : ∀ h : H, h • y₀ = y₀) {F : L → Y → B}
    (h₀ : ∀ l y, 1 ≤ ‖l‖ → F l y = b₀) (hy : ∀ l, F l y₀ = b₀) (g : G) :
    s.sectionExtend F b₀ g y₀ = b₀ := by
  rcases s.section_cases (Y := Y) (B := B) g with ⟨l, k, hl, rfl⟩ | ⟨-, h2⟩
  · rw [s.sectionExtend_apply h₀ hl.le, hy₀, hy]
  · exact h2 _ _ _

theorem isOpen_param_image : IsOpen (s.param '' {p | ‖(p.1 : L)‖ < 1}) := by
  convert s.isOpen_image using 1
  ext g
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, p.2, hp, rfl⟩
  · rintro ⟨l, h, hl, rfl⟩
    exact ⟨(⟨l, hl.le⟩, h), hl, rfl⟩

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace H] [NormedSpace ℝ L]
  [FiniteDimensional ℝ L] [TopologicalSpace Y] [ContinuousSMul H Y] [TopologicalSpace B]
  {S : Type*} [TopologicalSpace S]

theorem continuous_sectionExtend {F : S → L → Y → B}
    (hc : Continuous fun p : S × (UnitBall L × Y) ↦ F p.1 p.2.1 p.2.2)
    (h₀ : ∀ t l y, 1 ≤ ‖l‖ → F t l y = b₀) :
    Continuous fun p : S × (G × Y) ↦ s.sectionExtend (F p.1) b₀ p.2.1 p.2.2 := by
  refine (continuous_extendBy (T := S × Y) (j := s.param) (O := {p | ‖(p.1 : L)‖ < 1})
    (F := fun t (p : UnitBall L × H) ↦ F t.1 p.1 (p.2 • t.2)) (b₀ := b₀) ?_ s.isOpen_param_image ?_
    (fun t p hp ↦ h₀ _ _ _ (not_lt.1 hp)) fun t ↦ s.fibre_param (F t.1) t.2).comp
    (f := fun p : S × (G × Y) ↦ ((p.1, p.2.2), p.2.1)) (by fun_prop)
  · exact (s.continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)
  · exact hc.comp (f := fun p : (S × Y) × (UnitBall L × H) ↦ (p.1.1, (p.2.1, p.2.2 • p.1.2)))
      (by fun_prop)

variable [MulAction H B] (hy₀ : ∀ h : H, h • y₀ = y₀) (hb₀ : ∀ h : H, h • b₀ = b₀)

/-- **The pointed `H`-map** `G₊ ∧_H Y → B`, `[s(l) h, y] ↦ F(l, h y)`, of a function `F` on `L × Y`
which is constant for `‖l‖ ≥ 1`. -/
def inducedMap (F : L → Y → B)
    (hc : Continuous fun p : UnitBall L × Y ↦ F p.1 p.2) (h₀ : ∀ l y, 1 ≤ ‖l‖ → F l y = b₀)
    (hy : ∀ l, F l y₀ = b₀) (hs : ∀ (h : H) l y, F (h • l) (h • y) = h • F l y) :
    PointedEquivariantMap H (PointedInduced (H := H) y₀) B PointedInduced.base b₀ :=
  ⟨⟨⟨PointedInduced.lift (s.sectionExtend F b₀),
      (PointedInduced.continuous_lift_prod (S := Unit) (F := fun _ ↦ s.sectionExtend F b₀)
        (s.continuous_sectionExtend (S := Unit) (F := fun _ ↦ F) (hc.comp continuous_snd)
          fun _ ↦ h₀) (fun _ ↦ s.sectionExtend_mul h₀)
        fun _ ↦ s.sectionExtend_base hy₀ h₀ hy).comp (f := fun z ↦ ((), z))
          (continuous_const.prodMk continuous_id)⟩, fun h z ↦ by
      obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
      have hl := PointedInduced.lift_mk (s.sectionExtend_mul h₀) (s.sectionExtend_base hy₀ h₀ hy)
      exact (congrArg _ (PointedInduced.smul_mk (h : G) g y)).trans ((hl _ _).trans
        ((s.sectionExtend_smul (k := (h • ·)) h₀ h₀ (hb₀ h) (hs h) g y).trans
          (congrArg (h • ·) (hl g y)).symm))⟩,
    PointedInduced.lift_base (s.sectionExtend_mul h₀) (s.sectionExtend_base hy₀ h₀ hy)⟩

theorem inducedMap_mk (F : L → Y → B) (hc h₀ hy hs) {l : L} (hl : ‖l‖ ≤ 1) (h : H) (y : Y) :
    (s.inducedMap hy₀ hb₀ F hc h₀ hy hs).1 (PointedInduced.mk (s l * h) y) = F l (h • y) :=
  (PointedInduced.lift_mk (s.sectionExtend_mul h₀) (s.sectionExtend_base hy₀ h₀ hy) _ _).trans
    (s.sectionExtend_apply h₀ hl h y)

theorem inducedMap_of_forall_ne (F : L → Y → B) (hc h₀ hy hs) {g : G}
    (hg : ∀ (l : L) (h : H), ‖l‖ < 1 → g ≠ s l * h) (y : Y) :
    (s.inducedMap hy₀ hb₀ F hc h₀ hy hs).1 (PointedInduced.mk g y) = b₀ := by
  refine (PointedInduced.lift_mk (s.sectionExtend_mul h₀) (s.sectionExtend_base hy₀ h₀ hy)
    _ _).trans ?_
  rcases s.section_cases (Y := Y) (B := B) g with ⟨l, k, hl, h1⟩ | ⟨-, h2⟩
  · exact (hg l k hl h1).elim
  · exact h2 _ _ _

include hy₀ hb₀ in
/-- A homotopy of functions on `L × Y` defines a homotopy of the maps on `G₊ ∧_H Y`. -/
theorem inducedMap_homotopic (F : I → L → Y → B)
    (hc : Continuous fun p : I × (UnitBall L × Y) ↦ F p.1 p.2.1 p.2.2)
    (h₀ : ∀ t l y, 1 ≤ ‖l‖ → F t l y = b₀) (hy : ∀ t l, F t l y₀ = b₀)
    (hs : ∀ t (h : H) l y, F t (h • l) (h • y) = h • F t l y)
    {f₀ f₁ : PointedEquivariantMap H (PointedInduced (H := H) y₀) B PointedInduced.base b₀}
    (hf₀ : ∀ g y, f₀.1 (PointedInduced.mk g y) = s.sectionExtend (F 0) b₀ g y)
    (hf₁ : ∀ g y, f₁.1 (PointedInduced.mk g y) = s.sectionExtend (F 1) b₀ g y) :
    PointedEquivariantHomotopic f₀ f₁ := by
  have hl : ∀ t g y, PointedInduced.lift (s.sectionExtend (F t) b₀)
      (PointedInduced.mk g y : PointedInduced (H := H) y₀) = s.sectionExtend (F t) b₀ g y :=
    fun t ↦ PointedInduced.lift_mk (s.sectionExtend_mul (h₀ t))
      (s.sectionExtend_base hy₀ (h₀ t) (hy t))
  refine ⟨{
    toFun := fun p ↦ PointedInduced.lift (s.sectionExtend (F p.1) b₀) p.2
    continuous_toFun := PointedInduced.continuous_lift_prod (s.continuous_sectionExtend hc h₀)
      (fun t ↦ s.sectionExtend_mul (h₀ t)) fun t ↦ s.sectionExtend_base hy₀ (h₀ t) (hy t)
    map_zero_left := fun z ↦ ?_
    map_one_left := fun z ↦ ?_
    prop' := fun t h z ↦ ?_ }, fun t ↦ PointedInduced.lift_base (s.sectionExtend_mul (h₀ t))
      (s.sectionExtend_base hy₀ (h₀ t) (hy t))⟩
  · obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    exact (hl 0 g y).trans (hf₀ g y).symm
  · obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    exact (hl 1 g y).trans (hf₁ g y).symm
  · obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    refine (congrArg (PointedInduced.lift (s.sectionExtend (F t) b₀))
      (PointedInduced.smul_mk (h : G) g y)).trans ((hl t ((h : G) * g) y).trans
        ((s.sectionExtend_smul (k := (h • ·)) (h₀ t) (h₀ t) (hb₀ h) (hs t h) g y).trans
          (congrArg (h • ·) (hl t g y)).symm))

variable [SMulCommClass H ℝ L]

/-- **The pointed `H`-map** `p : G₊ ∧_H Y → S^L ∧ Y`, `[s(l) h, y] ↦ l / (1 - ‖l‖) ∧ h y`, which
collapses the complement of a neighbourhood of `[H, Y]` to the base point (T. tom Dieck,
*Transformation Groups*, p. 149). -/
def project : PointedEquivariantMap H (PointedInduced (H := H) y₀) (RepSuspension H L hy₀)
    PointedInduced.base Smash.base :=
  s.inducedMap hy₀ Smash.smul_base (fun l y ↦ Smash.mk (ballExpand l) y)
    (Collapse.continuous_mk.comp ((continuous_ballExpand.comp (continuous_subtype_val.comp
      continuous_fst)).prodMk continuous_snd))
    (fun l y hl ↦ by rw [ballExpand_of_le hl, Smash.mk_left]) (fun l ↦ Smash.mk_right _)
    fun h l y ↦ by rw [ballExpand_smul (s.norm_smul h l)]; rfl

theorem project_mk {l : L} (hl : ‖l‖ ≤ 1) (h : H) (y : Y) :
    (s.project hy₀).1 (PointedInduced.mk (s l * h) y) = Smash.mk (ballExpand l) (h • y) :=
  s.inducedMap_mk hy₀ Smash.smul_base _ _ _ _ _ hl h y

theorem project_of_forall_ne {g : G} (hg : ∀ (l : L) (h : H), ‖l‖ < 1 → g ≠ s l * h) (y : Y) :
    (s.project hy₀).1 (PointedInduced.mk g y) = Smash.base :=
  s.inducedMap_of_forall_ne hy₀ Smash.smul_base _ _ _ _ _ hg y

end LocalSection

/-! ### Maps on `S^V ∧ (G₊ ∧_H Y)` -/

section SmashInduced

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
  [ContinuousSMul G V] {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousConstSMul H Y]
  {y₀ : Y} (hy₀ : ∀ h : H, h • y₀ = y₀) {B : Type*} [TopologicalSpace B] [MulAction G B]
  [ContinuousSMul G B] {b₀ : B} (hb₀ : ∀ g : G, g • b₀ = b₀)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [ContinuousSMul G V] [ContinuousConstSMul H Y] [ContinuousSMul G B] in
theorem smashInduced_mul (k : PointedEquivariantMap H (RepSuspension H V hy₀) B Smash.base b₀)
    (a : OnePoint V) (g : G) (h : H) (y : Y) :
    (g * (h : G)) • k.1 (Smash.mk ((g * (h : G))⁻¹ • a) y) =
      g • k.1 (Smash.mk (g⁻¹ • a) (h • y)) := by
  have h1 : (h : G) • (g * (h : G))⁻¹ • a = g⁻¹ • a := by
    rw [← mul_smul]
    congr 1
    group
  have h2 := k.1.map_smul h (Smash.mk ((g * (h : G))⁻¹ • a) y)
  rw [Smash.smul_mk] at h2
  rw [mul_smul, ← h1]
  exact congrArg (g • ·) h2.symm

/-- **The pointed `G`-map** `S^V ∧ (G₊ ∧_H Y) → B`, `a ∧ [g, y] ↦ g k(g⁻¹ a ∧ y)`, of a pointed
`H`-map `k : S^V ∧ Y → B`. -/
def smashInducedExtend (k : PointedEquivariantMap H (RepSuspension H V hy₀) B Smash.base b₀) :
    PointedEquivariantMap G (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) B
      Smash.base b₀ := by
  have hF : ∀ a g (h : H) y, (g * (h : G)) • k.1 (Smash.mk ((g * (h : G))⁻¹ • a) y) =
    g • k.1 (Smash.mk (g⁻¹ • a) (h • y)) := smashInduced_mul hy₀ k
  have h₀ : ∀ (a : OnePoint V) (g : G), g • k.1 (Smash.mk (g⁻¹ • a) y₀) = b₀ := fun a g ↦ by
    rw [Smash.map_mk_right, hb₀]
  have : ProperSpace V := FiniteDimensional.proper_real V
  refine Smash.desc _ _ hb₀ (fun a z ↦ PointedInduced.lift
    (fun g y ↦ g • k.1 (Smash.mk (g⁻¹ • a) y)) z) ?_ (fun g a z ↦ ?_) (fun z ↦ ?_) fun a ↦
      PointedInduced.lift_base (hF a) (h₀ a)
  · refine PointedInduced.continuous_lift_prod (S := OnePoint V)
      (F := fun a g y ↦ g • k.1 (Smash.mk (g⁻¹ • a) y)) ?_ hF h₀
    exact (continuous_fst.comp continuous_snd).smul ((Smash.continuous_map_mk k).comp
      (((continuous_fst.comp continuous_snd).inv.smul continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))
  · obtain ⟨⟨g', y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    rw [PointedInduced.smul_mk, PointedInduced.lift_mk (hF _) (h₀ _),
      PointedInduced.lift_mk (hF _) (h₀ _), mul_smul, mul_inv_rev, mul_smul, inv_smul_smul]
  · obtain ⟨⟨g', y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    rw [PointedInduced.lift_mk (hF _) (h₀ _), onePoint_smul_infty, Smash.map_mk_left, hb₀]

theorem smashInducedExtend_mk
    (k : PointedEquivariantMap H (RepSuspension H V hy₀) B Smash.base b₀) (a : OnePoint V) (g : G)
    (y : Y) : (smashInducedExtend hy₀ hb₀ k).1 (Smash.mk a (PointedInduced.mk g y)) =
      g • k.1 (Smash.mk (g⁻¹ • a) y) :=
  PointedInduced.lift_mk (F := fun g y ↦ g • k.1 (Smash.mk (g⁻¹ • a) y)) (smashInduced_mul hy₀ k a)
    (fun g ↦ by rw [Smash.map_mk_right, hb₀]) g y

include hb₀ in
/-- Two pointed `G`-maps on `S^V ∧ (G₊ ∧_H Y)` are homotopic if their restrictions to `S^V ∧ Y`
are homotopic as `H`-maps. -/
theorem homotopic_of_smashInduced
    {f₀ f₁ : PointedEquivariantMap G
      (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) B Smash.base b₀}
    {k₀ k₁ : PointedEquivariantMap H (RepSuspension H V hy₀) B Smash.base b₀}
    (h : PointedEquivariantHomotopic k₀ k₁)
    (h₀ : ∀ a y, k₀.1 (Smash.mk a y) = f₀.1 (Smash.mk a (PointedInduced.mk 1 y)))
    (h₁ : ∀ a y, k₁.1 (Smash.mk a y) = f₁.1 (Smash.mk a (PointedInduced.mk 1 y))) :
    PointedEquivariantHomotopic f₀ f₁ := by
  obtain ⟨K, hK⟩ := h
  have : ProperSpace V := FiniteDimensional.proper_real V
  have hF : ∀ (p : I × OnePoint V) g (h : H) y,
      (g * (h : G)) • K (p.1, Smash.mk ((g * (h : G))⁻¹ • p.2) y) =
        g • K (p.1, Smash.mk (g⁻¹ • p.2) (h • y)) := fun p g h y ↦ by
    have h1 : (h : G) • (g * (h : G))⁻¹ • p.2 = g⁻¹ • p.2 := by
      rw [← mul_smul]
      congr 1
      group
    have h2 := K.map_smul p.1 h (Smash.mk ((g * (h : G))⁻¹ • p.2) y)
    rw [Smash.smul_mk] at h2
    rw [mul_smul, ← h1]
    exact congrArg (g • ·) h2.symm
  have hz : ∀ (p : I × OnePoint V) (g : G), g • K (p.1, Smash.mk (g⁻¹ • p.2) y₀) = b₀ :=
    fun p g ↦ by
      have h1 : (Smash.mk (g⁻¹ • p.2) y₀ : RepSuspension H V hy₀) = Smash.base := Smash.mk_right _
      rw [h1, hK, hb₀]
  have key : ∀ (f : PointedEquivariantMap G
      (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) B Smash.base b₀)
      (a : OnePoint V) (g : G) (y : Y), g • f.1 (Smash.mk (g⁻¹ • a) (PointedInduced.mk 1 y)) =
        f.1 (Smash.mk a (PointedInduced.mk g y)) := fun f a g y ↦ by
    refine (f.1.map_smul g _).symm.trans (congrArg f.1 ?_)
    rw [Smash.smul_mk, smul_inv_smul, PointedInduced.smul_mk, mul_one]
  refine Smash.homotopic_of hb₀ (fun t a z ↦ PointedInduced.lift
    (fun g y ↦ g • K (t, Smash.mk (g⁻¹ • a) y)) z) ?_ (fun g t a z ↦ ?_) (fun t z ↦ ?_)
    (fun t a ↦ PointedInduced.lift_base (hF (t, a)) (hz (t, a))) (fun a z ↦ ?_) fun a z ↦ ?_
  · refine (PointedInduced.continuous_lift_prod (S := I × OnePoint V)
      (F := fun p g y ↦ g • K (p.1, Smash.mk (g⁻¹ • p.2) y)) ?_ hF hz).comp
      (f := fun p : I × (OnePoint V × PointedInduced (H := H) y₀) ↦ ((p.1, p.2.1), p.2.2))
      (by fun_prop)
    refine (continuous_fst.comp continuous_snd).smul (K.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk (Collapse.continuous_mk.comp
        (((continuous_fst.comp continuous_snd).inv.smul (continuous_snd.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_snd)))))
  · obtain ⟨⟨g', y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    rw [PointedInduced.smul_mk, PointedInduced.lift_mk (hF (t, g • a)) (hz (t, g • a)),
      PointedInduced.lift_mk (hF (t, a)) (hz (t, a)), mul_smul, mul_inv_rev, mul_smul,
      inv_smul_smul]
  · obtain ⟨⟨g', y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    refine (PointedInduced.lift_mk (hF (t, ∞)) (hz (t, ∞)) _ _).trans ?_
    have h1 : (Smash.mk ∞ y : RepSuspension H V hy₀) = Smash.base := Smash.mk_left _
    rw [onePoint_smul_infty, h1, hK, hb₀]
  · obtain ⟨⟨g', y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    refine (PointedInduced.lift_mk (hF (0, a)) (hz (0, a)) _ _).trans ?_
    rw [← key f₀, ← h₀]
    exact congrArg (g' • ·) (K.apply_zero _)
  · obtain ⟨⟨g', y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    refine (PointedInduced.lift_mk (hF (1, a)) (hz (1, a)) _ _).trans ?_
    rw [← key f₁, ← h₁]
    exact congrArg (g' • ·) (K.apply_one _)

end SmashInduced

end TopComb
