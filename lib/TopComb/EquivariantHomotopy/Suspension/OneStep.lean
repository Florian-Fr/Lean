module

public import TopComb.EquivariantHomotopy.Suspension.Excision
public import TopComb.EquivariantHomotopy.Suspension.MapsRel
public import TopComb.Homotopy.Backport.UnreducedSuspension
public import TopComb.Homotopy.Backport.ReducedSuspension
public import TauCeti.Topology.Homotopy.Extension.Collapse
public import TauCeti.Topology.Homotopy.Extension.Prod

/-!
# The suspension theorem of Freudenthal for general spaces

Let `Y` be a space with `π_k(Y) = 0` for `k < m`, and let `y₀ ∈ Y` be a closed point such that
`{y₀} ⊆ Y` is a cofibration. Then the map `Y → Ω ΣY` which sends `y` to the loop `t ↦ [y, t]` is
`n`-connected for all `n < 2m` (`TopComb.isNConnected_meridian`), and `π_k(ΣY) = 0` for `k ≤ m`
(`TopComb.piVanishBelow_reducedSuspension`).

The proof applies the excision theorem to the covering of the unreduced suspension by the two open
cones (T. tom Dieck, K. H. Kamps, D. Puppe, *Homotopietheorie*, Section 16; compare tom Dieck,
*Transformation Groups*, p. 108–109).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti
open scoped Topology.Homotopy

universe u

namespace TopComb

/-! ### Heights in the unreduced suspension -/

namespace USusp

variable {Y : Type u} [TopologicalSpace Y]

/-- The height `[y, t] ↦ t` on the unreduced suspension. -/
def height : C(UnreducedSuspension Y, I) :=
  UnreducedSuspension.lift ContinuousMap.snd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
theorem height_mk (y : Y) (t : I) : height (UnreducedSuspension.mk Y (y, t)) = t :=
  UnreducedSuspension.lift_mk _ _ _ _

/-- A coordinate in `Y` of a point of the unreduced suspension. It is only determined away from the
two poles. -/
def coord (z : UnreducedSuspension Y) : Y :=
  (Function.surjInv UnreducedSuspension.mk_surjective z).1

theorem mk_coord (z : UnreducedSuspension Y) :
    UnreducedSuspension.mk Y (coord z, height z) = z := by
  have h := Function.surjInv_eq UnreducedSuspension.mk_surjective z
  have h2 : height z = (Function.surjInv UnreducedSuspension.mk_surjective z).2 := by
    conv_lhs => rw [← h]
    exact height_mk _ _
  rw [h2]
  exact h

theorem coord_mk {y : Y} {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    coord (UnreducedSuspension.mk Y (y, t)) = y := by
  have h := mk_coord (UnreducedSuspension.mk Y (y, t))
  rw [height_mk, UnreducedSuspension.mk_eq_mk_iff] at h
  exact h.2 h0 h1

/-- The point of the unreduced suspension over the coordinate of `z`, at height `s`. -/
def over (z : UnreducedSuspension Y) (s : I) : UnreducedSuspension Y :=
  UnreducedSuspension.mk Y (coord z, s)

@[simp]
theorem height_over (z : UnreducedSuspension Y) (s : I) : height (over z s) = s := height_mk _ _

theorem over_height (z : UnreducedSuspension Y) : over z (height z) = z := mk_coord z

theorem over_mk {y : Y} {t s : I} (h : t = 0 ∨ t = 1 → s = 0 ∨ s = 1) :
    over (UnreducedSuspension.mk Y (y, t)) s = UnreducedSuspension.mk Y (y, s) := by
  by_cases ht : t = 0 ∨ t = 1
  · rcases h ht with rfl | rfl
    · exact UnreducedSuspension.mk_zero_eq _ _
    · exact UnreducedSuspension.mk_one_eq _ _
  · push Not at ht
    rw [over, coord_mk ht.1 ht.2]

/-- Changing the height of the points of an open set is continuous, if the new height is an end
of the interval whenever the old one is. -/
theorem continuous_over {U : Set (UnreducedSuspension Y)} (hU : IsOpen U) (θ : C(I × I, I))
    (hθ : ∀ s, ∀ z ∈ U, height z = 0 ∨ height z = 1 → θ (s, height z) = 0 ∨ θ (s, height z) = 1) :
    Continuous fun p : I × U ↦ over p.2.1 (θ (p.1, height p.2.1)) := by
  have hq := (UnreducedSuspension.isQuotientMap_mk (X := Y)).restrictPreimage_isOpen hU
  refine hq.continuous_lift_prod_right (g := fun p : I × U ↦ over p.2.1 (θ (p.1, height p.2.1))) ?_
  have : Continuous fun p : I × ((UnreducedSuspension.mk Y) ⁻¹' U) ↦
      UnreducedSuspension.mk Y (p.2.1.1, θ (p.1, p.2.1.2)) := by fun_prop
  refine this.congr fun p ↦ ?_
  obtain ⟨s, ⟨⟨y, t⟩, hp⟩⟩ := p
  have h := hθ s _ hp
  rw [height_mk] at h
  change _ = over (UnreducedSuspension.mk Y (y, t))
    (θ (s, height (UnreducedSuspension.mk Y (y, t))))
  rw [height_mk, over_mk h]

/-- The open lower cone, the complement of the pole of height `1`. -/
def lower (Y : Type u) [TopologicalSpace Y] : Set (UnreducedSuspension Y) := {z | height z ≠ 1}

/-- The open upper cone, the complement of the pole of height `0`. -/
def upper (Y : Type u) [TopologicalSpace Y] : Set (UnreducedSuspension Y) := {z | height z ≠ 0}

theorem isOpen_lower : IsOpen (lower Y) := isOpen_compl_singleton.preimage height.continuous

theorem isOpen_upper : IsOpen (upper Y) := isOpen_compl_singleton.preimage height.continuous

theorem lower_union_upper : lower Y ∪ upper Y = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases h : height z = 1
  · exact .inr (by simp [upper, h])
  · exact .inl h

/-- The height `(1 - s) t`. -/
def downHeight : C(I × I, I) := ⟨fun p ↦ σ p.1 * p.2, by fun_prop⟩

/-- The height `s + (1 - s) t`. -/
def upHeight : C(I × I, I) := ⟨fun p ↦ σ (σ p.1 * σ p.2), by fun_prop⟩

theorem midHeight_mem (p : I × I) : (1 - (p.1 : ℝ)) * p.2 + p.1 / 2 ∈ I := by
  have h1 := p.1.2
  have h2 := p.2.2
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- The height `(1 - s) t + s / 2`. -/
def midHeight : C(I × I, I) where
  toFun p := ⟨(1 - (p.1 : ℝ)) * p.2 + p.1 / 2, midHeight_mem p⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) midHeight_mem

theorem midHeight_ne {s t : I} (h : t ≠ 0) (h' : t ≠ 1) :
    midHeight (s, t) ≠ 0 ∧ midHeight (s, t) ≠ 1 := by
  have ht0 : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 h
  have ht1 : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h'
  have h1 := s.2
  constructor <;> intro h2 <;> have h3 := congrArg Subtype.val h2 <;>
    change (1 - (s : ℝ)) * t + s / 2 = _ at h3 <;> simp only [Icc.coe_zero, Icc.coe_one] at h3 <;>
    rcases h1.1.eq_or_lt with h4 | h4 <;> nlinarith [h1.1, h1.2]

theorem midHeight_zero_ne (s : I) : midHeight (s, 0) ≠ 1 := fun h ↦ by
  have h3 := congrArg Subtype.val h
  change (1 - (s : ℝ)) * (0 : ℝ) + s / 2 = 1 at h3
  linarith [s.2.2]

theorem midHeight_one_ne (s : I) : midHeight (s, 1) ≠ 0 := fun h ↦ by
  have h3 := congrArg Subtype.val h
  change (1 - (s : ℝ)) * (1 : ℝ) + s / 2 = 0 at h3
  linarith [s.2.2]

theorem over_mem_lower (p : I × lower Y) :
    over p.2.1 (downHeight (p.1, height p.2.1)) ∈ lower Y := by
  change height _ ≠ 1
  rw [height_over]
  intro h
  have h1 := congrArg Subtype.val h
  change ((σ p.1 * height p.2.1 : I) : ℝ) = 1 at h1
  have h2 : ((height p.2.1 : I) : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 p.2.2
  have h3 : (σ p.1 * height p.2.1 : I) ≤ height p.2.1 := mul_le_of_le_one_left' le_one'
  have h4 : ((σ p.1 * height p.2.1 : I) : ℝ) ≤ height p.2.1 := h3
  linarith

/-- The contraction of the lower cone to its pole. -/
def lowerContraction : C(I × lower Y, lower Y) where
  toFun p := ⟨over p.2.1 (downHeight (p.1, height p.2.1)), over_mem_lower p⟩
  continuous_toFun := Continuous.subtype_mk (continuous_over isOpen_lower downHeight
    fun s z hz h ↦ .inl (by
      rw [h.resolve_right hz]
      exact mul_zero _)) over_mem_lower

theorem over_mem_upper (p : I × upper Y) :
    over p.2.1 (upHeight (p.1, height p.2.1)) ∈ upper Y := by
  change height _ ≠ 0
  rw [height_over]
  intro h
  have h1 : (σ p.1 * σ (height p.2.1) : I) = 1 := by
    rw [← unitInterval.symm_symm (_ * _)]
    exact (congrArg σ h).trans unitInterval.symm_zero
  have h2 : (σ p.1 * σ (height p.2.1) : I) ≤ σ (height p.2.1) :=
    mul_le_of_le_one_left' le_one'
  rw [h1] at h2
  have h3 : σ (height p.2.1) = 1 := le_antisymm le_one' h2
  exact p.2.2 (by rw [← unitInterval.symm_symm (height p.2.1), h3, unitInterval.symm_one])

/-- The contraction of the upper cone to its pole. -/
def upperContraction : C(I × upper Y, upper Y) where
  toFun p := ⟨over p.2.1 (upHeight (p.1, height p.2.1)), over_mem_upper p⟩
  continuous_toFun := Continuous.subtype_mk (continuous_over isOpen_upper upHeight
    fun s z hz h ↦ .inr (by
      rw [h.resolve_left hz]
      change σ (σ s * σ 1) = 1
      rw [unitInterval.symm_one, mul_zero, unitInterval.symm_zero])) over_mem_upper

theorem over_mem_inter (p : I × (lower Y ∩ upper Y : Set (UnreducedSuspension Y))) :
    over p.2.1 (midHeight (p.1, height p.2.1)) ∈ lower Y ∩ upper Y := by
  have h := midHeight_ne (s := p.1) p.2.2.2 p.2.2.1
  exact ⟨by simpa [lower] using h.2, by simpa [upper] using h.1⟩

/-- The deformation of the intersection of the two cones to the height `1/2`. -/
def middleDeformation : C(I × (lower Y ∩ upper Y : Set (UnreducedSuspension Y)),
    (lower Y ∩ upper Y : Set (UnreducedSuspension Y))) where
  toFun p := ⟨over p.2.1 (midHeight (p.1, height p.2.1)), over_mem_inter p⟩
  continuous_toFun := Continuous.subtype_mk (continuous_over (isOpen_lower.inter isOpen_upper)
    midHeight fun _ _ hz h ↦ (h.elim hz.2 hz.1).elim) over_mem_inter

theorem downHeight_zero (t : I) : downHeight (0, t) = t := by
  change σ 0 * t = t
  rw [unitInterval.symm_zero, one_mul]

theorem downHeight_one (t : I) : downHeight (1, t) = 0 := by
  change σ 1 * t = 0
  rw [unitInterval.symm_one, zero_mul]

theorem upHeight_zero (t : I) : upHeight (0, t) = t := by
  change σ (σ 0 * σ t) = t
  rw [unitInterval.symm_zero, one_mul, unitInterval.symm_symm]

theorem upHeight_one (t : I) : upHeight (1, t) = 1 := by
  change σ (σ 1 * σ t) = 1
  rw [unitInterval.symm_one, zero_mul, unitInterval.symm_zero]

theorem midHeight_zero (t : I) : midHeight (0, t) = t :=
  Subtype.ext (by simp [midHeight])

theorem midHeight_one (t : I) : midHeight (1, t) = ⟨1 / 2, by norm_num, by norm_num⟩ :=
  Subtype.ext (by simp [midHeight])

/-- The lower cone is homotopy equivalent to a point. -/
theorem piVanishBelow_lower (y₀ : Y) (n : ℕ) : PiVanishBelow n (lower Y) := by
  have hN : UnreducedSuspension.mk Y (y₀, 0) ∈ lower Y := by simp [lower]
  let e : ContinuousMap.HomotopyEquiv PUnit.{u + 1} (lower Y) :=
    { toFun := ContinuousMap.const _ ⟨_, hN⟩
      invFun := ContinuousMap.const _ PUnit.unit
      left_inv := ⟨ContinuousMap.Homotopy.refl _⟩
      right_inv := ⟨(⟨lowerContraction, fun z ↦ Subtype.ext (by
          change over _ (downHeight (0, _)) = _
          rw [downHeight_zero]
          exact over_height _), fun z ↦ Subtype.ext (by
          change over _ (downHeight (1, _)) = _
          rw [downHeight_one]
          exact UnreducedSuspension.mk_zero_eq _ _)⟩ :
        ContinuousMap.Homotopy (ContinuousMap.id _) _).symm⟩ }
  exact PiVanishBelow.of_homotopyEquiv
    ⟨⟨PUnit.unit⟩, fun k _ x ↦ subsingleton_homotopyGroup_unit k x⟩ e

/-- The upper cone is homotopy equivalent to a point. -/
theorem piVanishBelow_upper (y₀ : Y) (n : ℕ) : PiVanishBelow n (upper Y) := by
  have hN : UnreducedSuspension.mk Y (y₀, 1) ∈ upper Y := by simp [upper]
  let e : ContinuousMap.HomotopyEquiv PUnit.{u + 1} (upper Y) :=
    { toFun := ContinuousMap.const _ ⟨_, hN⟩
      invFun := ContinuousMap.const _ PUnit.unit
      left_inv := ⟨ContinuousMap.Homotopy.refl _⟩
      right_inv := ⟨(⟨upperContraction, fun z ↦ Subtype.ext (by
          change over _ (upHeight (0, _)) = _
          rw [upHeight_zero]
          exact over_height _), fun z ↦ Subtype.ext (by
          change over _ (upHeight (1, _)) = _
          rw [upHeight_one]
          exact UnreducedSuspension.mk_one_eq _ _)⟩ :
        ContinuousMap.Homotopy (ContinuousMap.id _) _).symm⟩ }
  exact PiVanishBelow.of_homotopyEquiv
    ⟨⟨PUnit.unit⟩, fun k _ x ↦ subsingleton_homotopyGroup_unit k x⟩ e

theorem mk_half_mem (y : Y) : UnreducedSuspension.mk Y (y, ⟨1 / 2, by norm_num, by norm_num⟩) ∈
    lower Y ∩ upper Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [height_mk] at h <;>
    have := congrArg Subtype.val h <;> norm_num at this

/-- The inclusion of `Y` at the height `1/2`. -/
def middle (Y : Type u) [TopologicalSpace Y] :
    C(Y, (lower Y ∩ upper Y : Set (UnreducedSuspension Y))) where
  toFun y := ⟨UnreducedSuspension.mk Y (y, ⟨1 / 2, by norm_num, by norm_num⟩), mk_half_mem y⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) mk_half_mem

/-- The intersection of the two cones is homotopy equivalent to `Y`. -/
def middleEquiv (Y : Type u) [TopologicalSpace Y] : ContinuousMap.HomotopyEquiv Y
    (lower Y ∩ upper Y : Set (UnreducedSuspension Y)) where
  toFun := middle Y
  invFun := ⟨fun z ↦ coord z.1, by
    have hq := (UnreducedSuspension.isQuotientMap_mk (X := Y)).restrictPreimage_isOpen
      (isOpen_lower.inter isOpen_upper)
    refine hq.continuous_iff.2 ?_
    refine (continuous_fst.comp continuous_subtype_val).congr fun p ↦ ?_
    have hp := p.2
    change UnreducedSuspension.mk Y (p.1.1, p.1.2) ∈ lower Y ∩ upper Y at hp
    have h1 : height (UnreducedSuspension.mk Y (p.1.1, p.1.2)) ≠ 1 := hp.1
    have h2 : height (UnreducedSuspension.mk Y (p.1.1, p.1.2)) ≠ 0 := hp.2
    rw [height_mk] at h1 h2
    exact (coord_mk h2 h1).symm⟩
  left_inv := by
    refine ⟨(ContinuousMap.Homotopy.refl _).cast ?_ rfl⟩
    ext y
    refine (coord_mk (fun h ↦ ?_) fun h ↦ ?_).symm <;>
      have := congrArg Subtype.val h <;> norm_num at this
  right_inv := ⟨(⟨middleDeformation, fun z ↦ Subtype.ext (by
      change over _ (midHeight (0, _)) = _
      rw [midHeight_zero]
      exact over_height _), fun z ↦ Subtype.ext (by
      change over _ (midHeight (1, _)) = _
      rw [midHeight_one]
      rfl)⟩ : ContinuousMap.Homotopy (ContinuousMap.id _) _).symm⟩

section Connected

variable {m : ℕ}

theorem piVanishBelow_middle (h : PiVanishBelow m Y) :
    PiVanishBelow m (lower Y ∩ upper Y : Set (UnreducedSuspension Y)) :=
  h.of_homotopyEquiv (middleEquiv Y)

/-- If a space `X` satisfies `π_k = 0` for `k ≤ m`, and a subset `A` satisfies `π_k = 0` for
`k < m`, then the inclusion of `A` is `m`-connected. -/
theorem isNConnected_of_piVanishBelow {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (hA : PiVanishBelow m A) (hX : PiVanishBelow (m + 1) X) (f : C(A, X)) : f.IsNConnected m := by
  refine isNConnected_of_comp (g := ContinuousMap.const X (PUnit.unit : PUnit.{1})) ?_
    (isNConnected_toUnit_iff.2 hX)
  exact isNConnected_toUnit_iff.2 hA

theorem isNConnected_lower (h : PiVanishBelow m Y) :
    (ContinuousMap.subtypeVal ((↑) ⁻¹' upper Y : Set (lower Y))).IsNConnected m := by
  obtain ⟨y₀⟩ := h.1
  refine isNConnected_of_piVanishBelow ?_ (piVanishBelow_lower y₀ _) _
  let e : (lower Y ∩ upper Y : Set (UnreducedSuspension Y)) ≃ₜ
      ((↑) ⁻¹' upper Y : Set (lower Y)) :=
    { toFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (piVanishBelow_middle h).of_homotopyEquiv e.toHomotopyEquiv

theorem isNConnected_upper (h : PiVanishBelow m Y) :
    (ContinuousMap.subtypeVal ((↑) ⁻¹' lower Y : Set (upper Y))).IsNConnected m := by
  obtain ⟨y₀⟩ := h.1
  refine isNConnected_of_piVanishBelow ?_ (piVanishBelow_upper y₀ _) _
  let e : (lower Y ∩ upper Y : Set (UnreducedSuspension Y)) ≃ₜ
      ((↑) ⁻¹' lower Y : Set (upper Y)) :=
    { toFun := fun z ↦ ⟨⟨z.1, z.2.2⟩, z.2.1⟩
      invFun := fun z ↦ ⟨z.1.1, z.2, z.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (piVanishBelow_middle h).of_homotopyEquiv e.toHomotopyEquiv

end Connected

/-! ### Paths between the poles -/

/-- The space of paths in the unreduced suspension from the pole of height `0` to the pole of
height `1`. -/
abbrev PolePaths (y₀ : Y) : Type u :=
  RelMaps ({0, 1} : Set I) fun t ↦ UnreducedSuspension.mk Y (y₀, t)

/-- The map which sends `y` to the path `t ↦ [y, t]`. -/
def meridian (y₀ : Y) : C(Y, PolePaths y₀) :=
  relMapsCurry (UnreducedSuspension.mk Y) (by
    rintro y t (rfl | rfl)
    exacts [UnreducedSuspension.mk_zero_eq _ _, UnreducedSuspension.mk_one_eq _ _])

@[simp]
theorem meridian_apply (y₀ y : Y) (t : I) :
    (meridian y₀ y).1 t = UnreducedSuspension.mk Y (y, t) := rfl

theorem polePaths_mem (y₀ : Y) (w : PolePaths y₀) : w.1 0 ∈ lower Y ∧ w.1 1 ∈ upper Y := by
  rw [w.2 (.inl rfl), w.2 (.inr rfl)]
  simp [lower, upper]

/-- The inclusion of the paths between the poles into the paths between the two open cones. -/
def polePathsIncl (y₀ : Y) : C(PolePaths y₀, PathsFromTo (lower Y) (upper Y)) where
  toFun w := ⟨w.1, polePaths_mem y₀ w⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val (polePaths_mem y₀)

/-- Extending a path by the contractions of the two cones. -/
def extendPath : C(I × (I × PathsFromTo (lower Y) (upper Y)), UnreducedSuspension Y) where
  toFun p :=
    if -(p.2.1 : ℝ) + (1 + 2 * p.2.1) * p.1 ≤ 0 then
      (lowerContraction (projIcc 0 1 zero_le_one (p.2.1 - (1 + 2 * p.2.1) * p.1 : ℝ),
        ⟨p.2.2.1 0, p.2.2.2.1⟩)).1
    else if -(p.2.1 : ℝ) + (1 + 2 * p.2.1) * p.1 ≤ 1 then
      p.2.2.1 (projIcc 0 1 zero_le_one (-(p.2.1 : ℝ) + (1 + 2 * p.2.1) * p.1))
    else (upperContraction (projIcc 0 1 zero_le_one (-(p.2.1 : ℝ) + (1 + 2 * p.2.1) * p.1 - 1),
        ⟨p.2.2.1 1, p.2.2.2.2⟩)).1
  continuous_toFun := by
    have hv : Continuous fun p : I × (I × PathsFromTo (lower Y) (upper Y)) ↦ p.2.2.1 := by fun_prop
    have hev : ∀ t : I, Continuous fun p : I × (I × PathsFromTo (lower Y) (upper Y)) ↦
        p.2.2.1 t := fun t ↦ hv.eval continuous_const
    refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_)
      (by fun_prop) continuous_const ?_
    · refine continuous_subtype_val.comp (lowerContraction.continuous.comp
        ((continuous_projIcc.comp (by fun_prop)).prodMk ((hev 0).subtype_mk _)))
    · exact hv.eval (continuous_projIcc.comp (by fun_prop))
    · refine continuous_subtype_val.comp (upperContraction.continuous.comp
        ((continuous_projIcc.comp (by fun_prop)).prodMk ((hev 1).subtype_mk _)))
    · intro p hp
      rw [hp, sub_self, projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩,
        projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]
      change _ = over _ (upHeight (0, _))
      rw [upHeight_zero, over_height]
      rfl
    · intro p hp
      have h2 : (p.2.1 : ℝ) - (1 + 2 * p.2.1) * p.1 = 0 := by linarith
      rw [hp, h2, projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]
      change over _ (downHeight (0, _)) = _
      rw [downHeight_zero, over_height, ite_eq_left zero_le_one]
      rfl

theorem extendPath_time_zero (w : PathsFromTo (lower Y) (upper Y)) (t : I) :
    extendPath (t, (0, w)) = w.1 t := by
  have h : -((0 : I) : ℝ) + (1 + 2 * ((0 : I) : ℝ)) * t = t := by simp
  change (if -((0 : I) : ℝ) + (1 + 2 * ((0 : I) : ℝ)) * t ≤ 0 then _ else
    if -((0 : I) : ℝ) + (1 + 2 * ((0 : I) : ℝ)) * t ≤ 1 then _ else _) = _
  simp only [h]
  rw [ite_eq_left t.2.2, projIcc_val]
  split_ifs with h0
  · have ht : t = 0 := Subtype.ext (le_antisymm h0 t.2.1)
    subst ht
    have h2 : projIcc (0 : ℝ) 1 zero_le_one
        (((0 : I) : ℝ) - (1 + 2 * ((0 : I) : ℝ)) * ((0 : I) : ℝ)) = 0 := by
      refine Subtype.ext ?_
      simp
    change (lowerContraction (projIcc (0 : ℝ) 1 zero_le_one
        (((0 : I) : ℝ) - (1 + 2 * ((0 : I) : ℝ)) * ((0 : I) : ℝ)), _)).1 = _
    rw [h2]
    change over _ (downHeight (0, _)) = _
    rw [downHeight_zero, over_height]
  · rfl

theorem extendPath_at_zero (w : PathsFromTo (lower Y) (upper Y)) (s : I) :
    extendPath (0, (s, w)) = (lowerContraction (s, ⟨w.1 0, w.2.1⟩)).1 := by
  have h : -(s : ℝ) + (1 + 2 * (s : ℝ)) * ((0 : I) : ℝ) = -s := by simp
  have h' : (s : ℝ) - (1 + 2 * (s : ℝ)) * ((0 : I) : ℝ) = s := by simp
  refine (ite_eq_left ?_).trans ?_
  · change -(s : ℝ) + (1 + 2 * (s : ℝ)) * ((0 : I) : ℝ) ≤ 0
    rw [h]
    linarith [s.2.1]
  · change (lowerContraction (projIcc (0 : ℝ) 1 zero_le_one
      ((s : ℝ) - (1 + 2 * (s : ℝ)) * ((0 : I) : ℝ)), _)).1 = _
    rw [h', projIcc_val]

theorem extendPath_at_one (w : PathsFromTo (lower Y) (upper Y)) (s : I) :
    extendPath (1, (s, w)) = (upperContraction (s, ⟨w.1 1, w.2.2⟩)).1 := by
  have h : -(s : ℝ) + (1 + 2 * (s : ℝ)) * ((1 : I) : ℝ) = 1 + s := by
    simp only [Icc.coe_one]
    ring
  have hs := s.2.1
  refine (ite_eq_right ?_).trans ?_
  · change ¬ (-(s : ℝ) + (1 + 2 * (s : ℝ)) * ((1 : I) : ℝ) ≤ 0)
    rw [h]
    linarith
  · by_cases h0 : s = 0
    · subst h0
      refine (ite_eq_left ?_).trans ?_
      · change (-((0 : I) : ℝ) + (1 + 2 * ((0 : I) : ℝ)) * ((1 : I) : ℝ) ≤ 1)
        rw [h]
        simp
      · change w.1 (projIcc (0 : ℝ) 1 zero_le_one
          (-((0 : I) : ℝ) + (1 + 2 * ((0 : I) : ℝ)) * ((1 : I) : ℝ))) = over _ (upHeight (0, _))
        rw [h, upHeight_zero, over_height]
        congr 1
        exact Subtype.ext (by simp)
    · have h1 : (0 : ℝ) < s := unitInterval.pos_iff_ne_zero.2 h0
      refine (ite_eq_right ?_).trans ?_
      · change ¬ (-(s : ℝ) + (1 + 2 * (s : ℝ)) * ((1 : I) : ℝ) ≤ 1)
        rw [h]
        linarith
      · change (upperContraction (projIcc (0 : ℝ) 1 zero_le_one
          (-(s : ℝ) + (1 + 2 * (s : ℝ)) * ((1 : I) : ℝ) - 1), _)).1 = _
        rw [h, add_sub_cancel_left, projIcc_val]

/-- The space of paths between the poles is homotopy equivalent to the space of paths between the
two open cones. -/
def polePathsEquiv (y₀ : Y) :
    ContinuousMap.HomotopyEquiv (PolePaths y₀) (PathsFromTo (lower Y) (upper Y)) :=
  let φ : C(I × (I × PathsFromTo (lower Y) (upper Y)), UnreducedSuspension Y) := extendPath
  have hswap : Continuous fun p : PathsFromTo (lower Y) (upper Y) × I ↦
      (p.2, ((1 : I), p.1)) := by fun_prop
  let r : C(PathsFromTo (lower Y) (upper Y), PolePaths y₀) :=
    relMapsCurry (φ.comp ⟨_, hswap⟩) (by
      rintro w t (rfl | rfl)
      · refine (extendPath_at_zero w 1).trans ?_
        change over _ (downHeight (1, _)) = _
        rw [downHeight_one]
        exact UnreducedSuspension.mk_zero_eq _ _
      · refine (extendPath_at_one w 1).trans ?_
        change over _ (upHeight (1, _)) = _
        rw [upHeight_one]
        exact UnreducedSuspension.mk_one_eq _ _)
  let K : C(I × PathsFromTo (lower Y) (upper Y), PathsFromTo (lower Y) (upper Y)) :=
    pathsCurry φ (fun p ↦ by
      rw [extendPath_at_zero]
      exact Subtype.coe_prop _) (fun p ↦ by
      rw [extendPath_at_one]
      exact Subtype.coe_prop _)
  have hswap' : Continuous fun p : (I × PolePaths y₀) × I ↦
      (p.2, (p.1.1, polePathsIncl y₀ p.1.2)) := by fun_prop
  let K' : C(I × PolePaths y₀, PolePaths y₀) := relMapsCurry (φ.comp ⟨_, hswap'⟩) (by
      rintro ⟨s, w⟩ t (rfl | rfl)
      · refine (extendPath_at_zero _ s).trans ?_
        have h : (polePathsIncl y₀ w).1 0 = UnreducedSuspension.mk Y (y₀, 0) := w.2 (.inl rfl)
        have h' : ∀ z, z = UnreducedSuspension.mk Y (y₀, 0) →
            over z (downHeight (s, height z)) = UnreducedSuspension.mk Y (y₀, 0) := fun z hz ↦ by
          rw [hz, height_mk, show downHeight (s, 0) = 0 from mul_zero _]
          exact UnreducedSuspension.mk_zero_eq _ _
        exact h' _ h
      · refine (extendPath_at_one _ s).trans ?_
        have h : (polePathsIncl y₀ w).1 1 = UnreducedSuspension.mk Y (y₀, 1) := w.2 (.inr rfl)
        have h' : ∀ z, z = UnreducedSuspension.mk Y (y₀, 1) →
            over z (upHeight (s, height z)) = UnreducedSuspension.mk Y (y₀, 1) := fun z hz ↦ by
          rw [hz, height_mk, show upHeight (s, 1) = 1 by
            change σ (σ s * σ 1) = 1
            rw [unitInterval.symm_one, mul_zero, unitInterval.symm_zero]]
          exact UnreducedSuspension.mk_one_eq _ _
        exact h' _ h)
  { toFun := polePathsIncl y₀
    invFun := r
    left_inv := ⟨(⟨K', fun w ↦ Subtype.ext (ContinuousMap.ext fun t ↦
        extendPath_time_zero (polePathsIncl y₀ w) t), fun _ ↦ rfl⟩ :
      ContinuousMap.Homotopy (ContinuousMap.id _) (r.comp (polePathsIncl y₀))).symm⟩
    right_inv := ⟨(⟨K, fun w ↦ Subtype.ext (ContinuousMap.ext fun t ↦
        extendPath_time_zero w t), fun _ ↦ rfl⟩ :
      ContinuousMap.Homotopy (ContinuousMap.id _) ((polePathsIncl y₀).comp r)).symm⟩ }

/-- **The suspension theorem for the unreduced suspension.** If `π_k(Y) = 0` for `k < m`, then the
map from `Y` to the space of paths between the poles of the unreduced suspension is `n`-connected
for `n < 2m`. -/
theorem isNConnected_meridian {m : ℕ} (hY : PiVanishBelow m Y) (y₀ : Y) {n : ℕ} (hn : n < 2 * m) :
    (meridian y₀).IsNConnected n := by
  have hex := isNConnected_constPath isOpen_lower isOpen_upper lower_union_upper
    (isNConnected_lower hY) (isNConnected_upper hY) (n := n) (by omega)
  have h1 : ((constPath (lower Y) (upper Y)).comp (middle Y)).IsNConnected n :=
    hex.comp ((middleEquiv Y).isWeakHomotopyEquivalence.isNConnected n)
  refine isNConnected_of_comp (g := polePathsIncl y₀) ?_
    ((polePathsEquiv y₀).isWeakHomotopyEquivalence.isNConnected _)
  refine h1.of_homotopic ⟨ContinuousMap.Homotopy.symm ?_⟩
  have hc : Continuous fun p : I × (I × Y) ↦
      UnreducedSuspension.mk Y (p.2.2, midHeight (p.2.1, p.1)) := by fun_prop
  refine ⟨pathsCurry ⟨_, hc⟩ (fun p ↦ ?_) (fun p ↦ ?_), fun y ↦ ?_, fun y ↦ ?_⟩
  · change height (UnreducedSuspension.mk Y (p.2, midHeight (p.1, 0))) ≠ 1
    rw [height_mk]
    exact midHeight_zero_ne _
  · change height (UnreducedSuspension.mk Y (p.2, midHeight (p.1, 1))) ≠ 0
    rw [height_mk]
    exact midHeight_one_ne _
  · refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
    change UnreducedSuspension.mk Y (y, midHeight (0, t)) = UnreducedSuspension.mk Y (y, t)
    rw [midHeight_zero]
  · refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
    change UnreducedSuspension.mk Y (y, midHeight (1, t)) = UnreducedSuspension.mk Y (y, _)
    rw [midHeight_one]

end USusp

end TopComb
