module

public import TopComb.EquivariantHomotopy.LocalizationLie.InfiniteRepresentation
public import TopComb.EquivariantHomotopy.LocalizationLie.SphereLimit

/-!
# The infinite dimensional sphere as a classifying space, for compact Lie groups

Let `G` be a compact Lie group, `S` a class of continuous complex representations which is closed
under direct sums, and `V_∞ = ⋃ V_i` the union of a cofinal sequence of representations of the class
`S`, with the colimit topology. Then the unit sphere `SV_∞` is a classifying space for the family
`𝔉_S` of the isotropy groups on the unit spheres of the representations of `S`
(`TopComb.CofinalSequence.isFamilyClassifying_orbitSphere`), and the pair `(DV_∞, SV_∞)` is a pair
of classifying spaces for the families `𝔉_∞` of all subgroups and `𝔉_S`
(`TopComb.CofinalSequence.isFamilyPair_orbitUnionPair`). See T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, III.(3.11), p. 195, and I.(6.18), Exercise 7.

The space `SV_∞` is `𝔉_S`-numerable by means of the projections `V_∞ → V_i`, since the spaces
`V_i ∖ {0}` are metrizable and have tubes. If `H ∈ 𝔉_S`, then there is an `H`-fixed vector `e ≠ 0`
in some `V_i`. The segments from `x` to `T x` and from `T x` to `e`, where `T` is a shift map
(`TopComb.CofinalSequence.exists_shift_of_cancel`), give an `H`-contraction of `SV_∞`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

namespace CofinalSequence

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
  {S : AddSubmonoid (ComplexRepClass G)} (c : CofinalSequence S) [∀ i, ContinuousSMul G (c.V i)]

/-! ### The unit sphere -/

/-- The unit sphere `SV_∞`. -/
def orbitSphere : SubMulAction G c.Union where
  carrier := {x | c.orbitNorm x = 1}
  smul_mem' g x hx := (c.orbitNorm_smul g x).trans hx

variable {c} in
/-- The unit sphere consists of the vectors of norm `1`. -/
theorem mem_orbitSphere_iff {x : c.Union} : x ∈ c.orbitSphere ↔ c.orbitNorm x = 1 := .rfl

variable {c} in
/-- The points of the unit sphere are not zero. -/
theorem ne_zero_of_mem_orbitSphere {x : c.Union} (hx : x ∈ c.orbitSphere) : x ≠ 0 := fun h ↦ by
  have h1 : c.orbitNorm x = 1 := hx
  rw [h, orbitNorm_zero] at h1
  exact zero_ne_one h1

variable {c} in
/-- The point `x / |x|` of the unit sphere. -/
def orbitNormalize (x : c.Union) (hx : x ≠ 0) : c.orbitSphere :=
  ⟨(c.orbitNorm x)⁻¹ • x, by
    rw [mem_orbitSphere_iff, orbitNorm_real_smul, abs_of_pos (inv_pos.2 (c.orbitNorm_pos hx)),
      inv_mul_cancel₀ (c.orbitNorm_pos hx).ne']⟩

variable {c} in
/-- The point `x / |x|` depends only on `x`. -/
theorem orbitNormalize_congr {x y : c.Union} (h : x = y) (hx : x ≠ 0) (hy : y ≠ 0) :
    orbitNormalize x hx = orbitNormalize y hy := by
  subst h
  rfl

variable {c} in
/-- The map `x ↦ x / |x|` is equivariant. -/
theorem orbitNormalize_smul (g : G) {x y : c.Union} (h : y = g • x) (hy : y ≠ 0) (hx : x ≠ 0) :
    orbitNormalize y hy = g • orbitNormalize x hx := by
  subst h
  refine Subtype.ext ?_
  change (c.orbitNorm (g • x))⁻¹ • g • x = g • (c.orbitNorm x)⁻¹ • x
  rw [orbitNorm_smul]
  refine ext fun k ↦ ?_
  rw [coord_real_smul, coord_smul, coord_smul, coord_real_smul]
  exact (smul_comm g _ _).symm

variable {c} in
/-- The map `x ↦ x / |x|` is the identity on the unit sphere. -/
theorem orbitNormalize_coe (x : c.orbitSphere) (hx : (x : c.Union) ≠ 0) : orbitNormalize
    (x : c.Union) hx = x := by
  refine Subtype.ext ?_
  change (c.orbitNorm x)⁻¹ • (x : c.Union) = x
  rw [mem_orbitSphere_iff.1 x.2, inv_one, one_smul]

/-- The map `x ↦ x / |x|` is continuous. -/
theorem continuous_orbitNormalize {Z : Type*} [TopologicalSpace Z] {f : Z → c.Union}
    (hf : Continuous f) (h : ∀ z, f z ≠ 0) : Continuous fun z ↦ orbitNormalize (f z) (h z) :=
  (c.continuous_real_smul.comp (((c.continuous_orbitNorm.comp hf).inv₀ fun z ↦
    (c.orbitNorm_pos (h z)).ne').prodMk hf)).subtype_mk _

/-- **The infinite dimensional sphere is `H`-contractible for each group `H` of the family `𝔉_S`.**
-/
theorem subgroupContractible_orbitSphere {H : Subgroup G} (hH : H ∈ eulerFamily S) :
    SubgroupContractible H c.orbitSphere := by
  obtain ⟨U, hU, v, hv, rfl⟩ := hH
  -- a fixed vector in some `V_i`
  obtain ⟨i, R, hR⟩ := c.cofinal U hU
  obtain ⟨e, he⟩ := hR.symm
  let w : U.prod R := ((v, 0) : U × R)
  have hw : ∀ a ∈ MulAction.stabilizer G v, a • w = w := fun a ha ↦ Prod.ext ha (smul_zero a)
  let y : c.Union := c.incl i (e w)
  have hy : y ≠ 0 := fun h ↦ hv <| by
    have h1 : w = 0 := e.injective ((c.incl_injective i (h.trans (map_zero _).symm)).trans
      (map_zero e).symm)
    exact congrArg Prod.fst h1
  have hyG : ∀ a ∈ MulAction.stabilizer G v, a • y = y := fun a ha ↦ by
    change a • c.incl i (e w) = _
    rw [← incl_smul, ← he, hw a ha]
  obtain ⟨T, hTG, hT0, hT1, hT2⟩ := c.exists_shift_of_cancel i
  -- the segments do not contain the origin
  have h1 : ∀ p : I × c.orbitSphere, (1 - (p.1 : ℝ)) • (p.2 : c.Union) + (p.1 : ℝ) • T p.2 +
      (0 : ℝ) • (0 : c.Union) ≠ 0 := fun ⟨t, x⟩ h0 ↦ by
    change (1 - (t : ℝ)) • (x : c.Union) + (t : ℝ) • T x + (0 : ℝ) • (0 : c.Union) = 0 at h0
    have hx := ne_zero_of_mem_orbitSphere x.2
    rw [smul_zero, add_zero] at h0
    obtain ⟨k, hk, hk'⟩ := hT2 x hx
    have h2 := congrArg (c.coord k) h0
    rw [map_add, coord_real_smul, coord_real_smul, hk', smul_zero, add_zero, map_zero] at h2
    rcases smul_eq_zero.1 h2 with h3 | h3
    · rw [h3, zero_smul, zero_add, show (t : ℝ) = 1 by linarith, one_smul] at h0
      exact hT1 x hx h0
    · exact hk h3
  have h2 : ∀ p : I × c.orbitSphere, (1 - (p.1 : ℝ)) • T p.2 + (0 : ℝ) • (p.2 : c.Union) +
      (p.1 : ℝ) • y ≠ 0 := fun ⟨t, x⟩ h0 ↦ by
    change (1 - (t : ℝ)) • T x + (0 : ℝ) • (x : c.Union) + (t : ℝ) • y = 0 at h0
    have hx := ne_zero_of_mem_orbitSphere x.2
    rw [zero_smul, add_zero] at h0
    obtain ⟨k, hk⟩ : ∃ k, c.coord k (T x) ≠ 0 := by
      by_contra h3
      exact hT1 x hx (ext fun k ↦ (not_not.1 (not_exists.1 h3 k)).trans (map_zero _).symm)
    have hki : i < k := not_le.1 fun h3 ↦ hk (hT0 x k h3)
    have h3 := congrArg (c.coord k) h0
    rw [map_add, coord_real_smul, coord_real_smul, c.coord_incl i hki, smul_zero, add_zero,
      map_zero] at h3
    rcases smul_eq_zero.1 h3 with h4 | h4
    · rw [h4, zero_smul, zero_add, show (t : ℝ) = 1 by linarith, one_smul] at h0
      exact hy h0
    · exact hk h4
  have hr : ∀ (a : G) (r s q : ℝ) (x x' x'' : c.Union), a • (r • x + s • x' + q • x'') =
      r • a • x + s • a • x' + q • a • x'' := fun a r s q x x' x'' ↦ by
    refine ext fun k ↦ ?_
    simp only [coord_smul, map_add, coord_real_smul, smul_add, smul_comm a]
  have hsub : Continuous fun p : I × c.orbitSphere ↦ ((p.1, (p.2 : c.Union)) : I × c.Union) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  refine .trans (m := fun x ↦ orbitNormalize (T x) (hT1 x (ne_zero_of_mem_orbitSphere x.2)))
    (y₀ := orbitNormalize y hy)
    ⟨fun p ↦ orbitNormalize _ (h1 p), c.continuous_orbitNormalize ((c.continuous_combination
      (continuous_const.sub continuous_subtype_val) continuous_subtype_val continuous_const .id T
        0).comp hsub) h1⟩
    ⟨fun p ↦ orbitNormalize _ (h2 p), c.continuous_orbitNormalize ((c.continuous_combination
      (continuous_const.sub continuous_subtype_val) continuous_const continuous_subtype_val T .id
        y).comp hsub) h2⟩
    (fun t a ha x ↦ ?_) (fun t a ha x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_
  · refine orbitNormalize_smul a ?_ (h1 (t, a • x)) (h1 (t, x))
    rw [hr, smul_zero a, ← hTG]
    rfl
  · refine orbitNormalize_smul a ?_ (h2 (t, a • x)) (h2 (t, x))
    rw [hr, ← hTG, hyG a ha]
    rfl
  · refine (orbitNormalize_congr ?_ (h1 (0, x)) (ne_zero_of_mem_orbitSphere x.2)).trans
      (orbitNormalize_coe x _)
    change (1 - ((0 : I) : ℝ)) • (x : c.Union) + ((0 : I) : ℝ) • T x + (0 : ℝ) • (0 : c.Union) = x
    rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, smul_zero, add_zero, add_zero]
  · refine orbitNormalize_congr ?_ (h1 (1, x)) (hT1 x (ne_zero_of_mem_orbitSphere x.2))
    change (1 - ((1 : I) : ℝ)) • (x : c.Union) + ((1 : I) : ℝ) • T x + (0 : ℝ) • (0 : c.Union) = T x
    rw [Icc.coe_one, sub_self, one_smul, zero_smul, smul_zero, add_zero, zero_add]
  · refine orbitNormalize_congr ?_ (h2 (0, x)) (hT1 x (ne_zero_of_mem_orbitSphere x.2))
    change (1 - ((0 : I) : ℝ)) • T x + (0 : ℝ) • (x : c.Union) + ((0 : I) : ℝ) • y = T x
    rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, zero_smul, add_zero, add_zero]
  · refine orbitNormalize_congr ?_ (h2 (1, x)) hy
    change (1 - ((1 : I) : ℝ)) • T x + (0 : ℝ) • (x : c.Union) + ((1 : I) : ℝ) • y = y
    rw [Icc.coe_one, sub_self, one_smul, zero_smul, zero_smul, add_zero, zero_add]

/-- The infinite dimensional sphere is `𝔉_S`-numerable. -/
theorem isFamilyNumerable_orbitSphere [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsFamilyNumerable (eulerFamily S) c.orbitSphere := by
  have hc : ∀ i, Continuous fun x : c.orbitSphere ↦ c.proj i x := fun i ↦
    (c.continuous_linearMap (c.proj i)).comp continuous_subtype_val
  refine isFamilyNumerable_of_countable_cover
    (fun i ↦ ⟨fun x ↦ min 1 ((c.V i).orbitGauge (c.proj i x)),
      continuous_const.min ((c.V i).continuous_orbitGauge.comp (hc i))⟩)
    (fun i x ↦ le_min zero_le_one ((c.V i).orbitGauge_nonneg _)) (fun i x ↦ min_le_left _ _)
    (fun i g x ↦ ?_) (fun x ↦ ?_) fun i ↦ ?_
  · change min 1 ((c.V i).orbitGauge (c.proj i (g • (x : c.Union)))) = _
    rw [proj_smul, ComplexRep.orbitGauge_smul]
    rfl
  · obtain ⟨i, hi⟩ := c.exists_incl_eq x
    refine ⟨i, lt_min zero_lt_one (((c.V i).orbitGauge_nonneg _).lt_of_ne fun h ↦ ?_)⟩
    have h1 := (c.V i).eq_zero_of_orbitGauge h.symm
    have h2 := hi i le_rfl
    rw [h1, map_zero] at h2
    exact ne_zero_of_mem_orbitSphere x.2 h2.symm
  · refine ((c.V i).isFamilyNumerable_nonzero_of_isLieGroup hG (c.mem i)).comap
      ⟨⟨fun x ↦ ⟨c.proj i x.1.1, fun h ↦ ?_⟩, ((hc i).comp continuous_subtype_val).subtype_mk _⟩,
        fun g x ↦ Subtype.ext (c.proj_smul i g x.1.1)⟩
    have h1 : 0 < min 1 ((c.V i).orbitGauge (c.proj i x.1.1)) := x.2
    rw [h, ComplexRep.orbitGauge_zero, min_eq_right zero_le_one] at h1
    exact lt_irrefl _ h1

/-! ### The unit disk -/

/-- The unit disk `DV_∞`. -/
def orbitDisk : SubMulAction G c.Union where
  carrier := {x | c.orbitNorm x ≤ 1}
  smul_mem' g x hx := (c.orbitNorm_smul g x).trans_le hx

end CofinalSequence

section Pair

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {S : AddSubmonoid (ComplexRepClass G)} (c : CofinalSequence S) [∀ i, ContinuousSMul G (c.V i)]

namespace CofinalSequence

/-- **The pair `(DV_∞, SV_∞)`.** (The product with a point of the universe of `G` serves to adjust
the universe.) -/
def orbitUnionPair : GTopPair G where
  carrier := PUnit.{u + 1} × c.orbitDisk
  sub :=
    { carrier := {p | c.orbitNorm (p.2 : c.Union) = 1}
      smul_mem' := fun g p hp ↦ (c.orbitNorm_smul g (p.2 : c.Union)).trans hp }

/-- The point `x` of the pair `(DV_∞, SV_∞)`. -/
def orbitDiskPoint (x : c.Union) (hx : c.orbitNorm x ≤ 1) : c.orbitUnionPair.carrier :=
    (PUnit.unit, ⟨x, hx⟩)

/-- The vector of a point of the pair `(DV_∞, SV_∞)`. -/
def orbitVector (p : c.orbitUnionPair.carrier) : c.Union :=
    (show PUnit.{u + 1} × c.orbitDisk from p).2

/-- The vector of the point `x` is `x`. -/
theorem orbitVector_orbitDiskPoint (x : c.Union) (hx : c.orbitNorm x ≤ 1) : c.orbitVector
    (c.orbitDiskPoint x hx) = x := rfl

/-- The vectors of the points of the pair have norm at most `1`. -/
theorem orbitNorm_orbitVector_le (p : c.orbitUnionPair.carrier) : c.orbitNorm (c.orbitVector p) ≤
    1 :=
  (show PUnit.{u + 1} × c.orbitDisk from p).2.2

/-- The subspace of the pair consists of the vectors of norm `1`. -/
theorem mem_orbitUnionPair_sub {p : c.orbitUnionPair.carrier} :
    p ∈ c.orbitUnionPair.sub ↔ c.orbitNorm (c.orbitVector p) = 1 := .rfl

/-- The map to `V_∞` is equivariant. -/
theorem orbitVector_smul (g : G) (p : c.orbitUnionPair.carrier) : c.orbitVector (g • p) =
    g • c.orbitVector p := rfl

variable {c} in
/-- The map to `V_∞` is injective. -/
theorem orbitVector_injective {p q : c.orbitUnionPair.carrier} (h : c.orbitVector p = c.orbitVector
    q) : p = q :=
  Prod.ext rfl (Subtype.ext h)

/-- The map to `V_∞` is continuous. -/
theorem continuous_orbitVector : Continuous c.orbitVector := continuous_subtype_val.comp
    continuous_snd

/-- A continuous map to `V_∞` with values in the unit disk is a continuous map to the pair. -/
theorem continuous_orbitDiskPoint {Z : Type*} [TopologicalSpace Z] {f : Z → c.Union}
    (hf : Continuous f)
    (h : ∀ z, c.orbitNorm (f z) ≤ 1) : Continuous fun z ↦ c.orbitDiskPoint (f z) (h z) :=
  continuous_const.prodMk (hf.subtype_mk _)

/-- The unit disk of `V_∞` is `G`-contractible. -/
theorem isFamilyClassifying_orbitDisk : IsFamilyClassifying (univ : Set (Subgroup G))
    c.orbitUnionPair.carrier := by
  have h0 : c.orbitNorm 0 ≤ 1 := c.orbitNorm_zero.trans_le zero_le_one
  have hle : ∀ p : I × c.orbitUnionPair.carrier, c.orbitNorm ((p.1 : ℝ) • c.orbitVector p.2) ≤ 1 :=
    fun p ↦ by
    rw [orbitNorm_real_smul, abs_of_nonneg p.1.2.1]
    exact (mul_le_of_le_one_left (c.orbitNorm_nonneg _) p.1.2.2).trans
      (c.orbitNorm_orbitVector_le _)
  have hc : Continuous fun p : I × c.orbitUnionPair.carrier ↦ (p.1 : ℝ) • c.orbitVector p.2 :=
    c.continuous_real_smul.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (c.continuous_orbitVector.comp continuous_snd))
  refine isFamilyClassifying_of_contractible (mem_univ _) (c.orbitDiskPoint 0 h0)
    (fun g ↦ orbitVector_injective ((c.orbitVector_smul g _).trans (smul_zero g)))
    ⟨⟨⟨⟨fun p ↦ c.orbitDiskPoint ((p.1 : ℝ) • c.orbitVector p.2) (hle p),
      c.continuous_orbitDiskPoint hc hle⟩,
      fun p ↦ orbitVector_injective ?_, fun p ↦ orbitVector_injective ?_⟩, fun t g p ↦
        orbitVector_injective ?_⟩⟩
  · change ((0 : I) : ℝ) • c.orbitVector p = 0
    rw [Icc.coe_zero, zero_smul]
  · change ((1 : I) : ℝ) • c.orbitVector p = c.orbitVector p
    rw [Icc.coe_one, one_smul]
  · change (t : ℝ) • c.orbitVector (g • p) = g • (t : ℝ) • c.orbitVector p
    refine CofinalSequence.ext fun k ↦ ?_
    rw [coord_real_smul, coord_smul, coord_real_smul, orbitVector_smul, coord_smul]
    exact (smul_comm g _ _).symm

/-- **The infinite dimensional sphere `SV_∞` is a classifying space for the family `𝔉_S`** (T. tom
Dieck, *Transformation Groups*, III.(3.11), p. 195). -/
theorem isFamilyClassifying_orbitSphere
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsFamilyClassifying (eulerFamily S) c.orbitUnionPair.sub := by
  let f : EquivariantMap G c.orbitSphere c.orbitUnionPair.sub :=
    ⟨⟨fun x ↦ ⟨c.orbitDiskPoint x x.2.le, x.2⟩, (c.continuous_orbitDiskPoint continuous_subtype_val
      fun x : c.orbitSphere ↦ x.2.le).subtype_mk _⟩, fun _ _ ↦ rfl⟩
  let s : EquivariantMap G c.orbitUnionPair.sub c.orbitSphere :=
    ⟨⟨fun p ↦ ⟨c.orbitVector p, p.2⟩,
      (c.continuous_orbitVector.comp continuous_subtype_val).subtype_mk _⟩,
      fun _ _ ↦ rfl⟩
  exact (isFamilyClassifying_iff_contractible ((c.isFamilyNumerable_orbitSphere hG).comap s)).2
    fun K hK ↦
    (c.subgroupContractible_orbitSphere hK).of_retract f s fun _ ↦ rfl

/-- The inclusion `SV_∞ ⊂ DV_∞` is a closed `G`-cofibration. -/
theorem isGCofibration_orbitUnionPair :
    IsGCofibration G (c.orbitUnionPair.sub : Set c.orbitUnionPair.carrier) := by
  -- the homotopy `x ↦ x / max(|x|, 1 / (1 + t))`
  let l : I × c.orbitUnionPair.carrier → ℝ := fun p ↦ max (c.orbitNorm (c.orbitVector p.2))
    (1 + (p.1 : ℝ))⁻¹
  have hp : ∀ t : I, 0 < 1 + (t : ℝ) := fun t ↦ by linarith [t.2.1]
  have hl0 : ∀ p, 0 < l p := fun p ↦ lt_max_of_lt_right (inv_pos.2 (hp p.1))
  have hlc : Continuous l :=
    (c.continuous_orbitNorm.comp (c.continuous_orbitVector.comp continuous_snd)).max
    ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).inv₀ fun p ↦ (hp p.1).ne')
  have hle : ∀ p, c.orbitNorm ((l p)⁻¹ • c.orbitVector p.2) ≤ 1 := fun p ↦ by
    rw [orbitNorm_real_smul, abs_of_pos (inv_pos.2 (hl0 p)), inv_mul_le_one₀ (hl0 p)]
    exact le_max_left _ _
  have hc : Continuous fun p ↦ (l p)⁻¹ • c.orbitVector p.2 :=
    c.continuous_real_smul.comp ((hlc.inv₀ fun p ↦ (hl0 p).ne').prodMk
      (c.continuous_orbitVector.comp continuous_snd))
  refine isGCofibration_of_deformation
    ⟨fun p ↦ 2 * (1 - c.orbitNorm (c.orbitVector p)), continuous_const.mul (continuous_const.sub
      (c.continuous_orbitNorm.comp c.continuous_orbitVector))⟩
    ⟨fun p ↦ c.orbitDiskPoint _ (hle p), c.continuous_orbitDiskPoint hc hle⟩ (fun g p ↦ ?_)
      (fun p ↦ ?_)
    (fun p ↦ ?_) (fun t g p ↦ orbitVector_injective ?_) (fun p ↦ orbitVector_injective ?_)
    (fun t p hp ↦ orbitVector_injective ?_) fun p hp ↦ ?_
  · change 2 * (1 - c.orbitNorm (c.orbitVector (g • p))) = _
    rw [orbitVector_smul, orbitNorm_smul]
    rfl
  · exact mul_nonneg zero_le_two (sub_nonneg.2 (c.orbitNorm_orbitVector_le p))
  · refine (c.mem_orbitUnionPair_sub).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · change 2 * (1 - c.orbitNorm (c.orbitVector p)) = 0
      rw [h, sub_self, mul_zero]
    · have h : 2 * (1 - c.orbitNorm (c.orbitVector p)) = 0 := h
      linarith
  · change (max (c.orbitNorm (c.orbitVector (g • p))) (1 + (t : ℝ))⁻¹)⁻¹ • c.orbitVector (g • p) =
      g • (max (c.orbitNorm (c.orbitVector p)) (1 + (t : ℝ))⁻¹)⁻¹ • c.orbitVector p
    rw [orbitVector_smul, orbitNorm_smul]
    refine CofinalSequence.ext fun k ↦ ?_
    rw [coord_real_smul, coord_smul, coord_smul, coord_real_smul]
    exact (smul_comm g _ _).symm
  · change (max (c.orbitNorm (c.orbitVector p)) (1 + ((0 : I) : ℝ))⁻¹)⁻¹ • c.orbitVector p =
      c.orbitVector p
    rw [Icc.coe_zero, add_zero, inv_one, max_eq_right (c.orbitNorm_orbitVector_le p), inv_one,
      one_smul]
  · have h1 : c.orbitNorm (c.orbitVector p) = 1 := hp
    change (max (c.orbitNorm (c.orbitVector p)) (1 + (t : ℝ))⁻¹)⁻¹ • c.orbitVector p = c.orbitVector
      p
    rw [h1, max_eq_left (inv_le_one_of_one_le₀ (by linarith [t.2.1])), inv_one, one_smul]
  · have h1 : 2 * (1 - c.orbitNorm (c.orbitVector p)) < 1 := hp
    have h2 : 0 < c.orbitNorm (c.orbitVector p) := by linarith
    change c.orbitNorm ((max (c.orbitNorm (c.orbitVector p)) (1 + ((1 : I) : ℝ))⁻¹)⁻¹ •
      c.orbitVector p) = 1
    rw [Icc.coe_one, max_eq_left (by norm_num; linarith), orbitNorm_real_smul,
      abs_of_pos (inv_pos.2 h2), inv_mul_cancel₀ h2.ne']

/-- **`(DV_∞, SV_∞)` is a pair of classifying spaces for the families `𝔉_∞` and `𝔉_S`.** -/
theorem isFamilyPair_orbitUnionPair
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) : IsFamilyPair univ (eulerFamily S)
      c.orbitUnionPair :=
  .of_isGCofibration c.isFamilyClassifying_orbitDisk (c.isFamilyClassifying_orbitSphere hG)
    c.isGCofibration_orbitUnionPair

/-! ### The inclusions `(DV_i, SV_i) → (DV_∞, SV_∞)` -/

/-- The positive number by which the vector `v` of `V_i` is divided. It is `|v|` for `‖v‖ ≥ 1`,
where `‖v‖` is the invariant norm of `V_i` and `|v|` is the norm of `V_∞`. -/
def orbitInclScale (i : ℕ) (v : c.V i) : ℝ := max (c.orbitNorm (c.incl i v))
    (1 - (c.V i).orbitGauge v)

omit [IsTopologicalGroup G] in
/-- The number by which `v` is divided is positive. -/
theorem orbitInclScale_pos (i : ℕ) (v : c.V i) : 0 < c.orbitInclScale i v := by
  by_cases h : v = 0
  · refine lt_max_of_lt_right ?_
    rw [h, ComplexRep.orbitGauge_zero, sub_zero]
    exact zero_lt_one
  · exact lt_max_of_lt_left (c.orbitNorm_pos fun h1 ↦
      h (c.incl_injective i (h1.trans (map_zero _).symm)))

omit [IsTopologicalGroup G] in
/-- The multiple of `v` has norm at most `1`. -/
theorem orbitNorm_orbitInclScale_le (i : ℕ) (v : c.V i) :
    c.orbitNorm ((c.orbitInclScale i v)⁻¹ • c.incl i v) ≤ 1 := by
  rw [orbitNorm_real_smul, abs_of_pos (inv_pos.2 (c.orbitInclScale_pos i v)),
    inv_mul_le_one₀ (c.orbitInclScale_pos i v)]
  exact le_max_left _ _

omit [IsTopologicalGroup G] in
/-- The number by which `v` is divided is a continuous function of `v`. -/
theorem continuous_orbitInclScale (i : ℕ) : Continuous (c.orbitInclScale i) :=
  (c.continuous_orbitNorm.comp (c.continuous_incl i)).max
    (continuous_const.sub (c.V i).continuous_orbitGauge)

/-- **The inclusion `(V_i, {‖v‖ ≥ 1}) → (DV_∞, SV_∞)`**: the vector `v` is mapped to a positive
multiple of `v`, which has norm `1` for `‖v‖ ≥ 1`. -/
def orbitInclPair (i : ℕ) : gaugeDiskPair (c.V i) ⟶ c.orbitUnionPair where
  toMap := ⟨⟨fun p ↦ c.orbitDiskPoint _ (c.orbitNorm_orbitInclScale_le i
    (gaugePairEquiv (c.V i) p).2),
    (c.continuous_orbitDiskPoint (c.continuous_real_smul.comp
      (((c.continuous_orbitInclScale i).inv₀ fun v ↦ (c.orbitInclScale_pos i v).ne').prodMk
        (c.continuous_incl i))) (c.orbitNorm_orbitInclScale_le i)).comp (continuous_gaugePair_snd
          (c.V i))⟩,
    fun g p ↦ orbitVector_injective (by
      change (c.orbitInclScale i (g • (gaugePairEquiv (c.V i) p).2))⁻¹ •
        c.incl i (g • (gaugePairEquiv (c.V i) p).2) =
          g • (c.orbitInclScale i (gaugePairEquiv (c.V i) p).2)⁻¹ • c.incl i
            (gaugePairEquiv (c.V i) p).2
      rw [orbitInclScale, incl_smul, orbitNorm_smul, ComplexRep.orbitGauge_smul]
      refine CofinalSequence.ext fun k ↦ ?_
      rw [coord_real_smul, coord_smul, coord_smul, coord_real_smul]
      exact (smul_comm g _ _).symm)⟩
  mapsTo p hp := hp.elim (fun h ↦ h.elim) fun h ↦ by
    let v : c.V i := (gaugePairEquiv (c.V i) p).2
    have h : 1 ≤ (c.V i).orbitGauge v := h
    change c.orbitNorm ((c.orbitInclScale i v)⁻¹ • c.incl i v) = 1
    have h1 : c.orbitInclScale i v = c.orbitNorm (c.incl i v) :=
      max_eq_left ((sub_nonpos.2 h).trans (c.orbitNorm_nonneg _))
    rw [orbitNorm_real_smul, abs_of_pos (inv_pos.2 (c.orbitInclScale_pos i v)), h1]
    exact inv_mul_cancel₀ (h1 ▸ c.orbitInclScale_pos i v).ne'

/-- The value of the inclusion at the point `v`. -/
theorem orbitVector_orbitInclPair (i : ℕ) (v : c.V i) :
    c.orbitVector ((c.orbitInclPair i).toMap (gaugeDiskPair.mk v)) = (c.orbitInclScale i v)⁻¹ •
      c.incl i v := rfl

end CofinalSequence

/-! ### The localization in terms of `(DV_∞, SV_∞)` -/

namespace StableHomologyTheoryOver

variable {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*}
  [AddCommGroup A] [DecidableEq A]
  {T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A} (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hSA : S ≤ 𝒜.toAddSubmonoid) (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid)
  (hC : IsFamilyStable C) (hT : T.IsAdditive)
  (X : C.FullSubcategory) (a : A)

/-- The origin of `DV_∞` as a fixed point. -/
theorem _root_.TopComb.CofinalSequence.smul_orbitDiskPoint_zero (g : G) :
    g • c.orbitDiskPoint 0 (c.orbitNorm_zero.trans_le zero_le_one) =
      c.orbitDiskPoint 0 (c.orbitNorm_zero.trans_le zero_le_one) :=
  CofinalSequence.orbitVector_injective ((c.orbitVector_smul g _).trans (smul_zero g))

/-- **The passage to `V_∞`** (T. tom Dieck, *Transformation Groups*, p. 195): the direct limit of
the groups `h_a((DV_i, SV_i) × X)` and the maps induced by the inclusions `V_i ⊂ V_{i+1}` is
isomorphic to `h_a((DV_∞, SV_∞) × X)`. -/
def orbitSphereUnionEquiv :
    AddCommGroup.DirectLimit (fun i ↦ (T.h a).obj (hC.suspension.obj (c.V i) X))
      (T.sphereTransition hC.suspension c X a) ≃+
        (T.h a).obj (hC.smashObj c.orbitUnionPair c.isGCofibration_orbitUnionPair X) :=
  sphereFamilyEquiv hG hSA hSc hC c.isGCofibration_orbitUnionPair (c.isFamilyPair_orbitUnionPair hG)
    hT _
    c.smul_orbitDiskPoint_zero c X a

/-- The isomorphism is induced by the inclusions `(DV_i, SV_i) ⊂ (DV_∞, SV_∞)`. -/
theorem orbitSphereUnionEquiv_of (i : ℕ) (y : (T.h a).obj (hC.suspension.obj (c.V i) X)) :
    orbitSphereUnionEquiv c hG hSA hSc hC hT X a (AddCommGroup.DirectLimit.of _ _ i y) =
      (T.h a).map (gaugeDiskSmashHom hC c.isGCofibration_orbitUnionPair (c.orbitInclPair i) X) y :=
  sphereFamilyEquiv_of hG hSA hSc hC _ (c.isFamilyPair_orbitUnionPair hG) hT _ _ c X a i _ y

end StableHomologyTheoryOver

end Pair

end TopComb
