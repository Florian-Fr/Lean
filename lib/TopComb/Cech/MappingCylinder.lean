module

public import TopComb.Cech.Homotopy
public import TopComb.TransformationGroups.MappingCylinderAction

/-!
# The topology of mapping cylinders

For a map `f : X → Y`, the mapping cylinder `M_f` (`TauCeti.MappingCylinder f`, the cylinder
`[0, 1] × X` glued to `Y` along `(1, x) ↦ f x`) is Hausdorff when `X` and `Y` are
(`TopComb.MappingCylinder.t2Space`), and paracompact when `X` and `Y` are paracompact Hausdorff
spaces (`TopComb.MappingCylinder.paracompactSpace`). Bredon, *Introduction to Compact
Transformation Groups*, uses the mapping cylinder of an equivariant map of paracompact spaces as
a paracompact space in the proof of Corollary III.7.14 (pp. 146–147).

**Proof of paracompactness.** Let `𝒰` be an open covering of `M_f`.

* A partition of unity `ρ` on `Y` subordinate to the traces of `𝒰` on the base has locally
  finite closed supports `C_a = tsupport ρ_a`. By the tube lemma, every `x ∈ X` has a
  neighbourhood `N` and a width `δ > 0` such that `(s, x') ∈ U_a` for `x' ∈ N`, `f x' ∈ C_a` and
  `s > 1 - δ`; a partition of unity on `X` gives a continuous scale `μ > 0` below these widths
  (`TopComb.Cech.exists_scale`).
* The function `φ [s, x] = (1 - s) / μ x`, `φ = 0` on the base, is continuous on `M_f`. The open
  sets `proj⁻¹(support ρ_a) ∩ {φ < 1}` lie in `U_a`, are locally finite and cover `{φ < 1}`.
* The closed set `{φ ≥ 1/2}` of the cylinder `[0, 1] × X` (a paracompact space) has a locally
  finite open refinement of the covering by the sets `U_a ∩ {φ > 1/3}`; their images in `M_f`
  are open, lie in `U_a`, and are locally finite since they avoid the neighbourhood `{φ < 1/3}`
  of the base.
-/

@[expose] public section

noncomputable section

open Set Topology Filter unitInterval TauCeti TauCeti.MappingCylinder

namespace TopComb.MappingCylinder

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-- A subset of the mapping cylinder is open as soon as its preimages in the cylinder and in the
base are. -/
theorem isOpen_of_preimages {S : Set (MappingCylinder f)} (hcyl : IsOpen (mkCyl f ⁻¹' S))
    (hbase : IsOpen (mkBase f ⁻¹' S)) : IsOpen S := by
  rw [← isQuotientMap_sumElim_mkCyl_mkBase.isOpen_preimage, isOpen_sum_iff]
  exact ⟨hcyl, hbase⟩

/-- Every point of the mapping cylinder is a point of the base or the class of a point `(s, x)`
of the cylinder with `s < 1`. -/
theorem eq_mkBase_or_eq_mkCyl (m : MappingCylinder f) :
    (∃ y, m = mkBase f y) ∨ ∃ p : I × X, (p.1 : ℝ) < 1 ∧ m = mkCyl f p := by
  induction m using ind with
  | cyl q =>
    obtain ⟨s, x⟩ := q
    by_cases hs : s = 1
    · subst hs
      exact Or.inl ⟨f x, mkCyl_one x⟩
    · refine Or.inr ⟨(s, x), lt_of_le_of_ne s.2.2 fun h => hs (Subtype.ext h), rfl⟩
  | base y => exact Or.inl ⟨y, rfl⟩

/-- A point `(s, x)` of the cylinder with `s < 1` is the only point of the cylinder with its
class. -/
theorem eq_of_mkCyl_eq {p q : I × X} (hp : (p.1 : ℝ) < 1) (h : mkCyl f q = mkCyl f p) :
    q = p := by
  obtain ⟨s, x⟩ := p
  obtain ⟨t, y⟩ := q
  rcases mkCyl_eq_mkCyl_iff.1 h with ⟨rfl, rfl⟩ | ⟨-, rfl, -⟩
  · rfl
  · exact absurd hp (by simp)

/-- No point `(s, x)` of the cylinder with `s < 1` is glued to the base. -/
theorem mkCyl_ne_mkBase {p : I × X} (hp : (p.1 : ℝ) < 1) (y : Y) : mkCyl f p ≠ mkBase f y := by
  obtain ⟨s, x⟩ := p
  rw [Ne, mkCyl_eq_mkBase_iff]
  rintro ⟨rfl, -⟩
  exact absurd hp (by simp)

/-- **The open part of the cylinder is open in the mapping cylinder**: the image of an open set
of `[0, 1) × X` is open. -/
theorem isOpen_image_mkCyl {V : Set (I × X)} (hV : IsOpen V) (hV1 : ∀ p ∈ V, (p.1 : ℝ) < 1) :
    IsOpen (mkCyl f '' V) := by
  refine isOpen_of_preimages ?_ ?_
  · convert hV using 1
    ext q
    refine ⟨?_, fun hq => ⟨q, hq, rfl⟩⟩
    rintro ⟨p, hp, h⟩
    rw [eq_of_mkCyl_eq (hV1 p hp) h.symm]
    exact hp
  · convert isOpen_empty using 1
    ext y
    simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun p hp => mkCyl_ne_mkBase (hV1 p hp) y

/-- The set `[0, 1) × X` is open. -/
theorem isOpen_lt_one : IsOpen {p : I × X | (p.1 : ℝ) < 1} :=
  isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const

variable (f) in
/-- **The height** in the mapping cylinder: `[s, x] ↦ s` on the cylinder and `1` on the base. -/
def height : C(MappingCylinder f, I) :=
  lift ⟨Prod.fst, continuous_fst⟩ (ContinuousMap.const Y 1) fun _ => rfl

@[simp]
theorem height_mkCyl (p : I × X) : height f (mkCyl f p) = p.1 :=
  lift_mkCyl _ p

@[simp]
theorem height_mkBase (y : Y) : height f (mkBase f y) = 1 :=
  lift_mkBase _ y

/-- Points with different images under a map to a Hausdorff space have disjoint open
neighbourhoods. -/
private theorem separated_of_map {M Z : Type*} [TopologicalSpace M] [TopologicalSpace Z]
    [T2Space Z] (g : C(M, Z)) {a b : M} (h : g a ≠ g b) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V := by
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation h
  exact ⟨g ⁻¹' U, g ⁻¹' V, hU.preimage g.continuous, hV.preimage g.continuous, haU, hbV,
    hUV.preimage g⟩

/-- **The mapping cylinder of a map of Hausdorff spaces is Hausdorff.** -/
instance t2Space [T2Space X] [T2Space Y] : T2Space (MappingCylinder f) := by
  refine ⟨fun m₁ m₂ hne => ?_⟩
  rcases eq_mkBase_or_eq_mkCyl m₁ with ⟨y, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    rcases eq_mkBase_or_eq_mkCyl m₂ with ⟨z, rfl⟩ | ⟨q, hq, rfl⟩
  · exact separated_of_map (proj f) (by rwa [proj_mkBase, proj_mkBase, Ne, ← mkBase_inj (f := f)])
  · refine separated_of_map (height f) ?_
    rw [height_mkBase, height_mkCyl]
    exact fun h => hq.ne (congrArg Subtype.val h).symm
  · refine separated_of_map (height f) ?_
    rw [height_mkBase, height_mkCyl]
    exact fun h => hp.ne (congrArg Subtype.val h)
  · have hpq : p ≠ q := fun h => hne (h ▸ rfl)
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hpq
    refine ⟨mkCyl f '' (U ∩ {p | (p.1 : ℝ) < 1}), mkCyl f '' (V ∩ {p | (p.1 : ℝ) < 1}),
      isOpen_image_mkCyl (hU.inter isOpen_lt_one) fun _ h => h.2,
      isOpen_image_mkCyl (hV.inter isOpen_lt_one) fun _ h => h.2, ⟨p, ⟨hpU, hp⟩, rfl⟩,
      ⟨q, ⟨hqV, hq⟩, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rw [eq_of_mkCyl_eq ha.2 hab] at hb
    exact Set.disjoint_left.1 hUV ha.1 hb.1

/-- **Tubes over the base**: for open sets `O_a` of `[0, 1] × X` and a locally finite family of
closed sets `C_a` of `Y` with `(1, x) ∈ O_a` whenever `f x ∈ C_a`, every point of `X` has an
open neighbourhood `N` and a width `δ > 0` such that `(s, x') ∈ O_a` whenever `x' ∈ N`,
`f x' ∈ C_a` and `s > 1 - δ`. -/
theorem exists_tube {α : Type*} {O : α → Set (I × X)} (hO : ∀ a, IsOpen (O a)) {C : α → Set Y}
    (hCc : ∀ a, IsClosed (C a)) (hCf : LocallyFinite C) (hCO : ∀ a x, f x ∈ C a → (1, x) ∈ O a)
    (x : X) : ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x' ∈ N, ∀ a, f x' ∈ C a → ∀ s : I, 1 - δ < (s : ℝ) → (s, x') ∈ O a := by
  have hF : {a | f x ∈ C a}.Finite := hCf.point_finite (f x)
  have hW := hCf.iInter_compl_mem_nhds hCc (f x)
  have hOx : (⋂ a ∈ {a | f x ∈ C a}, O a) ∈ 𝓝 ((1 : I), x) :=
    (biInter_mem hF).2 fun a ha => (hO a).mem_nhds (hCO a x ha)
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 hOx
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_nhds_iff.1 hu
  have hN : w ∩ f ⁻¹' (⋂ a, ⋂ (_ : f x ∉ C a), (C a)ᶜ) ∈ 𝓝 x :=
    inter_mem hw (f.continuous.continuousAt.preimage_mem_nhds hW)
  refine ⟨interior (w ∩ f ⁻¹' (⋂ a, ⋂ (_ : f x ∉ C a), (C a)ᶜ)), isOpen_interior,
    mem_interior_iff_mem_nhds.2 hN, δ, hδ, fun x' hx' a ha s hs => ?_⟩
  have hx' := interior_subset hx'
  have hxa : f x ∈ C a := by
    by_contra h
    exact (mem_iInter₂.1 hx'.2 a h) ha
  have hsu : s ∈ u := hδu (by
    rw [Metric.mem_ball, Subtype.dist_eq, Set.Icc.coe_one, Real.dist_eq, abs_lt]
    constructor <;> linarith [s.2.2])
  exact mem_iInter₂.1 (huw ⟨hsu, hx'.1⟩) a hxa

/-- **The mapping cylinder of a map of paracompact Hausdorff spaces is paracompact.** -/
instance paracompactSpace [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y] :
    ParacompactSpace (MappingCylinder f) := by
  refine ⟨fun α U hUo hU => ?_⟩
  have hU' : ∀ m, ∃ a, m ∈ U a := fun m => mem_iUnion.1 (hU.symm ▸ mem_univ m)
  -- A partition of unity on the base subordinate to the traces of `U`.
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun a => mkBase f ⁻¹' U a) (fun a => (hUo a).preimage (mkBase f).continuous)
    fun y _ => mem_iUnion.2 (hU' (mkBase f y))
  have hCf : LocallyFinite fun a => tsupport (ρ a) := ρ.locallyFinite.closure
  have hCO : ∀ a x, f x ∈ tsupport (ρ a) → ((1 : I), x) ∈ mkCyl f ⁻¹' U a := fun a x hx => by
    rw [mem_preimage, mkCyl_one]
    exact hρ a hx
  -- Tubes over the base and a continuous scale below their widths.
  choose N hNo hxN δ hδ hN using exists_tube (fun a => (hUo a).preimage (mkCyl f).continuous)
    (fun a => isClosed_tsupport (ρ a)) hCf hCO
  obtain ⟨μ, hμ⟩ := Cech.exists_scale N hNo hxN δ hδ
  -- The function `φ [s, x] = (1 - s) / μ x`, vanishing on the base.
  have hφcont : Continuous fun p : I × X => (1 - (p.1 : ℝ)) / μ p.2 :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
      (μ.continuous.comp continuous_snd) fun p => (hμ p.2).1.ne'
  let φ : C(MappingCylinder f, ℝ) :=
    lift ⟨fun p : I × X => (1 - (p.1 : ℝ)) / μ p.2, hφcont⟩
      (ContinuousMap.const Y 0) fun x => by simp
  have hφc : ∀ p, φ (mkCyl f p) = (1 - (p.1 : ℝ)) / μ p.2 := fun p => lift_mkCyl _ p
  have hφb : ∀ y, φ (mkBase f y) = 0 := fun y => lift_mkBase _ y
  -- The sets near the base.
  let T : α → Set (MappingCylinder f) := fun a =>
    proj f ⁻¹' Function.support (ρ a) ∩ φ ⁻¹' Iio 1
  have hTo : ∀ a, IsOpen (T a) := fun a =>
    ((ρ a).continuous.isOpen_support.preimage (proj f).continuous).inter
      (isOpen_Iio.preimage φ.continuous)
  have hTU : ∀ a, T a ⊆ U a := by
    intro a m hm
    induction m using ind with
    | cyl q =>
      obtain ⟨hq, hq1⟩ := hm
      rw [mem_preimage, proj_mkCyl] at hq
      rw [mem_preimage, mem_Iio, hφc, div_lt_one (hμ q.2).1] at hq1
      obtain ⟨y, hy, hμy⟩ := (hμ q.2).2
      have := hN y q.2 hy a (subset_tsupport _ hq) q.1 (by linarith [(hμ q.2).1])
      exact this
    | base y =>
      have hy : y ∈ Function.support (ρ a) := by simpa using hm.1
      exact hρ a (subset_tsupport _ hy)
  have hTf : LocallyFinite T :=
    (ρ.locallyFinite.preimage_continuous (proj f).continuous).subset fun _ => inter_subset_left
  -- The sets away from the base, from a locally finite refinement on the cylinder.
  let K : Set (I × X) := {p | 1 / 2 ≤ (1 - (p.1 : ℝ)) / μ p.2}
  have hKc : IsClosed K := isClosed_le continuous_const hφcont
  obtain ⟨V, hVo, hKV, hVf, hVU⟩ := precise_refinement_set hKc
    (fun a => mkCyl f ⁻¹' U a ∩ {p | 1 / 3 < (1 - (p.1 : ℝ)) / μ p.2})
    (fun a => ((hUo a).preimage (mkCyl f).continuous).inter
      (isOpen_lt continuous_const hφcont))
    fun p hp => by
      obtain ⟨a, ha⟩ := hU' (mkCyl f p)
      exact mem_iUnion.2 ⟨a, ha, by
        have : (1 : ℝ) / 3 < 1 / 2 := by norm_num
        exact lt_of_lt_of_le this hp⟩
  have hV1 : ∀ a, ∀ p ∈ V a, (p.1 : ℝ) < 1 := fun a p hp => by
    have h := (hVU a hp).2
    have hpos : 0 < (1 - (p.1 : ℝ)) / μ p.2 := lt_trans (by norm_num) h
    have := (div_pos_iff_of_pos_right (hμ p.2).1).1 hpos
    linarith
  have hφV : ∀ a, ∀ p ∈ V a, 1 / 3 < φ (mkCyl f p) := fun a p hp => by
    rw [hφc]
    exact (hVU a hp).2
  have hWf : LocallyFinite fun a => mkCyl f '' V a := by
    intro m
    by_cases hm : φ m < 1 / 3
    · refine ⟨φ ⁻¹' Iio (1 / 3), (isOpen_Iio.preimage φ.continuous).mem_nhds hm, ?_⟩
      refine finite_empty.subset ?_
      rintro a ⟨_, ⟨p, hp, rfl⟩, hpm⟩
      exact (lt_asymm (hφV a p hp)) hpm
    · rcases eq_mkBase_or_eq_mkCyl m with ⟨y, rfl⟩ | ⟨p, hp, rfl⟩
      · exact absurd (by rw [hφb]; norm_num) hm
      · obtain ⟨Z, hZ, hZf⟩ := hVf p
        refine ⟨mkCyl f '' (interior Z ∩ {p | (p.1 : ℝ) < 1}),
          (isOpen_image_mkCyl (isOpen_interior.inter isOpen_lt_one) fun _ h => h.2).mem_nhds
            ⟨p, ⟨mem_interior_iff_mem_nhds.2 hZ, hp⟩, rfl⟩, hZf.subset ?_⟩
        rintro a ⟨_, ⟨q, hq, rfl⟩, ⟨z, hz, hzq⟩⟩
        rw [eq_of_mkCyl_eq (hV1 a q hq) hzq] at hz
        exact ⟨q, hq, interior_subset hz.1⟩
  refine ⟨α ⊕ α, Sum.elim T fun a => mkCyl f '' V a, ?_, ?_, hTf.sumElim hWf, ?_⟩
  · rintro (a | a)
    · exact hTo a
    · exact isOpen_image_mkCyl (hVo a) (hV1 a)
  · refine eq_univ_of_forall fun m => mem_iUnion.2 ?_
    by_cases hm : φ m < 1
    · obtain ⟨a, ha⟩ := ρ.exists_pos (mem_univ (proj f m))
      exact ⟨Sum.inl a, ha.ne', hm⟩
    · rcases eq_mkBase_or_eq_mkCyl m with ⟨y, rfl⟩ | ⟨p, -, rfl⟩
      · exact absurd (by rw [hφb]; norm_num) hm
      · have hpK : p ∈ K := by
          show 1 / 2 ≤ (1 - (p.1 : ℝ)) / μ p.2
          rw [← hφc]
          linarith [not_lt.1 hm]
        obtain ⟨a, ha⟩ := mem_iUnion.1 (hKV hpK)
        exact ⟨Sum.inr a, p, ha, rfl⟩
  · rintro (a | a)
    · exact ⟨a, hTU a⟩
    · refine ⟨a, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact (hVU a hp).1

end TopComb.MappingCylinder
