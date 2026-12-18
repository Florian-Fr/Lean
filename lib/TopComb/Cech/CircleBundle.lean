module

public import TopComb.Cech.CircleProduct
public import TopComb.Cech.MappingCylinder
public import TopComb.Cech.FinitisticCover
public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.OrbitSpace
public import TopComb.TransformationGroups.OneTypeExtension
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The disk bundle of a free circle action

Let the circle group `T = Circle` act continuously on a space `P`, with orbit space
`B = P / T` and orbit map `π : P → B` (`Cech.circleProj`). The mapping cylinder
`D = M_π` (`Cech.CircleCyl`) is the `2`-disk bundle of `P → B` with boundary circle bundle the
face `P ⊆ D` (Bredon, *Introduction to Compact Transformation Groups*, p. 161). This file gives
its charts:

* `Cech.diskChart σ : C × D² → D`, `(c, z) ↦ [1 - |z|, (z / |z|) σ(c)]`, for a map
  `σ : C → P`; it is continuous (`Cech.continuous_diskChart`), lies over `π ∘ σ`, and meets the
  face `P` in `C × S¹` (`Cech.diskChart_preimage_range_incl`). Changing `σ` by a map
  `γ : C → T` changes the chart by the rotation `(c, z) ↦ (c, γ(c) z)`
  (`Cech.diskChart_smul`).
* For a free action and a section `σ` of `π` over a closed set `C ⊆ B`, `Cech.diskChart σ` is a
  closed embedding onto `D|C` (`Cech.isClosedEmbedding_diskChart`, `Cech.range_diskChart`), and
  every map `σ' : C' → P` over `C` is `σ` up to a rotation (`Cech.exists_diskRot`).
* Sections exist locally (`Cech.exists_local_section`, from the principal bundle structure of
  free actions of compact Lie groups), combine over disjoint open sets, and so exist over the
  members of a finite closed covering of a finitistic orbit space
  (`Cech.exists_closed_cover_sections`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction TauCeti TauCeti.MappingCylinder Manifold

namespace TopComb.Cech

universe u

section Dir

/-- **The direction of a complex number**, `z / |z|` (and `1` for `z = 0`). -/
def diskDir (z : ℂ) : Circle :=
  Circle.exp (Complex.arg z)

theorem norm_mul_diskDir (z : ℂ) : (‖z‖ : ℂ) * diskDir z = z :=
  Complex.norm_mul_exp_arg_mul_I z

theorem coe_diskDir {z : ℂ} (hz : z ≠ 0) : (diskDir z : ℂ) = z / ‖z‖ := by
  have h : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [eq_div_iff h, mul_comm, norm_mul_diskDir]

theorem diskDir_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (diskDir z : ℂ) = z := by
  have := norm_mul_diskDir z
  rwa [hz, Complex.ofReal_one, one_mul] at this

theorem continuousAt_diskDir {z : ℂ} (hz : z ≠ 0) : ContinuousAt diskDir z := by
  have hi : IsInducing ((↑) : Circle → ℂ) := IsInducing.subtypeVal
  refine hi.continuousAt_iff.2 ?_
  have h : (fun w : ℂ => (diskDir w : ℂ)) =ᶠ[𝓝 z] fun w => w / ‖w‖ :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => coe_diskDir hw
  refine ContinuousAt.congr ?_ h.symm
  exact continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))

theorem diskDir_mul (g : Circle) {z : ℂ} (hz : z ≠ 0) : diskDir (g * z) = g * diskDir z := by
  have hgz : (g : ℂ) * z ≠ 0 := mul_ne_zero (Circle.coe_ne_zero g) hz
  refine Circle.coe_injective ?_
  rw [Circle.coe_mul, coe_diskDir hgz, coe_diskDir hz, norm_mul, Circle.norm_coe, one_mul,
    mul_div_assoc]

end Dir

section Chart

variable (P : Type u) [TopologicalSpace P] [MulAction Circle P]

/-- **The orbit map** `π : P → P / T` of an action of the circle group. -/
def circleProj : C(P, orbitRel.Quotient Circle P) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- **The disk bundle** of a circle action: the mapping cylinder `D = M_π` of the orbit map. -/
abbrev CircleCyl : Type u :=
  MappingCylinder (circleProj P)

variable {P}

theorem circleProj_apply (x : P) : circleProj P x = Quotient.mk _ x :=
  rfl

theorem circleProj_smul (g : Circle) (x : P) : circleProj P (g • x) = circleProj P x :=
  Quotient.sound (mem_orbit x g)

theorem exists_smul_eq_of_circleProj_eq {x y : P} (h : circleProj P x = circleProj P y) :
    ∃ g : Circle, g • y = x :=
  Quotient.exact h

/-- The height `1 - |z|` of a point of the disk. -/
def diskHeight (z : Disk) : unitInterval :=
  ⟨1 - ‖(z : ℂ)‖, by linarith [norm_le_one_of_mem_disk z], by linarith [norm_nonneg (z : ℂ)]⟩

theorem continuous_diskHeight : Continuous diskHeight :=
  Continuous.subtype_mk (continuous_const.sub (continuous_norm.comp continuous_subtype_val)) _

theorem diskHeight_lt_one {z : Disk} (hz : (z : ℂ) ≠ 0) : (diskHeight z : ℝ) < 1 := by
  change 1 - ‖(z : ℂ)‖ < 1
  linarith [norm_pos_iff.2 hz]

theorem diskHeight_eq_one {z : Disk} (hz : (z : ℂ) = 0) : diskHeight z = 1 :=
  Subtype.ext (by simp [diskHeight, hz])

/-- **The disk charts** `C × D² → D`, `(c, z) ↦ [1 - |z|, (z / |z|) σ(c)]`, of a map
`σ : C → P`. -/
def diskChart {C : Type*} (σ : C → P) (p : C × Disk) : CircleCyl P :=
  mkCyl (circleProj P) (diskHeight p.2, diskDir (p.2 : ℂ) • σ p.1)

variable {C : Type*} {σ : C → P}

theorem diskChart_of_eq_zero {p : C × Disk} (hz : (p.2 : ℂ) = 0) :
    diskChart σ p = mkBase (circleProj P) (circleProj P (σ p.1)) := by
  rw [diskChart, diskHeight_eq_one hz, mkCyl_one, circleProj_smul]

theorem proj_diskChart (p : C × Disk) :
    proj (circleProj P) (diskChart σ p) = circleProj P (σ p.1) := by
  rw [diskChart, proj_mkCyl, circleProj_smul]

theorem diskChart_comp {C' : Type*} (k : C' → C) :
    diskChart (σ ∘ k) = diskChart σ ∘ Prod.map k id :=
  rfl

/-- The chart meets the face `P` of the cylinder in `C × S¹`. -/
theorem diskChart_preimage_range_incl :
    diskChart σ ⁻¹' range (incl (circleProj P)) = diskCircle := by
  ext p
  rw [mem_preimage, diskChart, mkCyl_mem_range_incl_iff, mem_diskCircle]
  constructor
  · intro h
    have := congrArg Subtype.val h
    change 1 - ‖(p.2 : ℂ)‖ = 0 at this
    linarith
  · intro h
    exact Subtype.ext (show 1 - ‖(p.2 : ℂ)‖ = 0 by rw [h]; ring)

/-- The rotation `(c, z) ↦ (c, γ(c) z)` of `C × D²`. -/
def diskRot (γ : C → Circle) (p : C × Disk) : C × Disk :=
  (p.1, ⟨γ p.1 * p.2, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact norm_le_one_of_mem_disk p.2⟩)

theorem diskRot_preimage_diskCircle (γ : C → Circle) :
    diskRot γ ⁻¹' diskCircle = diskCircle := by
  ext p
  rw [mem_preimage, mem_diskCircle, mem_diskCircle]
  change ‖(γ p.1 : ℂ) * p.2‖ = 1 ↔ _
  rw [norm_mul, Circle.norm_coe, one_mul]

/-- **Changing the map by a rotation**: the charts of `σ` and of `c ↦ γ(c) σ(c)` differ by the
rotation `(c, z) ↦ (c, γ(c) z)`. -/
theorem diskChart_smul (γ : C → Circle) :
    diskChart (fun c => γ c • σ c) = diskChart σ ∘ diskRot γ := by
  funext p
  by_cases hz : (p.2 : ℂ) = 0
  · have hz' : ((diskRot γ p).2 : ℂ) = 0 := by
      change (γ p.1 : ℂ) * p.2 = 0
      rw [hz, mul_zero]
    rw [Function.comp_apply, diskChart_of_eq_zero hz, diskChart_of_eq_zero hz', circleProj_smul]
    rfl
  · have hnorm : diskHeight (diskRot γ p).2 = diskHeight p.2 := Subtype.ext (by
      change 1 - ‖(γ p.1 : ℂ) * p.2‖ = 1 - ‖(p.2 : ℂ)‖
      rw [norm_mul, Circle.norm_coe, one_mul])
    rw [Function.comp_apply, diskChart, diskChart, hnorm]
    congr 2
    change diskDir (p.2 : ℂ) • γ p.1 • σ p.1 = diskDir ((γ p.1 : ℂ) * p.2) • σ p.1
    rw [diskDir_mul _ hz, smul_smul, mul_comm]

variable [TopologicalSpace C] [ContinuousSMul Circle P]

theorem continuous_diskRot {γ : C → Circle} (hγ : Continuous γ) : Continuous (diskRot γ) :=
  continuous_fst.prodMk (Continuous.subtype_mk ((continuous_subtype_val.comp
    (hγ.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)) _)

theorem continuous_diskChart (hσ : Continuous σ) : Continuous (diskChart σ) := by
  let Φ : Circle × (unitInterval × C) → CircleCyl P := fun q =>
    mkCyl (circleProj P) (q.2.1, q.1 • σ q.2.2)
  have hΦ : Continuous Φ := (mkCyl (circleProj P)).continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.smul (hσ.comp (continuous_snd.comp continuous_snd))))
  have hh : Continuous fun p : C × Disk => (diskHeight p.2, p.1) :=
    (continuous_diskHeight.comp continuous_snd).prodMk continuous_fst
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hz : (p.2 : ℂ) = 0
  · rw [ContinuousAt, (nhds_basis_opens _).tendsto_right_iff]
    rintro W ⟨hpW, hW⟩
    have hK : (univ : Set Circle) ×ˢ {(diskHeight p.2, p.1)} ⊆ Φ ⁻¹' W := by
      rintro ⟨g, q⟩ ⟨-, hq⟩
      rw [mem_singleton_iff] at hq
      subst hq
      rw [mem_preimage]
      convert hpW using 1
      change mkCyl (circleProj P) (diskHeight p.2, g • σ p.1) = _
      rw [diskChart_of_eq_zero hz, diskHeight_eq_one hz, mkCyl_one, circleProj_smul]
    obtain ⟨U, V, -, hV, hU, hpV, hUV⟩ := generalized_tube_lemma isCompact_univ
      isCompact_singleton (hW.preimage hΦ) hK
    filter_upwards [(hV.preimage hh).mem_nhds (hpV rfl)] with q hq
    exact hUV (show (diskDir (q.2 : ℂ), diskHeight q.2, q.1) ∈ U ×ˢ V from
      ⟨hU (mem_univ _), hq⟩)
  · have hd : ContinuousAt (fun q : C × Disk => diskDir (q.2 : ℂ)) p :=
      ContinuousAt.comp (g := diskDir) (f := fun q : C × Disk => (q.2 : ℂ))
        (continuousAt_diskDir hz) (continuous_subtype_val.comp continuous_snd).continuousAt
    exact hΦ.continuousAt.comp (f := fun q : C × Disk => (diskDir (q.2 : ℂ), diskHeight q.2, q.1))
      (hd.prodMk hh.continuousAt)

end Chart

section Section

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  {C : Set (orbitRel.Quotient Circle P)} {σ : C → P} (hs : ∀ c, circleProj P (σ c) = c)

include hs

omit [ContinuousSMul Circle P] in
/-- The chart of a section over `C` covers `D|C`. -/
theorem range_diskChart : range (diskChart σ) = proj (circleProj P) ⁻¹' C := by
  ext m
  refine ⟨?_, fun hm => ?_⟩
  · rintro ⟨p, rfl⟩
    rw [mem_preimage, proj_diskChart, hs]
    exact p.1.2
  · rcases MappingCylinder.eq_mkBase_or_eq_mkCyl m with ⟨b, rfl⟩ | ⟨⟨t, x⟩, ht, rfl⟩
    · rw [mem_preimage, proj_mkBase] at hm
      refine ⟨(⟨b, hm⟩, ⟨0, by simp⟩), ?_⟩
      rw [diskChart_of_eq_zero rfl, hs]
    · have hx : circleProj P x ∈ C := by rwa [mem_preimage, proj_mkCyl] at hm
      obtain ⟨g, hg⟩ := exists_smul_eq_of_circleProj_eq (x := x) (y := σ ⟨_, hx⟩) (hs ⟨_, hx⟩).symm
      refine ⟨(⟨_, hx⟩, ⟨((1 - t : ℝ) : ℂ) * g, ?_⟩), ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.2])]
        linarith [t.2.1]
      · have ht' : (1 - t : ℝ) ≠ 0 := by linarith
        have hn : ‖((1 - t : ℝ) : ℂ) * g‖ = 1 - t := by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [t.2.2])]
        have hdir : diskDir (((1 - t : ℝ) : ℂ) * g) = g := by
          refine Circle.coe_injective ?_
          rw [coe_diskDir (mul_ne_zero (Complex.ofReal_ne_zero.2 ht') (Circle.coe_ne_zero g)),
            hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ht')]
        rw [diskChart]
        congr 1
        refine Prod.ext (Subtype.ext ?_) ?_
        · change 1 - ‖((1 - t : ℝ) : ℂ) * g‖ = t
          rw [hn]
          ring
        · change diskDir (((1 - t : ℝ) : ℂ) * g) • σ ⟨_, hx⟩ = x
          rw [hdir, hg]

omit [ContinuousSMul Circle P] in
/-- The chart of a section is injective, for a free action. -/
theorem injective_diskChart (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1) :
    Function.Injective (diskChart σ) := by
  have hC : ∀ {c c' : C}, circleProj P (σ c) = circleProj P (σ c') → c = c' := fun h => by
    rw [hs, hs] at h
    exact Subtype.ext h
  rintro ⟨c, z⟩ ⟨c', z'⟩ h
  by_cases hz : (z : ℂ) = 0
  · by_cases hz' : (z' : ℂ) = 0
    · rw [diskChart_of_eq_zero (p := (c, z)) hz, diskChart_of_eq_zero (p := (c', z')) hz'] at h
      exact Prod.ext (hC (mkBase_injective h)) (Subtype.ext (hz.trans hz'.symm))
    · rw [diskChart_of_eq_zero (p := (c, z)) hz] at h
      exact absurd h.symm (MappingCylinder.mkCyl_ne_mkBase (diskHeight_lt_one hz') _)
  · by_cases hz' : (z' : ℂ) = 0
    · rw [diskChart_of_eq_zero (p := (c', z')) hz'] at h
      exact absurd h (MappingCylinder.mkCyl_ne_mkBase (diskHeight_lt_one hz) _)
    · have h' := Prod.ext_iff.1 (MappingCylinder.eq_of_mkCyl_eq (diskHeight_lt_one hz') h)
      have hcc : c = c' := hC (by
        have := congrArg (circleProj P) h'.2
        simp only [circleProj_smul] at this
        exact this)
      subst hcc
      have hg : diskDir (z : ℂ) = diskDir (z' : ℂ) := by
        have h2 : diskDir (z : ℂ) • σ c = diskDir (z' : ℂ) • σ c := h'.2
        have := hfree ((diskDir (z' : ℂ))⁻¹ * diskDir (z : ℂ)) (σ c) (by
          rw [mul_smul, h2, inv_smul_smul])
        rw [inv_mul_eq_one] at this
        exact this.symm
      have hn : ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ := by
        have := congrArg Subtype.val h'.1
        change 1 - ‖(z : ℂ)‖ = 1 - ‖(z' : ℂ)‖ at this
        linarith
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [← norm_mul_diskDir (z : ℂ), ← norm_mul_diskDir (z' : ℂ), hn, hg]

variable [T2Space P] [T2Space (orbitRel.Quotient Circle P)]

/-- **The chart of a section is a closed embedding**, for a free action and a closed set
`C ⊆ B`: it identifies `(C × D², C × S¹)` with `(D|C, P|C)`. -/
theorem isClosedEmbedding_diskChart (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
    (hC : IsClosed C) (hσ : Continuous σ) : IsClosedEmbedding (diskChart σ) := by
  have hp : IsProperMap (proj (circleProj P) ∘ diskChart σ) := by
    have : proj (circleProj P) ∘ diskChart σ = Subtype.val ∘ Prod.fst := by
      funext p
      rw [Function.comp_apply, proj_diskChart, hs]
      rfl
    rw [this]
    exact hC.isClosedEmbedding_subtypeVal.isProperMap.comp isProperMap_fst_of_compactSpace
  have hprop := isProperMap_of_comp_of_t2 (continuous_diskChart hσ)
    (proj (circleProj P)).continuous hp
  exact .of_continuous_injective_isClosedMap (continuous_diskChart hσ)
    (injective_diskChart hs hfree) hprop.isClosedMap

/-- **Maps over `C` are sections up to rotation**: for a section `σ` over a closed set `C` and a
map `σ' : C' → P` over `C`, `σ'(c') = γ(c') σ(π σ'(c'))` for a map `γ : C' → T`. -/
theorem exists_diskRot (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1) (hC : IsClosed C)
    (hσ : Continuous σ) {C' : Type*} [TopologicalSpace C'] {σ' : C' → P} (hσ' : Continuous σ')
    (hC' : ∀ c', circleProj P (σ' c') ∈ C) :
    ∃ γ : C' → Circle, Continuous γ ∧ ∀ c', σ' c' = γ c' • σ ⟨_, hC' c'⟩ := by
  have he := isClosedEmbedding_diskChart hs hfree hC hσ
  have hmem : ∀ c', incl (circleProj P) (σ' c') ∈ range (diskChart σ) := fun c' => by
    rw [range_diskChart hs, mem_preimage, incl_apply, proj_mkCyl]
    exact hC' c'
  let w : C' → C × Disk := fun c' => he.toIsEmbedding.toHomeomorph.symm ⟨_, hmem c'⟩
  have hw : Continuous w := he.toIsEmbedding.toHomeomorph.symm.continuous.comp
    (Continuous.subtype_mk ((incl (circleProj P)).continuous.comp hσ') _)
  have hwc : ∀ c', diskChart σ (w c') = mkCyl (circleProj P) (0, σ' c') := fun c' => by
    have := congrArg Subtype.val (he.toIsEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmem c'⟩)
    exact this.trans (incl_apply _)
  have key : ∀ c', ‖((w c').2 : ℂ)‖ = 1 ∧ diskDir ((w c').2 : ℂ) • σ (w c').1 = σ' c' :=
    fun c' => by
      have h := Prod.ext_iff.1 (MappingCylinder.eq_of_mkCyl_eq (p := (0, σ' c'))
        (by simp) (hwc c'))
      refine ⟨?_, h.2⟩
      have := congrArg Subtype.val h.1
      change 1 - ‖((w c').2 : ℂ)‖ = 0 at this
      linarith
  refine ⟨fun c' => ⟨((w c').2 : ℂ), mem_sphere_zero_iff_norm.2 (key c').1⟩,
    Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp hw)) _,
    fun c' => ?_⟩
  have hb : (w c').1 = ⟨_, hC' c'⟩ := Subtype.ext (by
    show ((w c').1 : orbitRel.Quotient Circle P) = circleProj P (σ' c')
    rw [← (key c').2, circleProj_smul, hs])
  rw [← hb, ← (key c').2]
  congr 1
  exact Circle.coe_injective (diskDir_of_norm_eq_one (key c').1)

end Section

section Sections

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P]

/-- **Sections of the orbit map over `W`**: maps `σ : W → P` with `π ∘ σ = id`. -/
def HasCircleSection (W : Set (orbitRel.Quotient Circle P)) : Prop :=
  ∃ σ : W → P, Continuous σ ∧ ∀ c, circleProj P (σ c) = c

theorem HasCircleSection.mono {W W' : Set (orbitRel.Quotient Circle P)} (h : HasCircleSection W)
    (hW : W' ⊆ W) : HasCircleSection W' := by
  obtain ⟨σ, hσ, hs⟩ := h
  exact ⟨σ ∘ inclusion hW, hσ.comp (continuous_inclusion hW), fun c => hs _⟩

/-- **Sections over disjoint open sets combine.** -/
theorem hasCircleSection_sUnion (𝒲 : Set (Set (orbitRel.Quotient Circle P)))
    (h𝒲 : ∀ W ∈ 𝒲, IsOpen W ∧ HasCircleSection W) (hd : 𝒲.PairwiseDisjoint id) :
    HasCircleSection (⋃₀ 𝒲) := by
  classical
  choose σ hσ hs using fun W (hW : W ∈ 𝒲) => (h𝒲 W hW).2
  have hpick : ∀ x : ↥(⋃₀ 𝒲), ∃ W, ∃ hW : W ∈ 𝒲, (x : orbitRel.Quotient Circle P) ∈ W :=
    fun x => by
      obtain ⟨W, hW, hx⟩ := mem_sUnion.1 x.2
      exact ⟨W, hW, hx⟩
  choose W₀ hW₀ hx₀ using hpick
  have huniq : ∀ (x : ↥(⋃₀ 𝒲)) (W : Set _) (hW : W ∈ 𝒲)
      (hx : (x : orbitRel.Quotient Circle P) ∈ W), W = W₀ x :=
    fun x W hW hx => by
      by_contra hne
      exact disjoint_left.1 (hd hW (hW₀ x) hne) hx (hx₀ x)
  have hval : ∀ (x : ↥(⋃₀ 𝒲)) (W : Set _) (hW : W ∈ 𝒲)
      (hx : (x : orbitRel.Quotient Circle P) ∈ W),
      σ (W₀ x) (hW₀ x) ⟨x, hx₀ x⟩ = σ W hW ⟨x, hx⟩ := fun x W hW hx => by
    obtain rfl := huniq x W hW hx
    rfl
  refine ⟨fun x => σ (W₀ x) (hW₀ x) ⟨x, hx₀ x⟩,
    continuous_iff_continuousAt.2 fun x => ?_, fun x => hs _ _ _⟩
  let O : Set ↥(⋃₀ 𝒲) := Subtype.val ⁻¹' W₀ x
  have hO : IsOpen O := ((h𝒲 _ (hW₀ x)).1).preimage continuous_subtype_val
  refine ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hO.mem_nhds (hx₀ x)))
  have : O.domRestrict (fun x => σ (W₀ x) (hW₀ x) ⟨x, hx₀ x⟩) =
      fun y : O => σ (W₀ x) (hW₀ x) ⟨y.1, y.2⟩ := funext fun y => hval y.1 _ (hW₀ x) y.2
  rw [this]
  exact (hσ _ _).comp (Continuous.subtype_mk (continuous_subtype_val.comp
    continuous_subtype_val) _)

variable [ContinuousSMul Circle P] [T2Space P] [ParacompactSpace P]

/-- **Local sections**: for a free action, every point of `B` has an open neighbourhood with a
section (Bredon, *Introduction to Compact Transformation Groups*, the remark after Corollary
II.1.2, p. 72). -/
theorem exists_local_section (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
    (b : orbitRel.Quotient Circle P) :
    ∃ W, IsOpen W ∧ b ∈ W ∧ HasCircleSection W := by
  obtain ⟨φ, -, hb⟩ := (hasEquivariantCharts_of_lieGroup (𝓡 1) hfree).exists_chart b
  refine ⟨φ.base, φ.isOpen_base, hb, fun c => (φ.toHomeomorph (1, c) : P),
    continuous_subtype_val.comp (φ.toHomeomorph.continuous.comp
      (continuous_const.prodMk continuous_id)), fun c => φ.proj_toHomeomorph (1, c)⟩

/-- **Sections over a finite closed covering**: for a free action with finitistic orbit space,
`B` is the union of finitely many closed sets `F k` with sections. -/
theorem exists_closed_cover_sections (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient Circle P)) :
    ∃ n : ℕ, ∃ F : Fin n → Set (orbitRel.Quotient Circle P), (∀ k, IsClosed (F k)) ∧
      (⋃ k, F k) = univ ∧ ∀ k, HasCircleSection (F k) := by
  have : T2Space (orbitRel.Quotient Circle P) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient Circle P) := paracompactSpace_orbitRel_quotient
  obtain ⟨n, F, hFc, hFU, hFs⟩ := hB.exists_closed_cover HasCircleSection
    (exists_local_section hfree) (fun _ _ _ h hs => hs.mono h)
    (fun 𝒲 h𝒲 hd => hasCircleSection_sUnion 𝒲 h𝒲 hd)
  exact ⟨n, F, hFc, hFU, fun k => by
    obtain ⟨W, -, hFW, hW⟩ := hFs k
    exact hW.mono hFW⟩

end Sections

end TopComb.Cech
