module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.ConePair
public import TopComb.EquivariantHomotopy.StableCohomotopy.UnitSphere

/-!
# The cofibre sequence `S(V)⁺ ∧ X → X → S^V ∧ X`

Let `V` be a complex representation of a finite group `G` with unit sphere `S(V)`, and let `X` be a
pointed `G`-space. The mapping cone of the projection `S(V)⁺ ∧ X → X` is homotopy equivalent to
`S^V ∧ X`, by inverse equivalences

* `SphereCofibre.toCone : S^V ∧ X → C(S(V)⁺ ∧ X → X)`,
  `v ∧ x ↦ [v / |v| ∧ x, min(1, 2 - 2 |v|)]` for `|v| ≤ 1`, and `v ∧ x ↦ pt` for `|v| ≥ 1`;
* `SphereCofibre.ofCone : C(S(V)⁺ ∧ X → X) → S^V ∧ X`, `[s ∧ x, t] ↦ ((1 - t) / t) s ∧ x`,
  `x ↦ 0 ∧ x`.

Under these the zero section `X → S^V ∧ X` corresponds to the inclusion of `X` in the mapping cone.
The composite of `toCone` with the map which collapses `X` is the map
`SphereCofibre.boundary : S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti OnePoint Filter

universe u v w

namespace TopComb

open PointedGSpace ComplexRep

namespace SphereCofibre

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  (V : ComplexRep G) (X : PointedGSpace.{u} G)

/-- The space `S(V)⁺ ∧ X`. -/
abbrev half : PointedGSpace.{u} G := relSmash (GTopPair.ofSpace V.Sphere) X

/-- The projection `S(V)⁺ ∧ X → X`. -/
abbrev proj : half V X ⟶ X := RelSmash.proj V.Sphere X

variable {V X}

/-- The point `s ∧ x` of `S(V)⁺ ∧ X`. -/
def pt (s : V.Sphere) (x : X) : half V X := RelSmash.mk (GTopPair.ofSpace V.Sphere) X s x

theorem pt_base (s : V.Sphere) : pt s X.pt = (half V X).pt := RelSmash.mk_pt _

theorem smul_pt (g : G) (s : V.Sphere) (x : X) : g • pt s x = pt (g • s) (g • x) := rfl

theorem continuous_pt {Z : Type*} [TopologicalSpace Z] {s : Z → V.Sphere} {x : Z → X}
    (hs : Continuous s) (hx : Continuous x) : Continuous fun z ↦ pt (s z) (x z) :=
  Continuous.relSmash_mk (E := GTopPair.ofSpace V.Sphere) hs hx

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- Continuity of `z ↦ s(z) ∧ x(z)` in `S^W ∧ X`. -/
theorem continuous_smash_mk {W : Type} [NormedAddCommGroup W] [DistribMulAction G W]
    {Y : PointedGSpace.{u} G} {Z : Type*} [TopologicalSpace Z] {s : Z → OnePoint W} {x : Z → Y}
    (hs : Continuous s) (hx : Continuous x) :
    Continuous fun z ↦ (Smash.mk (s z) (x z) : (suspension W).obj Y) :=
  Collapse.continuous_mk.comp (hs.prodMk hx)

/-- The function `r ↦ min(1, max(0, 2 - 2 r))`. -/
def fade (r : ℝ) : I := projIcc 0 1 zero_le_one (2 - 2 * r)

theorem continuous_fade : Continuous fade := continuous_projIcc.comp (by fun_prop)

theorem fade_of_le {r : ℝ} (h : r ≤ 1 / 2) : fade r = 1 := projIcc_of_right_le _ (by linarith)

theorem fade_of_ge {r : ℝ} (h : 1 ≤ r) : fade r = 0 := projIcc_of_le_left _ (by linarith)

theorem fade_pos {r : ℝ} (h : r < 1) : 0 < (fade r : ℝ) := by
  rw [fade, coe_projIcc]
  exact lt_max_of_lt_right (lt_min one_pos (by linarith))

/-! ### The map to the mapping cone -/

/-- The function `S^V × X → C(S(V)⁺ ∧ X → X)`. -/
def toConeFun (v : OnePoint V) (x : X) : cone (proj V X) :=
  OnePoint.elim v (cone (proj V X)).pt fun v ↦ dirElim v
    (fun s ↦ conePoint (proj V X) (pt s x) (fade (V.gauge v))) ((map (coneIncl (proj V X))).1 x)

theorem toConeFun_infty (x : X) : toConeFun (∞ : OnePoint V) x = (cone (proj V X)).pt := rfl

theorem toConeFun_coe (v : V) (x : X) : toConeFun (v : OnePoint V) x = dirElim v
    (fun s ↦ conePoint (proj V X) (pt s x) (fade (V.gauge v)))
      ((map (coneIncl (proj V X))).1 x) := rfl

theorem toConeFun_of_le {v : V} (h : V.gauge v ≤ 1 / 2) (x : X) :
    toConeFun (v : OnePoint V) x = (map (coneIncl (proj V X))).1 x := by
  rw [toConeFun_coe]
  exact dirElim_eq _ fun s ↦ by rw [fade_of_le h, conePoint_one]; rfl

theorem toConeFun_of_ge {v : V} (h : 1 ≤ V.gauge v) (x : X) :
    toConeFun (v : OnePoint V) x = (cone (proj V X)).pt := by
  have hv : v ≠ 0 := fun h' ↦ by
    rw [h', V.gauge_zero] at h
    exact one_pos.not_ge h
  rw [toConeFun_coe, dirElim_of_ne hv, fade_of_ge h, conePoint_zero]

theorem continuous_toConeFun : Continuous fun p : OnePoint V × X ↦ toConeFun p.1 p.2 := by
  refine continuous_extend_const (t := (cone (proj V X)).pt) ?_ (fun _ ↦ rfl)
    fun x ↦ ⟨1, .of_forall fun x' v hv ↦ toConeFun_of_ge hv.le x'⟩
  refine continuous_dirElim (V := V) (Z := V × X) (v := Prod.fst)
    (Φ := fun p s ↦ conePoint (proj V X) (pt s p.2) (fade (V.gauge p.1)))
    (t := fun p ↦ (map (coneIncl (proj V X))).1 p.2) continuous_fst ?_
    ((map (coneIncl (proj V X))).1.continuous.comp continuous_snd) fun p hp ↦ ?_
  · exact ((continuous_conePoint _).comp
      ((continuous_pt continuous_snd (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fade.comp (V.continuous_gauge.comp
          (continuous_fst.comp continuous_fst))))).continuousOn
  · have h1 : Tendsto (fun p : V × X ↦ V.gauge p.1) (𝓝 p) (𝓝 (V.gauge p.1)) :=
      (V.continuous_gauge.comp continuous_fst).continuousAt
    rw [hp, V.gauge_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds one_half_pos)] with p' hp' s
    rw [fade_of_le hp'.le, conePoint_one]
    rfl

theorem toConeFun_smul (g : G) (v : OnePoint V) (x : X) :
    toConeFun (g • v) (g • x) = g • toConeFun v x := by
  cases v with
  | infty => exact ((cone (proj V X)).smul_pt g).symm
  | coe v =>
    change toConeFun ((g • v : V) : OnePoint V) (g • x) = _
    by_cases hv : v = 0
    · rw [hv, smul_zero, toConeFun_coe, toConeFun_coe, dirElim_zero, dirElim_zero,
        (map (coneIncl (proj V X))).1.map_smul]
    · have hv' : g • v ≠ 0 := (smul_ne_zero_iff_ne g).2 hv
      rw [toConeFun_coe, toConeFun_coe, dirElim_of_ne hv, dirElim_of_ne hv', ComplexRep.gauge_smul,
        dir_smul g v hv, smul_conePoint, smul_pt]

theorem toConeFun_pt (v : OnePoint V) : toConeFun v X.pt = (cone (proj V X)).pt := by
  cases v with
  | infty => rfl
  | coe v =>
    rw [toConeFun_coe, (map (coneIncl (proj V X))).2]
    exact dirElim_eq _ fun s ↦ by rw [pt_base, conePoint_pt]

variable (V X) in
/-- **The map `S^V ∧ X → C(S(V)⁺ ∧ X → X)`**,
`v ∧ x ↦ [v / |v| ∧ x, min(1, 2 - 2 |v|)]` for `|v| ≤ 1`. -/
def toCone : (suspension V).obj X ⟶ cone (proj V X) :=
  Smash.desc onePoint_smul_infty X.smul_pt (cone (proj V X)).smul_pt toConeFun continuous_toConeFun
    toConeFun_smul (fun _ ↦ rfl) toConeFun_pt

theorem toCone_mk (v : OnePoint V) (x : X) :
    (map (toCone V X)).1 (Smash.mk v x) = toConeFun v x := rfl

/-- The composite `X → S^V ∧ X → C(S(V)⁺ ∧ X → X)` is the inclusion. -/
theorem zeroSection_comp_toCone : zeroSection V X ≫ toCone V X = coneIncl (proj V X) :=
  hom_ext_apply fun x ↦ toConeFun_of_le (V := V) (v := 0) (by rw [V.gauge_zero]; norm_num) x

/-! ### The map from the mapping cone -/

variable (V X) in
/-- The map `S(V)⁺ ∧ X → S^V ∧ X`, `s ∧ x ↦ ((1 - t) / t) s ∧ x`. -/
def slice (t : I) : half V X ⟶ (suspension V).obj X :=
  RelSmash.desc (E := GTopPair.ofSpace V.Sphere)
    (fun s x ↦ Smash.mk (homog ((1 - (t : ℝ)) • Sphere.vec s) t) x)
    (continuous_smash_mk (continuous_homog
      ((Sphere.continuous_vec.comp continuous_fst).const_smul (1 - (t : ℝ))) continuous_const
        fun p hp ↦ smul_ne_zero (by linarith) p.1.vec_ne_zero) continuous_snd)
    (fun g s x ↦ by
      refine (congrArg (fun w ↦ (Smash.mk (homog w t) (g • x) : (suspension V).obj X))
        (smul_comm g (1 - (t : ℝ)) s.vec).symm).trans ?_
      rw [homog_smul]
      rfl) (fun _ hs ↦ hs.elim) fun _ ↦ Smash.mk_right _

theorem slice_pt (t : I) (s : V.Sphere) (x : X) : (map (slice V X t)).1 (pt s x) =
    Smash.mk (homog ((1 - (t : ℝ)) • s.vec) t) x := rfl

theorem continuous_slice : Continuous fun p : I × half V X ↦ (map (slice V X p.1)).1 p.2 := by
  refine (RelSmash.continuous_prod_iff (E := GTopPair.ofSpace V.Sphere)).2 ⟨?_, ?_⟩
  · refine continuous_smash_mk (Y := X) (continuous_homog
      (w := fun p : I × (V.Sphere × X) ↦ (1 - (p.1 : ℝ)) • p.2.1.vec) (b := fun p ↦ p.1)
      (Continuous.smul (f := fun p : I × (V.Sphere × X) ↦ 1 - (p.1 : ℝ)) (by fun_prop)
        (Sphere.continuous_vec.comp (continuous_fst.comp continuous_snd))) (by fun_prop)
      fun p hp ↦ smul_ne_zero (by linarith) p.2.1.vec_ne_zero)
        (continuous_snd.comp continuous_snd)
  · exact continuous_const.congr fun t ↦ (map (slice V X t)).2.symm

theorem slice_zero (z : half V X) :
    (map (slice V X 0)).1 z = (map (zeroSection V X)).1 X.pt := by
  rw [(map (zeroSection V X)).2]
  induction z using RelSmash.induction with
  | h s x =>
    refine (slice_pt 0 s x).trans ?_
    rw [homog_of_nonpos (by simp)]
    exact Smash.mk_left _
  | hpt => exact (map (slice V X 0)).2

theorem slice_one (z : half V X) :
    (map (slice V X 1)).1 z = (map (zeroSection V X)).1 ((map (proj V X)).1 z) := by
  induction z using RelSmash.induction with
  | h s x =>
    refine (slice_pt 1 s x).trans ?_
    rw [Icc.coe_one, sub_self, zero_smul, homog_one]
    rfl
  | hpt =>
    rw [(map (slice V X 1)).2, (map (proj V X)).2, (map (zeroSection V X)).2]

theorem slice_base (t : I) :
    (map (slice V X t)).1 (half V X).pt = (map (zeroSection V X)).1 X.pt :=
  (map (slice V X t)).2.trans (map (zeroSection V X)).2.symm

theorem continuous_slice_swap :
    Continuous fun p : half V X × I ↦ (map (slice V X p.2)).1 p.1 :=
  Continuous.comp (g := fun p : I × half V X ↦ (map (slice V X p.1)).1 p.2)
    (f := fun p : half V X × I ↦ (p.2, p.1)) continuous_slice continuous_swap

variable (V X) in
/-- **The map `C(S(V)⁺ ∧ X → X) → S^V ∧ X`**, `[s ∧ x, t] ↦ ((1 - t) / t) s ∧ x`,
`x ↦ 0 ∧ x`. -/
def ofCone : cone (proj V X) ⟶ (suspension V).obj X :=
  MappingCone.desc (half V X).smul_pt (map (proj V X)) (fun z t ↦ (map (slice V X t)).1 z)
    (map (zeroSection V X)).1 slice_zero
    slice_base slice_one continuous_slice_swap (map (zeroSection V X)).1.continuous
    (fun g z t ↦ (map (slice V X t)).1.map_smul g z)
    (map (zeroSection V X)).1.map_smul (map (zeroSection V X)).2

theorem ofCone_conePoint (s : V.Sphere) (x : X) (t : I) :
    (map (ofCone V X)).1 (conePoint (proj V X) (pt s x) t) =
      Smash.mk (homog ((1 - (t : ℝ)) • s.vec) t) x := rfl

theorem coneIncl_comp_ofCone : coneIncl (proj V X) ≫ ofCone V X = zeroSection V X :=
  hom_ext_apply fun _ ↦ rfl

/-! ### The homotopies -/

/-- The factor of `v` in the homotopy from `ofCone ∘ toCone` to the identity. -/
def factor (s : I) (r : ℝ) : ℝ := (1 - (s : ℝ)) * ((1 - (fade r : ℝ)) / max r (1 / 2)) + s

/-- The denominator in the homotopy from `ofCone ∘ toCone` to the identity. -/
def denom (s : I) (r : ℝ) : ℝ := (1 - (s : ℝ)) * fade r + s

theorem le_factor (s : I) (r : ℝ) : (s : ℝ) ≤ factor s r :=
  le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 s.2.2) (div_nonneg (sub_nonneg.2 (fade r).2.2)
    (le_max_of_le_right (by norm_num))))

theorem continuous_factor : Continuous fun p : I × ℝ ↦ factor p.1 p.2 := by
  have h : Continuous fun p : I × ℝ ↦ (fade p.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_fade.comp continuous_snd)
  exact ((continuous_const.sub (by fun_prop)).mul ((continuous_const.sub h).div (by fun_prop)
    fun p ↦ (lt_max_of_lt_right (by norm_num)).ne')).add (by fun_prop)

theorem continuous_denom : Continuous fun p : I × ℝ ↦ denom p.1 p.2 := by
  have h : Continuous fun p : I × ℝ ↦ (fade p.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_fade.comp continuous_snd)
  exact ((continuous_const.sub (by fun_prop)).mul h).add (by fun_prop)

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The homotopy `S^V × I → S^V` from the radial map to the identity. -/
def radial (s : I) (v : OnePoint V) : OnePoint V :=
  OnePoint.elim v ∞ fun v ↦ homog (factor s (V.gauge v) • v) (denom s (V.gauge v))

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem radial_coe (s : I) (v : V) : radial s (v : OnePoint V) =
    homog (factor s (V.gauge v) • v) (denom s (V.gauge v)) := rfl

theorem denom_nonpos {s : I} {r : ℝ} (h : denom s r ≤ 0) : (s : ℝ) = 0 ∧ 1 ≤ r := by
  have h1 : 0 ≤ (1 - (s : ℝ)) * fade r := mul_nonneg (sub_nonneg.2 s.2.2) (fade r).2.1
  have h2 : (s : ℝ) = 0 := le_antisymm (by unfold denom at h; linarith) s.2.1
  refine ⟨h2, not_lt.1 fun h3 ↦ ?_⟩
  have h4 := fade_pos h3
  rw [denom, h2, sub_zero, one_mul, add_zero] at h
  exact h4.not_ge h

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem continuous_radial : Continuous fun p : OnePoint V × I ↦ radial p.2 p.1 := by
  have hr : Continuous fun p : V × I ↦ (p.2, V.gauge p.1) :=
    continuous_snd.prodMk (V.continuous_gauge.comp continuous_fst)
  refine continuous_homog_extend (w := fun p : V × I ↦ factor p.2 (V.gauge p.1) • p.1)
    (b := fun p ↦ denom p.2 (V.gauge p.1)) ((continuous_factor.comp hr).smul continuous_fst)
    (continuous_denom.comp hr) (fun p hp ↦ ?_) (fun p ↦ rfl) (fun _ ↦ rfl) fun s ↦ ⟨1, ?_⟩
  · obtain ⟨h1, h2⟩ := denom_nonpos hp
    refine smul_ne_zero ?_ fun h ↦ ?_
    · rw [factor, h1, fade_of_ge h2]
      simp only [sub_zero, one_mul, Icc.coe_zero, add_zero]
      positivity
    · rw [h, V.gauge_zero] at h2
      exact one_pos.not_ge h2
  · refine .of_forall fun s v hv ↦ ?_
    rw [one_mul, gauge_real_smul, denom, fade_of_ge hv, Icc.coe_zero, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right ((le_factor s _).trans (le_abs_self _)) (V.gauge_nonneg v)

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem radial_smul (g : G) (s : I) (v : OnePoint V) : radial s (g • v) = g • radial s v := by
  cases v with
  | infty => rfl
  | coe v =>
    change radial s ((g • v : V) : OnePoint V) = _
    rw [radial_coe, radial_coe, ComplexRep.gauge_smul, ← homog_smul]
    exact congrArg (homog · _) (smul_comm g _ v).symm

/-- The composite `S^V ∧ X → C(S(V)⁺ ∧ X → X) → S^V ∧ X` is homotopic to the identity. -/
theorem toCone_comp_ofCone : Homotopic (toCone V X ≫ ofCone V X) (𝟙 _) := by
  refine Smash.homotopic_of ((suspension V).obj X).smul_pt
    (fun s v x ↦ (Smash.mk (radial s v) x : (suspension V).obj X))
    (continuous_smash_mk (continuous_radial.comp (by fun_prop :
      Continuous fun p : I × (OnePoint V × X) ↦ (p.2.1, p.1))) (by fun_prop))
    (fun g s v x ↦ by rw [radial_smul]; rfl) (fun _ _ ↦ Smash.mk_left _)
    (fun _ _ ↦ Smash.mk_right _) (fun v x ↦ ?_) fun v x ↦ ?_
  · cases v with
    | infty => exact (Smash.mk_left _).trans (map (ofCone V X)).2.symm
    | coe v =>
      refine Eq.trans ?_ (congrArg (map (ofCone V X)).1 (toConeFun_coe v x)).symm
      have h1 : denom 0 (V.gauge v) = fade (V.gauge v) := by simp [denom]
      rw [radial_coe, h1]
      by_cases hv : v = 0
      · rw [hv, dirElim_zero, smul_zero, V.gauge_zero, fade_of_le (by norm_num), Icc.coe_one,
          homog_one]
        rfl
      · rw [dirElim_of_ne hv, ofCone_conePoint, vec_dir, smul_smul]
        refine congrArg (fun w ↦ (Smash.mk (homog w _) x : (suspension V).obj X))
          (congrArg (· • v) ?_)
        rcases le_total (V.gauge v) (1 / 2) with h | h
        · simp [factor, fade_of_le h]
        · rw [factor, max_eq_left h, Icc.coe_zero, sub_zero, one_mul, add_zero, div_eq_mul_inv]
  · have h : radial 1 v = v := by
      cases v with
      | infty => rfl
      | coe v =>
        rw [radial_coe]
        simp [factor, denom, homog_one]
    exact congrArg (Smash.mk · x) h

/-- The function on the unit interval which corresponds to `ofCone` and `toCone`. -/
def reparam (t : I) : I := projIcc 0 1 zero_le_one ((4 * (t : ℝ) - 2) / max (t : ℝ) (1 / 4))

theorem continuous_reparam : Continuous reparam :=
  continuous_projIcc.comp (Continuous.div (by fun_prop) (by fun_prop)
    fun p ↦ (lt_max_of_lt_right (by norm_num)).ne')

theorem reparam_zero : reparam 0 = 0 := projIcc_of_le_left _ (by norm_num)

theorem reparam_one : reparam 1 = 1 := projIcc_of_right_le _ (by norm_num)

theorem fade_eq_reparam {t : I} (ht : 0 < (t : ℝ)) : fade ((t : ℝ)⁻¹ * (1 - t)) = reparam t := by
  rcases le_total (1 / 4) (t : ℝ) with h | h
  · rw [fade, reparam, max_eq_left h]
    congr 1
    field_simp
    ring
  · rw [reparam, projIcc_of_le_left _
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
    refine fade_of_ge ?_
    rw [← div_eq_inv_mul, le_div_iff₀ ht]
    linarith

/-- The interpolation between `reparam` and the identity. -/
def mix (s t : I) : I := ⟨(1 - (s : ℝ)) * reparam t + s * t, add_nonneg
  (mul_nonneg (sub_nonneg.2 s.2.2) (reparam t).2.1) (mul_nonneg s.2.1 t.2.1), by
    nlinarith [mul_le_mul_of_nonneg_left (reparam t).2.2 (sub_nonneg.2 s.2.2),
      mul_le_mul_of_nonneg_left t.2.2 s.2.1]⟩

theorem continuous_mix : Continuous fun p : I × I ↦ mix p.1 p.2 := by
  have h : Continuous fun p : I × I ↦ (reparam p.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_reparam.comp continuous_snd)
  exact (((continuous_const.sub (by fun_prop)).mul h).add (by fun_prop)).subtype_mk _

/-- The composite `C(S(V)⁺ ∧ X → X) → S^V ∧ X → C(S(V)⁺ ∧ X → X)` is homotopic to the identity. -/
theorem ofCone_comp_toCone : Homotopic (ofCone V X ≫ toCone V X) (𝟙 _) := by
  refine cone_homotopic_of (proj V X) (fun s z t ↦ conePoint _ z (mix s t))
    (fun s x ↦ (map (coneIncl (proj V X))).1 x) ?_
    ((map (coneIncl (proj V X))).1.continuous.comp continuous_snd)
    (fun g s z t ↦ (smul_conePoint _ g z _).symm)
    (fun g s x ↦ (map (coneIncl (proj V X))).1.map_smul g x)
    (fun s ↦ (map (coneIncl (proj V X))).2) (fun s z ↦ ?_) (fun s t ↦ conePoint_pt _ _)
    (fun s z ↦ ?_) (fun z t ↦ ?_) (fun z t ↦ ?_)
    (fun x ↦ (congrArg (fun f ↦ (PointedGSpace.map f).1 x)
      (zeroSection_comp_toCone (V := V) (X := X))).symm)
    fun x ↦ rfl
  · exact (continuous_conePoint _).comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_mix.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  · refine Eq.trans (congrArg (conePoint _ z) (Subtype.ext ?_)) (conePoint_zero _ z)
    simp [mix, reparam_zero]
  · refine Eq.trans (congrArg (conePoint _ z) (Subtype.ext ?_)) (conePoint_one _ z)
    simp [mix, reparam_one]
  · have hm : mix 0 t = reparam t := Subtype.ext (by simp [mix])
    rw [hm]
    induction z using RelSmash.induction with
    | h s x =>
      refine Eq.trans ?_ (congrArg (map (toCone V X)).1 (ofCone_conePoint s x t)).symm
      rw [toCone_mk]
      rcases t.2.1.eq_or_lt with h | h
      · rw [homog_of_nonpos h.symm.le, toConeFun_infty, show t = 0 from Subtype.ext h.symm,
          reparam_zero, conePoint_zero]
      · rw [homog_of_pos h, toConeFun_coe, smul_smul]
        rcases t.2.2.eq_or_lt with h1 | h1
        · rw [h1, sub_self, mul_zero, zero_smul, dirElim_zero, show t = 1 from Subtype.ext h1,
            reparam_one, conePoint_one]
          rfl
        · have h2 : 0 < (t : ℝ)⁻¹ * (1 - t) := mul_pos (inv_pos.2 h) (sub_pos.2 h1)
          rw [dirElim_of_ne (smul_ne_zero h2.ne' s.vec_ne_zero), gauge_real_smul, s.gauge_vec,
            mul_one, abs_of_pos h2, fade_eq_reparam h, dir_real_smul h2 _ s.vec_ne_zero, dir_vec]
          rfl
    | hpt =>
      rw [conePoint_pt, conePoint_pt]
      exact (map (ofCone V X ≫ toCone V X)).2.symm
  · exact congrArg (conePoint _ z) (Subtype.ext (by simp [mix]))

/-! ### The map `S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X` -/

variable (V X) in
/-- **The map `S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X`** of the cofibre sequence. -/
def boundary : (suspension V).obj X ⟶ (suspension (TrivialRep G 1)).obj (half V X) :=
  toCone V X ≫ coneToLine (proj V X)

theorem boundary_mk (v : V) (x : X) : (map (boundary V X)).1 (Smash.mk (v : OnePoint V) x) =
    dirElim v (fun s ↦ (Smash.mk (lineCoord G (fade (V.gauge v))) (pt s x) :
      (suspension (TrivialRep G 1)).obj (half V X)))
        ((suspension (TrivialRep G 1)).obj (half V X)).pt :=
  (apply_dirElim (map (coneToLine (proj V X))).1 v
    (fun s ↦ conePoint (proj V X) (pt s x) (fade (V.gauge v)))
      ((map (coneIncl (proj V X))).1 x)).trans rfl

variable (V) in
/-- The maps `S^V ∧ X → C(S(V)⁺ ∧ X → X)` are natural in `X`. -/
theorem toCone_naturality {Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    (suspension V).map f ≫ toCone V Y = toCone V X ≫ coneMap (proj V X) (proj V Y)
      (RelSmash.map (𝟙 _) f) f (RelSmash.proj_naturality V.Sphere f) := by
  refine Smash.map_ext fun v x ↦ ?_
  cases v with
  | infty => exact (PointedGSpace.map (coneMap (proj V X) (proj V Y)
      (RelSmash.map (𝟙 _) f) f (RelSmash.proj_naturality V.Sphere f))).2.symm
  | coe v =>
    refine Eq.trans ?_ (apply_dirElim (PointedGSpace.map (coneMap (proj V X) (proj V Y)
      (RelSmash.map (𝟙 _) f) f (RelSmash.proj_naturality V.Sphere f))).1 v
        (fun s ↦ conePoint (proj V X) (pt s x) (fade (V.gauge v)))
          ((PointedGSpace.map (coneIncl (proj V X))).1 x)).symm
    rfl

variable (V) in
/-- The maps `S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X` are natural in `X`. -/
theorem boundary_naturality {Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    (suspension V).map f ≫ boundary V Y =
      boundary V X ≫ (suspension (TrivialRep G 1)).map (RelSmash.map (𝟙 _) f) := by
  rw [boundary, ← Category.assoc, toCone_naturality, Category.assoc, coneMap_comp_coneToLine,
    ← Category.assoc]
  rfl

end SphereCofibre

end TopComb
