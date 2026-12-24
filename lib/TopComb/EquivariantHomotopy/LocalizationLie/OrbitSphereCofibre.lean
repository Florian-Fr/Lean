module

public import TopComb.EquivariantHomotopy.LocalizationLie.OrbitSphere
public import TopComb.EquivariantHomotopy.StableCohomotopy.SphereCofibre

/-!
# The cofibre sequence `S(V)⁺ ∧ X → X → S^V ∧ X` for compact groups

Let `V` be a continuous complex representation of a compact group `G` with unit sphere `S(V)` with
respect to the invariant norm `TopComb.ComplexRep.orbitGauge`, and let `X` be a pointed `G`-space.
The mapping cone of the projection `S(V)⁺ ∧ X → X` is homotopy equivalent to `S^V ∧ X`, by inverse
equivalences

* `OrbitSphereCofibre.toCone : S^V ∧ X → C(S(V)⁺ ∧ X → X)`,
  `v ∧ x ↦ [v / |v| ∧ x, min(1, 2 - 2 |v|)]` for `|v| ≤ 1`, and `v ∧ x ↦ pt` for `|v| ≥ 1`;
* `OrbitSphereCofibre.ofCone : C(S(V)⁺ ∧ X → X) → S^V ∧ X`, `[s ∧ x, t] ↦ ((1 - t) / t) s ∧ x`,
  `x ↦ 0 ∧ x`.

Under these the zero section `X → S^V ∧ X` corresponds to the inclusion of `X` in the mapping cone.
The composite of `toCone` with the map which collapses `X` is the map
`OrbitSphereCofibre.boundary : S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti OnePoint Filter

universe u v w

namespace TopComb

open PointedGSpace ComplexRep SphereCofibre

namespace OrbitSphereCofibre

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] (V : ComplexRep G)
  [ContinuousSMul G V] (X : PointedGSpace.{u} G)

/-- The space `S(V)⁺ ∧ X`. -/
abbrev half : PointedGSpace.{u} G := relSmash (GTopPair.ofSpace V.OrbitSphere) X

/-- The projection `S(V)⁺ ∧ X → X`. -/
abbrev proj : half V X ⟶ X := RelSmash.proj V.OrbitSphere X

variable {V X}

/-- The point `s ∧ x` of `S(V)⁺ ∧ X`. -/
def pt (s : V.OrbitSphere) (x : X) : half V X := RelSmash.mk (GTopPair.ofSpace V.OrbitSphere) X s x

/-- The points `s ∧ pt` are the base point. -/
theorem pt_base (s : V.OrbitSphere) : pt s X.pt = (half V X).pt := RelSmash.mk_pt _

/-- The action on the points `s ∧ x`. -/
theorem smul_pt (g : G) (s : V.OrbitSphere) (x : X) : g • pt s x = pt (g • s) (g • x) := rfl

/-- Continuity of `z ↦ s(z) ∧ x(z)` in `S(V)⁺ ∧ X`. -/
theorem continuous_pt {Z : Type*} [TopologicalSpace Z] {s : Z → V.OrbitSphere} {x : Z → X}
    (hs : Continuous s) (hx : Continuous x) : Continuous fun z ↦ pt (s z) (x z) :=
  Continuous.relSmash_mk (E := GTopPair.ofSpace V.OrbitSphere) hs hx

/-! ### The map to the mapping cone -/

/-- The function `S^V × X → C(S(V)⁺ ∧ X → X)`. -/
def toConeFun (v : OnePoint V) (x : X) : cone (proj V X) :=
  OnePoint.elim v (cone (proj V X)).pt fun v ↦ orbitDirElim v
    (fun s ↦ conePoint (proj V X) (pt s x) (fade (V.orbitGauge v)))
      ((map (coneIncl (proj V X))).1 x)

/-- The value for `v = ∞`. -/
theorem toConeFun_infty (x : X) : toConeFun (∞ : OnePoint V) x = (cone (proj V X)).pt := rfl

/-- The value for a vector `v`. -/
theorem toConeFun_coe (v : V) (x : X) : toConeFun (v : OnePoint V) x = orbitDirElim v
    (fun s ↦ conePoint (proj V X) (pt s x) (fade (V.orbitGauge v)))
      ((map (coneIncl (proj V X))).1 x) := rfl

/-- The value for `|v| ≤ 1 / 2`. -/
theorem toConeFun_of_le {v : V} (h : V.orbitGauge v ≤ 1 / 2) (x : X) :
    toConeFun (v : OnePoint V) x = (map (coneIncl (proj V X))).1 x := by
  rw [toConeFun_coe]
  exact orbitDirElim_eq _ fun s ↦ by rw [fade_of_le h, conePoint_one]; rfl

/-- The value for `|v| ≥ 1`. -/
theorem toConeFun_of_ge {v : V} (h : 1 ≤ V.orbitGauge v) (x : X) :
    toConeFun (v : OnePoint V) x = (cone (proj V X)).pt := by
  have hv : v ≠ 0 := fun h' ↦ by
    rw [h', V.orbitGauge_zero] at h
    exact one_pos.not_ge h
  rw [toConeFun_coe, orbitDirElim_of_ne hv, fade_of_ge h, conePoint_zero]

/-- The function is continuous. -/
theorem continuous_toConeFun : Continuous fun p : OnePoint V × X ↦ toConeFun p.1 p.2 := by
  refine continuous_extend_const_orbitGauge (t := (cone (proj V X)).pt) ?_ (fun _ ↦ rfl)
    fun x ↦ ⟨1, .of_forall fun x' v hv ↦ toConeFun_of_ge hv.le x'⟩
  refine continuous_orbitDirElim (V := V) (Z := V × X) (v := Prod.fst)
    (Φ := fun p s ↦ conePoint (proj V X) (pt s p.2) (fade (V.orbitGauge p.1)))
    (t := fun p ↦ (map (coneIncl (proj V X))).1 p.2) continuous_fst ?_
    ((map (coneIncl (proj V X))).1.continuous.comp continuous_snd) fun p hp ↦ ?_
  · exact ((continuous_conePoint _).comp
      ((continuous_pt continuous_snd (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fade.comp (V.continuous_orbitGauge.comp
          (continuous_fst.comp continuous_fst))))).continuousOn
  · have h1 : Tendsto (fun p : V × X ↦ V.orbitGauge p.1) (𝓝 p) (𝓝 (V.orbitGauge p.1)) :=
      (V.continuous_orbitGauge.comp continuous_fst).continuousAt
    rw [hp, V.orbitGauge_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds one_half_pos)] with p' hp' s
    rw [fade_of_le hp'.le, conePoint_one]
    rfl

/-- The function is equivariant. -/
theorem toConeFun_smul (g : G) (v : OnePoint V) (x : X) :
    toConeFun (g • v) (g • x) = g • toConeFun v x := by
  cases v with
  | infty => exact ((cone (proj V X)).smul_pt g).symm
  | coe v =>
    change toConeFun ((g • v : V) : OnePoint V) (g • x) = _
    by_cases hv : v = 0
    · rw [hv, smul_zero, toConeFun_coe, toConeFun_coe, orbitDirElim_zero, orbitDirElim_zero,
        (map (coneIncl (proj V X))).1.map_smul]
    · have hv' : g • v ≠ 0 := (smul_ne_zero_iff_ne g).2 hv
      rw [toConeFun_coe, toConeFun_coe, orbitDirElim_of_ne hv, orbitDirElim_of_ne hv',
        ComplexRep.orbitGauge_smul,
        orbitDir_smul g v hv, smul_conePoint, smul_pt]

/-- The base point of `X` is mapped to the base point. -/
theorem toConeFun_pt (v : OnePoint V) : toConeFun v X.pt = (cone (proj V X)).pt := by
  cases v with
  | infty => rfl
  | coe v =>
    rw [toConeFun_coe, (map (coneIncl (proj V X))).2]
    exact orbitDirElim_eq _ fun s ↦ by rw [pt_base, conePoint_pt]

variable (V X) in
/-- **The map `S^V ∧ X → C(S(V)⁺ ∧ X → X)`**,
`v ∧ x ↦ [v / |v| ∧ x, min(1, 2 - 2 |v|)]` for `|v| ≤ 1`. -/
def toCone : (suspension V).obj X ⟶ cone (proj V X) :=
  Smash.desc onePoint_smul_infty X.smul_pt (cone (proj V X)).smul_pt toConeFun continuous_toConeFun
    toConeFun_smul (fun _ ↦ rfl) toConeFun_pt

/-- The value at `v ∧ x`. -/
theorem toCone_mk (v : OnePoint V) (x : X) :
    (map (toCone V X)).1 (Smash.mk v x) = toConeFun v x := rfl

/-- The composite `X → S^V ∧ X → C(S(V)⁺ ∧ X → X)` is the inclusion. -/
theorem zeroSection_comp_toCone : zeroSection V X ≫ toCone V X = coneIncl (proj V X) :=
  hom_ext_apply fun x ↦ toConeFun_of_le (V := V) (v := 0) (by rw [V.orbitGauge_zero]; norm_num) x

/-! ### The map from the mapping cone -/

variable (V X) in
/-- The map `S(V)⁺ ∧ X → S^V ∧ X`, `s ∧ x ↦ ((1 - t) / t) s ∧ x`. -/
def slice (t : I) : half V X ⟶ (suspension V).obj X :=
  RelSmash.desc (E := GTopPair.ofSpace V.OrbitSphere)
    (fun s x ↦ Smash.mk (homog ((1 - (t : ℝ)) • OrbitSphere.vec s) t) x)
    (continuous_smash_mk (continuous_homog_orbitGauge
      ((OrbitSphere.continuous_vec.comp continuous_fst).const_smul (1 - (t : ℝ))) continuous_const
        fun p hp ↦ smul_ne_zero (by linarith) p.1.vec_ne_zero) continuous_snd)
    (fun g s x ↦ by
      refine (congrArg (fun w ↦ (Smash.mk (homog w t) (g • x) : (suspension V).obj X))
        (smul_comm g (1 - (t : ℝ)) s.vec).symm).trans ?_
      rw [homog_smul]
      rfl) (fun _ hs ↦ hs.elim) fun _ ↦ Smash.mk_right _

/-- The value at `s ∧ x`. -/
theorem slice_pt (t : I) (s : V.OrbitSphere) (x : X) : (map (slice V X t)).1 (pt s x) =
    Smash.mk (homog ((1 - (t : ℝ)) • s.vec) t) x := rfl

/-- The maps form a homotopy. -/
theorem continuous_slice : Continuous fun p : I × half V X ↦ (map (slice V X p.1)).1 p.2 := by
  refine (RelSmash.continuous_prod_iff (E := GTopPair.ofSpace V.OrbitSphere)).2 ⟨?_, ?_⟩
  · refine continuous_smash_mk (Y := X) (continuous_homog_orbitGauge
      (w := fun p : I × (V.OrbitSphere × X) ↦ (1 - (p.1 : ℝ)) • p.2.1.vec) (b := fun p ↦ p.1)
      (Continuous.smul (f := fun p : I × (V.OrbitSphere × X) ↦ 1 - (p.1 : ℝ)) (by fun_prop)
        (OrbitSphere.continuous_vec.comp (continuous_fst.comp continuous_snd))) (by fun_prop)
      fun p hp ↦ smul_ne_zero (by linarith) p.2.1.vec_ne_zero)
        (continuous_snd.comp continuous_snd)
  · exact continuous_const.congr fun t ↦ (map (slice V X t)).2.symm

/-- The map for `t = 0` is constant. -/
theorem slice_zero (z : half V X) :
    (map (slice V X 0)).1 z = (map (zeroSection V X)).1 X.pt := by
  rw [(map (zeroSection V X)).2]
  induction z using RelSmash.induction with
  | h s x =>
    refine (slice_pt 0 s x).trans ?_
    rw [homog_of_nonpos (by simp)]
    exact Smash.mk_left _
  | hpt => exact (map (slice V X 0)).2

/-- The map for `t = 1` is the projection to `X` followed by the zero section. -/
theorem slice_one (z : half V X) :
    (map (slice V X 1)).1 z = (map (zeroSection V X)).1 ((map (proj V X)).1 z) := by
  induction z using RelSmash.induction with
  | h s x =>
    refine (slice_pt 1 s x).trans ?_
    rw [Icc.coe_one, sub_self, zero_smul, homog_one]
    rfl
  | hpt =>
    rw [(map (slice V X 1)).2, (map (proj V X)).2, (map (zeroSection V X)).2]

/-- The value at the base point. -/
theorem slice_base (t : I) :
    (map (slice V X t)).1 (half V X).pt = (map (zeroSection V X)).1 X.pt :=
  (map (slice V X t)).2.trans (map (zeroSection V X)).2.symm

/-- The maps form a homotopy, with the order of the factors exchanged. -/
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

/-- The value at the point `[s ∧ x, t]` of the mapping cone. -/
theorem ofCone_conePoint (s : V.OrbitSphere) (x : X) (t : I) :
    (map (ofCone V X)).1 (conePoint (proj V X) (pt s x) t) =
      Smash.mk (homog ((1 - (t : ℝ)) • s.vec) t) x := rfl

/-- The composite `X → C(S(V)⁺ ∧ X → X) → S^V ∧ X` is the zero section. -/
theorem coneIncl_comp_ofCone : coneIncl (proj V X) ≫ ofCone V X = zeroSection V X :=
  hom_ext_apply fun _ ↦ rfl

/-! ### The homotopies -/

/-- The homotopy `S^V × I → S^V` from the radial map to the identity. -/
def radial (s : I) (v : OnePoint V) : OnePoint V :=
  OnePoint.elim v ∞ fun v ↦ homog (factor s (V.orbitGauge v) • v) (denom s (V.orbitGauge v))

/-- The value for a vector `v`. -/
theorem radial_coe (s : I) (v : V) : radial s (v : OnePoint V) =
    homog (factor s (V.orbitGauge v) • v) (denom s (V.orbitGauge v)) := rfl

/-- The homotopy is continuous. -/
theorem continuous_radial : Continuous fun p : OnePoint V × I ↦ radial p.2 p.1 := by
  have hr : Continuous fun p : V × I ↦ (p.2, V.orbitGauge p.1) :=
    continuous_snd.prodMk (V.continuous_orbitGauge.comp continuous_fst)
  refine continuous_homog_extend_orbitGauge (w := fun p : V × I ↦ factor p.2 (V.orbitGauge p.1) •
    p.1)
    (b := fun p ↦ denom p.2 (V.orbitGauge p.1)) ((continuous_factor.comp hr).smul continuous_fst)
    (continuous_denom.comp hr) (fun p hp ↦ ?_) (fun p ↦ rfl) (fun _ ↦ rfl) fun s ↦ ⟨1, ?_⟩
  · obtain ⟨h1, h2⟩ := denom_nonpos hp
    refine smul_ne_zero ?_ fun h ↦ ?_
    · rw [factor, h1, fade_of_ge h2]
      simp only [sub_zero, one_mul, Icc.coe_zero, add_zero]
      positivity
    · rw [h, V.orbitGauge_zero] at h2
      exact one_pos.not_ge h2
  · refine .of_forall fun s v hv ↦ ?_
    rw [one_mul, orbitGauge_real_smul, denom, fade_of_ge hv, Icc.coe_zero, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right ((le_factor s _).trans (le_abs_self _)) (V.orbitGauge_nonneg v)

/-- The homotopy is equivariant. -/
theorem radial_smul (g : G) (s : I) (v : OnePoint V) : radial s (g • v) = g • radial s v := by
  cases v with
  | infty => rfl
  | coe v =>
    change radial s ((g • v : V) : OnePoint V) = _
    rw [radial_coe, radial_coe, ComplexRep.orbitGauge_smul, ← homog_smul]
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
      have h1 : denom 0 (V.orbitGauge v) = fade (V.orbitGauge v) := by simp [denom]
      rw [radial_coe, h1]
      by_cases hv : v = 0
      · rw [hv, orbitDirElim_zero, smul_zero, V.orbitGauge_zero, fade_of_le (by norm_num),
          Icc.coe_one,
          homog_one]
        rfl
      · rw [orbitDirElim_of_ne hv, ofCone_conePoint, vec_orbitDir, smul_smul]
        refine congrArg (fun w ↦ (Smash.mk (homog w _) x : (suspension V).obj X))
          (congrArg (· • v) ?_)
        rcases le_total (V.orbitGauge v) (1 / 2) with h | h
        · simp [factor, fade_of_le h]
        · rw [factor, max_eq_left h, Icc.coe_zero, sub_zero, one_mul, add_zero, div_eq_mul_inv]
  · have h : radial 1 v = v := by
      cases v with
      | infty => rfl
      | coe v =>
        rw [radial_coe]
        simp [factor, denom, homog_one]
    exact congrArg (Smash.mk · x) h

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
        · rw [h1, sub_self, mul_zero, zero_smul, orbitDirElim_zero, show t = 1 from Subtype.ext h1,
            reparam_one, conePoint_one]
          rfl
        · have h2 : 0 < (t : ℝ)⁻¹ * (1 - t) := mul_pos (inv_pos.2 h) (sub_pos.2 h1)
          rw [orbitDirElim_of_ne (smul_ne_zero h2.ne' s.vec_ne_zero), orbitGauge_real_smul,
            s.orbitGauge_vec,
            mul_one, abs_of_pos h2, fade_eq_reparam h, orbitDir_real_smul h2 _ s.vec_ne_zero,
              orbitDir_vec]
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

/-- The value at `v ∧ x`. -/
theorem boundary_mk (v : V) (x : X) : (map (boundary V X)).1 (Smash.mk (v : OnePoint V) x) =
    orbitDirElim v (fun s ↦ (Smash.mk (lineCoord G (fade (V.orbitGauge v))) (pt s x) :
      (suspension (TrivialRep G 1)).obj (half V X)))
        ((suspension (TrivialRep G 1)).obj (half V X)).pt :=
  (apply_orbitDirElim (map (coneToLine (proj V X))).1 v
    (fun s ↦ conePoint (proj V X) (pt s x) (fade (V.orbitGauge v)))
      ((map (coneIncl (proj V X))).1 x)).trans rfl

variable (V) in
/-- The maps `S^V ∧ X → C(S(V)⁺ ∧ X → X)` are natural in `X`. -/
theorem toCone_naturality {Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    (suspension V).map f ≫ toCone V Y = toCone V X ≫ coneMap (proj V X) (proj V Y)
      (RelSmash.map (𝟙 _) f) f (RelSmash.proj_naturality V.OrbitSphere f) := by
  refine Smash.map_ext fun v x ↦ ?_
  cases v with
  | infty => exact (PointedGSpace.map (coneMap (proj V X) (proj V Y)
      (RelSmash.map (𝟙 _) f) f (RelSmash.proj_naturality V.OrbitSphere f))).2.symm
  | coe v =>
    refine Eq.trans ?_ (apply_orbitDirElim (PointedGSpace.map (coneMap (proj V X) (proj V Y)
      (RelSmash.map (𝟙 _) f) f (RelSmash.proj_naturality V.OrbitSphere f))).1 v
        (fun s ↦ conePoint (proj V X) (pt s x) (fade (V.orbitGauge v)))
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

end OrbitSphereCofibre

end TopComb
