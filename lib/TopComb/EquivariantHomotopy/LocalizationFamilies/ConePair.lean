module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.ConeSequence

/-!
# The pair `(E * pt, E)` and the triangle `E⁺ ∧ X → X → (E₁, E₂) ∧ X`

Let `E` be a classifying space for a family `𝔉` of subgroups. The join `E * pt` is a cone on `E`, so
it is a classifying space for the family of all subgroups, and `(E * pt, E)` is a pair of
classifying spaces `(E𝔉_∞, E𝔉)` in the sense of T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, pp. 150 and 194.

* `conePair E`: the pair `(E * pt, E)`; `isFamilyPair_conePair`;
* `ConePair.toCone`, `ConePair.ofCone`: inverse homotopy equivalences between `(E * pt, E) ∧ X` and
  the mapping cone of the projection `E⁺ ∧ X → X`; under these `x ↦ pt ∧ x` corresponds to the
  inclusion of `X` in the mapping cone;
* `StableHomologyTheory.exact_proj_point`, `exact_point_familyBoundary`,
  `exact_familyBoundary_lineProj`: for a pair of classifying spaces `E = (E₁, E₂)` for the families
  `𝔉_∞` and `𝔉`, and a fixed point `e` of `E₁`, the sequence
  `h_a(E₂⁺ ∧ X) → h_a(X) → h_a(E ∧ X) → h_a(S¹ ∧ E₂⁺ ∧ X) → h_a(S¹ ∧ X)` is exact.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

open PointedGSpace

/-! ### Classifying spaces for the family of all subgroups -/

/-- A `G`-space which is `G`-contractible to a fixed point is a classifying space for each family
which contains the group `G`. -/
theorem isFamilyClassifying_of_contractible {G : Type u} [Group G] [TopologicalSpace G]
    {𝔉 : Set (Subgroup G)} (h : ⊤ ∈ 𝔉) {E : Type u} [TopologicalSpace E] [MulAction G E] (e : E)
    (he : ∀ g : G, g • e = e) (H : EquivariantHomotopic (EquivariantMap.constOfFixed G E e he)
      (EquivariantMap.id G E)) : IsFamilyClassifying 𝔉 E := by
  obtain ⟨x, hx, hc⟩ := exists_equivariantHomotopic_const h
  exact ⟨⟨EquivariantMap.constOfFixed G E x hx, EquivariantMap.constOfFixed G _ e he, H, hc.symm⟩⟩

section Pair

variable {G : Type u} [Group G] [TopologicalSpace G] (E : Type u)
  [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]

/-- **The pair `(E * pt, E)`** of the join of `E` with a point. -/
def conePair : GTopPair G where
  carrier := MilnorJoinPair E PUnit.{u + 1}
  sub := joinLeft G E PUnit.{u + 1}

/-- The cone point of `E * pt`. -/
def conePair.apex : (conePair (G := G) E).carrier := joinInr G E PUnit.{u + 1} PUnit.unit

theorem conePair.smul_apex (g : G) : g • conePair.apex (G := G) E = conePair.apex E :=
  ((joinInr G E PUnit.{u + 1}).map_smul g PUnit.unit).symm

variable {E}

namespace conePair

/-- The coordinate `t` of a point `(1 - t) e + t pt`. -/
def height (z : (conePair (G := G) E).carrier) : ℝ :=
  (z : MilnorJoinPair E PUnit.{u + 1}).weight true

/-- The coordinate `e` of a point `(1 - t) e + t pt` with `t < 1`. -/
def base (z : (conePair (G := G) E).carrier) (h : 0 < 1 - height z) : E :=
  MilnorJoinPair.fst (z : MilnorJoinPair E PUnit.{u + 1}) h

theorem continuous_height : Continuous (height (G := G) (E := E)) :=
  IndexedMilnorJoin.continuous_weight true

theorem height_nonneg (z : (conePair (G := G) E).carrier) : 0 ≤ height z := z.nonneg true

theorem height_le_one (z : (conePair (G := G) E).carrier) : height z ≤ 1 := weight_true_le_one z

theorem continuous_base :
    Continuous fun z : {z : (conePair (G := G) E).carrier // 0 < 1 - height z} ↦ base z.1 z.2 :=
  MilnorJoinPair.continuous_fst

/-- Continuity of the coordinate in `E` along a continuous family of points. -/
theorem continuous_base_comp {W : Type*} [TopologicalSpace W]
    {z : W → (conePair (G := G) E).carrier} (hz : Continuous z)
    (h : ∀ w, 0 < 1 - height (z w)) : Continuous fun w ↦ base (z w) (h w) :=
  continuous_base.comp (hz.subtype_mk h)

theorem height_smul (g : G) (z : (conePair (G := G) E).carrier) : height (g • z) = height z := rfl

theorem base_smul (g : G) (z : (conePair (G := G) E).carrier) (h) :
    base (g • z) h = g • base z h := rfl

/-- The point `(1 - t) e + t pt`, where `e` has to be given only for `t < 1`. -/
def mk (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (e : 0 < 1 - t → E) : (conePair (G := G) E).carrier :=
  MilnorJoinPair.pair t h0 h1 e fun _ ↦ PUnit.unit

theorem ext {z z' : (conePair (G := G) E).carrier} (h : height z = height z')
    (hb : ∀ h h', base z h = base z' h') : z = z' :=
  MilnorJoinPair.ext' h hb fun _ _ ↦ rfl

theorem height_mk (t : ℝ) (h0 h1) (e : 0 < 1 - t → E) : height (mk (G := G) t h0 h1 e) = t := rfl

theorem base_mk (t : ℝ) (h0 h1) (e : 0 < 1 - t → E) (h) : base (mk (G := G) t h0 h1 e) h = e h :=
  rfl

theorem height_apex : height (apex (G := G) E) = 1 := rfl

theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {t : Z → ℝ} {h0 : ∀ z, 0 ≤ t z}
    {h1 : ∀ z, t z ≤ 1} {e : ∀ z, 0 < 1 - t z → E} (ht : Continuous t)
    (he : Continuous fun z : {z // 0 < 1 - t z} ↦ e z.1 z.2) :
    Continuous fun z ↦ mk (G := G) (t z) (h0 z) (h1 z) (e z) :=
  MilnorJoinPair.continuous_pair ht he continuous_const

theorem mem_sub_iff {z : (conePair (G := G) E).carrier} :
    z ∈ (conePair (G := G) E).sub ↔ height z = 0 := Iff.rfl

end conePair

variable (G E) in
theorem isGCofibration_conePair :
    IsGCofibration G ((conePair (G := G) E).sub : Set (conePair (G := G) E).carrier) :=
  isGCofibration_joinLeft G _ _

open conePair in
/-- The cone `E * pt` has a contraction through `G`-maps to its apex: the coordinate `t` is moved to
`t + s (1 - t)`. -/
theorem conePair.exists_contraction :
    ∃ K : C(I × (conePair (G := G) E).carrier, (conePair (G := G) E).carrier),
      (∀ z, K (0, z) = apex E) ∧ (∀ z, K (1, z) = z) ∧
        ∀ t (g : G) z, K (t, g • z) = g • K (t, z) := by
  let r : I × (conePair (G := G) E).carrier → ℝ := fun p ↦
    height p.2 + (1 - (p.1 : ℝ)) * (1 - height p.2)
  have hr0 : ∀ p, 0 ≤ r p := fun p ↦ add_nonneg (height_nonneg _)
    (mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_nonneg.2 (height_le_one _)))
  have hr1 : ∀ p, r p ≤ 1 := fun p ↦ by
    have h1 := height_le_one p.2
    have h2 := p.1.2.1
    simp only [r]
    nlinarith
  have hr : ∀ p, 0 < 1 - r p → 0 < 1 - height p.2 := fun p h ↦ by
    have h1 := height_le_one p.2
    refine (sub_nonneg.2 h1).lt_of_ne fun h2 ↦ ?_
    simp only [r, ← h2, mul_zero, add_zero] at h
    linarith
  have hh : Continuous fun p : I × (conePair (G := G) E).carrier ↦ height p.2 :=
    continuous_height.comp continuous_snd
  have hrc : Continuous r := hh.add ((continuous_const.sub (continuous_subtype_val.comp
    continuous_fst)).mul (continuous_const.sub hh))
  let K : I × (conePair (G := G) E).carrier → (conePair (G := G) E).carrier := fun p ↦
    mk (r p) (hr0 p) (hr1 p) fun h ↦ base p.2 (hr p h)
  have hK : Continuous K := continuous_mk hrc
    (continuous_base_comp (continuous_snd.comp continuous_subtype_val) fun p ↦ hr p.1 p.2)
  have hK0 : ∀ z, K (0, z) = apex E := fun z ↦ by
    have h1 : r (0, z) = 1 := by
      change height z + (1 - ((0 : I) : ℝ)) * (1 - height z) = 1
      rw [Icc.coe_zero]
      ring
    refine ext h1 fun h _ ↦ absurd h ?_
    change ¬ 0 < 1 - r (0, z)
    rw [h1, sub_self]
    exact lt_irrefl _
  have hK1 : ∀ z, K (1, z) = z := fun z ↦ by
    refine ext ?_ fun _ _ ↦ rfl
    change height z + (1 - ((1 : I) : ℝ)) * (1 - height z) = height z
    rw [Icc.coe_one, sub_self, zero_mul, add_zero]
  have hKG : ∀ t (g : G) z, K (t, g • z) = g • K (t, z) := fun t g z ↦
    ext (z := K (t, g • z)) (z' := g • K (t, z)) rfl fun _ _ ↦ rfl
  exact ⟨⟨K, hK⟩, hK0, hK1, hKG⟩

/-- **`(E * pt, E)` is a pair of classifying spaces `(E𝔉_∞, E𝔉)`** if `E` is a classifying space
for the family `𝔉`; here `𝔉_∞` is the family of all subgroups. -/
theorem isFamilyPair_conePair {𝔉 : Set (Subgroup G)} (hE : IsFamilyClassifying 𝔉 E) :
    IsFamilyPair univ 𝔉 (conePair (G := G) E) := by
  refine .of_isGCofibration ?_ (hE.of_equiv (joinLeftEquiv G E _)) (isGCofibration_conePair G E)
  obtain ⟨K, hK0, hK1, hKG⟩ := conePair.exists_contraction (G := G) (E := E)
  exact isFamilyClassifying_of_contractible (mem_univ _) (conePair.apex E) (conePair.smul_apex E)
    ⟨⟨⟨K, hK0, hK1⟩, hKG⟩⟩

/-! ### The mapping cone of `E⁺ ∧ X → X` -/

namespace ConePair

open conePair

variable (E) (X : PointedGSpace.{u} G)

/-- The function `t ↦ min(1, 2t)`. -/
def double (t : ℝ) : I := projIcc 0 1 zero_le_one (2 * t)

theorem continuous_double : Continuous double := continuous_projIcc.comp (by fun_prop)

theorem double_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : double t = 1 := projIcc_of_right_le _ (by linarith)

theorem double_zero : double 0 = 0 := projIcc_of_le_left _ (by simp)

/-- The function `(E * pt) × X → C(E⁺ ∧ X → X)`,
`((1 - t) e + t pt, x) ↦ [e ∧ x, min(1, 2t)]`. -/
def toConeFun (z : (conePair (G := G) E).carrier) (x : X) : cone (RelSmash.proj E X) := by
  classical
  exact if h : 0 < 1 - height z then
    conePoint _ (RelSmash.mk (GTopPair.ofSpace E) X (base z h) x) (double (height z))
  else (map (coneIncl _)).1 x

variable {E X}

theorem toConeFun_of_pos {z : (conePair (G := G) E).carrier} (h : 0 < 1 - height z) (x : X) :
    toConeFun E X z x = conePoint _ (RelSmash.mk (GTopPair.ofSpace E) X (base z h) x)
      (double (height z)) := dite_eq_left h

theorem toConeFun_of_ge {z : (conePair (G := G) E).carrier} (h : 1 / 2 ≤ height z) (x : X) :
    toConeFun E X z x = (map (coneIncl (RelSmash.proj E X))).1 x := by
  by_cases h' : 0 < 1 - height z
  · rw [toConeFun_of_pos h', double_of_ge h, conePoint_one, RelSmash.proj_mk]
  · exact dite_eq_right h'

theorem continuous_toConeFun :
    Continuous fun p : (conePair (G := G) E).carrier × X ↦ toConeFun E X p.1 p.2 := by
  have hh : Continuous fun p : (conePair (G := G) E).carrier × X ↦ height p.1 :=
    continuous_height.comp continuous_fst
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  rcases lt_or_ge (height p.1) 1 with h | h
  · have hO : IsOpen {p : (conePair (G := G) E).carrier × X | 0 < 1 - height p.1} :=
      isOpen_lt continuous_const (continuous_const.sub hh)
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, sub_pos.2 h⟩)).1 ?_
    have h1 : Continuous fun q : {p : (conePair (G := G) E).carrier × X | 0 < 1 - height p.1} ↦
        conePoint (RelSmash.proj E X) (RelSmash.mk (GTopPair.ofSpace E) X (base q.1.1 q.2) q.1.2)
          (double (height q.1.1)) :=
      (continuous_conePoint _).comp ((Continuous.relSmash_mk (E := GTopPair.ofSpace E)
        (continuous_base_comp (continuous_fst.comp continuous_subtype_val) fun q ↦ q.2)
          (continuous_snd.comp continuous_subtype_val)).prodMk
            (continuous_double.comp (hh.comp continuous_subtype_val)))
    exact (h1.congr fun q ↦ (toConeFun_of_pos q.2 _).symm).continuousAt
  · refine ((map (coneIncl (RelSmash.proj E X))).1.continuous.comp
      continuous_snd).continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_const hh).mem_nhds
      (show (1 / 2 : ℝ) < height p.1 by linarith)] with q hq
    exact (toConeFun_of_ge (le_of_lt hq) _).symm

variable (E X) in
/-- **The map `(E * pt, E) ∧ X → C(E⁺ ∧ X → X)`**,
`((1 - t) e + t pt) ∧ x ↦ [e ∧ x, min(1, 2t)]`. -/
def toCone : relSmash (conePair (G := G) E) X ⟶ cone (RelSmash.proj E X) :=
  RelSmash.desc (toConeFun E X) continuous_toConeFun (fun g z x ↦ by
    by_cases h : 0 < 1 - height z
    · exact (toConeFun_of_pos (z := g • z) h _).trans
        (congrArg (g • ·) (toConeFun_of_pos h x)).symm
    · rw [toConeFun_of_ge (z := g • z) (by rw [height_smul]; linarith),
        toConeFun_of_ge (by linarith)]
      exact (map (coneIncl _)).1.map_smul g x) (fun z hz x ↦ by
    have hz : height z = 0 := hz
    rw [toConeFun_of_pos (by rw [hz]; norm_num),
      show double (height z) = 0 from (congrArg double hz).trans double_zero, conePoint_zero])
        fun z ↦ by
    by_cases h : 0 < 1 - height z
    · rw [toConeFun_of_pos h, RelSmash.mk_pt, conePoint_pt]
    · rw [toConeFun_of_ge (by linarith)]
      exact (map (coneIncl _)).2

theorem toCone_mk (z : (conePair (G := G) E).carrier) (x : X) :
    (map (toCone E X)).1 (RelSmash.mk _ X z x) = toConeFun E X z x := rfl

/-- The map `X → (E * pt, E) ∧ X → C(E⁺ ∧ X → X)` is the inclusion. -/
theorem point_comp_toCone : RelSmash.point (conePair (G := G) E) (apex E) (smul_apex E) X ≫
    toCone E X = coneIncl (RelSmash.proj E X) :=
  hom_ext_apply fun x ↦ toConeFun_of_ge (by rw [height_apex]; norm_num) x

/-- The map `E⁺ ∧ X → (E * pt, E) ∧ X`, `e ∧ x ↦ ((1 - t) e + t pt) ∧ x`. -/
def slice (E : Type u) [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    (X : PointedGSpace.{u} G) (t : I) :
    relSmash (GTopPair.ofSpace E) X ⟶ relSmash (conePair (G := G) E) X :=
  RelSmash.desc (E := GTopPair.ofSpace E)
    (fun e x ↦ RelSmash.mk (conePair E) X (mk t t.2.1 t.2.2 fun _ ↦ e) x)
    ((continuous_mk continuous_const (continuous_fst.comp continuous_subtype_val)).relSmash_mk
      continuous_snd)
    (fun g _ x ↦ congrArg (RelSmash.mk (conePair E) X · (g • x)) (ext rfl fun _ _ ↦ rfl))
    (fun _ h ↦ h.elim) fun _ ↦ RelSmash.mk_pt _

theorem slice_mk (t : I) (e : E) (x : X) :
    (map (slice E X t)).1 (RelSmash.mk (GTopPair.ofSpace E) X e x) =
      RelSmash.mk (conePair E) X (mk t t.2.1 t.2.2 fun _ ↦ e) x := rfl

theorem continuous_slice :
    Continuous fun p : I × relSmash (GTopPair.ofSpace E) X ↦ (map (slice E X p.1)).1 p.2 := by
  refine (RelSmash.continuous_prod_iff (E := GTopPair.ofSpace E)).2 ⟨?_, ?_⟩
  · exact (continuous_mk (continuous_subtype_val.comp continuous_fst) (continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val))).relSmash_mk (continuous_snd.comp
        continuous_snd)
  · exact continuous_const.congr fun t ↦ (map (slice E X t)).2.symm

variable (E X) in
/-- **The map `C(E⁺ ∧ X → X) → (E * pt, E) ∧ X`**, `[e ∧ x, t] ↦ ((1 - t) e + t pt) ∧ x`,
`x ↦ pt ∧ x`. -/
def ofCone : cone (RelSmash.proj (G := G) E X) ⟶ relSmash (conePair (G := G) E) X :=
  MappingCone.desc (relSmash _ X).smul_pt (map (RelSmash.proj E X))
    (fun z t ↦ (map (slice E X t)).1 z) (fun x ↦ RelSmash.mk (conePair E) X (apex E) x)
    (fun z ↦ by
      rw [RelSmash.mk_pt]
      induction z using RelSmash.induction with
      | h e x => exact RelSmash.mk_of_mem (E := conePair E) (mem_sub_iff.2 rfl) x
      | hpt => exact (map (slice E X 0)).2)
    (fun t ↦ (map (slice E X t)).2.trans (RelSmash.mk_pt _).symm) (fun z ↦ by
      induction z using RelSmash.induction with
      | h e x =>
        refine congrArg (RelSmash.mk (conePair E) X · x) (ext rfl fun h _ ↦ absurd h ?_)
        change ¬ 0 < 1 - ((1 : I) : ℝ)
        simp
      | hpt => exact (map (slice E X 1)).2.trans ((congrArg (RelSmash.mk (conePair E) X (apex E))
          (map (RelSmash.proj E X)).2).trans (RelSmash.mk_pt _)).symm)
    (continuous_slice.comp continuous_swap) (continuous_const.relSmash_mk continuous_id)
    (fun g z t ↦ (map (slice E X t)).1.map_smul g z)
    (fun g x ↦ (map (RelSmash.point (conePair E) (apex E) (smul_apex E) X)).1.map_smul g x)
    (RelSmash.mk_pt _)

theorem ofCone_conePoint (e : E) (x : X) (t : I) :
    (map (ofCone E X)).1 (conePoint _ (RelSmash.mk (GTopPair.ofSpace E) X e x) t) =
      RelSmash.mk (conePair E) X (mk t t.2.1 t.2.2 fun _ ↦ e) x := rfl

theorem coneIncl_comp_ofCone : coneIncl (RelSmash.proj E X) ≫ ofCone E X =
    RelSmash.point (conePair (G := G) E) (apex E) (smul_apex E) X :=
  hom_ext_apply fun _ ↦ rfl

/-- The interpolation `(1 - s) min(1, 2t) + s t` between `min(1, 2t)` and `t`. -/
def interp (s t : ℝ) : ℝ := (1 - s) * double t + s * t

theorem interp_nonneg {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : 0 ≤ interp s t :=
  add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (double t).2.1) (mul_nonneg hs.1 ht.1)

theorem interp_le_one {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : interp s t ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left (double t).2.2 (sub_nonneg.2 hs.2)
  have h2 := mul_le_mul_of_nonneg_left ht.2 hs.1
  simp only [interp]
  linarith

theorem interp_one_right (s : ℝ) : interp s 1 = 1 := by
  rw [interp, double_of_ge (by norm_num), Icc.coe_one]
  ring

theorem interp_zero_right (s : ℝ) : interp s 0 = 0 := by
  rw [interp, double_zero, Icc.coe_zero]
  ring

theorem interp_zero_left (t : ℝ) : interp 0 t = double t := by
  rw [interp]
  ring

theorem interp_one_left (t : ℝ) : interp 1 t = t := by
  rw [interp]
  ring

theorem continuous_interp : Continuous fun p : ℝ × ℝ ↦ interp p.1 p.2 :=
  ((continuous_const.sub continuous_fst).mul (continuous_subtype_val.comp
    (continuous_double.comp continuous_snd))).add (continuous_fst.mul continuous_snd)

/-- The composite `(E * pt, E) ∧ X → C(E⁺ ∧ X → X) → (E * pt, E) ∧ X` is homotopic to the
identity. -/
theorem toCone_comp_ofCone : Homotopic (toCone E X ≫ ofCone E X) (𝟙 _) := by
  have hh : Continuous fun p : I × ((conePair (G := G) E).carrier × X) ↦ height p.2.1 :=
    continuous_height.comp (continuous_fst.comp continuous_snd)
  have hI : ∀ z : (conePair (G := G) E).carrier, height z ∈ I := fun z ↦
    ⟨height_nonneg z, height_le_one z⟩
  have hpos : ∀ {s : I} {z : (conePair (G := G) E).carrier}, 0 < 1 - interp s (height z) →
      0 < 1 - height z := fun {s z} h ↦ by
    refine (sub_nonneg.2 (height_le_one z)).lt_of_ne fun h' ↦ ?_
    rw [show height z = 1 by linarith, interp_one_right] at h
    exact lt_irrefl _ (h.trans_eq (sub_self _))
  let R : I → (conePair (G := G) E).carrier → (conePair (G := G) E).carrier := fun s z ↦
    mk (interp s (height z)) (interp_nonneg s.2 (hI z)) (interp_le_one s.2 (hI z))
      fun h ↦ base z (hpos h)
  refine RelSmash.homotopic_of (fun s z x ↦ RelSmash.mk (conePair E) X (R s z) x)
    (Continuous.relSmash_mk (continuous_mk (continuous_interp.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk hh)) (continuous_base_comp
        ((continuous_fst.comp continuous_snd).comp continuous_subtype_val) fun p ↦ hpos p.2))
      (continuous_snd.comp continuous_snd))
    (fun g s z x ↦ congrArg (RelSmash.mk (conePair E) X · (g • x)) (ext rfl fun _ _ ↦ rfl))
    (fun s z hz x ↦ RelSmash.mk_of_mem (mem_sub_iff.2 ?_) x) (fun s z ↦ RelSmash.mk_pt _)
    (fun z x ↦ ?_) fun z x ↦ ?_
  · change interp s (height z) = 0
    rw [mem_sub_iff.1 hz, interp_zero_right]
  · rw [PointedGSpace.map_comp_apply, toCone_mk]
    by_cases h : 0 < 1 - height z
    · rw [toConeFun_of_pos h]
      refine Eq.trans ?_ (ofCone_conePoint _ _ _).symm
      exact congrArg (RelSmash.mk (conePair E) X · x) (ext (interp_zero_left _) fun _ _ ↦ rfl)
    · have h1 : height z = 1 := by linarith [height_le_one z]
      rw [toConeFun_of_ge (by linarith)]
      refine congrArg (RelSmash.mk (conePair E) X · x) (ext ?_ fun h' _ ↦ absurd (hpos h') h)
      change interp _ (height z) = 1
      rw [h1, interp_one_right]
  · exact congrArg (RelSmash.mk (conePair E) X · x) (ext (interp_one_left _) fun _ _ ↦ rfl)

/-- The composite `C(E⁺ ∧ X → X) → (E * pt, E) ∧ X → C(E⁺ ∧ X → X)` is homotopic to the
identity. -/
theorem ofCone_comp_toCone : Homotopic (ofCone E X ≫ toCone E X) (𝟙 _) := by
  refine cone_homotopic_of (RelSmash.proj E X)
    (fun s z t ↦ conePoint _ z ⟨interp s t, interp_nonneg s.2 t.2, interp_le_one s.2 t.2⟩)
    (fun s x ↦ (map (coneIncl (RelSmash.proj E X))).1 x) ?_
    ((map (coneIncl (RelSmash.proj E X))).1.continuous.comp continuous_snd)
    (fun g s z t ↦ (smul_conePoint _ g z _).symm)
    (fun g s x ↦ (map (coneIncl (RelSmash.proj E X))).1.map_smul g x)
    (fun s ↦ (map (coneIncl (RelSmash.proj E X))).2) (fun s z ↦ ?_) (fun s t ↦ conePoint_pt _ _)
    (fun s z ↦ ?_) (fun z t ↦ ?_) (fun z t ↦ ?_)
    (fun x ↦ (toConeFun_of_ge (E := E) (by rw [height_apex]; norm_num) x).symm) fun x ↦ rfl
  · exact (continuous_conePoint _).comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_interp.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).subtype_mk _))
  · refine Eq.trans (congrArg (conePoint _ z) (Subtype.ext ?_)) (conePoint_zero _ z)
    exact interp_zero_right _
  · refine Eq.trans (congrArg (conePoint _ z) (Subtype.ext ?_)) (conePoint_one _ z)
    exact interp_one_right _
  · induction z using RelSmash.induction with
    | h e x =>
      refine Eq.trans ?_ (congrArg (map (toCone E X)).1 (ofCone_conePoint e x t)).symm
      rw [toCone_mk]
      by_cases h : 0 < 1 - (t : ℝ)
      · refine Eq.trans ?_ (toConeFun_of_pos (z := mk t t.2.1 t.2.2 fun _ ↦ e) h x).symm
        exact congrArg (conePoint _ _) (Subtype.ext (interp_zero_left _))
      · have h1 : (t : ℝ) = 1 := le_antisymm t.2.2 (by linarith)
        rw [toConeFun_of_ge (z := mk t t.2.1 t.2.2 fun _ ↦ e) (by rw [height_mk, h1]; norm_num)]
        refine Eq.trans (congrArg (conePoint _ _) (Subtype.ext ?_)) (conePoint_one _ _)
        change interp _ (t : ℝ) = 1
        rw [h1, interp_one_right]
    | hpt =>
      rw [conePoint_pt, conePoint_pt]
      exact (map (ofCone E X ≫ toCone E X)).2.symm
  · exact congrArg (conePoint _ z) (Subtype.ext (interp_one_left _))

/-- The map `(E * pt, E) ∧ X → C(E⁺ ∧ X → X)` is natural in `X`. -/
theorem toCone_naturality {X' : PointedGSpace.{u} G} (f : X ⟶ X') :
    RelSmash.map (𝟙 (conePair E)) f ≫ toCone E X' = toCone E X ≫ coneMap (RelSmash.proj E X)
      (RelSmash.proj E X') (RelSmash.map (𝟙 _) f) f (RelSmash.proj_naturality E f) := by
  refine RelSmash.hom_ext fun z x ↦ ?_
  change toConeFun E X' z ((map f).1 x) = (map (coneMap (RelSmash.proj E X)
    (RelSmash.proj E X') (RelSmash.map (𝟙 _) f) f (RelSmash.proj_naturality E f))).1
      (toConeFun E X z x)
  by_cases h : 0 < 1 - height z
  · rw [toConeFun_of_pos h, toConeFun_of_pos h]
    rfl
  · rw [toConeFun_of_ge (by linarith), toConeFun_of_ge (by linarith)]
    rfl

end ConePair

end Pair

/-! ### The exact sequence of a pair of classifying spaces -/

/-- The classifying space for the family of all subgroups has a fixed point. -/
theorem IsFamilyClassifying.exists_fixed {G : Type u} [Group G] [TopologicalSpace G]
    {𝔉 : Set (Subgroup G)} (h : ⊤ ∈ 𝔉) {E : Type u} [TopologicalSpace E] [MulAction G E]
    (hE : IsFamilyClassifying 𝔉 E) : ∃ e : E, ∀ g : G, g • e = e := by
  obtain ⟨x, hx, -⟩ := exists_equivariantHomotopic_const h
  exact ⟨hE.some.invFun x, fun g ↦ by rw [← hE.some.invFun.map_smul, hx]⟩

namespace StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  (T : StableHomologyTheory.{u, u, w} C A) (hC : IsFamilyStable C)

omit [TopologicalSpace G] in
variable {T} in
/-- Homotopy equivalences induce isomorphisms. -/
theorem bijective_map_of_homotopic {X Y : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : Homotopic (f ≫ g).hom (𝟙 X.obj)) (h' : Homotopic (g ≫ f).hom (𝟙 Y.obj)) (a : A) :
    Function.Bijective ((T.h a).map f) := by
  refine Function.bijective_iff_has_inverse.2 ⟨(T.h a).map g, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [← map_comp_apply, T.homotopy_invariance a (f ≫ g) (𝟙 X) h, map_id_apply]
  · rw [← map_comp_apply, T.homotopy_invariance a (g ≫ f) (𝟙 Y) h', map_id_apply]

variable {𝔉 : Set (Subgroup G)} {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair univ 𝔉 E)

/-- The map `X → E ∧ X`, `x ↦ e ∧ x`, of a fixed point `e` of `E₁`, as a morphism of `C`. -/
abbrev pointHom (e : E.carrier) (he : ∀ g : G, g • e = e) (X : C.FullSubcategory) :
    X ⟶ hC.smashObj E hcof X :=
  ObjectProperty.homMk (RelSmash.point E e he X.obj)

/-- The projection `E₂⁺ ∧ X → X` as a morphism of `C`. -/
abbrev projHom (F : Type u) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (X : C.FullSubcategory) : hC.halfObj F X ⟶ X :=
  ObjectProperty.homMk (RelSmash.proj F X.obj)

include hE in
omit [Finite G] in
theorem exists_hom_conePair : Nonempty (E ⟶ conePair (G := G) E.sub) :=
  (isFamilyPair_conePair hE.sub).nonempty_hom hE.space.isFamilyNumerable
    hE.sub.isFamilyNumerable hE.halo

/-- The map `E ∧ X → S¹ ∧ E₂⁺ ∧ X` for a pair of classifying spaces `E = (E𝔉_∞, E𝔉)`: the composite
of a map `E ∧ X → (E₂ * pt, E₂) ∧ X`, the homotopy equivalence of this space with the mapping cone
of `E₂⁺ ∧ X → X`, and the map which collapses `X`. -/
def familyBoundary (X : PointedGSpace.{u} G) :
    relSmash E X ⟶ (suspension (TrivialRep G 1)).obj (relSmash (GTopPair.ofSpace E.sub) X) :=
  RelSmash.map (exists_hom_conePair hE).some (𝟙 X) ≫ ConePair.toCone E.sub X ≫
    coneToLine (RelSmash.proj E.sub X)

/-- The map `E ∧ X → S¹ ∧ E₂⁺ ∧ X` as a morphism of `C`. -/
abbrev familyBoundaryHom (X : C.FullSubcategory) :
    hC.smashObj E hcof X ⟶ hC.lineObj (hC.halfObj E.sub X) :=
  ObjectProperty.homMk (familyBoundary hE X.obj)

omit [Finite G] in
/-- The map `E ∧ X → S¹ ∧ E₂⁺ ∧ X` is natural in `X`. -/
theorem familyBoundary_naturality {X X' : PointedGSpace.{u} G} (f : X ⟶ X') :
    RelSmash.map (𝟙 E) f ≫ familyBoundary hE X' = familyBoundary hE X ≫
      (suspension (TrivialRep G 1)).map (RelSmash.map (𝟙 (GTopPair.ofSpace E.sub)) f) := by
  have h1 := RelSmash.map_comp_map (exists_hom_conePair hE).some f
  have h2 := ConePair.toCone_naturality (G := G) (E := E.sub) f
  have h3 := coneMap_comp_coneToLine (RelSmash.proj E.sub X) (RelSmash.proj E.sub X')
    (RelSmash.map (𝟙 (GTopPair.ofSpace E.sub)) f) f (RelSmash.proj_naturality E.sub f)
  unfold familyBoundary
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (RelSmash.map (𝟙 _) f), h2,
    Category.assoc, h3, Category.assoc, Category.assoc]

omit [Finite G] in
/-- For each `G`-map of pairs `E → (E₂ * pt, E₂)` the composite of `X → E ∧ X` with the map to the
mapping cone is homotopic to the inclusion of `X`. -/
theorem point_comp_toCone_homotopic (hE : IsFamilyPair univ 𝔉 E)
    (φ : E ⟶ conePair (G := G) E.sub) (e : E.carrier) (he : ∀ g : G, g • e = e)
    (X : PointedGSpace.{u} G) :
    Homotopic (RelSmash.point E e he X ≫ RelSmash.map φ (𝟙 X) ≫ ConePair.toCone E.sub X)
      (coneIncl (RelSmash.proj E.sub X)) := by
  rw [← Category.assoc, RelSmash.point_comp_map, ← ConePair.point_comp_toCone]
  exact (RelSmash.point_homotopic (isFamilyPair_conePair hE.sub).space _ _ X).comp .rfl'

/-- The map `E ∧ X → C(E₂⁺ ∧ X → X)` given by a map of pairs `E → (E₂ * pt, E₂)`. -/
abbrev familyConeHom (φ : E ⟶ conePair (G := G) E.sub) (X : C.FullSubcategory) :
    hC.smashObj E hcof X ⟶ hC.coneObj (projHom hC E.sub X) :=
  ObjectProperty.homMk (RelSmash.map φ (𝟙 X.obj) ≫ ConePair.toCone E.sub X.obj)

include hE in
theorem bijective_map_familyConeHom (φ : E ⟶ conePair (G := G) E.sub) (X : C.FullSubcategory)
    (a : A) : Function.Bijective ((T.h a).map (familyConeHom hC hcof φ X)) := by
  have hE' := isFamilyPair_conePair hE.sub
  obtain ⟨ψ⟩ := hE.nonempty_hom hE'.space.isFamilyNumerable hE'.sub.isFamilyNumerable hE'.halo
  refine bijective_map_of_homotopic _ (ObjectProperty.homMk
    (ConePair.ofCone E.sub X.obj ≫ RelSmash.map ψ (𝟙 X.obj))) ?_ ?_ a
  · have h1 : Homotopic (RelSmash.map φ (𝟙 X.obj) ≫ RelSmash.map ψ (𝟙 X.obj)) (𝟙 _) := by
      rw [← RelSmash.map_comp, ← RelSmash.map_id]
      exact RelSmash.homotopic_map_left (hE.gHomotopic hE.halo _ _) X.obj
    refine Homotopic.trans ?_ h1
    change Homotopic ((RelSmash.map φ (𝟙 X.obj) ≫ ConePair.toCone E.sub X.obj) ≫
      ConePair.ofCone E.sub X.obj ≫ RelSmash.map ψ (𝟙 X.obj)) _
    rw [Category.assoc, ← Category.assoc (ConePair.toCone E.sub X.obj)]
    exact Homotopic.comp .rfl' ((ConePair.toCone_comp_ofCone.comp .rfl').trans
      (.of_eq (Category.id_comp _)))
  · have h1 : Homotopic (RelSmash.map ψ (𝟙 X.obj) ≫ RelSmash.map φ (𝟙 X.obj)) (𝟙 _) := by
      rw [← RelSmash.map_comp, ← RelSmash.map_id]
      exact RelSmash.homotopic_map_left (hE'.gHomotopic hE'.halo _ _) X.obj
    refine Homotopic.trans ?_ (ConePair.ofCone_comp_toCone (E := E.sub) (X := X.obj))
    change Homotopic ((ConePair.ofCone E.sub X.obj ≫ RelSmash.map ψ (𝟙 X.obj)) ≫
      RelSmash.map φ (𝟙 X.obj) ≫ ConePair.toCone E.sub X.obj) _
    rw [Category.assoc, ← Category.assoc (RelSmash.map ψ (𝟙 X.obj))]
    exact Homotopic.comp .rfl' ((h1.comp .rfl').trans (.of_eq (Category.id_comp _)))

variable (e : E.carrier) (he : ∀ g : G, g • e = e) (X : C.FullSubcategory) (a : A)

include hE in
theorem map_familyConeHom_pointHom (φ : E ⟶ conePair (G := G) E.sub) (x : (T.h a).obj X) :
    (T.h a).map (familyConeHom hC hcof φ X) ((T.h a).map (pointHom hC hcof e he X) x) =
      (T.h a).map (coneInclHom hC (projHom hC E.sub X)) x := by
  rw [← map_comp_apply]
  exact map_apply_congr a (point_comp_toCone_homotopic hE φ e he X.obj) x

include hE in
/-- **Exactness of `h_a(E₂⁺ ∧ X) → h_a(X) → h_a(E ∧ X)`** for a pair of classifying spaces
`E = (E𝔉_∞, E𝔉)`. -/
theorem exact_proj_point : Function.Exact ((T.h a).map (projHom hC E.sub X))
    ((T.h a).map (pointHom hC hcof e he X)) := fun x ↦ by
  obtain ⟨φ⟩ := exists_hom_conePair hE
  refine Iff.trans ?_ (T.exact_map_coneIncl hC a (projHom hC E.sub X) x)
  rw [← T.map_familyConeHom_pointHom hC hcof hE e he X a φ]
  exact (map_eq_zero_iff ((T.h a).map (familyConeHom hC hcof φ X)).hom
    (T.bijective_map_familyConeHom hC hcof hE φ X a).1).symm

theorem map_familyBoundaryHom (y : (T.h a).obj (hC.smashObj E hcof X)) :
    (T.h a).map (familyBoundaryHom hC hcof hE X) y =
      (T.h a).map (coneToLineHom hC (projHom hC E.sub X))
        ((T.h a).map (familyConeHom hC hcof (exists_hom_conePair hE).some X) y) := by
  rw [← map_comp_apply]
  exact congrArg (fun f ↦ (T.h a).map f y) (ObjectProperty.hom_ext _ (Category.assoc _ _ _).symm)

/-- **Exactness of `h_a(X) → h_a(E ∧ X) → h_a(S¹ ∧ E₂⁺ ∧ X)`** for a pair of classifying spaces
`E = (E𝔉_∞, E𝔉)`. -/
theorem exact_point_familyBoundary : Function.Exact ((T.h a).map (pointHom hC hcof e he X))
    ((T.h a).map (familyBoundaryHom hC hcof hE X)) := fun y ↦ by
  have hφ := T.bijective_map_familyConeHom hC hcof hE (exists_hom_conePair hE).some X a
  rw [T.map_familyBoundaryHom hC hcof hE X a y, T.exact_coneIncl_collapse hC a (projHom hC E.sub X)]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hφ.1 ((T.map_familyConeHom_pointHom hC hcof hE e he X a _ x).trans hx)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, (T.map_familyConeHom_pointHom hC hcof hE e he X a _ x).symm⟩

/-- **Exactness of `h_a(E ∧ X) → h_a(S¹ ∧ E₂⁺ ∧ X) → h_a(S¹ ∧ X)`** for a pair of classifying spaces
`E = (E𝔉_∞, E𝔉)`. -/
theorem exact_familyBoundary_lineProj :
    Function.Exact ((T.h a).map (familyBoundaryHom hC hcof hE X))
      ((T.h a).map (lineHom hC (projHom hC E.sub X))) := fun z ↦ by
  rw [T.exact_collapse_suspension hC a (projHom hC E.sub X) z]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨y, rfl⟩ := (T.bijective_map_familyConeHom hC hcof hE
      (exists_hom_conePair hE).some X a).2 w
    exact ⟨y, T.map_familyBoundaryHom hC hcof hE X a y⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, (T.map_familyBoundaryHom hC hcof hE X a y).symm⟩

end StableHomologyTheory

end TopComb
