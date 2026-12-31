module

public import TopComb.Hedetniemi.Product.NullFamily

/-!
# An equivariant map built from an odd homotopy over a family of planes

Let `L` be a family of planes in `E` over the unit sphere of `U`, let `b` be a self-map of the
circle, and let `f_z` be the join of `b` in the plane of `z` and the identity on the kernel of
`π z`. Suppose that an odd map `β : E → C` without zeros outside the origin is given, and an odd
homotopy over the unit sphere of `U` from `β ∘ f_z` to a map whose direction does not depend on the
vector (`JoinHomotopy`). Then there is a map `ℝ² × E × U → ℝ² × C` without zeros on the unit sphere
which is equivariant for the change of sign of `E × U` and of `C` and equals the radial extension
of `b` on the plane `ℝ²` (`JoinHomotopy.extension`).

The construction first moves `b` from the plane of `z` to the factor `ℝ²` by conjugation with a path
of rotations of `ℝ² × ℝ²`, then uses the homotopy, and finally contracts to the constant direction.
-/

@[expose] public section

noncomputable section
open Set Metric Topology
open scoped unitInterval
open TopComb.Hedetniemi.Height TopComb.Hedetniemi.NullFamily

namespace TopComb.Hedetniemi.PlaneSuspension

variable {U E C : Type} [NormedAddCommGroup U] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- The join of `b` in the plane of `z` and the identity on the kernel of `π z`. -/
def planeJoin (L : PlaneFamily (UnitSphere U) E) (b : C(FixedCircle, FixedCircle))
    (z : UnitSphere U) (x : E) : E :=
  x + L.ι z (radialMap b (L.π z x) - L.π z x)

lemma continuous_planeJoin (L : PlaneFamily (UnitSphere U) E) (b : C(FixedCircle, FixedCircle)) :
    Continuous fun q : UnitSphere U × E => planeJoin L b q.1 q.2 := by
  have hπ : Continuous fun q : UnitSphere U × E => L.π q.1 q.2 :=
    (L.π.continuous.comp continuous_fst).clm_apply continuous_snd
  exact continuous_snd.add ((L.ι.continuous.comp continuous_fst).clm_apply
    (((radialMap b).continuous.comp hπ).sub hπ))

lemma planeJoin_neg (L : PlaneFamily (UnitSphere U) E) (b : C(FixedCircle, FixedCircle))
    (z : UnitSphere U) (x : E) : planeJoin L b (-z) (-x) = -planeJoin L b z x := by
  simp only [planeJoin, L.π_neg, L.ι_neg, neg_apply, map_neg, neg_neg, neg_add]

lemma planeJoin_eq_zero {L : PlaneFamily (UnitSphere U) E} {b : C(FixedCircle, FixedCircle)}
    {z : UnitSphere U} {x : E} (h : planeJoin L b z x = 0) : x = 0 := by
  have h1 := congrArg (L.π z) h
  rw [planeJoin, map_add, L.π_ι, map_zero, add_sub_cancel] at h1
  have h2 : L.π z x = 0 := norm_eq_zero.1 (by rw [← norm_radialMap b, h1, norm_zero])
  rw [planeJoin, h1, h2, sub_zero, map_zero, add_zero] at h
  exact h

lemma planeJoin_smul (L : PlaneFamily (UnitSphere U) E) (b : C(FixedCircle, FixedCircle))
    (z : UnitSphere U) {s : ℝ} (hs : 0 ≤ s) (x : E) :
    planeJoin L b z (s • x) = s • planeJoin L b z x := by
  simp only [planeJoin, map_smul, radialMap_smul b hs, ← smul_sub, smul_add]

/-- An odd homotopy, over the unit sphere of `U`, from `β ∘ f_z` to a map with a direction that does
not depend on the vector. -/
structure JoinHomotopy (L : PlaneFamily (UnitSphere U) E) (b : C(FixedCircle, FixedCircle))
    (C : Type) [NormedAddCommGroup C] [NormedSpace ℝ C] where
  /-- The odd map on `E`. -/
  β : C(E, C)
  β_ne : ∀ x, β x = 0 → x = 0
  β_neg : ∀ x, β (-x) = -β x
  /-- The homotopy. -/
  G : C(I × UnitSphere U × E, C)
  G_ne : ∀ t z x, G (t, z, x) = 0 → x = 0
  G_neg : ∀ t z x, G (t, -z, -x) = -G (t, z, x)
  G_zero : ∀ z x, G (0, z, x) = β (planeJoin L b z x)
  /-- The direction at the end of the homotopy. -/
  α : C(UnitSphere U, C)
  α_ne : ∀ z, α z ≠ 0
  α_neg : ∀ z, α (-z) = -α z
  /-- The length at the end of the homotopy. -/
  len : UnitSphere U → E → ℝ
  len_nonneg : ∀ z x, 0 ≤ len z x
  G_one : ∀ z x, G (1, z, x) = len z x • α z

section Rotation

/-- Conjugation of `id × b` on `ℝ² × ℝ²` by the matrix with rows `(c, s)` and `(-s, c)`. -/
def rotated (b : C(FixedCircle, FixedCircle)) (c s : ℝ) (v u : V) : V × V :=
  (c • (c • v - s • u) + s • radialMap b (s • v + c • u),
    -(s • (c • v - s • u)) + c • radialMap b (s • v + c • u))

lemma continuous_rotated (b : C(FixedCircle, FixedCircle)) :
    Continuous fun q : (ℝ × ℝ) × (V × V) => rotated b q.1.1 q.1.2 q.2.1 q.2.2 := by
  unfold rotated
  fun_prop

lemma rotated_one (b : C(FixedCircle, FixedCircle)) (v u : V) :
    rotated b 1 0 v u = (v, radialMap b u) := by simp [rotated]

lemma rotated_zero (b : C(FixedCircle, FixedCircle)) (v u : V) :
    rotated b 0 1 v u = (radialMap b v, u) := by simp [rotated]

lemma rotated_eq_zero (b : C(FixedCircle, FixedCircle)) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 ≠ 0)
    {v u : V} (h : rotated b c s v u = 0) : v = 0 ∧ u = 0 := by
  have solve : ∀ x y : V, c • x + s • y = 0 → -(s • x) + c • y = 0 → x = 0 ∧ y = 0 := by
    intro x y h1 h2
    have hx : (c ^ 2 + s ^ 2) • x = 0 := by
      have : (c ^ 2 + s ^ 2) • x = c • (c • x + s • y) - s • (-(s • x) + c • y) := by module
      rw [this, h1, h2, smul_zero, smul_zero, sub_zero]
    have hy : (c ^ 2 + s ^ 2) • y = 0 := by
      have : (c ^ 2 + s ^ 2) • y = s • (c • x + s • y) + c • (-(s • x) + c • y) := by module
      rw [this, h1, h2, smul_zero, smul_zero, add_zero]
    exact ⟨(smul_eq_zero.1 hx).resolve_left hcs, (smul_eq_zero.1 hy).resolve_left hcs⟩
  obtain ⟨h1, h2⟩ := solve _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)
  have h3 : s • v + c • u = 0 := norm_eq_zero.1 (by rw [← norm_radialMap b, h2, norm_zero])
  obtain ⟨hu, hv⟩ := solve u v (by rw [add_comm]; exact h3) (by
    rw [← h1]
    module)
  exact ⟨hv, hu⟩

end Rotation

namespace JoinHomotopy

variable {L : PlaneFamily (UnitSphere U) E} {b : C(FixedCircle, FixedCircle)}
  (D : JoinHomotopy L b C)

/-- The truncation of a real number to the unit interval. -/
def trunc (t : ℝ) : I := projIcc 0 1 zero_le_one t

lemma continuous_trunc : Continuous trunc := continuous_projIcc (h := zero_le_one)

lemma trunc_of_nonpos {t : ℝ} (h : t ≤ 0) : trunc t = 0 := projIcc_of_le_left _ h

lemma trunc_of_one_le {t : ℝ} (h : 1 ≤ t) : trunc t = 1 := projIcc_of_right_le _ h

/-- The rotated pair at the parameter `t`, from `(b v, π z x)` to `(v, b (π z x))`. -/
def turn (L : PlaneFamily (UnitSphere U) E) (b : C(FixedCircle, FixedCircle)) (t : I)
    (z : UnitSphere U) (v : V) (x : E) : V × V := rotated b t (1 - t) v (L.π z x)

lemma continuous_turn : Continuous fun q : (I × UnitSphere U) × (V × E) =>
    turn L b q.1.1 q.1.2 q.2.1 q.2.2 :=
  (continuous_rotated b).comp (((continuous_subtype_val.comp continuous_fst.fst).prodMk
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst.fst))).prodMk
      (continuous_snd.fst.prodMk ((L.π.continuous.comp continuous_fst.snd).clm_apply
        continuous_snd.snd)))

lemma turn_neg (t : I) (z : UnitSphere U) (v : V) (x : E) :
    turn L b t (-z) v (-x) = turn L b t z v x := by
  simp only [turn, L.π_neg, neg_apply, map_neg, neg_neg]

/-- The first part of the component in `C`. -/
def lower (t : I) (z : UnitSphere U) (v : V) (x : E) : C :=
  D.β (x + L.ι z ((turn L b t z v x).2 - L.π z x))

/-- The second part of the component in `C`. -/
def upper (t s : I) (z : UnitSphere U) (x : E) : C :=
  (1 - (s : ℝ)) • D.G (t, z, x) + (s : ℝ) • D.α z

/-- The map over the sphere of `U`, where the parameter `ρ` is the length of the vector of `U`. -/
def total (ρ : ℝ) (z : UnitSphere U) (v : V) (x : E) : V × C :=
  ((1 - (trunc (4 * ρ - 3) : ℝ)) • (turn L b (trunc (4 * ρ - 1)) z v x).1,
    if ρ ≤ 1 / 2 then D.lower (trunc (4 * ρ - 1)) z v x
      else D.upper (trunc (4 * ρ - 2)) (trunc (4 * ρ - 3)) z x)

lemma continuous_total : Continuous fun q : (ℝ × UnitSphere U) × (V × E) =>
    D.total q.1.1 q.1.2 q.2.1 q.2.2 := by
  have ht (c : ℝ) : Continuous fun q : (ℝ × UnitSphere U) × (V × E) => trunc (4 * q.1.1 - c) :=
    continuous_trunc.comp (by fun_prop)
  have hT : Continuous fun q : (ℝ × UnitSphere U) × (V × E) =>
      turn L b (trunc (4 * q.1.1 - 1)) q.1.2 q.2.1 q.2.2 :=
    continuous_turn.comp (((ht 1).prodMk continuous_fst.snd).prodMk continuous_snd)
  refine ((continuous_const.sub (continuous_subtype_val.comp (ht 3))).smul hT.fst).prodMk ?_
  refine Continuous.if_le ?_ ?_ continuous_fst.fst continuous_const ?_
  · exact D.β.continuous.comp (continuous_snd.snd.add ((L.ι.continuous.comp
      continuous_fst.snd).clm_apply (hT.snd.sub ((L.π.continuous.comp
        continuous_fst.snd).clm_apply continuous_snd.snd))))
  · exact ((continuous_const.sub (continuous_subtype_val.comp (ht 3))).smul (D.G.continuous.comp
      ((ht 2).prodMk (continuous_fst.snd.prodMk continuous_snd.snd)))).add
        ((continuous_subtype_val.comp (ht 3)).smul (D.α.continuous.comp continuous_fst.snd))
  · rintro ⟨⟨ρ, z⟩, v, x⟩ (h : ρ = 1 / 2)
    subst h
    change D.lower (trunc _) z v x = D.upper (trunc _) (trunc _) z x
    rw [trunc_of_one_le (by norm_num), trunc_of_nonpos (by norm_num),
      trunc_of_nonpos (by norm_num)]
    simp only [lower, upper, turn, Set.Icc.coe_one, Set.Icc.coe_zero, sub_self, sub_zero,
      rotated_one, one_smul, zero_smul, add_zero, D.G_zero, planeJoin]

lemma total_of_le {ρ : ℝ} (h : ρ ≤ 1 / 4) (z : UnitSphere U) (v : V) (x : E) :
    D.total ρ z v x = (radialMap b v, D.β x) := by
  rw [total, ite_eq_left (by linarith), trunc_of_nonpos (by linarith),
    trunc_of_nonpos (by linarith)]
  simp only [lower, turn, Set.Icc.coe_zero, sub_zero, rotated_zero, one_smul, sub_self,
    map_zero, add_zero]

lemma total_neg (ρ : ℝ) (z : UnitSphere U) (v : V) (x : E) :
    D.total ρ (-z) v (-x) = ((D.total ρ z v x).1, -(D.total ρ z v x).2) := by
  refine Prod.ext ?_ ?_
  · change (1 - _) • (turn L b _ (-z) v (-x)).1 = (1 - _) • (turn L b _ z v x).1
    rw [turn_neg]
  · change (if ρ ≤ 1 / 2 then _ else _) = -(if ρ ≤ 1 / 2 then _ else _)
    split_ifs
    · simp only [lower, turn_neg, L.π_neg, L.ι_neg, neg_apply, map_neg, neg_neg]
      rw [← neg_add, D.β_neg]
    · simp only [upper, D.G_neg, D.α_neg, smul_neg]
      rw [← neg_add]

lemma total_ne_zero (ρ : ℝ) (z : UnitSphere U) (v : V) (x : E) (h : v = 0 → x = 0 → 1 ≤ ρ) :
    D.total ρ z v x ≠ 0 := by
  intro h0
  have h1 : (1 - (trunc (4 * ρ - 3) : ℝ)) • (turn L b (trunc (4 * ρ - 1)) z v x).1 = 0 :=
    congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  by_cases hρ : ρ ≤ 1 / 2
  · rw [trunc_of_nonpos (by linarith), Set.Icc.coe_zero, sub_zero, one_smul] at h1
    change (if ρ ≤ 1 / 2 then _ else _) = (0 : C) at h2
    rw [ite_eq_left hρ] at h2
    have h3 := D.β_ne _ h2
    have h4 := congrArg (L.π z) h3
    rw [map_add, L.π_ι, map_zero, add_sub_cancel] at h4
    have h5 := rotated_eq_zero b (c := trunc (4 * ρ - 1)) (s := 1 - trunc (4 * ρ - 1))
      (by nlinarith [sq_nonneg (2 * (trunc (4 * ρ - 1) : ℝ) - 1)]) (Prod.ext h1 h4)
    rw [h4, h5.2, sub_zero, map_zero, add_zero] at h3
    linarith [h h5.1 h3]
  · change (if ρ ≤ 1 / 2 then _ else _) = (0 : C) at h2
    rw [ite_eq_right hρ] at h2
    have hT : turn L b (trunc (4 * ρ - 1)) z v x = (v, radialMap b (L.π z x)) := by
      rw [trunc_of_one_le (by linarith), turn, Set.Icc.coe_one, sub_self, rotated_one]
    rw [hT] at h1
    rcases lt_or_ge 3 (4 * ρ) with h3 | h3
    · have hpos : 0 < (trunc (4 * ρ - 3) : ℝ) := by
        rw [trunc, coe_projIcc]
        exact lt_max_of_lt_right (lt_min one_pos (by linarith))
      have hle := (trunc (4 * ρ - 3)).2.2
      rw [trunc_of_one_le (by linarith), upper, D.G_one, smul_smul, ← add_smul] at h2
      have h4 := (smul_eq_zero.1 h2).resolve_right (D.α_ne z)
      have h5 := mul_nonneg (sub_nonneg.2 hle) (D.len_nonneg z x)
      linarith
    · rw [trunc_of_nonpos (by linarith), Set.Icc.coe_zero, sub_zero, one_smul] at h1
      rw [trunc_of_nonpos (t := 4 * ρ - 3) (by linarith), upper, Set.Icc.coe_zero, sub_zero,
        one_smul, zero_smul, add_zero] at h2
      linarith [h h1 (D.G_ne _ _ _ h2)]

variable [NormedSpace ℝ U]

open Classical in
/-- The map `ℝ² × E × U → ℝ² × C`. -/
def extensionFun (q : V × E × U) : V × C :=
  if h : q.2.2 = 0 then (radialMap b q.1, D.β q.2.1)
    else D.total ‖q.2.2‖ (normalized q.2.2 h) q.1 q.2.1

lemma extensionFun_of_ne {v : V} {x : E} {w : U} (h : w ≠ 0) :
    D.extensionFun (v, x, w) = D.total ‖w‖ (normalized w h) v x := dite_eq_right h

lemma extensionFun_zero (v : V) (x : E) :
    D.extensionFun (v, x, 0) = (radialMap b v, D.β x) := dite_eq_left rfl

lemma continuous_extensionFun : Continuous D.extensionFun := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q.2.2 = 0
  · have h1 : ContinuousAt (fun q : V × E × U => (radialMap b q.1, D.β q.2.1)) q := by fun_prop
    refine h1.congr ?_
    have h2 : ∀ᶠ y : V × E × U in 𝓝 q, ‖y.2.2‖ < 1 / 4 :=
      (continuous_snd.snd.norm).continuousAt.eventually_lt_const (by
        change ‖q.2.2‖ < _
        rw [hq, norm_zero]
        norm_num)
    filter_upwards [h2] with y hy
    unfold extensionFun
    split_ifs with h
    · rfl
    · exact (D.total_of_le hy.le _ _ _).symm
  · let S : Set (V × E × U) := {q | q.2.2 ≠ 0}
    have hS : IsOpen S := isOpen_ne_fun continuous_snd.snd continuous_const
    have hc : Continuous fun y : S => D.extensionFun y.1 := by
      have hw : Continuous fun y : S => y.1.2.2 := continuous_snd.snd.comp continuous_subtype_val
      have hn : Continuous fun y : S => normalized y.1.2.2 y.2 :=
        ((hw.norm.inv₀ fun y => norm_ne_zero_iff.2 y.2).smul hw).subtype_mk _
      have h1 := D.continuous_total.comp ((hw.norm.prodMk hn).prodMk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.fst.comp continuous_subtype_val)))
      refine h1.congr fun y => ?_
      exact (D.extensionFun_of_ne y.2).symm
    exact (hS.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨q, hq⟩ : S))).1 hc.continuousAt

/-- The map `ℝ² × E × U → ℝ² × C` as a continuous map. -/
def extension : C(V × E × U, V × C) := ⟨D.extensionFun, D.continuous_extensionFun⟩

lemma extension_circle (v : V) : D.extension (v, 0, 0) = (radialMap b v, 0) := by
  have h : D.β 0 = 0 := by
    have h1 : D.β 0 = -D.β 0 := by simpa only [neg_zero] using D.β_neg 0
    have h2 : (2 : ℝ) • D.β 0 = 0 := by rw [two_smul, ← sub_neg_eq_add, ← h1, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  exact (D.extensionFun_zero v 0).trans (Prod.ext rfl h)

lemma extension_neg (v : V) (x : E) (w : U) :
    D.extension (v, -x, -w) = ((D.extension (v, x, w)).1, -(D.extension (v, x, w)).2) := by
  change D.extensionFun _ = ((D.extensionFun _).1, -(D.extensionFun _).2)
  by_cases h : w = 0
  · subst h
    rw [neg_zero, extensionFun_zero, extensionFun_zero]
    exact Prod.ext rfl (D.β_neg x)
  · have hn : normalized (-w) (neg_ne_zero.2 h) = -normalized w h :=
      Subtype.ext (NormedSpace.normalize_neg w)
    rw [D.extensionFun_of_ne (neg_ne_zero.2 h), D.extensionFun_of_ne h, norm_neg, hn]
    exact D.total_neg _ _ _ _

lemma extension_ne_zero (v : V) (x : E) (w : U) (h : v = 0 → x = 0 → 1 ≤ ‖w‖) :
    D.extension (v, x, w) ≠ 0 := by
  change D.extensionFun _ ≠ 0
  by_cases hw : w = 0
  · subst hw
    rw [extensionFun_zero]
    intro h0
    have h1 : v = 0 := norm_eq_zero.1 (by
      rw [← norm_radialMap b]
      exact (congrArg norm (congrArg Prod.fst h0)).trans norm_zero)
    have h2 := h h1 (D.β_ne x (congrArg Prod.snd h0))
    rw [norm_zero] at h2
    linarith
  · rw [D.extensionFun_of_ne hw]
    exact D.total_ne_zero _ _ _ _ h

end JoinHomotopy

end TopComb.Hedetniemi.PlaneSuspension
