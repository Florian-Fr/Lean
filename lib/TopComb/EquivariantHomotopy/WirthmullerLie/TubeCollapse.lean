module

public import TopComb.EquivariantHomotopy.WirthmullerLie.OrbitTube

/-!
# The collapse of a representation sphere onto a neighbourhood of a point of an orbit

Let `V` be a representation of a compact group `G` with a tube `(g, w) ↦ g(v + w)` around the orbit
of `v`, and let `s : L → G` be the local section belonging to the tangent representation `L` of the
orbit (`TopComb.OrbitTube`). The map `c : S^V → S^V` which sends `s(l)(v + w)` to
`l / (1 - ‖l‖) + w / (1 - ‖w‖)` for `‖l‖ < 1` and `‖w‖ < 1`, and all other points to `∞`, is a
pointed `H`-map (`TopComb.OrbitTube.localCollapse`).

The main result is that `c` **is `H`-homotopic to the identity**
(`TopComb.OrbitTube.localCollapse_homotopic`). This is the statement on the collapse map
`S^V → S^V` in the proof of (6.14) in T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
p. 149. The homotopy is composed of three homotopies: first the two denominators are replaced by
their minimum `m(l, w)`; then the vector `l + w` is moved to `s(l)(v + w) - v` on a segment which
does not contain `0`; and finally the map `x ↦ (x - v) / m` is moved to the identity by moving `v`
to `0` and the denominator to `1`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval

namespace TopComb.OrbitTube

/-! ### The distance from the boundary -/

section Height

variable {L W : Type*} [NormedAddCommGroup L] [NormedAddCommGroup W]

/-- The distance `min (1 - ‖l‖) (1 - ‖w‖)` of `(l, w)` from the boundary of the product of the unit
balls. -/
def height (l : L) (w : W) : ℝ := max 0 (min (1 - ‖l‖) (1 - ‖w‖))

theorem continuous_height : Continuous fun p : L × W ↦ height p.1 p.2 := by
  unfold height
  fun_prop

theorem height_of_le {l : L} {w : W} (h : 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖) : height l w = 0 := by
  refine max_eq_left ?_
  rcases h with h | h
  · exact (min_le_left _ _).trans (sub_nonpos.2 h)
  · exact (min_le_right _ _).trans (sub_nonpos.2 h)

theorem height_le_one (l : L) (w : W) : height l w ≤ 1 :=
  max_le zero_le_one ((min_le_left _ _).trans (sub_le_self _ (norm_nonneg l)))

theorem height_nonneg (l : L) (w : W) : 0 ≤ height l w := le_max_left _ _

theorem height_of_lt {l : L} {w : W} (hl : ‖l‖ < 1) (hw : ‖w‖ < 1) :
    height l w = min (1 - ‖l‖) (1 - ‖w‖) ∧ 0 < height l w := by
  have h : 0 < min (1 - ‖l‖) (1 - ‖w‖) := lt_min (sub_pos.2 hl) (sub_pos.2 hw)
  have h1 : height l w = min (1 - ‖l‖) (1 - ‖w‖) := max_eq_right h.le
  exact ⟨h1, h1 ▸ h⟩

theorem height_zero : height (0 : L) (0 : W) = 1 := by simp [height]

/-- In the closed unit balls the height is `0` exactly at the boundary. -/
theorem ne_zero_of_height_nonpos {l : L} {w : W} (h : height l w ≤ 0) : (l, w) ≠ 0 := by
  intro h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  rw [height_zero] at h
  linarith

/-- The first of the three homotopies: the denominators `1 - ‖l‖` and `1 - ‖w‖` are replaced by
their minimum. -/
def denom (r : I) (a b : ℝ) : ℝ := (1 - r) * a + r * min a b

theorem denom_pos (r : I) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < denom r a b := by
  have h1 : 0 < min a b := lt_min ha hb
  have h2 := r.2.1
  have h3 := r.2.2
  rw [denom]
  rcases h2.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h3) ha.le, mul_pos h h1]

theorem denom_le (r : I) (a b : ℝ) : denom r a b ≤ a := by
  have h1 := min_le_left a b
  have h2 := r.2.1
  rw [denom]
  nlinarith

theorem div_le_norm_denom_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : I) (x : E)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ‖x‖ / a ≤ ‖(denom r a b)⁻¹ • x‖ := by
  have h := denom_pos r ha hb
  rw [_root_.norm_smul, norm_inv, Real.norm_of_nonneg h.le, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg x) h (denom_le _ _ _)

@[fun_prop]
theorem continuous_denom : Continuous fun p : I × (ℝ × ℝ) ↦ denom p.1 p.2.1 p.2.2 := by
  unfold denom
  fun_prop

end Height

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G} {L : Type*}
  [NormedAddCommGroup L] [DistribMulAction H L] [NormedSpace ℝ L] {s : LocalSection H L}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction H W] (T : OrbitTube s V W)
  [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V]

section LocalMap

variable {B : Type*} [TopologicalSpace B] [MulAction H B] {b₀ : B}

/-- The pointed `H`-map `S^V → B` with the values `F(l, w)` in the points `s(l)(v + w)`. -/
def localMap (hb₀ : ∀ h : H, h • b₀ = b₀) (F : L → W → B)
    (hF : Continuous fun p : UnitBall L × UnitBall W ↦ F p.1 p.2)
    (h₀ : ∀ l w, 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → F l w = b₀)
    (hs : ∀ (h : H) l w, F (h • l) (h • w) = h • F l w) :
    PointedEquivariantMap H (OnePoint V) B ∞ b₀ :=
  ⟨⟨⟨T.localExtend F b₀, (T.continuous_localExtend (S := Unit) (F := fun _ ↦ F)
      (hF.comp continuous_snd) fun _ ↦ h₀).comp (f := fun a ↦ ((), a))
        (continuous_const.prodMk continuous_id)⟩,
    fun h a ↦ T.localExtend_smul (k := (h • ·)) h₀ h₀ (hb₀ h) (hs h) a⟩, T.localExtend_infty F b₀⟩

theorem localMap_eq (hb₀ : ∀ h : H, h • b₀ = b₀) (F : L → W → B) (hF h₀ hs) (a : OnePoint V) :
    (T.localMap hb₀ F hF h₀ hs).1 a = T.localExtend F b₀ a := rfl

theorem localMap_apply (hb₀ : ∀ h : H, h • b₀ = b₀) (F : L → W → B) (hF h₀ hs) {l : L} {w : W}
    (hl : ‖l‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (T.localMap hb₀ F hF h₀ hs).1 ((s l • T.slice w : V) : OnePoint V) = F l w :=
  T.localExtend_apply h₀ hl hw

theorem localMap_of_forall_ne (hb₀ : ∀ h : H, h • b₀ = b₀) (F : L → W → B) (hF h₀ hs)
    {a : OnePoint V} (h : ∀ (l : L) (w : W), ‖l‖ < 1 → ‖w‖ < 1 →
      a ≠ ((s l • T.slice w : V) : OnePoint V)) : (T.localMap hb₀ F hF h₀ hs).1 a = b₀ := by
  rcases T.local_cases (B := B) a with ⟨l, w, hl, hw, h1⟩ | ⟨-, h2⟩
  · exact (h l w hl hw h1).elim
  · exact h2 _ _

/-- A homotopy of functions on the product of the unit balls defines a homotopy of the maps on
`S^V`. -/
theorem localMap_homotopic (hb₀ : ∀ h : H, h • b₀ = b₀) (F : I → L → W → B)
    (hF : Continuous fun p : I × (UnitBall L × UnitBall W) ↦ F p.1 p.2.1 p.2.2)
    (h₀ : ∀ t l w, 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → F t l w = b₀)
    (hs : ∀ t (h : H) l w, F t (h • l) (h • w) = h • F t l w)
    {f₀ f₁ : PointedEquivariantMap H (OnePoint V) B ∞ b₀}
    (hf₀ : ∀ a, f₀.1 a = T.localExtend (F 0) b₀ a) (hf₁ : ∀ a, f₁.1 a = T.localExtend (F 1) b₀ a) :
    PointedEquivariantHomotopic f₀ f₁ :=
  ⟨{
    toFun := fun p ↦ T.localExtend (F p.1) b₀ p.2
    continuous_toFun := T.continuous_localExtend hF h₀
    map_zero_left := fun a ↦ (hf₀ a).symm
    map_one_left := fun a ↦ (hf₁ a).symm
    prop' := fun t h a ↦ T.localExtend_smul (k := (h • ·)) (h₀ t) (h₀ t) (hb₀ h) (hs t h) a },
    fun _ ↦ T.localExtend_infty _ _⟩

end LocalMap

/-! ### The collapse onto the neighbourhood of `v` -/

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] in
theorem sphereAdd_sum_smul (h : H) (p : OnePoint L × OnePoint W) :
    sphereAdd T.sum (h • p) = h • sphereAdd T.sum p :=
  sphereAdd_smul (G := H) T.sum T.sum_smul h p

section Collapse

variable [SMulCommClass H ℝ L] [SMulCommClass H ℝ W]

/-- **The collapse** `c : S^V → S^V`, `s(l)(v + w) ↦ l / (1 - ‖l‖) + w / (1 - ‖w‖)`. -/
def localCollapse : PointedEquivariantMap H (OnePoint V) (OnePoint V) ∞ ∞ :=
  T.localMap onePoint_smul_infty (fun l w ↦ sphereAdd T.sum (ballExpand l, ballExpand w))
    ((continuous_sphereAdd T.sum).comp ((continuous_ballExpand.comp (continuous_subtype_val.comp
      continuous_fst)).prodMk (continuous_ballExpand.comp (continuous_subtype_val.comp
        continuous_snd))))
    (fun l w h ↦ by
      rcases h with h | h
      · rw [ballExpand_of_le h, sphereAdd_infty_left]
      · rw [ballExpand_of_le h, sphereAdd_infty_right])
    fun h l w ↦ by
      rw [ballExpand_smul (s.norm_smul h l), ballExpand_smul (T.norm_smul h w)]
      exact T.sphereAdd_sum_smul h (ballExpand l, ballExpand w)

theorem localCollapse_apply {l : L} {w : W} (hl : ‖l‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    T.localCollapse.1 ((s l • T.slice w : V) : OnePoint V) =
      sphereAdd T.sum (ballExpand l, ballExpand w) :=
  T.localMap_apply _ _ _ _ _ hl hw

/-- The collapse map is homotopic to the map `s(l)(v + w) ↦ (l + w) / m(l, w)`, where `m` is the
distance from the boundary. -/
theorem localCollapse_homotopic_height :
    ∃ f : PointedEquivariantMap H (OnePoint V) (OnePoint V) ∞ ∞,
    PointedEquivariantHomotopic T.localCollapse f ∧
      ∀ a, f.1 a = T.localExtend (fun l w ↦ fracPoint (height l w) (T.sum (l, w))) ∞ a := by
  classical
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  -- the values in `V`
  let n : I × (L × W) → V := fun p ↦
    T.sum ((denom p.1 (1 - ‖p.2.1‖) (1 - ‖p.2.2‖))⁻¹ • p.2.1,
      (denom p.1 (1 - ‖p.2.2‖) (1 - ‖p.2.1‖))⁻¹ • p.2.2)
  let F : I → L → W → OnePoint V := fun r l w ↦ if ‖l‖ < 1 ∧ ‖w‖ < 1 then (n (r, l, w) : OnePoint V)
    else ∞
  have hF₀ : ∀ r l w, 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → F r l w = ∞ := fun r l w h ↦
    ite_eq_right fun h' ↦ h.elim h'.1.not_ge h'.2.not_ge
  have hsm : ∀ r (h : H) l w, F r (h • l) (h • w) = h • F r l w := fun r h l w ↦ by
    by_cases h1 : ‖l‖ < 1 ∧ ‖w‖ < 1
    · refine (ite_eq_left (by rwa [s.norm_smul, T.norm_smul])).trans ?_
      refine Eq.trans ?_ (congrArg (h • ·) (ite_eq_left h1)).symm
      refine congrArg OnePoint.some ?_
      simp only [n, s.norm_smul, T.norm_smul]
      rw [← smul_comm h _ l, ← smul_comm h _ w]
      exact T.sum_smul h ((denom r (1 - ‖l‖) (1 - ‖w‖))⁻¹ • l, (denom r (1 - ‖w‖) (1 - ‖l‖))⁻¹ • w)
    · refine (ite_eq_right (by rwa [s.norm_smul, T.norm_smul])).trans ?_
      exact (congrArg (h • ·) (ite_eq_right h1 : F r l w = ∞)).symm
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p : L × W, ‖p‖ ≤ C * ‖T.sum p‖ := by
    refine ⟨‖(T.sum.toContinuousLinearEquiv.symm : V →L[ℝ] L × W)‖, fun p ↦ ?_⟩
    have := (T.sum.toContinuousLinearEquiv.symm : V →L[ℝ] L × W).le_opNorm (T.sum p)
    simpa using this
  have hcont : Continuous fun p : I × (UnitBall L × UnitBall W) ↦ F p.1 p.2.1 p.2.2 := by
    refine continuous_onePoint_of_norm
      (O := {p : I × (UnitBall L × UnitBall W) | ‖(p.2.1 : L)‖ < 1 ∧ ‖(p.2.2 : W)‖ < 1})
      (n := fun p ↦ n (p.1, p.2.1, p.2.2)) ?_ ?_ (fun t ht ↦ ite_eq_left ht)
      (fun t ht ↦ ite_eq_right ht) fun t ht R ↦ ?_
    · exact (isOpen_lt (f := fun p : I × (UnitBall L × UnitBall W) ↦ ‖(p.2.1 : L)‖) (by fun_prop)
        continuous_const).inter (isOpen_lt
          (f := fun p : I × (UnitBall L × UnitBall W) ↦ ‖(p.2.2 : W)‖) (by fun_prop)
          continuous_const)
    · have h1 : Continuous fun p : I × (UnitBall L × UnitBall W) ↦
          denom p.1 (1 - ‖(p.2.1 : L)‖) (1 - ‖(p.2.2 : W)‖) :=
        continuous_denom.comp (f := fun p : I × (UnitBall L × UnitBall W) ↦
          (p.1, (1 - ‖(p.2.1 : L)‖, 1 - ‖(p.2.2 : W)‖))) (by fun_prop)
      have h2 : Continuous fun p : I × (UnitBall L × UnitBall W) ↦
          denom p.1 (1 - ‖(p.2.2 : W)‖) (1 - ‖(p.2.1 : L)‖) :=
        continuous_denom.comp (f := fun p : I × (UnitBall L × UnitBall W) ↦
          (p.1, (1 - ‖(p.2.2 : W)‖, 1 - ‖(p.2.1 : L)‖))) (by fun_prop)
      refine T.sum.toContinuousLinearEquiv.continuous.comp_continuousOn (ContinuousOn.prodMk
        (ContinuousOn.smul (h1.continuousOn.inv₀ fun p hp ↦
          (denom_pos _ (sub_pos.2 hp.1) (sub_pos.2 hp.2)).ne') (Continuous.continuousOn ?_))
        (ContinuousOn.smul (h2.continuousOn.inv₀ fun p hp ↦
          (denom_pos _ (sub_pos.2 hp.2) (sub_pos.2 hp.1)).ne') (Continuous.continuousOn ?_)))
      · exact continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      · exact continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    · have hC0 : 0 ≤ C := by
        by_contra hneg
        have h1 : ¬ (‖(t.2.1 : L)‖ < 1 ∧ ‖(t.2.2 : W)‖ < 1) := ht
        have h2 := hC (t.2.1, t.2.2)
        have h3 : ‖((t.2.1 : L), (t.2.2 : W))‖ ≤ 0 :=
          h2.trans (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hneg).le (norm_nonneg _))
        refine h1 ⟨?_, ?_⟩
        · exact ((norm_fst_le _).trans h3).trans_lt one_pos
        · exact ((norm_snd_le _).trans h3).trans_lt one_pos
      -- a lower bound for the norms of the values
      have hlow : ∀ t : I × (UnitBall L × UnitBall W), ‖(t.2.1 : L)‖ < 1 ∧ ‖(t.2.2 : W)‖ < 1 →
          ‖(t.2.1 : L)‖ / (1 - ‖(t.2.1 : L)‖) ≤ C * ‖n (t.1, t.2.1, t.2.2)‖ ∧
          ‖(t.2.2 : W)‖ / (1 - ‖(t.2.2 : W)‖) ≤ C * ‖n (t.1, t.2.1, t.2.2)‖ := fun t ht ↦ by
        have h1 := sub_pos.2 ht.1
        have h2 := sub_pos.2 ht.2
        let q : L × W := ((denom t.1 (1 - ‖(t.2.1 : L)‖) (1 - ‖(t.2.2 : W)‖))⁻¹ • (t.2.1 : L),
          (denom t.1 (1 - ‖(t.2.2 : W)‖) (1 - ‖(t.2.1 : L)‖))⁻¹ • (t.2.2 : W))
        exact ⟨((div_le_norm_denom_smul t.1 _ h1 h2).trans (norm_fst_le q)).trans (hC q),
          ((div_le_norm_denom_smul t.1 _ h2 h1).trans (norm_snd_le q)).trans (hC q)⟩
      have fin : ∀ (x : I × (UnitBall L × UnitBall W) → ℝ), Continuous x → x t = 1 →
          (∀ t, ‖(t.2.1 : L)‖ < 1 ∧ ‖(t.2.2 : W)‖ < 1 → x t < 1 ∧
            x t / (1 - x t) ≤ C * ‖n (t.1, t.2.1, t.2.2)‖) →
          ∀ᶠ t' in 𝓝 t, t' ∈ {p : I × (UnitBall L × UnitBall W) |
            ‖(p.2.1 : L)‖ < 1 ∧ ‖(p.2.2 : W)‖ < 1} → R < ‖n (t'.1, t'.2.1, t'.2.2)‖ := by
        intro x hx hx1 h
        filter_upwards [eventually_lt_div (d := fun t ↦ 1 - x t) (continuous_const.sub hx) hx
          (t := t)
          (by rw [hx1, sub_self]) (by rw [hx1]; exact one_pos) (C * |R|)] with t' h1 h2
        obtain ⟨h3, h4⟩ := h t' h2
        have h5 := (h1 (sub_pos.2 h3)).trans_le h4
        have h6 := lt_of_mul_lt_mul_left h5 hC0
        exact (le_abs_self R).trans_lt h6
      have ht' : ¬ (‖(t.2.1 : L)‖ < 1 ∧ ‖(t.2.2 : W)‖ < 1) := ht
      rw [not_and_or, not_lt, not_lt] at ht'
      rcases ht' with h | h
      · exact fin (fun t ↦ ‖(t.2.1 : L)‖) (by fun_prop) (le_antisymm t.2.1.2 h)
          fun t ht ↦ ⟨ht.1, (hlow t ht).1⟩
      · exact fin (fun t ↦ ‖(t.2.2 : W)‖) (by fun_prop) (le_antisymm t.2.2.2 h)
          fun t ht ↦ ⟨ht.2, (hlow t ht).2⟩
  refine ⟨T.localMap onePoint_smul_infty (F 1) (hcont.comp (continuous_const.prodMk continuous_id))
    (hF₀ 1) (hsm 1), T.localMap_homotopic onePoint_smul_infty F hcont hF₀ hsm (fun a ↦ ?_)
      fun a ↦ rfl, fun a ↦ ?_⟩
  · refine (T.localMap_eq _ _ _ _ _ a).trans (congrArg (fun F ↦ T.localExtend F ∞ a)
      (funext fun l ↦ funext fun w ↦ ?_))
    by_cases h : ‖l‖ < 1 ∧ ‖w‖ < 1
    · refine Eq.trans ?_ (ite_eq_left h).symm
      rw [ballExpand_of_lt h.1, ballExpand_of_lt h.2]
      simp [n, denom]
    · refine Eq.trans ?_ (ite_eq_right h).symm
      rw [not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      · rw [ballExpand_of_le h, sphereAdd_infty_left]
      · rw [ballExpand_of_le h, sphereAdd_infty_right]
  · refine (T.localMap_eq _ _ _ _ _ a).trans (congrArg (fun F ↦ T.localExtend F ∞ a)
      (funext fun l ↦ funext fun w ↦ ?_))
    by_cases h : ‖l‖ < 1 ∧ ‖w‖ < 1
    · refine (ite_eq_left h).trans ?_
      obtain ⟨h1, h2⟩ := height_of_lt h.1 h.2
      rw [fracPoint_of_pos h2, h1, ← map_smul]
      simp [n, denom, min_comm]
    · refine (ite_eq_right h).trans ?_
      rw [not_and_or, not_lt, not_lt] at h
      rw [height_of_le h, fracPoint_of_nonpos le_rfl]

variable [SMulCommClass G ℝ V]

omit [SMulCommClass H ℝ L] [SMulCommClass H ℝ W] in
/-- The map `s(l)(v + w) ↦ (l + w) / m(l, w)` is homotopic to the map `x ↦ (x - v) / m(l, w)`,
`x = s(l)(v + w)`. -/
theorem height_homotopic_translate {f : PointedEquivariantMap H (OnePoint V) (OnePoint V) ∞ ∞}
    (hf : ∀ a, f.1 a = T.localExtend (fun l w ↦ fracPoint (height l w) (T.sum (l, w))) ∞ a) :
    ∃ f' : PointedEquivariantMap H (OnePoint V) (OnePoint V) ∞ ∞,
      PointedEquivariantHomotopic f f' ∧ ∀ a, f'.1 a = T.localExtend
        (fun l w ↦ fracPoint (height l w) (s l • T.slice w - T.point)) ∞ a := by
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  let F : I → L → W → OnePoint V := fun r l w ↦ fracPoint (height l w)
    ((1 - (r : ℝ)) • T.sum (l, w) + (r : ℝ) • (s l • T.slice w - T.point))
  have hF₀ : ∀ r l w, 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → F r l w = ∞ := fun r l w h ↦
    fracPoint_of_nonpos (height_of_le h).le _
  have hsm : ∀ r (h : H) l w, F r (h • l) (h • w) = h • F r l w := fun r h l w ↦ by
    have h1 : s (h • l) • T.slice (h • w) = (h : G) • s l • T.slice w := by
      rw [← T.smul_slice, ← mul_smul, s.map_smul_mul, mul_smul]
    have h2 : s (h • l) • T.slice (h • w) - T.point = (h : G) • (s l • T.slice w - T.point) := by
      rw [smul_sub, T.smul_point, h1]
    have h3 : height (h • l) (h • w) = height l w := by
      rw [height, height, s.norm_smul, T.norm_smul]
    have h4 : T.sum (h • l, h • w) = (h : G) • T.sum (l, w) := T.sum_smul h (l, w)
    simp only [F]
    rw [h3, h2, h4, ← smul_comm (h : G), ← smul_comm (h : G), ← smul_add]
    exact fracPoint_smul (h : G) _ _
  have hcont : Continuous fun p : I × (UnitBall L × UnitBall W) ↦ F p.1 p.2.1 p.2.2 := by
    refine continuous_fracPoint (continuous_height.comp
      (f := fun p : I × (UnitBall L × UnitBall W) ↦ ((p.2.1 : L), (p.2.2 : W))) (by fun_prop)) ?_
      fun p hp ↦
      T.segment_ne _ _ p.2.1.2 p.2.2.2 (ne_zero_of_height_nonpos hp) p.1 p.1.2.1 p.1.2.2
    refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (T.sum.toContinuousLinearEquiv.continuous.comp (by fun_prop))).add
      ((continuous_subtype_val.comp continuous_fst).smul (((s.continuous.comp (by fun_prop)).smul
        (T.continuous_slice.comp (by fun_prop))).sub continuous_const))
  refine ⟨T.localMap onePoint_smul_infty (F 1) (hcont.comp (continuous_const.prodMk continuous_id))
    (hF₀ 1) (hsm 1), T.localMap_homotopic onePoint_smul_infty F hcont hF₀ hsm (fun a ↦ ?_)
      fun a ↦ rfl, fun a ↦ ?_⟩
  · refine (hf a).trans (congrArg (fun F ↦ T.localExtend F ∞ a) (funext fun l ↦ funext fun w ↦ ?_))
    simp [F]
  · refine (T.localMap_eq _ _ _ _ _ a).trans (congrArg (fun F ↦ T.localExtend F ∞ a)
      (funext fun l ↦ funext fun w ↦ ?_))
    simp [F]

omit [SMulCommClass H ℝ L] [SMulCommClass H ℝ W] in
/-- The map `x ↦ (x - v) / m(l, w)`, `x = s(l)(v + w)`, is homotopic to the identity. -/
theorem translate_homotopic_id {f : PointedEquivariantMap H (OnePoint V) (OnePoint V) ∞ ∞}
    (hf : ∀ a, f.1 a = T.localExtend
      (fun l w ↦ fracPoint (height l w) (s l • T.slice w - T.point)) ∞ a) :
    PointedEquivariantHomotopic f (.id H ∞) := by
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  have : ProperSpace V := FiniteDimensional.proper_real V
  -- the height as a function on `S^V`
  let ht : OnePoint V → ℝ := T.localExtend (fun l w ↦ height l w) 0
  have hσ₀ : ∀ (l : L) (w : W), 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → height l w = 0 := fun _ _ ↦ height_of_le
  have hσ : Continuous ht := (T.continuous_localExtend (S := Unit) (F := fun _ l w ↦ height l w)
    (continuous_height.comp (f := fun p : Unit × (UnitBall L × UnitBall W) ↦
      ((p.2.1 : L), (p.2.2 : W))) (by fun_prop)) fun _ ↦ hσ₀).comp (f := fun a ↦ ((), a))
      (continuous_const.prodMk continuous_id)
  have hσ1 : ∀ a, 0 ≤ ht a ∧ ht a ≤ 1 := fun a ↦ by
    rcases T.local_cases (B := ℝ) a with ⟨l, w, hl, hw, rfl⟩ | ⟨-, h⟩
    · rw [show ht _ = height l w from T.localExtend_apply hσ₀ hl.le hw.le]
      exact ⟨height_nonneg _ _, height_le_one _ _⟩
    · rw [show ht a = 0 from h _ _]
      exact ⟨le_rfl, zero_le_one⟩
  have hσsm : ∀ (h : H) (a : OnePoint V), ht (h • a) = ht a := fun h a ↦
    T.localExtend_smul (k := id) hσ₀ hσ₀ rfl (fun l w ↦ by
      rw [height, height, s.norm_smul, T.norm_smul]; rfl) a
  have hσv : ht (T.point : OnePoint V) = 1 := by
    have h := T.localExtend_apply (b₀ := (0 : ℝ)) (F := fun l w ↦ height l w) hσ₀ (l := 0) (w := 0)
      (by simp) (by simp)
    rw [height_zero, s.map_zero, one_smul, slice] at h
    rw [show ((0 : L), (0 : W)) = 0 from rfl, map_zero, add_zero] at h
    exact h
  let d : I → OnePoint V → ℝ := fun r a ↦ (1 - (r : ℝ)) * ht a + r
  have hd1 : ∀ r a, d r a ≤ 1 := fun r a ↦ by
    have h1 := r.2.2
    have h2 := (hσ1 a).2
    simp only [d]
    nlinarith
  have hdc : Continuous fun p : I × OnePoint V ↦ d p.1 p.2 := by fun_prop
  let F : I → OnePoint V → OnePoint V := fun r a ↦
    a.elim ∞ fun x ↦ fracPoint (d r x) (x - (1 - (r : ℝ)) • T.point)
  have hF : Continuous fun p : I × OnePoint V ↦ F p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨r, a⟩ ↦ ?_
    cases a with
    | infty =>
      refine tendsto_infty_of_norm fun R ↦ ?_
      have hU : IsOpen (((↑) : V → OnePoint V) '' Metric.closedBall (0 : V) (|R| + ‖T.point‖))ᶜ :=
        OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
      filter_upwards [(hU.preimage (continuous_snd (X := I))).mem_nhds
        (show (r, (∞ : OnePoint V)) ∈ _ from OnePoint.infty_notMem_image_coe)] with ⟨t, a⟩ ha w hw
      cases a with
      | infty => exact (OnePoint.infty_ne_coe _ hw).elim
      | coe x =>
        have h2 : |R| + ‖T.point‖ < ‖x‖ :=
          not_le.1 fun h ↦ ha ⟨x, mem_closedBall_zero_iff.2 h, rfl⟩
        have hw' : fracPoint (d t x) (x - (1 - (t : ℝ)) • T.point) = (w : OnePoint V) := hw
        by_cases hd : 0 < d t x
        · rw [fracPoint_of_pos hd] at hw'
          rw [← OnePoint.coe_injective hw', _root_.norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
          have h3 : ‖(1 - (t : ℝ)) • T.point‖ ≤ ‖T.point‖ := by
            rw [_root_.norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
            exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.2.1)
          have h4 := norm_sub_norm_le x ((1 - (t : ℝ)) • T.point)
          have h5 := (one_le_inv₀ hd).2 (hd1 t x)
          have h6 := le_mul_of_one_le_left (norm_nonneg (x - (1 - (t : ℝ)) • T.point)) h5
          have h7 := le_abs_self R
          linarith
        · rw [fracPoint_of_nonpos (not_lt.1 hd)] at hw'
          exact (OnePoint.infty_ne_coe _ hw').elim
    | coe x =>
      refine (((IsOpenEmbedding.id (X := I)).prodMap
        (OnePoint.isOpenEmbedding_coe (X := V))).continuousAt_iff (x := (r, x))).1 ?_
      refine Continuous.continuousAt (continuous_fracPoint
        (d := fun p : I × V ↦ d p.1 (p.2 : OnePoint V))
        (v := fun p : I × V ↦ p.2 - (1 - (p.1 : ℝ)) • T.point)
        (hdc.comp (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd)))
        (by fun_prop) ?_)
      rintro ⟨r, x⟩ h1 h2
      have h3 := (hσ1 x).1
      have h4 := r.2.1
      have h5 := r.2.2
      have h6 : 0 ≤ (1 - (r : ℝ)) * ht x := mul_nonneg (sub_nonneg.2 h5) h3
      have h7 : (1 - (r : ℝ)) * ht x + r ≤ 0 := h1
      have h8 : (r : ℝ) = 0 := le_antisymm (by linarith) h4
      have h9 : x = T.point := by
        have : x - (1 - (r : ℝ)) • T.point = 0 := h2
        rwa [h8, sub_zero, one_smul, sub_eq_zero] at this
      rw [h8, h9, hσv] at h7
      norm_num at h7
  refine ⟨{
    toFun := fun p ↦ F p.1 p.2
    continuous_toFun := hF
    map_zero_left := fun a ↦ ?_
    map_one_left := fun a ↦ ?_
    prop' := fun r h a ↦ ?_ }, fun _ ↦ rfl⟩
  · rw [show f.1.toContinuousMap a = f.1 a from rfl, hf]
    rcases T.local_cases (B := ℝ) a with ⟨l, w, hl, hw, rfl⟩ | ⟨h1, h2⟩
    · rw [T.localExtend_apply (fun l w h ↦ by
        rw [height_of_le h, fracPoint_of_nonpos le_rfl]) hl.le hw.le]
      have h3 : ht ((s l • T.slice w : V) : OnePoint V) = height l w :=
        T.localExtend_apply hσ₀ hl.le hw.le
      change fracPoint ((1 - ((0 : I) : ℝ)) * ht _ + ((0 : I) : ℝ)) _ = _
      simp [h3]
    · rcases T.local_cases (B := OnePoint V) a with ⟨l, w, hl, hw, h3⟩ | ⟨-, h3⟩
      · exact (h1 l w hl hw h3).elim
      · rw [h3]
        cases a with
        | infty => rfl
        | coe x =>
          refine fracPoint_of_nonpos (le_of_eq ?_) _
          simp only [d]
          rw [show ht x = 0 from h2 _ _]
          simp
  · cases a with
    | infty => rfl
    | coe x =>
      change fracPoint ((1 - ((1 : I) : ℝ)) * ht x + ((1 : I) : ℝ))
        (x - (1 - ((1 : I) : ℝ)) • T.point) = (x : OnePoint V)
      simp [fracPoint_one]
  · cases a with
    | infty => rfl
    | coe x =>
      have h1 : d r ((h : G) • x : V) = d r x := congrArg (fun y ↦ (1 - (r : ℝ)) * y + r) (hσsm h x)
      have h2 : (h : G) • x - (1 - (r : ℝ)) • T.point =
          (h : G) • (x - (1 - (r : ℝ)) • T.point) := by
        rw [smul_sub, smul_comm (h : G) _ T.point, T.smul_point]
      change fracPoint (d r ((h : G) • x : V)) ((h : G) • x - (1 - (r : ℝ)) • T.point) =
        (h : G) • fracPoint (d r x) (x - (1 - (r : ℝ)) • T.point)
      rw [h1, h2, fracPoint_smul]

/-- **The collapse** `c : S^V → S^V`, `s(l)(v + w) ↦ l / (1 - ‖l‖) + w / (1 - ‖w‖)`, **is
`H`-homotopic to the identity** (T. tom Dieck, *Transformation Groups*, p. 149). -/
theorem localCollapse_homotopic : PointedEquivariantHomotopic T.localCollapse (.id H ∞) := by
  obtain ⟨f, h1, hf⟩ := T.localCollapse_homotopic_height
  obtain ⟨f', h2, hf'⟩ := T.height_homotopic_translate hf
  exact h1.trans (h2.trans (T.translate_homotopic_id hf'))

end Collapse

end TopComb.OrbitTube
