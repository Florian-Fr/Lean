module

public import TopComb.TransformationGroups.PlumbingChain
public import TopComb.TransformationGroups.PlumbingChainClutching

/-!
# The map from the boundary of the plumbing to `Σ_{k+1}^{2n-1}`

For Theorem V.8.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 271. A unit tangent vector `(u, v)` of `Sⁿ`, `u = (a, x)`, `x ≠ 0`, has the coordinates
`a` and `t(u, v) = (y', x/|x|) ∈ S^{n-1} × S^{n-1}`, where `y'` is the transport of `v` to `-x₀`
(`TopComb.TangentDisk.torusPoint`). In these coordinates the plumbing of the copies `i` and `i + 1`
identifies `a = -4/5` with `a = 4/5` and `t` with `ψ(t)`
(`TopComb.PlumbingGlue.torusPoint_eq`), `ψ` the clutching map `TopComb.plumbingPhi`.

The part of the copy `0` over the hemisphere `a ≥ 0` is mapped to the first copy of
`S^{n-1} × Dⁿ` in `Σ_{k+1}^{2n-1}` (`TopComb.PlumbingBoundary.leftMap`), and the rest of the
boundary of the plumbing to the second copy (`TopComb.PlumbingBoundary.rightMap`): the point with
the coordinates `(a, t)` in the copy `i` goes to `ψ^{k-1-i}(t)` with the second component multiplied
by the radius `ρ`, `ρ² = (8/5 (k-1-i) + 1 + a)/(8/5 (k-1) + 1)`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

namespace TopComb

variable {n k : ℕ}

theorem continuous_plumbingPhi_pow (m : ℕ) :
    Continuous fun a : SigmaTorus n => (plumbingPhi n ^ m) a := by
  induction m with
  | zero => exact continuous_id
  | succ m ih =>
    simp only [plumbingPhi_pow_succ]
    exact ih.comp (plumbingPhi n).continuous

/-! ### The coordinates of a unit tangent vector -/

/-- The point `(x, r y)` of `S^{n-1} × Dⁿ` of a point `(x, y)` of `S^{n-1} × S^{n-1}`. -/
def SigmaTorus.scale (r : ℝ) (hr : |r| ≤ 1) (a : SigmaTorus n) : SigmaPiece n :=
  SigmaPiece.mk a.fst (r • a.snd) a.norm_fst (by
    rwa [norm_smul, a.norm_snd, mul_one, Real.norm_eq_abs])

@[simp] theorem SigmaTorus.scale_fst (r : ℝ) (hr : |r| ≤ 1) (a : SigmaTorus n) :
    (a.scale r hr).fst = a.fst := rfl

@[simp] theorem SigmaTorus.scale_snd (r : ℝ) (hr : |r| ≤ 1) (a : SigmaTorus n) :
    (a.scale r hr).snd = r • a.snd := rfl

/-- The components of a point of `S^{n-1} × S^{n-1}` as a point of `S^{n-1} × Dⁿ`. -/
theorem SigmaTorus.fst_val (a : SigmaTorus n) : a.val.fst = a.fst := rfl

/-- The components of a point of `S^{n-1} × S^{n-1}` as a point of `S^{n-1} × Dⁿ`. -/
theorem SigmaTorus.snd_val (a : SigmaTorus n) : a.val.snd = a.snd := rfl

theorem plumbingPhi_pow_zero (a : SigmaTorus n) : (plumbingPhi n ^ 0) a = a := by
  rw [pow_zero]
  rfl

theorem SigmaTorus.scale_injective {r : ℝ} (hr : |r| ≤ 1) (h : r ≠ 0) :
    Function.Injective (SigmaTorus.scale (n := n) r hr) := fun a b hab => by
  have h₁ := congrArg SigmaPiece.fst hab
  have h₂ := congrArg SigmaPiece.snd hab
  exact SigmaTorus.ext h₁ (smul_right_injective _ h h₂)

namespace TangentDisk

variable {e : TangentDisk n}

theorem base_ne_zero_iff : e.base ≠ 0 ↔ -1 < e.height ∧ e.height < 1 := by
  have h := e.height_sq_add
  rw [← norm_pos_iff]
  constructor
  · intro h'
    have := pow_pos h' 2
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    refine lt_of_le_of_ne (norm_nonneg _) fun h' => ?_
    rw [← h'] at h
    nlinarith

theorem norm_coord_eq_one (hu : e.IsUnit) (h : e.height ≠ -1) : ‖e.coord‖ = 1 :=
  (isUnit_iff_norm_coord h).1 hu

theorem norm_reflect_coord_eq_one (hu : e.IsUnit) (h : e.height ≠ 1) : ‖e.reflect.coord‖ = 1 :=
  norm_coord_eq_one (isUnit_reflect_iff.2 hu) fun h' => h (neg_injective h')

/-- **The point `(y', x/|x|)` of `S^{n-1} × S^{n-1}`** of a unit tangent vector at `(a, x)`,
`x ≠ 0`, `y'` its transport to the fixed point `-x₀`. -/
def torusPoint (e : TangentDisk n) (hu : e.IsUnit) (hx : e.base ≠ 0) : SigmaTorus n :=
  SigmaTorus.mk e.reflect.coord (‖e.base‖⁻¹ • e.base)
    (norm_reflect_coord_eq_one hu (base_ne_zero_iff.1 hx).2.ne) (norm_smul_inv_norm (𝕜 := ℝ) hx)

theorem torusPoint_fst (hu : e.IsUnit) (hx : e.base ≠ 0) :
    (e.torusPoint hu hx).fst = e.reflect.coord := rfl

theorem torusPoint_snd (hu : e.IsUnit) (hx : e.base ≠ 0) :
    (e.torusPoint hu hx).snd = ‖e.base‖⁻¹ • e.base := rfl

theorem torusPoint_smul (A : orthogonalGroup (Fin n) ℝ) (hu : e.IsUnit) (hx : e.base ≠ 0)
    (hu' : (A • e).IsUnit) (hx' : (A • e).base ≠ 0) :
    (A • e).torusPoint hu' hx' = A • e.torusPoint hu hx := by
  refine SigmaTorus.ext ?_ ?_
  · rw [torusPoint_fst, SigmaTorus.smul_fst, torusPoint_fst, reflect_smul, coord_smul]
  · rw [torusPoint_snd, SigmaTorus.smul_snd, torusPoint_snd, base_smul,
      norm_orthogonalGroup_smul, orthogonalGroup_smul_real_smul]

/-- **The transports to the two fixed points** give points that correspond under `ψ`. -/
theorem torusPoint_eq (hu : e.IsUnit) (hx : e.base ≠ 0) :
    e.torusPoint hu hx = plumbingPhi n (SigmaTorus.mk (‖e.base‖⁻¹ • e.base) e.coord
      (norm_smul_inv_norm (𝕜 := ℝ) hx) (norm_coord_eq_one hu (base_ne_zero_iff.1 hx).1.ne')) :=
  SigmaTorus.ext
    (by rw [torusPoint_fst, plumbingPhi_fst, SigmaTorus.mk_fst, SigmaTorus.mk_snd,
      e.coord_reflect hx])
    (by rw [torusPoint_snd, plumbingPhi_snd, SigmaTorus.mk_fst])

end TangentDisk

/-- `x/|x|` for the base point of a chart. -/
theorem inv_norm_smul_three_fifths {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    ‖(3 / 5 : ℝ) • x‖⁻¹ • (3 / 5 : ℝ) • x = x := by
  rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (by norm_num), smul_smul]
  norm_num

/-- **The plumbing in the coordinates**: for unit vectors `p`, `q` that are identified along an
edge, `a(p) = -4/5`, `a(q) = 4/5` and `t(q) = ψ(t(p))`. -/
theorem PlumbingGlue.torusPoint_eq {p q : PlumbingPieces n k} (h : PlumbingGlue p q)
    (hp : p.2.IsUnit) (hq : q.2.IsUnit) (hp' : p.2.base ≠ 0) (hq' : q.2.base ≠ 0) :
    p.2.height = -(4 / 5) ∧ q.2.height = 4 / 5 ∧
      q.2.torusPoint hq hq' = plumbingPhi n (p.2.torusPoint hp hp') := by
  refine ⟨le_antisymm h.height_fst ((Plumbing.isUnit_iff_of_plumbingGlue h).2.1 hq),
    le_antisymm ((Plumbing.isUnit_iff_of_plumbingGlue h).1.1 hp) h.height_snd, ?_⟩
  obtain ⟨-, x, y, hpx, hqx⟩ := h
  have hy₁ : ‖y.1‖ = 1 := by
    rw [hpx, TangentDisk.isUnit_reflect_iff] at hp
    exact (TangentDisk.isUnit_chart_iff (x, y)).1 hp
  have hx₁ : ‖x.1‖ = 1 := by
    rw [hqx] at hq
    exact (TangentDisk.isUnit_chart_iff (y, x)).1 hq
  rw [TangentDisk.torusPoint_eq]
  congr 1
  refine SigmaTorus.ext ?_ ?_
  · rw [SigmaTorus.mk_fst, TangentDisk.torusPoint_fst, hpx, hqx, TangentDisk.reflect_reflect,
      TangentDisk.coord_chart, TangentDisk.base_chart]
    exact inv_norm_smul_three_fifths hy₁
  · rw [SigmaTorus.mk_snd, TangentDisk.torusPoint_snd, hpx, hqx, TangentDisk.base_reflect,
      TangentDisk.coord_chart, TangentDisk.base_chart]
    exact (inv_norm_smul_three_fifths hx₁).symm

namespace PlumbingBoundary

/-! ### The radius -/

variable (k) in
/-- The number `8/5 (k - 1) + 1`. -/
def levelMax : ℝ := 8 / 5 * ((k : ℝ) - 1) + 1

/-- The number `8/5 (k - 1 - i) + 1 + a` of a point over `(a, x)` in the copy `i`. -/
def level (i : Fin k) (e : TangentDisk n) : ℝ := 8 / 5 * ((k : ℝ) - 1 - (i : ℕ)) + 1 + e.height

theorem levelMax_pos (i : Fin k) : 0 < levelMax k := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.2))
  unfold levelMax
  linarith

variable (n) in
/-- The unit tangent vectors of the copy `i` over the boundary of the plumbing that are mapped to
the second copy of `S^{n-1} × Dⁿ`. -/
def rightSet (i : Fin k) : Set (TangentDisk n) :=
  {e | e.IsUnit ∧ ((i : ℕ) + 1 < k → -(4 / 5) ≤ e.height) ∧ (0 < (i : ℕ) → e.height ≤ 4 / 5) ∧
    ((i : ℕ) = 0 → e.height ≤ 0)}

variable {i : Fin k} {e : TangentDisk n}

theorem height_le (h : e ∈ rightSet n i) : e.height ≤ 4 / 5 := by
  rcases Nat.eq_zero_or_pos (i : ℕ) with h' | h'
  · linarith [h.2.2.2 h']
  · exact h.2.2.1 h'

theorem height_reflect_ne (h : e ∈ rightSet n i) : e.reflect.height ≠ -1 := by
  rw [TangentDisk.height_reflect]
  linarith [height_le h]

theorem norm_reflect_coord (h : e ∈ rightSet n i) : ‖e.reflect.coord‖ = 1 :=
  TangentDisk.norm_coord_eq_one (TangentDisk.isUnit_reflect_iff.2 h.1) (height_reflect_ne h)

theorem base_ne_zero (h : e ∈ rightSet n i) (hi : (i : ℕ) + 1 < k) : e.base ≠ 0 :=
  TangentDisk.base_ne_zero_iff.2 ⟨by linarith [h.2.1 hi], by linarith [height_le h]⟩

theorem level_nonneg (e : TangentDisk n) : 0 ≤ level i e := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.2
  have := e.abs_height_le.1
  unfold level
  linarith

theorem level_le (h : e ∈ rightSet n i) : level i e ≤ levelMax k := by
  unfold level levelMax
  rcases Nat.eq_zero_or_pos (i : ℕ) with h' | h'
  · rw [h', Nat.cast_zero]
    linarith [h.2.2.2 h']
  · have h₁ : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h'
    linarith [h.2.2.1 h']

/-- **The radius** `ρ`, `ρ² = (8/5 (k - 1 - i) + 1 + a)/(8/5 (k - 1) + 1)`. -/
def radius (i : Fin k) (e : TangentDisk n) : ℝ := √(level i e / levelMax k)

theorem radius_nonneg (i : Fin k) (e : TangentDisk n) : 0 ≤ radius i e := Real.sqrt_nonneg _

theorem radius_sq (i : Fin k) (e : TangentDisk n) : radius i e ^ 2 = level i e / levelMax k :=
  Real.sq_sqrt (div_nonneg (level_nonneg e) (levelMax_pos i).le)

theorem abs_radius_le (h : e ∈ rightSet n i) : |radius i e| ≤ 1 := by
  rw [abs_of_nonneg (radius_nonneg i e), radius]
  exact Real.sqrt_le_one.2 ((div_le_one (levelMax_pos i)).2 (level_le h))

theorem continuous_radius (i : Fin k) : Continuous (radius (n := n) i) :=
  Real.continuous_sqrt.comp ((continuous_const.add TangentDisk.continuous_height).div_const _)

/-! ### The two parts of the map -/

variable (k) in
/-- The factor `(√(D (1 - a)))⁻¹`, `D = 8/5 (k - 1) + 1`. -/
def lastFactor (e : TangentDisk n) : ℝ := (√(levelMax k * (1 - e.height)))⁻¹

theorem lastFactor_nonneg (e : TangentDisk n) : 0 ≤ lastFactor k e :=
  inv_nonneg.2 (Real.sqrt_nonneg _)

theorem continuousOn_lastFactor (i : Fin k) :
    ContinuousOn (lastFactor (n := n) k) {e | e.height ≤ 4 / 5} := by
  have hf : Continuous fun e : TangentDisk n => √(levelMax k * (1 - e.height)) :=
    Real.continuous_sqrt.comp
      (continuous_const.mul (continuous_const.sub TangentDisk.continuous_height))
  refine hf.continuousOn.inv₀ fun e (he : e.height ≤ 4 / 5) => ?_
  exact (Real.sqrt_pos.2 (mul_pos (levelMax_pos i) (by linarith))).ne'

theorem lastFactor_mul_norm (h : e ∈ rightSet n i) (hi : ¬(i : ℕ) + 1 < k) :
    lastFactor k e * ‖e.base‖ = radius i e := by
  have hD := levelMax_pos i
  have h₁ : 0 < 1 - e.height := by linarith [height_le h]
  refine (sq_eq_sq₀ (mul_nonneg (lastFactor_nonneg e) (norm_nonneg _)) (radius_nonneg i e)).1 ?_
  have hk : (k : ℝ) = (i : ℕ) + 1 := by exact_mod_cast (le_antisymm i.2 (not_lt.1 hi)).symm
  have h₃ : level i e = 1 + e.height := by
    unfold level
    rw [hk]
    ring
  rw [radius_sq, h₃, mul_pow, lastFactor, inv_pow, Real.sq_sqrt (mul_nonneg hD.le h₁.le),
    eq_sub_of_add_eq' e.height_sq_add]
  field_simp
  ring

theorem norm_lastFactor_smul (h : e ∈ rightSet n i) (hi : ¬(i : ℕ) + 1 < k) :
    ‖lastFactor k e • e.base‖ = radius i e := by
  rw [norm_smul, Real.norm_of_nonneg (lastFactor_nonneg e), lastFactor_mul_norm h hi]

theorem norm_lastFactor_smul_le (h : e ∈ rightSet n i) (hi : ¬(i : ℕ) + 1 < k) :
    ‖lastFactor k e • e.base‖ ≤ 1 := by
  rw [norm_lastFactor_smul h hi]
  exact (le_abs_self _).trans (abs_radius_le h)

/-- **The second part of the map**: the point with the coordinates `(a, t)` in the copy `i` goes to
`ψ^{k-1-i}(t)` with the second component multiplied by the radius. -/
def rightMap (i : Fin k) (e : rightSet n i) : SigmaPiece n :=
  if h : (i : ℕ) + 1 < k then
    ((plumbingPhi n ^ (k - 1 - i)) (e.1.torusPoint e.2.1 (base_ne_zero e.2 h))).scale
      (radius i e.1) (abs_radius_le e.2)
  else SigmaPiece.mk e.1.reflect.coord (lastFactor k e.1 • e.1.base)
    (norm_reflect_coord e.2) (norm_lastFactor_smul_le e.2 h)

theorem rightMap_eq_mk (e : rightSet n i) (h : ¬(i : ℕ) + 1 < k) :
    rightMap i e = SigmaPiece.mk e.1.reflect.coord (lastFactor k e.1 • e.1.base)
      (norm_reflect_coord e.2) (norm_lastFactor_smul_le e.2 h) := by
  unfold rightMap
  exact dite_eq_right h

theorem rightMap_eq_scale (e : rightSet n i) (hx : e.1.base ≠ 0) :
    rightMap i e = ((plumbingPhi n ^ (k - 1 - i)) (e.1.torusPoint e.2.1 hx)).scale
      (radius i e.1) (abs_radius_le e.2) := by
  by_cases h : (i : ℕ) + 1 < k
  · rw [rightMap, dite_eq_left h]
  · have h₁ : k - 1 - i = 0 := by omega
    rw [rightMap_eq_mk e h, h₁, plumbingPhi_pow_zero]
    refine SigmaPiece.ext ?_ ?_
    · rw [SigmaPiece.mk_fst, SigmaTorus.scale_fst, TangentDisk.torusPoint_fst]
    rw [SigmaPiece.mk_snd, SigmaTorus.scale_snd, TangentDisk.torusPoint_snd,
      ← lastFactor_mul_norm e.2 h, smul_smul, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), mul_one]

/-- The second component of the map has the norm `ρ`. -/
theorem norm_rightMap_snd (e : rightSet n i) : ‖(rightMap i e).snd‖ = radius i e.1 := by
  by_cases h : (i : ℕ) + 1 < k
  · rw [rightMap_eq_scale e (base_ne_zero e.2 h), SigmaTorus.scale_snd, norm_smul,
      SigmaTorus.norm_snd, mul_one, Real.norm_of_nonneg (radius_nonneg i e.1)]
  · rw [rightMap_eq_mk e h, SigmaPiece.mk_snd, norm_lastFactor_smul e.2 h]

theorem continuous_rightMap (i : Fin k) : Continuous (rightMap (n := n) i) := by
  have hb : Continuous fun e : rightSet n i => e.1.base :=
    TangentDisk.continuous_base.comp continuous_subtype_val
  have hr : Continuous fun e : rightSet n i => e.1.reflect :=
    TangentDisk.continuous_reflect.comp continuous_subtype_val
  have hc : Continuous fun e : rightSet n i => e.1.reflect.coord :=
    TangentDisk.continuousOn_coord.comp_continuous hr fun e => height_reflect_ne e.2
  by_cases h : (i : ℕ) + 1 < k
  · have hv : Continuous fun e : rightSet n i => ‖e.1.base‖⁻¹ • e.1.base :=
      (hb.norm.inv₀ fun e => norm_ne_zero_iff.2 (base_ne_zero e.2 h)).smul hb
    have ht : Continuous fun e : rightSet n i => e.1.torusPoint e.2.1 (base_ne_zero e.2 h) :=
      SigmaTorus.continuous_mk hc hv
        (fun e => (e.1.torusPoint e.2.1 (base_ne_zero e.2 h)).norm_fst)
        fun e => (e.1.torusPoint e.2.1 (base_ne_zero e.2 h)).norm_snd
    have h₁ : rightMap (n := n) i = fun e => ((plumbingPhi n ^ (k - 1 - i))
        (e.1.torusPoint e.2.1 (base_ne_zero e.2 h))).scale (radius i e.1) (abs_radius_le e.2) :=
      funext fun e => rightMap_eq_scale e (base_ne_zero e.2 h)
    have hψ := continuous_plumbingPhi_pow (n := n) (k - 1 - i)
    have h₂ := hψ.comp ht
    rw [h₁]
    exact SigmaPiece.continuous_mk (SigmaTorus.continuous_fst.comp h₂)
      (((continuous_radius i).comp continuous_subtype_val).smul
        (SigmaTorus.continuous_snd.comp h₂)) _ _
  · have hl : Continuous fun e : rightSet n i => lastFactor k e.1 :=
      (continuousOn_lastFactor i).comp_continuous continuous_subtype_val fun e => height_le e.2
    exact (SigmaPiece.continuous_mk hc (hl.smul hb) (fun e => norm_reflect_coord e.2)
      fun e => norm_lastFactor_smul_le e.2 h).congr fun e => (rightMap_eq_mk e h).symm

theorem smul_mem_rightSet (A : orthogonalGroup (Fin n) ℝ) (h : e ∈ rightSet n i) :
    A • e ∈ rightSet n i :=
  ⟨(TangentDisk.isUnit_smul_iff A e).2 h.1, h.2⟩

theorem radius_smul (A : orthogonalGroup (Fin n) ℝ) (e : TangentDisk n) :
    radius i (A • e) = radius i e := by
  rw [radius, radius, level, level, TangentDisk.height_smul]

theorem lastFactor_smul (A : orthogonalGroup (Fin n) ℝ) (e : TangentDisk n) :
    lastFactor k (A • e) = lastFactor k e := by
  rw [lastFactor, lastFactor, TangentDisk.height_smul]

theorem rightMap_smul (A : orthogonalGroup (Fin n) ℝ) (e : rightSet n i) :
    rightMap i ⟨A • e.1, smul_mem_rightSet A e.2⟩ = A • rightMap i e := by
  by_cases h : (i : ℕ) + 1 < k
  · have hx := base_ne_zero e.2 h
    have hx' := base_ne_zero (smul_mem_rightSet A e.2) h
    rw [rightMap_eq_scale e hx, rightMap_eq_scale _ hx',
      TangentDisk.torusPoint_smul A e.2.1 hx, plumbingPhi_pow_smul]
    refine SigmaPiece.ext ?_ ?_
    · rw [SigmaTorus.scale_fst, SigmaPiece.smul_fst, SigmaTorus.scale_fst, SigmaTorus.smul_fst]
    · rw [SigmaTorus.scale_snd, SigmaPiece.smul_snd, SigmaTorus.scale_snd, SigmaTorus.smul_snd,
        orthogonalGroup_smul_real_smul, radius_smul]
  · rw [rightMap_eq_mk _ h, rightMap_eq_mk _ h]
    refine SigmaPiece.ext ?_ ?_
    · rw [SigmaPiece.smul_fst, SigmaPiece.mk_fst, SigmaPiece.mk_fst, TangentDisk.reflect_smul,
        TangentDisk.coord_smul]
    · rw [SigmaPiece.smul_snd, SigmaPiece.mk_snd, SigmaPiece.mk_snd, TangentDisk.base_smul,
        orthogonalGroup_smul_real_smul, lastFactor_smul]

/-- **The first part of the map**: the unit vector over `(a, x)`, `a ≥ 0`, in the copy `0` goes to
`(y, x)`, `y` its transport to `x₀`, followed by `(x, y) ↦ (ε₁ x, ε₂ θ_x(y))`. -/
def leftMap (e₁ e₂ : ℤˣ) (e : TangentDisk n) (hu : e.IsUnit) (h : 0 ≤ e.height) : SigmaPiece n :=
  SigmaPiece.signTheta e₁ e₂ (SigmaPiece.mk e.coord e.base
    (TangentDisk.norm_coord_eq_one hu (by linarith)) (by
      nlinarith [e.height_sq_add, norm_nonneg e.base, sq_nonneg e.height]))

theorem norm_leftMap_snd (e₁ e₂ : ℤˣ) (hu : e.IsUnit) (h : 0 ≤ e.height) :
    ‖(leftMap e₁ e₂ e hu h).snd‖ = ‖e.base‖ :=
  SigmaPiece.norm_signTheta_snd ..

theorem continuous_leftMap (e₁ e₂ : ℤˣ) :
    Continuous fun e : {e : TangentDisk n | e.IsUnit ∧ 0 ≤ e.height} =>
      leftMap e₁ e₂ e.1 e.2.1 e.2.2 := by
  refine (SigmaPiece.continuous_signTheta e₁ e₂).comp (SigmaPiece.continuous_mk
    (TangentDisk.continuousOn_coord.comp_continuous continuous_subtype_val fun e h => ?_)
    (TangentDisk.continuous_base.comp continuous_subtype_val) _ _)
  have h₁ : e.1.height = -1 := h
  linarith [e.2.2]

theorem leftMap_smul (e₁ e₂ : ℤˣ) (A : orthogonalGroup (Fin n) ℝ) (hu : e.IsUnit)
    (h : 0 ≤ e.height) :
    leftMap e₁ e₂ (A • e) ((TangentDisk.isUnit_smul_iff A e).2 hu) h =
      A • leftMap e₁ e₂ e hu h := by
  refine Eq.trans ?_ (SigmaPiece.signTheta_smul e₁ e₂ A _)
  exact congrArg (SigmaPiece.signTheta e₁ e₂) (SigmaPiece.ext
    (by rw [SigmaPiece.smul_fst, SigmaPiece.mk_fst, SigmaPiece.mk_fst, TangentDisk.coord_smul])
    (by rw [SigmaPiece.smul_snd, SigmaPiece.mk_snd, SigmaPiece.mk_snd, TangentDisk.base_smul]))

theorem leftMap_injective {e₁ e₂ : ℤˣ} {e e' : TangentDisk n} {hu : e.IsUnit} {hu' : e'.IsUnit}
    {h : 0 ≤ e.height} {h' : 0 ≤ e'.height}
    (he : leftMap e₁ e₂ e hu h = leftMap e₁ e₂ e' hu' h') : e = e' := by
  have h₁ := SigmaPiece.signTheta_injective e₁ e₂ he
  have h₂ : e.coord = e'.coord := congrArg SigmaPiece.fst h₁
  have h₃ : e.base = e'.base := congrArg SigmaPiece.snd h₁
  refine TangentDisk.ext_coord (by linarith) ?_ h₃ h₂
  have h₄ := e.height_sq_add
  rw [h₃, ← e'.height_sq_add, add_left_inj] at h₄
  exact (sq_eq_sq₀ h h').1 h₄

/-- **The two parts agree over the equator** of the copy `0`. -/
theorem inl_leftMap_eq_inr_rightMap {e₁ e₂ : ℤˣ} (hk : 0 < k)
    (hs : ∀ a : SigmaTorus n, (sigmaPhi n ^ (k + 1)) (SigmaTorus.sign e₁ e₂ a.theta) =
      (plumbingPhi n ^ k) a.swap)
    (e : rightSet n (⟨0, hk⟩ : Fin k)) (h : e.1.height = 0) :
    (SigmaSpace.inl (leftMap e₁ e₂ e.1 e.2.1 h.ge) : SigmaSpace n ((k + 1 : ℕ) : ℤ)) =
      SigmaSpace.inr (rightMap ⟨0, hk⟩ e) := by
  have hb : ‖e.1.base‖ = 1 := by
    have h₁ := e.1.height_sq_add
    rw [h] at h₁
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
  have hx : e.1.base ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  have hu : ‖e.1.coord‖ = 1 := TangentDisk.norm_coord_eq_one e.2.1 (by rw [h]; norm_num)
  let a : SigmaTorus n := SigmaTorus.mk e.1.coord e.1.base hu hb
  have h₁ : leftMap e₁ e₂ e.1 e.2.1 h.ge = (SigmaTorus.sign e₁ e₂ a.theta).val := by
    rw [← SigmaPiece.signTheta_val, leftMap]
    refine congrArg (SigmaPiece.signTheta e₁ e₂) (SigmaPiece.ext ?_ ?_)
    · rw [SigmaPiece.mk_fst, SigmaTorus.fst_val, SigmaTorus.mk_fst]
    · rw [SigmaPiece.mk_snd, SigmaTorus.snd_val, SigmaTorus.mk_snd]
  have h₂ : (plumbingPhi n ^ k) a.swap =
      (plumbingPhi n ^ (k - 1)) (e.1.torusPoint e.2.1 hx) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [plumbingPhi_pow_succ, TangentDisk.torusPoint_eq]
    congr 2
    refine SigmaTorus.ext ?_ ?_
    · rw [SigmaTorus.swap_fst, SigmaTorus.mk_snd, SigmaTorus.mk_fst, hb, inv_one, one_smul]
    · rw [SigmaTorus.swap_snd, SigmaTorus.mk_fst, SigmaTorus.mk_snd]
  have h₃ : radius (⟨0, hk⟩ : Fin k) e.1 = 1 := by
    rw [radius, level, levelMax, h]
    change √((8 / 5 * ((k : ℝ) - 1 - ((0 : ℕ) : ℝ)) + 1 + 0) / _) = 1
    rw [Nat.cast_zero, sub_zero, add_zero, div_self, Real.sqrt_one]
    exact (levelMax_pos (⟨0, hk⟩ : Fin k)).ne'
  rw [h₁, SigmaSpace.inl_torus, zpow_natCast]
  refine congrArg SigmaSpace.inr ?_
  have h₅ : k - 1 - ((⟨0, hk⟩ : Fin k) : ℕ) = k - 1 := Nat.sub_zero _
  rw [rightMap_eq_scale e hx, h₅]
  have h₄ := hs a
  rw [h₂] at h₄
  rw [h₄]
  refine SigmaPiece.ext ?_ ?_
  · rw [SigmaTorus.fst_val, SigmaTorus.scale_fst]
  · rw [SigmaTorus.snd_val, SigmaTorus.scale_snd, h₃, one_smul]

/-- **The map respects the plumbing.** -/
theorem rightMap_eq_of_plumbingGlue {p q : PlumbingPieces n k} (h : PlumbingGlue p q)
    (hp : p.2 ∈ rightSet n p.1) (hq : q.2 ∈ rightSet n q.1) :
    rightMap p.1 ⟨p.2, hp⟩ = rightMap q.1 ⟨q.2, hq⟩ := by
  have h₀ := h.1
  have hi : (p.1 : ℕ) + 1 < k := by rw [h.1]; exact q.1.2
  have hx := base_ne_zero hp hi
  have hx' : q.2.base ≠ 0 :=
    TangentDisk.base_ne_zero_iff.2 ⟨by linarith [h.height_snd], by linarith [height_le hq]⟩
  obtain ⟨h₁, h₂, h₃⟩ := h.torusPoint_eq hp.1 hq.1 hx hx'
  have h₄ : k - 1 - p.1 = (k - 1 - q.1) + 1 := by omega
  have h₅ : (plumbingPhi n ^ (k - 1 - p.1)) (p.2.torusPoint hp.1 hx) =
      (plumbingPhi n ^ (k - 1 - q.1)) (q.2.torusPoint hq.1 hx') := by
    rw [h₃, h₄, plumbingPhi_pow_succ]
  have h₆ : radius p.1 p.2 = radius q.1 q.2 := by
    rw [radius, radius, level, level, h₁, h₂, ← h.1]
    congr 2
    push_cast
    ring
  rw [rightMap_eq_scale ⟨p.2, hp⟩ hx, rightMap_eq_scale ⟨q.2, hq⟩ hx']
  refine SigmaPiece.ext (congrArg SigmaTorus.fst h₅) ?_
  rw [SigmaTorus.scale_snd, SigmaTorus.scale_snd]
  exact congrArg₂ _ h₆ (congrArg SigmaTorus.snd h₅)

end PlumbingBoundary

end TopComb
