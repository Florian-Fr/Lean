module

public import TopComb.AntipodalCoincidence.Theorem
public import TopComb.Simplicial.StraightLine

/-!
# Urysohn widths of the unit sphere

The `k`-th Urysohn width of a metric space `X` is the infimum, over the continuous maps `f` of `X`
to a finite simplicial complex of dimension at most `k`, of the largest diameter of a fibre of `f`
(`TopComb.AntipodalCoincidence.urysohnWidth`). For the unit sphere `Sⁿ`, `n ≥ 1`, with the Euclidean
distance, the width is `2` for `k ≤ n / 2` and less than `2` for `k > n / 2`
(E. V. Shchepin, *On a problem of L. A. Tumarkin*, Sov. Math. Dokl. 15 (1974), 1024–1026).

* `TopComb.AntipodalCoincidence.urysohnWidth_sphere_eq_two`: the width is `2` for `1 ≤ n`,
  `2k ≤ n`. This is the antipodal coincidence theorem `exists_antipodal_coincidence`.
* `TopComb.AntipodalCoincidence.exists_map_without_antipodal_coincidence`: for `n < 2k` there is a
  map of `Sⁿ` to a finite `k`-dimensional complex with `f x ≠ f (-x)` for all `x`. The complex is
  the cone over the join of `k` copies of three points, a triangulation of the product of `k`
  triods, and `f` is, on each of `k` pairs of coordinates, the map of the plane to the triod given
  by `p ↦ max (0, ⟨p, ω⟩ - |p| / 2)` for the three cube roots of unity `ω`.
* `TopComb.AntipodalCoincidence.urysohnWidth_sphere_lt_two`: the width is less than `2` for
  `n < 2k`.
* `TopComb.AntipodalCoincidence.urysohnWidth_sphere_eq_two_iff`: the two cases together.
-/

@[expose] public section

noncomputable section

open Set Finset AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ENNReal

namespace TopComb.AntipodalCoincidence

open Examples

/-! ### The map of the plane to the triod -/

/-- The first coordinates of the cube roots of unity. -/
def rootFst : Fin 3 → ℝ := ![1, -(1 / 2), -(1 / 2)]

/-- The second coordinates of the cube roots of unity. -/
def rootSnd : Fin 3 → ℝ := ![0, √3 / 2, -(√3 / 2)]

/-- The coordinates of the map of the plane to the triod. -/
def triod (a : Fin 3) (u v : ℝ) : ℝ :=
  max 0 (rootFst a * u + rootSnd a * v - √(u ^ 2 + v ^ 2) / 2)

theorem triod_nonneg (a : Fin 3) (u v : ℝ) : 0 ≤ triod a u v := le_max_left _ _

theorem rootFst_mul_add_le (a : Fin 3) (u v : ℝ) :
    rootFst a * u + rootSnd a * v ≤ √(u ^ 2 + v ^ 2) := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine Real.le_sqrt_of_sq_le ?_
  fin_cases a <;> simp only [rootFst, rootSnd] <;> norm_num [Matrix.cons_val_zero]
  · nlinarith [sq_nonneg v]
  · nlinarith [sq_nonneg (√3 / 2 * u + 1 / 2 * v)]
  · nlinarith [sq_nonneg (√3 / 2 * u - 1 / 2 * v)]

theorem triod_le (a : Fin 3) (u v : ℝ) : triod a u v ≤ √(u ^ 2 + v ^ 2) / 2 := by
  have := rootFst_mul_add_le a u v
  exact max_le (by positivity) (by linarith)

/-- At most one coordinate is nonzero. -/
theorem triod_eq_of_ne_zero {a b : Fin 3} {u v : ℝ} (ha : triod a u v ≠ 0)
    (hb : triod b u v ≠ 0) : a = b := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key (c : Fin 3) (hc : triod c u v ≠ 0) :
      √(u ^ 2 + v ^ 2) / 2 < rootFst c * u + rootSnd c * v := by
    by_contra h
    exact hc (max_eq_left (by linarith))
  have h0 := rootFst_mul_add_le 0 (-u) (-v)
  have h1 := rootFst_mul_add_le 1 (-u) (-v)
  have h2 := rootFst_mul_add_le 2 (-u) (-v)
  rw [neg_sq, neg_sq] at h0 h1 h2
  have ha' := key a ha
  have hb' := key b hb
  by_contra hab
  simp only [rootFst, rootSnd, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  fin_cases a <;> fin_cases b <;> first
    | exact hab rfl
    | (simp only [rootFst, rootSnd, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha' hb'
       linarith)

/-- The map of the plane to the triod separates `p` and `-p` for `p ≠ 0`. -/
theorem eq_zero_of_triod_neg {u v : ℝ} (h : ∀ a, triod a u v = triod a (-u) (-v)) :
    u = 0 ∧ v = 0 := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set r := √(u ^ 2 + v ^ 2) with hr
  have hr2 : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have key (a : Fin 3) : (rootFst a * u + rootSnd a * v) ^ 2 ≤ (r / 2) ^ 2 := by
    have h' := h a
    rw [triod, triod, neg_sq, neg_sq, ← hr] at h'
    rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ r / 2), abs_le]
    by_cases h1 : rootFst a * u + rootSnd a * v - r / 2 ≤ 0
    · rw [max_eq_left h1] at h'
      have := le_max_right 0 (rootFst a * -u + rootSnd a * -v - r / 2)
      rw [← h'] at this
      constructor <;> linarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at h'
      linarith
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  simp only [rootFst, rootSnd, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]

theorem continuous_triod (a : Fin 3) : Continuous fun p : ℝ × ℝ => triod a p.1 p.2 := by
  unfold triod
  fun_prop

/-! ### The cone over the join of `k` copies of three points -/

/-- The cone over the join of `k` copies of three points: the apex is `none`, and a face contains at
most one of the three points of each copy. -/
def triodCone (k : ℕ) : AbstractSimplicialComplex (Option (Fin k × Fin 3)) where
  faces := {σ | σ.Nonempty ∧ ∀ j a b, some (j, a) ∈ σ → some (j, b) ∈ σ → a = b}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hσ⟩
    exact ⟨hne, fun τ hτ hτne => ⟨hτne, fun j a b ha hb => hσ j a b (hτ ha) (hτ hb)⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, fun j a b ha hb => by
    rw [Finset.mem_singleton] at ha hb
    exact (Prod.ext_iff.mp (Option.some_injective _ (ha.trans hb.symm))).2⟩

theorem mem_triodCone {k : ℕ} {σ : Finset (Option (Fin k × Fin 3))} :
    σ ∈ triodCone k ↔ σ.Nonempty ∧ ∀ j a b, some (j, a) ∈ σ → some (j, b) ∈ σ → a = b := Iff.rfl

/-- The cone has dimension at most `k`. -/
theorem card_le_of_mem_triodCone {k : ℕ} {σ : Finset (Option (Fin k × Fin 3))}
    (hσ : σ ∈ triodCone k) : σ.card ≤ k + 1 := by
  classical
  have h : Set.InjOn (Option.map Prod.fst) (σ : Set (Option (Fin k × Fin 3))) := by
    rintro (_ | ⟨j, a⟩) hx (_ | ⟨j', b⟩) hy hxy
    · rfl
    · simp at hxy
    · simp at hxy
    · obtain rfl : j = j' := by simpa using hxy
      rw [(mem_triodCone.mp hσ).2 j a b hx hy]
  calc σ.card = (σ.image (Option.map Prod.fst)).card := (Finset.card_image_of_injOn h).symm
    _ ≤ Fintype.card (Option (Fin k)) := Finset.card_le_univ _
    _ = k + 1 := by simp

/-! ### The map of the sphere -/

section Map

variable {n k : ℕ}

/-- The `i`-th coordinate of a point, `0` for `i > n`. -/
def coord (x : Sphere n) (i : ℕ) : ℝ :=
  if h : i < n + 1 then (x : EuclideanSpace ℝ (Fin (n + 1))) ⟨i, h⟩ else 0

theorem coord_neg (x : Sphere n) (i : ℕ) : coord (-x) i = -coord x i := by
  unfold coord
  split_ifs
  · rfl
  · simp

theorem continuous_coord (i : ℕ) : Continuous fun x : Sphere n => coord x i := by
  unfold coord
  by_cases h : i < n + 1
  · simp only [h, ↓reduceDIte]
    fun_prop
  · simp only [h, ↓reduceDIte]
    exact continuous_const

theorem abs_coord_le (x : Sphere n) (i : ℕ) : |coord x i| ≤ 1 := by
  unfold coord
  split_ifs with h
  · have := PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin (n + 1))) ⟨i, h⟩
    rwa [mem_sphere_zero_iff_norm.mp x.2, Real.norm_eq_abs] at this
  · simp

/-- The barycentric coordinates of the map to the cone. -/
def triodWeight (k : ℕ) (x : Sphere n) : Option (Fin k × Fin 3) → ℝ
  | some (j, a) => triod a (coord x (2 * j)) (coord x (2 * j + 1)) / (3 * k)
  | none => 1 - ∑ q : Fin k × Fin 3, triod q.2 (coord x (2 * q.1)) (coord x (2 * q.1 + 1)) / (3 * k)

theorem sum_triodWeight (x : Sphere n) : ∑ v, triodWeight k x v = 1 := by
  rw [Fintype.sum_option]
  simp only [triodWeight]
  ring

theorem triodWeight_some_nonneg (x : Sphere n) (q : Fin k × Fin 3) :
    0 ≤ triodWeight k x (some q) := div_nonneg (triod_nonneg _ _ _) (by positivity)

theorem triodWeight_none_nonneg (x : Sphere n) : 0 ≤ triodWeight k x none := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [triodWeight]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h (q : Fin k × Fin 3) : triod q.2 (coord x (2 * q.1)) (coord x (2 * q.1 + 1)) / (3 * k) ≤
      1 / (3 * k) := by
    gcongr
    refine (triod_le _ _ _).trans ?_
    have h1 := abs_le.mp (abs_coord_le x (2 * q.1))
    have h2 := abs_le.mp (abs_coord_le x (2 * q.1 + 1))
    have h4 : √(coord x (2 * q.1) ^ 2 + coord x (2 * q.1 + 1) ^ 2) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    linarith
  have hs := Finset.sum_le_sum fun q (_ : q ∈ (Finset.univ : Finset (Fin k × Fin 3))) => h q
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul] at hs
  have : ((k * 3 : ℕ) : ℝ) * (1 / (3 * k)) = 1 := by push_cast; field_simp
  change 0 ≤ 1 - _
  linarith

/-- The map of the sphere to the cone over the join of `k` copies of three points. -/
def toTriodCone (n k : ℕ) : C(Sphere n, (triodCone k).Realization) where
  toFun x := ⟨Finsupp.equivFunOnFinite.symm (triodWeight k x), by
    rw [TauCeti.mem_standardGeometricComplex_space_iff]
    refine ⟨?_, ?_, ?_, fun j a b ha hb => ?_⟩
    · rintro (_ | q)
      · exact triodWeight_none_nonneg x
      · exact triodWeight_some_nonneg x q
    · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact sum_triodWeight x
    · rw [Finsupp.support_nonempty_iff]
      intro h
      have := sum_triodWeight (k := k) x
      have h0 : ∀ v ∈ Finset.univ, triodWeight k x v = 0 := fun v _ => DFunLike.congr_fun h v
      rw [Finset.sum_eq_zero h0] at this
      exact zero_ne_one this
    · rw [Finsupp.mem_support_iff] at ha hb
      exact triod_eq_of_ne_zero (div_ne_zero_iff.mp ha).1 (div_ne_zero_iff.mp hb).1⟩
  continuous_toFun := by
    refine TopComb.Simplicial.continuous_realization_of_finite_faces (Set.toFinite _) ?_
    have h (q : Fin k × Fin 3) : Continuous fun x : Sphere n =>
        triod q.2 (coord x (2 * q.1)) (coord x (2 * q.1 + 1)) / (3 * k) :=
      ((continuous_triod q.2).comp ((continuous_coord _).prodMk (continuous_coord _))).div_const _
    rintro (_ | q)
    · exact continuous_const.sub (continuous_finsetSum _ fun q _ => h q)
    · exact h q

/-- For `n < 2k` the map of `Sⁿ` to the cone separates every pair of antipodal points. -/
theorem toTriodCone_ne (hn : n < 2 * k) (x : Sphere n) :
    toTriodCone n k x ≠ toTriodCone n k (-x) := by
  intro h
  have hk : (0 : ℝ) < 3 * k := by
    have : 0 < k := by omega
    positivity
  have hw (j : Fin k) (a : Fin 3) : triod a (coord x (2 * j)) (coord x (2 * j + 1)) =
      triod a (-coord x (2 * j)) (-coord x (2 * j + 1)) := by
    have h1 := DFunLike.congr_fun (congrArg Subtype.val h) (some (j, a))
    change triod a _ _ / (3 * k) = triod a _ _ / (3 * k) at h1
    rwa [div_left_inj₀ hk.ne', coord_neg, coord_neg] at h1
  have hc (i : ℕ) (hi : i < 2 * k) : coord x i = 0 := by
    have h1 := eq_zero_of_triod_neg (hw ⟨i / 2, by omega⟩)
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · have := h1.1
      rwa [show 2 * (i / 2) = i by omega] at this
    · have := h1.2
      rwa [show 2 * (i / 2) + 1 = i by omega] at this
  have h0 : (x : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    ext i
    have := hc i (by omega)
    rwa [coord, dite_eq_left i.2] at this
  have h1 := mem_sphere_zero_iff_norm.mp x.2
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- **Sharpness of the antipodal coincidence theorem** (E. V. Shchepin, *On a problem of
L. A. Tumarkin*, 1974): for `n < 2k` there are a finite simplicial complex `K` whose faces have at
most `k + 1` vertices and a continuous map `f : Sⁿ → |K|` with `f x ≠ f (-x)` for all `x`. -/
theorem exists_map_without_antipodal_coincidence (hn : n < 2 * k) :
    ∃ (ι : Type) (_ : Finite ι) (K : AbstractSimplicialComplex ι)
      (f : C(Sphere n, K.Realization)), (∀ σ ∈ K, σ.card ≤ k + 1) ∧ ∀ x, f x ≠ f (-x) :=
  ⟨_, inferInstance, triodCone k, toTriodCone n k, fun _ => card_le_of_mem_triodCone,
    toTriodCone_ne hn⟩

end Map

/-! ### Urysohn widths -/

/-- The `k`-th **Urysohn width** of a metric space `X`: the infimum over the continuous maps `f` of
`X` to a finite simplicial complex whose faces have at most `k + 1` vertices of the supremum of the
diameters of the fibres of `f`. -/
def urysohnWidth (k : ℕ) (X : Type*) [PseudoEMetricSpace X] : ℝ≥0∞ :=
  ⨅ (ι : Type) (_ : Finite ι) (K : AbstractSimplicialComplex ι) (_ : ∀ σ ∈ K, σ.card ≤ k + 1)
    (f : C(X, K.Realization)), ⨆ y, Metric.ediam (f ⁻¹' {y})

theorem urysohnWidth_le {k : ℕ} {X : Type*} [PseudoEMetricSpace X] {ι : Type} [Finite ι]
    {K : AbstractSimplicialComplex ι} (hK : ∀ σ ∈ K, σ.card ≤ k + 1) (f : C(X, K.Realization)) :
    urysohnWidth k X ≤ ⨆ y, Metric.ediam (f ⁻¹' {y}) :=
  iInf_le_of_le ι (iInf_le_of_le inferInstance (iInf_le_of_le K (iInf_le_of_le hK (iInf_le _ f))))

section Sphere

variable {n k : ℕ}

theorem dist_neg_self_sphere (x : Sphere n) : dist x (-x) = 2 := by
  rw [Subtype.dist_eq, dist_eq_norm, coe_neg_sphere, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
    mem_sphere_zero_iff_norm.mp x.2]
  norm_num

theorem dist_le_two (x y : Sphere n) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  refine (norm_sub_le _ _).trans ?_
  rw [mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2]
  norm_num

theorem eq_neg_of_dist_eq_two {x y : Sphere n} (h : dist x y = 2) : y = -x := by
  rw [Subtype.dist_eq, dist_eq_norm, sub_eq_add_neg] at h
  have hx := mem_sphere_zero_iff_norm.mp x.2
  have hy : ‖-(y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
    rw [norm_neg, mem_sphere_zero_iff_norm.mp y.2]
  have := eq_of_norm_eq_of_norm_add_eq (hx.trans hy.symm) (by rw [h, hx, hy]; norm_num)
  refine Subtype.ext ?_
  rw [coe_neg_sphere, this, neg_neg]

theorem ediam_sphere_le (s : Set (Sphere n)) : Metric.ediam s ≤ 2 := by
  refine Metric.ediam_le fun x _ y _ => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using dist_le_two x y)

/-- The width of `Sⁿ` is `2` for `n ≥ 1` and `k ≤ n / 2` (E. V. Shchepin, *On a problem of
L. A. Tumarkin*, 1974). -/
theorem urysohnWidth_sphere_eq_two (hn : 1 ≤ n) (hk : 2 * k ≤ n) :
    urysohnWidth k (Sphere n) = 2 := by
  refine le_antisymm ?_ ?_
  · refine (urysohnWidth_le (ι := Unit) (K := ⊤) (fun σ _ => ?_)
      (ContinuousMap.const _ (AbstractSimplicialComplex.vertex ⊤ ()))).trans
        (iSup_le fun _ => ediam_sphere_le _)
    exact (Finset.card_le_univ σ).trans (by simp)
  · refine le_iInf fun ι => le_iInf fun _ => le_iInf fun K => le_iInf fun hK => le_iInf fun f => ?_
    obtain ⟨x, hx⟩ := exists_antipodal_coincidence hn hk hK f
    refine le_iSup_of_le (f x) ?_
    have := Metric.edist_le_ediam_of_mem (s := f ⁻¹' {f x}) (x := x) (y := -x) rfl hx.symm
    rwa [edist_dist, dist_neg_self_sphere, ENNReal.ofReal_ofNat] at this

/-- The width of `Sⁿ` is less than `2` for `k > n / 2` (E. V. Shchepin, *On a problem of
L. A. Tumarkin*, 1974). -/
theorem urysohnWidth_sphere_lt_two (hn : n < 2 * k) : urysohnWidth k (Sphere n) < 2 := by
  let f := toTriodCone n k
  refine (urysohnWidth_le (fun _ => card_le_of_mem_triodCone) f).trans_lt ?_
  let Z : Set (Sphere n × Sphere n) := {p | f p.1 = f p.2}
  have hZ : IsCompact Z := (isClosed_eq (by fun_prop) (by fun_prop)).isCompact
  obtain ⟨x₀⟩ := sphere_nonempty n
  obtain ⟨p, hp, hmax⟩ : ∃ p ∈ Z, ∀ q ∈ Z, dist q.1 q.2 ≤ dist p.1 p.2 := by
    obtain ⟨p, hp, hmax⟩ := hZ.exists_isMaxOn ⟨(x₀, x₀), rfl⟩
      (continuous_dist (α := Sphere n)).continuousOn
    exact ⟨p, hp, isMaxOn_iff.mp hmax⟩
  have hlt : dist p.1 p.2 < 2 := lt_of_le_of_ne (dist_le_two _ _) fun h => by
    have h1 : f p.1 = f p.2 := hp
    rw [eq_neg_of_dist_eq_two h] at h1
    exact toTriodCone_ne hn p.1 h1
  calc ⨆ y, Metric.ediam (f ⁻¹' {y}) ≤ ENNReal.ofReal (dist p.1 p.2) :=
        iSup_le fun y => Metric.ediam_le fun a ha b hb => by
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal
            (hmax (a, b) (Eq.trans (Set.mem_singleton_iff.mp ha)
              (Set.mem_singleton_iff.mp hb).symm))
    _ < ENNReal.ofReal 2 := (ENNReal.ofReal_lt_ofReal_iff two_pos).mpr hlt
    _ = 2 := ENNReal.ofReal_ofNat 2

/-- **Shchepin's theorem** (E. V. Shchepin, *On a problem of L. A. Tumarkin*, Sov. Math. Dokl. 15
(1974), 1024–1026): the `k`-th Urysohn width of the unit sphere `Sⁿ`, `n ≥ 1`, with the Euclidean
distance is equal to the diameter `2` if and only if `k ≤ n / 2`; for `k > n / 2` it is
smaller. -/
theorem urysohnWidth_sphere_eq_two_iff (hn : 1 ≤ n) : urysohnWidth k (Sphere n) = 2 ↔ 2 * k ≤ n :=
  ⟨fun h => not_lt.mp fun hk => (urysohnWidth_sphere_lt_two hk).ne h,
    urysohnWidth_sphere_eq_two hn⟩

end Sphere

end TopComb.AntipodalCoincidence
