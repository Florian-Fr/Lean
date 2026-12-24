module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalPairs
public import TopComb.EquivariantHomotopy.StableTheory.OrbitCollapse

/-!
# The unit sphere of a representation and maps into representation spheres

Let `V` be a complex representation of a finite group, with the invariant norm
`TopComb.ComplexRep.gauge`.

* `ComplexRep.Sphere V`: the unit sphere `S(V)`; `ComplexRep.dir v`: the point `v / |v|` of `S(V)`;
* `ComplexRep.dirElim v Φ t`: the value `Φ(v / |v|)` for `v ≠ 0` and `t` for `v = 0`; a criterion
  for continuity is `continuous_dirElim`;
* `ComplexRep.homog w b`: the point `w / b` of the sphere `S^W`, which is `∞` for `b ≤ 0`. It is
  continuous in `(w, b)` away from `(0, 0)` (`continuous_homog`), and `continuous_homog_extend` is a
  criterion for the continuity of an extension to a one-point compactification.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti OnePoint Filter

universe u v w

namespace TopComb

open PointedGSpace

namespace ComplexRep

/-! ### The unit sphere -/

section Sphere

variable {G : Type u} [Group G] [Finite G] (V : ComplexRep G)

/-- **The unit sphere `S(V)`** of a complex representation with respect to the invariant norm. -/
def Sphere : Type u := {p : ULift.{u} V // V.gauge p.down = 1}

instance : TopologicalSpace V.Sphere :=
  inferInstanceAs (TopologicalSpace {p : ULift.{u} V // V.gauge p.down = 1})

variable {V}

/-- The vector given by a point of the unit sphere. -/
def Sphere.vec (s : V.Sphere) : V := s.1.down

theorem Sphere.gauge_vec (s : V.Sphere) : V.gauge s.vec = 1 := s.2

theorem Sphere.ext {s t : V.Sphere} (h : s.vec = t.vec) : s = t := Subtype.ext (ULift.ext h)

theorem Sphere.continuous_vec : Continuous (Sphere.vec (V := V)) :=
  continuous_uliftDown.comp continuous_subtype_val

instance : MulAction G V.Sphere where
  smul g s := ⟨⟨g • s.vec⟩, (V.gauge_smul g _).trans s.2⟩
  one_smul s := Sphere.ext (one_smul G s.vec)
  mul_smul g h s := Sphere.ext (mul_smul g h s.vec)

theorem Sphere.vec_smul (g : G) (s : V.Sphere) : (g • s).vec = g • s.vec := rfl

/-- Continuity of functions into the unit sphere. -/
theorem Sphere.continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → V.Sphere} :
    Continuous f ↔ Continuous fun z ↦ (f z).vec :=
  ⟨fun h ↦ Sphere.continuous_vec.comp h, fun h ↦ (continuous_uliftUp.comp h).subtype_mk _⟩

instance [TopologicalSpace G] [DiscreteTopology G] : ContinuousSMul G V.Sphere :=
  ⟨Sphere.continuous_iff.2 (continuous_prod_of_discrete_left.2 fun g ↦
    (V.continuous_smul_const g).comp Sphere.continuous_vec)⟩

theorem gauge_pos {v : V} (h : v ≠ 0) : 0 < V.gauge v :=
  (V.gauge_nonneg v).lt_of_ne fun h' ↦ h (V.eq_zero_of_gauge h'.symm)

theorem Sphere.vec_ne_zero (s : V.Sphere) : s.vec ≠ 0 := fun h ↦ by
  have := s.gauge_vec
  rw [h, V.gauge_zero] at this
  exact zero_ne_one this

/-- The point `v / |v|` of the unit sphere. -/
def dir (v : V) (h : v ≠ 0) : V.Sphere :=
  ⟨⟨(V.gauge v)⁻¹ • v⟩, by
    rw [gauge_real_smul, abs_of_pos (inv_pos.2 (gauge_pos h)), inv_mul_cancel₀ (gauge_pos h).ne']⟩

theorem vec_dir (v : V) (h : v ≠ 0) : (dir v h).vec = (V.gauge v)⁻¹ • v := rfl

theorem dir_real_smul {t : ℝ} (ht : 0 < t) (v : V) (h : v ≠ 0) (h') : dir (t • v) h' = dir v h := by
  refine Sphere.ext ?_
  rw [vec_dir, vec_dir, gauge_real_smul, abs_of_pos ht, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ ht.ne', one_mul]

theorem dir_smul (g : G) (v : V) (h : v ≠ 0) (h') : dir (g • v) h' = g • dir v h := by
  refine Sphere.ext ?_
  rw [vec_dir, Sphere.vec_smul, vec_dir, gauge_smul]
  exact (smul_comm g _ v).symm

theorem dir_vec (s : V.Sphere) (h) : dir s.vec h = s :=
  Sphere.ext (by rw [vec_dir, s.gauge_vec, inv_one, one_smul])

theorem dir_congr {v w : V} (e : v = w) (h : v ≠ 0) (h') : dir v h = dir w h' := by subst e; rfl

open scoped Classical in
/-- The value `Φ(v / |v|)` for `v ≠ 0` and `t` for `v = 0`. -/
def dirElim {T : Type*} (v : V) (Φ : V.Sphere → T) (t : T) : T :=
  if h : v ≠ 0 then Φ (dir v h) else t

theorem dirElim_of_ne {T : Type*} {v : V} (h : v ≠ 0) (Φ : V.Sphere → T) (t : T) :
    dirElim v Φ t = Φ (dir v h) := dite_eq_left h

theorem dirElim_zero {T : Type*} (Φ : V.Sphere → T) (t : T) : dirElim (0 : V) Φ t = t :=
  dite_eq_right fun h ↦ h rfl

theorem dirElim_of_eq_zero {T : Type*} {v : V} (h : v = 0) (Φ : V.Sphere → T) (t : T) :
    dirElim v Φ t = t := by
  rw [h, dirElim_zero]

theorem dirElim_real_smul {T : Type*} {c : ℝ} (hc : 0 < c) (v : V) (Φ : V.Sphere → T) (t : T) :
    dirElim (c • v) Φ t = dirElim v Φ t := by
  by_cases hv : v = 0
  · rw [hv, smul_zero]
  · rw [dirElim_of_ne hv, dirElim_of_ne (smul_ne_zero hc.ne' hv), dir_real_smul hc _ hv]

theorem dirElim_eq {T : Type*} (v : V) {Φ : V.Sphere → T} {t : T} (h : ∀ s, Φ s = t) :
    dirElim v Φ t = t := by
  by_cases hv : v = 0
  · rw [hv, dirElim_zero]
  · rw [dirElim_of_ne hv, h]

theorem apply_dirElim {T T' : Type*} (k : T → T') (v : V) (Φ : V.Sphere → T) (t : T) :
    k (dirElim v Φ t) = dirElim v (fun s ↦ k (Φ s)) (k t) := by
  by_cases hv : v = 0
  · rw [hv, dirElim_zero, dirElim_zero]
  · rw [dirElim_of_ne hv, dirElim_of_ne hv]

/-- **Continuity of `z ↦ Φ(z, v(z) / |v(z)|)`**, extended by `t(z)` for `v(z) = 0`. -/
theorem continuous_dirElim {Z T : Type*} [TopologicalSpace Z] [TopologicalSpace T] {v : Z → V}
    (hv : Continuous v) {Φ : Z → V.Sphere → T} 
    (hΦ : ContinuousOn (fun p : Z × V.Sphere ↦ Φ p.1 p.2) {p | v p.1 ≠ 0})
    {t : Z → T} (ht : Continuous t)
    (h : ∀ z, v z = 0 → ∀ᶠ z' in 𝓝 z, ∀ s, Φ z' s = t z') :
    Continuous fun z ↦ dirElim (v z) (Φ z) (t z) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases hz : v z = 0
  · refine ht.continuousAt.congr ?_
    filter_upwards [h z hz] with z' hz' using (dirElim_eq _ hz').symm
  · have hO : IsOpen {z | v z ≠ 0} := isOpen_ne_fun hv continuous_const
    have h1 : Continuous fun z : {z | v z ≠ 0} ↦ Φ z.1 (dir (v z.1) z.2) := by
      refine hΦ.comp_continuous (f := fun z : {z | v z ≠ 0} ↦ (z.1, dir (v z.1) z.2))
        (continuous_subtype_val.prodMk (Sphere.continuous_iff.2 ?_)) fun z ↦ z.2
      exact ((V.continuous_gauge.comp (hv.comp continuous_subtype_val)).inv₀
        fun z ↦ (gauge_pos z.2).ne').smul (hv.comp continuous_subtype_val)
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, hz⟩)).1 ?_
    exact h1.continuousAt.congr (.of_forall fun z ↦ (dirElim_of_ne z.2 _ _).symm)

end Sphere

/-! ### Points of `S^W` in homogeneous coordinates -/

section Homogeneous

variable {G : Type v} [Group G] [Finite G] {V W : ComplexRep G}

/-- **The point `w / b` of `S^W`**, which is `∞` for `b ≤ 0`. -/
def homog (w : W) (b : ℝ) : OnePoint W := if 0 < b then ((b⁻¹ • w : W) : OnePoint W) else ∞

omit [Finite G] in
theorem homog_of_pos {b : ℝ} (hb : 0 < b) (w : W) : homog w b = ((b⁻¹ • w : W) : OnePoint W) :=
  ite_eq_left hb

omit [Finite G] in
theorem homog_of_nonpos {b : ℝ} (hb : b ≤ 0) (w : W) : homog w b = ∞ := ite_eq_right hb.not_gt

omit [Finite G] in
theorem homog_one (w : W) : homog w 1 = (w : OnePoint W) := by
  rw [homog_of_pos one_pos, inv_one, one_smul]

omit [Finite G] in
theorem homog_smul (g : G) (w : W) (b : ℝ) : homog (g • w) b = g • homog w b := by
  by_cases hb : 0 < b
  · rw [homog_of_pos hb, homog_of_pos hb]
    exact congrArg _ (smul_comm g _ w).symm
  · rw [homog_of_nonpos (not_lt.1 hb), homog_of_nonpos (not_lt.1 hb)]
    rfl

omit [Finite G] in
/-- The coordinates are homogeneous. -/
theorem homog_real_smul {t : ℝ} (ht : 0 < t) (w : W) (b : ℝ) :
    homog (t • w) (t * b) = homog w b := by
  by_cases hb : 0 < b
  · rw [homog_of_pos hb, homog_of_pos (mul_pos ht hb), smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ ht.ne', one_mul]
  · rw [homog_of_nonpos (not_lt.1 hb),
      homog_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.1 hb))]

/-- A function into `S^W` converges to `∞` if the invariant norms of its values tend to infinity. -/
theorem tendsto_infty_of_gauge {T : Type*} {l : Filter T} {f : T → OnePoint W}
    (h : ∀ R : ℝ, ∀ᶠ t in l, ∀ w : W, f t = w → R < W.gauge w) : Tendsto f l (𝓝 ∞) := by
  refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.2.exists_bound_of_continuousOn W.continuous_gauge.continuousOn
  filter_upwards [h R] with t ht
  rcases hx : f t with _ | w
  · exact Or.inr rfl
  · exact Or.inl ⟨w, fun hw ↦ (ht w hx).not_ge ((le_abs_self _).trans (hR w hw)), rfl⟩

/-- The norm of the point `w / b`. -/
theorem lt_gauge_of_homog_eq {w w' : W} {b R : ℝ} (h : homog w b = (w' : OnePoint W))
    (hR : 0 < b → R * b < W.gauge w) : R < W.gauge w' := by
  by_cases hb : 0 < b
  · rw [homog_of_pos hb] at h
    rw [← OnePoint.coe_injective h, gauge_real_smul, abs_of_pos (inv_pos.2 hb), ← div_eq_inv_mul,
      lt_div_iff₀ hb]
    exact hR hb
  · rw [homog_of_nonpos (not_lt.1 hb)] at h
    exact absurd h.symm (OnePoint.coe_ne_infty _)

/-- **Continuity of `z ↦ w(z) / b(z)`** if `w(z)` and `b(z)` do not vanish simultaneously. -/
theorem continuous_homog {Z : Type*} [TopologicalSpace Z] {w : Z → W} {b : Z → ℝ}
    (hw : Continuous w) (hb : Continuous b) (h : ∀ z, b z ≤ 0 → w z ≠ 0) :
    Continuous fun z ↦ homog (w z) (b z) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases hz : 0 < b z
  · have h1 : ContinuousAt (fun z ↦ (((b z)⁻¹ • w z : W) : OnePoint W)) z :=
      OnePoint.continuous_coe.continuousAt.comp ((hb.continuousAt.inv₀ hz.ne').smul hw.continuousAt)
    refine h1.congr ?_
    filter_upwards [hb.continuousAt.eventually (lt_mem_nhds hz)] with z' hz'
      using (homog_of_pos hz' _).symm
  · rw [ContinuousAt, homog_of_nonpos (not_lt.1 hz)]
    refine tendsto_infty_of_gauge fun R ↦ ?_
    have h0 : 0 < W.gauge (w z) :=
      (W.gauge_nonneg _).lt_of_ne fun h' ↦ h z (not_lt.1 hz) (W.eq_zero_of_gauge h'.symm)
    filter_upwards [(W.continuous_gauge.comp hw).continuousAt.eventually
      (lt_mem_nhds (half_lt_self h0)), hb.continuousAt.eventually
        (gt_mem_nhds ((not_lt.1 hz).trans_lt (by positivity : 0 < W.gauge (w z) / 2 / (|R| + 1))))]
      with z' h1 h2 w' hw'
    refine lt_gauge_of_homog_eq hw' fun hb' ↦ ?_
    rw [lt_div_iff₀ (by positivity)] at h2
    refine lt_of_le_of_lt ?_ (h2.trans h1)
    nlinarith [le_abs_self R]

omit [Finite G] in
/-- Continuity on `S^V × Z`. -/
theorem continuous_onePoint_prod {Z T : Type*} [TopologicalSpace Z] [TopologicalSpace T]
    {F : OnePoint V × Z → T} (h : Continuous fun p : V × Z ↦ F (p.1, p.2))
    (h' : ∀ z, ContinuousAt F (∞, z)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun ⟨v, z⟩ ↦ ?_
  cases v with
  | infty => exact h' z
  | coe v =>
    exact ((OnePoint.isOpenEmbedding_coe (X := V)).prodMap
      (IsOpenEmbedding.id (X := Z))).continuousAt_iff (x := (v, z)) |>.1 h.continuousAt

/-- The points of `S^V` outside a ball form a neighbourhood of `∞`. -/
theorem eventually_infty_prod {Z : Type*} [TopologicalSpace Z] (z : Z) (R : ℝ) {p : Z → Prop}
    (hp : ∀ᶠ z' in 𝓝 z, p z') : ∀ᶠ q : OnePoint V × Z in 𝓝 ((∞ : OnePoint V), z),
      (∀ v : V, q.1 = v → R < V.gauge v) ∧ p q.2 := by
  rw [nhds_prod_eq]
  refine Filter.Eventually.prod_mk (pa := fun x : OnePoint V ↦ ∀ v : V, x = v → R < V.gauge v) ?_ hp
  have hK := V.isCompact_gauge_le R
  filter_upwards [(OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩).mem_nhds
    (OnePoint.infty_notMem_image_coe)] with x hx v hv
  exact not_le.1 fun h ↦ hx ⟨v, h, hv.symm⟩

/-- **Extension of `(v, z) ↦ w(v, z) / b(v, z)` to `S^V × Z`** by `∞`, if locally in `z` the
quotient `|w(v, z)| / b(v, z)` is at least a positive multiple of `|v|` for `|v| ≥ 1`. -/
theorem continuous_homog_extend {Z : Type*} [TopologicalSpace Z] {F : OnePoint V × Z → OnePoint W}
    {w : V × Z → W} {b : V × Z → ℝ} (hw : Continuous w) (hb : Continuous b)
    (h : ∀ p, b p ≤ 0 → w p ≠ 0) (hF : ∀ p : V × Z, F (p.1, p.2) = homog (w p) (b p))
    (hF' : ∀ z, F (∞, z) = ∞)
    (hg : ∀ z, ∃ M : ℝ, ∀ᶠ z' in 𝓝 z, ∀ v, 1 ≤ V.gauge v →
      b (v, z') * V.gauge v ≤ M * W.gauge (w (v, z'))) : Continuous F := by
  refine continuous_onePoint_prod ((continuous_homog hw hb h).congr fun p ↦ (hF p).symm) fun z ↦ ?_
  rw [ContinuousAt, hF']
  refine tendsto_infty_of_gauge fun R ↦ ?_
  obtain ⟨M, hM⟩ := hg z
  filter_upwards [eventually_infty_prod z (1 + |M| * |R|) hM] with ⟨x, z'⟩ hx w' hw'
  cases x with
  | infty =>
    rw [hF'] at hw'
    exact absurd hw'.symm (OnePoint.coe_ne_infty _)
  | coe v =>
    rw [hF (v, z')] at hw'
    refine lt_gauge_of_homog_eq hw' fun hb' ↦ ?_
    have h1 := hx.1 v rfl
    have h2 : 0 ≤ |M| * |R| := by positivity
    have h3 := hx.2 v (by linarith)
    have h4 := W.gauge_nonneg (w (v, z'))
    by_contra h5
    have h6 : W.gauge (w (v, z')) ≤ |R| * b (v, z') :=
      (not_lt.1 h5).trans (mul_le_mul_of_nonneg_right (le_abs_self R) hb'.le)
    have h7 : M * W.gauge (w (v, z')) ≤ |M| * (|R| * b (v, z')) :=
      (mul_le_mul_of_nonneg_right (le_abs_self M) h4).trans
        (mul_le_mul_of_nonneg_left h6 (abs_nonneg M))
    nlinarith

/-- **Extension by a base point**: a function on `V × Z` which is constant for large `|v|`, locally
in `z`, extends continuously to `S^V × Z`. -/
theorem continuous_extend_const {Z T : Type*} [TopologicalSpace Z] [TopologicalSpace T] {t : T}
    {F : OnePoint V × Z → T} (h : Continuous fun p : V × Z ↦ F (p.1, p.2)) (hF' : ∀ z, F (∞, z) = t)
    (hg : ∀ z, ∃ R : ℝ, ∀ᶠ z' in 𝓝 z, ∀ v : V, R < V.gauge v → F (v, z') = t) : Continuous F := by
  refine continuous_onePoint_prod h fun z ↦ ?_
  obtain ⟨R, hR⟩ := hg z
  refine (continuousAt_const (y := t)).congr ?_
  filter_upwards [eventually_infty_prod z R hR] with ⟨x, z'⟩ hx
  cases x with
  | infty => exact (hF' z').symm
  | coe v => exact (hx.2 v (hx.1 v rfl)).symm

end Homogeneous

end ComplexRep

end TopComb
