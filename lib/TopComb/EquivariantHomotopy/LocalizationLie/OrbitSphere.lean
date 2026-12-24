module

public import TopComb.EquivariantHomotopy.LocalizationLie.OrbitGauge
public import TopComb.EquivariantHomotopy.StableCohomotopy.UnitSphere

/-!
# The unit sphere of a continuous representation of a compact group

Let `V` be a continuous complex representation of a compact group `G`, with the invariant norm
`|v| = max ‖g v‖` (`TopComb.ComplexRep.orbitGauge`).

* `ComplexRep.OrbitSphere`: the unit sphere `S(V)`, a space with a continuous action of `G`;
* `ComplexRep.orbitDir`: the point `v / |v|` of the unit sphere for `v ≠ 0`;
* `ComplexRep.continuous_orbitDirElim`: a criterion for the continuity of functions of `v / |v|`;
* `ComplexRep.continuous_homog_orbitGauge`, `ComplexRep.continuous_homog_extend_orbitGauge`,
  `ComplexRep.continuous_extend_const_orbitGauge`: criteria for the continuity of functions with
  values in `S^W`, and of functions on `S^V × Z`, in terms of the invariant norm.

For finite groups these statements are contained in
`TopComb.EquivariantHomotopy.StableCohomotopy.UnitSphere`, with the invariant norm
`TopComb.ComplexRep.gauge`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti OnePoint Filter

universe u v w

namespace TopComb

open PointedGSpace

namespace ComplexRep

/-! ### The unit sphere -/

section OrbitSphere

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] (V : ComplexRep G)
  [ContinuousSMul G V]

/-- **The unit sphere `S(V)`** of a complex representation with respect to the invariant norm. -/
def OrbitSphere : Type u := {p : ULift.{u} V // V.orbitGauge p.down = 1}

instance : TopologicalSpace V.OrbitSphere :=
  inferInstanceAs (TopologicalSpace {p : ULift.{u} V // V.orbitGauge p.down = 1})

variable {V}

/-- The vector given by a point of the unit sphere. -/
def OrbitSphere.vec (s : V.OrbitSphere) : V := s.1.down

/-- The points of the unit sphere have norm `1`. -/
theorem OrbitSphere.orbitGauge_vec (s : V.OrbitSphere) : V.orbitGauge s.vec = 1 := s.2

/-- A point of the unit sphere is determined by its vector. -/
theorem OrbitSphere.ext {s t : V.OrbitSphere} (h : s.vec = t.vec) : s = t := Subtype.ext
    (ULift.ext h)

/-- The map from the unit sphere to `V` is continuous. -/
theorem OrbitSphere.continuous_vec : Continuous (OrbitSphere.vec (V := V)) :=
  continuous_uliftDown.comp continuous_subtype_val

instance : MulAction G V.OrbitSphere where
  smul g s := ⟨⟨g • s.vec⟩, (V.orbitGauge_smul g _).trans s.2⟩
  one_smul s := OrbitSphere.ext (one_smul G s.vec)
  mul_smul g h s := OrbitSphere.ext (mul_smul g h s.vec)

/-- The map from the unit sphere to `V` is equivariant. -/
theorem OrbitSphere.vec_smul (g : G) (s : V.OrbitSphere) : (g • s).vec = g • s.vec := rfl

/-- Continuity of functions into the unit sphere. -/
theorem OrbitSphere.continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → V.OrbitSphere} :
    Continuous f ↔ Continuous fun z ↦ (f z).vec :=
  ⟨fun h ↦ OrbitSphere.continuous_vec.comp h, fun h ↦ (continuous_uliftUp.comp h).subtype_mk _⟩

instance : ContinuousSMul G V.OrbitSphere :=
  ⟨OrbitSphere.continuous_iff.2 ((continuous_fst.smul
    (OrbitSphere.continuous_vec.comp continuous_snd)))⟩

/-- The norm of a non-zero vector is positive. -/
theorem orbitGauge_pos {v : V} (h : v ≠ 0) : 0 < V.orbitGauge v :=
  (V.orbitGauge_nonneg v).lt_of_ne fun h' ↦ h (V.eq_zero_of_orbitGauge h'.symm)

/-- The points of the unit sphere are not zero. -/
theorem OrbitSphere.vec_ne_zero (s : V.OrbitSphere) : s.vec ≠ 0 := fun h ↦ by
  have := s.orbitGauge_vec
  rw [h, V.orbitGauge_zero] at this
  exact zero_ne_one this

/-- The point `v / |v|` of the unit sphere. -/
def orbitDir (v : V) (h : v ≠ 0) : V.OrbitSphere :=
  ⟨⟨(V.orbitGauge v)⁻¹ • v⟩, by
    rw [orbitGauge_real_smul, abs_of_pos (inv_pos.2 (orbitGauge_pos h)), inv_mul_cancel₀
      (orbitGauge_pos h).ne']⟩

/-- The vector of the point `v / |v|`. -/
theorem vec_orbitDir (v : V) (h : v ≠ 0) : (orbitDir v h).vec = (V.orbitGauge v)⁻¹ • v := rfl

/-- The point `v / |v|` does not change if `v` is multiplied with a positive number. -/
theorem orbitDir_real_smul {t : ℝ} (ht : 0 < t) (v : V) (h : v ≠ 0) (h') : orbitDir (t • v) h' =
    orbitDir v h := by
  refine OrbitSphere.ext ?_
  rw [vec_orbitDir, vec_orbitDir, orbitGauge_real_smul, abs_of_pos ht, smul_smul, mul_inv,
    mul_right_comm,
    inv_mul_cancel₀ ht.ne', one_mul]

/-- The map `v ↦ v / |v|` is equivariant. -/
theorem orbitDir_smul (g : G) (v : V) (h : v ≠ 0) (h') : orbitDir (g • v) h' = g • orbitDir v h :=
    by
  refine OrbitSphere.ext ?_
  rw [vec_orbitDir, OrbitSphere.vec_smul, vec_orbitDir, orbitGauge_smul]
  exact (smul_comm g _ v).symm

/-- The map `v ↦ v / |v|` is the identity on the unit sphere. -/
theorem orbitDir_vec (s : V.OrbitSphere) (h) : orbitDir s.vec h = s :=
  OrbitSphere.ext (by rw [vec_orbitDir, s.orbitGauge_vec, inv_one, one_smul])

/-- The point `v / |v|` depends only on `v`. -/
theorem orbitDir_congr {v w : V} (e : v = w) (h : v ≠ 0) (h') : orbitDir v h = orbitDir w h' :=
    by subst e; rfl

open scoped Classical in
/-- The value `Φ(v / |v|)` for `v ≠ 0` and `t` for `v = 0`. -/
def orbitDirElim {T : Type*} (v : V) (Φ : V.OrbitSphere → T) (t : T) : T :=
  if h : v ≠ 0 then Φ (orbitDir v h) else t

/-- The value for `v ≠ 0`. -/
theorem orbitDirElim_of_ne {T : Type*} {v : V} (h : v ≠ 0) (Φ : V.OrbitSphere → T) (t : T) :
    orbitDirElim v Φ t = Φ (orbitDir v h) := dite_eq_left h

/-- The value for `v = 0`. -/
theorem orbitDirElim_zero {T : Type*} (Φ : V.OrbitSphere → T) (t : T) : orbitDirElim (0 : V) Φ t =
    t :=
  dite_eq_right fun h ↦ h rfl

/-- The value for `v = 0`. -/
theorem orbitDirElim_of_eq_zero {T : Type*} {v : V} (h : v = 0) (Φ : V.OrbitSphere → T) (t : T) :
    orbitDirElim v Φ t = t := by
  rw [h, orbitDirElim_zero]

/-- The value does not change if `v` is multiplied with a positive number. -/
theorem orbitDirElim_real_smul {T : Type*} {c : ℝ} (hc : 0 < c) (v : V) (Φ : V.OrbitSphere → T)
    (t : T) :
    orbitDirElim (c • v) Φ t = orbitDirElim v Φ t := by
  by_cases hv : v = 0
  · rw [hv, smul_zero]
  · rw [orbitDirElim_of_ne hv, orbitDirElim_of_ne (smul_ne_zero hc.ne' hv), orbitDir_real_smul hc _
      hv]

/-- The value if `Φ` is constant with value `t`. -/
theorem orbitDirElim_eq {T : Type*} (v : V) {Φ : V.OrbitSphere → T} {t : T} (h : ∀ s, Φ s = t) :
    orbitDirElim v Φ t = t := by
  by_cases hv : v = 0
  · rw [hv, orbitDirElim_zero]
  · rw [orbitDirElim_of_ne hv, h]

/-- The composite with a map `k`. -/
theorem apply_orbitDirElim {T T' : Type*} (k : T → T') (v : V) (Φ : V.OrbitSphere → T) (t : T) :
    k (orbitDirElim v Φ t) = orbitDirElim v (fun s ↦ k (Φ s)) (k t) := by
  by_cases hv : v = 0
  · rw [hv, orbitDirElim_zero, orbitDirElim_zero]
  · rw [orbitDirElim_of_ne hv, orbitDirElim_of_ne hv]

/-- **Continuity of `z ↦ Φ(z, v(z) / |v(z)|)`**, extended by `t(z)` for `v(z) = 0`. -/
theorem continuous_orbitDirElim {Z T : Type*} [TopologicalSpace Z] [TopologicalSpace T] {v : Z → V}
    (hv : Continuous v) {Φ : Z → V.OrbitSphere → T} 
    (hΦ : ContinuousOn (fun p : Z × V.OrbitSphere ↦ Φ p.1 p.2) {p | v p.1 ≠ 0})
    {t : Z → T} (ht : Continuous t)
    (h : ∀ z, v z = 0 → ∀ᶠ z' in 𝓝 z, ∀ s, Φ z' s = t z') :
    Continuous fun z ↦ orbitDirElim (v z) (Φ z) (t z) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases hz : v z = 0
  · refine ht.continuousAt.congr ?_
    filter_upwards [h z hz] with z' hz' using (orbitDirElim_eq _ hz').symm
  · have hO : IsOpen {z | v z ≠ 0} := isOpen_ne_fun hv continuous_const
    have h1 : Continuous fun z : {z | v z ≠ 0} ↦ Φ z.1 (orbitDir (v z.1) z.2) := by
      refine hΦ.comp_continuous (f := fun z : {z | v z ≠ 0} ↦ (z.1, orbitDir (v z.1) z.2))
        (continuous_subtype_val.prodMk (OrbitSphere.continuous_iff.2 ?_)) fun z ↦ z.2
      exact ((V.continuous_orbitGauge.comp (hv.comp continuous_subtype_val)).inv₀
        fun z ↦ (orbitGauge_pos z.2).ne').smul (hv.comp continuous_subtype_val)
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, hz⟩)).1 ?_
    exact h1.continuousAt.congr (.of_forall fun z ↦ (orbitDirElim_of_ne z.2 _ _).symm)

end OrbitSphere

/-! ### Continuity in homogeneous coordinates -/

section Homogeneous

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] {V W : ComplexRep G}
  [ContinuousSMul G V] [ContinuousSMul G W]

/-- A function into `S^W` converges to `∞` if the invariant norms of its values tend to infinity. -/
theorem tendsto_infty_of_orbitGauge {T : Type*} {l : Filter T} {f : T → OnePoint W}
    (h : ∀ R : ℝ, ∀ᶠ t in l, ∀ w : W, f t = w → R < W.orbitGauge w) : Tendsto f l (𝓝 ∞) := by
  refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.2.exists_bound_of_continuousOn W.continuous_orbitGauge.continuousOn
  filter_upwards [h R] with t ht
  rcases hx : f t with _ | w
  · exact Or.inr rfl
  · exact Or.inl ⟨w, fun hw ↦ (ht w hx).not_ge ((le_abs_self _).trans (hR w hw)), rfl⟩

/-- The norm of the point `w / b`. -/
theorem lt_orbitGauge_of_homog_eq {w w' : W} {b R : ℝ} (h : homog w b = (w' : OnePoint W))
    (hR : 0 < b → R * b < W.orbitGauge w) : R < W.orbitGauge w' := by
  by_cases hb : 0 < b
  · rw [homog_of_pos hb] at h
    rw [← OnePoint.coe_injective h, orbitGauge_real_smul, abs_of_pos (inv_pos.2 hb),
      ← div_eq_inv_mul,
      lt_div_iff₀ hb]
    exact hR hb
  · rw [homog_of_nonpos (not_lt.1 hb)] at h
    exact absurd h.symm (OnePoint.coe_ne_infty _)

/-- **Continuity of `z ↦ w(z) / b(z)`** if `w(z)` and `b(z)` do not vanish simultaneously. -/
theorem continuous_homog_orbitGauge {Z : Type*} [TopologicalSpace Z] {w : Z → W} {b : Z → ℝ}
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
    refine tendsto_infty_of_orbitGauge fun R ↦ ?_
    have h0 : 0 < W.orbitGauge (w z) :=
      (W.orbitGauge_nonneg _).lt_of_ne fun h' ↦ h z (not_lt.1 hz) (W.eq_zero_of_orbitGauge h'.symm)
    filter_upwards [(W.continuous_orbitGauge.comp hw).continuousAt.eventually
      (lt_mem_nhds (half_lt_self h0)), hb.continuousAt.eventually
        (gt_mem_nhds ((not_lt.1 hz).trans_lt (by positivity : 0 < W.orbitGauge (w z) / 2 /
          (|R| + 1))))]
      with z' h1 h2 w' hw'
    refine lt_orbitGauge_of_homog_eq hw' fun hb' ↦ ?_
    rw [lt_div_iff₀ (by positivity)] at h2
    refine lt_of_le_of_lt ?_ (h2.trans h1)
    nlinarith [le_abs_self R]

/-- The points of `S^V` outside a ball form a neighbourhood of `∞`. -/
theorem eventually_orbitGauge_infty_prod {Z : Type*} [TopologicalSpace Z] (z : Z) (R : ℝ)
    {p : Z → Prop}
    (hp : ∀ᶠ z' in 𝓝 z, p z') : ∀ᶠ q : OnePoint V × Z in 𝓝 ((∞ : OnePoint V), z),
      (∀ v : V, q.1 = v → R < V.orbitGauge v) ∧ p q.2 := by
  rw [nhds_prod_eq]
  refine Filter.Eventually.prod_mk (pa := fun x : OnePoint V ↦ ∀ v : V, x = v → R < V.orbitGauge v)
    ?_ hp
  have hK := V.isCompact_orbitGauge_le R
  filter_upwards [(OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩).mem_nhds
    (OnePoint.infty_notMem_image_coe)] with x hx v hv
  exact not_le.1 fun h ↦ hx ⟨v, h, hv.symm⟩

/-- **Extension of `(v, z) ↦ w(v, z) / b(v, z)` to `S^V × Z`** by `∞`, if locally in `z` the
quotient `|w(v, z)| / b(v, z)` is at least a positive multiple of `|v|` for `|v| ≥ 1`. -/
theorem continuous_homog_extend_orbitGauge {Z : Type*} [TopologicalSpace Z]
    {F : OnePoint V × Z → OnePoint W}
    {w : V × Z → W} {b : V × Z → ℝ} (hw : Continuous w) (hb : Continuous b)
    (h : ∀ p, b p ≤ 0 → w p ≠ 0) (hF : ∀ p : V × Z, F (p.1, p.2) = homog (w p) (b p))
    (hF' : ∀ z, F (∞, z) = ∞)
    (hg : ∀ z, ∃ M : ℝ, ∀ᶠ z' in 𝓝 z, ∀ v, 1 ≤ V.orbitGauge v →
      b (v, z') * V.orbitGauge v ≤ M * W.orbitGauge (w (v, z'))) : Continuous F := by
  refine continuous_onePoint_prod ((continuous_homog_orbitGauge hw hb h).congr fun p ↦ (hF p).symm)
    fun z ↦ ?_
  rw [ContinuousAt, hF']
  refine tendsto_infty_of_orbitGauge fun R ↦ ?_
  obtain ⟨M, hM⟩ := hg z
  filter_upwards [eventually_orbitGauge_infty_prod z (1 + |M| * |R|) hM] with ⟨x, z'⟩ hx w' hw'
  cases x with
  | infty =>
    rw [hF'] at hw'
    exact absurd hw'.symm (OnePoint.coe_ne_infty _)
  | coe v =>
    rw [hF (v, z')] at hw'
    refine lt_orbitGauge_of_homog_eq hw' fun hb' ↦ ?_
    have h1 := hx.1 v rfl
    have h2 : 0 ≤ |M| * |R| := by positivity
    have h3 := hx.2 v (by linarith)
    have h4 := W.orbitGauge_nonneg (w (v, z'))
    by_contra h5
    have h6 : W.orbitGauge (w (v, z')) ≤ |R| * b (v, z') :=
      (not_lt.1 h5).trans (mul_le_mul_of_nonneg_right (le_abs_self R) hb'.le)
    have h7 : M * W.orbitGauge (w (v, z')) ≤ |M| * (|R| * b (v, z')) :=
      (mul_le_mul_of_nonneg_right (le_abs_self M) h4).trans
        (mul_le_mul_of_nonneg_left h6 (abs_nonneg M))
    nlinarith

/-- **Extension by a base point**: a function on `V × Z` which is constant for large `|v|`, locally
in `z`, extends continuously to `S^V × Z`. -/
theorem continuous_extend_const_orbitGauge {Z T : Type*} [TopologicalSpace Z] [TopologicalSpace T]
    {t : T}
    {F : OnePoint V × Z → T} (h : Continuous fun p : V × Z ↦ F (p.1, p.2)) (hF' : ∀ z, F (∞, z) = t)
    (hg : ∀ z, ∃ R : ℝ, ∀ᶠ z' in 𝓝 z, ∀ v : V, R < V.orbitGauge v → F (v, z') = t) : Continuous F :=
      by
  refine continuous_onePoint_prod h fun z ↦ ?_
  obtain ⟨R, hR⟩ := hg z
  refine (continuousAt_const (y := t)).congr ?_
  filter_upwards [eventually_orbitGauge_infty_prod z R hR] with ⟨x, z'⟩ hx
  cases x with
  | infty => exact (hF' z').symm
  | coe v => exact (hx.2 v (hx.1 v rfl)).symm

end Homogeneous

end ComplexRep

end TopComb
