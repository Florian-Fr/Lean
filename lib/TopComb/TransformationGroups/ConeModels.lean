module

public import TopComb.Manifold.WithBoundary
public import TopComb.TransformationGroups.LinearCone

/-!
# Open cones as manifolds with boundary

The open cones `C°B` that occur as local models of orbit spaces in low codimension (Section IV.4
of G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972): the cone
on a point is a half-line, the cone on an arc is a closed half-plane and the cone on a circle is a
plane. Manifolds with boundary are the chart-free `TopComb.IsManifoldWithBoundaryOfDim`.

## Main results

* `TopComb.isManifoldWithBoundaryOfDim_of_forall_exists_isOpen`,
  `TopComb.isManifoldWithBoundaryOfDim_of_forall_mem_exists_isOpen`: a space (an open set)
  covered by open manifolds with boundary is a manifold with boundary;
* `TopComb.isManifoldWithBoundaryOfDim_euclideanSpace`: `ℝᵏ⁺¹` is a manifold with boundary
  (without boundary points);
* `TopComb.IsManifoldWithBoundaryOfDim.prod_euclideanSpace`: the product of a manifold with
  boundary with `ℝᵇ` is one;
* `TopComb.OpenCone.congr`: homeomorphic bases have homeomorphic open cones;
* `TopComb.OpenCone.isOpenEmbedding_mk_exp`: `(b, t) ↦ [b, eᵗ]` is an open embedding
  `B × ℝ → C°B` onto the complement of the vertex;
* `TopComb.isManifoldWithBoundaryOfDim_openCone_of_subsingleton`,
  `TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_icc`,
  `TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_circle`: the open cone on a point,
  on an arc and on a circle is a manifold with boundary of dimension `1`, `2` and `2`.

The homeomorphisms are explicit: `C°(circle) → ℝ²` is `[z, r] ↦ r z` and `C°[0, 1] → H²` is
`[t, r] ↦ (r sin πt, r cos πt)`; both are continuous bijections that are proper in the radius
(`TopComb.OpenCone.isHomeomorph_of_radius`), hence homeomorphisms.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function
open scoped NNReal ComplexConjugate

namespace TopComb

/-! ### Manifolds with boundary from local pieces -/

section Local

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- **Manifolds with boundary are local.** A space in which every point has an open neighbourhood
that is a manifold with boundary of dimension `k + 1` is one. -/
theorem isManifoldWithBoundaryOfDim_of_forall_exists_isOpen
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsManifoldWithBoundaryOfDim U k) :
    IsManifoldWithBoundaryOfDim X k := by
  rw [isManifoldWithBoundaryOfDim_iff_forall_exists_chart]
  intro x
  obtain ⟨U, hU, hxU, hUm⟩ := h x
  obtain ⟨c, hc⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 hUm ⟨x, hxU⟩
  exact ⟨c.lift_openEmbedding hU.isOpenEmbedding_subtypeVal, ⟨_, hc, rfl⟩⟩

/-- **Open subspaces that are locally manifolds with boundary.** An open set `W ⊆ X` in which
every point has an open neighbourhood in `X` that is a manifold with boundary of dimension
`k + 1` is one. -/
theorem isManifoldWithBoundaryOfDim_of_forall_mem_exists_isOpen {W : Set X} (hW : IsOpen W)
    (h : ∀ x ∈ W, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsManifoldWithBoundaryOfDim U k) :
    IsManifoldWithBoundaryOfDim W k := by
  rw [isManifoldWithBoundaryOfDim_iff_forall_exists_chart]
  rintro ⟨x, hx⟩
  obtain ⟨U, hU, hxU, hUm⟩ := h x hx
  obtain ⟨c, hc⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 hUm ⟨x, hxU⟩
  refine ⟨(c.lift_openEmbedding hU.isOpenEmbedding_subtypeVal).subtypeRestr
    (s := ⟨W, hW⟩) ⟨⟨x, hx⟩⟩, ?_⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact ⟨_, hc, rfl⟩

/-- **Manifolds with boundary from open embeddings.** If every point of `X` lies in the image of
an open embedding of a manifold with boundary of dimension `k + 1` (from a family of spaces
`Y i`), then `X` is a manifold with boundary of dimension `k + 1`. -/
theorem isManifoldWithBoundaryOfDim_of_forall_isOpenEmbedding {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] (hY : ∀ i, IsManifoldWithBoundaryOfDim (Y i) k)
    (f : ∀ i, Y i → X) (hf : ∀ i, IsOpenEmbedding (f i)) (hcov : ∀ x, ∃ i, x ∈ range (f i)) :
    IsManifoldWithBoundaryOfDim X k :=
  isManifoldWithBoundaryOfDim_of_forall_exists_isOpen fun x => by
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨range (f i), (hf i).isOpen_range, hi,
      (isManifoldWithBoundaryOfDim_congr (hf i).isEmbedding.toHomeomorph).1 (hY i)⟩

/-- **The half-space is a manifold with boundary.** -/
theorem isManifoldWithBoundaryOfDim_euclideanHalfSpace :
    IsManifoldWithBoundaryOfDim (EuclideanHalfSpace (k + 1)) k :=
  isManifoldWithBoundaryOfDim_of_chartedSpace

/-- The map `ℝᵏ⁺¹ → ℝᵏ⁺¹` replacing the coordinate `x₀` by `f x₀`. -/
def updateZero (f : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp v) 0 (f (v 0)))

theorem updateZero_apply_zero (f : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    updateZero f v 0 = f (v 0) := by
  simp [updateZero]

theorem updateZero_updateZero {f g : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin (k + 1))}
    (h : g (f (v 0)) = v 0) : updateZero g (updateZero f v) = v := by
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp [updateZero, h]
  · simp [updateZero, hi]

theorem continuous_updateZero {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (updateZero (k := k) f) :=
  (PiLp.continuous_toLp 2 _).comp ((PiLp.continuous_ofLp 2 _).update 0
    (hf.comp (PiLp.continuous_apply 2 _ 0)))

theorem exp_pos_updateZero (v : EuclideanSpace ℝ (Fin (k + 1))) :
    0 < updateZero Real.exp v 0 := by
  rw [updateZero_apply_zero]
  exact Real.exp_pos _

/-- `x ↦ (e^{x₀}, x₁, …, xₖ)`, from `ℝᵏ⁺¹` to the open half-space `{x₀ > 0}`. -/
def toOpenHalfSpace (v : EuclideanSpace ℝ (Fin (k + 1))) :
    {y : EuclideanHalfSpace (k + 1) | 0 < y.1 0} :=
  ⟨⟨updateZero Real.exp v, (exp_pos_updateZero v).le⟩, exp_pos_updateZero v⟩

/-- **The open half-space is Euclidean space**: `x ↦ (e^{x₀}, x₁, …, xₖ)` is a homeomorphism of
`ℝᵏ⁺¹` onto the open half-space `{x₀ > 0}`. -/
def homeomorphOpenHalfSpace :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ₜ {y : EuclideanHalfSpace (k + 1) | 0 < y.1 0} where
  toFun := toOpenHalfSpace
  invFun y := updateZero Real.log y.1.1
  left_inv v := updateZero_updateZero (Real.log_exp _)
  right_inv y := Subtype.ext (Subtype.ext (updateZero_updateZero (Real.exp_log y.2)))
  continuous_toFun := ((continuous_updateZero Real.continuous_exp).subtype_mk _).subtype_mk _
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_subtype_val)).update 0 ?_)
    refine Real.continuousOn_log.comp_continuous ((PiLp.continuous_apply 2 _ 0).comp
      (continuous_subtype_val.comp continuous_subtype_val)) fun y =>
        (show (0 : ℝ) < y.1.1 0 from y.2).ne'

/-- **Euclidean space is a manifold with boundary** (with empty boundary): `ℝᵏ⁺¹` is
homeomorphic to the open half-space. -/
theorem isManifoldWithBoundaryOfDim_euclideanSpace :
    IsManifoldWithBoundaryOfDim (EuclideanSpace ℝ (Fin (k + 1))) k := by
  have hU : IsOpen {y : EuclideanHalfSpace (k + 1) | 0 < y.1 0} :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  exact isManifoldWithBoundaryOfDim_euclideanHalfSpace.of_isOpenEmbedding
    (hU.isOpenEmbedding_subtypeVal.comp homeomorphOpenHalfSpace.isOpenEmbedding)

end Local

/-! ### Products with Euclidean spaces -/

section Products

/-- The homeomorphism `ℝʲ⁺¹ × ℝᵇ ≃ₜ ℝʲ⁺ᵇ⁺¹` concatenating the coordinates. -/
def euclideanAppend (j b : ℕ) :
    EuclideanSpace ℝ (Fin (j + 1)) × EuclideanSpace ℝ (Fin b) ≃ₜ
      EuclideanSpace ℝ (Fin (j + b + 1)) where
  toFun p := WithLp.toLp 2 fun i => Fin.append p.1.ofLp p.2.ofLp (Fin.cast (by omega) i)
  invFun z := (WithLp.toLp 2 fun i => z (Fin.cast (by omega) (Fin.castAdd b i)),
    WithLp.toLp 2 fun i => z (Fin.cast (by omega) (Fin.natAdd (j + 1) i)))
  left_inv p := by
    ext i <;> simp
  right_inv z := by
    ext i
    have := congrFun (Fin.append_castAdd_natAdd (m := j + 1) (n := b)
      (f := fun i => z (Fin.cast (by omega) i))) (Fin.cast (by omega) i)
    simpa using this
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact (continuous_apply _).comp ((Fin.continuous_append _ _).comp
      ((PiLp.continuous_ofLp 2 _).prodMap (PiLp.continuous_ofLp 2 _)))
  continuous_invFun := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) <;>
    exact PiLp.continuous_apply 2 _ _

theorem euclideanAppend_apply_zero {j b : ℕ}
    (p : EuclideanSpace ℝ (Fin (j + 1)) × EuclideanSpace ℝ (Fin b)) :
    euclideanAppend j b p 0 = p.1 0 := by
  have : (Fin.cast (by omega) (0 : Fin (j + b + 1)) : Fin (j + 1 + b)) = Fin.castAdd b 0 := rfl
  simp [euclideanAppend, this]

/-- The homeomorphism `Hʲ⁺¹ × ℝᵇ ≃ₜ Hʲ⁺ᵇ⁺¹` of half-spaces concatenating the coordinates. -/
def euclideanHalfSpaceAppend (j b : ℕ) :
    EuclideanHalfSpace (j + 1) × EuclideanSpace ℝ (Fin b) ≃ₜ EuclideanHalfSpace (j + b + 1) where
  toFun p := ⟨euclideanAppend j b (p.1.1, p.2), by rw [euclideanAppend_apply_zero]; exact p.1.2⟩
  invFun z := (⟨((euclideanAppend j b).symm z.1).1, by
      have := euclideanAppend_apply_zero ((euclideanAppend j b).symm z.1)
      rw [Homeomorph.apply_symm_apply] at this
      rw [← this]
      exact z.2⟩, ((euclideanAppend j b).symm z.1).2)
  left_inv p := by simp
  right_inv z := by simp
  continuous_toFun := ((euclideanAppend j b).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  continuous_invFun := by
    have h := (euclideanAppend j b).symm.continuous.comp
      (continuous_subtype_val (p := fun x : EuclideanSpace ℝ (Fin (j + b + 1)) => 0 ≤ x 0))
    exact (continuous_fst.comp h).subtype_mk _ |>.prodMk (continuous_snd.comp h)

/-- **Products with Euclidean space.** If `Y` is a manifold with boundary of dimension `j + 1`,
then `Y × ℝᵇ` is one of dimension `j + b + 1`. -/
theorem IsManifoldWithBoundaryOfDim.prod_euclideanSpace {j b : ℕ} {Y : Type*} [TopologicalSpace Y]
    (h : IsManifoldWithBoundaryOfDim Y j) :
    IsManifoldWithBoundaryOfDim (Y × EuclideanSpace ℝ (Fin b)) (j + b) := by
  rw [isManifoldWithBoundaryOfDim_iff_forall_exists_chart] at h ⊢
  rintro ⟨y, v⟩
  obtain ⟨c, hc⟩ := h y
  exact ⟨(c.prod (OpenPartialHomeomorph.refl _)).trans
    (euclideanHalfSpaceAppend j b).toOpenPartialHomeomorph, by simp [hc]⟩

end Products

/-! ### Open cones -/

namespace OpenCone

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']

/-- The map of open cones induced by a map of the bases. -/
def map (f : B → B') : OpenCone B → OpenCone B' :=
  lift (fun b s => mk (f b) s) fun _ _ => mk_zero_eq _ _

omit [TopologicalSpace B] [TopologicalSpace B'] in
theorem map_mk (f : B → B') (b : B) (s : ℝ≥0) : map f (mk b s) = mk (f b) s :=
  rfl

theorem continuous_map {f : B → B'} (hf : Continuous f) : Continuous (map f) :=
  continuous_lift _ (continuous_mk.comp ((hf.comp continuous_fst).prodMk continuous_snd))

/-- **Homeomorphic bases have homeomorphic open cones.** -/
def congr (e : B ≃ₜ B') : OpenCone B ≃ₜ OpenCone B' where
  toFun := map e
  invFun := map e.symm
  left_inv x := ind (fun b s => by rw [map_mk, map_mk, e.symm_apply_apply]) x
  right_inv x := ind (fun b s => by rw [map_mk, map_mk, e.apply_symm_apply]) x
  continuous_toFun := continuous_map e.continuous
  continuous_invFun := continuous_map e.symm.continuous

theorem congr_mk (e : B ≃ₜ B') (b : B) (s : ℝ≥0) : congr e (mk b s) = mk (e b) s :=
  rfl

/-- **The complement of the vertex.** `(b, t) ↦ [b, eᵗ]` is an open embedding `B × ℝ → C°B`. -/
theorem isOpenEmbedding_mk_exp [Nonempty B] :
    IsOpenEmbedding fun p : B × ℝ => mk p.1 (Real.exp p.2).toNNReal := by
  set U : Set (OpenCone B) := {x | radius x ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_radius continuous_const
  have hpos : ∀ t : ℝ, (Real.exp t).toNNReal ≠ 0 := fun t =>
    (Real.toNNReal_pos.2 (Real.exp_pos t)).ne'
  let j : B × ℝ → U := fun p => ⟨mk p.1 (Real.exp p.2).toNNReal, by
    change radius _ ≠ 0
    rw [radius_mk]
    exact hpos p.2⟩
  have hj : Continuous j := (continuous_mk.comp (continuous_fst.prodMk
    (continuous_real_toNNReal.comp (Real.continuous_exp.comp continuous_snd)))).subtype_mk _
  let r : U → B × ℝ := fun x => (ray (x : OpenCone B), Real.log (radius (x : OpenCone B)))
  have hr : Continuous r := by
    refine (continuousOn_iff_continuous_domRestrict.1 continuousOn_ray).prodMk ?_
    refine Real.continuousOn_log.comp_continuous
      (NNReal.continuous_coe.comp (continuous_radius.comp continuous_subtype_val)) fun x => ?_
    exact NNReal.coe_ne_zero.2 x.2
  have hrj : LeftInverse r j := fun p => by
    simp only [r, j, ray_mk_of_ne_zero _ (hpos p.2), radius_mk,
      Real.coe_toNNReal _ (Real.exp_pos p.2).le, Real.log_exp]
  have hjr : RightInverse r j := fun x => by
    apply Subtype.ext
    change mk (ray (x : OpenCone B)) (Real.exp (Real.log (radius (x : OpenCone B)))).toNNReal = x
    rw [Real.exp_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 x.2)), Real.toNNReal_coe,
      mk_ray_radius]
  let e : B × ℝ ≃ₜ U :=
    { toFun := j, invFun := r, left_inv := hrj, right_inv := hjr, continuous_toFun := hj,
      continuous_invFun := hr }
  exact hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- **The open cone on a point is a half-line.** For a nonempty subsingleton `B`, the radius is a
homeomorphism `C°B ≅ ℝ≥0`. -/
def homeomorphNNRealOfSubsingleton [Subsingleton B] [Nonempty B] : OpenCone B ≃ₜ ℝ≥0 where
  toFun := radius
  invFun s := mk (Classical.arbitrary B) s
  left_inv x := ind (fun b s => by rw [radius_mk, Subsingleton.elim b (Classical.arbitrary B)]) x
  right_inv s := radius_mk _ _
  continuous_toFun := continuous_radius
  continuous_invFun := continuous_mk.comp (continuous_const.prodMk continuous_id)

/-- **Homeomorphisms out of an open cone over a compact base.** A continuous bijection `Φ` of
`C°B`, `B` compact, onto a Hausdorff space `Y` is a homeomorphism if the radius of the cone is the
composite of `Φ` with a continuous function on `Y`. -/
theorem isHomeomorph_of_radius [CompactSpace B] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {Φ : OpenCone B → Y} (hc : Continuous Φ) (hb : Bijective Φ) {r : Y → ℝ} (hr : Continuous r)
    (hΦ : ∀ x, r (Φ x) = radius x) : IsHomeomorph Φ := by
  refine ⟨hc, fun V hV => isOpen_iff_forall_mem_open.2 ?_, hb⟩
  rintro _ ⟨x, hxV, rfl⟩
  set R : ℝ := radius x + 1
  set C : Set (OpenCone B) := (fun p : B × ℝ≥0 => mk p.1 p.2) '' (univ ×ˢ {s : ℝ≥0 | (s : ℝ) ≤ R})
  have hC : IsCompact C := by
    refine (isCompact_univ.prod ?_).image continuous_mk
    have : {s : ℝ≥0 | (s : ℝ) ≤ R} = Set.Icc 0 R.toNNReal := by
      ext s
      simp [Real.le_toNNReal_iff_coe_le (by positivity : (0 : ℝ) ≤ R)]
    rw [this]
    exact isCompact_Icc
  have hF : IsClosed (Φ '' (C \ V)) := ((hC.diff hV).image hc).isClosed
  refine ⟨{y | r y < R} \ Φ '' (C \ V), fun y hy => ?_,
    (isOpen_lt hr continuous_const).sdiff hF, ⟨?_, ?_⟩⟩
  · obtain ⟨x', rfl⟩ := hb.2 y
    refine ⟨x', by_contra fun hx' => hy.2 ⟨x', ⟨?_, hx'⟩, rfl⟩, rfl⟩
    obtain ⟨b, s, rfl⟩ := exists_eq_mk x'
    have := hy.1
    rw [mem_ofPred_eq, hΦ, radius_mk] at this
    exact ⟨(b, s), ⟨mem_univ _, this.le⟩, rfl⟩
  · change r (Φ x) < R
    rw [hΦ]
    exact lt_add_one _
  · rintro ⟨x', hx', hxx'⟩
    exact hx'.2 (hb.1 hxx' ▸ hxV)

end OpenCone

/-! ### The cone on a point -/

/-- The half-line `ℝ≥0` as the one-dimensional half-space. -/
def nnrealHomeomorphEuclideanHalfSpace : ℝ≥0 ≃ₜ EuclideanHalfSpace 1 where
  toFun s := ⟨WithLp.toLp 2 fun _ => (s : ℝ), s.2⟩
  invFun x := ⟨x.1 0, x.2⟩
  left_inv s := rfl
  right_inv x := by
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => NNReal.continuous_coe)).subtype_mk _
  continuous_invFun := (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).subtype_mk _

/-- **The open cone on a point is a manifold with boundary** of dimension `1`: a half-line. -/
theorem isManifoldWithBoundaryOfDim_openCone_of_subsingleton {B : Type*} [TopologicalSpace B]
    [Subsingleton B] [Nonempty B] : IsManifoldWithBoundaryOfDim (OpenCone B) 0 :=
  (isManifoldWithBoundaryOfDim_congr
    (OpenCone.homeomorphNNRealOfSubsingleton.trans nnrealHomeomorphEuclideanHalfSpace)).2
    isManifoldWithBoundaryOfDim_euclideanHalfSpace

/-! ### The cone on a circle -/

/-- The map `[z, r] ↦ r z` from the open cone on the circle to `ℂ`. -/
def OpenCone.circleToComplex : OpenCone Circle → ℂ :=
  OpenCone.lift (fun z r => (r : ℂ) * z) fun _ _ => by simp

theorem OpenCone.circleToComplex_mk (z : Circle) (r : ℝ≥0) :
    OpenCone.circleToComplex (OpenCone.mk z r) = (r : ℂ) * z :=
  rfl

theorem OpenCone.isHomeomorph_circleToComplex : IsHomeomorph OpenCone.circleToComplex := by
  refine OpenCone.isHomeomorph_of_radius (OpenCone.continuous_lift _ ?_) ⟨?_, ?_⟩
    continuous_norm fun x => ?_
  · exact (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)
  · intro x y hxy
    induction x using OpenCone.ind with | h z r => ?_
    induction y using OpenCone.ind with | h w s => ?_
    rw [OpenCone.circleToComplex_mk, OpenCone.circleToComplex_mk] at hxy
    have hrs : r = s := by
      have := congrArg norm hxy
      simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        NNReal.abs_eq] at this
      exact NNReal.coe_injective this
    subst hrs
    rcases eq_or_ne r 0 with rfl | hr
    · exact OpenCone.mk_zero_eq _ _
    · have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
      rw [Circle.coe_inj.1 (mul_left_cancel₀ hr' hxy)]
  · intro w
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨OpenCone.mk 1 0, by simp [OpenCone.circleToComplex_mk]⟩
    · have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
      let z : Circle := ⟨(‖w‖ : ℂ)⁻¹ * w, mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)])⟩
      refine ⟨OpenCone.mk z ‖w‖₊, ?_⟩
      change ((‖w‖₊ : ℝ) : ℂ) * ((‖w‖ : ℂ)⁻¹ * w) = w
      rw [coe_nnNorm, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  · induction x using OpenCone.ind with | h z r => ?_
    rw [OpenCone.circleToComplex_mk, OpenCone.radius_mk, norm_mul, Complex.norm_real,
      Circle.norm_coe, mul_one, Real.norm_eq_abs, NNReal.abs_eq]

/-- **The open cone on a circle is a plane.** -/
def OpenCone.circleHomeomorph : OpenCone Circle ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  OpenCone.isHomeomorph_circleToComplex.homeomorph.trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph

/-- **The open cone on a circle is a manifold with boundary** of dimension `2` (a plane). -/
theorem isManifoldWithBoundaryOfDim_openCone_of_homeomorph_circle {B : Type*}
    [TopologicalSpace B] (e : B ≃ₜ Circle) : IsManifoldWithBoundaryOfDim (OpenCone B) 1 :=
  (isManifoldWithBoundaryOfDim_congr ((OpenCone.congr e).trans OpenCone.circleHomeomorph)).2
    isManifoldWithBoundaryOfDim_euclideanSpace

/-! ### The cone on an arc -/

instance {n : ℕ} [NeZero n] : T2Space (EuclideanHalfSpace n) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})

/-- The point `(r sin πt, r cos πt)` of the closed half-plane. -/
def arcConePoint (t : Icc (0 : ℝ) 1) (r : ℝ≥0) : EuclideanHalfSpace 2 :=
  ⟨WithLp.toLp 2 ![r * Real.sin (Real.pi * t), r * Real.cos (Real.pi * t)], by
    change 0 ≤ (r : ℝ) * Real.sin (Real.pi * t)
    exact mul_nonneg r.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by
      have := t.2.1; positivity) (by nlinarith [t.2.2, Real.pi_pos]))⟩

theorem arcConePoint_zero (t : Icc (0 : ℝ) 1) (r : ℝ≥0) :
    (arcConePoint t r).1 0 = r * Real.sin (Real.pi * t) :=
  rfl

theorem arcConePoint_one (t : Icc (0 : ℝ) 1) (r : ℝ≥0) :
    (arcConePoint t r).1 1 = r * Real.cos (Real.pi * t) :=
  rfl

/-- The map `[t, r] ↦ (r sin πt, r cos πt)` from the open cone on `[0, 1]` to the closed
half-plane. -/
def OpenCone.arcToHalfPlane : OpenCone (Icc (0 : ℝ) 1) → EuclideanHalfSpace 2 :=
  OpenCone.lift arcConePoint fun t t' => by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [arcConePoint]

theorem sqrt_arcConePoint (t : Icc (0 : ℝ) 1) (r : ℝ≥0) :
    √((arcConePoint t r).1 0 ^ 2 + (arcConePoint t r).1 1 ^ 2) = r := by
  rw [arcConePoint_zero, arcConePoint_one, mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq,
    mul_one]
  exact Real.sqrt_sq r.2

theorem OpenCone.isHomeomorph_arcToHalfPlane : IsHomeomorph OpenCone.arcToHalfPlane := by
  have hc : Continuous fun p : Icc (0 : ℝ) 1 × ℝ≥0 => arcConePoint p.1 p.2 := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (NNReal.continuous_coe.comp continuous_snd).mul (Real.continuous_sin.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
    · exact (NNReal.continuous_coe.comp continuous_snd).mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
  refine OpenCone.isHomeomorph_of_radius (OpenCone.continuous_lift _ hc) ⟨?_, ?_⟩
    (Real.continuous_sqrt.comp
      ((((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).pow 2).add
        (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).pow 2)))
    fun x => ?_
  · intro x y hxy
    induction x using OpenCone.ind with | h t r => ?_
    induction y using OpenCone.ind with | h u s => ?_
    change arcConePoint t r = arcConePoint u s at hxy
    have hrs : r = s := by
      have := sqrt_arcConePoint t r
      rw [hxy, sqrt_arcConePoint] at this
      exact NNReal.coe_injective this.symm
    subst hrs
    rcases eq_or_ne r 0 with rfl | hr
    · exact OpenCone.mk_zero_eq _ _
    have h1 := congrArg (fun y : EuclideanHalfSpace 2 => y.1 1) hxy
    simp only [arcConePoint_one] at h1
    have hcos := mul_left_cancel₀ (NNReal.coe_ne_zero.2 hr) h1
    have ht : Real.pi * t = Real.pi * u := by
      rw [← Real.arccos_cos (x := Real.pi * t) (by have := t.2.1; positivity)
          (by nlinarith [t.2.2, Real.pi_pos]), hcos,
        Real.arccos_cos (by have := u.2.1; positivity) (by nlinarith [u.2.2, Real.pi_pos])]
    rw [Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero ht)]
  · intro y
    set a := y.1 0
    set b := y.1 1
    have ha : 0 ≤ a := y.2
    set ρ := √(a ^ 2 + b ^ 2)
    have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
    rcases eq_or_lt_of_le hρ with hρ0 | hρ0
    · have hab : a ^ 2 + b ^ 2 = 0 := by
        rw [← Real.sqrt_eq_zero (by positivity)]
        exact hρ0.symm
      have ha0 : a = 0 := by nlinarith
      have hb0 : b = 0 := by nlinarith
      refine ⟨OpenCone.mk ⟨0, le_rfl, zero_le_one⟩ 0, ?_⟩
      apply Subtype.ext
      ext i
      fin_cases i
      · change (0 : ℝ) * _ = a
        rw [zero_mul, ha0]
      · change (0 : ℝ) * _ = b
        rw [zero_mul, hb0]
    have hbρ : |b| ≤ ρ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hb1 : -1 ≤ b / ρ := by
      rw [le_div_iff₀ hρ0]
      linarith [neg_abs_le b]
    have hb2 : b / ρ ≤ 1 := by
      rw [div_le_iff₀ hρ0]
      linarith [le_abs_self b]
    set θ := Real.arccos (b / ρ)
    have ht : θ / Real.pi ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
    have hθ : Real.pi * (θ / Real.pi) = θ := by field_simp
    have hρ2 : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨OpenCone.mk ⟨θ / Real.pi, ht⟩ ⟨ρ, hρ⟩, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · change ρ * Real.sin (Real.pi * (θ / Real.pi)) = a
      rw [hθ, Real.sin_arccos, div_pow, one_sub_div (by positivity), hρ2, add_sub_cancel_right,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq ha, ← hρ2, Real.sqrt_sq hρ,
        mul_div_cancel₀ _ hρ0.ne']
    · change ρ * Real.cos (Real.pi * (θ / Real.pi)) = b
      rw [hθ, Real.cos_arccos hb1 hb2, mul_div_cancel₀ _ hρ0.ne']
  · induction x using OpenCone.ind with | h t r => ?_
    change √((arcConePoint t r).1 0 ^ 2 + (arcConePoint t r).1 1 ^ 2) = _
    rw [sqrt_arcConePoint, OpenCone.radius_mk]

/-- **The open cone on an arc is a closed half-plane.** -/
def OpenCone.arcHomeomorph : OpenCone (Icc (0 : ℝ) 1) ≃ₜ EuclideanHalfSpace 2 :=
  OpenCone.isHomeomorph_arcToHalfPlane.homeomorph

/-- **The open cone on an arc is a manifold with boundary** of dimension `2` (a closed
half-plane). -/
theorem isManifoldWithBoundaryOfDim_openCone_of_homeomorph_icc {B : Type*}
    [TopologicalSpace B] (e : B ≃ₜ Icc (0 : ℝ) 1) : IsManifoldWithBoundaryOfDim (OpenCone B) 1 :=
  (isManifoldWithBoundaryOfDim_congr ((OpenCone.congr e).trans OpenCone.arcHomeomorph)).2
    isManifoldWithBoundaryOfDim_euclideanHalfSpace

end TopComb
