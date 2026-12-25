module

public import TopComb.Index.InvolutionDegree.Degree
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Fixed components of large dimension

Let `M` be the product of the sphere `S^k` and the real projective space of dimension `r + 1`, with
the involution `(u, [z : p]) ↦ (u, [-z : p])`, and let `N` be the unit sphere of
`ℝ^{k+1} ⊕ ℝ^{r+1}`, with the involution `(a, b) ↦ (a, -b)`. For `k, r ≥ 1` these are smooth
involutions of closed connected manifolds of dimension `k + r + 1`, and the fixed set of `N` is a
sphere of dimension `k`. The components of the fixed set of `M` are `S^k × {[1 : 0]}`, of dimension
`k`, and the product of `S^k` and the projective space `z = 0`, of dimension `k + r`.

The equivariant map `(u, [z : p]) ↦ (‖p‖² u + z² e, z p)`, normalized, has odd degree and is
constant on `S^k × {[1 : 0]}`. So the degree modulo two of an equivariant map `M → N` is not a sum
of multiples of the degrees on the components of dimension `k`, with coefficients that depend only
on the actions (`TopComb.InvolutionDegree.ProjectiveExample.not_exists_coefficients`). The bound on
the dimensions of the components in `TopComb.InvolutionDegree.degreeModTwo_eq_sum` is therefore
needed. The manifold `M` is orientable if `r` is even.

The statement concerns Corollary 3.11 of Kushkuley and Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps* (p. 53).
-/

@[expose] public section

open Set TauCeti Metric Module Topology Projectivization
open scoped Manifold ContDiff RealInnerProductSpace LinearAlgebra.Projectivization

namespace TopComb.InvolutionDegree.ProjectiveExample

noncomputable section

/-! ### Two lemmas on vectors -/

section Vectors

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem normalize_smul {c : ℝ} (hc : 0 < c) (w : W) : ‖c • w‖⁻¹ • c • w = ‖w‖⁻¹ • w := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]

theorem exists_eq_smul_of_normalize_eq {w w' : W} (hw : w ≠ 0) (hw' : w' ≠ 0)
    (h : ‖w‖⁻¹ • w = ‖w'‖⁻¹ • w') : ∃ c : ℝ, 0 < c ∧ w = c • w' := by
  refine ⟨‖w‖ * ‖w'‖⁻¹, mul_pos (norm_pos_iff.2 hw) (inv_pos.2 (norm_pos_iff.2 hw')), ?_⟩
  rw [mul_smul, ← h, smul_inv_smul₀ (norm_ne_zero_iff.2 hw)]

theorem le_one_of_eq {u u' e : W} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (he : ‖e‖ = 1) {ρ l : ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (h : (l ^ 2 * ρ) • u + e = l • (ρ • u' + e)) (hue : ⟪u, e⟫ < 0) :
    l ≤ 1 := by
  by_contra! h1
  have h2 : (l * ρ) • u' = (l ^ 2 * ρ) • u - (l - 1) • e := by
    rw [smul_add, smul_smul] at h
    rw [sub_smul, one_smul, sub_sub_eq_add_sub, h, add_sub_cancel_right]
  have h3 := congrArg (fun w => ‖w‖ ^ 2) h2
  simp only [norm_sub_sq_real, norm_smul, hu, hu', he, real_inner_smul_left, real_inner_smul_right,
    mul_one, Real.norm_eq_abs, sq_abs] at h3
  have h4 : 0 < l ^ 2 * ρ * ((l - 1) * -⟪u, e⟫) :=
    mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
  have h5 : 0 < l ^ 2 * ρ ^ 2 * (l ^ 2 - 1) := mul_pos (by positivity) (by nlinarith)
  nlinarith [sq_nonneg (l - 1)]

end Vectors

/-! ### The manifolds -/

variable (k r : ℕ)

/-- The space of the first coordinate. -/
abbrev E₁ := EuclideanSpace ℝ (Fin (k + 1))

/-- The space of the last coordinates. -/
abbrev E₂ := EuclideanSpace ℝ (Fin (r + 1))

/-- The product of a sphere and a projective space. -/
abbrev Source := sphere (0 : E₁ k) 1 × ℙ ℝ (Fin (r + 2) → ℝ)

/-- The space that contains the target. -/
abbrev Ambient := WithLp 2 (E₁ k × E₂ r)

/-- The target, a unit sphere. -/
abbrev Target := sphere (0 : Ambient k r) 1

instance instFactSphere : Fact (finrank ℝ (E₁ k) = k + 1) := ⟨finrank_euclideanSpace_fin⟩

instance instFactAmbient : Fact (finrank ℝ (Ambient k r) = k + r + 1 + 1) := ⟨by
  rw [(WithLp.linearEquiv 2 ℝ (E₁ k × E₂ r)).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]
  omega⟩

/-- The model of the source. -/
abbrev Model := EuclideanSpace ℝ (Fin k) × (Fin (r + 1) → ℝ)

theorem finrank_model : finrank ℝ (Model k r) = k + r + 1 := by
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_fin_fun, add_assoc]

instance instChartedSpaceSource : ChartedSpace (Model k r) (Source k r) :=
  prodChartedSpace (EuclideanSpace ℝ (Fin k)) (sphere (0 : E₁ k) 1) (Fin (r + 1) → ℝ)
    (ℙ ℝ (Fin (r + 2) → ℝ))

instance instIsManifoldSource : IsManifold 𝓘(ℝ, Model k r) ∞ (Source k r) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓡 k) (I' := 𝓘(ℝ, Fin (r + 1) → ℝ)) (sphere (0 : E₁ k) 1)
    (ℙ ℝ (Fin (r + 2) → ℝ))

variable {k} in
theorem connectedSpace_sphere (hk : 1 ≤ k) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (hW : finrank ℝ W = k + 1) : ConnectedSpace (sphere (0 : W) 1) := by
  refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
  rw [← finrank_eq_rank, hW]
  exact_mod_cast Nat.lt_succ_of_le hk

variable {k} in
theorem connectedSpace_source (hk : 1 ≤ k) : ConnectedSpace (Source k r) :=
  have := connectedSpace_sphere hk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k + 1))
  inferInstance

/-! ### The involutions -/

/-- The change of the sign of the first homogeneous coordinate. -/
def signMap : (Fin (r + 2) → ℝ) →ₗ[ℝ] Fin (r + 2) → ℝ :=
  LinearMap.pi (Fin.cons (-LinearMap.proj 0) fun i => LinearMap.proj i.succ)

variable {r}

@[simp] theorem signMap_zero (v : Fin (r + 2) → ℝ) : signMap r v 0 = -v 0 := rfl

@[simp] theorem signMap_succ (v : Fin (r + 2) → ℝ) (i : Fin (r + 1)) :
    signMap r v i.succ = v i.succ := rfl

theorem signMap_signMap (v : Fin (r + 2) → ℝ) : signMap r (signMap r v) = v :=
  funext (Fin.cases (neg_neg _) fun _ => rfl)

theorem signMap_injective : Function.Injective (signMap r) :=
  Function.Involutive.injective signMap_signMap

variable (r)

/-- The involution `(u, [z : p]) ↦ (u, [-z : p])` of the source. -/
def sourceMap : C(Source k r, Source k r) :=
  ⟨Prod.map id (map (signMap r) signMap_injective),
    continuous_id.prodMap (continuous_map _ (signMap r).continuous_of_finiteDimensional)⟩

theorem sourceMap_sourceMap (x : Source k r) : sourceMap k r (sourceMap k r x) = x := by
  obtain ⟨u, x⟩ := x
  induction x using ind with
  | h v hv =>
    refine Prod.ext rfl ?_
    change map (signMap r) signMap_injective (map (signMap r) signMap_injective (mk ℝ v hv)) =
      mk ℝ v hv
    simp only [map_mk, signMap_signMap]

theorem contMDiff_sourceMap :
    ContMDiff 𝓘(ℝ, Model k r) 𝓘(ℝ, Model k r) ∞ (sourceMap k r) := by
  rw [modelWithCornersSelf_prod]
  exact ContMDiff.prodMap (I := 𝓡 k) (I' := 𝓡 k) (J := 𝓘(ℝ, Fin (r + 1) → ℝ))
    (J' := 𝓘(ℝ, Fin (r + 1) → ℝ)) contMDiff_id (contMDiff_map (signMap r) signMap_injective ∞)

/-- The linear involution `(a, b) ↦ (a, -b)`. -/
def ambientMap : Ambient k r →ₗᵢ[ℝ] Ambient k r where
  toFun p := WithLp.toLp 2 (p.fst, -p.snd)
  map_add' p q := WithLp.ofLp_injective 2 (Prod.ext rfl (neg_add p.snd q.snd))
  map_smul' c p := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_neg c p.snd).symm)
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    refine (WithLp.prod_norm_sq_eq_of_L2 _).trans
      (Eq.trans (congrArg (‖p.fst‖ ^ 2 + · ^ 2) (norm_neg p.snd))
        (WithLp.prod_norm_sq_eq_of_L2 p).symm)

theorem ambientMap_ambientMap (p : Ambient k r) : ambientMap k r (ambientMap k r p) = p :=
  WithLp.ofLp_injective 2 (Prod.ext rfl (neg_neg p.snd))

/-- The involution of the target. -/
abbrev targetMap : C(Target k r, Target k r) := sphereMap (ambientMap k r)

theorem contMDiff_targetMap : ContMDiff (𝓡 (k + r + 1)) (𝓡 (k + r + 1)) ∞ (targetMap k r) :=
  ContMDiff.codRestrict_sphere (f := fun w : Target k r => ambientMap k r w)
    ((ambientMap k r).toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_coe_sphere)
    (apply_mem_sphere (ambientMap k r))

/-- The fixed vectors of the target. -/
def fixedVectorsEquiv : fixedVectors (ambientMap k r) ≃ₗ[ℝ] E₁ k where
  toFun p := (p : Ambient k r).fst
  invFun a := ⟨WithLp.toLp 2 (a, 0), WithLp.ofLp_injective 2 (Prod.ext rfl neg_zero)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    have h : -(p : Ambient k r).snd = (p : Ambient k r).snd :=
      congrArg WithLp.snd (show ambientMap k r p = p from p.2)
    have h1 : (p : Ambient k r).snd = 0 := by
      rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h
      exact (smul_eq_zero.1 h).resolve_left two_ne_zero
    exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl h1.symm))
  right_inv _ := rfl

theorem finrank_fixedVectors_ambientMap :
    finrank ℝ (fixedVectors (ambientMap k r)) = k + 1 := by
  rw [(fixedVectorsEquiv k r).finrank_eq, finrank_euclideanSpace_fin]

/-- The fixed set of the target is connected. -/
theorem connectedSpace_fix_targetMap (hk : 1 ≤ k) : ConnectedSpace (Fix (targetMap k r)) := by
  have := connectedSpace_sphere hk (finrank_fixedVectors_ambientMap k r)
  exact (fixSphereHomeomorph (ambientMap k r)).symm.surjective.connectedSpace
    (fixSphereHomeomorph (ambientMap k r)).symm.continuous

/-- The fixed set of the target has dimension `k`. -/
theorem isLocallyEuclideanAt_fix_targetMap (y : Fix (targetMap k r)) :
    IsLocallyEuclideanAt y k := by
  have : Fact (finrank ℝ (fixedVectors (ambientMap k r)) = k + 1) :=
    ⟨finrank_fixedVectors_ambientMap k r⟩
  have h := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin k))
    (fixSphereHomeomorph (ambientMap k r) y)
  rw [finrank_euclideanSpace_fin] at h
  exact .of_map (fixSphereHomeomorph (ambientMap k r)).isOpenEmbedding h

/-! ### The fixed set of the source -/

theorem single_ne_zero : (Pi.single 0 1 : Fin (r + 2) → ℝ) ≠ 0 := fun h => by
  simpa using congrFun h 0

/-- The isolated fixed point `[1 : 0]` of the projective space. -/
def point : ℙ ℝ (Fin (r + 2) → ℝ) := mk ℝ (Pi.single 0 1) (single_ne_zero r)

variable {r} in
theorem mk_eq_point_iff {v : Fin (r + 2) → ℝ} (hv : v ≠ 0) :
    mk ℝ v hv = point r ↔ Fin.tail v = 0 := by
  rw [point, mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩
    ext i
    simp [Fin.tail]
  · intro h
    refine ⟨v 0, funext fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa [Fin.tail] using (congrFun h j).symm

/-- The inclusion of the coordinates `p`. -/
def consMap : (Fin (r + 1) → ℝ) →ₗ[ℝ] Fin (r + 2) → ℝ :=
  LinearMap.pi (Fin.cons 0 fun i => LinearMap.proj i)

theorem consMap_injective : Function.Injective (consMap r) := fun _ _ h =>
  funext fun i => congrFun h i.succ

theorem signMap_consMap (p : Fin (r + 1) → ℝ) : signMap r (consMap r p) = consMap r p :=
  funext (Fin.cases neg_zero fun _ => rfl)

theorem map_consMap_mem (u : sphere (0 : E₁ k) 1) (y : ℙ ℝ (Fin (r + 1) → ℝ)) :
    (u, map (consMap r) (consMap_injective r) y) ∈ Fix (sourceMap k r) := by
  induction y using ind with
  | h p hp =>
    refine Prod.ext rfl ?_
    change map (signMap r) signMap_injective (map (consMap r) (consMap_injective r) (mk ℝ p hp)) =
      map (consMap r) (consMap_injective r) (mk ℝ p hp)
    simp only [map_mk, signMap_consMap]

/-- The component of the fixed set given by `z = 0`. -/
def hyperplane : C(sphere (0 : E₁ k) 1 × ℙ ℝ (Fin (r + 1) → ℝ), Fix (sourceMap k r)) :=
  ⟨fun x => ⟨(x.1, map (consMap r) (consMap_injective r) x.2), map_consMap_mem k r x.1 x.2⟩,
    ((continuous_id.prodMap (continuous_map _
      (consMap r).continuous_of_finiteDimensional)).subtype_mk _)⟩

theorem range_hyperplane : range (hyperplane k r) = {x | x.1.2 ≠ point r} := by
  ext ⟨⟨u, x⟩, hx⟩
  constructor
  · rintro ⟨⟨u', y⟩, hy⟩
    induction y using ind with
    | h p hp =>
      have h1 : map (consMap r) (consMap_injective r) (mk ℝ p hp) = x :=
        congrArg (fun z : Fix (sourceMap k r) => z.1.2) hy
      change x ≠ point r
      rw [← h1, map_mk]
      exact fun h => hp ((mk_eq_point_iff _).1 h)
  · intro h
    change x ≠ point r at h
    induction x using ind with
    | h v hv =>
      rw [ne_eq, mk_eq_point_iff] at h
      have h1 : map (signMap r) signMap_injective (mk ℝ v hv) = mk ℝ v hv := congrArg Prod.snd hx
      rw [map_mk, mk_eq_mk_iff'] at h1
      obtain ⟨a, ha⟩ := h1
      have h2 : a = 1 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 h
        have h3 : a * v i.succ = v i.succ := congrFun ha i.succ
        exact mul_right_cancel₀ (show v i.succ ≠ 0 from hi) (h3.trans (one_mul _).symm)
      have h3 : v 0 = 0 := by
        have h4 : a * v 0 = -v 0 := congrFun ha 0
        rw [h2, one_mul] at h4
        exact self_eq_neg.1 h4
      refine ⟨(u, mk ℝ (Fin.tail v) h), Subtype.ext (Prod.ext rfl ?_)⟩
      change map (consMap r) (consMap_injective r) (mk ℝ (Fin.tail v) h) = mk ℝ v hv
      rw [map_mk]
      congr 1
      ext i
      refine Fin.cases ?_ (fun j => rfl) i
      exact h3.symm

theorem isOpenEmbedding_hyperplane : IsOpenEmbedding (hyperplane k r) := by
  refine ⟨((hyperplane k r).continuous.isClosedEmbedding fun x y h => ?_).isEmbedding, ?_⟩
  · exact Prod.ext (congrArg (fun z : Fix (sourceMap k r) => z.1.1) h)
      (map_injective _ (consMap_injective r) (congrArg (fun z : Fix (sourceMap k r) => z.1.2) h))
  · rw [range_hyperplane]
    exact isOpen_compl_singleton.preimage (continuous_snd.comp continuous_subtype_val)

/-- At a point with `z = 0`, the fixed set of the source has dimension `k + r`. -/
theorem isLocallyEuclideanAt_fix_sourceMap {x : Fix (sourceMap k r)} (hx : x.1.2 ≠ point r) :
    IsLocallyEuclideanAt x (k + r) := by
  obtain ⟨y, rfl⟩ : x ∈ range (hyperplane k r) := range_hyperplane k r ▸ hx
  have h1 := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin k)) y.1
  have h2 := isLocallyEuclideanAt_of_chartedSpace (E := Fin r → ℝ) y.2
  simp only [finrank_euclideanSpace_fin, finrank_fin_fun] at h1 h2
  exact (h1.prod h2).map (isOpenEmbedding_hyperplane k r)

/-! ### The map -/

/-- A unit vector. -/
def unit : E₁ k := EuclideanSpace.single 0 1

theorem norm_unit : ‖unit k‖ = 1 := by simp [unit]

variable {k r}

/-- The coordinates `p` of a vector. -/
def last (v : Fin (r + 2) → ℝ) : E₂ r := WithLp.toLp 2 (Fin.tail v)

theorem last_eq_zero_iff {v : Fin (r + 2) → ℝ} : last v = 0 ↔ Fin.tail v = 0 :=
  ⟨fun h => congrArg WithLp.ofLp h, fun h => congrArg (WithLp.toLp 2) h⟩

theorem last_smul (c : ℝ) (v : Fin (r + 2) → ℝ) : last (c • v) = c • last v := rfl

theorem continuous_last : Continuous (last (r := r)) :=
  (PiLp.continuous_toLp 2 _).comp (by unfold Fin.tail; fun_prop)

theorem eq_zero_of_last {v : Fin (r + 2) → ℝ} (h0 : v 0 = 0) (h : last v = 0) : v = 0 :=
  funext (Fin.cases h0 fun j => congrFun (last_eq_zero_iff.1 h) j)

/-- The vector `(‖p‖² u + z² e, z p)`. -/
def vector (u : E₁ k) (v : Fin (r + 2) → ℝ) : Ambient k r :=
  WithLp.toLp 2 (‖last v‖ ^ 2 • u + v 0 ^ 2 • unit k, v 0 • last v)

theorem vector_ne_zero {u : E₁ k} (hu : ‖u‖ = 1) {v : Fin (r + 2) → ℝ} (hv : v ≠ 0) :
    vector u v ≠ 0 := by
  intro h
  have h1 : ‖last v‖ ^ 2 • u + v 0 ^ 2 • unit k = 0 := congrArg WithLp.fst h
  have h2 : v 0 • last v = 0 := congrArg WithLp.snd h
  rcases smul_eq_zero.1 h2 with h3 | h3
  · have h4 : u ≠ 0 := fun h => by simp [h] at hu
    exact hv (eq_zero_of_last h3 (by simpa [h3, h4] using h1))
  · exact hv (eq_zero_of_last (by simpa [h3, unit] using h1) h3)

theorem vector_smul (u : E₁ k) (c : ℝ) (v : Fin (r + 2) → ℝ) :
    vector u (c • v) = c ^ 2 • vector u v := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change ‖last (c • v)‖ ^ 2 • u + (c * v 0) ^ 2 • unit k =
      c ^ 2 • (‖last v‖ ^ 2 • u + v 0 ^ 2 • unit k)
    rw [last_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, smul_add, smul_smul,
      smul_smul]
  · change (c * v 0) • last (c • v) = c ^ 2 • v 0 • last v
    rw [last_smul, smul_smul, smul_smul]
    congr 1
    ring

theorem vector_signMap (u : E₁ k) (v : Fin (r + 2) → ℝ) :
    vector u (signMap r v) = ambientMap k r (vector u v) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change ‖last v‖ ^ 2 • u + (-v 0) ^ 2 • unit k = ‖last v‖ ^ 2 • u + v 0 ^ 2 • unit k
    rw [neg_sq]
  · exact neg_smul _ _

theorem continuous_vector :
    Continuous fun x : E₁ k × (Fin (r + 2) → ℝ) => vector (k := k) x.1 x.2 := by
  have := continuous_last (r := r)
  unfold vector
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk ?_ ?_) <;> fun_prop

/-- The normalized vector. -/
def sphereVector (x : sphere (0 : E₁ k) 1 × {v : Fin (r + 2) → ℝ // v ≠ 0}) : Target k r :=
  ⟨‖vector x.1.1 x.2.1‖⁻¹ • vector x.1.1 x.2.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 (vector_ne_zero (norm_eq_of_mem_sphere x.1) x.2.2)⟩

theorem continuous_sphereVector : Continuous (sphereVector (k := k) (r := r)) := by
  let j : sphere (0 : E₁ k) 1 × {v : Fin (r + 2) → ℝ // v ≠ 0} → E₁ k × (Fin (r + 2) → ℝ) :=
    fun x => (x.1.1, x.2.1)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have h := (continuous_vector (k := k) (r := r)).comp hj
  exact ((h.norm.inv₀ fun x => norm_ne_zero_iff.2
    (vector_ne_zero (norm_eq_of_mem_sphere x.1) x.2.2)).smul h).subtype_mk _

theorem sphereVector_rep (u : sphere (0 : E₁ k) 1) (v : {v : Fin (r + 2) → ℝ // v ≠ 0}) :
    sphereVector (u, ⟨(mk ℝ v.1 v.2).rep, rep_ne_zero _⟩) = sphereVector (u, v) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℝ v.1 v.2
  refine Subtype.ext ?_
  change ‖vector u.1 (mk ℝ v.1 v.2).rep‖⁻¹ • vector u.1 (mk ℝ v.1 v.2).rep = _
  rw [← ha, Units.smul_def, vector_smul]
  exact normalize_smul (sq_pos_of_ne_zero a.ne_zero) _

variable (k r) in
/-- The equivariant map `(u, [z : p]) ↦ (‖p‖² u + z² e, z p)`, normalized. -/
def oddMap : C(Source k r, Target k r) where
  toFun x := sphereVector (x.1, ⟨x.2.rep, rep_ne_zero _⟩)
  continuous_toFun := by
    have hq : IsOpenQuotientMap (Prod.map id (mk' ℝ) :
        sphere (0 : E₁ k) 1 × {v : Fin (r + 2) → ℝ // v ≠ 0} → Source k r) :=
      IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk'
    refine hq.isQuotientMap.continuous_iff.2 (continuous_sphereVector.congr fun x => ?_)
    exact (sphereVector_rep x.1 x.2).symm

theorem oddMap_mk (u : sphere (0 : E₁ k) 1) {v : Fin (r + 2) → ℝ} (hv : v ≠ 0) :
    (oddMap k r (u, mk ℝ v hv) : Ambient k r) = ‖vector u.1 v‖⁻¹ • vector u.1 v :=
  congrArg Subtype.val (sphereVector_rep u ⟨v, hv⟩)

theorem oddMap_sourceMap (x : Source k r) :
    oddMap k r (sourceMap k r x) = targetMap k r (oddMap k r x) := by
  obtain ⟨u, x⟩ := x
  induction x using ind with
  | h v hv =>
    refine Subtype.ext ?_
    change (oddMap k r (u, map _ _ (mk ℝ v hv)) : Ambient k r) =
      ambientMap k r (oddMap k r (u, mk ℝ v hv))
    rw [map_mk, oddMap_mk, oddMap_mk, vector_signMap, LinearIsometry.norm_map, map_smul]

/-- The map is constant on `S^k × {[1 : 0]}`. -/
theorem oddMap_point (u u' : sphere (0 : E₁ k) 1) :
    oddMap k r (u, point r) = oddMap k r (u', point r) := by
  have h : ∀ w : E₁ k, vector w (Pi.single 0 1 : Fin (r + 2) → ℝ) =
      vector 0 (Pi.single 0 1 : Fin (r + 2) → ℝ) := fun w => by
    have h1 : last (Pi.single 0 1 : Fin (r + 2) → ℝ) = 0 :=
      last_eq_zero_iff.2 ((mk_eq_point_iff (single_ne_zero r)).1 rfl)
    simp [vector, h1]
  refine Subtype.ext ?_
  rw [point, oddMap_mk, oddMap_mk, h u, h u']

/-- The open set on which the map is injective. -/
def region : Set (Source k r) := {x | (oddMap k r x : Ambient k r).snd ≠ 0 ∧ ⟪x.1.1, unit k⟫ < 0}

theorem isOpen_region : IsOpen (region (k := k) (r := r)) := by
  have h1 : Continuous fun x : Source k r => (oddMap k r x : Ambient k r).snd :=
    (WithLp.continuous_snd 2 _ _).comp (continuous_subtype_val.comp (oddMap k r).continuous)
  have h2 : Continuous fun x : Source k r => ⟪x.1.1, unit k⟫ :=
    (continuous_subtype_val.comp continuous_fst).inner continuous_const
  exact (isOpen_compl_singleton.preimage h1).inter (isOpen_lt h2 continuous_const)

theorem snd_oddMap_ne_zero_iff (u : sphere (0 : E₁ k) 1) {v : Fin (r + 2) → ℝ} (hv : v ≠ 0) :
    (oddMap k r (u, mk ℝ v hv) : Ambient k r).snd ≠ 0 ↔ v 0 ≠ 0 ∧ last v ≠ 0 := by
  rw [oddMap_mk]
  change ‖vector u.1 v‖⁻¹ • v 0 • last v ≠ 0 ↔ _
  rw [smul_ne_zero_iff, smul_ne_zero_iff]
  exact and_iff_right (inv_ne_zero (norm_ne_zero_iff.2
    (vector_ne_zero (norm_eq_of_mem_sphere u) hv)))

theorem injOn_oddMap : InjOn (oddMap k r) region := by
  rintro ⟨u, x⟩ ⟨hx1, hx2⟩ ⟨u', x'⟩ ⟨hy1, hy2⟩ h
  induction x using ind with | h v hv => ?_
  induction x' using ind with | h v' hv' => ?_
  rw [snd_oddMap_ne_zero_iff] at hx1 hy1
  change ⟪u.1, unit k⟫ < 0 at hx2
  change ⟪u'.1, unit k⟫ < 0 at hy2
  have hu := norm_eq_of_mem_sphere u
  have hu' := norm_eq_of_mem_sphere u'
  obtain ⟨c, hc, h1⟩ := exists_eq_smul_of_normalize_eq (vector_ne_zero hu hv)
    (vector_ne_zero hu' hv') (((oddMap_mk u hv).symm.trans (congrArg Subtype.val h)).trans
      (oddMap_mk u' hv'))
  have h2 : ‖last v‖ ^ 2 • u.1 + v 0 ^ 2 • unit k =
      c • (‖last v'‖ ^ 2 • u'.1 + v' 0 ^ 2 • unit k) := congrArg WithLp.fst h1
  have h3 : v 0 • last v = c • v' 0 • last v' := congrArg WithLp.snd h1
  -- the affine coordinates
  obtain ⟨hz, hp⟩ := hx1
  obtain ⟨hz', hp'⟩ := hy1
  let l : ℝ := c * v' 0 ^ 2 / v 0 ^ 2
  have hl : 0 < l := by positivity
  have h4 : last v = (l * (v 0 / v' 0)) • last v' := by
    have h5 : last v = (v 0)⁻¹ • (v 0 • last v) := (inv_smul_smul₀ hz _).symm
    rw [h5, h3, smul_smul, smul_smul]
    congr 1
    simp only [l]
    field_simp
  let ρ : ℝ := (‖last v'‖ / v' 0) ^ 2
  have hρ : 0 < ρ := by
    have := norm_pos_iff.2 hp'
    positivity
  have h5 : (l ^ 2 * ρ) • u.1 + unit k = l • (ρ • u'.1 + unit k) := by
    have h6 := congrArg (fun w => (v 0 ^ 2)⁻¹ • w) h2
    simp only [smul_add, smul_smul] at h6
    rw [inv_mul_cancel₀ (pow_ne_zero 2 hz), one_smul] at h6
    rw [smul_add, smul_smul]
    convert h6 using 3
    · rw [h4, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp only [ρ]
      field_simp
    · simp only [l, ρ]
      field_simp
    · simp only [l]
      field_simp
  have h6 : l ≤ 1 := le_one_of_eq hu hu' (norm_unit k) hρ hl h5 hx2
  have h7 : l⁻¹ ≤ 1 := by
    refine le_one_of_eq hu' hu (norm_unit k) (ρ := l ^ 2 * ρ) (by positivity) (inv_pos.2 hl) ?_ hy2
    rw [h5, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    congr 2
    field_simp
  have h8 : l = 1 := le_antisymm h6 ((inv_le_one₀ hl).1 h7)
  rw [h8, one_pow, one_mul, one_smul, add_left_inj] at h5
  rw [h8, one_mul] at h4
  refine Prod.ext (Subtype.ext (smul_right_injective _ hρ.ne' h5)) ?_
  refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨v 0 / v' 0, funext fun i => ?_⟩
  exact Fin.cases (div_mul_cancel₀ _ hz') (fun j => (congrArg (fun w : E₂ r => w j) h4).symm) i

/-- The map has odd degree. -/
theorem degreeModTwo_oddMap (hk : 1 ≤ k) : degreeModTwo (k + r + 1) (oddMap k r) = 1 := by
  have := connectedSpace_source r hk
  obtain ⟨μ, hμ⟩ := exists_isFundamental fun x : Source k r =>
    finrank_model k r ▸ isLocallyEuclideanAt_of_chartedSpace (E := Model k r) x
  -- the point `(-e, [1 : p])` with a unit vector `p`
  let u : sphere (0 : E₁ k) 1 := ⟨-unit k, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_unit]⟩
  let p : E₂ r := EuclideanSpace.single 0 1
  let v : Fin (r + 2) → ℝ := Fin.cons 1 p.ofLp
  have hp : ‖p‖ = 1 := by simp [p]
  have hv0 : v 0 = 1 := rfl
  have hvp : last v = p := rfl
  have hv : v ≠ 0 := fun h => one_ne_zero (hv0.symm.trans (congrFun h 0))
  let x : Source k r := (u, mk ℝ v hv)
  have h1 : vector u.1 v = WithLp.toLp 2 (0, p) := by simp [vector, hv0, hvp, hp, u]
  have hx : x ∈ region := by
    refine ⟨(snd_oddMap_ne_zero_iff u hv).2 ⟨hv0 ▸ one_ne_zero, hvp ▸ ?_⟩, ?_⟩
    · exact norm_ne_zero_iff.1 (hp ▸ one_ne_zero)
    · change ⟪-unit k, unit k⟫ < 0
      rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_unit]
      norm_num
  have h2 : ∀ y, oddMap k r y = oddMap k r x → y = x := by
    intro y hy
    refine injOn_oddMap ⟨hy ▸ hx.1, ?_⟩ hx hy
    obtain ⟨u', y⟩ := y
    induction y using ind with
    | h w hw =>
      have hu' := norm_eq_of_mem_sphere u'
      obtain ⟨c, hc, h3⟩ := exists_eq_smul_of_normalize_eq (vector_ne_zero hu' hw)
        (vector_ne_zero (norm_eq_of_mem_sphere u) hv)
        (((oddMap_mk u' hw).symm.trans (congrArg Subtype.val hy)).trans (oddMap_mk u hv))
      rw [h1] at h3
      have h4 : ‖last w‖ ^ 2 • u'.1 + w 0 ^ 2 • unit k = 0 :=
        (congrArg WithLp.fst h3).trans (smul_zero c)
      have h5 : w 0 ≠ 0 := ((snd_oddMap_ne_zero_iff u' hw).1 (by rw [hy]; exact hx.1)).1
      have h6 := congrArg (fun a => ⟪a, unit k⟫) h4
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unit,
        inner_zero_left] at h6
      change ⟪u'.1, unit k⟫ < 0
      by_contra! h7
      have : 0 < w 0 ^ 2 := by positivity
      nlinarith [mul_nonneg (sq_nonneg ‖last w‖) h7]
  have h3 : IsOpenEmbedding ((oddMap k r).comp (incl (region (k := k) (r := r)))) :=
    isOpen_region.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := Model k r)
      (F := EuclideanSpace ℝ (Fin (k + r + 1))) (oddMap k r).continuous.continuousOn injOn_oddMap
      (by rw [finrank_model, finrank_euclideanSpace_fin])
  refine ite_eq_right fun h => ?_
  exact hmap_ne_zero_of_isOpenEmbedding (E := Model k r) (finrank_model k r) (oddMap k r)
    isOpen_region.isOpenEmbedding_subtypeVal h3 (v := ⟨x, hx⟩) h2 hμ.1
    (LinearMap.congr_fun h μ)

/-! ### The statement -/

/-- **The bound on the dimensions of the components is needed.** The degree modulo two of an
equivariant map from the product of a sphere and a projective space to the sphere is not a sum of
multiples of the degrees modulo two on the components of the fixed set that have the dimension of
the fixed set of the target, with coefficients that do not depend on the map. -/
theorem not_exists_coefficients (hk : 1 ≤ k) (hr : 1 ≤ r)
    [Fintype (ConnectedComponents (Fix (sourceMap k r)))]
    {m : ConnectedComponents (Fix (sourceMap k r)) → ℕ}
    (hm : ∀ x : Fix (sourceMap k r), IsLocallyEuclideanAt x (m x)) :
    ¬∃ a : ConnectedComponents (Fix (sourceMap k r)) → ZMod 2,
      ∀ (f : C(Source k r, Target k r)) (hf : ∀ x, f (sourceMap k r x) = targetMap k r (f x)),
        degreeModTwo (k + r + 1) f =
          ∑ c with m c = k, a c * degreeModTwo k ((fixMap f hf).comp (incl (component c))) := by
  rintro ⟨a, ha⟩
  have h1 := ha (oddMap k r) oddMap_sourceMap
  rw [degreeModTwo_oddMap hk, Finset.sum_eq_zero] at h1
  · exact one_ne_zero h1
  intro c hc
  have := connectedSpace_component c
  rw [degreeModTwo_eq_zero_of_const hk, mul_zero]
  have h2 : ∀ x : component c, x.1.1.2 = point r := fun x => by
    by_contra h3
    have h4 := (hm x.1).eq (isLocallyEuclideanAt_fix_sourceMap k r h3)
    rw [show ((x.1 : Fix (sourceMap k r)) : ConnectedComponents (Fix (sourceMap k r))) = c from x.2,
      (Finset.mem_filter.1 hc).2] at h4
    omega
  intro x x'
  refine Subtype.ext ?_
  change oddMap k r (x.1.1.1, x.1.1.2) = oddMap k r (x'.1.1.1, x'.1.1.2)
  rw [h2, h2]
  exact oddMap_point _ _

end

end TopComb.InvolutionDegree.ProjectiveExample
