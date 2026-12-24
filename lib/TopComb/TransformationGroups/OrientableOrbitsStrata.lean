module

public import TopComb.TransformationGroups.ManifoldPart
public import TopComb.TransformationGroups.SpecialExceptionalAbsent
public import TopComb.Cech.DoubleCoverSimplyConnected

@[expose] public section

/-!
# Charts of a locally smooth action adapted to the orbit types

Let a compact Lie group `G` act locally smoothly on `M`, locally Euclidean of dimension `n`. A
linear slice `S ≅ ℝᵐ` at `z` and a local cross section of `G → G/G_z` give a chart `e : ℝⁿ → M`
at `z` in which the points of type `G/G_z` form a linear subspace `F`, and in which the orbit type
of `e(v)` is constant along `t v + a`, `t ≠ 0`, `a ∈ F` (`TopComb.exists_strataChart`). The
codimension `stratumCodim G n z` in `M` of the stratum through `z` is the codimension of `F`, and
it is smaller at the points off `F`.
-/

noncomputable section

open Set Filter Topology MulAction Function Pointwise Module
open scoped ContDiff

namespace TopComb

universe u

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type*} [TopologicalSpace M] [T2Space M]
  [MulAction G M] [ContinuousSMul G M]

include I

/-- **Charts of a tube**: for a slice `S` at `z` and `G/G_z` locally Euclidean of dimension `c`,
there is a map `τ : ℝᶜ → G`, with `τ(0) ∈ G_z`, such that `(u, s) ↦ τ(u) s` is an open embedding of
`ℝᶜ × S` in `M`. -/
theorem IsSlice.exists_tubeChart {z : M} {S : Set M} (hS : IsSlice G z S) {c : ℕ}
    (hc : ∀ q : G ⧸ stabilizer G z, IsLocallyEuclideanAt q c) :
    ∃ τ : EuclideanSpace ℝ (Fin c) → G, τ 0 ∈ stabilizer G z ∧
      IsOpenEmbedding fun p : EuclideanSpace ℝ (Fin c) × S => τ p.1 • (p.2 : M) := by
  have := (isFiniteDimRealLieGroup_of_lieGroup I G).isTopologicalGroup
  have hK : IsClosed (stabilizer G z : Set G) :=
    TauCeti.isClosed_stabilizer (x := z) (continuous_id.smul continuous_const)
  obtain ⟨hzS, hS', ht⟩ := hS
  set T := subMulActionOfSMulSubset (stabilizer G z) S hS'.subset
  obtain ⟨U, hU, hq, σ, hσ, hσq⟩ := exists_localSection_of_lieGroup I (stabilizer G z) hK
    ((1 : G) : G ⧸ stabilizer G z)
  let e : T × U ≃ₜ (twistedProj (stabilizer G z) T ⁻¹' U : Set (TwistedProduct _ T)) :=
    twistedChartHomeomorph T (cosetChart U hU σ hσ hσq) (cosetChart_mem U hU σ hσ hσq)
  have hopen : IsOpen (twistedProj (stabilizer G z) T ⁻¹' U) :=
    hU.preimage (continuous_twistedProj T)
  have hι : IsOpenEmbedding fun p : T × U => TwistedProduct.twistedSMul T (e p) :=
    ht.isOpenEmbedding.comp (hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
  have hι' : (fun p : T × U => TwistedProduct.twistedSMul T (e p)) =
      fun p => σ p.2 • (p.1 : M) := by
    funext p
    have h1 : (e p : TwistedProduct (stabilizer G z) T) =
        TwistedProduct.mk (σ p.2 * (((1 : stabilizer G z)⁻¹ : stabilizer G z) : G)) p.1 := rfl
    rw [h1, TwistedProduct.twistedSMul_mk, inv_one, Subgroup.coe_one, mul_one]
  rw [hι'] at hι
  obtain ⟨φ, hφ, ⟨v₀, hv₀⟩, hφU⟩ := (hc ((1 : G) : G ⧸ stabilizer G z)).exists_subset
    (hU.mem_nhds hq)
  let j : EuclideanSpace ℝ (Fin c) → U := fun u => ⟨φ (u + v₀), hφU ⟨_, rfl⟩⟩
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal
      (hφ.comp (Homeomorph.addRight v₀).isOpenEmbedding)
  refine ⟨fun u => σ (j u), ?_, ?_⟩
  · have h1 : ((σ (j 0) : G) : G ⧸ stabilizer G z) = ((1 : G) : G ⧸ stabilizer G z) := by
      rw [hσq, ← hv₀]
      exact congrArg φ (zero_add v₀)
    simpa using inv_mem (QuotientGroup.eq.1 h1)
  · exact hι.comp (((Homeomorph.refl T).isOpenEmbedding.prodMap hj).comp
      (Homeomorph.prodComm (EuclideanSpace ℝ (Fin c)) T).isOpenEmbedding)

end Chart

/-! ### The dimension of the stratum through a point -/

section Dimension

variable (G : Type*) {M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]

/-- **The dimension of the stratum through `z`**: the dimension of `M_(G_z)` at `z`. -/
def stratumDim (z : M) : ℕ :=
  sInf {k | IsLocallyEuclideanAt (⟨z, mem_pointsOfType_stabilizer z⟩ :
    pointsOfTypeSubMulAction G (stabilizer G z)) k}

/-- **The codimension of the stratum through `z`** in an `n`-dimensional `M`. -/
def stratumCodim (n : ℕ) (z : M) : ℕ :=
  n - stratumDim G z

variable {G}

theorem stratumDim_eq {z : M} {k : ℕ}
    (h : IsLocallyEuclideanAt (⟨z, mem_pointsOfType_stabilizer z⟩ :
      pointsOfTypeSubMulAction G (stabilizer G z)) k) : stratumDim G z = k :=
  (Nat.sInf_mem (s := {k | IsLocallyEuclideanAt (⟨z, mem_pointsOfType_stabilizer z⟩ :
    pointsOfTypeSubMulAction G (stabilizer G z)) k}) ⟨k, h⟩).eq h

/-- In a chart `e : Y → M`, the dimension of the stratum through `e(p)` is the dimension at `p`
of the set of points of the same type. -/
theorem isLocallyEuclideanAt_pointsOfType_iff {Y : Type*} [TopologicalSpace Y] {e : Y → M}
    (he : IsOpenEmbedding e) (p : Y) (k : ℕ) :
    IsLocallyEuclideanAt (⟨e p, mem_pointsOfType_stabilizer (e p)⟩ :
        pointsOfTypeSubMulAction G (stabilizer G (e p))) k ↔
      IsLocallyEuclideanAt (⟨p, rfl⟩ : {q : Y | orbitTypeOf G (e q) = orbitTypeOf G (e p)}) k := by
  let j : {q : Y | orbitTypeOf G (e q) = orbitTypeOf G (e p)} →
      pointsOfTypeSubMulAction G (stabilizer G (e p)) (X := M) := fun q => ⟨e q, q.2⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨.of_comp ((he.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val (he.isEmbedding.comp .subtypeVal), ?_⟩
    have : range j = Subtype.val ⁻¹' range e := by
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨q, congrArg Subtype.val hq⟩
      · rintro ⟨q, rfl⟩
        exact ⟨⟨q, hx⟩, rfl⟩
    rw [this]
    exact he.isOpen_range.preimage continuous_subtype_val
  exact ⟨fun h => .of_map hj h, fun h => h.map hj⟩

/-- A homeomorphism of a chart that preserves the orbit types preserves the dimensions of the
strata. -/
theorem stratumDim_eq_of_homeomorph {Y : Type*} [TopologicalSpace Y] {e : Y → M}
    (he : IsOpenEmbedding e) (L : Y ≃ₜ Y) (hL : ∀ q, orbitTypeOf G (e (L q)) = orbitTypeOf G (e q))
    (p : Y) : stratumDim G (e (L p)) = stratumDim G (e p) := by
  refine congrArg sInf (ext fun k => ?_)
  rw [mem_ofPred_eq, mem_ofPred_eq, isLocallyEuclideanAt_pointsOfType_iff he,
    isLocallyEuclideanAt_pointsOfType_iff he]
  let j : {q : Y | orbitTypeOf G (e q) = orbitTypeOf G (e p)} ≃ₜ
      {q : Y | orbitTypeOf G (e q) = orbitTypeOf G (e (L p))} :=
    L.subtype fun q => by simp only [mem_ofPred_eq, hL]
  exact ⟨fun h => .of_map j.isOpenEmbedding h, fun h => h.map j.isOpenEmbedding⟩

end Dimension

/-! ### Charts adapted to the strata -/

section StrataChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

/-- **Charts adapted to the strata at `z`**: an open embedding `e : ℝⁿ → M` with `e(0) = z` and a
linear subspace `F` whose codimension is that of the stratum through `z`, such that the orbit type
and the stratum dimension are constant along `t p + a` for `t ≠ 0` and `a ∈ F`, and the points off
`F` have strata of smaller codimension. -/
structure IsStrataChart (G : Type*) {M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
    (n : ℕ) (z : M) (e : EuclideanSpace ℝ (Fin n) → M)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  apply_zero : e 0 = z
  finrank_add : finrank ℝ F + stratumCodim G n z = n
  orbitType_eq : ∀ (p : EuclideanSpace ℝ (Fin n)) (t : ℝ), t ≠ 0 → ∀ a ∈ F,
    orbitTypeOf G (e (t • p + a)) = orbitTypeOf G (e p)
  codim_lt : ∀ p ∉ F, stratumCodim G n (e p) < stratumCodim G n z

namespace IsStrataChart

variable {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M] {n : ℕ} {z : M}
  {e : EuclideanSpace ℝ (Fin n) → M} {F : Submodule ℝ (EuclideanSpace ℝ (Fin n))}

theorem stratumCodim_eq (h : IsStrataChart G n z e F) (p : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : t ≠ 0) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ F) :
    stratumCodim G n (e (t • p + a)) = stratumCodim G n (e p) :=
  congrArg (n - ·) (stratumDim_eq_of_homeomorph h.isOpenEmbedding
    ((Homeomorph.smulOfNeZero t ht).trans (Homeomorph.addRight a))
    (fun q => h.orbitType_eq q t ht a ha) p)

theorem stratumCodim_eq_of_mem (h : IsStrataChart G n z e F) {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ F) : stratumCodim G n (e a) = stratumCodim G n z := by
  have := h.stratumCodim_eq 0 one_ne_zero ha
  rwa [smul_zero, zero_add, h.apply_zero] at this

theorem orbitType_eq_of_mem (h : IsStrataChart G n z e F) {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ F) : orbitTypeOf G (e a) = orbitTypeOf G z := by
  have := h.orbitType_eq 0 1 one_ne_zero a ha
  rwa [smul_zero, zero_add, h.apply_zero] at this

theorem mem_iff (h : IsStrataChart G n z e F) (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ F ↔ stratumCodim G n (e p) = stratumCodim G n z :=
  ⟨h.stratumCodim_eq_of_mem, fun hp => by_contra fun h' => (h.codim_lt p h').ne hp⟩

/-- **Charts adapted to the strata can be shrunk.** -/
theorem exists_subset (h : IsStrataChart G n z e F) {N : Set M} (hN : N ∈ 𝓝 z) :
    ∃ e', IsStrataChart G n z e' F ∧ range e' ⊆ N := by
  have h0 : e ⁻¹' N ∈ 𝓝 0 :=
    h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds (h.apply_zero.symm ▸ hN)
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 h0
  let B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
    (r * (√(1 + ‖x‖ ^ 2))⁻¹) • x
  have hBpos : ∀ x : EuclideanSpace ℝ (Fin n), r * (√(1 + ‖x‖ ^ 2))⁻¹ ≠ 0 := fun x =>
    (mul_pos hr (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))).ne'
  have hBe : B = (Homeomorph.smulOfNeZero r hr.ne') ∘ Subtype.val ∘
      (Homeomorph.unitBall : EuclideanSpace ℝ (Fin n) ≃ₜ _) := by
    funext x
    change _ = r • ((√(1 + ‖x‖ ^ 2))⁻¹ • x)
    rw [smul_smul]
  have hB : IsOpenEmbedding B := by
    rw [hBe]
    exact (Homeomorph.isOpenEmbedding _).comp
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp (Homeomorph.isOpenEmbedding _))
  have hBr : ∀ x, B x ∈ Metric.ball 0 r := fun x => by
    rw [hBe, Function.comp_apply, Function.comp_apply]
    have := (Homeomorph.unitBall x).2
    rw [mem_ball_zero_iff] at this ⊢
    rw [Homeomorph.smulOfNeZero_apply, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr this
  have hT : ∀ x, orbitTypeOf G (e (B x)) = orbitTypeOf G (e x) := fun x => by
    simpa using h.orbitType_eq x _ (hBpos x) 0 F.zero_mem
  have hD : ∀ x, stratumCodim G n (e (B x)) = stratumCodim G n (e x) := fun x => by
    simpa using h.stratumCodim_eq x (hBpos x) F.zero_mem
  refine ⟨e ∘ B, ⟨h.isOpenEmbedding.comp hB, ?_, h.finrank_add, fun p t ht a ha => ?_,
    fun p hp => ?_⟩, ?_⟩
  · rw [Function.comp_apply, show B 0 = 0 from smul_zero _, h.apply_zero]
  · rw [Function.comp_apply, Function.comp_apply, hT, hT, h.orbitType_eq p t ht a ha]
  · rw [Function.comp_apply, hD]
    exact h.codim_lt p hp
  · rintro _ ⟨x, rfl⟩
    exact hrN (hBr x)

end IsStrataChart

include I

omit [SecondCountableTopology M] [CompactSpace G] [T2Space M] [ContinuousSMul G M]
  [TopologicalSpace G] I in
theorem stratumDim_smul [ContinuousConstSMul G M] (g : G) (y : M) :
    stratumDim G (g • y) = stratumDim G y :=
  stratumDim_eq_of_homeomorph (e := id) IsOpenEmbedding.id (Homeomorph.smul g)
    (fun q => orbitTypeOf_smul (G := G) g q) y

/-- **The dimensions at a point**: with `c = dim G/G_y` and `b` the dimension of the component of
`M*_(G_y)` through `G(y)`, the stratum through `y` has dimension `c + b ≤ n`. -/
theorem exists_stratumDim_eq_add (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) (y : M) :
    ∃ c b : ℕ, coveringDim (G ⧸ stabilizer G y) = c ∧
      coveringDim (connectedComponentIn (quotientPointsOfType G (stabilizer G y))
        (Quotient.mk (orbitRel G M) y)) = b ∧ stratumDim G y = c + b ∧ c + b ≤ n := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  obtain ⟨S, hS, m, ρ, ψ, hρ, hψ⟩ := hM y
  obtain ⟨c, hcd, hc⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := y) (continuous_id.smul continuous_const))
  have hmc := add_eq_of_isSlice I hMn hS ψ hc
  have hloc := isLocallyEuclideanAt_pointsOfType_of_slice hM hS hψ hc
  have hf : finrank ℝ (orthogonalFixed ρ) ≤ m := by
    simpa using Submodule.finrank_le (orthogonalFixed ρ)
  exact ⟨c, _, hcd, coveringDim_connectedComponentIn_quotientPointsOfType hG hM hloc.2,
    stratumDim_eq hloc.1, by omega⟩

omit [SecondCountableTopology M] in
/-- **The codimension of a stratum in a linear slice**: it is the codimension of the fixed subspace
of `G_y` in a linear slice at `y`. -/
theorem finrank_orthogonalFixed_add_stratumCodim (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) {y : M} {S : Set M} (hS : IsSlice G y S) {m : ℕ}
    {ρ : stabilizer G y →* Matrix.orthogonalGroup (Fin m) ℝ} {ψ : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (hψ : ∀ (h : stabilizer G y) (v : EuclideanSpace ℝ (Fin m)),
      ((ψ.symm (orthogonalOp ρ h v) : S) : M) = (h : G) • (ψ.symm v : M)) :
    finrank ℝ (orthogonalFixed ρ) + stratumCodim G n y = m := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := y) (continuous_id.smul continuous_const))
  have hmc := add_eq_of_isSlice I hMn hS ψ hc
  have hloc := stratumDim_eq (isLocallyEuclideanAt_pointsOfType_of_slice hM hS hψ hc).1
  have hf : finrank ℝ (orthogonalFixed ρ) ≤ m := by
    simpa using Submodule.finrank_le (orthogonalFixed ρ)
  rw [stratumCodim, hloc]
  omega

/-- **Every point has a chart adapted to the strata**, for a compact Lie group acting locally
smoothly on a Hausdorff, second countable space that is locally Euclidean of dimension `n`: a local
cross section of `G → G/G_z` times a linear slice. -/
theorem exists_strataChart (hM : IsLocallySmooth G M) {n : ℕ} (hMn : Cech.IsLocallyEuclidean n M)
    (z : M) : ∃ e F, IsStrataChart G n z e F := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  have hcl : ∀ y : M, IsClosed (stabilizer G y : Set G) := fun y =>
    TauCeti.isClosed_stabilizer (x := y) (continuous_id.smul continuous_const)
  obtain ⟨S, hS, m, ρ, ψ, hρ, hψ⟩ := hM z
  obtain ⟨c, hcd, hc⟩ := exists_coveringDim_quotient_eq hG (hcl z)
  have hmc := add_eq_of_isSlice I hMn hS ψ hc
  have hloc := stratumDim_eq (isLocallyEuclideanAt_pointsOfType_of_slice hM hS hψ hc).1
  obtain ⟨τ, hτ0, hτ⟩ := hS.exists_tubeChart I hc
  set F₀ := orthogonalFixed ρ
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      finrank ℝ (EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin m)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  let Λ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearEquiv.ofFinrankEq hfr
  set v₀ := ψ ⟨z, hS.mem⟩
  have hv₀ : v₀ ∈ F₀ := (mem_pointsOfType_iff_mem_orthogonalFixed hS hψ ⟨z, hS.mem⟩).1
    (mem_pointsOfType_stabilizer z)
  let e : EuclideanSpace ℝ (Fin n) → M := fun p => τ (Λ p).1 • (ψ.symm ((Λ p).2 + v₀) : M)
  have he : IsOpenEmbedding e :=
    hτ.comp (((Homeomorph.refl (EuclideanSpace ℝ (Fin c))).isOpenEmbedding.prodMap
      ((Homeomorph.addRight v₀).trans ψ.symm).isOpenEmbedding).comp Λ.toHomeomorph.isOpenEmbedding)
  let F : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin c))).prod F₀).comap Λ.toLinearEquiv.toLinearMap
  have hF : ∀ p, p ∈ F ↔ (Λ p).2 ∈ F₀ := fun p => by simp [F]
  have hFd : finrank ℝ F = c + finrank ℝ F₀ := by
    refine ((Λ.toLinearEquiv.ofSubmodule' _).trans (Submodule.prodEquiv ⊤ F₀)).finrank_eq.trans ?_
    rw [Module.finrank_prod, finrank_top, finrank_euclideanSpace_fin]
  have hf : finrank ℝ F₀ ≤ m := by
    simpa using Submodule.finrank_le F₀
  -- orbit types along the slice
  have hT : ∀ (v a : EuclideanSpace ℝ (Fin m)) (t : ℝ), t ≠ 0 → a ∈ F₀ →
      stabilizer G (ψ.symm (t • v + a) : M) = stabilizer G (ψ.symm v : M) := by
    intro v a t ht ha
    have hle : ∀ w, stabilizer G (ψ.symm w : M) ≤ stabilizer G z := fun w g hg =>
      hS.mem_stabilizer (ψ.symm w).2 (by rw [mem_stabilizer_iff.1 hg]; exact (ψ.symm w).2)
    have h1 : ∀ (w : EuclideanSpace ℝ (Fin m)) (g : stabilizer G z),
        (g : G) ∈ stabilizer G (ψ.symm w : M) ↔ orthogonalOp ρ g w = w := fun w g => by
      have := orthogonalOp_apply_eq_iff hψ g (ψ.symm w)
      rw [ψ.apply_symm_apply] at this
      exact this.symm
    have h2 : ∀ g : stabilizer G z, orthogonalOp ρ g (t • v + a) = t • v + a ↔
        orthogonalOp ρ g v = v := fun g => by
      rw [map_add, map_smul, mem_orthogonalFixed.1 ha g, add_left_inj]
      exact (smul_right_injective _ ht).eq_iff
    ext g
    constructor
    · intro hg
      exact (h1 v ⟨g, hle _ hg⟩).2 ((h2 _).1 ((h1 _ ⟨g, hle _ hg⟩).1 hg))
    · intro hg
      exact (h1 _ ⟨g, hle _ hg⟩).2 ((h2 _).2 ((h1 v ⟨g, hle _ hg⟩).1 hg))
  have hcod : stratumCodim G n z = n - (c + finrank ℝ F₀) := by rw [stratumCodim, hloc]
  refine ⟨e, F, he, ?_, ?_, fun p t ht a ha => ?_, fun p hp => ?_⟩
  · simp only [e, map_zero, Prod.fst_zero, Prod.snd_zero, zero_add]
    rw [ψ.symm_apply_apply]
    exact hτ0
  · omega
  · simp only [e]
    rw [orbitTypeOf_smul, orbitTypeOf_smul]
    refine congrArg OrbitType.mk ?_
    have h1 : (Λ (t • p + a)).2 + v₀ = t • (Λ p).2 + ((Λ a).2 + v₀) := by
      rw [map_add, map_smul, Prod.snd_add, Prod.smul_snd, add_assoc]
    rw [h1, hT _ _ t ht (F₀.add_mem ((hF a).1 ha) hv₀)]
    have h2 := hT (Λ p).2 v₀ 1 one_ne_zero hv₀
    rw [one_smul] at h2
    exact h2.symm
  · set v := (Λ p).2 + v₀ with hv
    have hvF : ψ (ψ.symm v) ∉ F₀ := by
      rw [ψ.apply_symm_apply, hv]
      exact fun h => hp ((hF p).2 (by simpa using F₀.sub_mem h hv₀))
    obtain ⟨A, hA, hsA, hAK, h1, -⟩ := hS.exists_cone_le_coveringDim hG hψ (ψ.symm v) hvF
    obtain ⟨c', b', hc', hb', hd', hn'⟩ := exists_stratumDim_eq_add I hM hMn (ψ.symm v : M)
    have h2 : finrank ℝ F₀ + 1 ≤ b' := by
      have := h1 _ (hA.subset_connectedComponentIn hsA hAK)
      rw [hb'] at this
      exact_mod_cast this
    have hle : stabilizer G (ψ.symm v : M) ≤ stabilizer G z := fun g hg =>
      hS.mem_stabilizer (ψ.symm v).2 (by rw [mem_stabilizer_iff.1 hg]; exact (ψ.symm v).2)
    have h3 : c ≤ c' := by
      have := coveringDim_quotient_le_of_le hG (hcl _) (hcl _) hle
      rw [hcd, hc'] at this
      exact_mod_cast this
    have h4 : stratumDim G (e p) = c' + b' := (stratumDim_smul _ _).trans hd'
    rw [hcod, stratumCodim, h4]
    omega

end StrataChart

end TopComb
