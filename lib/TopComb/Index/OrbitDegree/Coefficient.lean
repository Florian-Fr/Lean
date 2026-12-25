module

public import TopComb.Index.OrbitDegree.Stabilization
public import TopComb.Index.OrbitDegree.TubeExtension
public import TopComb.Index.EquivHopf.Additivity
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The contribution of a point of an orbit

Let `e : T → M` be a linear chart at `a` for a group `K`, let `D` be a normal model at `a`,
and let `x = g a` be a point of the orbit which is fixed by `H`. Near `x` the fixed set `M^H` is
`g e(T^L)`, with `L = K ∩ g⁻¹ H g`. For a map `f` of `T^K × ℝ` to itself with a compact set of zeros
consider the equivariant map which is given by `A f(u, s) + c(v)` at the point `u + v` of the tube,
where `u ∈ T^K` and `v` is orthogonal to `T^K`. Its local degree at the origin on `M^H × (0, 1)`,
counted near `x`, is the product of the local degree of `f`, which does not depend on `H` and `x`,
and of an integer `FixedRow.coeff` which does not depend on `f`. This is the coefficient of the
point `x` in Theorem 3.1 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps* (p. 48).

* `TopComb.OrbitDegree.localDegree_eq_of_pos_smul`: local degrees of maps with proportional values;
* `TopComb.OrbitDegree.FixedRow.coeff`: the coefficient;
* `TopComb.OrbitDegree.FixedRow.localDegree_comap_eq_coeff_mul`: the product formula.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TauCeti.HomologicalOrientation
open scoped unitInterval

namespace TopComb.OrbitDegree

open EquivHopf

/-! ### Two general facts -/

/-- Two maps to a vector space, one of which is a positive multiple of the other on an open set
which contains the zeros of both, have the same local degree at the origin. -/
theorem localDegree_eq_of_pos_smul {X W E F : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F W] {n : ℕ}
    (o : HomologicalOrientation X E n) (o' : HomologicalOrientation W F n) (hE : finrank ℝ E = n)
    (hF : finrank ℝ F = n) (f g : C(X, W)) {O : Set X} (hO : IsOpen O) (hf : f ⁻¹' {0} ⊆ O)
    (hg : g ⁻¹' {0} ⊆ O) (hc : IsCompact (g ⁻¹' {0}))
    (h : ∀ x ∈ O, ∃ l : ℝ, 0 < l ∧ f x = l • g x) :
    o.localDegree o' hE f 0 = o.localDegree o' hE g 0 := by
  let U : TopologicalSpace.Opens X := ⟨O, hO⟩
  let j : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := hO.isOpenEmbedding_subtypeVal
  have hr : range j = O := Subtype.range_coe
  rw [← o.localDegree_comap_comp o' hE hF hj f (hf.trans hr.ge),
    ← o.localDegree_comap_comp o' hE hF hj g (hg.trans hr.ge)]
  let H : (f.comp j).Homotopy (g.comp j) :=
    { toFun := fun p => (1 - (p.1 : ℝ)) • f (j p.2) + (p.1 : ℝ) • g (j p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp }
  refine (o.comap hj).localDegree_eq_of_homotopy_of_isCompact o' hE hF H ?_
  have hc' : IsCompact (j ⁻¹' (g ⁻¹' {0})) :=
    (hj.isInducing.isCompact_preimage_iff (hg.trans hr.ge)).mpr hc
  refine (isCompact_univ.prod hc').of_isClosed_subset (isClosed_singleton.preimage H.continuous) ?_
  rintro ⟨t, x⟩ hx
  obtain ⟨l, hl, he⟩ := h x x.2
  have h₁ : ((1 - (t : ℝ)) * l + t) • g x = 0 := by
    rw [add_smul, mul_smul, ← he]
    exact hx
  refine ⟨mem_univ _, (smul_eq_zero.mp h₁).resolve_left ?_⟩
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · rw [← h0]
    simpa using hl.ne'
  · have := mul_nonneg (sub_nonneg.mpr t.2.2) hl.le
    exact (by linarith : 0 < (1 - (t : ℝ)) * l + t).ne'

/-- The dimension of a normed space with an open embedding into a manifold. -/
theorem finrank_eq_of_isOpenEmbedding {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {j : F → X} (hj : IsOpenEmbedding j) :
    finrank ℝ F = finrank ℝ E := by
  let c := chartAt E (j 0)
  let U : Set F := j ⁻¹' c.source
  have hU : IsOpen U := c.open_source.preimage hj.continuous
  have : Nonempty U := ⟨⟨0, mem_chart_source E (j 0)⟩⟩
  have h₁ : IsOpenEmbedding (fun x : U => (⟨j x, x.2⟩ : c.source)) := by
    refine .of_comp _ c.open_source.isOpenEmbedding_subtypeVal ?_
    exact hj.comp hU.isOpenEmbedding_subtypeVal
  exact hU.isOpenEmbedding_subtypeVal.finrank_eq (c.isOpenEmbedding_restrict.comp h₁)

/-- A parametrization of the open interval `(0, 1)` by the real line. -/
def ioo.param : ℝ ≃ₜ ioo :=
  ((Real.sigmoid_strictMono.isEmbedding_of_ordConnected (by
    rw [Real.range_sigmoid]; exact ordConnected_Ioo)).toHomeomorph).trans
      (Homeomorph.setCongr Real.range_sigmoid)

/-! ### The tube on the fixed sets -/

section Row

variable {G : Type*} [Group G] {M T V : Type} [TopologicalSpace M] [T2Space M] [MulAction G M]
  [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {τ : LinearTube M T K a} {H : Subgroup G} {g : G}

omit [TopologicalSpace M] [T2Space M] [ContinuousConstSMul G M] [FiniteDimensional ℝ V] in
/-- A translate `g v` is fixed by `H` if `v` is fixed by the groups `g⁻¹ h g`. -/
theorem rep_mem_fixedVec {v : V} (hv : ∀ h ∈ H, ρ (g⁻¹ * h * g) v = v) :
    ρ g v ∈ fixedVec ρ H := fun h hh => by
  conv_rhs => rw [← hv h hh]
  rw [← rep_mul_apply, ← rep_mul_apply]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The translate of the tube by `g`, on the `H`-fixed points of the open cylinder. -/
def LinearTube.cyl (τ : LinearTube M T K a) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) :
    C(τ.fixAt H g × ℝ, fixedSubMulAction H M × ioo) where
  toFun p := (⟨g • τ.e p.1, (τ.smul_e_mem_iff hg p.1).mpr p.1.2⟩, ioo.param p.2)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    exact (continuous_const_smul g).comp (by fun_prop)

omit [T2Space M] [FiniteDimensional ℝ T] in
theorem LinearTube.isOpenEmbedding_fixAt (τ : LinearTube M T K a)
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) :
    IsOpenEmbedding (fun t : τ.fixAt H g =>
      (⟨g • τ.e t, (τ.smul_e_mem_iff hg t).mpr t.2⟩ : fixedSubMulAction H M)) := by
  have he : IsOpenEmbedding fun t => g • τ.e t :=
    (Homeomorph.smul g).isOpenEmbedding.comp τ.isOpenEmbedding
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp (he.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
  convert he.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ fixedSubMulAction H M)))
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, ht⟩
    exact ⟨⟨t, (τ.smul_e_mem_iff hg t).mp (by rw [show g • τ.e t = x from ht]; exact x.2)⟩,
      Subtype.ext ht⟩

theorem LinearTube.isOpenEmbedding_cyl (τ : LinearTube M T K a)
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) : IsOpenEmbedding (τ.cyl hg) :=
  (τ.isOpenEmbedding_fixAt hg).prodMap ioo.param.isOpenEmbedding

omit [T2Space M] [ContinuousConstSMul G M] [FiniteDimensional ℝ T] [FiniteDimensional ℝ V] in
theorem NormalModel.c_apply_fixAt (D : NormalModel τ ρ) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K)
    (t : τ.fixAt H g) {h : G} (hh : h ∈ H) : ρ (g⁻¹ * h * g) (D.c t) = D.c t := by
  have hk := hg h hh
  have h₁ := D.c_smul ⟨_, hk⟩ t
  rw [t.2 ⟨_, hk⟩ (by
    change g * (g⁻¹ * h * g) * g⁻¹ ∈ H
    simpa [mul_assoc] using hh)] at h₁
  exact h₁.symm

/-- The map `u + v ↦ g (A f(u, s) + c(v))` on the `H`-fixed directions at `g a`. -/
def NormalModel.std (D : NormalModel τ ρ) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K)
    (f : C(τ.fix × ℝ, τ.fix × ℝ)) : C(τ.fixAt H g × ℝ, fixedVec ρ H) where
  toFun p := ⟨ρ g (D.A (f (τ.proj p.1, p.2)) + D.c p.1), rep_mem_fixedVec fun h hh => by
    have hk := hg h hh
    rw [map_add, (D.A (f (τ.proj p.1, p.2))).2 _ hk, D.c_apply_fixAt hg p.1 hh]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((ρ g).continuous.comp ?_) _
    fun_prop

namespace FixedRow

variable (r : FixedRow ρ M H)

omit [FiniteDimensional ℝ V] in
theorem finrank_fixAt (τ : LinearTube M T K a) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) :
    finrank ℝ (τ.fixAt H g) = r.m + 1 :=
  (finrank_eq_of_isOpenEmbedding (E := r.E) (τ.isOpenEmbedding_fixAt hg)).trans r.finrank_eq

omit [FiniteDimensional ℝ V] in
theorem finrank_fixAt_prod (τ : LinearTube M T K a) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) :
    finrank ℝ (τ.fixAt H g × ℝ) = r.m + 1 + 1 := by
  rw [Module.finrank_prod, r.finrank_fixAt τ hg, finrank_self]

/-- The product of the `H`-fixed directions at `g a` with the real line as a manifold with the same
model as the cylinder over the fixed set. -/
@[implicit_reducible]
def chart (τ : LinearTube M T K a) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) :
    ChartedSpace (r.E × ℝ) (τ.fixAt H g × ℝ) :=
  (ContinuousLinearEquiv.ofFinrankEq ((r.finrank_fixAt_prod τ hg).trans
    r.finrank_prod.symm)).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl

variable [CompactSpace M]

/-- **The coefficient of a point of an orbit**: the local degree at the origin of the map
`u + v ↦ g (A(u, s) + c(v))` on the `H`-fixed directions at the point `g a`, with the orientations
given by those of `M^H` and of the unit sphere of `V^H`. -/
def coeff (D : NormalModel τ ρ) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) : ℤ :=
  letI := r.chart τ hg
  r.sign * (r.oP.comap (τ.isOpenEmbedding_cyl hg)).localDegree r.oV r.finrank_prod
    (D.std hg (ContinuousMap.id _)) 0

/-- **The contribution of a point of an orbit.** Let `f` be a map of `T^K × ℝ` to itself with a
compact set of zeros, and let `F` be a map on the `H`-fixed directions at `g a` which is near its
zeros a positive multiple of `u + v ↦ g (A f(u, s) + c(v))`. Its local degree at the origin is, up
to the sign of the row, the product of the coefficient of `g a` and of the local degree of `f`. -/
theorem localDegree_comap_eq_coeff_mul (D : NormalModel τ ρ) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K)
    {p : ℕ} (s : HomologicalOrientation (τ.fix × ℝ) (τ.fix × ℝ) p)
    (hp : finrank ℝ (τ.fix × ℝ) = p)
    (f : C(τ.fix × ℝ, τ.fix × ℝ)) (hf : IsCompact (f ⁻¹' {0}))
    (F : C(τ.fixAt H g × ℝ, fixedVec ρ H))
    {O : Set (τ.fixAt H g × ℝ)} (hO : IsOpen O) (hFO : F ⁻¹' {0} ⊆ O)
    (hfO : D.std hg f ⁻¹' {0} ⊆ O)
    (h : ∀ x ∈ O, ∃ l : ℝ, 0 < l ∧ F x = l • D.std hg f x) :
    letI := r.chart τ hg
    r.sign * (r.oP.comap (τ.isOpenEmbedding_cyl hg)).localDegree r.oV r.finrank_prod F 0 =
      r.coeff D hg * s.localDegree s hp f 0 := by
  let _ := r.chart τ hg
  -- the normal directions of `T^K` and of `V^K`
  let E' : Submodule ℝ T := τ.fixᗮ ⊓ τ.fixAt H g
  let W' : Submodule ℝ V := (fixedVec ρ (K))ᗮ ⊓
    (fixedVec ρ H).comap (ρ g).toLinearEquiv.toLinearMap
  have hfix (u : τ.fix) : (u : T) ∈ τ.fixAt H g := fun k _ => u.2 k (Subgroup.mem_top k)
  have hprojE (u : τ.fix) (v : E') : τ.proj ((u : T) + v) = u := by
    have hv : τ.proj v = 0 :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := τ.fix)).mpr v.2.1
    rw [map_add, τ.proj_coe, hv, add_zero]
  have hVK {w : V} (hw : w ∈ fixedVec ρ (K)) : ρ g w ∈ fixedVec ρ H :=
    rep_mem_fixedVec fun h hh => hw _ (hg h hh)
  let J : (τ.fix × ℝ) × E' ≃ₜ τ.fixAt H g × ℝ :=
    { toFun := fun x => (⟨x.1.1 + x.2, add_mem (hfix _) x.2.2.2⟩, x.1.2)
      invFun := fun x => ((τ.proj x.1, x.2), ⟨x.1 - τ.proj x.1,
        τ.fix.sub_starProjection_mem_orthogonal x.1, sub_mem x.1.2 (hfix _)⟩)
      left_inv := fun x => by
        have := hprojE x.1.1 x.2
        refine Prod.ext (Prod.ext this rfl) (Subtype.ext ?_)
        change (x.1.1 : T) + x.2 - τ.proj ((x.1.1 : T) + x.2) = x.2
        rw [this, add_sub_cancel_left]
      right_inv := fun x => Prod.ext (Subtype.ext (add_sub_cancel _ _)) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let q : V →L[ℝ] fixedVec ρ (K) :=
    (fixedVec ρ (K)).orthogonalProjectionOnto
  have hq (w : fixedVec ρ (K)) (v : W') : q ((w : V) + v) = w := by
    have hv : q v = 0 := (Submodule.orthogonalProjectionOnto_eq_zero_iff
      (K := fixedVec ρ (K))).mpr v.2.1
    rw [map_add, hv, add_zero]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
  let L : fixedVec ρ H ≃ₜ (τ.fix × ℝ) × W' :=
    { toFun := fun w => (D.A.symm (q (ρ g⁻¹ w)), ⟨ρ g⁻¹ w - q (ρ g⁻¹ w),
        (fixedVec ρ (K)).sub_starProjection_mem_orthogonal _, by
          change ρ g (ρ g⁻¹ w - q (ρ g⁻¹ w)) ∈ fixedVec ρ H
          rw [map_sub, rep_apply_inv_self]
          exact sub_mem w.2 (hVK (q _).2)⟩)
      invFun := fun x => ⟨ρ g (D.A x.1 + x.2), by
        rw [map_add]
        exact add_mem (hVK (D.A x.1).2) x.2.2.2⟩
      left_inv := fun w => Subtype.ext (by
        change ρ g (D.A (D.A.symm (q (ρ g⁻¹ w))) + (ρ g⁻¹ w - q (ρ g⁻¹ w))) = w
        rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, rep_apply_inv_self])
      right_inv := fun x => by
        have h₁ : ρ g⁻¹ (ρ g (D.A x.1 + x.2)) = D.A x.1 + x.2 := rep_inv_apply_self g _
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change D.A.symm (q (ρ g⁻¹ (ρ g (D.A x.1 + x.2)))) = x.1
          rw [h₁, hq, ContinuousLinearEquiv.symm_apply_apply]
        · change ρ g⁻¹ (ρ g (D.A x.1 + x.2)) - q (ρ g⁻¹ (ρ g (D.A x.1 + x.2))) = x.2
          rw [h₁, hq, add_sub_cancel_left]
      continuous_toFun := by
        have := (ρ g⁻¹).continuous
        fun_prop
      continuous_invFun := by
        have := (ρ g).continuous
        fun_prop }
  let c' : C(E', W') := ⟨fun v => ⟨D.c v, D.c_mem v, rep_mem_fixedVec fun h hh =>
    D.c_apply_fixAt hg ⟨v, v.2.2⟩ hh⟩, by fun_prop⟩
  have hc' (v : E') : c' v = 0 ↔ v = 0 := by
    have h₁ : c' v = 0 ↔ D.c v = 0 := Subtype.ext_iff
    rw [h₁, D.c_eq_zero_iff]
    exact ⟨fun hv => Subtype.ext (Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint _) _ hv
      v.2.1), fun hv => by rw [hv]; exact zero_mem _⟩
  have hstd (f : C(τ.fix × ℝ, τ.fix × ℝ)) :
      ((L : C(fixedVec ρ H, _)).comp (D.std hg f)).comp (J : C(_, _)) = f.prodMap c' := by
    ext1 x
    refine (L.symm_apply_eq.mp (Subtype.ext ?_)).symm
    change ρ g (D.A (f x.1) + D.c x.2) = ρ g (D.A (f (τ.proj ((x.1.1 : T) + x.2), x.1.2)) +
      D.c ((x.1.1 : T) + x.2))
    rw [hprojE, add_comm (x.1.1 : T), D.c_add _ _ x.1.1.2]
  have hL0 : L 0 = 0 := L.symm_apply_eq.mp (Subtype.ext (by
    change ρ g (D.A 0 + 0) = 0
    rw [map_zero, ZeroMemClass.coe_zero, add_zero, map_zero])) |>.symm
  -- the dimensions
  have hn : finrank ℝ ((τ.fix × ℝ) × E') = r.m + 1 + 1 :=
    (J.isOpenEmbedding.finrank_eq IsOpenEmbedding.id).symm.trans (r.finrank_fixAt_prod τ hg)
  have hn' : finrank ℝ ((τ.fix × ℝ) × W') = r.m + 1 + 1 :=
    (L.symm.isOpenEmbedding.finrank_eq IsOpenEmbedding.id).symm.trans r.fact.out
  have hEW : finrank ℝ E' = finrank ℝ W' := by
    rw [Module.finrank_prod] at hn hn'
    omega
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := (τ.fix × ℝ) × E') hn
  obtain ⟨o'⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := (τ.fix × ℝ) × W') hn'
  have hp0 : 0 < p := by
    rw [← hp, Module.finrank_prod, finrank_self]
    exact Nat.succ_pos _
  obtain ⟨κ, hκ⟩ := exists_localDegree_prodMap c' hc' s s o o' hp hp hp0 hEW hn
  obtain ⟨ε, hε, hL⟩ := exists_sign_localDegree o (r.oP.comap (τ.isOpenEmbedding_cyl hg)) r.oV o'
    r.finrank_prod hn r.fact.out hn' (j := (J : C(_, _))) J.isOpenEmbedding L
  have key (f : C(τ.fix × ℝ, τ.fix × ℝ)) (hf : IsCompact (f ⁻¹' {0})) :
      ε * (r.oP.comap (τ.isOpenEmbedding_cyl hg)).localDegree r.oV r.finrank_prod (D.std hg f) 0 =
        κ * s.localDegree s hp f 0 := by
    rw [← hL (D.std hg f) 0 fun x _ => J.surjective x, hstd, hL0, hκ f hf]
  have hid := key (ContinuousMap.id _) (by
    rw [ContinuousMap.coe_id, preimage_id]; exact isCompact_singleton)
  rw [localDegree_id s hp, mul_one] at hid
  have hcomp : IsCompact (D.std hg f ⁻¹' {0}) := by
    have h₁ : D.std hg f ⁻¹' {0} = J '' ((f ⁻¹' {0}) ×ˢ {0}) := by
      ext x
      obtain ⟨y, rfl⟩ := J.surjective x
      rw [J.injective.mem_set_image, mem_preimage, mem_singleton_iff, ← L.injective.eq_iff, hL0]
      have := congrArg (fun φ => φ y) (hstd f)
      change L (D.std hg f (J y)) = f.prodMap c' y at this
      rw [this]
      exact Prod.ext_iff.trans (and_congr Iff.rfl (hc' _))
    rw [h₁]
    exact (hf.prod isCompact_singleton).image J.continuous
  rw [localDegree_eq_of_pos_smul (r.oP.comap (τ.isOpenEmbedding_cyl hg)) r.oV r.finrank_prod
    r.fact.out _ (D.std hg f) hO hFO hfO hcomp h]
  have h₂ := key f hf
  rw [← hid] at h₂
  change _ = r.sign * _ * _
  rcases hε with rfl | rfl
  · rw [one_mul, one_mul] at h₂
    rw [h₂, mul_assoc]
  · simp only [neg_mul, one_mul, neg_inj] at h₂
    rw [h₂, mul_assoc]

/-- **The coefficient of an orbit** in the degree on the `H`-fixed points: the sum of the
coefficients of the points of the orbit which are fixed by `H`. -/
def orbitCoeff [Finite G] (D : NormalModel τ ρ) : ℤ :=
  letI := Fintype.ofFinite {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}
  ∑ q : {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}, r.coeff D q.2

/-- **The contribution of an orbit.** Let `Φ : M × [0, 1] → V` be equivariant, with all zeros in the
translates of the tube, and near the zeros in the tube a positive multiple of
`u + v ↦ A f(u, s) + c(v)`, where `f` has a compact set of zeros. The local degree at the origin of
`Φ` on the `H`-fixed points is, up to the sign of the row, the product of the coefficient of the
orbit and of the local degree of `f`. -/
theorem localDegree_eq_orbitCoeff_mul [Finite G] (hτ : τ.IsTube) (D : NormalModel τ ρ) {p : ℕ}
    (s : HomologicalOrientation (τ.fix × ℝ) (τ.fix × ℝ) p) (hp : finrank ℝ (τ.fix × ℝ) = p)
    (f : C(τ.fix × ℝ, τ.fix × ℝ)) (hf : IsCompact (f ⁻¹' {0}))
    (Φ : C(M × I, V)) (hΦ : ∀ (g : G) x s, Φ (g • x, s) = ρ g (Φ (x, s)))
    (h0 : ∀ x, Φ (x, 0) ≠ 0) (h1 : ∀ x, Φ (x, 1) ≠ 0)
    (hz : ∀ x s, Φ (x, s) = 0 → ∃ (g : G) (t : T), x = g • τ.e t)
    {O : Set (T × ℝ)} (hO : IsOpen O)
    (hΦO : ∀ t s, Φ (τ.e t, ⟨ioo.param s, Ioo_subset_Icc_self (ioo.param s).2⟩) = 0 → (t, s) ∈ O)
    (hfO : ∀ (u : τ.fix) s, f (u, s) = 0 → ((u : T), s) ∈ O)
    (h : ∀ t s, (t, s) ∈ O → ∃ l : ℝ, 0 < l ∧
      Φ (τ.e t, ⟨ioo.param s, Ioo_subset_Icc_self (ioo.param s).2⟩) =
        l • ((D.A (f (τ.proj t, s)) : V) + D.c t))
    (F : C(fixedSubMulAction H M × I, fixedVec ρ H)) (hF : ∀ x s, (F (x, s) : V) = Φ (x, s)) :
    r.sign * r.oP.localDegree r.oV r.finrank_prod (F.comp ⟨cylι _, continuous_cylι _⟩) 0 =
      r.orbitCoeff D * s.localDegree s hp f 0 := by
  classical
  let Q := {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}
  let _ := Fintype.ofFinite Q
  let _ (q : Q) := r.chart τ q.2
  let F' := F.comp ⟨cylι _, continuous_cylι _⟩
  have hK : IsCompact (F' ⁻¹' {0}) := by
    have h₁ : IsCompact (F ⁻¹' {0}) := (isClosed_singleton.preimage F.continuous).isCompact
    refine ((isOpenEmbedding_cylι _).isInducing.isCompact_preimage_iff ?_).mpr h₁
    rintro ⟨x, t⟩ hx
    have hx' : Φ (x, t) = 0 := (hF x t).symm.trans (congrArg Subtype.val hx)
    refine (mem_range_cylι _).mpr ⟨fun h' => h0 x ?_, fun h' => h1 x ?_⟩
    · rwa [show t = 0 from Subtype.ext h'] at hx'
    · rwa [show t = 1 from Subtype.ext h'] at hx'
  have hu (x) (hx : x ∈ F' ⁻¹' {0}) : ∃! q : Q, x ∈ range (τ.cyl q.2) := by
    obtain ⟨y, t⟩ := x
    obtain ⟨g, t₀, hy⟩ := hz y _ ((hF y _).symm.trans (congrArg Subtype.val hx))
    let q : G ⧸ K := g
    have hk : g⁻¹ * q.out ∈ K := QuotientGroup.leftRel_apply.mp
      (Quotient.exact (Quotient.out_eq q).symm)
    let t₁ := τ.rep ⟨_, hk⟩⁻¹ t₀
    have hy' : (y : M) = q.out • τ.e t₁ := by
      rw [τ.apply_smul, hy, Subgroup.coe_inv, smul_smul]
      simp
    have hfix : ∀ h ∈ H, h • q.out • τ.e t₁ = q.out • τ.e t₁ := hy' ▸ y.2
    have hq := hτ.conj_mem hfix
    refine ⟨⟨q, hq⟩, ⟨(⟨t₁, (τ.smul_e_mem_iff hq t₁).mp hfix⟩, ioo.param.symm t),
      Prod.ext (Subtype.ext hy'.symm) (ioo.param.apply_symm_apply t)⟩, ?_⟩
    rintro ⟨q', hq'⟩ ⟨⟨t', s'⟩, h'⟩
    have h₂ : q'.out • τ.e t' = q.out • τ.e t₁ :=
      (congrArg (fun p => (p.1 : M)) h').trans hy'
    refine Subtype.ext ((Quotient.out_eq q').symm.trans (Eq.trans ?_ (Quotient.out_eq q)))
    refine (QuotientGroup.eq.mpr (hτ _ t₁ t' ?_))
    rw [mul_smul, ← h₂, inv_smul_smul]
  rw [localDegree_eq_sum_open r.oP r.finrank_prod (fun q : Q => τ.isOpenEmbedding_cyl q.2) r.oV
    r.fact.out F' hK hu, Finset.mul_sum, orbitCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hval (p : τ.fixAt H q.1.out × ℝ) : ((F'.comp (τ.cyl q.2) p : fixedVec ρ H) : V) =
      ρ q.1.out (Φ (τ.e p.1, ⟨ioo.param p.2, Ioo_subset_Icc_self (ioo.param p.2).2⟩)) :=
    (hF _ _).trans (hΦ _ _ _)
  let O' : Set (τ.fixAt H q.1.out × ℝ) := (fun p => ((p.1 : T), p.2)) ⁻¹' O
  refine r.localDegree_comap_eq_coeff_mul D q.2 s hp f hf (F'.comp (τ.cyl q.2))
    (O := O') (hO.preimage (by fun_prop)) (fun p hp => hΦO _ _ ?_) (fun p hp => ?_)
    fun p hp => ?_
  · have h₁ := (hval p).symm.trans (congrArg Subtype.val hp)
    exact (map_eq_zero_iff _ (ρ q.1.out).injective).mp h₁
  · obtain ⟨t, t'⟩ := p
    have h₁ : (D.A (f (τ.proj t, t')) : V) + D.c t = 0 :=
      (map_eq_zero_iff _ (ρ q.1.out).injective).mp (congrArg Subtype.val hp)
    have h₂ : (D.A (f (τ.proj t, t')) : V) = 0 := by
      refine Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint
        (fixedVec ρ (K))) _ (D.A _).2 ?_
      rw [eq_neg_of_add_eq_zero_left h₁]
      exact neg_mem (D.c_mem _)
    rw [h₂, zero_add, D.c_eq_zero_iff] at h₁
    have h₃ : f (τ.proj t, t') = 0 := by
      rw [ZeroMemClass.coe_eq_zero] at h₂
      exact (map_eq_zero_iff _ D.A.injective).mp h₂
    rw [show τ.proj t = ⟨t, h₁⟩ from τ.proj_coe ⟨t, h₁⟩] at h₃
    exact hfO ⟨t, h₁⟩ t' h₃
  · obtain ⟨l, hl, he⟩ := h _ _ hp
    refine ⟨l, hl, Subtype.ext ?_⟩
    rw [hval, he, map_smul]
    rfl

end FixedRow

end Row

end TopComb.OrbitDegree
