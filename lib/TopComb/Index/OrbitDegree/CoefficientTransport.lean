module

public import TopComb.Index.OrbitDegree.Coefficient

/-!
# The coefficients do not depend on the point

Let `K` be a finite group of transformations of a manifold `M` with linear charts at all points of
`M^K`, and let `M^K` be connected. A normal model at one point of `M^K` can be moved to every other
point: there is a normal model in every linear chart at every point of `M^K` with the same
coefficients for all fixed sets `M^H`, up to one sign which does not depend on `H`. In the notation
of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (p. 46), this is
the statement that the number `α(K, H)` depends on the orbit types only.

If the centre of the chart is moved along `T^K`, the normal model and the coefficients remain the
same. Two charts at one point differ near the centre by an equivariant homeomorphism `h`, and the
composition of the map of the normal directions with `h` is again a normal model.

* `TopComb.OrbitDegree.LinearTube.shift`: the chart with another centre;
* `TopComb.OrbitDegree.exists_normalModel_of_eq_center`: two charts at one point;
* `TopComb.OrbitDegree.exists_normalModel_of_isConnected`: all points of a connected fixed set.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TauCeti.HomologicalOrientation
open scoped unitInterval

namespace TopComb.OrbitDegree

open EquivHopf

/-! ### Orientations and embeddings of a vector space into itself -/

/-- The pull-back of an orientation of a vector space under an open embedding into itself is the
same orientation if the embedding can be deformed to the identity, with a compact set of zeros. -/
theorem comap_eq_self_of_homotopy {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X] {n : ℕ}
    (o : HomologicalOrientation X E n) (hE : finrank ℝ E = n) (k : C(X, X))
    (hk : IsOpenEmbedding k) (F : (ContinuousMap.id X).Homotopy k) (hF : IsCompact (F ⁻¹' {0}))
    {y : X} (hy : k y = 0) : o.comap hk = o := by
  have h₁ : o.localDegree o hE k 0 = 1 := by
    rw [← o.localDegree_eq_of_homotopy_of_isCompact o hE hE F hF, o.localDegree_id hE]
  have h₂ : (o.comap hk).localDegree o hE k 0 = 1 := by
    rw [← hy]
    exact SphereDegree.localDegree_openEmbedding hk o hE y
  rcases eq_or_eq_neg hE o (o.comap hk) with h | h
  · exact h
  · rw [h, localDegree_neg_left _ _ _ hE, h₁] at h₂
    norm_num at h₂

/-- The radial open embedding of a normed space onto the open ball of radius `r`. -/
def shrink (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) : C(E, E) where
  toFun x := (r * (√(1 + ‖x‖ ^ 2))⁻¹) • x
  continuous_toFun := by
    refine Continuous.smul (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x => ?_))
      continuous_id
    positivity

section Shrink

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ}

theorem shrink_apply (x : E) : shrink E r x = (r * (√(1 + ‖x‖ ^ 2))⁻¹) • x := rfl

omit [InnerProductSpace ℝ E] in
theorem shrink_factor_pos (hr : 0 < r) (x : E) : 0 < r * (√(1 + ‖x‖ ^ 2))⁻¹ := by positivity

theorem shrink_zero : shrink E r 0 = 0 := smul_zero _

theorem isOpenEmbedding_shrink (hr : 0 < r) : IsOpenEmbedding (shrink E r) := by
  have h : (shrink E r : E → E) = (Homeomorph.smulOfNeZero r hr.ne') ∘
      (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph E E) := by
    funext x
    change _ = r • OpenPartialHomeomorph.univUnitBall x
    rw [OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
    rfl
  rw [h]
  exact (Homeomorph.isOpenEmbedding _).comp
    (OpenPartialHomeomorph.isOpenEmbedding _ rfl)

theorem norm_shrink_lt (hr : 0 < r) (x : E) : ‖shrink E r x‖ < r := by
  have h : ‖x‖ < √(1 + ‖x‖ ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  rw [shrink_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (shrink_factor_pos hr x), mul_assoc]
  refine mul_lt_of_lt_one_right hr ?_
  rw [inv_mul_lt_one₀ (by positivity)]
  exact h

end Shrink

section Transport

variable {G : Type*} [Group G] {M T T' V : Type} [TopologicalSpace M] [T2Space M] [MulAction G M]
  [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup T'] [InnerProductSpace ℝ T'] [FiniteDimensional ℝ T']
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {τ : LinearTube M T K a}

/-! ### Another centre -/

omit [T2Space M] [ContinuousConstSMul G M] [FiniteDimensional ℝ T] in
/-- A linear chart with the centre moved to a point of `T^K`. -/
def LinearTube.shift (τ : LinearTube M T K a) (w : τ.fix) : LinearTube M T K (τ.e w) where
  rep := τ.rep
  e := ⟨fun t => τ.e (w + t), by fun_prop⟩
  isOpenEmbedding := τ.isOpenEmbedding.comp (Homeomorph.addLeft (w : T)).isOpenEmbedding
  apply_zero := congrArg τ.e (add_zero _)
  apply_smul k t := by
    change τ.e (w + τ.rep k t) = (k : G) • τ.e (w + t)
    rw [← τ.apply_smul, (τ.rep k).map_add, LinearTube.mem_fix.mp w.2]

/-- The same normal model for the chart with another centre. -/
def NormalModel.shift (D : NormalModel τ ρ) (w : τ.fix) : NormalModel (τ.shift w) ρ where
  A := D.A
  c := D.c
  c_smul := D.c_smul
  c_mem := D.c_mem
  c_add := D.c_add
  mem_of_c_eq_zero := D.mem_of_c_eq_zero

/-- The normal model of a chart from that of the chart with another centre. -/
def NormalModel.unshift {w : τ.fix} (D : NormalModel (τ.shift w) ρ) : NormalModel τ ρ where
  A := D.A
  c := D.c
  c_smul := D.c_smul
  c_mem := D.c_mem
  c_add := D.c_add
  mem_of_c_eq_zero := D.mem_of_c_eq_zero

variable [CompactSpace M]

/-- The coefficients do not change if the centre is moved. -/
theorem FixedRow.coeff_shift {H : Subgroup G} {g : G} (r : FixedRow ρ M H) (D : NormalModel τ ρ)
    (w : τ.fix) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) : r.coeff (D.shift w) hg = r.coeff D hg := by
  let _ := r.chart τ hg
  let _ : ChartedSpace (r.E × ℝ) ((τ.shift w).fixAt H g × ℝ) := r.chart τ hg
  let X := τ.fixAt H g × ℝ
  have hw : (w : T) ∈ τ.fixAt H g := fun k _ => w.2 k (Subgroup.mem_top k)
  let w' : X := (⟨w, hw⟩, 0)
  let k : C(X, X) := ⟨fun x => w' + x, by fun_prop⟩
  have hk : IsOpenEmbedding k := (Homeomorph.addLeft w').isOpenEmbedding
  let F : (ContinuousMap.id X).Homotopy k :=
    { toFun := fun p => (p.1 : ℝ) • w' + p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp [k] }
  have hF : IsCompact (F ⁻¹' {0}) := by
    have : F ⁻¹' {0} = range fun t : I => (t, -((t : ℝ) • w')) := by
      ext ⟨t, x⟩
      constructor
      · intro h
        exact ⟨t, Prod.ext rfl (neg_eq_of_add_eq_zero_right h)⟩
      · rintro ⟨t', h⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
        exact add_neg_cancel _
    rw [this]
    exact isCompact_range (by fun_prop)
  let o : HomologicalOrientation X (r.E × ℝ) _ := r.oP.comap (τ.isOpenEmbedding_cyl hg)
  have h₁ := comap_eq_self_of_homotopy o r.finrank_prod k hk F hF (y := -w') (add_neg_cancel _)
  have h₂ : r.oP.comap ((τ.shift w).isOpenEmbedding_cyl hg) = o :=
    Eq.trans (r.oP.comap_comap_of_comp_eq (τ.isOpenEmbedding_cyl hg) hk
      ((τ.shift w).isOpenEmbedding_cyl hg) (funext fun x => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · rfl
        · change ioo.param (0 + x.2) = ioo.param x.2
          rw [zero_add])).symm h₁
  change r.sign * (r.oP.comap ((τ.shift w).isOpenEmbedding_cyl hg)).localDegree r.oV r.finrank_prod
    (D.std hg (ContinuousMap.id _)) 0 = _
  rw [h₂]
  rfl

/-! ### Two charts at one point -/

omit [T2Space M] [ContinuousConstSMul G M] [CompactSpace M] [FiniteDimensional ℝ T] in
/-- The restriction of a linear chart to the fixed directions is an open embedding into the fixed
set. -/
theorem LinearTube.isOpenEmbedding_fix (τ : LinearTube M T K a) :
    IsOpenEmbedding (fun u : τ.fix => (⟨τ.e u, fun k hk => by
      rw [← τ.apply_smul ⟨k, hk⟩, LinearTube.mem_fix.mp u.2]⟩ : fixedSubMulAction K M)) := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp
    (τ.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
  convert τ.isOpenEmbedding.isOpen_range.preimage
    (continuous_subtype_val (p := (· ∈ fixedSubMulAction K M)))
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨t, ht⟩
    refine ⟨⟨t, LinearTube.mem_fix.mpr fun k => τ.isOpenEmbedding.injective ?_⟩, Subtype.ext ht⟩
    rw [τ.apply_smul, ht]
    exact x.2 k k.2

omit [T2Space M] [ContinuousConstSMul G M] [CompactSpace M] [FiniteDimensional ℝ T]
  [FiniteDimensional ℝ V] in
theorem NormalModel.apply_eq_zero (D : NormalModel τ ρ) {x : τ.fix × ℝ} {t : T} {g : G}
    (h : ρ g (D.A x + D.c t) = 0) : x = 0 ∧ t ∈ τ.fix := by
  have h₁ : (D.A x : V) + D.c t = 0 := (map_eq_zero_iff _ (ρ g).injective).mp h
  have h₂ : (D.A x : V) = 0 := by
    refine Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint (fixedVec ρ K)) _ (D.A _).2 ?_
    rw [eq_neg_of_add_eq_zero_left h₁]
    exact neg_mem (D.c_mem _)
  rw [h₂, zero_add] at h₁
  rw [ZeroMemClass.coe_eq_zero] at h₂
  exact ⟨(map_eq_zero_iff _ D.A.injective).mp h₂, D.mem_of_c_eq_zero t h₁⟩

/-- **Two charts at one point.** A normal model in one linear chart for `K` at a point gives a
normal model in every other linear chart for `K` at this point, with the same coefficients up to
one sign. -/
theorem exists_normalModel_of_eq_center (τ : LinearTube M T K a) {τ' : LinearTube M T' K a}
    (D' : NormalModel τ' ρ) :
    ∃ (D : NormalModel τ ρ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∀ (H : Subgroup G) (g : G)
      (r : FixedRow ρ M H) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K),
      r.coeff D hg = ε * r.coeff D' hg := by
  classical
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp
    ((τ'.isOpenEmbedding.isOpen_range.preimage τ.e.continuous).mem_nhds
      (x := (0 : T)) ⟨0, by rw [τ.apply_zero, τ'.apply_zero]⟩)
  -- the change of the coordinates
  let e' := τ'.isOpenEmbedding.isEmbedding.toHomeomorph
  let h : C(T, T') := ⟨fun t => e'.symm ⟨τ.e (shrink T δ t),
    hδU (mem_ball_zero_iff.mpr (norm_shrink_lt hδ t))⟩, by fun_prop⟩
  have hh (t) : τ'.e (h t) = τ.e (shrink T δ t) :=
    congrArg Subtype.val (e'.apply_symm_apply ⟨τ.e (shrink T δ t), _⟩)
  have hinj : Function.Injective h := fun t t' ht =>
    (isOpenEmbedding_shrink hδ).injective (τ.isOpenEmbedding.injective (by rw [← hh, ← hh, ht]))
  have hk (k : K) (t : T) : h (τ.rep k t) = τ'.rep k (h t) := by
    apply τ'.isOpenEmbedding.injective
    rw [τ'.apply_smul, hh, hh, ← τ.apply_smul, shrink_apply, shrink_apply,
      LinearIsometryEquiv.norm_map, (τ.rep k).map_smul]
  have h0 : h 0 = 0 := τ'.isOpenEmbedding.injective (by
    rw [hh, shrink_zero, τ.apply_zero, τ'.apply_zero])
  have hfix (t : T) : h t ∈ τ'.fix ↔ t ∈ τ.fix := by
    simp only [LinearTube.mem_fix, ← hk]
    exact forall_congr' fun k => hinj.eq_iff
  have hfixAt {H : Subgroup G} {g : G} (t : τ.fixAt H g) : h t ∈ τ'.fixAt H g := fun k hk' => by
    rw [← hk, t.2 k hk']
  let h₁ : C(τ.fix, τ'.fix) := ⟨fun u => ⟨h u, (hfix u).mpr u.2⟩, by fun_prop⟩
  have hsf (u : τ.fix) : (shrink T δ u : T) ∈ τ.fix := τ.fix.smul_mem _ u.2
  have hh₁ : IsOpenEmbedding h₁ := by
    refine .of_comp _ τ'.isOpenEmbedding_fix ?_
    convert τ.isOpenEmbedding_fix.comp (isOpenEmbedding_shrink (E := τ.fix) hδ) using 1
    funext u
    exact Subtype.ext (hh u)
  let L : τ.fix ≃L[ℝ] τ'.fix :=
    ContinuousLinearEquiv.ofFinrankEq (IsOpenEmbedding.id.finrank_eq hh₁)
  -- the normal model
  let N (t : T) : T := t - τ.proj t
  have hN : Continuous N := by fun_prop
  have hNk (k : K) (t) : N (τ.rep k t) = τ.rep k (N t) := by
    simp only [N, τ.proj_rep, map_sub]
    rw [(τ.proj t).2 k (Subgroup.mem_top k)]
  have hNu (u : τ.fix) : N u = 0 := by simp only [N, τ.proj_coe, sub_self]
  have hNo (t) : N t ∈ τ.fixᗮ := τ.fix.sub_starProjection_mem_orthogonal t
  have hNt (t) : (τ.proj t : T) + N t = t := add_sub_cancel _ _
  let D : NormalModel τ ρ :=
    { A := (L.prodCongr (.refl ℝ ℝ)).trans D'.A
      c := ⟨fun t => D'.c (h (N t)), by fun_prop⟩
      c_smul := fun k t => by
        change D'.c (h (N (τ.rep k t))) = ρ k (D'.c (h (N t)))
        rw [hNk, hk, D'.c_smul]
      c_mem := fun t => D'.c_mem _
      c_add := fun t u hu => by
        change D'.c (h (N (t + u))) = D'.c (h (N t))
        have : N (t + u) = N t := by
          have h₂ : τ.proj u = ⟨u, hu⟩ := τ.proj_coe ⟨u, hu⟩
          simp only [N, map_add, h₂, Submodule.coe_add]
          abel
        rw [this]
      mem_of_c_eq_zero := fun t ht => by
        have h₂ : N t ∈ τ.fix := (hfix _).mp (D'.mem_of_c_eq_zero _ ht)
        rw [← hNt t]
        exact add_mem (τ.proj t).2 h₂ }
  -- the sign
  let f₀ : C(τ.fix × ℝ, τ.fix × ℝ) := ⟨fun x => (L.symm (h₁ x.1), x.2), by fun_prop⟩
  have hf₀ : IsOpenEmbedding f₀ :=
    (L.symm.toHomeomorph.isOpenEmbedding.comp hh₁).prodMap IsOpenEmbedding.id
  have hf₀0 : f₀ 0 = 0 := by
    have : h₁ 0 = 0 := Subtype.ext h0
    exact Prod.ext ((congrArg L.symm this).trans (map_zero _)) rfl
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := τ.fix × ℝ)
    (E := τ.fix × ℝ) (d := finrank ℝ (τ.fix × ℝ)) rfl
  obtain ⟨ε, hε, hεf⟩ := exists_sign_localDegree o o o o rfl rfl rfl rfl hf₀
    (Homeomorph.refl (τ.fix × ℝ))
  have hdeg : o.localDegree o rfl f₀ 0 = ε := by
    have := hεf (ContinuousMap.id _) 0 (by rintro x rfl; exact ⟨0, hf₀0⟩)
    rw [o.localDegree_id rfl, mul_one] at this
    exact this
  refine ⟨D, ε, hε, fun H g r hg => ?_⟩
  suffices r.coeff D' hg = r.coeff D hg * ε by
    rw [this]
    rcases hε with rfl | rfl <;> ring
  let _ := r.chart τ hg
  let _ := r.chart τ' hg
  let q : C(τ.fixAt H g × ℝ, τ.fixAt H g × ℝ) := (shrink _ δ).prodMap (ContinuousMap.id ℝ)
  have hq : IsOpenEmbedding q := (isOpenEmbedding_shrink hδ).prodMap IsOpenEmbedding.id
  let j : C(τ.fixAt H g × ℝ, τ'.fixAt H g × ℝ) := ⟨fun x => (⟨h x.1, hfixAt x.1⟩, x.2), by fun_prop⟩
  have hjq : τ'.cyl hg ∘ j = τ.cyl hg ∘ q := by
    funext x
    refine Prod.ext (Subtype.ext ?_) rfl
    change g • τ'.e (h x.1) = g • τ.e (shrink _ δ x.1)
    rw [hh]
  have hj : IsOpenEmbedding j := .of_comp _ (τ'.isOpenEmbedding_cyl hg)
    (hjq ▸ (τ.isOpenEmbedding_cyl hg).comp hq)
  -- the orientations agree
  let O : HomologicalOrientation (τ.fixAt H g × ℝ) (r.E × ℝ) _ :=
    r.oP.comap (τ.isOpenEmbedding_cyl hg)
  let O' : HomologicalOrientation (τ'.fixAt H g × ℝ) (r.E × ℝ) _ :=
    r.oP.comap (τ'.isOpenEmbedding_cyl hg)
  have hOq : O.comap hq = O := by
    let F : (ContinuousMap.id (τ.fixAt H g × ℝ)).Homotopy q :=
      { toFun := fun p => ((1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • shrink _ δ p.2.1, p.2.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun x => by simp
        map_one_left := fun x => by
          change ((1 - (1 : ℝ)) • x.1 + (1 : ℝ) • shrink _ δ x.1, x.2) = (shrink _ δ x.1, x.2)
          rw [sub_self, zero_smul, zero_add, one_smul] }
    refine comap_eq_self_of_homotopy O r.finrank_prod q hq F ?_ (y := 0)
      (Prod.ext shrink_zero rfl)
    refine (isCompact_univ.prod
      (isCompact_singleton (x := (0 : τ.fixAt H g × ℝ)))).of_isClosed_subset
      (isClosed_singleton.preimage F.continuous) ?_
    rintro ⟨l, t, s'⟩ hl
    have hl₁ : (1 - (l : ℝ)) • t + (l : ℝ) • shrink _ δ t = 0 := congrArg Prod.fst hl
    have hl₂ : s' = 0 := congrArg Prod.snd hl
    rw [shrink_apply, smul_smul, ← add_smul, smul_eq_zero] at hl₁
    have hpos : 0 < 1 - (l : ℝ) + l * (δ * (√(1 + ‖t‖ ^ 2))⁻¹) := by
      have hf := shrink_factor_pos hδ t
      rcases eq_or_lt_of_le l.2.1 with h' | h'
      · rw [← h']; simp
      · linarith [l.2.2, mul_pos h' hf]
    exact ⟨mem_univ _, Prod.ext (hl₁.resolve_left hpos.ne') hl₂⟩
  have hOj : O'.comap hj = O :=
    (r.oP.comap_comap_of_comp_eq (τ'.isOpenEmbedding_cyl hg) hj
      ((τ.isOpenEmbedding_cyl hg).comp hq) hjq).trans
        ((r.oP.comap_comap (τ.isOpenEmbedding_cyl hg) hq).symm.trans hOq)
  -- the deformation of the map in the second chart to the standard form
  let id' : C(τ'.fix × ℝ, τ'.fix × ℝ) := ContinuousMap.id _
  have hmem (l : ℝ) (t : τ.fixAt H g) : (l • (τ.proj t : T) + N t) ∈ τ.fixAt H g := by
    have h₂ : (τ.proj t : T) ∈ τ.fixAt H g := fun k _ => (τ.proj t).2 k (Subgroup.mem_top k)
    exact add_mem (Submodule.smul_mem _ _ h₂) (sub_mem t.2 h₂)
  let Θ : ((D'.std hg id').comp j).Homotopy (D.std hg f₀) :=
    { toFun := fun p => ⟨ρ g (D'.A (τ'.proj (h (τ.proj p.2.1 + (1 - (p.1 : ℝ)) • N p.2.1)), p.2.2) +
        D'.c (h ((1 - (p.1 : ℝ)) • (τ.proj p.2.1 : T) + N p.2.1))),
        rep_mem_fixedVec fun k hk' => by
          rw [map_add, (D'.A _).2 _ (hg k hk')]
          congr 1
          exact D'.c_apply_fixAt hg ⟨h _, hfixAt ⟨_, hmem _ p.2.1⟩⟩ hk'⟩
      continuous_toFun := by
        have := (ρ g).continuous
        refine Continuous.subtype_mk ((ρ g).continuous.comp ?_) _
        fun_prop
      map_zero_left := fun x => Subtype.ext (by
        change ρ g (D'.A (τ'.proj (h (τ.proj x.1 + (1 - (0 : ℝ)) • N x.1)), x.2) +
          D'.c (h ((1 - (0 : ℝ)) • (τ.proj x.1 : T) + N x.1))) =
            ρ g (D'.A (τ'.proj (h x.1), x.2) + D'.c (h x.1))
        rw [sub_zero, one_smul, one_smul, hNt])
      map_one_left := fun x => Subtype.ext (by
        change ρ g (D'.A (τ'.proj (h (τ.proj x.1 + (1 - (1 : ℝ)) • N x.1)), x.2) +
          D'.c (h ((1 - (1 : ℝ)) • (τ.proj x.1 : T) + N x.1))) =
            ρ g (D'.A (L (L.symm (h₁ (τ.proj x.1))), x.2) + D'.c (h (N x.1)))
        rw [sub_self, zero_smul, zero_smul, add_zero, zero_add, L.apply_symm_apply]
        rw [show τ'.proj (h (τ.proj x.1)) = h₁ (τ.proj x.1) from τ'.proj_coe (h₁ (τ.proj x.1))]) }
  have hΘ : IsCompact (Θ ⁻¹' {0}) := by
    refine (isCompact_univ.prod
      (isCompact_singleton (x := (0 : τ.fixAt H g × ℝ)))).of_isClosed_subset
      (isClosed_singleton.preimage Θ.continuous) ?_
    rintro ⟨l, t, s'⟩ hl
    obtain ⟨h₂, h₃⟩ := D'.apply_eq_zero (congrArg Subtype.val hl)
    have h₄ : N t = 0 := by
      have h₅ := (hfix _).mp h₃
      have h₆ : N t ∈ τ.fix := by
        have := sub_mem h₅ (τ.fix.smul_mem (1 - (l : ℝ)) (τ.proj t).2)
        rwa [add_sub_cancel_left] at this
      exact Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint _) _ h₆ (hNo t)
    have h₅ : τ'.proj (h (τ.proj t)) = 0 := by
      have h₆ : τ'.proj (h (τ.proj t + (1 - (l : ℝ)) • N t)) = 0 := congrArg Prod.fst h₂
      rwa [h₄, smul_zero, add_zero] at h₆
    rw [show τ'.proj (h (τ.proj t)) = h₁ (τ.proj t) from τ'.proj_coe (h₁ (τ.proj t))] at h₅
    have h₆ : (τ.proj t : T) = 0 := hinj ((congrArg Subtype.val h₅).trans h0.symm)
    have h₇ : (t : T) = 0 := by rw [← hNt t, h₄, h₆, add_zero]
    have h₈ : s' = 0 := congrArg Prod.snd h₂
    exact ⟨mem_univ _, Prod.ext (Subtype.ext h₇) h₈⟩
  have hj0 : (D'.std hg id') ⁻¹' {0} ⊆ range j := by
    rintro ⟨t, s'⟩ hx
    obtain ⟨h₂, h₃⟩ := D'.apply_eq_zero (congrArg Subtype.val hx)
    have h₄ : τ'.proj t = 0 := congrArg Prod.fst h₂
    have h₅ : (t : T') = 0 :=
      (congrArg Subtype.val (τ'.proj_coe ⟨t, h₃⟩)).symm.trans (congrArg Subtype.val h₄)
    have h₆ : s' = 0 := congrArg Prod.snd h₂
    exact ⟨0, Prod.ext (Subtype.ext (h0.trans h₅.symm)) h₆.symm⟩
  have hc₀ : IsCompact (f₀ ⁻¹' {0}) := by
    have : f₀ ⁻¹' {0} = {0} := by
      ext x
      exact ⟨fun hx => hf₀.injective (hx.trans hf₀0.symm), fun hx => by rw [hx]; exact hf₀0⟩
    rw [this]
    exact isCompact_singleton
  have h₂ := r.localDegree_comap_eq_coeff_mul D hg o rfl f₀ hc₀ (D.std hg f₀) isOpen_univ
    (subset_univ _) (subset_univ _) fun x _ => ⟨1, one_pos, (one_smul _ _).symm⟩
  rw [hdeg] at h₂
  rw [← h₂]
  change r.sign * O'.localDegree r.oV r.finrank_prod (D'.std hg id') 0 = r.sign *
    O.localDegree r.oV r.finrank_prod (D.std hg f₀) 0
  rw [← O'.localDegree_comap_comp r.oV r.finrank_prod r.fact.out hj _ hj0, hOj,
    O.localDegree_eq_of_homotopy_of_isCompact r.oV r.finrank_prod r.fact.out Θ hΘ]

/-! ### All points of a connected fixed set -/

/-- **The coefficients do not depend on the point.** Let `M^K` be connected, with a linear chart for
`K` at each of its points. A normal model at one point of `M^K` gives a normal model in every linear
chart for `K` at every point of `M^K`, with the same coefficients up to one sign. -/
theorem exists_normalModel_of_isConnected (hK : IsPreconnected (fixedSubMulAction K M : Set M))
    (hτ : ∀ x : M, (∀ k ∈ K, k • x = x) → ∃ (T : Type) (_ : NormedAddCommGroup T)
      (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T), Nonempty (LinearTube M T K x))
    (D : NormalModel τ ρ) {b : M} (τ' : LinearTube M T' K b) :
    ∃ (D' : NormalModel τ' ρ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∀ (H : Subgroup G) (g : G)
      (r : FixedRow ρ M H) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K),
      r.coeff D' hg = ε * r.coeff D hg := by
  have hcen {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {x : M}
      (χ : LinearTube M S K x) : x ∈ fixedSubMulAction K M := fun k hk => by
    have h := χ.apply_smul ⟨k, hk⟩ 0
    rw [(χ.rep _).map_zero, χ.apply_zero] at h
    exact h.symm
  -- the points for which there is a normal model with the same coefficients
  let P (x : M) : Prop := ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℝ S)
    (_ : FiniteDimensional ℝ S) (χ : LinearTube M S K x) (D' : NormalModel χ ρ) (ε : ℤ),
    (ε = 1 ∨ ε = -1) ∧ ∀ (H : Subgroup G) (g : G) (r : FixedRow ρ M H)
      (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K), r.coeff D' hg = ε * r.coeff D hg
  have hmove {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      {x : M} (χ : LinearTube M S K x) (h : P x) : ∃ (D' : NormalModel χ ρ) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧ ∀ (H : Subgroup G) (g : G) (r : FixedRow ρ M H)
        (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K), r.coeff D' hg = ε * r.coeff D hg := by
    obtain ⟨S', _, _, _, χ', D', ε, hε, h⟩ := h
    obtain ⟨D'', ε', hε', h'⟩ := exists_normalModel_of_eq_center χ D'
    refine ⟨D'', ε' * ε, by rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp,
      fun H g r hg => ?_⟩
    rw [h', h, mul_assoc]
  have key {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      {x : M} (χ : LinearTube M S K x) (w : χ.fix) : P x ↔ P (χ.e w) := by
    constructor
    · intro h
      obtain ⟨D', ε, hε, h'⟩ := hmove χ h
      exact ⟨S, _, _, _, χ.shift w, D'.shift w, ε, hε, fun H g r hg => by
        rw [r.coeff_shift, h']⟩
    · intro h
      obtain ⟨D', ε, hε, h'⟩ := hmove (χ.shift w) h
      exact ⟨S, _, _, _, χ, D'.unshift, ε, hε, fun H g r hg => by
        rw [← h', ← r.coeff_shift D'.unshift w hg]
        rfl⟩
  have : PreconnectedSpace (fixedSubMulAction K M) :=
    isPreconnected_iff_preconnectedSpace.mp hK
  let Q : Set (fixedSubMulAction K M) := {x | P x}
  have hnhds (x : fixedSubMulAction K M) : ∀ᶠ y : fixedSubMulAction K M in 𝓝 x,
      (P x ↔ P y) := by
    obtain ⟨S, _, _, _, ⟨χ⟩⟩ := hτ x x.2
    have h₁ := χ.isOpenEmbedding_fix.isOpen_range.mem_nhds (x := x) ⟨0, Subtype.ext χ.apply_zero⟩
    filter_upwards [h₁]
    rintro y ⟨w, rfl⟩
    exact key χ w
  have hQ : IsClopen Q := by
    constructor
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
      filter_upwards [hnhds x] with y hy h
      exact hx (hy.mpr h)
    · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      filter_upwards [hnhds x] with y hy
      exact hy.mp hx
  have ha : P a := ⟨T, _, _, _, τ, D, 1, Or.inl rfl, fun H g r hg => (one_mul _).symm⟩
  have huniv : Q = univ := hQ.eq_univ ⟨⟨a, hcen τ⟩, ha⟩
  exact hmove τ' (huniv.ge (mem_univ (⟨b, hcen τ'⟩ : fixedSubMulAction K M)))

/-- The coefficients of two orbits agree up to a sign if those of their points do. -/
theorem FixedRow.orbitCoeff_eq_mul [Finite G] {H : Subgroup G} (r : FixedRow ρ M H) {b : M}
    {τ' : LinearTube M T' K b} {D : NormalModel τ ρ} {D' : NormalModel τ' ρ} {ε : ℤ}
    (h : ∀ (g : G) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K), r.coeff D' hg = ε * r.coeff D hg) :
    r.orbitCoeff D' = ε * r.orbitCoeff D := by
  rw [orbitCoeff, orbitCoeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => h _ q.2

end Transport

end TopComb.OrbitDegree
