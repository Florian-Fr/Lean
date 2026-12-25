module

public import TopComb.Index.OrbitDegreeCompactCorollaries.FiniteIndexCongruence
public import TopComb.Index.OrbitDegreeCompactCorollaries.IsotropyCongruence
public import TopComb.Index.OrbitDegreeCorollaries.Collapse
public import TopComb.Index.OrbitDegreeRelative.ChartPoints
public import TopComb.Index.OrbitDegreeRelative.WeylCongruence

/-!
# Congruences of coefficients modulo the order of `W(K, H)`

Let `H ⊆ K ⊆ L` be subgroups of a compact Lie group `G`, let `D` and `D'` be normal models for `L`
and for `K`, and let `W(K, H) = (K ∩ N(H)) / H` be finite.

* `TopComb.OrbitDegree.coeff_mul_coeff_modEq_relIndex_normalizer`: the congruence
  `α(K, K) α(L, H) ≡ α(K, H) α(L, K)` modulo `|W(K, H)|` for normal models in one chart, if the
  isotropy group `J` in `K` of each vector of `T^H` outside `T^K` is equal to `H`, or satisfies
  `dim T^J + 1 < dim V^J`;
* `TopComb.OrbitDegree.coeff_mul_coeff_modEq_of_isotropy_off`: the same congruence for normal models
  in arbitrary charts, with conditions on the isotropy groups of the points outside a closed set.

The subgroup `H` is not assumed to be normal in `K`. This is the congruence of Corollary 3.8 of
Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (1996, p. 52).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegree

open OrbitDegreeCompact

section Total

variable {G : Type*} [Group G] {M T V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {τ : LinearTube M T K a}

/-- The map `(s, t) ↦ A f(u, s) + c(t)` of a normal model on the whole chart, where `u` is the
component of `t` in `T^K`. -/
def NormalModel.total (D : NormalModel τ ρ) (f : C(τ.fix × ℝ, τ.fix × ℝ)) :
    C(WithLp 2 (ℝ × T), V) where
  toFun p := D.A (f (τ.proj p.snd, p.fst)) + D.c p.snd
  continuous_toFun := by
    have : Continuous fun p : WithLp 2 (ℝ × T) => p.snd :=
      continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ T)
    have : Continuous fun p : WithLp 2 (ℝ × T) => p.fst :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ T)
    fun_prop

theorem NormalModel.total_apply (D : NormalModel τ ρ) (f : C(τ.fix × ℝ, τ.fix × ℝ))
    (p : WithLp 2 (ℝ × T)) :
    D.total f p = (D.A (f (τ.proj p.snd, p.fst)) : V) + D.c p.snd := rfl

theorem NormalModel.total_rep (D : NormalModel τ ρ) (f : C(τ.fix × ℝ, τ.fix × ℝ)) (k : K)
    (p : WithLp 2 (ℝ × T)) : D.total f (suspensionRep τ.rep k p) = ρ k (D.total f p) := by
  rw [D.total_apply, D.total_apply, map_add, (D.A _).2 k k.2, ← D.c_smul]
  change (D.A (f (τ.proj (τ.rep k p.snd), p.fst)) : V) + _ = _
  rw [τ.proj_rep]
  rfl

theorem NormalModel.eq_zero_of_total (D : NormalModel τ ρ) {f : C(τ.fix × ℝ, τ.fix × ℝ)}
    (hf : ∀ x, f x = 0 → x = 0) {p : WithLp 2 (ℝ × T)} (h : D.total f p = 0) : p = 0 := by
  obtain ⟨h₁, h₂⟩ := D.apply_eq_zero (g := 1) ((congrArg (ρ 1) h).trans (map_zero _))
  have h₃ := hf _ h₁
  have h₄ : p.snd = 0 := (congrArg Subtype.val (τ.proj_coe ⟨p.snd, h₂⟩)).symm.trans
    (congrArg (fun z : τ.fix × ℝ => (z.1 : T)) h₃)
  exact WithLp.ofLp_injective 2 (Prod.ext (congrArg Prod.snd h₃ :) h₄)

end Total

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M T V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H K L : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

include hG

/-- **Congruence of the products of the coefficients modulo `|W(K, H)|`.** Let `H ⊆ K ⊆ L` be closed
subgroups of a compact Lie group with finite `W(K, H)`, and let `D` and `D'` be normal models for
`L` and for `K` in the same chart. Let the isotropy group `J` in `K` of each vector of `T^H` outside
`T^K` be equal to `H`, or let it satisfy `dim T^J + 1 < dim V^J`. Then
`α(K, K) α(L, H) ≡ α(K, H) α(L, K)` modulo `|W(K, H)|`. -/
theorem coeff_mul_coeff_modEq_relIndex_normalizer (hρ : Continuous fun p : G × V => ρ p.1 p.2)
    {τ : LinearTube M T L a} (hH : IsClosed (H : Set G)) (hKc : IsClosed (K : Set G))
    (hHK : H ≤ K) (hKL : K ≤ L)
    (hi : H.relIndex (K ⊓ Subgroup.normalizer (H : Set G)) ≠ 0)
    (r : FixedRow ρ M H) (r' : FixedRow ρ M K) (D : NormalModel τ ρ)
    (D' : NormalModel (τ.restrict hKL) ρ)
    (hK : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ K) (hL : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ L)
    (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K) (hg' : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ L)
    (hst : ∀ t ∈ τ.fixAt H 1, (∃ k : L, (k : G) ∈ K ∧ τ.rep k t ≠ t) →
      ∀ J : Subgroup G, H ≤ J → J ≤ K →
      (∀ q (hq : q ∈ K), q ∈ J ↔ τ.rep ⟨q, hKL hq⟩ t = t) →
      J = H ∨ finrank ℝ (τ.fixAt J 1) + 1 < finrank ℝ (fixedVec ρ J)) :
    r'.coeff D' hK * r.coeff D hg' ≡ r.coeff D' hg * r'.coeff D hL
      [ZMOD (H.relIndex (K ⊓ Subgroup.normalizer (H : Set G)) : ℤ)] := by
  have := hG.isTopologicalGroup
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc.isCompact
  let χ := τ.restrict hKL
  let H' : Subgroup K := H.subgroupOf K
  -- the Weyl group of `H` in `K`
  have hcard : Nat.card (NormalizerQuotient H') =
      H.relIndex (K ⊓ Subgroup.normalizer (H : Set G)) := by
    change H'.relIndex (Subgroup.normalizer (H' : Set K)) = _
    rw [← Subgroup.subgroupOf_normalizer_eq hHK, ← Subgroup.inf_subgroupOf_left]
    exact Subgroup.relIndex_subgroupOf inf_le_left
  have : Finite (NormalizerQuotient H') := Nat.finite_of_card_ne_zero (hcard.trans_ne hi)
  obtain ⟨s⟩ : Nonempty (HomologicalOrientation (χ.fix × ℝ) (χ.fix × ℝ)
      (finrank ℝ (χ.fix × ℝ))) := HomologicalOrientation.nonempty_of_simplyConnectedSpace rfl
  have h₁ := r'.coeff_mul_localDegree_transition hKL D D' hK hL s rfl
  let f := D.transition hKL D'
  have hf (x) : f x = 0 ↔ x = 0 := D.transition_eq_zero_iff hKL D' x
  -- the coordinates with an inner product
  let E₁ := WithLp 2 (ℝ × χ.fixAt H 1)
  let i : E₁ ≃ₜ χ.fixAt H 1 × ℝ :=
    (WithLp.homeomorphProd 2 ℝ (χ.fixAt H 1)).trans (Homeomorph.prodComm _ _)
  have hE : finrank ℝ E₁ = r.m + 1 + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × χ.fixAt H 1)).finrank_eq, Module.finrank_prod,
      finrank_self, r.finrank_fixAt χ hg, add_comm]
  have : Fact (finrank ℝ E₁ = r.m + 1 + 1) := ⟨hE⟩
  let _ := r.chart χ hg
  let _ : ChartedSpace (r.E × ℝ) E₁ := (ContinuousLinearEquiv.ofFinrankEq
    (hE.trans r.finrank_prod.symm)).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have key (F : C(χ.fixAt H 1 × ℝ, fixedVec ρ H)) :
      (r.oP.comap (χ.isOpenEmbedding_cyl hg)).localDegree r.oV r.finrank_prod F 0 =
        ((r.oP.comap (χ.isOpenEmbedding_cyl hg)).comap i.isOpenEmbedding).localDegree r.oV
          r.finrank_prod (F.comp (i : C(E₁, _))) 0 :=
    ((r.oP.comap (χ.isOpenEmbedding_cyl hg)).localDegree_comap_comp r.oV r.finrank_prod r.fact.out
      (j := (i : C(E₁, _))) i.isOpenEmbedding F fun x _ => by
        obtain ⟨y, hy⟩ := i.surjective x
        exact ⟨y, hy⟩).symm
  have hmem (v : T) : v ∈ χ.fixAt H 1 ↔ v ∈ fixedVec χ.rep H' := by
    refine forall_congr' fun k => imp_congr ?_ Iff.rfl
    change (1 : G) * k * 1⁻¹ ∈ H ↔ (k : G) ∈ H
    simp
  let e : E₁ ≃ₗᵢ[ℝ] fixedVec (suspensionRep χ.rep) H' :=
    { toFun := fun p => ⟨WithLp.toLp 2 (p.fst, (p.snd : T)),
        mem_fixedVec_suspensionRep.mpr ((hmem _).mp p.snd.2)⟩
      invFun := fun p => WithLp.toLp 2 (p.1.fst,
        ⟨p.1.snd, (hmem _).mpr (mem_fixedVec_suspensionRep.mp p.2)⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun p => by
        change ‖(WithLp.toLp 2 (p.fst, (p.snd : T)) : WithLp 2 (ℝ × T))‖ = ‖p‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        rfl }
  let η : K →* (V ≃ₗᵢ[ℝ] V) := ρ.comp K.subtype
  have hη {J : Subgroup G} (hJ : J ≤ K) (v : V) :
      v ∈ fixedVec ρ J ↔ v ∈ fixedVec η (J.subgroupOf K) :=
    ⟨fun h k hk => h k hk, fun h g hg => h ⟨g, hJ hg⟩ hg⟩
  let e' : fixedVec ρ H ≃ₗᵢ[ℝ] fixedVec η H' :=
    { toFun := fun v => ⟨v, (hη hHK _).mp v.2⟩
      invFun := fun v => ⟨v, (hη hHK _).mpr v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun _ => rfl }
  -- the two maps of the whole chart
  let F : C(WithLp 2 (ℝ × T), V) := D.total (ContinuousMap.id _)
  let F' : C(WithLp 2 (ℝ × T), V) := D'.total f
  have hstd (x : χ.fixAt H 1 × ℝ) :
      (D'.std hg f x : V) = D'.A (f (χ.proj x.1, x.2)) + D'.c x.1 := by
    change ρ 1 _ = _
    rw [map_one]
    rfl
  have h₂ : r.coeff D hg' ≡ r.coeff D' hg * s.localDegree s rfl f 0
      [ZMOD (H.relIndex (K ⊓ Subgroup.normalizer (H : Set G)) : ℤ)] := by
    rw [r.coeff_eq_stdRestrict hKL D hg hg',
      ← r.localDegree_comap_eq_coeff_mul D' hg s rfl f (D.isCompact_transition_zeros hKL D')
        (D'.std hg f) isOpen_univ (subset_univ _) (subset_univ _) fun x _ =>
          ⟨1, one_pos, (one_smul _ _).symm⟩, key, key, ← hcard]
    refine Int.ModEq.mul_left _ ?_
    refine localDegree_modEq_card_weyl (isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hKc) _
      r.finrank_prod r.oV (suspensionRep χ.rep) η ?_
      (hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (hH.preimage continuous_subtype_val) (A := {x | x.snd ∈ χ.fix}) ?_ (fun k x hx => ?_)
      (fun x hx hx₀ hxA J hJ => ?_) (F := F) (F' := F')
      (fun k x => D.total_rep _ (Subgroup.inclusion hKL k) x) (fun k x => D'.total_rep _ k x)
      (fun x => D.eq_zero_of_total fun _ h => h) (fun x => D'.eq_zero_of_total fun x => (hf x).mp)
      (fun x hx => ?_) e e' (fun x => ?_) (fun x => ?_) ?_ ?_
    · refine (WithLp.prod_continuous_toLp 2 ℝ T).comp (Continuous.prodMk ?_ ?_)
      · exact (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ T)).comp continuous_snd
      · exact (continuous_rep χ).comp (continuous_fst.prodMk
          ((continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ T)).comp continuous_snd))
    · exact (Submodule.isClosed_of_finiteDimensional χ.fix).preimage
        (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ T))
    · change χ.rep k x.snd ∈ χ.fix
      rw [LinearTube.mem_fix.mp hx]
      exact hx
    · -- the isotropy groups
      have hJ' (k : K) : k ∈ J ↔ χ.rep k x.snd = x.snd := by
        rw [hJ]
        exact ⟨fun h => congrArg WithLp.snd h, fun h =>
          WithLp.ofLp_injective 2 (Prod.ext rfl h)⟩
      let J' : Subgroup G := J.map K.subtype
      have hJK : J' ≤ K := Subgroup.map_subtype_le J
      have hJJ : J'.subgroupOf K = J :=
        Subgroup.comap_map_eq_self_of_injective K.subtype_injective J
      have hxH : x.snd ∈ χ.fixAt H 1 := (hmem _).mpr (mem_fixedVec_suspensionRep.mp hx)
      have hHJ : H ≤ J' := fun h hh => ⟨⟨h, hHK hh⟩, (hJ' _).mpr
        (mem_fixedVec_suspensionRep.mp hx ⟨h, hHK hh⟩ hh), rfl⟩
      have hd := hst x.snd ((LinearTube.mem_fixAt_restrict hKL hg).mp hxH) (by
        by_contra hc
        push Not at hc
        exact hxA fun k _ => hc (Subgroup.inclusion hKL k) k.2) J' hHJ hJK fun q hq => by
          refine Iff.trans ?_ (hJ' ⟨q, hq⟩)
          rw [← hJJ]
          rfl
      refine hd.imp (fun h => by rw [← hJJ, h]) fun h => ?_
      have h₃ : fixedVec χ.rep J = τ.fixAt J' 1 := by
        ext v
        rw [← LinearTube.mem_fixAt_restrict hKL fun h hh => by simpa using hJK hh]
        refine forall_congr' fun k => imp_congr ?_ Iff.rfl
        rw [← hJJ]
        change (k : G) ∈ J' ↔ (1 : G) * k * 1⁻¹ ∈ J'
        simp
      have h₄ : fixedVec η J = fixedVec ρ J' := by
        ext v
        rw [hη hJK, hJJ]
      rw [finrank_fixedVec_suspensionRep, h₃, h₄]
      exact h
    · change (D.A (τ.proj x.snd, x.fst) : V) + D.c x.snd =
        D'.A (f (χ.proj x.snd, x.fst)) + D'.c x.snd
      rw [D'.c_eq_zero_iff.mpr hx, add_zero, D.coe_A_transition,
        show χ.proj x.snd = ⟨x.snd, hx⟩ from χ.proj_coe ⟨x.snd, hx⟩]
    · exact D.coe_stdRestrict hKL hg (i x)
    · exact hstd (i x)
    · exact (D.stdRestrict_eq_zero_iff hKL hg _).mpr rfl
    · refine Subtype.ext ((hstd _).trans ?_)
      change (D'.A (f (χ.proj 0, 0)) : V) + D'.c 0 = 0
      rw [map_zero, D'.c_eq_zero_iff.mpr (zero_mem _), add_zero, (hf (0, 0)).mpr rfl, map_zero]
      rfl
  rw [h₁, ← mul_assoc, mul_comm (r.coeff D' hg), mul_assoc]
  exact h₂.mul_left _

/-- **Congruence of the products of the coefficients of arbitrary normal models.** Let
`H ⊆ K ⊆ L`, where `H` is closed, `W(K, H)` is finite, the points of `M^H` have only finitely many
isotropy groups, `K` and `L` are isotropy groups with connected fixed sets, and `L` is the isotropy
group of a point outside the closed set `A`. For the points outside `A` let each isotropy group
between `H` and `K` be equal to `H` or to `K`, or have a fixed set of smaller dimension than in the
unit sphere of `V`. For normal models `D` for `L` and `D'` for `K` in charts at arbitrary points
`α(K, K) α(L, H) ≡ α(K, H) α(L, K)` modulo `|W(K, H)|`. -/
theorem coeff_mul_coeff_modEq_of_isotropy_off (hM : IsLocallySmooth G M)
    (hρ : Continuous fun p : G × V => ρ p.1 p.2) {A : Set M} (hA : IsClosed A)
    (hf : (stabilizer G '' (fixedSubMulAction H M : Set M)).Finite)
    (hH : IsClosed (H : Set G)) (hHK : H ≤ K) (hKL : K ≤ L)
    (hi : H.relIndex (K ⊓ Subgroup.normalizer (H : Set G)) ≠ 0)
    (hL' : ∃ x ∉ A, stabilizer G x = L) (hK' : ∃ x : M, stabilizer G x = K)
    (hLc : IsPreconnected (fixedSubMulAction L M : Set M))
    (hKc : IsPreconnected (fixedSubMulAction K M : Set M))
    (hb : ∀ x ∉ A, H ≤ stabilizer G x → stabilizer G x ≤ K →
      stabilizer G x = H ∨ stabilizer G x = K ∨ ∀ n : ℕ,
        (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction (stabilizer G x) M) →
          n + 1 < finrank ℝ (fixedVec ρ (stabilizer G x)))
    {T' : Type} [NormedAddCommGroup T'] [InnerProductSpace ℝ T'] [FiniteDimensional ℝ T'] {b : M}
    {τ : LinearTube M T L a} {τ' : LinearTube M T' K b} (D : NormalModel τ ρ)
    (D' : NormalModel τ' ρ) (r : FixedRow ρ M H) (r' : FixedRow ρ M K)
    (hK : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ K) (hL : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ L)
    (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K) (hg' : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ L) :
    r'.coeff D' hK * r.coeff D hg' ≡ r.coeff D' hg * r'.coeff D hL
      [ZMOD (H.relIndex (K ⊓ Subgroup.normalizer (H : Set G)) : ℤ)] := by
  have := hG.isTopologicalGroup
  have : MetrizableSpace M := metrizableSpace_of_isLocallySmooth hG hM
  have hcl (x : M) : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨x, hxA, hx⟩ := hL'
  have hLcl : IsClosed (L : Set G) := hx ▸ hcl x
  have hKcl : IsClosed (K : Set G) := by
    obtain ⟨y, hy⟩ := hK'
    exact hy ▸ hcl y
  -- the normal models in one chart at a point outside `A`
  obtain ⟨R, _, _, _, ⟨χ⟩⟩ := exists_linearTube_of_mem hG hM hLcl (x := x) fun k hk =>
    (hx.symm ▸ hk : k ∈ stabilizer G x)
  obtain ⟨D₁, ε, hε, h₁⟩ := exists_normalModel_of_isConnected hLc
    (fun z hz => exists_linearTube_of_mem hG hM hLcl hz) D χ
  obtain ⟨D₂, ε', hε', h₂⟩ := exists_normalModel_of_isConnected hKc
    (fun z hz => exists_linearTube_of_mem hG hM hKcl hz) D' (χ.restrict hKL)
  have key := coeff_mul_coeff_modEq_relIndex_normalizer hG hρ hH hKcl hHK hKL hi r r' D₁ D₂ hK hL
    hg hg' fun t ht htK J hHJ hJK hJ => by
      obtain ⟨v, hv, hvs⟩ := exists_notMem_stabilizer_inter hG hM hA hxA hf hHK hKL hx hK' hKc χ ht
      have h₃ : stabilizer G v = J := by
        ext g
        rw [hvs]
        exact ⟨fun ⟨hg, _, h⟩ => (hJ g hg).mpr h, fun hg => ⟨hJK hg, hKL (hJK hg),
          (hJ g (hJK hg)).mp hg⟩⟩
      have h₄ := hb v hv
      rw [h₃] at h₄
      refine (h₄ hHJ hJK).imp_right fun h => ?_
      rcases h with rfl | h
      · obtain ⟨k, hk, hk'⟩ := htK
        exact (hk' ((hJ k hk).mp hk)).elim
      · exact h _ (finrank_fixAt_le_coveringDim χ (hJK.trans hKL))
  rw [h₁, h₁, h₂, h₂] at key
  have hs : (ε' * ε) * (ε' * ε) = 1 := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> rfl
  convert key.mul_left (ε' * ε) using 1
  · linear_combination -(r'.coeff D' hK * r.coeff D hg') * hs
  · linear_combination -(r.coeff D' hg * r'.coeff D hL) * hs

end TopComb.OrbitDegree
