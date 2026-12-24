module

public import TopComb.EquivariantRetracts.StrataExtension.SingleStratum
public import TopComb.EquivariantHomotopy.SuspensionLie.PolyhedronLifts

/-!
# Extension of equivariant lifts over one orbit type

Let `G` be a compact Lie group and `p : E → Z` a `G`-map with an equivariant lifting function, that
is, a `G`-fibration.

* `TopComb.IsGENR.exists_lift_homotopic_over`: let `W` be a `G`-ENR with one orbit type `G/K`,
  `b : W → Z` equivariant, `C` a compact subset of `W/G` with `dim C ≤ n`, and `g` an equivariant
  lift of `b` over an open subset `O` of `W/G`. If `p^K : E^K → Z^K` has the strict disk lifting
  property in dimensions at most `n`, there is an equivariant lift of `b` over `C` which is
  homotopic to `g`, through equivariant lifts of `b`, over a given closed subset `D ⊆ C ∩ O`.
* `TopComb.IsGENR.exists_lift_of_oneType`: let `(M, A)` be a pair of compact `G`-ENRs such that all
  points of `M ∖ A` have type `G/K` and `dim (M ∖ A)/G ≤ n`. With the same condition on `p^K` every
  equivariant lift on `A` of an equivariant map `M → Z` extends to an equivariant lift on `M`.

For `Z` a point these are `TopComb.IsGENR.exists_map_homotopic_over` and
`TopComb.IsGENR.exists_extension_of_oneType`. The base may be any `G`-space.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace Filter

local notation "I" => unitInterval

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] {K : Subgroup G}
  {E Z : Type*} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] {p : EquivariantMap G E Z}
  {Λ : EquivariantMap G (mappingPathSub p) C(I, E)}

/-- **Equivariant lifts over a compact set of orbits of one type.** Let `W` be a `G`-ENR with one
orbit type `G/K`, `C ⊆ W/G` compact with `dim C ≤ n`, `D ⊆ C` closed, `O` an open neighbourhood of
`D`, `b : W → Z` equivariant and `g` an equivariant lift of `b` defined over `O`. If the `G`-map
`p : E → Z` has an equivariant lifting function and `p^K` has the strict disk lifting property in
dimensions at most `n`, then there is an equivariant lift `F` of `b` defined over `C`, and an
equivariant homotopy of lifts of `b` over `D` from `g` to `F`. -/
theorem IsGENR.exists_lift_homotopic_over (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hΛ : ∀ z, Λ z 0 = z.1.1 ∧ ∀ t, p (Λ z t) = z.1.2 t)
    {W : Type v} [TopologicalSpace W] [MulAction G W] (hW : IsGENR G W)
    (htype : ∀ w : W, orbitTypeOf G w = OrbitType.mk K) {C D O : Set (orbitRel.Quotient G W)}
    (hC : IsCompact C) {n : ℕ} (hn : HasCoveringDimLE C n) (hD : IsClosed D) (hDC : D ⊆ C)
    (hO : IsOpen O) (hDO : D ⊆ O)
    (hpK : ∀ q ≤ n, HasStrictDiskLifting (fixedSetMap p.toContinuousMap p.map_smul K) q)
    (b : C(W, Z)) (hbG : ∀ (a : G) w, b (a • w) = a • b w)
    {g : W → E} (hg : ContinuousOn g (Quotient.mk (orbitRel G W) ⁻¹' O))
    (hgG : ∀ (a : G) w, Quotient.mk (orbitRel G W) w ∈ O → g (a • w) = a • g w)
    (hgb : ∀ w, Quotient.mk (orbitRel G W) w ∈ O → p (g w) = b w) :
    ∃ (F : W → E) (H : W × I → E), ContinuousOn F (Quotient.mk (orbitRel G W) ⁻¹' C) ∧
      (∀ (a : G) w, Quotient.mk (orbitRel G W) w ∈ C → F (a • w) = a • F w) ∧
      (∀ w, Quotient.mk (orbitRel G W) w ∈ C → p (F w) = b w) ∧
      ContinuousOn H ((Quotient.mk (orbitRel G W) ⁻¹' D) ×ˢ univ) ∧
      (∀ (a : G) w t, Quotient.mk (orbitRel G W) w ∈ D → H (a • w, t) = a • H (w, t)) ∧
      (∀ w t, Quotient.mk (orbitRel G W) w ∈ D → p (H (w, t)) = b w) ∧
      ∀ w, Quotient.mk (orbitRel G W) w ∈ D → H (w, 0) = g w ∧ H (w, 1) = F w := by
  classical
  have := hG.isTopologicalGroup
  rcases isEmpty_or_nonempty W with hE | ⟨⟨w₀⟩⟩
  · exact ⟨g, fun p ↦ g p.1, continuousOn_of_forall_continuousAt fun w ↦ hE.elim w,
      fun _ w ↦ hE.elim w, fun w ↦ hE.elim w, continuousOn_of_forall_continuousAt fun p ↦
      hE.elim p.1, fun _ w ↦ hE.elim w, fun w ↦ hE.elim w, fun w ↦ hE.elim w⟩
  have := hW.continuousSMul
  have := hW.isENR.metrizableSpace
  have hZ : IsENR (orbitRel.Quotient G W) := hW.isENR_orbitSpace hG
  have : Nonempty (orbitRel.Quotient G W) := ⟨Quotient.mk _ w₀⟩
  obtain ⟨m, S, π, r, k, hS, hSf, hr, hπ, hk0, hk1, hkO, hSO⟩ :=
    hZ.exists_polyhedral_domination hC hn hD hDC hO hDO
  -- the map over the polyhedron
  let S₀ : Set (Finset (Fin m)) := {σ ∈ S | MapsTo r (simplexFace σ) O}
  have hS₀ : ∀ q ∈ orbitsOver (G := G) (W := W) r S₀, Quotient.mk (orbitRel G W) q.2 ∈ O := by
    rintro q ⟨h1, h2⟩
    obtain ⟨σ, hσ, hq⟩ := mem_simplexUnion.1 h1
    exact h2 ▸ hσ.2 hq
  have hbsnd : ∀ T, ContinuousOn (fun q : (Fin m → ℝ) × W ↦ b q.2)
      (orbitsOver (G := G) (W := W) r T) := fun T ↦ (by fun_prop : Continuous fun q :
        (Fin m → ℝ) × W ↦ b q.2).continuousOn
  obtain ⟨Φ, hΦ, hΦG, hΦg, hΦb⟩ := exists_lift_orbitsOver (G := G) (W := W) hG htype
    p.toContinuousMap p.map_smul hpK hS
    hSf (sep_subset S _) (fun σ hσ τ hτ hne ↦ ⟨hSf σ hσ.1 τ hτ hne,
      hσ.2.mono_left (simplexFace_mono hτ)⟩) hr (β := fun q ↦ b q.2) (hbsnd S)
    (fun a t w _ ↦ hbG a w) (Φ := fun q ↦ g q.2)
    (hg.comp continuousOn_snd hS₀) (fun a t w h ↦ hgG a w (hS₀ _ h)) fun q h ↦ hgb q.2 (hS₀ _ h)
  -- the covering homotopy
  let X : SubMulAction G W := ⟨Quotient.mk (orbitRel G W) ⁻¹' C, fun a w hw ↦ by
    rw [mem_preimage, quotient_mk_orbitRel_smul]; exact hw⟩
  have : MetrizableSpace X := IsEmbedding.subtypeVal.metrizableSpace
  have : MetrizableSpace (orbitRel.Quotient G X) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  let inc : EquivariantMap G X W := ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩
  let j : orbitRel.Quotient G X → C := fun q ↦ ⟨orbitSpaceMap inc inc.map_smul q, by
    induction q using Quotient.inductionOn with
    | h x => exact x.2⟩
  have hj : Continuous j := (continuous_orbitSpaceMap inc.continuous _).subtype_mk _
  have hall : ∀ q : orbitRel.Quotient G W, orbitStructure G q = OrbitType.mk K := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h w => exact htype w
  have hallX : ∀ q : orbitRel.Quotient G X, orbitStructure G q = OrbitType.mk K := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h x =>
      refine Eq.trans ?_ (htype (x : W))
      exact congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul x)
  obtain ⟨κ, hκG, hκ, hκ0⟩ := exists_covering_homotopy hG (fun U _ ↦ inferInstance) inc
    (k.comp ⟨fun q ↦ (j q.1, q.2), by fun_prop⟩) (fun q t ↦ (hall _).trans (hallX q).symm)
    (fun q ↦ hk0 (j q))
  have hκ' : ∀ (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ C) t,
      Quotient.mk (orbitRel G W) (κ (⟨w, hw⟩, t)) = k (⟨Quotient.mk _ w, hw⟩, t) :=
    fun w hw t ↦ hκ ⟨w, hw⟩ t
  have hpair : ∀ (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ C),
      (π ⟨Quotient.mk _ w, hw⟩, κ (⟨w, hw⟩, 1)) ∈ orbitsOver r S := fun w hw ↦
    ⟨hπ _, (hκ' w hw 1).trans (hk1 _)⟩
  have hκO : ∀ (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ D) t,
      Quotient.mk (orbitRel G W) (κ (⟨w, hDC hw⟩, t)) ∈ O := fun w hw t ↦ by
    rw [hκ' w (hDC hw)]
    exact hkO ⟨_, hDC hw⟩ hw t
  have hκG' : ∀ (a : G) (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ C)
      (hw' : Quotient.mk (orbitRel G W) (a • w) ∈ C) t,
      κ (⟨a • w, hw'⟩, t) = a • κ (⟨w, hw⟩, t) := fun a w hw _ t ↦ hκG a ⟨w, hw⟩ t
  have hsm : ∀ {E : Set (orbitRel.Quotient G W)} (a : G) {w : W},
      Quotient.mk (orbitRel G W) w ∈ E → Quotient.mk (orbitRel G W) (a • w) ∈ E :=
    fun a w h ↦ by rwa [quotient_mk_orbitRel_smul]
  -- the paths back to the start of the homotopy
  let γ : C(X × I, C(I, Z)) := ContinuousMap.curry
    ⟨fun q ↦ b (κ (q.1.1, projIcc 0 1 zero_le_one ((q.1.2 : ℝ) - q.2))),
      b.continuous.comp (κ.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_projIcc.comp (by fun_prop))))⟩
  have hγ : ∀ x t s, γ (x, t) s = b (κ (x, projIcc 0 1 zero_le_one ((t : ℝ) - s))) :=
    fun _ _ _ ↦ rfl
  have hγ0 : ∀ x t, γ (x, t) 0 = b (κ (x, t)) := fun x t ↦ by
    rw [hγ, Icc.coe_zero, sub_zero, projIcc_val]
  have hγt : ∀ x t, γ (x, t) t = b x := fun x t ↦ by
    rw [hγ, sub_self, projIcc_left]
    exact congrArg b (hκ0 x)
  have hγG : ∀ (a : G) x t, γ (a • x, t) = a • γ (x, t) := fun a x t ↦
    ContinuousMap.ext fun s ↦ by
      rw [hγ, hκG, hbG]
      rfl
  -- the lift over `C`
  let F₀ : X → mappingPathSub p := fun x ↦ ⟨(Φ (π (j (Quotient.mk _ x)), κ (x, 1)), γ (x, 1)),
    (hγ0 x 1).trans (hΦb _ (hpair x x.2)).symm⟩
  have hF₀c : Continuous F₀ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    exact hΦ.comp_continuous (((π.continuous.comp (hj.comp continuous_quotient_mk'))).prodMk
      (by fun_prop)) fun x ↦ hpair x x.2
  have hF₀G : ∀ (a : G) x, F₀ (a • x) = a • F₀ x := fun a x ↦ by
    refine Subtype.ext (Prod.ext ?_ (hγG a x 1))
    change Φ (π (j (Quotient.mk _ (a • x))), κ (a • x, 1)) = a • Φ _
    rw [quotient_mk_orbitRel_smul, hκG]
    exact hΦG a _ _ (hpair x x.2)
  let F : W → E := fun w ↦ if hw : Quotient.mk (orbitRel G W) w ∈ C then
    Λ (F₀ ⟨w, hw⟩) 1 else g w
  have hF : ∀ (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ C), F w = Λ (F₀ ⟨w, hw⟩) 1 :=
    fun w hw ↦ dite_eq_left hw
  -- the homotopy over `D`
  let XD : Set (W × I) := (Quotient.mk (orbitRel G W) ⁻¹' D) ×ˢ univ
  let H₀ : XD → mappingPathSub p := fun q ↦
    ⟨(g (κ (⟨q.1.1, hDC q.2.1⟩, q.1.2)), γ (⟨q.1.1, hDC q.2.1⟩, q.1.2)),
      (hγ0 _ _).trans (hgb _ (hκO _ q.2.1 _)).symm⟩
  have hH₀c : Continuous H₀ := by
    have h1 : Continuous fun q : XD ↦ ((⟨q.1.1, hDC q.2.1⟩, q.1.2) : X × I) :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact Continuous.subtype_mk ((hg.comp_continuous (κ.continuous.comp h1) fun q ↦
      hκO q.1.1 q.2.1 q.1.2).prodMk (γ.continuous.comp h1)) _
  let H : W × I → E := fun q ↦ if hw : q ∈ XD then Λ (H₀ ⟨q, hw⟩) q.2 else g q.1
  have hH : ∀ (w : W) (hw : Quotient.mk (orbitRel G W) w ∈ D) t,
      H (w, t) = Λ (H₀ ⟨(w, t), hw, mem_univ t⟩) t := fun w hw t ↦ dite_eq_left _
  have hsm : ∀ {E : Set (orbitRel.Quotient G W)} (a : G) {w : W},
      Quotient.mk (orbitRel G W) w ∈ E → Quotient.mk (orbitRel G W) (a • w) ∈ E :=
    fun a w h ↦ by rwa [quotient_mk_orbitRel_smul]
  refine ⟨F, H, ?_, fun a w hw ↦ ?_, fun w hw ↦ ?_, ?_, fun a w t hw ↦ ?_, fun w t hw ↦ ?_,
    fun w hw ↦ ⟨?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (Quotient.mk (orbitRel G W) ⁻¹' C).domRestrict F = fun x : X ↦ Λ (F₀ x) 1 :=
      funext fun x ↦ hF x x.2
    rw [this]
    exact (Λ.continuous.comp hF₀c).eval continuous_const
  · rw [hF _ (hsm a hw), hF _ hw]
    exact (congrArg (fun z ↦ Λ z 1) (hF₀G a ⟨w, hw⟩)).trans
      (congrArg (fun z : C(I, E) ↦ z 1) (Λ.map_smul a (F₀ ⟨w, hw⟩)))
  · rw [hF _ hw, (hΛ _).2]
    exact hγt ⟨w, hw⟩ 1
  · rw [continuousOn_iff_continuous_domRestrict]
    have : XD.domRestrict H = fun q ↦ Λ (H₀ q) q.1.2 := funext fun q ↦ hH q.1.1 q.2.1 q.1.2
    rw [this]
    exact (Λ.continuous.comp hH₀c).eval (by fun_prop)
  · rw [hH _ (hsm a hw), hH _ hw]
    have : H₀ ⟨(a • w, t), hsm a hw, mem_univ t⟩ = a • H₀ ⟨(w, t), hw, mem_univ t⟩ := by
      refine Subtype.ext (Prod.ext ?_ (hγG a ⟨w, hDC hw⟩ t))
      change g _ = a • g _
      rw [hκG' a w (hDC hw)]
      exact hgG a _ (hκO w hw t)
    exact (congrArg (fun z ↦ Λ z t) this).trans
      (congrArg (fun z : C(I, E) ↦ z t) (Λ.map_smul a _))
  · rw [hH _ hw, (hΛ _).2]
    exact hγt ⟨w, hDC hw⟩ t
  · rw [hH w hw, (hΛ _).1]
    exact congrArg g (hκ0 ⟨w, hDC hw⟩)
  · rw [hH w hw, hF w (hDC hw)]
    refine congrArg (fun z ↦ Λ z 1) (Subtype.ext (Prod.ext ?_ rfl))
    obtain ⟨σ, hσ, hpσ, hσO⟩ := hSO ⟨_, hDC hw⟩ hw
    exact (hΦg (x := (π ⟨_, hDC hw⟩, κ (⟨w, hDC hw⟩, 1)))
      ⟨mem_simplexUnion.2 ⟨σ, ⟨hσ, hσO⟩, hpσ⟩, (hpair w (hDC hw)).2⟩).symm

/-- For a closed invariant subspace `A` of a metrizable `G`-space, `G` compact, there is an
invariant function with values in `[0,1]` which vanishes exactly on `A`. -/
theorem exists_invariant_zeroSet {M : Type*} [TopologicalSpace M] [MetrizableSpace M]
    [IsTopologicalGroup G] [MulAction G M] [ContinuousSMul G M] {A : SubMulAction G M}
    (hA : IsClosed (A : Set M)) :
    ∃ τ : C(M, I), (∀ (g : G) x, τ (g • x) = τ x) ∧ ∀ x, τ x = 0 ↔ x ∈ A := by
  classical
  rcases (A : Set M).eq_empty_or_nonempty with h0 | hne
  · exact ⟨ContinuousMap.const _ 1, fun _ _ ↦ rfl, fun x ↦ iff_of_false one_ne_zero
      fun hx ↦ h0.subset hx⟩
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  let _ := metrizableSpaceMetric (orbitRel.Quotient G M)
  let q : M → orbitRel.Quotient G M := Quotient.mk (orbitRel G M)
  have hq : Continuous q := continuous_quotient_mk'
  have hqA : ∀ x, q x ∈ q '' A ↔ x ∈ A := fun x ↦ by
    refine ⟨?_, fun h ↦ ⟨x, h, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hyx
    exact (by simpa using A.smul_mem g⁻¹ hy)
  have hcl : IsClosed (q '' A) := by
    rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
    convert hA using 1
    exact ext hqA
  refine ⟨⟨fun x ↦ projIcc 0 1 zero_le_one (Metric.infDist (q x) (q '' A)),
    continuous_projIcc.comp ((Metric.continuous_infDist_pt _).comp hq)⟩, fun g x ↦ ?_, fun x ↦ ?_⟩
  · exact congrArg (fun z ↦ projIcc 0 1 zero_le_one (Metric.infDist z (q '' A)))
      (quotient_mk_orbitRel_smul g x)
  · rw [← hqA, hcl.mem_iff_infDist_zero (hne.image q)]
    refine (projIcc_eq_left zero_lt_one).trans ⟨fun h ↦ le_antisymm h Metric.infDist_nonneg, ?_⟩
    exact fun h ↦ h.le

/-- **Equivariant lifts near a subspace.** Let `(M, A)` be a pair of `G`-ENRs with `A` closed,
`b : M → Z` equivariant and `p : E → Z` a `G`-map with an equivariant lifting function. An
equivariant lift of `b` on `A` extends to an equivariant lift on an invariant open neighbourhood of
`A`. -/
theorem IsGENR.exists_lift_near (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hΛ : ∀ z, Λ z 0 = z.1.1 ∧ ∀ t, p (Λ z t) = z.1.2 t)
    {M : Type v} [TopologicalSpace M] [MulAction G M] (hM : IsGENR G M)
    (A : SubMulAction G M) (hA : IsClosed (A : Set M)) (hAG : IsGENR G A)
    (b : C(M, Z)) (hbG : ∀ (a : G) x, b (a • x) = a • b x) {f : M → E} (hf : ContinuousOn f A)
    (hfG : ∀ (g : G), ∀ x ∈ A, f (g • x) = g • f x) (hfb : ∀ x ∈ A, p (f x) = b x) :
    ∃ (V : Set M) (f' : M → E), IsOpen V ∧ (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ (A : Set M) ⊆ V ∧
      ContinuousOn f' V ∧ (∀ (g : G), ∀ x ∈ V, f' (g • x) = g • f' x) ∧
      (∀ x ∈ V, p (f' x) = b x) ∧ EqOn f' f A := by
  classical
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  obtain ⟨V, h, hV, hVG, hAV, hh, -, hh0, hh1, hhA, hhG⟩ := hM.exists_deformation_near hG A hA hAG
    isOpen_univ (fun _ _ _ ↦ mem_univ _) (subset_univ _)
  obtain ⟨τ, hτG, hτ⟩ := exists_invariant_zeroSet hA
  let θ : M × I → I := fun q ↦ projIcc 0 1 zero_le_one (1 - (q.2 : ℝ) / τ q.1)
  -- the path from `b (h (x, 1))` to `b x`, run through in the time `τ x`
  have hγc : ContinuousOn (fun q : M × I ↦ b (h (q.1, θ q))) (V ×ˢ univ) := by
    rintro ⟨x, s⟩ ⟨hx, -⟩
    refine ContinuousAt.continuousWithinAt (b.continuous.continuousAt.comp ?_)
    have hhat : ∀ t, ContinuousAt h (x, t) := fun t ↦
      hh.continuousAt ((hV.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
    by_cases hxA : x ∈ A
    · change Tendsto (fun q : M × I ↦ h (q.1, θ q)) (𝓝 (x, s)) (𝓝 (h (x, θ (x, s))))
      rw [hhA x hxA]
      intro U hU
      have h1 : ∀ᶠ y in 𝓝 x, ∀ t ∈ (univ : Set I), h (y, t) ∈ U := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ ↦ ?_
        exact (hhat t).eventually_mem (by rwa [hhA x hxA])
      exact (continuous_fst.continuousAt.eventually h1).mono fun q hq ↦ hq _ (mem_univ _)
    · refine ContinuousAt.comp (f := fun q : M × I ↦ (q.1, θ q)) (hhat _) ?_
      refine continuousAt_fst.prodMk (continuous_projIcc.continuousAt.comp ?_)
      refine continuousAt_const.sub (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      exact fun h0 ↦ hxA ((hτ x).1 (Subtype.ext h0))
  let γ : C(V, C(I, Z)) := ContinuousMap.curry
    ⟨fun q ↦ b (h (q.1, θ (q.1, q.2))), hγc.comp_continuous
      (f := fun q : V × I ↦ ((q.1 : M), q.2)) (by fun_prop) fun q ↦ ⟨q.1.2, mem_univ _⟩⟩
  have hγ : ∀ x s, γ x s = b (h (x, θ (x, s))) := fun _ _ ↦ rfl
  let f₀ : V → mappingPathSub p := fun x ↦ ⟨(f (h (x, 1)), γ x), by
    change γ x 0 = p (f (h (x, 1)))
    rw [hγ, hfb _ (hh1 x x.2)]
    simp only [θ, Icc.coe_zero, zero_div, sub_zero, projIcc_right]
    rfl⟩
  have hf₀c : Continuous f₀ := Continuous.subtype_mk ((hf.comp_continuous
    (hh.comp_continuous (by fun_prop) fun x : V ↦ ⟨x.2, mem_univ _⟩) fun x ↦ hh1 x x.2).prodMk
      γ.continuous) _
  let f' : M → E := fun x ↦ if hx : x ∈ V then Λ (f₀ ⟨x, hx⟩) (τ x) else f x
  have hf' : ∀ x (hx : x ∈ V), f' x = Λ (f₀ ⟨x, hx⟩) (τ x) := fun x hx ↦ dite_eq_left hx
  refine ⟨V, f', hV, hVG, hAV, ?_, fun g x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : V.domRestrict f' = fun x : V ↦ Λ (f₀ x) (τ x) := funext fun x ↦ hf' x x.2
    rw [this]
    exact (Λ.continuous.comp hf₀c).eval (by fun_prop)
  · rw [hf' _ (hVG g x hx), hf' x hx, hτG]
    have : f₀ ⟨g • x, hVG g x hx⟩ = g • f₀ ⟨x, hx⟩ := by
      refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s ↦ ?_))
      · change f (h (g • x, 1)) = g • f (h (x, 1))
        rw [hhG g x hx, hfG g _ (hh1 x hx)]
      · change b (h (g • x, θ (g • x, s))) = g • b (h (x, θ (x, s)))
        rw [hhG g x hx, hbG]
        simp only [θ, hτG]
    exact (congrArg (fun z ↦ Λ z (τ x)) this).trans
      (congrArg (fun z : C(I, E) ↦ z (τ x)) (Λ.map_smul g _))
  · rw [hf' x hx, (hΛ _).2]
    change b (h (x, θ (x, τ x))) = b x
    by_cases hxA : x ∈ A
    · rw [hhA x hxA]
    · have h0 : ((τ x : I) : ℝ) ≠ 0 := fun h0 ↦ hxA ((hτ x).1 (Subtype.ext h0))
      simp only [θ, div_self h0, sub_self, projIcc_left]
      exact congrArg b (hh0 x hx)
  · rw [hf' x (hAV hx), (hτ x).2 hx, (hΛ _).1]
    exact congrArg f (hhA x hx 1)

/-- **Extension of lifts over one orbit type.** Let `M` be a compact `G`-ENR for a compact Lie group
`G`, and `A` a closed invariant subspace which is a `G`-ENR, such that all points of `M ∖ A` have
type `G/K` and `dim (M ∖ A)/G ≤ n`. Let `p : E → Z` be a `G`-map with an equivariant lifting
function such that `p^K` has the strict disk lifting property in dimensions at most `n`. Then every
equivariant lift on `A` of an equivariant map `b : M → Z` extends to an equivariant lift on `M`. -/
theorem IsGENR.exists_lift_of_oneType (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hΛ : ∀ z, Λ z 0 = z.1.1 ∧ ∀ t, p (Λ z t) = z.1.2 t)
    {M : Type v} [TopologicalSpace M] [CompactSpace M] [MulAction G M] (hM : IsGENR G M)
    (A : SubMulAction G M) (hA : IsClosed (A : Set M)) (hAG : IsGENR G A)
    (htype : ∀ x ∉ A, orbitTypeOf G x = OrbitType.mk K) {n : ℕ}
    (hn : HasCoveringDimLE (Quotient.mk (orbitRel G M) '' (A : Set M)ᶜ :
      Set (orbitRel.Quotient G M)) n)
    (hpK : ∀ q ≤ n, HasStrictDiskLifting (fixedSetMap p.toContinuousMap p.map_smul K) q)
    (b : C(M, Z)) (hbG : ∀ (a : G) x, b (a • x) = a • b x) {f : M → E} (hf : ContinuousOn f A)
    (hfG : ∀ (g : G), ∀ x ∈ A, f (g • x) = g • f x) (hfb : ∀ x ∈ A, p (f x) = b x) :
    ∃ F : C(M, E), (∀ (g : G) x, F (g • x) = g • F x) ∧ EqOn F f A ∧ ∀ x, p (F x) = b x := by
  classical
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  -- extension to a neighbourhood
  obtain ⟨V, f', hV, hVG, hAV, hf', hf'G, hf'b, hf'A⟩ :=
    hM.exists_lift_near hG hΛ A hA hAG b hbG hf hfG hfb
  obtain ⟨u, huG, hu1, hu0⟩ := exists_invariant_cutoff hA (fun g x hx ↦ A.smul_mem g hx) hV hAV
  have huV : ∀ x, 0 < (u x : ℝ) → x ∈ V := fun x hx ↦ by
    by_contra h
    rw [hu0 x h] at hx
    exact lt_irrefl _ hx
  -- the open stratum
  let W : SubMulAction G M := ⟨(A : Set M)ᶜ, fun g x hx h ↦ hx (by
    simpa using A.smul_mem g⁻¹ h)⟩
  have hWo : IsOpen (W : Set M) := hA.isOpen_compl
  have hWG : IsGENR G W := hM.of_isOpen hG W hWo
  have hWA : ∀ x, (u x : ℝ) < 1 → x ∈ W := fun x hx hxA ↦ by
    rw [hu1 x hxA] at hx
    exact lt_irrefl _ hx
  let q : W → orbitRel.Quotient G W := Quotient.mk (orbitRel G W)
  have hq : Continuous q := continuous_quotient_mk'
  let v : orbitRel.Quotient G W → ℝ := Quotient.lift (fun w : W ↦ (u w : ℝ)) (by
    rintro _ w ⟨g, rfl⟩
    exact congrArg Subtype.val (huG g w))
  have hv : Continuous v := (continuous_subtype_val.comp
    (u.continuous.comp continuous_subtype_val)).quotient_lift _
  have hvq : ∀ w : W, v (q w) = u w := fun _ ↦ rfl
  let C : Set (orbitRel.Quotient G W) := {z | v z ≤ 3 / 4}
  let D : Set (orbitRel.Quotient G W) := {z | 1 / 2 ≤ v z ∧ v z ≤ 3 / 4}
  let O : Set (orbitRel.Quotient G W) := {z | 0 < v z}
  have hC : IsCompact C := by
    have h1 : IsCompact {x : M | (u x : ℝ) ≤ 3 / 4} :=
      (isClosed_le (by fun_prop) continuous_const).isCompact
    have h2 : IsCompact {w : W | (u w : ℝ) ≤ 3 / 4} := by
      rw [IsEmbedding.subtypeVal.isCompact_iff]
      convert h1 using 1
      ext x
      refine ⟨?_, fun hx ↦ ⟨⟨x, hWA x (lt_of_le_of_lt hx (by norm_num))⟩, hx, rfl⟩⟩
      rintro ⟨w, hw, rfl⟩
      exact hw
    convert h2.image hq using 1
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := Quotient.exists_rep z
      exact ⟨w, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw
  have hdim : HasCoveringDimLE C n := by
    have h1 := isEmbedding_orbitSpaceMap_subtype W
    have h2 : ∀ z, orbitSpaceMap ((↑) : W → M) (fun g s => SubMulAction.val_smul g s) z ∈
        (Quotient.mk (orbitRel G M) '' (A : Set M)ᶜ : Set (orbitRel.Quotient G M)) := fun z ↦ by
      induction z using Quotient.inductionOn with
      | h w => exact ⟨w, w.2, rfl⟩
    have h3 : IsEmbedding fun z : C ↦ (⟨_, h2 z⟩ :
        (Quotient.mk (orbitRel G M) '' (A : Set M)ᶜ : Set (orbitRel.Quotient G M))) :=
      (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 (h1.comp IsEmbedding.subtypeVal)
    have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
    exact h3.hasCoveringDimLE hn
  obtain ⟨F₁, H, hF₁, hF₁G, hF₁b, hH, hHG, hHb, hH01⟩ := hWG.exists_lift_homotopic_over hG hΛ
    (K := K) (fun w ↦ (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul w)).trans
      (htype w w.2)) hC hdim (D := D) (O := O)
    ((isClosed_le continuous_const hv).inter (isClosed_le hv continuous_const))
    (fun z hz ↦ hz.2) (isOpen_lt continuous_const hv)
    (fun z hz ↦ lt_of_lt_of_le (by norm_num) hz.1) hpK
    ⟨fun w ↦ b w, by fun_prop⟩ (fun a w ↦ hbG a w) (g := fun w ↦ f' w)
    (hf'.comp continuous_subtype_val.continuousOn fun w hw ↦ huV w hw)
    (fun a w hw ↦ hf'G a w (huV w hw)) fun w hw ↦ hf'b w (huV w hw)
  -- the pieces
  let L : M → E := fun x ↦
    if h1 : (u x : ℝ) ≤ 1 / 2 then F₁ ⟨x, hWA x (lt_of_le_of_lt h1 (by norm_num))⟩
    else if h2 : (u x : ℝ) ≤ 3 / 4 then
      H (⟨x, hWA x (lt_of_le_of_lt h2 (by norm_num))⟩, projIcc 0 1 zero_le_one (3 - 4 * (u x : ℝ)))
    else f' x
  have hL1 : ∀ x (h1 : (u x : ℝ) ≤ 1 / 2), L x = F₁ ⟨x, hWA x (lt_of_le_of_lt h1 (by norm_num))⟩ :=
    fun x h1 ↦ dite_eq_left h1
  have hL2 : ∀ x, 1 / 2 ≤ (u x : ℝ) → ∀ h2 : (u x : ℝ) ≤ 3 / 4,
      L x = H (⟨x, hWA x (lt_of_le_of_lt h2 (by norm_num))⟩,
        projIcc 0 1 zero_le_one (3 - 4 * (u x : ℝ))) := fun x h1 h2 ↦ by
    rcases h1.eq_or_lt with h | h
    · have e : 3 - 4 * (u x : ℝ) = 1 := by linarith
      rw [hL1 x h.ge, e, projIcc_right]
      exact (hH01 ⟨x, hWA x (lt_of_le_of_lt h2 (by norm_num))⟩ ⟨h1, h2⟩).2.symm
    · exact (dite_eq_right (not_le.2 h)).trans (dite_eq_left h2)
  have hL3 : ∀ x, 3 / 4 ≤ (u x : ℝ) → L x = f' x := fun x h1 ↦ by
    rcases h1.eq_or_lt with h | h
    · have e : 3 - 4 * (u x : ℝ) = 0 := by linarith
      rw [hL2 x (by rw [← h]; norm_num) h.ge, e, projIcc_left]
      exact (hH01 ⟨x, hWA x (by rw [← h]; norm_num)⟩
        ⟨by change 1 / 2 ≤ (u x : ℝ); rw [← h]; norm_num, h.ge⟩).1
    · exact (dite_eq_right (by linarith)).trans (dite_eq_right (not_le.2 h))
  have hcu : Continuous fun x ↦ (u x : ℝ) := by fun_prop
  have c1 : IsClosed {x | (u x : ℝ) ≤ 1 / 2} := isClosed_le hcu continuous_const
  have c2 : IsClosed {x | 1 / 2 ≤ (u x : ℝ) ∧ (u x : ℝ) ≤ 3 / 4} :=
    (isClosed_le continuous_const hcu).inter (isClosed_le hcu continuous_const)
  have c3 : IsClosed {x | 3 / 4 ≤ (u x : ℝ)} := isClosed_le continuous_const hcu
  have hL : Continuous L := by
    have k1 : ContinuousOn L {x | (u x : ℝ) ≤ 1 / 2} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : {x | (u x : ℝ) ≤ 1 / 2}.domRestrict L = fun x : {x : M | (u x : ℝ) ≤ 1 / 2} ↦
          F₁ ⟨x, hWA x (lt_of_le_of_lt x.2 (by norm_num))⟩ := funext fun x ↦ hL1 x x.2
      rw [this]
      exact hF₁.comp_continuous (continuous_subtype_val.subtype_mk _) fun x ↦
        x.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    have k2 : ContinuousOn L {x | 1 / 2 ≤ (u x : ℝ) ∧ (u x : ℝ) ≤ 3 / 4} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : {x | 1 / 2 ≤ (u x : ℝ) ∧ (u x : ℝ) ≤ 3 / 4}.domRestrict L =
          fun x : {x : M | 1 / 2 ≤ (u x : ℝ) ∧ (u x : ℝ) ≤ 3 / 4} ↦
          H (⟨x, hWA x (lt_of_le_of_lt x.2.2 (by norm_num))⟩,
            projIcc 0 1 zero_le_one (3 - 4 * (u x : ℝ))) := funext fun x ↦ hL2 x x.2.1 x.2.2
      rw [this]
      exact hH.comp_continuous ((continuous_subtype_val.subtype_mk _).prodMk
        (continuous_projIcc.comp (by fun_prop))) fun x ↦ ⟨x.2, mem_univ _⟩
    have k3 : ContinuousOn L {x | 3 / 4 ≤ (u x : ℝ)} :=
      (hf'.mono fun x hx ↦ huV x (lt_of_lt_of_le (by norm_num) hx)).congr hL3
    have := (k1.union_of_isClosed (k2.union_of_isClosed k3 c2 c3) c1 (c2.union c3))
    rw [← continuousOn_univ]
    refine this.mono fun x _ ↦ ?_
    rcases le_total (u x : ℝ) (1 / 2) with h | h
    · exact Or.inl h
    · rcases le_total (u x : ℝ) (3 / 4) with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr h')
  refine ⟨⟨L, hL⟩, fun g x ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · change L (g • x) = g • L x
    have hug : (u (g • x) : ℝ) = u x := congrArg Subtype.val (huG g x)
    rcases le_total (u x : ℝ) (1 / 2) with h | h
    · rw [hL1 _ (hug.trans_le h), hL1 x h]
      exact hF₁G g ⟨x, hWA x (lt_of_le_of_lt h (by norm_num))⟩
        (h.trans (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4))
    · rcases le_total (u x : ℝ) (3 / 4) with h' | h'
      · have e : 3 - 4 * (u (g • x) : ℝ) = 3 - 4 * (u x : ℝ) := by rw [hug]
        rw [hL2 _ (h.trans_eq hug.symm) (hug.trans_le h'), hL2 x h h', e]
        exact hHG g ⟨x, hWA x (lt_of_le_of_lt h' (by norm_num))⟩ _ ⟨h, h'⟩
      · rw [hL3 _ (h'.trans_eq hug.symm), hL3 x h']
        exact hf'G g x (huV x (lt_of_lt_of_le (by norm_num) h'))
  · refine (hL3 x ?_).trans (hf'A hx)
    rw [hu1 x hx]
    norm_num
  · change p (L x) = b x
    rcases le_total (u x : ℝ) (1 / 2) with h | h
    · rw [hL1 x h]
      exact hF₁b _ (h.trans (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4))
    · rcases le_total (u x : ℝ) (3 / 4) with h' | h'
      · rw [hL2 x h h']
        exact hHb _ _ ⟨h, h'⟩
      · rw [hL3 x h']
        exact hf'b x (huV x (lt_of_lt_of_le (by norm_num) h'))

end TopComb
