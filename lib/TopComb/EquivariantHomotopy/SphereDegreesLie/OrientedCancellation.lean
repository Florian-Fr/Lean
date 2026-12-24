module

public import TopComb.BurnsideRingLie.TorusExtensions
public import TopComb.EquivariantHomotopy.DegreeCongruences.TrivialSummands
public import TopComb.EquivariantHomotopy.SphereDegreesLie.Congruences
public import TopComb.EquivariantHopf.OrientedEquivalences.Cancellation

/-!
# Oriented homotopy equivalences of representation spheres of compact Lie groups

* `TopComb.UnitaryRep.fixedDegree_mul_eq_of_isTorusExtension`: let `K ⊴ L` be subgroups of `G` such
  that `L/K` is a torus. The degrees of two `G`-maps `f, f' : S(V) → S(W)` satisfy
  `d(f^K) d(f'^L) = d(f'^K) d(f^L)`. There is no condition on the dimensions.
* `TopComb.UnitaryRep.exists_sign_of_isTorusExtension`: if the dimensions of the fixed spaces of `V`
  and `W` are equal, then `d(f^K) = ± d(f^L)`, and the sign does not depend on `f`.
* `TopComb.UnitaryRep.weylCoefficient_sumRep`: the coefficients `n(H, K)` of the congruences for
  `(V ⊕ U, W ⊕ U)` and for `(V, W)` are equal.
* `TopComb.UnitaryRep.exists_oriented_of_sum_of_lie`: if there is a `G`-map
  `f : S(V ⊕ U) → S(W ⊕ U)` such that all `f^H` have degree one, then there is such a map
  `S(V) → S(W)`.
* `TopComb.UnitaryRep.exists_oriented_symm_of_lie`: the existence of a `G`-map `S(V) → S(W)` such
  that all `f^H` have degree one is a symmetric relation.

See T. tom Dieck, *Transformation Groups*, II (5.19), Exercise 2, p. 139. For finite groups see
`TopComb.UnitaryRep.exists_oriented_of_sum`, and for tori
`TopComb.UnitaryRep.exists_degree_one_of_sum`.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction Topology

namespace TopComb.UnitaryRep

open BurnsideRing ExteriorCharacters

/-! ### Degrees and extensions by tori -/

section Torus

variable {r : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : (Fin r → Circle) →* (V ≃ₗᵢ[ℂ] V)} {σ : (Fin r → Circle) →* (W ≃ₗᵢ[ℂ] W)}

/-- **Two maps between representation spheres of a torus** `T`: `d(f) d(f'^T) = d(f') d(f^T)`. The
quotient `d(f) / d(f^T)` depends only on the representations. -/
theorem degree_mul_fixedDegree_top_eq (hρ : ∀ v, Continuous fun z ↦ ρ z v)
    (hσ : ∀ w, Continuous fun z ↦ σ z w)
    (f f' : EquivariantMap (Fin r → Circle) (Sphere ρ) (Sphere σ)) :
    degree f * fixedDegree f' ⊤ = degree f' * fixedDegree f ⊤ := by
  by_cases hd : finrank ℂ V = finrank ℂ W
  swap
  · have h0 (f : EquivariantMap (Fin r → Circle) (Sphere ρ) (Sphere σ)) : degree f = 0 :=
      RadialMap.complexDegree_of_finrank_ne (Ne.symm hd) _
    rw [h0, h0, zero_mul, zero_mul]
  by_cases hT : finrank ℂ (fixed ρ ⊤) = finrank ℂ (fixed σ ⊤)
  swap
  · have h0 (f : EquivariantMap (Fin r → Circle) (Sphere ρ) (Sphere σ)) : fixedDegree f ⊤ = 0 := by
      by_contra h
      exact hT (finrank_fixed_eq_of_fixedDegree_ne_zero h)
    rw [h0, h0, mul_zero, mul_zero]
  obtain ⟨b, χ, hb⟩ := exists_characterBasis hρ rfl
  obtain ⟨c, ψ, hc⟩ := exists_characterBasis hσ rfl
  obtain ⟨x, hx⟩ := exists_powerCircle_ne_one (Sum.elim χ ψ) (by
    rintro (i | i)
    · exact character_ne_one hb i
    · exact character_ne_one hc i)
  have hV := fixed_powerCircle_eq hb fun i ↦ hx (Sum.inl i)
  have hW := fixed_powerCircle_eq hc fun i ↦ hx (Sum.inr i)
  have hT' : finrank ℂ (fixed (ρ.comp (powerCircle r x)) ⊤) =
      finrank ℂ (fixed (σ.comp (powerCircle r x)) ⊤) := by rw [hV, hW, hT]
  have hm : finrank ℂ (moved (σ.comp (powerCircle r x))) =
      finrank ℂ (moved (ρ.comp (powerCircle r x))) := by
    have h1 := (fixed (ρ.comp (powerCircle r x)) ⊤).finrank_add_finrank_orthogonal
    have h2 := (fixed (σ.comp (powerCircle r x)) ⊤).finrank_add_finrank_orthogonal
    change _ + finrank ℂ (moved (ρ.comp (powerCircle r x))) = _ at h1
    change _ + finrank ℂ (moved (σ.comp (powerCircle r x))) = _ at h2
    omega
  obtain ⟨b', k, hb'⟩ := exists_isWeightBasis (ρ := ρ.comp (powerCircle r x))
    (fun v ↦ (hρ v).comp (continuous_powerCircle r x)) rfl
  obtain ⟨c', l, hc'⟩ := exists_isWeightBasis (ρ := σ.comp (powerCircle r x))
    (fun v ↦ (hσ v).comp (continuous_powerCircle r x)) hm
  have key (f : EquivariantMap (Fin r → Circle) (Sphere ρ) (Sphere σ)) :
      degree f * ∏ i, k i = fixedDegree f ⊤ * ∏ i, l i := by
    have h := degree_mul_prod_weights hT' hb' hc' (pullback (powerCircle r x) f)
    rwa [degree_pullback, fixedDegree_pullback _ _ hV hW] at h
  have hk : ∏ i, k i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hb'.ne_zero i
  refine mul_right_cancel₀ hk ?_
  linear_combination fixedDegree f' ⊤ * key f - fixedDegree f ⊤ * key f'

end Torus

section Extension

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- If `L/K` is a torus in the sense of `TopComb.IsTorusExtension` and `L` is compact, then `L/K` is
topologically isomorphic to a torus. -/
theorem _root_.TopComb.IsTorusExtension.exists_continuousMulEquiv {K L : Subgroup G}
    [(K.subgroupOf L).Normal] (h : IsTorusExtension K L) (hL : IsCompact (L : Set G)) :
    ∃ r : ℕ, Nonempty ((Fin r → Circle) ≃ₜ* L ⧸ K.subgroupOf L) := by
  obtain ⟨-, r, π, hπ, hs, hk⟩ := h
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  let q : L ⧸ K.subgroupOf L →* (Fin r → Circle) :=
    QuotientGroup.lift _ π fun g hg ↦ by rwa [← hk, MonoidHom.mem_ker] at hg
  have hq : Continuous q := QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hπ
  have hb : Function.Bijective q := by
    refine ⟨(injective_iff_map_eq_one q).2 ?_, fun t ↦ ?_⟩
    · rintro ⟨g⟩ hg
      refine (QuotientGroup.eq_one_iff g).2 ?_
      rw [← hk]
      exact hg
    · obtain ⟨g, hg⟩ := hs t
      exact ⟨QuotientGroup.mk g, hg⟩
  let e : L ⧸ K.subgroupOf L ≃* (Fin r → Circle) := MulEquiv.ofBijective q hb
  have he : Continuous e.symm := (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hq).symm.2
  exact ⟨r, ⟨{ e.symm with continuous_toFun := he, continuous_invFun := hq }⟩⟩

/-- **Degrees and extensions by tori.** Let `K ⊴ L` be subgroups of `G` such that `L` is compact and
`L/K` is a torus. Then `d(f^K) d(f'^L) = d(f'^K) d(f^L)` for `G`-maps `f, f' : S(V) → S(W)`. -/
theorem fixedDegree_mul_eq_of_isTorusExtension (hρ : ∀ v, Continuous fun g ↦ ρ g v)
    (hσ : ∀ w, Continuous fun g ↦ σ g w) {K L : Subgroup G} (h : IsTorusExtension K L)
    (hL : IsCompact (L : Set G)) (f f' : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    fixedDegree f K * fixedDegree f' L = fixedDegree f' K * fixedDegree f L := by
  have : (K.subgroupOf L).Normal := by
    obtain ⟨-, _, π, -, -, hk⟩ := h
    exact hk ▸ inferInstance
  obtain ⟨r, ⟨e⟩⟩ := h.exists_continuousMulEquiv hL
  have hKL := h.1
  let c := e.toMulEquiv.toMonoidHom
  have hsurj : (⊤ : Subgroup (Fin r → Circle)).map c = ⊤ :=
    Subgroup.map_top_of_surjective _ e.surjective
  have key := degree_mul_fixedDegree_top_eq
    (fun v ↦ (continuous_quotientRep_apply hρ hKL v).comp e.continuous)
    (fun v ↦ (continuous_quotientRep_apply hσ hKL v).comp e.continuous)
    (pullback c (quotientMap hKL f)) (pullback c (quotientMap hKL f'))
  have htop (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
      fixedDegree (pullback c (quotientMap hKL f)) ⊤ = fixedDegree f L := by
    rw [fixedDegree_pullback c _ (L := ⊤) (by rw [fixed_comp, hsurj]) (by rw [fixed_comp, hsurj]),
      fixedDegree_quotientMap, preimageSubgroup_top]
  rw [degree_pullback, degree_pullback, degree_quotientMap, degree_quotientMap, htop, htop] at key
  exact key

/-- **The sign for an extension by a torus** (tom Dieck, *Transformation Groups*, p. 137). Let `G`
be a compact group and `K ⊴ L` closed subgroups such that `L/K` is a torus, and let
`dim V^H = dim W^H` for the closed subgroups `H`. Then there is a sign `ε` with
`d(f^K) = ε d(f^L)` for all `G`-maps `f : S(V) → S(W)`. -/
theorem exists_sign_of_isTorusExtension [CompactSpace G] (hρ : ∀ v, Continuous fun g ↦ ρ g v)
    (hσ : ∀ w, Continuous fun g ↦ σ g w)
    (hd : ∀ H : Subgroup G, IsClosed (H : Set G) → finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    {K L : Subgroup G} (h : IsTorusExtension K L) (hK : IsClosed (K : Set G))
    (hL : IsClosed (L : Set G)) :
    ∃ ε : ℤˣ, ∀ f : EquivariantMap G (Sphere ρ) (Sphere σ), fixedDegree f K =
      ε * fixedDegree f L := by
  have : (K.subgroupOf L).Normal := by
    obtain ⟨-, _, π, -, -, hk⟩ := h
    exact hk ▸ inferInstance
  obtain ⟨r, ⟨e⟩⟩ := h.exists_continuousMulEquiv hL.isCompact
  have habs (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
      (fixedDegree f K).natAbs = (fixedDegree f L).natAbs :=
    natAbs_fixedDegree_eq_of_torus_quotient hρ hσ h.1 hK hL e (fun H hH _ _ ↦ hd H hH) f
  by_cases h0 : ∀ f : EquivariantMap G (Sphere ρ) (Sphere σ), fixedDegree f L = 0
  · exact ⟨1, fun f ↦ by rw [h0, mul_zero, ← Int.natAbs_eq_zero, habs, h0, Int.natAbs_zero]⟩
  · push Not at h0
    obtain ⟨f₀, hf₀⟩ := h0
    obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, fixedDegree f₀ K = ε * fixedDegree f₀ L := by
      rcases Int.natAbs_eq_natAbs_iff.1 (habs f₀) with h1 | h1
      · exact ⟨1, by rw [h1, Units.val_one, one_mul]⟩
      · exact ⟨-1, by rw [h1, Units.val_neg, Units.val_one, neg_one_mul]⟩
    refine ⟨ε, fun f ↦ mul_right_cancel₀ hf₀ ?_⟩
    rw [fixedDegree_mul_eq_of_isTorusExtension hρ hσ h hL.isCompact f f₀, hε]
    ring

end Extension

/-! ### The coefficients for a direct sum -/

section Coefficients

variable {G : Type*} [Group G] {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]

/-- The numbers `λ₋₁(V_C)(g)` are multiplicative for direct sums. -/
theorem value_sumRep [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (τ : G →* (U ≃ₗᵢ[ℂ] U)) (g : G) :
    value (contRep (sumRep ρ τ)) g = value (contRep ρ) g * value (contRep τ) g := by
  obtain ⟨q, hq, hv⟩ := exists_polynomial_value ρ g
  obtain ⟨q', hq', hv'⟩ := exists_polynomial_value τ g
  rw [hv, hv', ← Polynomial.eval_mul]
  refine value_contRep_eq (sumRep ρ τ) g (q * q') fun t ↦ ?_
  rw [det_sumRep, hq, hq', finrank_fixed_sumRep, pow_add, Polynomial.eval_mul]
  ring

/-- The numbers `λ₋₁` for the representation of `WH` on `(V ⊕ U)^H`. -/
theorem value_weylRep_sumRep (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (τ : G →* (U ≃ₗᵢ[ℂ] U)) (H : Subgroup G)
    [Fintype H.WeylGroup] [TopologicalSpace H.WeylGroup] [DiscreteTopology H.WeylGroup]
    (w : H.WeylGroup) :
    value (contRep (weylRep (sumRep ρ τ) H)) w =
      value (contRep (weylRep ρ H)) w * value (contRep (weylRep τ H)) w := by
  rw [← value_sumRep]
  refine (value_contRep_congr (fixedSumEquiv ρ τ H) fun v ↦ ?_).symm
  obtain ⟨n, rfl⟩ := H.normalizerQuotientMk_surjective w
  refine congrArg (WithLp.toLp 2) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · refine Eq.trans ?_ (coe_weylRep_mk ρ H n _).symm
    exact congrArg (WithLp.fst (p := 2)) (coe_weylRep_mk (sumRep ρ τ) H n v)
  · refine Eq.trans ?_ (coe_weylRep_mk τ H n _).symm
    exact congrArg (WithLp.snd (p := 2)) (coe_weylRep_mk (sumRep ρ τ) H n v)

/-- **The coefficients `n(H, K)`** do not change if a representation `U` is added to `V` and to
`W`. -/
theorem weylCoefficient_sumRep (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W))
    (τ : G →* (U ≃ₗᵢ[ℂ] U)) (H : Subgroup G) [Finite H.WeylGroup] (K : Subgroup G) :
    weylCoefficient (sumRep ρ τ) (sumRep σ τ) H K = weylCoefficient ρ σ H K := by
  refine finsum_congr fun L ↦ ?_
  let _ := Fintype.ofFinite H.WeylGroup
  let _ : TopologicalSpace H.WeylGroup := ⊥
  have : DiscreteTopology H.WeylGroup := ⟨rfl⟩
  rw [degreeNumber_eq, degreeNumber_eq, number, number]
  refine congrArg (fun r ↦ genSum r L.1) (funext fun w ↦ ?_)
  rw [ratio, ratio, value_weylRep_sumRep, value_weylRep_sumRep,
    mul_div_mul_right _ _ (value_ne_zero _ _)]

/-- The congruences for `(V ⊕ U, W ⊕ U)` are the congruences for `(V, W)`. -/
theorem satisfiesLieCongruence_sumRep [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)} {τ : G →* (U ≃ₗᵢ[ℂ] U)}
    {z : finiteWeylClasses G → ℤ} {H : Subgroup G} [Finite H.WeylGroup] :
    SatisfiesLieCongruence (sumRep ρ τ) (sumRep σ τ) z H ↔ SatisfiesLieCongruence ρ σ z H := by
  simp only [SatisfiesLieCongruence, weylCoefficient_sumRep]

end Coefficients

/-! ### Cancellation -/

section Cancellation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {V W U : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)} {τ : G →* (U ≃ₗᵢ[ℂ] U)}

omit [CompactSpace G] in
/-- `d(f^H)` is the degree for the closure of `H`. -/
theorem fixedDegree_topologicalClosure (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2)
    (hσ : Continuous fun p : G × W ↦ σ p.1 p.2) (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    (H : Subgroup G) : fixedDegree f H.topologicalClosure = fixedDegree f H :=
  fixedDegree_eq_of_fixed_eq f (fixed_topologicalClosure hρ H) (fixed_topologicalClosure hσ H)

/-- If `d(g^H) = 1` for the closed subgroups `H` with finite `WH`, and if this property passes from
`L` to `K` for extensions `K ⊴ L` by tori, then `d(g^H) = 1` for all subgroups `H`. -/
theorem fixedDegree_eq_one_of_finite (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (g : EquivariantMap G (Sphere ρ) (Sphere σ))
    (hg : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      fixedDegree g H = 1)
    (hT : ∀ K L : Subgroup G, IsTorusExtension K L → IsClosed (K : Set G) →
      IsClosed (L : Set G) → fixedDegree g L = 1 → fixedDegree g K = 1) (H : Subgroup G) :
    fixedDegree g H = 1 := by
  rw [← fixedDegree_topologicalClosure hρ hσ]
  obtain ⟨L, hL, hLW⟩ := exists_isTorusExtension_finite hG
    (.mk H.topologicalClosure H.isClosed_topologicalClosure)
  exact hT _ _ hL H.isClosed_topologicalClosure L.isClosed (hg _ L.isClosed hLW)

/-- **Cancellation of a summand for compact Lie groups** (tom Dieck, *Transformation Groups*,
II (5.19), Exercise 2). Let `V`, `W`, `U` be unitary representations of a compact Lie group `G`. If
there is a `G`-map `f : S(V ⊕ U) → S(W ⊕ U)` with `d(f^H) = 1` for all closed subgroups `H`, then
there is a `G`-map `g : S(V) → S(W)` with `d(g^H) = 1` for all subgroups `H`. -/
theorem exists_oriented_of_sum_of_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (hτ : Continuous fun p : G × U ↦ τ p.1 p.2)
    (f : EquivariantMap G (Sphere (sumRep ρ τ)) (Sphere (sumRep σ τ)))
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → fixedDegree f H = 1) :
    ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ H, fixedDegree g H = 1 := by
  have hdim (H : Subgroup G) (hH : IsClosed (H : Set G)) :
      finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) := by
    have := finrank_fixed_eq_of_fixedDegree_ne_zero (f := f) (H := H)
      (by rw [hf H hH]; exact one_ne_zero)
    rwa [finrank_fixed_sumRep, finrank_fixed_sumRep, Nat.add_right_cancel_iff] at this
  have h1 : degreeFunction f = fun _ ↦ 1 := funext fun c ↦ hf _ c.1.rep.isClosed
  obtain ⟨g, hg⟩ := (exists_degreeFunction_eq_iff hG hρ hσ hdim fun _ ↦ 1).2
    ⟨fun H _ ↦ satisfiesLieCongruence_sumRep.1
      (h1 ▸ satisfiesLieCongruence_degreeFunction hG f H), fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  refine ⟨g, fixedDegree_eq_one_of_finite hG hρ hσ g (fun H hH hW ↦
    (degreeFunction_mk g (.mk H hH) hW).symm.trans (congrFun hg _)) fun K L hL hK hLc h ↦ ?_⟩
  have h2 := fixedDegree_mul_eq_of_isTorusExtension
    (fun v ↦ (continuous_sumRep hρ hτ).comp (continuous_id.prodMk continuous_const))
    (fun v ↦ (continuous_sumRep hσ hτ).comp (continuous_id.prodMk continuous_const))
    hL hLc.isCompact f (joinMap g (idMap τ))
  rw [hf K hK, hf L hLc, fixedDegree_joinMap (hdim L hLc) rfl,
    fixedDegree_joinMap (hdim K hK) rfl, fixedDegree_idMap, fixedDegree_idMap, h] at h2
  linarith

/-- **Symmetry** of the relation of II (5.19), Exercise 2: if there is a `G`-map `f : S(V) → S(W)`
with `d(f^H) = 1` for all closed subgroups `H` of the compact Lie group `G`, then there is a `G`-map
`g : S(W) → S(V)` with `d(g^H) = 1` for all subgroups `H`. -/
theorem exists_oriented_symm_of_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → fixedDegree f H = 1) :
    ∃ g : EquivariantMap G (Sphere σ) (Sphere ρ), ∀ H, fixedDegree g H = 1 := by
  have hdim (H : Subgroup G) (hH : IsClosed (H : Set G)) :
      finrank ℂ (fixed σ H) = finrank ℂ (fixed ρ H) :=
    (finrank_fixed_eq_of_fixedDegree_ne_zero (f := f) (by rw [hf H hH]; exact one_ne_zero)).symm
  have hcomp (g : EquivariantMap G (Sphere σ) (Sphere ρ)) (H : Subgroup G)
      (hH : IsClosed (H : Set G)) : fixedDegree (compMap f g) H = fixedDegree g H := by
    rw [fixedDegree_compMap (hdim H hH) (hdim H hH).symm, hf H hH, one_mul]
  have hstep : ∀ H ∈ isotropyTypes G (Sphere σ), Finite (NormalizerQuotient H) →
      ∀ g : EquivariantMap G (Sphere σ) (Sphere ρ),
        (∀ L : Subgroup G, IsClosed (L : Set G) → H < L → fixedDegree g L = 1) →
        1 ≡ fixedDegree g H [ZMOD Nat.card (NormalizerQuotient H)] := by
    intro H hHi hW g hg
    have hH : IsClosed (H : Set G) := by
      have := continuousSMul_sphere hσ
      have := (isGENR_sphere hσ).isENR.metrizableSpace
      obtain ⟨x, rfl⟩ := hHi
      exact isClosed_stabilizer_of_continuousSMul x
    have hW' : Finite (NormalizerQuotient (SubgroupSpace.mk H hH).toSubgroup) := hW
    rw [← hcomp g H hH, ← fixedDegree_idMap (ρ := σ) H]
    refine (satisfiesCongruence_fixedDegree (idMap σ) H).modEq_of_weylPreimage
      (satisfiesCongruence_fixedDegree (compMap f g) H) (fixedDegree_conj _) (fixedDegree_conj _)
      fun L hL ↦ ?_
    have hLc := SubgroupSpace.isClosed_weylPreimage (.mk H hH) L
    refine (fixedDegree_idMap _).trans (Eq.symm ((hcomp g _ hLc).trans (hg _ hLc ?_)))
    exact lt_of_le_of_ne (le_weylPreimage H L) (weylPreimage_ne H hL).symm
  obtain ⟨g, hg⟩ := exists_fixedDegree_eq_of_steps hG hσ hρ hdim (z := fun _ ↦ 1)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ rfl) hstep
  refine ⟨g, fixedDegree_eq_one_of_finite hG hσ hρ g hg fun K L hL hK hLc h ↦ ?_⟩
  have h2 := fixedDegree_mul_eq_of_isTorusExtension
    (fun v ↦ hσ.comp (continuous_id.prodMk continuous_const))
    (fun v ↦ hσ.comp (continuous_id.prodMk continuous_const))
    hL hLc.isCompact (idMap σ) (compMap f g)
  rw [hcomp g K hK, hcomp g L hLc, fixedDegree_idMap, fixedDegree_idMap, h] at h2
  linarith

end Cancellation

end TopComb.UnitaryRep
