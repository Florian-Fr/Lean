module

public import TopComb.Index.OrbitDegreeCompact.WeylCoefficient

/-!
# Degrees on fixed sets with a finite Weyl group

Let a compact Lie group `G` act locally smoothly on the closed manifold `M` and by linear isometries
on `V`, and let `H` be a closed subgroup of `G` for which `W(H) = N(H)/H` is finite. The degrees of
two equivariant maps `φ ψ : M → S(V)` on the points fixed by `H` satisfy

`deg ψ^H - deg φ^H = ∑ b(K) α(K, H) |N(H) / (N(H) ∩ K)|`,

where `K` ranges over the isotropy groups of the points of `M^H` with `dim M^K = dim S(V^K)`, up to
conjugation by elements of `N(H)`, and `α(K, H)` is the coefficient of a normal model for `K`.

* `TopComb.OrbitDegreeCompact.exists_degree_sub_eq_sum_of_finite_weyl`: the formula, for maps which
  are related on a closed invariant set.

## References

* A. M. Kushkuley, Z. I. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
  Lecture Notes in Mathematics 1632, Springer, 1996, Corollary 3.4.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace Filter

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

section Finite

/-- The local data at a point where the inequality of the dimensions is strict. -/
theorem hasOrbitCoeff_zero {Γ : Type*} [Group Γ] [Finite Γ] {X W S : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [i₃ : FiniteDimensional ℝ S] {σ : Γ →* (W ≃ₗᵢ[ℝ] W)} {x : X}
    (χ : LinearTube X S (stabilizer Γ x) x) (hχ : χ.IsTube)
    (h : finrank ℝ χ.fix + 1 < finrank ℝ (fixedVec σ (stabilizer Γ x))) :
    HasOrbitCoeff σ x fun _ _ => 0 :=
  ⟨S, inferInstance, inferInstance, i₃, inferInstance, χ, hχ, Or.inl ⟨h, rfl⟩⟩

/-- The local data at a point given by a normal model. -/
theorem hasOrbitCoeff_model {Γ : Type*} [Group Γ] [Finite Γ] {X W S : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [i₃ : FiniteDimensional ℝ S] {σ : Γ →* (W ≃ₗᵢ[ℝ] W)} {x : X}
    (χ : LinearTube X S (stabilizer Γ x) x) (hχ : χ.IsTube) (D : NormalModel χ σ) :
    HasOrbitCoeff σ x fun _ r => r.orbitCoeff D :=
  ⟨S, inferInstance, inferInstance, i₃, inferInstance, χ, hχ, Or.inr ⟨D, rfl⟩⟩

/-- The contribution of an orbit to the degree on the whole space is the coefficient of a point
multiplied by the number of the points. -/
theorem orbitCoeff_bot {Γ : Type*} [Group Γ] [Finite Γ] {X W S : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {σ : Γ →* (W ≃ₗᵢ[ℝ] W)} {x : X} {L : Subgroup Γ}
    {χ : LinearTube X S L x} (D : NormalModel χ σ) (r : FixedRow σ X (⊥ : Subgroup Γ))
    (hr : r.NormalizerConcordant) (hγ : ∀ δ ∈ (⊥ : Subgroup Γ), (1 : Γ)⁻¹ * δ * 1 ∈ L) :
    r.orbitCoeff D = L.index * r.coeff D hγ := by
  have h₁ : ∀ q : Γ ⧸ L, ∀ δ ∈ (⊥ : Subgroup Γ), q.out⁻¹ * δ * q.out ∈ L := by
    intro q δ hδ
    rw [Subgroup.mem_bot.mp hδ]
    simp
  rw [r.orbitCoeff_eq_card_mul hr D hγ fun δ _ => ⟨δ, by
      rw [Subgroup.normalizer_eq_top]
      exact Subgroup.mem_top δ, 1, one_mem _, by simp⟩,
    Nat.card_congr (Equiv.subtypeUnivEquiv h₁)]
  rfl

end Finite

/-- **The degrees on the fixed set of a subgroup with finite Weyl group.** Let the equivariant maps
`φ` and `ψ` be related on the closed invariant set `N`. Suppose that `dim M^K ≤ dim S(V^K)` for the
isotropy groups `K` of the points of `M^H` outside `N`, and that each such group for which the
dimensions are equal is conjugate under `N(H)` to a member `K i` of a finite family, with `M^{K i}`
connected and with a normal model `D i`. The difference of the degrees on `M^H` is a sum of integral
multiples of the products of the coefficient of `D i` and the index of `N(H) ∩ K i` in `N(H)`. -/
theorem exists_degree_sub_eq_sum_of_finite_weyl {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
    [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {H : Subgroup G} (hH : IsClosed (H : Set G))
    [Finite (NormalizerQuotient H)] {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ)
    (hψ : IsEquiv ρ ψ) {N : Set M} (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (h : Related ρ N φ ψ)
    (hd : ∀ y ∉ N, y ∈ fixedSubMulAction H M → ∀ n : ℕ,
      (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction (stabilizer G y) M) →
        n + 1 ≤ finrank ℝ (fixedVec ρ (stabilizer G y)))
    {ι : Type*} [Fintype ι] {K : ι → Subgroup G} (hKc : ∀ i, IsClosed (K i : Set G))
    (hHK : ∀ i, H ≤ K i) {a : ι → M} {T : ι → Type} [∀ i, NormedAddCommGroup (T i)]
    [∀ i, InnerProductSpace ℝ (T i)] [∀ i, FiniteDimensional ℝ (T i)]
    {τ : ∀ i, LinearTube M (T i) (K i) (a i)} (D : ∀ i, NormalModel (τ i) ρ)
    (hK : ∀ i, IsPreconnected (fixedSubMulAction (K i) M : Set M))
    (hcov : ∀ y ∉ N, y ∈ fixedSubMulAction H M → (∃ n : ℕ,
      (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction (stabilizer G y) M) ∧
        finrank ℝ (fixedVec ρ (stabilizer G y)) = n + 1) →
      ∃ i, ∃ n ∈ Subgroup.normalizer (H : Set G), stabilizer G (n • y) = K i)
    (hg : ∀ i, ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K i) :
    ∃ b : ι → ℤ, ∀ r : FixedRow ρ M H, r.NormalizerConcordant →
      r.deg ψ hψ - r.deg φ hφ =
        ∑ i, b i * (r.coeff (D i) (hg i) * (K i).relIndex (Subgroup.normalizer (H : Set G))) := by
  classical
  have := hG.isTopologicalGroup
  let Γ := NormalizerQuotient H
  let X := fixedSubMulAction H M
  have hX : IsLocallyLinear Γ X := isLocallyLinear_weyl hG hM hH
  let N' : Set X := Subtype.val ⁻¹' N
  have hN' : IsClosed N' := hN.preimage continuous_subtype_val
  have key (x : X) : ∃ (κ : ∀ L : Subgroup Γ, FixedRow (weylIsometry H ρ) X L → ℤ) (v : ι → ℤ),
      x ∉ N' → (∃ γ : Γ, HasOrbitCoeff (weylIsometry H ρ) (γ • x) κ) ∧
        ∀ r : FixedRow ρ M H, r.NormalizerConcordant → κ ⊥ (weylRow r mem_weylPreimage_bot) =
          ∑ i, v i * (r.coeff (D i) (hg i) *
            (K i).relIndex (Subgroup.normalizer (H : Set G))) := by
    by_cases hx : x ∈ N'
    · exact ⟨fun _ _ => 0, 0, fun h => (h hx).elim⟩
    have hxO : (x : M) ∈ Nᶜ := hx
    have hle : DimLE (weylIsometry H ρ) x := dimLE_weyl hG hM hH hN.isOpen_compl hd hxO
    obtain ⟨S, i₁, i₂, i₃, χ, hχ⟩ := hX x
    rcases (hle S i₁ i₂ i₃ χ).lt_or_eq with hlt | heq
    · refine ⟨fun _ _ => 0, 0, fun _ => ⟨⟨1, ?_⟩, fun r _ => by simp⟩⟩
      rw [one_smul]
      exact hasOrbitCoeff_zero χ hχ hlt
    -- the generic isotropy group near `x`
    obtain ⟨w, hwO, hKw, hwn, hn⟩ := exists_generic_fix hG hM hH χ hN.isOpen_compl hxO
    have hdw := hd _ hwO (χ.e w).2 _ hn
    have hdw' : finrank ℝ (fixedVec ρ (stabilizer G (χ.e w : M))) ≤ finrank ℝ χ.fix + 1 := by
      rw [heq, (weylVec ρ (K := weylPreimage H (stabilizer Γ x))
        fun _ => Iff.rfl).toLinearEquiv.finrank_eq]
      exact Submodule.finrank_mono fun v hv g hg => hv g (hKw hg)
    obtain ⟨i, n, hnH, hi⟩ := hcov _ hwO (χ.e w).2 ⟨_, hn, le_antisymm hdw' hdw⟩
    -- the translate of the chart
    let n' : Subgroup.normalizer (H : Set G) := ⟨n, hnH⟩
    let γ : Γ := (n' : Γ)
    obtain ⟨χ', hχ', he, hf⟩ := exists_translate χ hχ γ
    have hf' : χ'.fix = χ.fix := Submodule.ext hf
    let w' : χ'.fix := ⟨w, (hf w).mpr w.2⟩
    have hw' : (χ'.e w' : M) = n • (χ.e w : M) := congrArg Subtype.val (he w)
    have hst : stabilizer Γ (γ • x) = (stabilizer Γ x).map (MulAut.conj γ).toMonoidHom :=
      stabilizer_smul_eq_stabilizer_map_conj γ x
    have hdim : finrank ℝ χ'.fix + 1 =
        finrank ℝ (fixedVec (weylIsometry H ρ) (stabilizer Γ (γ • x))) := by
      rw [hf', heq]
      refine (isoSub (weylIsometry H ρ γ).toLinearIsometry _ _ (fun v => ?_)
        fun b _ => (weylIsometry H ρ γ).surjective b).toLinearEquiv.finrank_eq
      change _ ↔ weylIsometry H ρ γ v ∈ _
      rw [hst]
      constructor
      · rintro hv _ ⟨δ, hδ, rfl⟩
        change weylIsometry H ρ (γ * δ * γ⁻¹) _ = _
        rw [← rep_mul_apply, inv_mul_cancel_right, rep_mul_apply, hv δ hδ]
      · intro hv δ hδ
        have h₁ := hv _ ⟨δ, hδ, rfl⟩
        change weylIsometry H ρ (γ * δ * γ⁻¹) _ = _ at h₁
        rw [← rep_mul_apply, inv_mul_cancel_right, rep_mul_apply] at h₁
        exact (weylIsometry H ρ γ).injective h₁
    have hwn' : ∀ᶠ z in 𝓝 (χ'.e w' : M),
        z ∈ fixedSubMulAction (weylPreimage H (stabilizer Γ (γ • x))) M → stabilizer G z = K i := by
      rw [hw']
      have hc : Tendsto (fun z : M => n⁻¹ • z) (𝓝 (n • (χ.e w : M))) (𝓝 (χ.e w : M)) := by
        have h₁ := (continuous_const_smul (T := M) n⁻¹).tendsto (n • (χ.e w : M))
        rwa [inv_smul_smul] at h₁
      filter_upwards [hc.eventually hwn] with z hz hzL
      have h₁ : n⁻¹ • z ∈ fixedSubMulAction (weylPreimage H (stabilizer Γ x)) M := by
        intro g hg'
        obtain ⟨hgn, hgL⟩ := SubgroupSpace.mem_weylPreimage_iff.mp hg'
        have h₂ := hzL (n * g * n⁻¹) (SubgroupSpace.mem_weylPreimage_iff.mpr
          ⟨mul_mem (mul_mem hnH hgn) (inv_mem hnH), by
            rw [hst]
            exact ⟨_, hgL, rfl⟩⟩)
        rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at h₂
        exact h₂
      rw [← hi, ← smul_inv_smul n z, stabilizer_smul_eq_stabilizer_map_conj n (n⁻¹ • z), hz h₁,
        stabilizer_smul_eq_stabilizer_map_conj n]
    have hγ : ∀ δ ∈ (⊥ : Subgroup Γ), (1 : Γ)⁻¹ * δ * 1 ∈ stabilizer Γ (γ • x) := by
      intro δ hδ
      rw [Subgroup.mem_bot.mp hδ]
      simp
    obtain ⟨D', ε, -, hε⟩ := exists_weyl_model hG hM χ' hχ' hdim (hKc i) (hHK i) (hK i) (D i) w'
      (hw' ▸ hi) hwn' (hg i) hγ
    refine ⟨fun _ r => r.orbitCoeff D', Pi.single i ε, fun _ => ⟨⟨γ, hasOrbitCoeff_model χ' hχ' D'⟩,
      fun r hr => ?_⟩⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
        fun h => (h (Finset.mem_univ i)).elim, Pi.single_eq_same]
    refine (orbitCoeff_bot D' (weylRow r mem_weylPreimage_bot)
      (weylRow_normalizerConcordant r hr) hγ).trans ?_
    rw [hε]
    -- the number of the cosets
    have hcard : (stabilizer Γ (γ • x)).index =
        (K i).relIndex (Subgroup.normalizer (H : Set G)) := by
      change _ = ((K i).subgroupOf _).index
      rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective
        (H.subgroupOf (Subgroup.normalizer (H : Set G))))]
      congr 1
      ext m
      have hw₂ : (w' : S) ∈ χ'.fix := w'.2
      have hiw : stabilizer G (χ'.e w' : M) = K i := hw' ▸ hi
      constructor
      · intro hm
        change (m : G) ∈ K i
        rw [← hiw]
        exact congrArg Subtype.val ((mem_fix_iff_smul χ').mp hw₂ _ hm)
      · intro hm
        have hm' : (m : G) ∈ K i := hm
        rw [← hiw] at hm'
        exact hχ' _ (w' : S) w' (Subtype.ext hm')
    rw [hcard]
    ring
  choose κ v hκ using key
  have hrel : Related (weylIsometry H ρ) N' (fixedMap H φ hφ) (fixedMap H ψ hψ) := by
    obtain ⟨F, hF, h0, h1, hz⟩ := h
    refine ⟨⟨fun p => ⟨F (p.1, p.2), fun h hh => ?_⟩, by fun_prop⟩, fun γ x s => ?_,
      fun x => Subtype.ext (h0 x), fun x => Subtype.ext (h1 x), fun x hx s h' => ?_⟩
    · rw [← hF, p.1.2 h hh]
    · induction γ using QuotientGroup.induction_on with | H n =>
      exact Subtype.ext (hF n x s)
    · exact hz x hx s (congrArg Subtype.val h')
  obtain ⟨c, hc₀, hc⟩ := exists_degree_sub_eq_sum_orbits (isEquiv_fixedMap hφ)
    (isEquiv_fixedMap hψ) hN' (fun γ x hx => by
      induction γ using QuotientGroup.induction_on with | H n =>
      exact hNi n x hx) hrel κ fun x hx => (hκ x hx).1
  refine ⟨fun i => c.sum fun x n => n * v x i, fun r hr => ?_⟩
  rw [← weylRow_deg r mem_weylPreimage_bot hφ, ← weylRow_deg r mem_weylPreimage_bot hψ, hc,
    Finsupp.sum]
  have h₁ (x) (hx : x ∈ c.support) : c x * κ x ⊥ (weylRow r mem_weylPreimage_bot) =
      ∑ i, c x * (v x i * (r.coeff (D i) (hg i) *
        (K i).relIndex (Subgroup.normalizer (H : Set G)))) := by
    rw [(hκ x fun hxN => Finsupp.mem_support_iff.mp hx (hc₀ x hxN)).2 r hr, Finset.mul_sum]
  rw [Finset.sum_congr rfl h₁, Finset.sum_comm]
  simp only [Finsupp.sum, Finset.sum_mul, mul_assoc]

end TopComb.OrbitDegreeCompact
