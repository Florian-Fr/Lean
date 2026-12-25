module

public import TopComb.Index.OrbitDegreeCompact.FiniteWeylGroup
public import TopComb.Index.OrbitDegreeCompact.TorusDegree
public import TopComb.TransformationGroups.MaximalRankOrbits
public import TopComb.TransformationGroups.LieRank

/-!
# Degrees of equivariant maps for compact Lie groups

Let a compact Lie group `G` act locally smoothly on the closed manifold `M` and by linear isometries
on `V`, where `M` and `S(V)` are connected oriented manifolds of the same dimension. The restriction
to a torus `T` of `G` relates the degrees of the equivariant maps `φ ψ : M → S(V)` to the degrees on
the points fixed by `T`. For a maximal torus `T` the group `W(T)` is finite, and the degrees on
`M^T` are given by the orbit types `(K)` of maximal rank with `dim M^K = dim S(V^K)`. The result is

`deg ψ - deg φ = α ∑ b(K) α(K, T) |N(T) / (N(T) ∩ K)|`,

where `|N(T) / (N(T) ∩ K)|` is the Euler characteristic of `G / K`.

* `TopComb.OrbitDegreeCompact.finite_isotropy_fixed`: finiteness of the isotropy groups on `M^H`;
* `TopComb.OrbitDegreeCompact.degree_eq_of_isTorus`: equality of the degrees if
  `dim M^T < dim S(V^T)`;
* `TopComb.OrbitDegreeCompact.degree_sub_eq_mul_of_isTorus`: comparison with the degrees on `M^T`;
* `TopComb.OrbitDegreeCompact.exists_degree_sub_eq_sum_of_isMaximalTorus`: the formula above.

## References

* A. M. Kushkuley, Z. I. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
  Lecture Notes in Mathematics 1632, Springer, 1996, Theorem 3.2.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

section Isotropy

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- If the points of `G / K` which are fixed by `H` form one orbit of the normalizer `N(H)`, each
point `y` of orbit type `(K)` whose isotropy group contains `H` has a translate by an element of
`N(H)` with isotropy group `K`. -/
theorem exists_normalizer_stabilizer_eq {M : Type*} [MulAction G M] {y : M}
    (hy : H ≤ stabilizer G y) (ho : orbitTypeOf G y = OrbitType.mk K)
    (h : ∀ g : G, (∀ x ∈ H, g⁻¹ * x * g ∈ K) →
      ∃ n ∈ Subgroup.normalizer (H : Set G), (n : G ⧸ K) = g) :
    ∃ n ∈ Subgroup.normalizer (H : Set G), stabilizer G (n • y) = K := by
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.mp ho
  obtain ⟨n, hn, hna⟩ := h a⁻¹ fun x hx => by
    rw [← ha]
    exact ⟨x, hy hx, by simp⟩
  have hk : n⁻¹ * a⁻¹ ∈ K := QuotientGroup.eq.mp hna
  refine ⟨n⁻¹, inv_mem hn, ?_⟩
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    have h₁ : a * g * a⁻¹ ∈ K := by
      rw [← ha]
      exact ⟨g, hg, rfl⟩
    have h₂ := mul_mem (mul_mem hk h₁) (inv_mem hk)
    change n⁻¹ * g * n⁻¹⁻¹ ∈ K
    simpa [mul_assoc] using h₂
  · intro hx
    have h₁ := mul_mem (mul_mem (inv_mem hk) hx) hk
    rw [← ha] at h₁
    obtain ⟨g, hg, h₂⟩ := h₁
    refine ⟨g, hg, ?_⟩
    have h₃ : a * g * a⁻¹ = (n⁻¹ * a⁻¹)⁻¹ * x * (n⁻¹ * a⁻¹) := h₂
    have h₄ : g = n * x * n⁻¹ := by
      have : g = a⁻¹ * (a * g * a⁻¹) * a := by group
      rw [this, h₃]
      group
    change n⁻¹ * g * n⁻¹⁻¹ = x
    rw [h₄]
    group

/-- **Finiteness of the isotropy groups on `M^H`.** If the Weyl group of the closed subgroup `H` of
a compact Lie group is finite, only finitely many subgroups are isotropy groups of points of `M^H`,
for a locally smooth action on a compact space `M`. -/
theorem finite_isotropy_fixed [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type*} [TopologicalSpace M]
    [T1Space M] [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hH : IsClosed (H : Set G)) [Finite (NormalizerQuotient H)] :
    (stabilizer G '' (fixedSubMulAction H M : Set M)).Finite := by
  have := hG.isTopologicalGroup
  have hf := hM.finite_image_orbitTypeOf hG isCompact_univ
  have hsub : stabilizer G '' (fixedSubMulAction H M : Set M) ⊆
      ⋃ L ∈ orbitTypeOf G '' (univ : Set M),
        (fun q : G ⧸ L.out => L.out.map (MulAut.conj q.out).toMonoidHom) ''
          {q | ∀ h ∈ H, h • q = q} := by
    rintro _ ⟨y, hy, rfl⟩
    refine mem_biUnion (mem_image_of_mem _ (mem_univ y)) ?_
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (OrbitType.mk_out (orbitTypeOf G y))
    set L := (orbitTypeOf G y).out
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul L g
    refine ⟨(g : G ⧸ L), fun h hh => ?_, ?_⟩
    · have h₁ : h ∈ stabilizer G y := hy h hh
      rw [← hg] at h₁
      obtain ⟨l, hl, rfl⟩ := h₁
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq]
      simpa [mul_assoc] using hl
    · change L.map (MulAut.conj (g : G ⧸ L).out).toMonoidHom = _
      rw [hk, ← hg]
      ext x
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨k * l * (k : G)⁻¹, mul_mem (mul_mem k.2 hl) (inv_mem k.2), by simp [mul_assoc]⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨(k : G)⁻¹ * l * k, mul_mem (mul_mem (inv_mem k.2) hl) k.2, by simp [mul_assoc]⟩
  refine (hf.biUnion fun L hL => ?_).subset hsub
  obtain ⟨y, -, rfl⟩ := hL
  refine (finite_fixedCosets hG hH ?_).image _
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (OrbitType.mk_out (orbitTypeOf G y)).symm
  rw [← hg, ← stabilizer_smul_eq_stabilizer_map_conj]
  exact TauCeti.isClosed_stabilizer (x := g • y) (continuous_id.smul continuous_const)

end Isotropy

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} (hρ : Continuous fun p : G × V => ρ p.1 p.2)
  {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) (hψ : IsEquiv ρ ψ)
  {N : Set M} (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (h : Related ρ N φ ψ)
  {T : Subgroup G}

include hG hM hρ hN hNi h

open scoped IsMulCommutative in
/-- **Equality of the degrees.** Let `T` be a torus in the compact Lie group `G` such that the
dimension of `M^T` is smaller than that of the unit sphere of `V^T`, or such that all points of
`M^T` are contained in the closed invariant set `N`. Two equivariant maps which are related on `N`
have the same degree. -/
theorem degree_eq_of_isTorus (hT : IsTorus T) (r : FixedRow ρ M (⊥ : Subgroup G))
    (hd : ∀ x ∉ N, x ∈ fixedSubMulAction T M → ∀ n : ℕ,
      (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction T M) →
        n + 1 < finrank ℝ (fixedVec ρ T)) :
    r.deg φ hφ = r.deg ψ hψ := by
  have := hG.t2Space
  have := hT.isMulCommutative
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed
  have key := degree_eq_of_dim_fixed_lt hL (hM.subgroup hG T hT.isClosed)
    (hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (isEquiv_subgroup hφ T) (isEquiv_subgroup hψ T) hN (fun g => hNi g) (related_subgroup h T)
    (botRow r T) fun x hxN hx n hn => by
      have h₁ : coveringDim (fixedSubMulAction (⊤ : Subgroup T) M) =
          coveringDim (fixedSubMulAction T M) := (sameFix (mem_fixed_top T)).coveringDim_congr
      rw [(sameVec (ρ := ρ) (mem_fixedVec_top T)).toLinearEquiv.finrank_eq]
      exact hd x hxN ((mem_fixed_top T x).mp hx) n (h₁ ▸ hn)
  have hdeg {χ : C(M, sphere (0 : V) 1)} (hχ : IsEquiv ρ χ) :
      (botRow r T).deg χ (isEquiv_subgroup hχ T) = r.deg χ hχ :=
    rowTransfer_deg r _ _ hχ _ fun _ => rfl
  rwa [hdeg hφ, hdeg hψ] at key

open scoped IsMulCommutative in
/-- **Comparison with the degrees on `M^T`.** Let `D` be a normal model for the torus `T` in the
compact Lie group `G`, let `r` be the degree data of `M`, and let `r'` be the degree data of `M^T`.
The difference of the degrees of two equivariant maps, which are related on the closed invariant set
`N`, is the difference of the degrees on `M^T` multiplied by the coefficients of `D`. -/
theorem degree_sub_eq_mul_of_isTorus (hT : IsTorus T) (r : FixedRow ρ M (⊥ : Subgroup G))
    (r' : FixedRow ρ M T) {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {a : M} {τ : LinearTube M S T a} (D : NormalModel τ ρ)
    (h₀ : ∀ x ∈ (⊥ : Subgroup G), (1 : G)⁻¹ * x * 1 ∈ T) (h₁ : ∀ x ∈ T, (1 : G)⁻¹ * x * 1 ∈ T) :
    r.deg ψ hψ - r.deg φ hφ =
      r'.coeff D h₁ * r.coeff D h₀ * (r'.deg ψ hψ - r'.deg φ hφ) := by
  have := hG.t2Space
  have := hT.isMulCommutative
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed
  obtain ⟨τ', D', hD'⟩ := exists_model_subgroup (P := T) le_rfl (mem_fixed_top T)
    (mem_fixedVec_top T) D
  have key := degree_sub_eq_mul_degree_fixed hL (hM.subgroup hG T hT.isClosed)
    (hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (isEquiv_subgroup hφ T) (isEquiv_subgroup hψ T) hN (fun g => hNi g) (related_subgroup h T)
    (botRow r T) (topRow r') D'
  have hdeg {χ : C(M, sphere (0 : V) 1)} (hχ : IsEquiv ρ χ) :
      (botRow r T).deg χ (isEquiv_subgroup hχ T) = r.deg χ hχ :=
    rowTransfer_deg r _ _ hχ _ fun _ => rfl
  have hdeg' {χ : C(M, sphere (0 : V) 1)} (hχ : IsEquiv ρ χ) :
      (topRow r').deg χ (isEquiv_subgroup hχ T) = r'.deg χ hχ :=
    rowTransfer_deg r' _ _ hχ _ fun _ => rfl
  rw [hdeg hψ, hdeg hφ, hdeg' hψ, hdeg' hφ] at key
  rw [key]
  congr 2
  · exact hD' _ _ (mem_fixed_top T) (mem_fixedVec_top T) r' h₁
  · exact hD' _ _ (mem_fixed_bot T) (mem_fixedVec_bot T) r h₀

/-- **The degrees of equivariant maps for a compact Lie group.** Let `T` be a maximal torus of `G`
with a normal model `D₀`. Suppose that `dim M^K ≤ dim S(V^K)` for the isotropy groups `K` of the
points of `M^T` outside the closed invariant set `N`, and that each such group for which the
dimensions are equal is conjugate to a member `K i` of a finite family of closed subgroups which
contain `T`, with `M^{K i}` connected and with a normal model `D i`. For equivariant maps `φ` and
`ψ` which are related on `N` there are integers `b i` with

`deg ψ - deg φ = α ∑ b i (α(K i, T) |N(T) / (N(T) ∩ K i)|)`,

where `α` is the product of the two coefficients of `D₀` and `α(K i, T)` is the coefficient of
`D i`. -/
theorem exists_degree_sub_eq_sum_of_isMaximalTorus (hT : IsMaximalTorus T)
    (r : FixedRow ρ M (⊥ : Subgroup G)) (r' : FixedRow ρ M T) (hr' : r'.NormalizerConcordant)
    {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {a₀ : M}
    {τ₀ : LinearTube M S₀ T a₀} (D₀ : NormalModel τ₀ ρ)
    (h₀ : ∀ x ∈ (⊥ : Subgroup G), (1 : G)⁻¹ * x * 1 ∈ T) (h₁ : ∀ x ∈ T, (1 : G)⁻¹ * x * 1 ∈ T)
    (hd : ∀ y ∉ N, y ∈ fixedSubMulAction T M → ∀ n : ℕ,
      (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction (stabilizer G y) M) →
        n + 1 ≤ finrank ℝ (fixedVec ρ (stabilizer G y)))
    {ι : Type*} [Fintype ι] {K : ι → Subgroup G} (hKc : ∀ i, IsClosed (K i : Set G))
    (hTK : ∀ i, T ≤ K i) {a : ι → M} {S : ι → Type} [∀ i, NormedAddCommGroup (S i)]
    [∀ i, InnerProductSpace ℝ (S i)] [∀ i, FiniteDimensional ℝ (S i)]
    {τ : ∀ i, LinearTube M (S i) (K i) (a i)} (D : ∀ i, NormalModel (τ i) ρ)
    (hK : ∀ i, IsPreconnected (fixedSubMulAction (K i) M : Set M))
    (hcov : ∀ y ∉ N, y ∈ fixedSubMulAction T M → (∃ n : ℕ,
      (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction (stabilizer G y) M) ∧
        finrank ℝ (fixedVec ρ (stabilizer G y)) = n + 1) →
      ∃ i, orbitTypeOf G y = OrbitType.mk (K i))
    (hg : ∀ i, ∀ x ∈ T, (1 : G)⁻¹ * x * 1 ∈ K i) :
    ∃ b : ι → ℤ, r.deg ψ hψ - r.deg φ hφ = r'.coeff D₀ h₁ * r.coeff D₀ h₀ *
      ∑ i, b i * (r'.coeff (D i) (hg i) * (K i).relIndex (Subgroup.normalizer (T : Set G))) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : Finite (NormalizerQuotient T) := by
    obtain ⟨_, d, cs, hL⟩ := hG
    have : LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) (⊤ : ℕ∞) G := hL
    exact hT.finite_normalizerQuotient (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
  obtain ⟨b, hb⟩ := exists_degree_sub_eq_sum_of_finite_weyl hG hM hT.isTorus.isClosed hφ hψ hN hNi
    h hd hKc hTK D hK (fun y hyN hy hn => by
      obtain ⟨i, hi⟩ := hcov y hyN hy hn
      refine ⟨i, exists_normalizer_stabilizer_eq hy hi fun g hg' => ?_⟩
      refine (isMaximalTorusOf_of_isMaximalTorus hG (hKc i) hT (hTK i)).1.exists_normalizer_smul hG
        (hKc i) fun t ht => ?_
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq]
      simpa [mul_assoc] using hg' t ht) hg
  refine ⟨b, ?_⟩
  rw [← hb r' hr']
  exact degree_sub_eq_mul_of_isTorus hG hM hρ hφ hψ hN hNi h hT.isTorus r r' D₀ h₀ h₁

end TopComb.OrbitDegreeCompact
