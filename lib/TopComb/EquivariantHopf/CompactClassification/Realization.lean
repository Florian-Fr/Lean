module

public import TopComb.EquivariantHopf.CompactClassification.AdmissibleChange
public import TopComb.EquivariantHopf.CompactClassification.Extension
public import TopComb.Index.OrbitDegreeMaximalRank.MaximalRankFormula

/-!
# Realization of families of integers for compact Lie groups

Let a compact Lie group `G` with a maximal torus `T` act locally smoothly on a closed manifold `M`
and by linear isometries on `V`. The degrees of an equivariant map from `M` to the unit sphere of
`V` on the fixed sets `M^H`, for all groups `H` of maximal rank, can be changed by an arbitrary
family of integers which is indexed by the orbit types of maximal rank with equal dimensions.

* `TopComb.OrbitDegreeMaximalRank.exists_admissible_change_sum`: the realization for the admissible
  maps on `M^T`;
* `TopComb.OrbitDegreeMaximalRank.exists_equivariant_extension_admissible`: an admissible map on
  `M^T` which agrees with an equivariant map on `N ∩ M^T` is the restriction of an equivariant map
  on `M` which agrees with the given map on `N`;
* `TopComb.OrbitDegreeMaximalRank.exists_equivariant_degree_sub_eq_sum`: the realization for
  equivariant maps on `M`.

This is the realization in Theorem 5.5(c) of A. Kushkuley and Z. Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996, p. 108.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction TauCeti TopologicalSpace
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace TopComb.OrbitDegreeMaximalRank

open OrbitDegree OrbitDegreeCompact EquivHopf

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {T : Subgroup G}

/-! ### Admissible maps -/

section Admissible

variable (hT : IsClosed (T : Set G)) [Finite (NormalizerQuotient T)]

include hG hM hT

/-- **The change of an admissible map by one orbit, for a given normal model.** Let `a` be a point
of `M^T` with isotropy group `K` outside the closed invariant set `N`, let `M^K` be connected, and
let `D` be a normal model for `K` at any point of `M^K`. If `dim V^K ≥ 2`, the degrees of an
admissible map can be changed by the sum of the coefficients of `D` over the points of `G / K` which
are fixed by `H`, with either sign. -/
theorem exists_admissible_change_model {K : Subgroup G}
    (hn : ∀ g : G, (∀ x ∈ T, g⁻¹ * x * g ∈ K) →
      ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ K) = g)
    (hK : IsPreconnected (fixedSubMulAction K M : Set M)) {S : Type} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {a₀ : M} {τ₀ : LinearTube M S K a₀}
    (D₀ : NormalModel τ₀ ρ) (hdim : 2 ≤ finrank ℝ (fixedVec ρ K)) {a : fixedSubMulAction T M}
    (haK : stabilizer G (a : M) = K) {N : Set (fixedSubMulAction T M)} (hN : IsClosed N)
    (hNi : ∀ g : NormalizerQuotient T, ∀ x ∈ N, g • x ∈ N) (ha : a ∉ N)
    {ψ : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1)}
    (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ (ψ' : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1))
      (hψ' : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ'), EqOn ψ' ψ N ∧
      ∀ (H : Subgroup G) (hTH : T ≤ H) (r : FixedRow ρ M H),
        rowDeg r hTH ψ' hψ' - rowDeg r hTH ψ hψ = ε * fixedCosetCoeff r D₀ := by
  subst haK
  have := hG.isTopologicalGroup
  have hKc : IsClosed (stabilizer G (a : M) : Set G) :=
    TauCeti.isClosed_stabilizer (x := (a : M)) (continuous_id.smul continuous_const)
  obtain ⟨S', _, _, _, ⟨τ₁⟩⟩ := exists_linearTube_of_mem hG hM hKc (x := (a : M)) fun k hk => hk
  obtain ⟨τ, hτ⟩ := exists_isFixedTube hG hM hT τ₁
  obtain ⟨D, ε', hε', hD⟩ := exists_normalModel_of_isConnected hK
    (fun x hx => exists_linearTube_of_mem hG hM hKc hx) D₀ τ
  have hpos : 0 < finrank ℝ τ.fix := by
    have h := D.A.toLinearEquiv.finrank_eq
    rw [finrank_prod, finrank_self] at h
    omega
  obtain ⟨ψ', hψ', h₁, h₂⟩ := exists_admissible_unit_change hτ D (finite_fixedCosets hG hT hKc) hn
    hpos hψ hN hNi ha (ε := ε * ε') (by
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num)
  refine ⟨ψ', hψ', h₁, fun H hTH r => (h₂ H hTH r).trans ?_⟩
  rw [fixedCosetCoeff_eq_mul r hε' fun g hg => hD H g r hg]
  rcases hε' with rfl | rfl <;> ring

/-- **Realization for admissible maps.** Let `K i ≥ T` be finitely many closed subgroups with
normal models `D i`, such that `M^{K i}` is connected and `dim V^{K i} ≥ 2`, and let each `K i` be
the isotropy group of a point `a i` of `M^T` outside the closed invariant set `N`. For each family
of integers `c i` an admissible map `ψ` can be changed outside `N` such that, for all groups
`H ≥ T`, the degree on the `H`-fixed points changes by the sum of the products of `c i` and of the
sum of the coefficients of `D i` over the points of `G / K i` which are fixed by `H`. -/
theorem exists_admissible_change_sum
    (hn : ∀ K : Subgroup G, IsClosed (K : Set G) → T ≤ K → ∀ g : G, (∀ x ∈ T, g⁻¹ * x * g ∈ K) →
      ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ K) = g)
    {ι : Type*} [Fintype ι] {K : ι → Subgroup G}
    (hK : ∀ i, IsPreconnected (fixedSubMulAction (K i) M : Set M))
    {S : ι → Type} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
    [∀ i, FiniteDimensional ℝ (S i)] {a₀ : ι → M} {τ : ∀ i, LinearTube M (S i) (K i) (a₀ i)}
    (D : ∀ i, NormalModel (τ i) ρ) (hdim : ∀ i, 2 ≤ finrank ℝ (fixedVec ρ (K i)))
    {a : ι → fixedSubMulAction T M} (haK : ∀ i, stabilizer G (a i : M) = K i)
    {N : Set (fixedSubMulAction T M)} (hN : IsClosed N)
    (hNi : ∀ g : NormalizerQuotient T, ∀ x ∈ N, g • x ∈ N) (ha : ∀ i, a i ∉ N) (c : ι → ℤ)
    {ψ : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1)}
    (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ) :
    ∃ (ψ' : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1))
      (hψ' : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ'), EqOn ψ' ψ N ∧
      ∀ (H : Subgroup G) (hTH : T ≤ H) (r : FixedRow ρ M H),
        rowDeg r hTH ψ' hψ' - rowDeg r hTH ψ hψ = ∑ i, c i * fixedCosetCoeff r (D i) := by
  classical
  have := hG.isTopologicalGroup
  have step (i : ι) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
      {ψ : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1)}
      (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ) :=
    exists_admissible_change_model hG hM hT (hn (K i)
      (by
        rw [← haK i]
        exact TauCeti.isClosed_stabilizer (x := (a i : M)) (continuous_id.smul continuous_const))
      (by
        rw [← haK i]
        exact le_stabilizer (a i))) (hK i) (D i) (hdim i) (haK i) hN hNi (ha i) hψ hε
  -- a multiple of one type
  have type (i : ι) (m : ℤ) : ∀ {ψ : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1)}
      (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ),
      ∃ (ψ' : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1))
        (hψ' : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ'), EqOn ψ' ψ N ∧
        ∀ (H : Subgroup G) (hTH : T ≤ H) (r : FixedRow ρ M H),
          rowDeg r hTH ψ' hψ' - rowDeg r hTH ψ hψ = m * fixedCosetCoeff r (D i) := by
    induction m with
    | zero => exact fun {ψ} hψ => ⟨ψ, hψ, fun _ _ => rfl, fun H hTH r => by simp⟩
    | succ m ih =>
      intro ψ hψ
      obtain ⟨ψ₁, hψ₁, h₁, h₂⟩ := ih hψ
      obtain ⟨ψ₂, hψ₂, h₃, h₄⟩ := step i (Or.inl rfl) hψ₁
      exact ⟨ψ₂, hψ₂, h₃.trans h₁, fun H hTH r => by
        linear_combination h₂ H hTH r + h₄ H hTH r⟩
    | pred m ih =>
      intro ψ hψ
      obtain ⟨ψ₁, hψ₁, h₁, h₂⟩ := ih hψ
      obtain ⟨ψ₂, hψ₂, h₃, h₄⟩ := step i (Or.inr rfl) hψ₁
      exact ⟨ψ₂, hψ₂, h₃.trans h₁, fun H hTH r => by
        linear_combination h₂ H hTH r + h₄ H hTH r⟩
  -- the sum over the types
  have key (s : Finset ι) : ∃ (ψ' : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1))
      (hψ' : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ'), EqOn ψ' ψ N ∧
      ∀ (H : Subgroup G) (hTH : T ≤ H) (r : FixedRow ρ M H),
        rowDeg r hTH ψ' hψ' - rowDeg r hTH ψ hψ = ∑ i ∈ s, c i * fixedCosetCoeff r (D i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨ψ, hψ, fun _ _ => rfl, fun H hTH r => by simp⟩
    | insert i s hi ih =>
      obtain ⟨ψ₁, hψ₁, h₁, h₂⟩ := ih
      obtain ⟨ψ₂, hψ₂, h₃, h₄⟩ := type i (c i) hψ₁
      exact ⟨ψ₂, hψ₂, h₃.trans h₁, fun H hTH r => by
        rw [Finset.sum_insert hi]
        linear_combination h₂ H hTH r + h₄ H hTH r⟩
  exact key Finset.univ

end Admissible

/-! ### Extension to the manifold -/

variable [MulAction G (sphere (0 : V) 1)] [ContinuousSMul G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  {N : Set M} (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)

include hG hM hρ hN hNi

/-- **Extension of admissible maps.** Let `T` be a closed subgroup of `G` such that, for the closed
subgroups `K ≥ T`, the points of `G / K` which are fixed by `T` form one orbit of the normalizer of
`T`. Let `φ` be an equivariant map from `M` to the unit sphere `S` of `V`, and let `ψ` be an
admissible map on `M^T` which agrees with `φ` on `N ∩ M^T`, where `N` is closed and invariant. If
`dim M^H ≤ dim S^H + dim W(H)` for the isotropy groups `H` of the points outside `N`, there is an
equivariant map from `M` to `S` which agrees with `φ` on `N` and with `ψ` on `M^T`. -/
theorem exists_equivariant_extension_admissible
    (hn : ∀ K : Subgroup G, IsClosed (K : Set G) → T ≤ K → ∀ g : G, (∀ x ∈ T, g⁻¹ * x * g ∈ K) →
      ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ K) = g)
    (hd : ∀ x ∉ N, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (NormalizerQuotient (stabilizer G x)))
    {φ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ)
    {ψ : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1)}
    (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ)
    (h : ∀ x : fixedSubMulAction T M, (x : M) ∈ N → ((ψ x : fixedVec ρ T) : V) = φ x) :
    ∃ (F : C(M, sphere (0 : V) 1)) (hF : IsEquiv ρ F), EqOn F φ N ∧ fixedMap T F hF = ψ := by
  classical
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : MetrizableSpace M := metrizableSpace_of_isLocallySmooth hG hM
  let X := fixedSubMulAction T M
  -- the map on the translates of the fixed set
  let ψ₀ (x : X) : sphere (0 : V) 1 :=
    ⟨((ψ x : fixedVec ρ T) : V), by
      rw [mem_sphere_zero_iff_norm]
      exact mem_sphere_zero_iff_norm.mp (ψ x).2⟩
  have hψ₀c : Continuous ψ₀ := by fun_prop
  have hψ₀ (g : G) (x y : X) (hxy : g • (x : M) = y) : ψ₀ y = g • ψ₀ x := by
    obtain ⟨n, hnT, hng⟩ := hn (stabilizer G (x : M))
      (TauCeti.isClosed_stabilizer (x := (x : M)) (continuous_id.smul continuous_const))
      (le_stabilizer x) g fun t ht => by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, hxy, y.2 t ht, ← hxy, inv_smul_smul]
    have hk : n⁻¹ * g ∈ stabilizer G (x : M) := QuotientGroup.eq.mp hng
    have hnx : n • (x : M) = y := by
      rw [← hxy, ← mem_stabilizer_iff.mp hk, smul_smul, mul_inv_cancel_left,
        mem_stabilizer_iff.mp hk]
    have h₁ : ((⟨n, hnT⟩ : Subgroup.normalizer (T : Set G)) : NormalizerQuotient T) • x = y :=
      Subtype.ext hnx
    have h₂ : ((ψ y : fixedVec ρ T) : V) = ρ n (ψ x : fixedVec ρ T) := by
      rw [← h₁, hψ.smul]
      rfl
    have h₃ : ρ (n⁻¹ * g) ((ψ x : fixedVec ρ T) : V) = (ψ x : fixedVec ρ T) := hψ.mem x _ hk
    refine Subtype.ext ?_
    rw [hρ]
    change ((ψ y : fixedVec ρ T) : V) = ρ g (ψ x : fixedVec ρ T)
    rw [h₂]
    conv_lhs => rw [← h₃]
    rw [← rep_mul_apply, mul_inv_cancel_left]
  -- the map on the union
  let q : G × X → M := fun p => p.1 • (p.2 : M)
  have hq : Continuous q := by fun_prop
  have hXc : IsClosed (X : Set M) := isClosed_fixedSet T
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXc.isCompact
  have hqc : IsClosedMap q := hq.isClosedMap
  let f (x : M) : sphere (0 : V) 1 := if hx : ∃ p, q p = x then hx.choose.1 • ψ₀ hx.choose.2
    else φ x
  have hfq (p : G × X) : f (q p) = p.1 • ψ₀ p.2 := by
    have hx : ∃ p', q p' = q p := ⟨p, rfl⟩
    have h₁ : hx.choose.1 • (hx.choose.2 : M) = p.1 • (p.2 : M) := hx.choose_spec
    change (if hx : ∃ p', q p' = q p then hx.choose.1 • ψ₀ hx.choose.2 else φ (q p)) = _
    rw [dite_eq_left hx, hψ₀ (hx.choose.1⁻¹ * p.1) p.2 hx.choose.2 (by
      rw [mul_smul, ← h₁, inv_smul_smul]), smul_smul, mul_inv_cancel_left]
  have hfN (x : M) (hx : x ∈ N) : f x = φ x := by
    by_cases hx' : ∃ p, q p = x
    · obtain ⟨p, rfl⟩ := hx'
      have hp : (p.2 : M) ∈ N := by
        have h₁ := hNi p.1⁻¹ _ hx
        rwa [show p.1⁻¹ • q p = p.2 from inv_smul_smul _ _] at h₁
      rw [hfq]
      refine Subtype.ext ?_
      rw [hρ, show q p = p.1 • (p.2 : M) from rfl, hφ, ← h p.2 hp]
    · exact dite_eq_right hx'
  let A : Set M := N ∪ range q
  have hAc : IsClosed A := hN.union hqc.isClosed_range
  have hA (g : G) (x : M) (hx : x ∈ A) : g • x ∈ A := by
    rcases hx with hx | ⟨p, rfl⟩
    · exact Or.inl (hNi g x hx)
    · exact Or.inr ⟨(g * p.1, p.2), mul_smul _ _ _⟩
  have hfc : ContinuousOn f A := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hN hqc.isClosed_range
    · exact φ.continuous.continuousOn.congr hfN
    · rw [continuousOn_iff_continuous_domRestrict]
      have h₁ : IsQuotientMap (rangeFactorization q) :=
        (hq.subtype_mk _).isClosedMap.isQuotientMap (hq.subtype_mk _) rangeFactorization_surjective
      rw [h₁.continuous_iff]
      exact (by fun_prop : Continuous fun p : G × X => p.1 • ψ₀ p.2).congr fun p => (hfq p).symm
  have hfg (g : G) (x : M) (hx : x ∈ A) : f (g • x) = g • f x := by
    rcases hx with hx | ⟨p, rfl⟩
    · rw [hfN x hx, hfN _ (hNi g x hx)]
      exact Subtype.ext (by rw [hφ, hρ])
    · rw [hfq]
      exact (congrArg f (mul_smul g p.1 (p.2 : M)).symm).trans
        ((hfq (g * p.1, p.2)).trans (mul_smul _ _ _))
  obtain ⟨F, hF, hFA⟩ := exists_equivariant_extension_unitSphere_of_lie hG hρ hAc hA
    ((hM.finite_image_orbitTypeOf hG isCompact_univ).subset (image_mono (subset_univ _)))
    (fun x hx => hd x fun h' => hx (Or.inl h')) ⟨A.domRestrict f, hfc.domRestrict⟩
    fun g a => hfg g a a.2
  have hF' : IsEquiv ρ F := fun g x => by rw [hF, hρ]
  refine ⟨F, hF', fun x hx => (hFA ⟨x, Or.inl hx⟩).trans (hfN x hx), ?_⟩
  refine ContinuousMap.ext fun x => Subtype.ext (Subtype.ext ?_)
  have h₁ : (x : M) = q (1, x) := (one_smul G (x : M)).symm
  have h₂ : F x = ψ₀ x := by
    rw [show F x = f x from hFA ⟨x, Or.inr ⟨(1, x), h₁.symm⟩⟩]
    conv_lhs => rw [h₁]
    rw [hfq, one_smul]
  have h₃ : (F x : V) = ψ₀ x := congrArg Subtype.val h₂
  exact h₃

/-- **Realization of families of integers for compact Lie groups** (Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Theorem 5.5(c), 1996). Let `T` be a
maximal torus of the compact Lie group `G`, let `N` be a closed invariant subset of the closed
manifold `M`, and suppose that `dim M^H ≤ dim S^H + dim W(H)` for the isotropy groups `H` of the
points outside `N`. Let `K i ≥ T` be finitely many representatives of orbit types of points outside
`N`, with normal models `D i`, such that `M^{K i}` is connected and `dim S^{K i} ≥ 1`. For every
equivariant map `φ` from `M` to `S` and for all integers `c i` there is an equivariant map `ψ` which
agrees with `φ` on `N` such that, for all groups `H` which contain a conjugate of `T` at once, the
difference of the degrees on `M^H` is the sum of the products of `c i` and of the sum of the
coefficients of `D i` over the points of `G / K i` which are fixed by `H`. -/
theorem exists_equivariant_degree_sub_eq_sum (hT : IsMaximalTorus T)
    (hd : ∀ x ∉ N, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (NormalizerQuotient (stabilizer G x)))
    {ι : Type*} [Fintype ι] {K : ι → Subgroup G} (hTK : ∀ i, T ≤ K i)
    (hKN : ∀ i, ∃ x ∉ N, orbitTypeOf G x = OrbitType.mk (K i))
    (hK : ∀ i, IsPreconnected (fixedSubMulAction (K i) M : Set M))
    {S : ι → Type} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
    [∀ i, FiniteDimensional ℝ (S i)] {a₀ : ι → M} {τ : ∀ i, LinearTube M (S i) (K i) (a₀ i)}
    (D : ∀ i, NormalModel (τ i) ρ) (hdim : ∀ i, 2 ≤ finrank ℝ (fixedVec ρ (K i))) (c : ι → ℤ)
    {φ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) :
    ∃ (ψ : C(M, sphere (0 : V) 1)) (hψ : IsEquiv ρ ψ), EqOn ψ φ N ∧
      ∀ H : Subgroup G, OrbitType.mk T ≤ OrbitType.mk H → ∀ r : FixedRow ρ M H,
        r.deg ψ hψ - r.deg φ hφ = ∑ i, c i * fixedCosetCoeff r (D i) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : Finite (NormalizerQuotient T) := by
    obtain ⟨_, d, cs, hL⟩ := hG
    have : LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) (⊤ : ℕ∞) G := hL
    exact hT.finite_normalizerQuotient (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
  have hn (K : Subgroup G) (hKc : IsClosed (K : Set G)) (hTK : T ≤ K) (g : G)
      (hg : ∀ x ∈ T, g⁻¹ * x * g ∈ K) :
      ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ K) = g := by
    refine (isMaximalTorusOf_of_isMaximalTorus hG hKc hT hTK).1.exists_normalizer_smul hG
      hKc fun t ht => ?_
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq]
    simpa [mul_assoc] using hg t ht
  -- points with the given isotropy groups
  have hpt (i : ι) : ∃ a : fixedSubMulAction T M, stabilizer G (a : M) = K i ∧ (a : M) ∉ N := by
    obtain ⟨x, hx, hxK⟩ := hKN i
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp hxK
    rw [← stabilizer_smul_eq_stabilizer_map_conj] at hg
    refine ⟨⟨g • x, fun t ht => ?_⟩, hg, fun h' => hx ?_⟩
    · have h₁ : t ∈ stabilizer G (g • x) := hg ▸ hTK i ht
      exact h₁
    · have h₁ := hNi g⁻¹ _ h'
      rwa [inv_smul_smul] at h₁
  choose a haK haN using hpt
  obtain ⟨ψ', hψ', h₁, h₂⟩ := exists_admissible_change_sum hG hM hT.isTorus.isClosed hn hK D hdim
    haK (N := Subtype.val ⁻¹' N) (hN.preimage continuous_subtype_val) (fun γ x hx => by
      induction γ using QuotientGroup.induction_on with | H n =>
      exact hNi n x hx) haN c (isAdmissibleSphereMap_fixedMap hφ)
  obtain ⟨ψ, hψ, h₃, h₄⟩ := exists_equivariant_extension_admissible hG hM hρ hN hNi hn hd hφ hψ'
    fun x hx => congrArg (fun v : sphere (0 : fixedVec ρ T) 1 => ((v : fixedVec ρ T) : V))
      (h₁ hx)
  subst h₄
  refine ⟨ψ, hψ, h₃, fun H hTH r => ?_⟩
  obtain ⟨n, hn'⟩ := orbitType_mk_le_mk_iff.mp hTH
  let H' : Subgroup G := H.comap (MulAut.conj n).toMonoidHom
  have hH' (x : G) : x ∈ H' ↔ n * x * n⁻¹ ∈ H := Iff.rfl
  have h₅ := h₂ H' (Subgroup.map_le_iff_le_comap.mp hn') (translateRow r hH')
  rw [rowDeg_fixedMap _ _ hψ, rowDeg_fixedMap _ _ hφ,
    (translateRow_concordant r hH').deg_eq hψ, (translateRow_concordant r hH').deg_eq hφ] at h₅
  rw [h₅]
  exact Finset.sum_congr rfl fun i _ => by rw [fixedCosetCoeff_translateRow]

end TopComb.OrbitDegreeMaximalRank
