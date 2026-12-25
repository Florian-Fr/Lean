module

public import TopComb.Index.OrbitDegreeMaximalRank.LocalData

/-!
# The degrees on all fixed sets of maximal rank

Let a compact Lie group `G` with a maximal torus `T` act on a compact manifold `M` by a locally
smooth action and on the unit sphere of an orthogonal representation `V`, and let `φ` and `ψ` be
equivariant maps from `M` to this sphere which are related on a closed invariant set `N`. Suppose
that `dim M^K ≤ dim S(V^K)` for the isotropy groups `K ≥ T` of the points outside `N`. There is one
family of integers `b(K)`, for the orbit types `(K)` of maximal rank with equal dimensions, such
that for all groups `H` of maximal rank

`deg ψ^H - deg φ^H = ∑ b(K) ∑ α(K, g⁻¹ H g)`,

where the second sum is over the points `g K` of `G / K` which are fixed by `H`. For finite groups
`G` this is Theorem 3.1 of Kushkuley and Balanov, and for compact Lie groups it is the statement
from which parts (b) and (c) of Theorem 3.2 follow with a common family of integers.

* `TopComb.OrbitDegreeMaximalRank.translateRow`: the degree data of a conjugate group;
* `TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_translateRow`: the coefficients in these data;
* `TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_card_mul`: the sum if the fixed points of
  `G / K` form one orbit of the normalizer;
* `TopComb.OrbitDegreeMaximalRank.exists_degree_sub_eq_sum_of_maximalRank`: the formula.

## References

* A. M. Kushkuley, Z. I. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
  Lecture Notes in Mathematics 1632, Springer, 1996, Theorems 3.1 and 3.2.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace TopComb.OrbitDegreeMaximalRank

open OrbitDegree OrbitDegreeCompact

/-! ### Conjugate groups -/

section Translate

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [T2Space M] [MulAction G M]
  [ContinuousConstSMul G M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {H H' : Subgroup G} {n : G}

/-- **The degree data of a conjugate group.** The orientations of `M^H` and `S(V^H)` are carried to
the fixed sets of `H' = n⁻¹ H n` by the translation by `n`. -/
def translateRow (r : FixedRow ρ M H) (hn : ∀ x, x ∈ H' ↔ n * x * n⁻¹ ∈ H) : FixedRow ρ M H' :=
  rowTransfer r (fixTranslate M hn) (vecTranslate ρ hn)

variable [CompactSpace M]

theorem translateRow_concordant (r : FixedRow ρ M H) (hn : ∀ x, x ∈ H' ↔ n * x * n⁻¹ ∈ H) :
    r.Concordant (translateRow r hn) hn := fun φ =>
  rowTransfer_degree r (fixTranslate M hn) (vecTranslate ρ hn) φ

variable [FiniteDimensional ℝ V] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] {K : Subgroup G} {a : M} {τ : LinearTube M S K a}

/-- The sums of the coefficients over the fixed points of `G / K` are the same for conjugate groups
with concordant orientations. -/
theorem fixedCosetCoeff_translateRow (r : FixedRow ρ M H) (hn : ∀ x, x ∈ H' ↔ n * x * n⁻¹ ∈ H)
    (D : NormalModel τ ρ) : fixedCosetCoeff (translateRow r hn) D = fixedCosetCoeff r D := by
  let e : {q : G ⧸ K // ∀ h ∈ H', q.out⁻¹ * h * q.out ∈ K} ≃
      {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K} :=
    (MulAction.toPerm n).subtypeEquiv fun q => by
      rw [out_conj_mem_iff, out_conj_mem_iff]
      constructor
      · intro h x hx
        have h₁ := h (n⁻¹ * x * n) ((hn _).mpr (by simpa [mul_assoc] using hx))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at h₁
        exact h₁
      · intro h x hx
        have h₁ : (n * x * n⁻¹) • n • q = n • q := h _ ((hn x).mp hx)
        rw [mul_smul, inv_smul_smul, mul_smul] at h₁
        exact smul_left_cancel n h₁
  rw [fixedCosetCoeff, fixedCosetCoeff, ← finsum_comp_equiv e]
  refine finsum_congr fun q => ?_
  have hq : ∀ h ∈ H, (n * q.1.out)⁻¹ * h * (n * q.1.out) ∈ K := fun h hh => by
    have h₁ := q.2 (n⁻¹ * h * n) ((hn _).mpr (by simpa [mul_assoc] using hh))
    simpa [mul_assoc] using h₁
  rw [FixedRow.coeff_translate (translateRow_concordant r hn) D hq q.2 rfl]
  refine r.coeff_mul_right D (e q).2 hq (QuotientGroup.eq.mp ?_)
  rw [QuotientGroup.out_eq']
  change n • q.1 = ((n * q.1.out : G) : G ⧸ K)
  conv_lhs => rw [← QuotientGroup.out_eq' q.1]
  rfl

/-- If the points of `G / K` which are fixed by `H` form one orbit of the normalizer of `H`, and if
the orientations are concordant with the action of the normalizer, all summands are equal. -/
theorem fixedCosetCoeff_eq_card_mul (r : FixedRow ρ M H) (hr : r.NormalizerConcordant)
    (D : NormalModel τ ρ) {g : G} (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K)
    (h : ∀ g' : G, (∀ h ∈ H, g'⁻¹ * h * g' ∈ K) →
      ∃ n ∈ Subgroup.normalizer (H : Set G), ∃ k ∈ K, g' = n * g * k) :
    fixedCosetCoeff r D =
      Nat.card {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K} * r.coeff D hg := by
  classical
  have h₁ (q : {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}) :
      r.coeff D q.2 = r.coeff D hg := by
    obtain ⟨n, hn, k, hk, hq⟩ := h _ q.2
    have hn' : ∀ x, x ∈ H ↔ n * x * n⁻¹ ∈ H := fun x => Subgroup.mem_normalizer_iff.mp hn x
    have hng : ∀ h ∈ H, (n * g)⁻¹ * h * (n * g) ∈ K := fun x hx => by
      have h₂ := hg (n⁻¹ * x * n) ((hn' _).mpr (by simpa [mul_assoc] using hx))
      simpa [mul_assoc] using h₂
    rw [FixedRow.coeff_translate (hr n hn') D hng hg rfl]
    exact r.coeff_mul_right D hng q.2 (by rw [hq, inv_mul_cancel_left]; exact hk)
  rw [fixedCosetCoeff, finsum_congr h₁]
  cases finite_or_infinite {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K} with
  | inl hf =>
    let _ := Fintype.ofFinite {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rfl
  | inr hf =>
    rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, zero_mul]
    by_cases h₀ : r.coeff D hg = 0
    · rw [h₀, finsum_zero]
    · refine finsum_of_infinite_support ?_
      rw [Function.support_const h₀]
      exact infinite_univ

/-- If no point of `G / K` is fixed by `H`, the sum is zero. -/
theorem fixedCosetCoeff_eq_zero (r : FixedRow ρ M H) (D : NormalModel τ ρ)
    (h : ∀ g : G, ¬ ∀ h ∈ H, g⁻¹ * h * g ∈ K) : fixedCosetCoeff r D = 0 := by
  have : IsEmpty {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K} := ⟨fun q => h _ q.2⟩
  exact finsum_of_isEmpty _

end Translate

/-! ### The formula -/

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {T : Subgroup G} {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ)
  (hψ : IsEquiv ρ ψ) {N : Set M} (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)

include hG hM hN hNi

/-- **One family of integers for all groups above `T`.** Let `T` be a closed subgroup of the compact
Lie group `G` with finite Weyl group, such that for the closed subgroups `K ≥ T` the points of
`G / K` which are fixed by `T` form one orbit of the normalizer of `T`; a maximal torus has these
properties. Suppose that `dim M^K ≤ dim S(V^K)` for the isotropy groups `K ≥ T` of the points
outside the closed invariant set `N`, and that each such group for which the dimensions are equal is
conjugate to a member `K i ≥ T` of a finite family, with `M^{K i}` connected and with a normal model
`D i`. For equivariant maps `φ` and `ψ` which are related on `N` there are integers `b i` such that,
for all groups `H ≥ T` at once, the difference of the degrees on `M^H` is the sum of the products of
`b i` and of the sum of the coefficients of `D i` over the points of `G / K i` which are fixed
by `H`. -/
theorem exists_degree_sub_eq_sum_above (h : Related ρ N φ ψ) (hT : IsClosed (T : Set G))
    [Finite (NormalizerQuotient T)]
    (hn : ∀ K : Subgroup G, IsClosed (K : Set G) → T ≤ K → ∀ g : G, (∀ x ∈ T, g⁻¹ * x * g ∈ K) →
      ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ K) = g)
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
      ∃ i, orbitTypeOf G y = OrbitType.mk (K i)) :
    ∃ b : ι → ℤ, ∀ (H : Subgroup G), T ≤ H → ∀ r : FixedRow ρ M H,
      r.deg ψ hψ - r.deg φ hφ = ∑ i, b i * fixedCosetCoeff r (D i) := by
  classical
  have := hG.isTopologicalGroup
  have : MetrizableSpace M := metrizableSpace_of_isLocallySmooth hG hM
  have hf := finite_isotropy_fixed hG hM hT
  let X := fixedSubMulAction T M
  let N' : Set X := Subtype.val ⁻¹' N
  have key (x : X) : ∃ w : ι → ℤ, x ∉ N' → ∃ γ : NormalizerQuotient T,
      HasLocalChange (weylIsometry T ρ) (isotropyVec ρ T) (isotropyDepth T) (rowsDeg ρ T) (γ • x)
        fun p => ∑ i, w i * fixedCosetCoeff p.1.2 (D i) := by
    by_cases hx : x ∈ N'
    · exact ⟨0, fun h => (h hx).elim⟩
    have hxc : IsClosed (stabilizer G (x : M) : Set G) :=
      TauCeti.isClosed_stabilizer (x := (x : M)) (continuous_id.smul continuous_const)
    obtain ⟨S, _, _, _, ⟨τ₁⟩⟩ := exists_linearTube_of_mem hG hM hxc (x := (x : M)) fun k hk => hk
    -- the dimension of the fixed set near `x`
    have hdim : ((finrank ℝ τ₁.fix : ℕ) : WithBot ℕ∞) ≤
        coveringDim (fixedSubMulAction (stabilizer G (x : M)) M) := by
      let e := (toEuclidean (E := τ₁.fix)).symm
      have he : IsEmbedding (id : fixedSubMulAction (stabilizer G (x : M)) M → _) := .id
      exact IsLocallyEuclideanAt.le_coveringDim_of_isEmbedding he
        ⟨_, τ₁.isOpenEmbedding_fix.comp e.toHomeomorph.isOpenEmbedding, mem_range_self 0⟩
    rcases (hd x hx x.2 _ hdim).lt_or_eq with hlt | heq
    · refine ⟨0, fun _ => ⟨1, ?_⟩⟩
      obtain ⟨τ₂, hτ₂⟩ := exists_isFixedTube hG hM hT τ₁
      have h₁ : finrank ℝ τ₂.fix = finrank ℝ τ₁.fix :=
        finrank_eq_of_isOpenEmbedding_of_eq τ₂.isOpenEmbedding_fix τ₁.isOpenEmbedding_fix
          (u := 0) (v := 0) (Subtype.ext (τ₂.apply_zero.trans τ₁.apply_zero.symm))
      have h₂ := hasLocalChange_of_lt (ρ := ρ) hf hτ₂ (by rwa [h₁])
      rw [one_smul]
      convert h₂ using 1
      funext p
      simp
    · obtain ⟨i, hi⟩ := hcov x hx x.2 ⟨_, hdim, heq.symm⟩
      obtain ⟨n, hnT, hni⟩ := exists_normalizer_stabilizer_eq (le_stabilizer x) hi
        (hn (K i) (hKc i) (hTK i))
      refine ⟨Pi.single i 1, fun _ =>
        ⟨((⟨n, hnT⟩ : Subgroup.normalizer (T : Set G)) : NormalizerQuotient T), ?_⟩⟩
      have h₂ := hasLocalChange_of_model hG hM hT
        (a := (((⟨n, hnT⟩ : Subgroup.normalizer (T : Set G)) : NormalizerQuotient T) • x)) hni
        (hn (K i) (hKc i) (hTK i)) (hK i) (D i)
      convert h₂ using 1
      funext p
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
        fun h => (h (Finset.mem_univ i)).elim, Pi.single_eq_same, one_mul]
  choose w hw using key
  obtain ⟨c, -, hc⟩ := exists_sub_eq_sum_orbits (d := rowsDeg ρ T)
    (fun p φ ψ hφ hψ h => rowDeg_eq_of_related p.1.2 p.2 hφ hψ h) (isClosed_le_isotropyDepth hf)
    isotropyDepth_smul (isotropyDepth_le hf) (isAdmissibleSphereMap_fixedMap hφ)
    (isAdmissibleSphereMap_fixedMap hψ) (N := N') (hN.preimage continuous_subtype_val)
    (fun γ x hx => by
      induction γ using QuotientGroup.induction_on with | H n =>
      exact hNi n x hx)
    (admissibleRelated_fixedMap hφ hψ h)
    (fun x p => ∑ i, w x i * fixedCosetCoeff p.1.2 (D i)) hw
  refine ⟨fun i => c.sum fun x n => n * w x i, fun H hTH r => ?_⟩
  refine (hc ⟨⟨H, r⟩, hTH⟩).trans ?_
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- **One family of integers for all groups of maximal rank.** Let `T` be a maximal torus of the
compact Lie group `G`. Suppose that `dim M^K ≤ dim S(V^K)` for the isotropy groups `K ≥ T` of the
points outside the closed invariant set `N`, and that each such group for which the dimensions are
equal is conjugate to a member `K i ≥ T` of a finite family, with `M^{K i}` connected and with a
normal model `D i`. For equivariant maps `φ` and `ψ` which are related on `N` there are integers
`b i` such that, for all groups `H` which contain a conjugate of `T` at once, the difference of the
degrees on `M^H` is the sum of the products of `b i` and of the sum of the coefficients of `D i`
over the points of `G / K i` which are fixed by `H`. -/
theorem exists_degree_sub_eq_sum_of_maximalRank (h : Related ρ N φ ψ) (hT : IsMaximalTorus T)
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
      ∃ i, orbitTypeOf G y = OrbitType.mk (K i)) :
    ∃ b : ι → ℤ, ∀ (H : Subgroup G), OrbitType.mk T ≤ OrbitType.mk H → ∀ r : FixedRow ρ M H,
      r.deg ψ hψ - r.deg φ hφ = ∑ i, b i * fixedCosetCoeff r (D i) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : Finite (NormalizerQuotient T) := by
    obtain ⟨_, d, cs, hL⟩ := hG
    have : LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) (⊤ : ℕ∞) G := hL
    exact hT.finite_normalizerQuotient (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
  obtain ⟨b, hb⟩ := exists_degree_sub_eq_sum_above hG hM hφ hψ hN hNi h hT.isTorus.isClosed
    (fun K hKc hTK g hg => by
      refine (isMaximalTorusOf_of_isMaximalTorus hG hKc hT hTK).1.exists_normalizer_smul hG
        hKc fun t ht => ?_
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq]
      simpa [mul_assoc] using hg t ht) hd hKc hTK D hK hcov
  refine ⟨b, fun H hTH r => ?_⟩
  obtain ⟨n, hn⟩ := orbitType_mk_le_mk_iff.mp hTH
  let H' : Subgroup G := H.comap (MulAut.conj n).toMonoidHom
  have hH' (x : G) : x ∈ H' ↔ n * x * n⁻¹ ∈ H := Iff.rfl
  have h₁ := hb H' (Subgroup.map_le_iff_le_comap.mp hn) (translateRow r hH')
  rw [(translateRow_concordant r hH').deg_eq hψ, (translateRow_concordant r hH').deg_eq hφ] at h₁
  rw [h₁]
  exact Finset.sum_congr rfl fun i _ => by rw [fixedCosetCoeff_translateRow]

end TopComb.OrbitDegreeMaximalRank
