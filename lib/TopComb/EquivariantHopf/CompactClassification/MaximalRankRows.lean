module

public import TopComb.AdditiveInvariant.GComplex.Free
public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointBijection
public import TopComb.EquivariantHopf.ManifoldClassification.Realization
public import TopComb.Index.OrbitDegreeMaximalRank.CollapseTarget
public import TopComb.Index.OrbitDegreeMaximalRank.MaximalRankFormula

/-!
# Dimensions of fixed sets and diagonal coefficients for compact Lie groups

Let a compact Lie group `G` act locally smoothly on a closed manifold `M` and by linear isometries
on `V`.

* `TopComb.OrbitDegreeCompact.exists_coveringDim_fixed_le`: if the Weyl group of `T` is finite,
  there is a point `y` in each nonempty open subset of the connected set `M^T` such that
  `dim M^T ≤ dim M^{G_y}`;
* `TopComb.OrbitDegreeCompact.coveringDim_normalizerQuotient_congr`: the dimension of the Weyl
  group depends only on the conjugacy class;
* `TopComb.OrbitDegreeMaximalRank.coeff_eq_one_or_of_finrank_eq`: the coefficient of a normal model
  for `K` in the row of `H ≤ K` is `1` or `-1` if `V^K = V^H`;
* `TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_ne_zero`: a condition under which the contribution
  of `K` in the row of `H` is different from zero;
* `TopComb.OrbitDegreeMaximalRank.forall_deg_eq_iff_of_lie`: a family of integers as in the degree
  formula is zero if and only if the degrees on the corresponding fixed sets agree.

These statements are used for Theorem 5.5(b) and (d) of A. Kushkuley and Z. Balanov, *Geometric
Methods in Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996,
pp. 107–108.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction TauCeti TopologicalSpace Filter
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

/-! ### Dimensions -/

section Weyl

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A finite Weyl group of a closed subgroup has the dimension zero. -/
theorem coveringDim_normalizerQuotient_eq_zero [IsTopologicalGroup G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) [Finite (NormalizerQuotient H)] :
    coveringDim (NormalizerQuotient H) = 0 := by
  have : IsClosed (H.subgroupOf (Subgroup.normalizer (H : Set G)) :
      Set (Subgroup.normalizer (H : Set G))) := hH.preimage continuous_subtype_val
  have : T1Space (NormalizerQuotient H) :=
    inferInstanceAs (T1Space (_ ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))))
  exact coveringDim_eq_zero_of_finite_of_t1Space _

/-- The homomorphism of the Weyl groups which is induced by the conjugation by `g`. -/
def normalizerQuotientConj {H H' : Subgroup G} (g : G) (h : ∀ x, x ∈ H ↔ g * x * g⁻¹ ∈ H') :
    NormalizerQuotient H →* NormalizerQuotient H' :=
  QuotientGroup.map _ _
    (((MulAut.conj g).toMonoidHom.comp (Subgroup.normalizer (H : Set G)).subtype).codRestrict
      (Subgroup.normalizer (H' : Set G)) fun n => Subgroup.mem_normalizer_iff.mpr fun x => by
        have h₁ := Subgroup.mem_normalizer_iff.mp n.2 (g⁻¹ * x * g)
        rw [h, h] at h₁
        simpa [mul_assoc] using h₁)
    fun n hn => (h n).mp hn

theorem continuous_normalizerQuotientConj [IsTopologicalGroup G] {H H' : Subgroup G} (g : G)
    (h : ∀ x, x ∈ H ↔ g * x * g⁻¹ ∈ H') : Continuous (normalizerQuotientConj g h) := by
  refine continuous_quot_lift _ (QuotientGroup.continuous_mk.comp ?_)
  refine Continuous.subtype_mk (?_ : Continuous fun n : Subgroup.normalizer (H : Set G) =>
    g * (n : G) * g⁻¹) _
  fun_prop

/-- The dimension of the Weyl group depends only on the conjugacy class of the subgroup. -/
theorem coveringDim_normalizerQuotient_congr [IsTopologicalGroup G] {H H' : Subgroup G}
    (h : OrbitType.mk H = OrbitType.mk H') :
    coveringDim (NormalizerQuotient H) = coveringDim (NormalizerQuotient H') := by
  obtain ⟨g, rfl⟩ := orbitType_mk_eq_mk_iff.mp h
  have h₁ (x : G) : x ∈ H ↔ g * x * g⁻¹ ∈ H.map (MulAut.conj g).toMonoidHom := by
    constructor
    · exact fun hx => ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      rwa [(MulAut.conj g).injective hxy] at hy
  have h₂ (x : G) : x ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g⁻¹⁻¹ ∈ H := by
    rw [h₁]
    simp [mul_assoc]
  let e : NormalizerQuotient H ≃ₜ NormalizerQuotient (H.map (MulAut.conj g).toMonoidHom) :=
    { toFun := normalizerQuotientConj g h₁
      invFun := normalizerQuotientConj g⁻¹ h₂
      left_inv := fun x => by
        induction x using QuotientGroup.induction_on with | H n =>
        refine congrArg QuotientGroup.mk (Subtype.ext ?_)
        change g⁻¹ * (g * n * g⁻¹) * g⁻¹⁻¹ = n
        group
      right_inv := fun x => by
        induction x using QuotientGroup.induction_on with | H n =>
        refine congrArg QuotientGroup.mk (Subtype.ext ?_)
        change g * (g⁻¹ * n * g⁻¹⁻¹) * g⁻¹ = n
        group
      continuous_toFun := continuous_normalizerQuotientConj g h₁
      continuous_invFun := continuous_normalizerQuotientConj g⁻¹ h₂ }
  exact e.coveringDim_congr

end Weyl

section Dimension

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] (hM : IsLocallySmooth G M)

include hG hM

/-- **Generic points of a fixed set.** Let the Weyl group of the closed subgroup `T` be finite, and
let `M^T` be connected. In each open set `O` which meets `M^T` there is a point `y` of `M^T` such
that the dimension of `M^T` is at most that of `M^{G_y}`. -/
theorem exists_coveringDim_fixed_le {T : Subgroup G} (hT : IsClosed (T : Set G))
    [Finite (NormalizerQuotient T)] (hconn : IsPreconnected (fixedSubMulAction T M : Set M))
    {O : Set M} (hO : IsOpen O) {x : M} (hx : x ∈ O) (hxT : x ∈ fixedSubMulAction T M) :
    ∃ y ∈ O, T ≤ stabilizer G y ∧ coveringDim (fixedSubMulAction T M) ≤
      coveringDim (fixedSubMulAction (stabilizer G y) M) := by
  have : MetrizableSpace M := metrizableSpace_of_isLocallySmooth hG hM
  obtain ⟨y, hyO, hyT, hy⟩ := exists_isotropy_eventually_eq hG hM hT le_rfl hO hx hxT
  obtain ⟨S, _, _, _, ⟨τ⟩⟩ := exists_linearTube_of_mem hG hM hT hyT
  refine ⟨y, hyO, fun g hg => hyT g hg, ?_⟩
  rw [OrbitDegreeMaximalRank.coveringDim_fixed_eq_finrank hG hM hT hconn τ]
  obtain ⟨φ, hφ, -, hφW⟩ := (τ.isLocallyEuclideanAt).exists_subset
    (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (show {z | z ∈ fixedSubMulAction T M → stabilizer G z = stabilizer G y} ∈ 𝓝 y from hy))
  let f : EuclideanSpace ℝ (Fin (finrank ℝ τ.fix)) → fixedSubMulAction (stabilizer G y) M :=
    fun v => ⟨φ v, fun g hg => by
      have h := hφW (mem_range_self v) (φ v).2
      rw [← h] at hg
      exact hg⟩
  have hf : IsEmbedding f := by
    have h : IsEmbedding fun v => (φ v : M) := IsEmbedding.subtypeVal.comp hφ.isEmbedding
    exact IsEmbedding.subtypeVal.of_comp_iff.mp h
  exact IsLocallyEuclideanAt.le_coveringDim_of_isEmbedding hf (x := 0)
    ⟨id, IsOpenEmbedding.id, 0, rfl⟩

end Dimension

end TopComb.OrbitDegreeCompact

namespace TopComb.OrbitDegreeMaximalRank

open OrbitDegree OrbitDegreeCompact

/-! ### Coefficients -/

section Coefficients

variable {G : Type*} [Group G] {M V S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {K H : Subgroup G} {a : M} {τ : LinearTube M S K a}

/-- **Coefficients of absolute value one.** Let `H ≤ K` and `dim V^K = dim V^H`. The coefficient of
the centre of a normal model for `K` in the row of `H` is `1` or `-1`. -/
theorem coeff_eq_one_or_of_finrank_eq (r : FixedRow ρ M H) (D : NormalModel τ ρ) (hHK : H ≤ K)
    (hV : finrank ℝ (fixedVec ρ K) = finrank ℝ (fixedVec ρ H))
    (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K) : r.coeff D hg = 1 ∨ r.coeff D hg = -1 := by
  let _ := r.chart τ hg
  have hle : τ.fix ≤ τ.fixAt H 1 := fun t ht k _ => ht k (Subgroup.mem_top k)
  have hfix : τ.fix = τ.fixAt H 1 := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h₁ := D.A.toLinearEquiv.finrank_eq
    have h₂ := (r.finrank_fixAt_prod τ hg).trans r.fact.out.symm
    rw [finrank_prod, finrank_self] at h₁ h₂
    omega
  have hVe : fixedVec ρ K = fixedVec ρ H :=
    Submodule.eq_of_le_of_finrank_eq (fun v hv g hg => hv g (hHK hg)) hV
  let L : τ.fixAt H 1 × ℝ ≃ₜ fixedVec ρ H :=
    (((Homeomorph.refl S).subtype fun t => by
      rw [hfix]
      rfl).prodCongr (Homeomorph.refl ℝ)).trans
      (D.A.toHomeomorph.trans ((Homeomorph.refl V).subtype fun v => by
        rw [hVe]
        rfl))
  have hL : D.std hg (ContinuousMap.id _) = (L : C(τ.fixAt H 1 × ℝ, fixedVec ρ H)) := by
    ext x : 2
    have hx : (x.1 : S) ∈ τ.fix := hfix.ge x.1.2
    change ρ 1 (D.A (τ.proj x.1, x.2) + D.c x.1) = D.A (⟨x.1, hx⟩, x.2)
    rw [D.c_eq_zero_iff.mpr hx, add_zero, map_one,
      show τ.proj x.1 = ⟨x.1, hx⟩ from τ.proj_coe ⟨x.1, hx⟩]
    rfl
  have h0 : L 0 = 0 := by
    refine Subtype.ext ?_
    change ((D.A 0 : fixedVec ρ K) : V) = 0
    rw [map_zero]
    rfl
  have h := OrientationCalculus.localDegree_homeomorph_eq_one_or
    (r.oP.comap (τ.isOpenEmbedding_cyl hg)) r.oV r.finrank_prod r.fact.out L 0
  rw [h0, ← hL] at h
  change r.sign * _ = 1 ∨ r.sign * _ = -1
  rcases r.sign_eq with hs | hs <;> rcases h with h | h <;> rw [hs, h] <;> simp

/-- **Contributions which are different from zero.** Let `H ≤ K` and `dim V^K = dim V^H`, and let
the points of `G / K` fixed by `H` form a finite set and one orbit of the normalizer of `H`.
If the action of this normalizer is concordant with the orientations of `M^H` and `S^H`, the sum of
the coefficients over these points is different from zero. -/
theorem fixedCosetCoeff_ne_zero (r : FixedRow ρ M H) (hr : r.NormalizerConcordant)
    (D : NormalModel τ ρ) (hHK : H ≤ K)
    (hV : finrank ℝ (fixedVec ρ K) = finrank ℝ (fixedVec ρ H))
    (hf : {q : G ⧸ K | ∀ h ∈ H, h • q = q}.Finite)
    (hn : ∀ g : G, (∀ h ∈ H, g⁻¹ * h * g ∈ K) →
      ∃ n ∈ Subgroup.normalizer (H : Set G), (n : G ⧸ K) = g) : fixedCosetCoeff r D ≠ 0 := by
  have h₁ : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K := fun h hh => by simpa using hHK hh
  have h₂ := fixedCosetCoeff_eq_card_mul r hr D h₁ fun g hg => by
    obtain ⟨n, hnH, h⟩ := hn g hg
    exact ⟨n, hnH, n⁻¹ * g, QuotientGroup.eq.mp h, by group⟩
  have hf' : Finite {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K} := by
    have h₃ : {q : G ⧸ K | ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}.Finite :=
      hf.subset fun q hq => (out_conj_mem_iff q).mp hq
    exact h₃.to_subtype
  have : Nonempty {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K} :=
    ⟨((1 : G) : G ⧸ K), (out_conj_mem_iff _).mpr fun h hh => by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
      exact (QuotientGroup.eq.mpr (by simpa using hHK hh)).symm⟩
  rw [h₂]
  refine mul_ne_zero (by exact_mod_cast Nat.card_pos.ne') ?_
  rcases coeff_eq_one_or_of_finrank_eq r D hHK hV h₁ with h | h <;> rw [h] <;> decide

variable [TopologicalSpace G] [CompactSpace G]

/-- **The diagonal coefficients for compact Lie groups.** Let `K` be a closed subgroup with finite
Weyl group. If the action of the normalizer of `K` is concordant with the orientations of `M^K` and
`S^K`, the sum of the coefficients over the points of `G / K` which are fixed by `K` is different
from zero. -/
theorem fixedCosetCoeff_self_ne_zero (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hK : IsClosed (K : Set G)) [Finite (NormalizerQuotient K)] (r : FixedRow ρ M K)
    (hr : r.NormalizerConcordant) (D : NormalModel τ ρ) : fixedCosetCoeff r D ≠ 0 := by
  refine fixedCosetCoeff_ne_zero r hr D le_rfl rfl (finite_fixedCosets hG hK hK) fun g hg => ?_
  have h₃ : K ≤ conjPreimage g⁻¹ K := fun h hh => mem_conjPreimage.mpr (by simpa using hg h hh)
  have h₄ := conjPreimage_eq_of_le hG hK h₃
  refine ⟨g, inv_inv g ▸ inv_mem (Subgroup.mem_normalizer_iff.mpr fun h => ?_), rfl⟩
  exact ⟨fun hh => mem_conjPreimage.mp (h₄.ge hh), fun hh => h₄.le (mem_conjPreimage.mpr hh)⟩

/-- **The family `b(K)` and the degrees for compact Lie groups.** Let `(K i)` be pairwise different
orbit types of closed subgroups with finite Weyl groups and with normal models `D i`, let the action
of the normalizer of `K i` be concordant with the orientations of `M^{K i}` and `S^{K i}`, and let
the integers `b i` satisfy the degree formula for the groups `K i`. Then `φ` and `ψ` have the same
degrees on all sets `M^{K i}` if and only if `b = 0`. -/
theorem forall_deg_eq_iff_of_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {ι : Type*}
    [Fintype ι] {K : ι → Subgroup G} (hK : Function.Injective fun i => OrbitType.mk (K i))
    (hKc : ∀ i, IsClosed (K i : Set G)) (hKf : ∀ i, Finite (NormalizerQuotient (K i)))
    {S : ι → Type} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
    [∀ i, FiniteDimensional ℝ (S i)] {a : ι → M} {τ : ∀ i, LinearTube M (S i) (K i) (a i)}
    (D : ∀ i, NormalModel (τ i) ρ) (R : ∀ i, FixedRow ρ M (K i))
    (hR : ∀ i, (R i).NormalizerConcordant) {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ)
    (hψ : IsEquiv ρ ψ) (b : ι → ℤ)
    (hb : ∀ i, (R i).deg φ hφ - (R i).deg ψ hψ = ∑ j, b j * fixedCosetCoeff (R i) (D j)) :
    (∀ i, (R i).deg φ hφ = (R i).deg ψ hψ) ↔ ∀ i, b i = 0 := by
  have hanti {i j : ι} (h₁ : OrbitType.mk (K i) ≤ OrbitType.mk (K j))
      (h₂ : OrbitType.mk (K j) ≤ OrbitType.mk (K i)) : i = j := by
    have := hG.isTopologicalGroup
    have : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G) := ⟨hG⟩
    exact hK (congrArg Subtype.val (ClosedOrbitType.antisymm (G := G)
      (o := .mk (K i) (hKc i)) (p := .mk (K j) (hKc j)) h₁ h₂))
  let _ : PartialOrder ι :=
    { le := fun i j => OrbitType.mk (K i) ≤ OrbitType.mk (K j)
      le_refl := fun i => le_rfl
      le_trans := fun i j k h₁ h₂ => le_trans (α := OrbitType G) h₁ h₂
      le_antisymm := fun i j h₁ h₂ => hanti h₁ h₂ }
  rw [← forall_sum_mul_eq_zero_iff (fun j i => fixedCosetCoeff (R i) (D j)) (fun k h hne => ?_)
    (fun k => have := hKf k
      fixedCosetCoeff_self_ne_zero hG (hKc k) (R k) (hR k) (D k)) b]
  · exact forall_congr' fun i => by rw [← hb i, sub_eq_zero]
  · by_contra h'
    refine hne (fixedCosetCoeff_eq_zero (R h) (D k) fun g hg => h' ?_)
    change OrbitType.mk (K h) ≤ OrbitType.mk (K k)
    rw [orbitType_mk_le_mk_iff]
    refine ⟨g⁻¹, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    simpa using hg k hk

end Coefficients

end TopComb.OrbitDegreeMaximalRank
