module

public import TopComb.EquivariantHopf.ManifoldClassification.LocalStep
public import TopComb.Index.OrbitDegree.PGroup
public import TopComb.Index.OrbitDegree.FixedDimension
public import TopComb.TransformationGroups.ComparisonLocallyConnected.FixedSets
public import TopComb.Dimension.Sphere

/-!
# Extension of equivariant maps to unit spheres, and the system of the degrees

Let a finite group `G` act on a compact metrizable space `M` and orthogonally on `V`, and let `A` be
a closed invariant subset of `M`.

* `TopComb.OrbitDegree.exists_equivariant_extension_unitSphere`: if `dim M^H ≤ dim S^H` for the
  isotropy groups `H` of the points outside `A`, every equivariant map from `A` to the unit sphere
  `S` of `V` extends to `M`.
* `TopComb.forall_sum_mul_eq_zero_iff`, `TopComb.exists_mulVec_eq_of_lowerTriangular`: triangular
  systems of linear equations over the integers;
  `TopComb.OrbitDegree.FixedRow.orbitCoeff_self`: the coefficient of an orbit of type `(K)` in the
  row of `K` is `± |W(K)|`; `TopComb.OrbitDegree.forall_deg_eq_iff`: the integers `b(K)` in the
  formula for the difference of the degrees of two maps vanish if and only if the degrees on the
  sets `M^K` are equal.

A. Kushkuley, Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Theorem 5.5
(1996).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb

/-- **A triangular system.** Let `c k h` be integers, for `k` and `h` in a finite partially ordered
set, such that `c k h = 0` unless `h ≤ k`, and `c k k ≠ 0`. The equations `∑ b k * c k h = 0`, for
all `h`, hold only for `b = 0`. -/
theorem forall_sum_mul_eq_zero_iff {ι : Type*} [Fintype ι] [PartialOrder ι] (c : ι → ι → ℤ)
    (h₀ : ∀ k h, c k h ≠ 0 → h ≤ k) (h₁ : ∀ k, c k k ≠ 0) (b : ι → ℤ) :
    (∀ h, ∑ k, b k * c k h = 0) ↔ ∀ k, b k = 0 := by
  refine ⟨fun h k => ?_, fun h k => Finset.sum_eq_zero fun i _ => by rw [h i, zero_mul]⟩
  have hw : WellFounded (fun x y : ι => y < x) := wellFounded_gt
  induction k using hw.induction with | _ k ih => ?_
  have h₂ := h k
  rw [Finset.sum_eq_single k (fun i _ hi => ?_) fun h => (h (Finset.mem_univ k)).elim] at h₂
  · exact (mul_eq_zero.mp h₂).resolve_right (h₁ k)
  · by_cases h₃ : c i k = 0
    · rw [h₃, mul_zero]
    · rw [ih i (lt_of_le_of_ne (h₀ i k h₃) (Ne.symm hi)), zero_mul]

/-- **Lower triangular matrices with the same diagonal.** Let `P = Q U` for integral matrices, where
`P` and `Q` are lower triangular, and let their diagonal entries be equal up to signs and different
from zero. Then the columns of `P` generate the same group as the columns of `Q`. -/
theorem exists_mulVec_eq_of_lowerTriangular {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P Q U : Matrix ι ι ℤ} (h : P = Q * U) (hP : ∀ i j, i < j → P i j = 0)
    (hQ : ∀ i j, i < j → Q i j = 0) (hd : ∀ i, P i i = Q i i ∨ P i i = -Q i i)
    (h₀ : ∀ i, Q i i ≠ 0) (b : ι → ℤ) : ∃ c, P.mulVec c = Q.mulVec b := by
  have h₁ : ∏ i, P i i = (∏ i, Q i i) * U.det := by
    rw [← Matrix.det_of_isLowerTriangular P hP, ← Matrix.det_of_isLowerTriangular Q hQ, h,
      Matrix.det_mul]
  have h₂ : (∏ i, Q i i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h₀ i
  have h₃ : (∏ i, P i i).natAbs = (∏ i, Q i i).natAbs := by
    rw [Int.natAbs_prod, Int.natAbs_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases hd i with hi | hi <;> rw [hi]
    exact Int.natAbs_neg _
  have h₄ : IsUnit U.det := by
    rw [Int.isUnit_iff_natAbs_eq]
    rw [h₁, Int.natAbs_mul] at h₃
    exact Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr h₂) (h₃.trans (mul_one _).symm)
  refine ⟨U⁻¹.mulVec b, ?_⟩
  rw [h, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h₄, Matrix.mul_one]

namespace OrbitDegree

variable {G : Type*} [Group G] [Finite G] {M V : Type} [TopologicalSpace M] [MulAction G M]
  [ContinuousConstSMul G M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

omit [Finite G] [ContinuousConstSMul G M] [FiniteDimensional ℝ V] in
/-- Two equivariant maps which agree on `N` are related on `N`. -/
theorem related_of_eqOn {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) (hψ : IsEquiv ρ ψ)
    {N : Set M} (h : EqOn φ ψ N) : Related ρ N φ ψ := by
  refine ⟨⟨fun p => (1 - (p.2 : ℝ)) • (φ p.1 : V) + (p.2 : ℝ) • (ψ p.1 : V), by fun_prop⟩,
    fun g x s => ?_, fun x => ?_, fun x => ?_, fun x hx s => ?_⟩
  · change (1 - (s : ℝ)) • (φ (g • x) : V) + (s : ℝ) • (ψ (g • x) : V) =
      ρ g ((1 - (s : ℝ)) • (φ x : V) + (s : ℝ) • (ψ x : V))
    rw [hφ, hψ, map_add, map_smul, map_smul]
  · change (1 - ((0 : unitInterval) : ℝ)) • (φ x : V) + ((0 : unitInterval) : ℝ) • (ψ x : V) = _
    simp
  · change (1 - ((1 : unitInterval) : ℝ)) • (φ x : V) + ((1 : unitInterval) : ℝ) • (ψ x : V) = _
    simp
  · change (1 - (s : ℝ)) • (φ x : V) + (s : ℝ) • (ψ x : V) ≠ 0
    rw [h hx, ← add_smul, sub_add_cancel, one_smul]
    exact ne_zero_of_mem_unit_sphere _

/-- **Extension of equivariant maps to unit spheres** (Kushkuley and Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps*, Theorem 5.5(a), 1996). Let the finite group `G` act on the
metrizable space `M`, let `A` be a closed invariant subset, and let `S` be the unit sphere of an
orthogonal representation. If `dim M^H ≤ dim S^H` for the isotropy groups `H` of the points outside
`A`, every equivariant map `A → S` extends to an equivariant map `M → S`. -/
theorem exists_equivariant_extension_unitSphere [MetrizableSpace M]
    [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
    (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    {A : Set M} (hAc : IsClosed A) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (f : C(A, sphere (0 : V) 1))
    (hf : ∀ (g : G) (a : A), f ⟨g • (a : M), hA g a a.2⟩ = g • f a) :
    ∃ F : C(M, sphere (0 : V) 1), (∀ (g : G) x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  obtain ⟨n, hn, hy⟩ := LocallyConnectedComparison.exists_bound_orbitType (X := M)
    (Y := sphere (0 : V) 1) (N := A)
    fun x hx => by
      have h₀ : 0 < finrank ℝ (fixedVec ρ (stabilizer G x)) := by
        have : Nonempty (fixedSubMulAction (stabilizer G x) M) := ⟨⟨x, fun _ h => h⟩⟩
        exact (le_coveringDim_fixedSphere_iff (n := 0) hρ).mp
          ((coveringDim_nonneg_of_nonempty _).trans (hd x hx))
      obtain ⟨n, hn⟩ : ∃ n, finrank ℝ (fixedVec ρ (stabilizer G x)) = n + 1 :=
        ⟨_, (Nat.sub_add_cancel h₀).symm⟩
      let e := fixedSphereEquiv hρ (stabilizer G x)
      refine ⟨n, LocallyConnectedComparison.hasCoveringDimLE_pointsOfType (coveringDim_le_iff.1
        ((hd x hx).trans (coveringDim_fixedSphere hρ hn).le)) A, ?_, ?_⟩
      · exact LocallyConnectedComparison.isLocallyConnBelow_of_isENR (IsENR.of_homeomorph
          (Or.inr (isEuclideanNeighborhoodRetract_sphere _ h₀)) e.symm) n
      · exact (IsConnBelow.homeomorph_iff e _).mpr (isConnBelow_sphere_of_finrank (by omega))
  obtain ⟨hu, F, hF, hFa⟩ := LocallyConnectedComparison.exists_equivariant_extension_union
    (B := univ) hAc hA (by rw [union_univ]; exact isClosed_univ) (fun _ _ _ => mem_univ _) n
    (fun x hx => by rw [univ_inter]; exact hn x hx.2) (fun x hx => hy x hx.2) f hf
  exact ⟨F.comp ⟨fun x => ⟨x, Or.inr (mem_univ x)⟩, by fun_prop⟩,
    fun g x => hF g ⟨x, Or.inr (mem_univ x)⟩, hFa⟩

variable [T2Space M] [CompactSpace M] {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] {K : Subgroup G} {a : M} {τ : LinearTube M T K a}

/-- **The diagonal coefficients.** If the action of the normalizer of `K` is concordant with the
orientations of `M^K` and `S^K`, the coefficient of an orbit of type `(K)` in the row of `K` is the
order of the Weyl group of `K` up to sign. -/
theorem FixedRow.orbitCoeff_self (r : FixedRow ρ M K) (hr : r.NormalizerConcordant)
    (D : NormalModel τ ρ) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      r.orbitCoeff D = Nat.card {q : G ⧸ K // ∀ h ∈ K, q.out⁻¹ * h * q.out ∈ K} * ε := by
  have h₁ : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ K := fun h hh => by simpa using hh
  refine ⟨_, r.coeff_self D h₁, r.orbitCoeff_eq_card_mul hr D h₁ fun g hg => ?_⟩
  refine ⟨g, inv_inv g ▸ inv_mem (Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    (Subgroup.eq_of_le_of_card_ge ?_
      (Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective).ge)), 1, one_mem K, by simp⟩
  rintro _ ⟨k, hk, rfl⟩
  simpa using hg k hk

theorem FixedRow.orbitCoeff_self_ne_zero (r : FixedRow ρ M K) (hr : r.NormalizerConcordant)
    (D : NormalModel τ ρ) : r.orbitCoeff D ≠ 0 := by
  obtain ⟨ε, hε, h⟩ := r.orbitCoeff_self hr D
  have : Nonempty {q : G ⧸ K // ∀ h ∈ K, q.out⁻¹ * h * q.out ∈ K} := by
    refine ⟨(1 : G), fun h hh => ?_⟩
    have h₁ : (QuotientGroup.mk 1 : G ⧸ K).out ∈ K := by
      have := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk 1 : G ⧸ K))
      simpa using this
    exact mul_mem (mul_mem (inv_mem h₁) hh) h₁
  rw [h]
  refine mul_ne_zero (by exact_mod_cast Nat.card_pos.ne') ?_
  rcases hε with rfl | rfl <;> decide

/-- **The family `b(K)` and the degrees.** Let `(K i)` be pairwise different orbit types with normal
models `D i`, let the action of the normalizer of `K i` be concordant with the orientations of
`M^{K i}` and `S^{K i}`, and let the integers `b i` satisfy the formula
`deg φ^H - deg ψ^H = ∑ b i c(K i, H)` for the groups `H = K i`. Then `φ` and `ψ` have the same
degrees on all sets `M^{K i}` if and only if `b = 0`. -/
theorem forall_deg_eq_iff {ι : Type*} [Fintype ι] {K : ι → Subgroup G}
    (hK : Function.Injective fun i => OrbitType.mk (K i)) {T : ι → Type}
    [∀ i, NormedAddCommGroup (T i)] [∀ i, InnerProductSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] {a : ι → M} {τ : ∀ i, LinearTube M (T i) (K i) (a i)}
    (D : ∀ i, NormalModel (τ i) ρ) (R : ∀ i, FixedRow ρ M (K i))
    (hR : ∀ i, (R i).NormalizerConcordant) {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ)
    (hψ : IsEquiv ρ ψ) (b : ι → ℤ)
    (hb : ∀ i, (R i).deg φ hφ - (R i).deg ψ hψ = ∑ j, b j * (R i).orbitCoeff (D j)) :
    (∀ i, (R i).deg φ hφ = (R i).deg ψ hψ) ↔ ∀ i, b i = 0 := by
  let _ : PartialOrder ι := PartialOrder.lift _ hK
  rw [← forall_sum_mul_eq_zero_iff (fun j i => (R i).orbitCoeff (D j)) (fun k h hne => ?_)
    (fun k => (R k).orbitCoeff_self_ne_zero (hR k) (D k)) b]
  · exact forall_congr' fun i => by rw [← hb i, sub_eq_zero]
  · by_contra h'
    refine hne ((R h).orbitCoeff_eq_zero (D k) fun g hg => h' ?_)
    change OrbitType.mk (K h) ≤ OrbitType.mk (K k)
    rw [orbitType_mk_le_mk_iff]
    refine ⟨g⁻¹, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    simpa using hg k hk

end OrbitDegree

end TopComb
