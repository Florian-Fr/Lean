module

public import TopComb.Index.OrbitDegreeCompactCorollaries.SemifreeTorus
public import TopComb.Index.OrbitDegreeCompact.NormalModelCompact
public import TopComb.Index.OrbitDegreeMaximalRank.CollapseTarget

/-!
# Degrees of equivariant maps for semi-free actions of infinite compact Lie groups

Let an infinite compact Lie group `G` act semi-freely on a closed manifold `M`, and let it act by
linear isometries on `V`. A nontrivial torus `T` in `G` has the same fixed points in `M` as `G`. If
it also has the same fixed vectors as `G`, the difference of the degrees of two equivariant maps
from `M` to the unit sphere of `V` is a fixed multiple `α` of the difference of the degrees on the
fixed sets of `G`. Otherwise all equivariant maps have the same degree. If the action on `V` is free
outside the fixed vectors, `α` is `1` or `-1`. This is Corollary 3.7 (c) of Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps* (p. 52), for maps to spheres.

* `TopComb.OrbitDegree.FixedRow.coveringDim_eq_of_isLocallySmooth`: the dimension of a fixed set
  with degree data;
* `TopComb.OrbitDegreeCompact.exists_degree_sub_eq_mul_of_semifree`: the formula for the degrees.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

open OrbitDegree OrbitDegreeCompact OrbitDegreeMaximalRank

include hG hM in
omit [FiniteDimensional ℝ V] in
/-- **The dimension of a fixed set with degree data.** The covering dimension of `M^K`, for a closed
subgroup `K` of a compact Lie group, is the dimension in the degree data. -/
theorem OrbitDegree.FixedRow.coveringDim_eq_of_isLocallySmooth {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (r : FixedRow ρ M K) :
    coveringDim (fixedSubMulAction K M) = (r.m + 1 : ℕ) := by
  have := r.connectedSpace
  obtain ⟨a, ha⟩ := (inferInstance : Nonempty (fixedSubMulAction K M))
  obtain ⟨S, _, _, _, ⟨τ⟩⟩ := exists_linearTube_of_mem hG hM hK ha
  rw [coveringDim_fixed_eq_finrank hG hM hK (isPreconnected_iff_preconnectedSpace.mpr
    (inferInstanceAs (PreconnectedSpace (fixedSubMulAction K M)))) τ]
  have h := r.finrank_fix_add_one τ
  rw [r.fact.out] at h
  exact congrArg _ (Nat.succ_injective h)

namespace OrbitDegreeCompact

variable (hρ : Continuous fun p : G × V => ρ p.1 p.2)

include hG hM hρ

/-- **Corollary 3.7 (c)** (p. 52) for maps to spheres. Let the infinite compact Lie group `G` act
semi-freely on the closed manifold `M` and by linear isometries on `V`, let `r` be the degree data
of `M`, and let `r'` be the degree data of `M^G`. There is an integer `α` such that for any two
equivariant maps the difference of the degrees is `α` times the difference of the degrees on `M^G`.
If `G` acts freely on the complement of the fixed vectors in `V`, the number `α` is `1` or `-1`. -/
theorem exists_degree_sub_eq_mul_of_semifree [Infinite G]
    (hsf : ∀ x : M, stabilizer G x = ⊥ ∨ stabilizer G x = ⊤) (r : FixedRow ρ M (⊥ : Subgroup G))
    (r' : FixedRow ρ M (⊤ : Subgroup G)) :
    ∃ α : ℤ, (∀ (φ ψ : C(M, sphere (0 : V) 1)) (hφ : IsEquiv ρ φ) (hψ : IsEquiv ρ ψ),
        r.deg ψ hψ - r.deg φ hφ = α * (r'.deg ψ hψ - r'.deg φ hφ)) ∧
      ((∀ v ∉ fixedVec ρ ⊤, ∀ g, ρ g v = v → g = 1) → α = 1 ∨ α = -1) := by
  have := hG.t2Space
  obtain ⟨T, hTm, hT₁⟩ := exists_isTorus_ne_bot hG
  have hT := hTm.isTorus
  obtain ⟨t', ht'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hT₁
  obtain ⟨t, htT, ht₁⟩ : ∃ t ∈ T, t ≠ 1 := ⟨t', t'.2, fun h => ht' (Subtype.ext h)⟩
  have hfree (g : G) (hg : g ≠ 1) (x : M) (hx : g • x = x) : ∀ k : G, k • x = x := by
    rcases hsf x with h | h
    · exact (hg (Subgroup.mem_bot.mp (h ▸ mem_stabilizer_iff.mpr hx))).elim
    · exact fun k => mem_stabilizer_iff.mp (h.symm ▸ Subgroup.mem_top k)
  have hfM (x : M) : x ∈ fixedSubMulAction T M ↔ x ∈ fixedSubMulAction (⊤ : Subgroup G) M :=
    ⟨fun hx k _ => hfree t ht₁ x (hx t htT) k, fun hx k _ => hx k (Subgroup.mem_top k)⟩
  have hle : fixedVec ρ ⊤ ≤ fixedVec ρ T := fun v hv k _ => hv k (Subgroup.mem_top k)
  by_cases hV : fixedVec ρ ⊤ = fixedVec ρ T
  · have hfV (v : V) : v ∈ fixedVec ρ T ↔ v ∈ fixedVec ρ ⊤ := by rw [hV]
    let e : fixedSubMulAction T M ≃ₜ fixedSubMulAction (⊤ : Subgroup G) M :=
      (Homeomorph.refl M).subtype hfM
    let l : fixedVec ρ T ≃ₗᵢ[ℝ] fixedVec ρ ⊤ :=
      isoSub LinearIsometry.id _ _ hfV fun b _ => ⟨b, rfl⟩
    let s : FixedRow ρ M T := rowTransfer r' e l
    have hdeg {φ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) : s.deg φ hφ = r'.deg φ hφ :=
      rowTransfer_deg r' e l hφ hφ fun _ => rfl
    have hbound {K : Subgroup G} (hK : IsClosed (K : Set G)) (r : FixedRow ρ M K) (n : ℕ)
        (hn : (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction K M)) :
        n + 1 ≤ finrank ℝ (fixedVec ρ K) := by
      rw [r.coveringDim_eq_of_isLocallySmooth hG hM hK] at hn
      rw [r.fact.out]
      have : n ≤ r.m + 1 := by exact_mod_cast hn
      omega
    have := s.connectedSpace
    obtain ⟨a, ha⟩ := (inferInstance : Nonempty (fixedSubMulAction T M))
    obtain ⟨S, _, _, _, ⟨τ⟩⟩ := exists_linearTube_of_mem hG hM hT.isClosed ha
    obtain ⟨D⟩ := exists_normalModel_of_dim hG hT.isClosed hρ hM τ isOpen_univ (mem_univ a)
      (s.finrank_fix_add_one τ) fun y _ => by
        rcases hsf y with h | h
        · rw [h, inf_bot_eq]
          exact hbound isClosed_singleton r
        · rw [h, inf_top_eq]
          exact hbound hT.isClosed s
    have h₀ : ∀ x ∈ (⊥ : Subgroup G), (1 : G)⁻¹ * x * 1 ∈ T := fun x hx => by
      rw [Subgroup.mem_bot.mp hx]
      simp
    have h₁ : ∀ x ∈ T, (1 : G)⁻¹ * x * 1 ∈ T := fun x hx => by simpa using hx
    refine ⟨s.coeff D h₁ * r.coeff D h₀, fun φ ψ hφ hψ => ?_, fun hv => ?_⟩
    · rw [← hdeg hφ, ← hdeg hψ]
      exact degree_sub_eq_mul_of_isTorus hG hM hρ hφ hψ isClosed_empty (fun _ _ h => h.elim)
        (related_empty hφ hψ) hT r s D h₀ h₁
    · have h₂ := coeff_eq_one_or_of_semifree hG hT hT₁
        (fun k _ hk₁ x hx => (hfM x).mpr fun g _ => hfree k hk₁ x hx g)
        (fun k _ hk₁ v hkv => by_contra fun hv' =>
          hk₁ (hv v (fun h => hv' ((hfV v).mpr h)) k hkv)) r D h₀
      rcases s.coeff_self D h₁ with h | h <;> rcases h₂ with h' | h' <;> simp [h, h']
  · refine ⟨0, fun φ ψ hφ hψ => ?_, fun hv => ?_⟩
    · rw [zero_mul, sub_eq_zero]
      refine (degree_eq_of_isTorus hG hM hρ hφ hψ isClosed_empty (fun _ _ h => h.elim)
        (related_empty hφ hψ) hT r fun x _ _ n hn => ?_).symm
      have h₁ : coveringDim (fixedSubMulAction T M) =
          coveringDim (fixedSubMulAction (⊤ : Subgroup G) M) :=
        ((Homeomorph.refl M).subtype hfM).coveringDim_congr
      rw [h₁, r'.coveringDim_eq_of_isLocallySmooth hG hM isClosed_univ] at hn
      have h₂ : finrank ℝ (fixedVec ρ ⊤) < finrank ℝ (fixedVec ρ T) :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hV)
      rw [r'.fact.out] at h₂
      have : n ≤ r'.m + 1 := by exact_mod_cast hn
      omega
    · refine (hV (hle.antisymm fun v hv' => ?_)).elim
      by_contra h
      exact ht₁ (hv v h t (hv' t htT))

end OrbitDegreeCompact

end TopComb
