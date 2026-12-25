module

public import TopComb.Index.OrbitDegreeCompact.MaximalTorusDegree
public import TopComb.Index.OrbitDegreeCorollaries.DivisibleOrbits

/-!
# Coefficients for tori which act freely outside the fixed points

Let a torus `T` in a compact Lie group act on a manifold `M` and by linear isometries on `V`, such
that each element of `T` different from the unit element has the same fixed points in `M` and in `V`
as `T`. The coefficient of a normal model for `T` in the degree on `M` is prime to the order of each
finite subgroup of `T`, so it is `1` or `-1`. This is the statement on `α(G, M, N)` in part (c) of
Corollary 3.7 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(p. 52).

* `TopComb.OrbitDegreeCompact.exists_orderOf_eq_prime`: elements of prime order in a torus;
* `TopComb.OrbitDegreeCompact.coeff_eq_one_or_of_semifree`: the coefficient is `1` or `-1`;
* `TopComb.OrbitDegreeCompact.exists_isTorus_ne_bot`: an infinite compact Lie group contains a
  maximal torus with more than one element.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace
open TauCeti.Lie (IsTorus IsMaximalTorus exists_isMaximalTorus)
open scoped Manifold ContDiff

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

/-- **Elements of prime order in a torus.** A compact connected commutative Lie group with more than
one element contains an element of order `p` for each prime `p`. -/
theorem exists_orderOf_eq_prime {A : Type*} [CommGroup A] [TopologicalSpace A] [CompactSpace A]
    [ConnectedSpace A] (hA : TopologicalGroup.IsFiniteDimRealLieGroup A) [Nontrivial A] {p : ℕ}
    (hp : p.Prime) : ∃ t : A, orderOf t = p := by
  have := hA.isTopologicalGroup
  have := hA.t2Space
  have := Fact.mk hp
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hA
  obtain ⟨g, hg⟩ := exists_ne (1 : A)
  obtain ⟨j, -⟩ : ∃ j, e g j ≠ 1 := by
    by_contra! h
    exact hg (e.injective ((funext h).trans (map_one e).symm))
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let z : Circle := Circle.exp (2 * Real.pi / p)
  have hz : z ^ p = 1 := by
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hp₀, Circle.exp_two_pi]
  have hz' : z ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h
    have h₁ : (1 : ℝ) = n * p := by
      field_simp at hn
      linarith
    have h₂ : (1 : ℤ) = n * p := by exact_mod_cast h₁
    exact hp.one_lt.ne' (by
      have := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) ⟨n, by rw [h₂, mul_comm]⟩
      exact_mod_cast this)
  let w : Fin d → Circle := Pi.mulSingle j z
  refine ⟨e.symm w, orderOf_eq_prime ?_ fun h => hz' ?_⟩
  · rw [← map_pow, ← Pi.mulSingle_pow, hz, Pi.mulSingle_one, map_one]
  · have h₁ : w = 1 := by
      have := congrArg e h
      rwa [e.apply_symm_apply, map_one] at this
    have h₂ : w j = z := by simp [w]
    rw [← h₂, h₁, Pi.one_apply]

section Coefficient

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M V S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {T : Subgroup G}

include hG

open scoped IsMulCommutative in
/-- **The coefficient for a torus which acts freely outside the fixed points.** Let the torus `T`
have more than one element, and let each element of `T` different from the unit element have the
same fixed points in `M` and in `V` as `T`. The coefficient of a normal model for `T` in the degree
data of `M` is `1` or `-1`. -/
theorem coeff_eq_one_or_of_semifree (hT : IsTorus T) (hT₁ : T ≠ ⊥)
    (hM : ∀ t ∈ T, t ≠ 1 → ∀ x : M, t • x = x → x ∈ fixedSubMulAction T M)
    (hV : ∀ t ∈ T, t ≠ 1 → ∀ v : V, ρ t v = v → v ∈ fixedVec ρ T)
    (r : FixedRow ρ M (⊥ : Subgroup G)) {a : M} {τ : LinearTube M S T a} (D : NormalModel τ ρ)
    (h₀ : ∀ x ∈ (⊥ : Subgroup G), (1 : G)⁻¹ * x * 1 ∈ T) :
    r.coeff D h₀ = 1 ∨ r.coeff D h₀ = -1 := by
  have := hG.t2Space
  have := hT.isMulCommutative
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).mpr hT₁
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed
  refine Int.natAbs_eq_iff.mp (by_contra fun hne => ?_)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨t', ht'⟩ := exists_orderOf_eq_prime hL hp
  let t : G := t'
  have ht : orderOf t = p := (Subgroup.orderOf_coe t').trans ht'
  let P := Subgroup.zpowers t
  have hcard : Nat.card P = p := (Nat.card_zpowers t).trans ht
  have : Finite P := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  have hPT : P ≤ T := Subgroup.zpowers_le.mpr t'.2
  have ht₁ : t ≠ 1 := fun h => hp.one_lt.ne (by rw [← ht, h, orderOf_one])
  have htP : (⟨t, Subgroup.mem_zpowers t⟩ : P) ∈ (⊤ : Subgroup P) := Subgroup.mem_top _
  have hfM (x : M) : x ∈ fixedSubMulAction (⊤ : Subgroup P) M ↔ x ∈ fixedSubMulAction T M :=
    ⟨fun hx => hM t t'.2 ht₁ x (hx _ htP), fun hx g _ => hx g (hPT g.2)⟩
  have hfV (v : V) : v ∈ fixedVec (ρ.comp P.subtype) (⊤ : Subgroup P) ↔ v ∈ fixedVec ρ T :=
    ⟨fun hv => hV t t'.2 ht₁ v (hv _ htP), fun hv g _ => hv g (hPT g.2)⟩
  obtain ⟨τ', D', hD'⟩ := exists_model_subgroup hPT hfM hfV D
  have key := (botRow r P).isCoprime_coeff_of_semifree D' (fun s hs k hk => ?_)
    (fun v hv g hg => ?_) fun _ _ => Subgroup.mem_top _
  · have h₁ : (botRow r P).coeff D' (g := 1) (fun _ _ => Subgroup.mem_top _) = r.coeff D h₀ :=
      hD' _ _ (mem_fixed_bot P) (mem_fixedVec_bot P) r h₀
    rw [h₁, hcard] at key
    have h₂ := Int.isUnit_iff_natAbs_eq.mp
      (key.isUnit_of_dvd' (Int.natCast_dvd.mpr hd) dvd_rfl)
    exact hp.one_lt.ne' (by simpa using h₂)
  · by_contra hne'
    refine hs ((mem_fix_iff_smul τ').mpr fun q hq => ?_)
    have h₁ : ((k : P) : G) • τ'.e s = τ'.e s := by
      have h₂ := τ'.apply_smul k s
      rw [hk] at h₂
      exact h₂.symm
    have h₃ := hM _ (hPT (k : P).2) (fun h => hne' (Subtype.ext (Subtype.ext h))) _ h₁
    exact (hfM _).mpr h₃ q hq
  · by_contra hne'
    exact hv ((hfV v).mpr (hV _ (hPT g.2) (fun h => hne' (Subtype.ext h)) v hg))

end Coefficient

/-- **A torus in an infinite compact Lie group.** An infinite compact Lie group has a maximal torus
with more than one element. -/
theorem exists_isTorus_ne_bot {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [Infinite G] :
    ∃ T : Subgroup G, IsMaximalTorus T ∧ T ≠ ⊥ := by
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (𝓡 d) (G := G)
  refine ⟨T, hT, ?_⟩
  rintro rfl
  have h₁ : Finite (NormalizerQuotient (⊥ : Subgroup G)) := hT.finite_normalizerQuotient (𝓡 d)
  have h₂ : Function.Injective fun g : G =>
      ((⟨g, by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top g⟩ :
        Subgroup.normalizer ((⊥ : Subgroup G) : Set G)) : NormalizerQuotient (⊥ : Subgroup G)) := by
    intro g g' h
    have h₃ := QuotientGroup.eq.mp h
    exact inv_mul_eq_one.mp (Subgroup.mem_bot.mp (Subgroup.mem_subgroupOf.mp h₃))
  exact (Finite.of_injective _ h₂).false

end TopComb.OrbitDegreeCompact
