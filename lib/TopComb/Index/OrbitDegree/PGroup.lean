module

public import TopComb.Index.OrbitDegree.TypeSum
public import TopComb.Index.OrbitDegree.Concordance
public import Mathlib.GroupTheory.PGroup

/-!
# Degrees of equivariant maps for finite `p`-groups

Let a finite `p`-group `G` act on `M` with linear tubes, and let `φ` and `ψ` be equivariant maps
from `M` to the unit sphere of an orthogonal representation `V` of `G`, under the assumptions of the
formula for the differences of the degrees on fixed sets. The coefficients of the points of one
orbit in the degree of maps on `M` are congruent modulo `p`, so only the fixed points of `G`
contribute modulo `p`. This gives Corollary 3.2 of Kushkuley and Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps* (p. 48):

* `TopComb.OrbitDegree.degree_modEq_of_not_dimEq`: if the dimension of `M^G` is smaller than that of
  the unit sphere of `V^G`, the degrees of `φ` and `ψ` are congruent modulo `p`;
* `TopComb.OrbitDegree.degree_sub_modEq_mul`: if the dimensions are equal, the difference of the
  degrees is congruent to the product of an integer `α`, which depends only on the actions, and of
  the difference of the degrees on the fixed points.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] {M T V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
  {K : Subgroup G} {a : M} {τ : LinearTube M T K a}

/-- The trivial group is contained in the conjugates of a subgroup. -/
theorem conj_bot_mem (g : G) : ∀ h ∈ (⊥ : Subgroup G), g⁻¹ * h * g ∈ K := by
  rintro h rfl
  simp

/-- The trivial group is normalized by all elements. -/
theorem mem_bot_iff_conj (g x : G) : x ∈ (⊥ : Subgroup G) ↔ g * x * g⁻¹ ∈ (⊥ : Subgroup G) := by
  rw [Subgroup.mem_bot, Subgroup.mem_bot, conj_eq_one_iff]

/-- The coefficient of the point `g² a` in the degree on `M` is that of `a`. -/
theorem FixedRow.coeff_mul_self (r : FixedRow ρ M ⊥) (D : NormalModel τ ρ) (g : G) :
    r.coeff D (conj_bot_mem (g * g)) = r.coeff D (conj_bot_mem 1) := by
  obtain ⟨ε, hε, -, h⟩ := r.exists_sign_translate r (mem_bot_iff_conj g)
  have h₁ := h D (conj_bot_mem (g * g)) (conj_bot_mem g) rfl
  have h₂ := h D (conj_bot_mem g) (conj_bot_mem 1) (mul_one g).symm
  rcases hε with rfl | rfl <;> linarith

/-- The coefficients of the points of one orbit in the degree on `M` are congruent modulo `p` if `G`
is a finite `p`-group. -/
theorem FixedRow.coeff_modEq [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (r : FixedRow ρ M ⊥) (D : NormalModel τ ρ) (g : G) :
    r.coeff D (conj_bot_mem g) ≡ r.coeff D (conj_bot_mem 1) [ZMOD p] := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hp
  · obtain ⟨ε, hε, -, h⟩ := r.exists_sign_translate r (mem_bot_iff_conj g)
    rw [h D (conj_bot_mem g) (conj_bot_mem 1) (mul_one g).symm]
    refine Int.modEq_iff_dvd.mpr ?_
    rcases hε with rfl | rfl
    · simp
    · exact ⟨-r.coeff D (conj_bot_mem g), by push_cast; ring⟩
  · obtain ⟨n, hn⟩ := hG.exists_card_eq
    obtain ⟨k, hk⟩ : Odd (Nat.card G) := by rw [hn]; exact hp.pow
    have hg : g ^ (k + 1) * g ^ (k + 1) = g := by
      rw [← pow_add, show k + 1 + (k + 1) = Nat.card G + 1 by omega, pow_succ, pow_card_eq_one',
        one_mul]
    have h : ∀ g' : G, g ^ (k + 1) * g ^ (k + 1) = g' →
        r.coeff D (conj_bot_mem g') = r.coeff D (conj_bot_mem 1) := by
      rintro _ rfl
      exact r.coeff_mul_self D _
    rw [h g hg]

/-- For a finite `p`-group, an orbit with more than one point does not contribute to the degree on
`M` modulo `p`. -/
theorem FixedRow.dvd_orbitCoeff [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (r : FixedRow ρ M ⊥) (D : NormalModel τ ρ) (hK : K ≠ ⊤) : (p : ℤ) ∣ r.orbitCoeff D := by
  classical
  let Q := {q : G ⧸ K // ∀ h ∈ (⊥ : Subgroup G), q.out⁻¹ * h * q.out ∈ K}
  let _ := Fintype.ofFinite Q
  have h₁ : (p : ℤ) ∣ r.orbitCoeff D - ∑ _q : Q, r.coeff D (conj_bot_mem 1) := by
    rw [orbitCoeff, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun q _ => (r.coeff_modEq hG D _).symm.dvd
  have h₂ : Fintype.card Q = K.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun q : G ⧸ K => conj_bot_mem (K := K) q.out)
  have h₃ : p ∣ K.index := by
    obtain ⟨n, hn⟩ := hG.index K
    rw [hn]
    refine dvd_pow_self p fun h0 => hK ?_
    rw [← Subgroup.index_eq_one, hn, h0, pow_zero]
  refine (dvd_iff_dvd_of_dvd_sub h₁).mpr ?_
  rw [Finset.sum_const, Finset.card_univ, h₂, nsmul_eq_mul]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h₃) _

/-- The coefficient of a fixed point of `G` in the degree on `M`. -/
theorem FixedRow.orbitCoeff_top [Finite G] {H : Subgroup G} (r : FixedRow ρ M H)
    {τ : LinearTube M T (⊤ : Subgroup G) a} (D : NormalModel τ ρ) :
    r.orbitCoeff D = r.coeff D (g := 1) fun _ _ => Subgroup.mem_top _ := by
  classical
  let Q := {q : G ⧸ (⊤ : Subgroup G) // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ (⊤ : Subgroup G)}
  let _ := Fintype.ofFinite Q
  have hs (q q' : Q) : q = q' := Subtype.ext (QuotientGroup.subsingleton_quotient_top.elim _ _)
  let q₀ : Q := ⟨((1 : G) : G ⧸ (⊤ : Subgroup G)), fun _ _ => Subgroup.mem_top _⟩
  rw [orbitCoeff, Fintype.sum_eq_single q₀ fun q h => (h (hs q q₀)).elim]
  exact r.coeff_mul_right D (fun _ _ => Subgroup.mem_top _) _ (Subgroup.mem_top _)

/-- The coefficient of a fixed point of `G` in the degree on the fixed set of `G` is `1` or `-1`. -/
theorem FixedRow.coeff_self (r : FixedRow ρ M K) (D : NormalModel τ ρ)
    (hg : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ K) : r.coeff D hg = 1 ∨ r.coeff D hg = -1 := by
  let _ := r.chart τ hg
  have hfix (t : T) : t ∈ τ.fixAt K 1 ↔ t ∈ τ.fix := by
    constructor
    · exact fun ht k _ => ht k (by
        change (1 : G) * k * 1⁻¹ ∈ K
        simp)
    · exact fun ht k _ => ht k (Subgroup.mem_top k)
  let L : τ.fixAt K 1 × ℝ ≃ₜ fixedVec ρ K :=
    (((Homeomorph.refl T).subtype hfix).prodCongr (Homeomorph.refl ℝ)).trans D.A.toHomeomorph
  have hL : D.std hg (ContinuousMap.id _) = (L : C(τ.fixAt K 1 × ℝ, fixedVec ρ K)) := by
    ext x : 2
    have hx : (x.1 : T) ∈ τ.fix := (hfix _).mp x.1.2
    change ρ 1 (D.A (τ.proj x.1, x.2) + D.c x.1) = D.A (⟨x.1, hx⟩, x.2)
    rw [D.c_eq_zero_iff.mpr hx, add_zero, map_one,
      show τ.proj x.1 = ⟨x.1, hx⟩ from τ.proj_coe ⟨x.1, hx⟩]
    rfl
  have h0 : L 0 = 0 := map_zero D.A
  have h := OrientationCalculus.localDegree_homeomorph_eq_one_or
    (r.oP.comap (τ.isOpenEmbedding_cyl hg)) r.oV r.finrank_prod r.fact.out L 0
  rw [h0, ← hL] at h
  change r.sign * _ = 1 ∨ r.sign * _ = -1
  rcases r.sign_eq with hs | hs <;> rcases h with h | h <;> rw [hs, h] <;> simp

/-- The local data at a point which is not fixed by `G`: the coefficient of its orbit is divisible
by `p` in the degree on `M` and zero in the degree on the fixed points of `G`. -/
private theorem exists_hasOrbitCoeff [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hM : IsLocallyLinear G M) {N : Set M} (hN : IsClosed N) (hd : ∀ x ∉ N, DimLE ρ x) {x : M}
    (hx : x ∉ N) (h : stabilizer G x ≠ ⊤ ∨ ¬ DimEq ρ x) :
    ∃ κ : ∀ H : Subgroup G, FixedRow ρ M H → ℤ, HasOrbitCoeff ρ x κ ∧
      (∀ r : FixedRow ρ M ⊥, (p : ℤ) ∣ κ ⊥ r) ∧ ∀ r : FixedRow ρ M ⊤, κ ⊤ r = 0 := by
  obtain ⟨S, i₁, i₂, i₃, χ, hχ⟩ := hM x
  by_cases he : DimEq ρ x
  · have hK := h.resolve_right (not_not.mpr he)
    have hf : finrank ℝ χ.fix + 1 = finrank ℝ (fixedVec ρ (stabilizer G x)) := by
      obtain ⟨S', j₁, j₂, j₃, χ', hχ'⟩ := he
      rw [← hχ', finrank_eq_of_isOpenEmbedding_of_eq χ.isOpenEmbedding_fix χ'.isOpenEmbedding_fix
        (u := 0) (v := 0) (Subtype.ext (χ.apply_zero.trans χ'.apply_zero.symm))]
    obtain ⟨D⟩ := exists_normalModel_of_dimLE hM hN hd hx χ hχ hf
    refine ⟨fun _ r => r.orbitCoeff D, ⟨S, i₁, i₂, i₃, inferInstance, χ, hχ, Or.inr ⟨D, rfl⟩⟩,
      fun r => r.dvd_orbitCoeff hG D hK, fun r => r.orbitCoeff_eq_zero D fun g hg => hK ?_⟩
    refine (Subgroup.eq_top_iff' _).mpr fun k => ?_
    simpa [mul_assoc] using hg (g * k * g⁻¹) (Subgroup.mem_top _)
  · exact ⟨fun _ _ => 0, ⟨S, i₁, i₂, i₃, inferInstance, χ, hχ, Or.inl
      ⟨lt_of_le_of_ne (hd x hx S i₁ i₂ i₃ χ) fun h => he ⟨S, i₁, i₂, i₃, χ, h⟩, rfl⟩⟩,
      fun _ => dvd_zero _, fun _ => rfl⟩

/-- **Finite `p`-groups, the case of different dimensions.** Let the finite `p`-group `G` act
locally linearly on `M`, let `φ` and `ψ` be equivariant maps to the unit sphere of `V` which are
related on the closed invariant set `N`, and let `dim M^K ≤ dim S(V^K)` hold for the isotropy groups
of the points outside `N`. If the inequality is strict at the fixed points of `G` outside `N`, for
example if there are no such points, the degrees of `φ` and `ψ` are congruent modulo `p`. -/
theorem degree_modEq_of_not_dimEq [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hM : IsLocallyLinear G M) {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ)
    (hψ : IsEquiv ρ ψ) {N : Set M} (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (h : Related ρ N φ ψ) (hd : ∀ x ∉ N, DimLE ρ x)
    (hd' : ∀ x ∉ N, stabilizer G x = ⊤ → ¬ DimEq ρ x) (r : FixedRow ρ M ⊥) :
    r.deg φ hφ ≡ r.deg ψ hψ [ZMOD p] := by
  classical
  have key (x : M) : ∃ κ : ∀ H : Subgroup G, FixedRow ρ M H → ℤ, x ∉ N →
      HasOrbitCoeff ρ x κ ∧ ∀ r : FixedRow ρ M ⊥, (p : ℤ) ∣ κ ⊥ r := by
    by_cases hx : x ∈ N
    · exact ⟨fun _ _ => 0, fun h => (h hx).elim⟩
    · obtain ⟨κ, h₁, h₂, -⟩ := exists_hasOrbitCoeff hG hM hN hd hx
        ((em (stabilizer G x = ⊤)).symm.imp_right (hd' x hx))
      exact ⟨κ, fun _ => ⟨h₁, h₂⟩⟩
  choose κ hκ using key
  obtain ⟨c, hcN, hc⟩ := exists_degree_sub_eq_sum_orbits hφ hψ hN hNi h κ
    fun x hx => ⟨1, by rw [one_smul]; exact (hκ x hx).1⟩
  refine Int.modEq_iff_dvd.mpr ?_
  rw [hc ⊥ r, Finsupp.sum]
  refine Finset.dvd_sum fun x hx => dvd_mul_of_dvd_right ((hκ x fun hN => ?_).2 r) _
  exact Finsupp.mem_support_iff.mp hx (hcN x hN)

/-- **Finite `p`-groups, the case of equal dimensions.** Let the finite `p`-group `G` act locally
linearly on `M`, let `φ` and `ψ` be equivariant maps to the unit sphere of `V` which are related on
the closed invariant set `N`, and let `dim M^K ≤ dim S(V^K)` hold for the isotropy groups of the
points outside `N`. Let the fixed set of `G` be connected, with a normal model `D` at one of its
points. The difference of the degrees is congruent modulo `p` to the product of the difference of
the degrees on the fixed set of `G` and of an integer which depends only on `D` and on the
orientations, the product of the coefficients of `D` in the two rows. -/
theorem degree_sub_modEq_mul [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hM : IsLocallyLinear G M) {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ)
    (hψ : IsEquiv ρ ψ) {N : Set M} (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (h : Related ρ N φ ψ) (hd : ∀ x ∉ N, DimLE ρ x) {τ : LinearTube M T (⊤ : Subgroup G) a}
    (D : NormalModel τ ρ) (r : FixedRow ρ M ⊥) (r' : FixedRow ρ M ⊤) :
    r.deg ψ hψ - r.deg φ hφ ≡ r'.orbitCoeff D * r.orbitCoeff D *
      (r'.deg ψ hψ - r'.deg φ hφ) [ZMOD p] := by
  classical
  have hpre : IsPreconnected (fixedSubMulAction (⊤ : Subgroup G) M : Set M) :=
    have := r'.connectedSpace
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hβ : r'.orbitCoeff D * r'.orbitCoeff D = 1 := by
    rw [r'.orbitCoeff_top D]
    rcases r'.coeff_self D fun _ _ => Subgroup.mem_top _ with h | h <;> rw [h] <;> rfl
  have key (x : M) : ∃ κ : ∀ H : Subgroup G, FixedRow ρ M H → ℤ, x ∉ N →
      HasOrbitCoeff ρ x κ ∧
        (p : ℤ) ∣ κ ⊥ r - r'.orbitCoeff D * r.orbitCoeff D * κ ⊤ r' := by
    by_cases hx : x ∈ N
    · exact ⟨fun _ _ => 0, fun h => (h hx).elim⟩
    by_cases hK : stabilizer G x = ⊤
    · obtain ⟨ε, -, h₁⟩ := D.hasOrbitCoeff hM hpre hK
      refine ⟨_, fun _ => ⟨h₁, ?_⟩⟩
      have h₂ : ε * r.orbitCoeff D - r'.orbitCoeff D * r.orbitCoeff D * (ε * r'.orbitCoeff D) =
        0 := by linear_combination -(ε * r.orbitCoeff D) * hβ
      rw [h₂]
      exact dvd_zero _
    · obtain ⟨κ, h₁, h₂, h₃⟩ := exists_hasOrbitCoeff hG hM hN hd hx (Or.inl hK)
      exact ⟨κ, fun _ => ⟨h₁, by rw [h₃, mul_zero, sub_zero]; exact h₂ r⟩⟩
  choose κ hκ using key
  obtain ⟨c, hcN, hc⟩ := exists_degree_sub_eq_sum_orbits hφ hψ hN hNi h κ
    fun x hx => ⟨1, by rw [one_smul]; exact (hκ x hx).1⟩
  refine (Int.modEq_iff_dvd.mpr ?_).symm
  rw [hc ⊥ r, hc ⊤ r', Finsupp.sum, Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x hx => ?_
  have h₁ := (hκ x fun hN => Finsupp.mem_support_iff.mp hx (hcN x hN)).2
  have h₂ := dvd_mul_of_dvd_right h₁ (c x)
  convert h₂ using 1
  ring

end TopComb.OrbitDegree
