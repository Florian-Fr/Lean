module

public import TopComb.Index.OrbitDegreeCorollaries.CoefficientCongruence

/-!
# Degrees for actions with a fixed point and orbits of divisible size

Let a finite group `G` act on a closed manifold `M`, and let `d` divide the size of every orbit with
more than one point. For equivariant maps from `M` to the unit sphere of an orthogonal
representation, the degrees are determined modulo `d` by the degrees on the fixed set of `G`. The
case `d = |G|` is that of semi-free actions, Corollary 3.7 of Kushkuley and Balanov, *Geometric
Methods in Degree Theory for Equivariant Maps* (pp. 51 and 73).

* `TopComb.OrbitDegree.FixedRow.index_dvd_orbitCoeff`: the contribution of an orbit to the degree on
  the fixed set of a normal subgroup is divisible by the size of the orbit;
* `TopComb.OrbitDegree.degree_modEq_of_index_dvd`: the case without fixed points of equal
  dimensions;
* `TopComb.OrbitDegree.degree_sub_modEq_mul_of_index_dvd`: the case of a connected fixed set;
* `TopComb.OrbitDegree.FixedRow.isCoprime_coeff_of_semifree`: if both actions are free outside the
  fixed vectors, the coefficient of a fixed point is prime to the order of the group.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] [Finite G] {M T V : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {τ : LinearTube M T K a}

/-- The coefficient of an orbit `G / K` in the row of a normal subgroup `H` is divisible by the
number `|G / K|` of its points. -/
theorem FixedRow.index_dvd_orbitCoeff {H : Subgroup G} [H.Normal] (r : FixedRow ρ M H)
    (D : NormalModel τ ρ) : (K.index : ℤ) ∣ r.orbitCoeff D := by
  classical
  by_cases hHK : H ≤ K
  swap
  · refine ⟨0, (r.orbitCoeff_eq_zero D fun g hg => hHK fun h hh => ?_).trans (mul_zero _).symm⟩
    have := hg (g * h * g⁻¹) (‹H.Normal›.conj_mem h hh g)
    simpa [mul_assoc] using this
  have hall (g : G) : ∀ h ∈ H, g⁻¹ * h * g ∈ K := fun h hh => hHK (by
    simpa using ‹H.Normal›.conj_mem h hh g⁻¹)
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
  let c (q : G ⧸ K) : ℤ := r.coeff D (hall q.out)
  have hc (g : G) : c g = r.coeff D (hall g) :=
    r.coeff_mul_right D (hall g) _ (QuotientGroup.eq.mp (Quotient.out_eq (g : G ⧸ K)).symm)
  have hS : r.orbitCoeff D = ∑ q, c q := by
    let _ := Fintype.ofFinite {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}
    rw [FixedRow.orbitCoeff]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun q : G ⧸ K => hall q.out) _ _ fun _ => rfl
  by_cases h0 : r.orbitCoeff D = 0
  · rw [h0]
    exact dvd_zero _
  -- the translations change all coefficients by one sign, which is `1` if the sum is not zero
  have hn (n : G) : ∀ x, x ∈ H ↔ n * x * n⁻¹ ∈ H := fun x =>
    ⟨fun hx => ‹H.Normal›.conj_mem x hx n, fun hx => by
      simpa [mul_assoc] using ‹H.Normal›.conj_mem _ hx n⁻¹⟩
  have hone (n : G) (q : G ⧸ K) : c (n • q) = c q := by
    obtain ⟨ε, hε, -, h⟩ := r.exists_sign_translate r (hn n)
    have h₁ (q : G ⧸ K) : c q = ε * c (n • q) := by
      induction q using QuotientGroup.induction_on with | H g => ?_
      rw [show n • (g : G ⧸ K) = ((n * g : G) : G ⧸ K) from rfl, hc, hc]
      exact h D (hall (n * g)) (hall g) rfl
    have h₂ : r.orbitCoeff D = ε * r.orbitCoeff D := by
      conv_lhs => rw [hS, Finset.sum_congr rfl fun q _ => h₁ q, ← Finset.mul_sum]
      rw [hS]
      exact congrArg _ (Equiv.sum_comp (MulAction.toPerm n) c)
    have h₃ : ε = 1 := by
      rcases hε with rfl | rfl
      · rfl
      · omega
    rw [h₁ q, h₃, one_mul]
  have hconst (q : G ⧸ K) : c q = c ((1 : G) : G ⧸ K) := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    have := hone g ((1 : G) : G ⧸ K)
    rwa [show g • ((1 : G) : G ⧸ K) = ((g * 1 : G) : G ⧸ K) from rfl, mul_one] at this
  rw [hS, Finset.sum_congr rfl fun q _ => hconst q, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  exact dvd_mul_right _ _

/-- The local data at a point which is not fixed by `G`: the coefficient of its orbit is divisible
by the size of the orbit in the degree on `M`, and zero in the degree on the fixed points of `G`. -/
private theorem exists_hasOrbitCoeff {d : ℕ} (hM : IsLocallyLinear G M) {N : Set M}
    (hN : IsClosed N) (hd : ∀ x ∉ N, DimLE ρ x) {x : M} (hx : x ∉ N)
    (hdvd : stabilizer G x ≠ ⊤ → d ∣ (stabilizer G x).index)
    (h : stabilizer G x ≠ ⊤ ∨ ¬ DimEq ρ x) :
    ∃ κ : ∀ H : Subgroup G, FixedRow ρ M H → ℤ, HasOrbitCoeff ρ x κ ∧
      (∀ r : FixedRow ρ M ⊥, (d : ℤ) ∣ κ ⊥ r) ∧ ∀ r : FixedRow ρ M ⊤, κ ⊤ r = 0 := by
  obtain ⟨S, i₁, i₂, i₃, χ, hχ⟩ := hM x
  by_cases he : DimEq ρ x
  · have hK := h.resolve_right (not_not.mpr he)
    have hf : finrank ℝ χ.fix + 1 = finrank ℝ (fixedVec ρ (stabilizer G x)) := by
      obtain ⟨S', j₁, j₂, j₃, χ', hχ'⟩ := he
      rw [← hχ', finrank_eq_of_isOpenEmbedding_of_eq χ.isOpenEmbedding_fix χ'.isOpenEmbedding_fix
        (u := 0) (v := 0) (Subtype.ext (χ.apply_zero.trans χ'.apply_zero.symm))]
    obtain ⟨D⟩ := exists_normalModel_of_dimLE hM hN hd hx χ hχ hf
    refine ⟨fun _ r => r.orbitCoeff D, ⟨S, i₁, i₂, i₃, inferInstance, χ, hχ, Or.inr ⟨D, rfl⟩⟩,
      fun r => (Int.natCast_dvd_natCast.mpr (hdvd hK)).trans (r.index_dvd_orbitCoeff D),
      fun r => r.orbitCoeff_eq_zero D fun g hg => hK ?_⟩
    refine (Subgroup.eq_top_iff' _).mpr fun k => ?_
    simpa [mul_assoc] using hg (g * k * g⁻¹) (Subgroup.mem_top _)
  · exact ⟨fun _ _ => 0, ⟨S, i₁, i₂, i₃, inferInstance, χ, hχ, Or.inl
      ⟨lt_of_le_of_ne (hd x hx S i₁ i₂ i₃ χ) fun h => he ⟨S, i₁, i₂, i₃, χ, h⟩, rfl⟩⟩,
      fun _ => dvd_zero _, fun _ => rfl⟩

/-- **Orbits of divisible size, the case of different dimensions.** Let the finite group `G` act
locally linearly on `M`, let `φ` and `ψ` be equivariant maps to the unit sphere of `V` which are
related on the closed invariant set `N`, and let `dim M^K ≤ dim S(V^K)` hold for the isotropy groups
of the points outside `N`. Let `d` divide the size of each orbit outside `N` with more than one
point. If the inequality is strict at the fixed points of `G` outside `N`, for example if there are
no such points, the degrees of `φ` and `ψ` are congruent modulo `d`. -/
theorem degree_modEq_of_index_dvd {d : ℕ} (hM : IsLocallyLinear G M) {φ ψ : C(M, sphere (0 : V) 1)}
    (hφ : IsEquiv ρ φ) (hψ : IsEquiv ρ ψ) {N : Set M} (hN : IsClosed N)
    (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (h : Related ρ N φ ψ) (hd : ∀ x ∉ N, DimLE ρ x)
    (hdvd : ∀ x ∉ N, stabilizer G x ≠ ⊤ → d ∣ (stabilizer G x).index)
    (hd' : ∀ x ∉ N, stabilizer G x = ⊤ → ¬ DimEq ρ x) (r : FixedRow ρ M ⊥) :
    r.deg φ hφ ≡ r.deg ψ hψ [ZMOD d] := by
  classical
  have key (x : M) : ∃ κ : ∀ H : Subgroup G, FixedRow ρ M H → ℤ, x ∉ N →
      HasOrbitCoeff ρ x κ ∧ ∀ r : FixedRow ρ M ⊥, (d : ℤ) ∣ κ ⊥ r := by
    by_cases hx : x ∈ N
    · exact ⟨fun _ _ => 0, fun h => (h hx).elim⟩
    · obtain ⟨κ, h₁, h₂, -⟩ := exists_hasOrbitCoeff hM hN hd hx (hdvd x hx)
        ((em (stabilizer G x = ⊤)).symm.imp_right (hd' x hx))
      exact ⟨κ, fun _ => ⟨h₁, h₂⟩⟩
  choose κ hκ using key
  obtain ⟨c, hcN, hc⟩ := exists_degree_sub_eq_sum_orbits hφ hψ hN hNi h κ
    fun x hx => ⟨1, by rw [one_smul]; exact (hκ x hx).1⟩
  refine Int.modEq_iff_dvd.mpr ?_
  rw [hc ⊥ r, Finsupp.sum]
  refine Finset.dvd_sum fun x hx => dvd_mul_of_dvd_right ((hκ x fun hN => ?_).2 r) _
  exact Finsupp.mem_support_iff.mp hx (hcN x hN)

/-- **Orbits of divisible size, the case of equal dimensions.** Let the finite group `G` act locally
linearly on `M`, let `φ` and `ψ` be equivariant maps to the unit sphere of `V` which are related on
the closed invariant set `N`, and let `dim M^K ≤ dim S(V^K)` hold for the isotropy groups of the
points outside `N`. Let `d` divide the size of each orbit outside `N` with more than one point, and
let the fixed set of `G` be connected, with a normal model `D` at one of its points. The difference
of the degrees is congruent modulo `d` to the product of the difference of the degrees on the fixed
set of `G` and of the coefficients of `D` in the two rows. -/
theorem degree_sub_modEq_mul_of_index_dvd {d : ℕ} (hM : IsLocallyLinear G M)
    {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) (hψ : IsEquiv ρ ψ) {N : Set M}
    (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (h : Related ρ N φ ψ)
    (hd : ∀ x ∉ N, DimLE ρ x)
    (hdvd : ∀ x ∉ N, stabilizer G x ≠ ⊤ → d ∣ (stabilizer G x).index)
    {τ : LinearTube M T (⊤ : Subgroup G) a} (D : NormalModel τ ρ) (r : FixedRow ρ M ⊥)
    (r' : FixedRow ρ M ⊤) :
    r.deg ψ hψ - r.deg φ hφ ≡ r'.orbitCoeff D * r.orbitCoeff D *
      (r'.deg ψ hψ - r'.deg φ hφ) [ZMOD d] := by
  classical
  have hpre : IsPreconnected (fixedSubMulAction (⊤ : Subgroup G) M : Set M) :=
    have := r'.connectedSpace
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hβ : r'.orbitCoeff D * r'.orbitCoeff D = 1 := by
    rw [r'.orbitCoeff_top D]
    rcases r'.coeff_self D fun _ _ => Subgroup.mem_top _ with h | h <;> rw [h] <;> rfl
  have key (x : M) : ∃ κ : ∀ H : Subgroup G, FixedRow ρ M H → ℤ, x ∉ N →
      HasOrbitCoeff ρ x κ ∧
        (d : ℤ) ∣ κ ⊥ r - r'.orbitCoeff D * r.orbitCoeff D * κ ⊤ r' := by
    by_cases hx : x ∈ N
    · exact ⟨fun _ _ => 0, fun h => (h hx).elim⟩
    by_cases hK : stabilizer G x = ⊤
    · obtain ⟨ε, -, h₁⟩ := D.hasOrbitCoeff hM hpre hK
      refine ⟨_, fun _ => ⟨h₁, ?_⟩⟩
      have h₂ : ε * r.orbitCoeff D - r'.orbitCoeff D * r.orbitCoeff D * (ε * r'.orbitCoeff D) =
        0 := by linear_combination -(ε * r.orbitCoeff D) * hβ
      rw [h₂]
      exact dvd_zero _
    · obtain ⟨κ, h₁, h₂, h₃⟩ := exists_hasOrbitCoeff hM hN hd hx (hdvd x hx) (Or.inl hK)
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

/-- **Semi-free actions on both sides.** Let `a` be a fixed point of `G` with a linear chart `T`,
and let `G` act freely on `T` and on `V` outside the fixed vectors. The coefficient of a normal
model at `a` in the degree on `M` is prime to the order of `G`. -/
theorem FixedRow.isCoprime_coeff_of_semifree {τ : LinearTube M T (⊤ : Subgroup G) a}
    (r : FixedRow ρ M ⊥) (D : NormalModel τ ρ)
    (hT : ∀ t ∉ τ.fix, ∀ k, τ.rep k t = t → k = 1)
    (hV : ∀ v ∉ fixedVec ρ ⊤, ∀ g, ρ g v = v → g = 1) (hg : ∀ h ∈ (⊥ : Subgroup G),
      (1 : G)⁻¹ * h * 1 ∈ (⊤ : Subgroup G)) : IsCoprime (r.coeff D hg) (Nat.card G : ℤ) := by
  have hQ : (⊤ : Subgroup G) ≤ Subgroup.normalizer ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.normalizer_eq_top]
  let _ := r.chart τ hg
  let F := D.std hg (ContinuousMap.id _)
  have hF (x : τ.fixAt ⊥ 1 × ℝ) : (F x : V) = D.A (τ.proj x.1, x.2) + D.c x.1 := by
    change ρ 1 _ = _
    rw [map_one]
    rfl
  -- the coordinates with an inner product
  let E := WithLp 2 (ℝ × τ.fixAt ⊥ 1)
  let i : E ≃ₜ τ.fixAt ⊥ 1 × ℝ :=
    (WithLp.homeomorphProd 2 ℝ (τ.fixAt ⊥ 1)).trans (Homeomorph.prodComm _ _)
  have hE : finrank ℝ E = r.m + 1 + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × τ.fixAt ⊥ 1)).finrank_eq, Module.finrank_prod,
      finrank_self, r.finrank_fixAt τ hg, add_comm]
  have : Fact (finrank ℝ E = r.m + 1 + 1) := ⟨hE⟩
  let _ : ChartedSpace (r.E × ℝ) E := (ContinuousLinearEquiv.ofFinrankEq
    (hE.trans r.finrank_prod.symm)).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have key : (r.oP.comap (τ.isOpenEmbedding_cyl hg)).localDegree r.oV r.finrank_prod F 0 =
      ((r.oP.comap (τ.isOpenEmbedding_cyl hg)).comap i.isOpenEmbedding).localDegree r.oV
        r.finrank_prod (F.comp (i : C(E, _))) 0 :=
    ((r.oP.comap (τ.isOpenEmbedding_cyl hg)).localDegree_comap_comp r.oV r.finrank_prod r.fact.out
      (j := (i : C(E, _))) i.isOpenEmbedding F fun x _ => by
        obtain ⟨y, hy⟩ := i.surjective x
        exact ⟨y, hy⟩).symm
  let θ := τ.sliceRep (H := ⊥) le_rfl hQ
  let η := valueRep ρ hQ
  have hθ (x : E) (q : (⊤ : Subgroup G)) : θ q x = x ↔ τ.rep q x.snd = x.snd :=
    ⟨fun h => congrArg (fun z : E => (z.snd : T)) h, fun h =>
      WithLp.ofLp_injective 2 (Prod.ext rfl (Subtype.ext h))⟩
  have hθ' (x : E) : x ∈ fixedVec θ ⊤ ↔ (x.snd : T) ∈ τ.fix :=
    ⟨fun h q hq => (hθ x q).mp (h q hq), fun h q hq => (hθ x q).mpr (h q hq)⟩
  have hη' (v : fixedVec ρ ⊥) : v ∈ fixedVec η ⊤ ↔ (v : V) ∈ fixedVec ρ ⊤ :=
    ⟨fun h g _ => congrArg Subtype.val (h ⟨g, Subgroup.mem_top g⟩ (Subgroup.mem_top _)),
      fun h q _ => Subtype.ext (h q (Subgroup.mem_top _))⟩
  have hmem (u : T) (hu : u ∈ τ.fix) : u ∈ τ.fixAt ⊥ 1 := fun k _ => hu k (Subgroup.mem_top k)
  have hmem' (v : V) : v ∈ fixedVec ρ ⊥ := fun g hg => by
    rw [Subgroup.mem_bot.mp hg, map_one]
    rfl
  let A₁ : fixedVec θ ⊤ ≃ₗ[ℝ] τ.fix × ℝ :=
    { toFun := fun x => (⟨(x : E).snd, (hθ' x).mp x.2⟩, (x : E).fst)
      invFun := fun p => ⟨WithLp.toLp 2 (p.2, ⟨p.1, hmem _ p.1.2⟩), (hθ' _).mpr p.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let A₂ : fixedVec ρ (⊤ : Subgroup G) ≃ₗ[ℝ] fixedVec η ⊤ :=
    { toFun := fun v => ⟨⟨v, hmem' v⟩, (hη' _).mpr v.2⟩
      invFun := fun v => ⟨(v : fixedVec ρ ⊥), (hη' _).mp v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := isCoprime_localDegree_of_semifree
    ((r.oP.comap (τ.isOpenEmbedding_cyl hg)).comap i.isOpenEmbedding) r.finrank_prod r.oV θ η
    (F := F.comp (i : C(E, _)))
    (fun x hx q hq => hT x.snd (fun h => hx ((hθ' x).mpr h)) q ((hθ x q).mp hq))
    (fun v hv q hq => Subtype.ext (hV v (fun h => hv ((hη' v).mpr h)) q (congrArg Subtype.val hq)))
    (fun q x => ?_) (fun x hx => ?_)
    ((A₁.trans D.A.toLinearEquiv).trans A₂).toContinuousLinearEquiv fun u => ?_
  · rw [Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv] at h
    change IsCoprime (r.sign * _) _
    have h₁ : IsCoprime r.sign (Nat.card G : ℤ) := by
      rcases r.sign_eq with h | h <;> rw [h]
      · exact isCoprime_one_left
      · exact isCoprime_one_left.neg_left
    refine h₁.mul_left ?_
    rw [← key] at h
    exact h
  · refine Subtype.ext ((hF (i (θ q x))).trans ?_)
    have h₁ : τ.proj (τ.rep q x.snd) = τ.proj x.snd := τ.proj_rep _ _
    change (D.A (τ.proj (τ.rep q x.snd), x.fst) : V) + D.c (τ.rep q x.snd) = ρ q (F (i x))
    rw [hF, h₁, D.c_smul, map_add, (D.A _).2 q q.2]
    rfl
  · obtain ⟨h₁, h₂⟩ := D.apply_eq_zero (g := 1) (congrArg Subtype.val (show F (i x) = 0 from hx))
    have h₃ : τ.proj (i x).1 = 0 := congrArg Prod.fst h₁
    have h₄ : ((i x).1 : T) = 0 := (congrArg Subtype.val (τ.proj_coe ⟨(i x).1, h₂⟩)).symm.trans
      (congrArg Subtype.val h₃)
    exact i.injective (Prod.ext (Subtype.ext h₄) (congrArg Prod.snd h₁ :))
  · refine Subtype.ext ((hF (i u)).trans ?_)
    have hu : ((i u).1 : T) ∈ τ.fix := (hθ' _).mp u.2
    rw [D.c_eq_zero_iff.mpr hu, add_zero,
      show τ.proj ((i u).1 : T) = ⟨(i u).1, hu⟩ from τ.proj_coe ⟨(i u).1, hu⟩]
    rfl

end TopComb.OrbitDegree
