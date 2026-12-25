module

public import TopComb.Index.OrbitDegreeCorollaries.ChainModels
public import TopComb.Index.OrbitDegreeCorollaries.CoefficientCongruence

/-!
# Coefficients of normal models for a chain of isotropy groups

Let `H 0 ⊇ H 1 ⊇ … ⊇ H n` be subgroups of a finite group which are normal in the isotropy group `L`
of a point, with equal dimensions of the fixed sets in the source and in the unit sphere of `V`.
Under a condition on the isotropy groups which are not comparable with the groups `H j`, there are
normal models for the groups `H j` in one chart whose coefficients are multiplicative along the
chain. So the coefficient of `H j` in the row of `H i` is, up to a sign which depends on `j` only,
the product of integers `a j, …, a (i - 1)`. This is the algebra of Corollary 3.10 in Kushkuley and
Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (pp. 52 and 74).

* `TopComb.OrbitDegree.LinearTube.IsTube.exists_normalModel_chain`: the normal models;
* `TopComb.OrbitDegree.eq_mul_prod_of_chain`: the products;
* `TopComb.OrbitDegree.coeff_mul_coeff_modEq_of_isotropy`: the congruence of the coefficients of
  arbitrary normal models modulo `|Q / H|`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

/-- Let `c j i`, for `j ≤ i`, be integers with `c j j = ± 1` and
`c (j + 1) (j + 1) * c j i = c (j + 1) i * c j (j + 1)`. For the integers
`a j = c j j * c j (j + 1)` the number `c j i` is the product of `c j j` and of
`a j, …, a (i - 1)`. -/
theorem eq_mul_prod_of_chain {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℤ)
    (h₁ : ∀ j, c j j = 1 ∨ c j j = -1) (h₂ : ∀ (j : Fin n) (i : Fin (n + 1)), j.succ ≤ i →
      c j.succ j.succ * c j.castSucc i = c j.succ i * c j.castSucc j.succ) {j i : Fin (n + 1)}
    (hji : j ≤ i) : c j i = c j j * ∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i,
      c l.castSucc l.castSucc * c l.castSucc l.succ := by
  have hsq (j : Fin (n + 1)) : c j j * c j j = 1 := by
    rcases h₁ j with h | h <;> rw [h] <;> rfl
  induction j using Fin.reverseInduction generalizing i with
  | last =>
    obtain rfl := Fin.last_le_iff.mp hji
    rw [Finset.prod_eq_one, mul_one]
    intro l hl
    have := (Finset.mem_filter.mp hl).2
    exact absurd this.2 (not_lt.mpr this.1)
  | cast j ih =>
    rcases hji.eq_or_lt with rfl | hlt
    · rw [Finset.prod_eq_one, mul_one]
      intro l hl
      have := (Finset.mem_filter.mp hl).2
      exact absurd this.2 (not_lt.mpr this.1)
    · have hs : j.succ ≤ i := Fin.castSucc_lt_iff_succ_le.mp hlt
      have h₃ : (Finset.univ.filter fun l : Fin n => j.castSucc ≤ l.castSucc ∧ l.castSucc < i) =
          insert j (Finset.univ.filter fun l : Fin n => j.succ ≤ l.castSucc ∧ l.castSucc < i) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h, h'⟩
          rcases h.eq_or_lt with h | h
          · exact Or.inl (Fin.castSucc_injective _ h).symm
          · exact Or.inr ⟨Fin.castSucc_lt_iff_succ_le.mp h, h'⟩
        · rintro (rfl | ⟨h, h'⟩)
          · exact ⟨le_rfl, hlt⟩
          · exact ⟨(Fin.castSucc_lt_succ).le.trans h, h'⟩
      have h₄ : j ∉ Finset.univ.filter fun l : Fin n => j.succ ≤ l.castSucc ∧ l.castSucc < i := by
        intro h
        exact absurd (Finset.mem_filter.mp h).2.1 (not_le.mpr Fin.castSucc_lt_succ)
      rw [h₃, Finset.prod_insert h₄]
      have h₅ := ih hs
      have h₆ := h₂ j i hs
      rw [h₅] at h₆
      linear_combination c j.succ j.succ * h₆ - c j.castSucc i * hsq j.succ +
        c j.castSucc j.succ * (∏ l : Fin n with j.succ ≤ l.castSucc ∧ l.castSucc < i,
          c l.castSucc l.castSucc * c l.castSucc l.succ) * (hsq j.succ - hsq j.castSucc)

variable {G : Type*} [Group G] [Finite G] {M T V : Type} [TopologicalSpace M] [T2Space M]
  [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {τ : LinearTube M T L a}

omit [Finite G] [T2Space M] [FiniteDimensional ℝ V] in
/-- The dimensions at an isotropy group `J` of a vector of a tube which does not contain `K`, if
`dim V^{JK} ≤ dim T^{JK} + 1`. -/
theorem LinearTube.IsTube.finrank_add_le (hM : IsLocallyLinear G M) (hd : ∀ x : M, DimLE ρ x)
    (hτ : τ.IsTube) {K : Subgroup G} (hKL : K ≤ L)
    (h : ∀ x : M, stabilizer G x ≤ L → ¬ K ≤ stabilizer G x →
      finrank ℝ (fixedVec ρ (stabilizer G x ⊔ K)) ≤
        finrank ℝ (τ.fixAt (stabilizer G x ⊔ K) 1) + 1) (t : T) (J : Subgroup L)
    (hJ : ∀ l, l ∈ J ↔ τ.rep l t = t) (hKJ : ¬ K.subgroupOf L ≤ J) :
    finrank ℝ (fixedVec τ.rep J) + finrank ℝ (fixedVec (ρ.comp L.subtype) (J ⊔ K.subgroupOf L)) ≤
      finrank ℝ (fixedVec (ρ.comp L.subtype) J) +
        finrank ℝ (fixedVec τ.rep (J ⊔ K.subgroupOf L)) := by
  let J' := stabilizer G (τ.e t)
  have hJ' (g : G) : g ∈ J' ↔ ∃ hg : g ∈ L, (⟨g, hg⟩ : L) ∈ J := by
    rw [hτ.mem_stabilizer_iff]
    exact exists_congr fun hg => (hJ _).symm
  have hJL : J' ≤ L := fun g hg => ((hJ' g).mp hg).1
  have hJJ : J = J'.subgroupOf L := Subgroup.ext fun l =>
    ⟨fun hl => (hJ' l).mpr ⟨l.2, hl⟩, fun hl => ((hJ' l).mp hl).2⟩
  have hsup : J ⊔ K.subgroupOf L = (J' ⊔ K).subgroupOf L := by
    rw [hJJ, Subgroup.subgroupOf_sup hJL hKL]
  have hT (N : Subgroup G) : fixedVec τ.rep (N.subgroupOf L) = τ.fixAt N 1 := by
    ext v
    refine forall_congr' fun l => ?_
    have : l ∈ N.subgroupOf L ↔ (1 : G) * l * 1⁻¹ ∈ N := by simp [Subgroup.mem_subgroupOf]
    exact imp_congr this Iff.rfl
  have hV {N : Subgroup G} (hN : N ≤ L) :
      fixedVec (ρ.comp L.subtype) (N.subgroupOf L) = fixedVec ρ N := Submodule.ext fun v =>
    ⟨fun h g hg => h ⟨g, hN hg⟩ hg, fun h l hl => h l hl⟩
  rw [hsup, hJJ, hT, hT, hV hJL, hV (sup_le hJL hKL)]
  have h₁ := h (τ.e t) hJL fun hKJ' => hKJ fun l hl => ((hJ' l).mp (hKJ' hl)).2
  obtain ⟨R, i₁, i₂, i₃, χ, -⟩ := hM (τ.e t)
  have h₂ := hd (τ.e t) R i₁ i₂ i₃ χ
  rw [← hτ.finrank_fixAt χ] at h₂
  change finrank ℝ (τ.fixAt J' 1) + 1 ≤ finrank ℝ (fixedVec ρ J') at h₂
  change finrank ℝ (fixedVec ρ (J' ⊔ K)) ≤ finrank ℝ (τ.fixAt (J' ⊔ K) 1) + 1 at h₁
  omega

variable [CompactSpace M]

/-- **Normal models for a chain of subgroups.** Let `H 0 ⊇ … ⊇ H n` be normal subgroups of `L`, let
the dimension of the fixed space of each `H j` in the tube for `L` be one less than that in `V`, and
let `dim V^{JK} ≤ dim T^{JK} + 1` for `K = H j` and for the isotropy groups `J` which do not contain
`K`. There are normal models `D j` for the groups `H j` in the chart for `L`, such that
`α(H (j+1), H (j+1)) α(H j, P) = α(H (j+1), P) α(H j, H (j+1))` for the subgroups `P` of
`H (j+1)`. -/
theorem LinearTube.IsTube.exists_normalModel_chain (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, DimLE ρ x) (hτ : τ.IsTube) {n : ℕ} (H : Fin (n + 1) → Subgroup G)
    (hH : Antitone H) (hL : ∀ j, H j ≤ L) (hn : ∀ j, ((H j).subgroupOf L).Normal)
    (hdim : ∀ j, finrank ℝ (τ.restrict (hL j)).fix + 1 = finrank ℝ (fixedVec ρ (H j)))
    (h : ∀ (j) (x : M), stabilizer G x ≤ L → ¬ H j ≤ stabilizer G x →
      finrank ℝ (fixedVec ρ (stabilizer G x ⊔ H j)) ≤
        finrank ℝ (τ.fixAt (stabilizer G x ⊔ H j) 1) + 1) :
    ∃ D : ∀ j, NormalModel (τ.restrict (hL j)) ρ, ∀ (j : Fin n) {P : Subgroup G}
      (r : FixedRow ρ M P) (r' : FixedRow ρ M (H j.succ))
      (h₁ : ∀ g ∈ H j.succ, (1 : G)⁻¹ * g * 1 ∈ H j.succ)
      (h₂ : ∀ g ∈ H j.succ, (1 : G)⁻¹ * g * 1 ∈ H j.castSucc)
      (h₃ : ∀ g ∈ P, (1 : G)⁻¹ * g * 1 ∈ H j.succ)
      (h₄ : ∀ g ∈ P, (1 : G)⁻¹ * g * 1 ∈ H j.castSucc),
      r'.coeff (D j.succ) h₁ * r.coeff (D j.castSucc) h₄ =
        r.coeff (D j.succ) h₃ * r'.coeff (D j.castSucc) h₂ := by
  -- the chain in the opposite order
  let κ (i : ℕ) : Fin (n + 1) := ⟨n - i, by omega⟩
  let P (i : ℕ) : Subgroup L := (H (κ i)).subgroupOf L
  have hP : Monotone P := fun i k hik => Subgroup.comap_mono (hH (by
    change n - k ≤ n - i
    omega))
  obtain ⟨c, hc, hc'⟩ := LinearTube.exists_isNormalMap_seq (τ := τ) (ρ := ρ) P (fun i => hn (κ i))
    hP fun i t J hJ hKJ => hτ.finrank_add_le hM hd (hL (κ i)) (h (κ i)) t J hJ hKJ
  have hκ (j : Fin (n + 1)) : κ (n - j) = j := Fin.ext (by
    change n - (n - (j : ℕ)) = j
    omega)
  have hcj (j : Fin (n + 1)) : τ.IsNormalMap ρ ((H j).subgroupOf L) (c (n - j)) := by
    have := hc (n - j)
    change τ.IsNormalMap ρ ((H (κ (n - j))).subgroupOf L) _ at this
    rwa [hκ] at this
  refine ⟨fun j => (hcj j).model (hL j) (hdim j), fun j S r r' h₁ h₂ h₃ h₄ => ?_⟩
  refine r.coeff_mul_coeff_eq (τ := τ.restrict (hL j.castSucc)) (hH (Fin.castSucc_lt_succ).le) r'
    ((hcj j.castSucc).model (hL _) (hdim _)) ((hcj j.succ).model (hL _) (hdim _)) (fun t => ?_)
    h₁ h₂ h₃ h₄
  have h₅ : n - (j.castSucc : ℕ) = n - (j.succ : ℕ) + 1 := by
    have := j.2
    change n - (j : ℕ) = n - ((j : ℕ) + 1) + 1
    omega
  have h₆ := hc' (n - (j.succ : ℕ)) t
  rw [← h₅] at h₆
  refine h₆.trans ?_
  have h₇ : fixedVec τ.rep (P (n - (j.succ : ℕ))) = (τ.restrict (hL j.succ)).fix := by
    change fixedVec τ.rep ((H (κ (n - (j.succ : ℕ)))).subgroupOf L) = _
    rw [hκ]
    exact Submodule.ext fun v => ⟨fun h k _ => h (Subgroup.inclusion (hL j.succ) k) k.2,
      fun h l hl => h ⟨l, hl⟩ (Subgroup.mem_top _)⟩
  rw [h₇]
  rfl

omit [Finite G] [CompactSpace M] [T2Space M] [ContinuousConstSMul G M] in
/-- Linear charts for a subgroup at the points which it fixes. -/
theorem IsLocallyLinear.exists_linearTube (hM : IsLocallyLinear G M) (K : Subgroup G) (x : M)
    (hx : ∀ k ∈ K, k • x = x) : ∃ (R : Type) (_ : NormedAddCommGroup R)
      (_ : InnerProductSpace ℝ R) (_ : FiniteDimensional ℝ R), Nonempty (LinearTube M R K x) := by
  obtain ⟨R, i₁, i₂, i₃, χ, -⟩ := hM x
  exact ⟨R, i₁, i₂, i₃, ⟨χ.restrict hx⟩⟩

/-- **Congruence of the products of the coefficients of arbitrary normal models.** Let `K ⊆ L` be
isotropy groups of a locally linear action with connected fixed sets, let `H ⊆ K`, and let `D` and
`D'` be normal models for `L` and for `K`, in charts at arbitrary points. Let `Q` be a subgroup of
`K` which contains `H` as a normal subgroup. Suppose either that `Q = K` and that each isotropy
group of `M` between `H` and `K` is equal to `H` or to `K`, or has a fixed set of smaller dimension
than in the unit sphere of `V`, or that each isotropy group between `H` and `K` is equal to `H` or
to `K`. Then `α(K, K) α(L, H) ≡ α(K, H) α(L, K)` modulo `|Q / H|`. -/
theorem coeff_mul_coeff_modEq_of_isotropy (hM : IsLocallyLinear G M) (hd : ∀ x : M, DimLE ρ x)
    {K H Q : Subgroup G} (hKL : K ≤ L) (hL' : ∃ x : M, stabilizer G x = L)
    (hK' : ∃ x : M, stabilizer G x = K) (hLc : IsPreconnected (fixedSubMulAction L M : Set M))
    (hKc : IsPreconnected (fixedSubMulAction K M : Set M)) (hQK : Q ≤ K)
    (hQ : Q ≤ Subgroup.normalizer (H : Set G)) (hHQ : H ≤ Q)
    (hb : (Q = K ∧ ∀ x : M, H ≤ stabilizer G x → stabilizer G x ≤ K →
      stabilizer G x = H ∨ stabilizer G x = K ∨ ¬ DimEq ρ x) ∨
      ∀ x : M, H ≤ stabilizer G x → stabilizer G x ≤ K → stabilizer G x = H ∨ stabilizer G x = K)
    {T' : Type} [NormedAddCommGroup T'] [InnerProductSpace ℝ T'] [FiniteDimensional ℝ T'] {b : M}
    {τ' : LinearTube M T' K b} (D : NormalModel τ ρ) (D' : NormalModel τ' ρ)
    (r : FixedRow ρ M H) (r' : FixedRow ρ M K)
    (hK : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ K) (hL : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ L)
    (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K) (hg' : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ L) :
    r'.coeff D' hK * r.coeff D hg' ≡ r.coeff D' hg * r'.coeff D hL
      [ZMOD (H.relIndex Q : ℤ)] := by
  obtain ⟨x, rfl⟩ := hL'
  obtain ⟨y, hy⟩ := hK'
  obtain ⟨R, _, _, _, χ, hχ⟩ := hM x
  obtain ⟨D₁, ε, hε, h₁⟩ := exists_normalModel_of_isConnected hLc
    (fun z hz => hM.exists_linearTube _ z hz) D χ
  obtain ⟨D₂, ε', hε', h₂⟩ := exists_normalModel_of_isConnected hKc
    (fun z hz => hM.exists_linearTube _ z hz) D' (χ.restrict hKL)
  obtain ⟨u, hu⟩ := LinearTube.exists_isotropy_eq hM hKc hy χ hKL
  have key := r.coeff_mul_coeff_modEq hKL r' D₁ D₂ hK hL hg hg' hQK hQ hHQ
    fun t ht htK J hHJ hJQ hJ => by
      rcases hb with ⟨rfl, hb⟩ | hb
      · refine hχ.eq_or_finrank_lt hM hd hu hKL hHQ hb ht htK fun g => ⟨fun h => ?_, ?_⟩
        · exact ⟨hJQ h, hKL (hJQ h), (hJ g (hJQ h)).mp h⟩
        · rintro ⟨hg, _, h⟩
          exact (hJ g hg).mpr h
      · obtain ⟨v, -, hv⟩ := hχ.exists_isotropy_inter hu t Filter.univ_mem
        have h₃ : H ≤ stabilizer G (χ.e v) := fun h hh => (hv h).mpr
          ⟨hQK (hHQ hh), hKL (hQK (hHQ hh)), ht _ (by
            change (1 : G) * h * 1⁻¹ ∈ H
            simpa using hh)⟩
        rcases hb (χ.e v) h₃ fun g hg => ((hv g).mp hg).1 with h | h
        · refine Or.inl (le_antisymm (fun g hg => ?_) hHJ)
          rw [← h, hv]
          exact ⟨hQK (hJQ hg), hKL (hQK (hJQ hg)), (hJ g (hJQ hg)).mp hg⟩
        · obtain ⟨k, hk, hk'⟩ := htK
          obtain ⟨-, _, h₄⟩ := (hv k).mp (h.symm ▸ hk)
          exact (hk' h₄).elim
  rw [h₁, h₁, h₂, h₂] at key
  have hs : (ε' * ε) * (ε' * ε) = 1 := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> rfl
  have h₃ := key.mul_left (ε' * ε)
  convert h₃ using 1
  · linear_combination -(r'.coeff D' hK * r.coeff D hg') * hs
  · linear_combination -(r.coeff D' hg * r'.coeff D hL) * hs

end TopComb.OrbitDegree
