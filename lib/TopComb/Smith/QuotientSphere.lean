module

public import TopComb.Smith.Explicit
public import TopComb.Smith.SpecialHomology

@[expose] public section

/-!
# Orbit spaces of homology spheres (Exercise III.3, mod `p` part)

Bredon, *Introduction to Compact Transformation Groups*, Exercise III.3 (p. 167): let `G` be
cyclic of prime order `p`, acting regularly on a finite-dimensional complex `K` which is a mod `p`
homology `n`-sphere, with `K^G` a mod `p` homology `r`-sphere (`r = −1`: `K^G = ∅`). Then
`H_i(K/G; 𝔽_p) ≅ 𝔽_p` for `i = 0` and for `r + 2 ≤ i ≤ n`, and `H_i(K/G; 𝔽_p) = 0` otherwise.
Here `r < n` (for `r = n` the trivial action on a sphere has `K/G = K`).

* The Smith homology of a sphere: `H^ρ_i(K) = 0` for `i > n` and for `i ≤ r`, and
  `H^ρ_i(K) ≅ 𝔽_p` for `r < i ≤ n`, for every `ρ = τ^j` (`Smith.rankENat_smithHomology_sphere`,
  `Smith.rankENat_smithHomology_sphere_of_isEmpty`), from III.4.1 and the Smith sequences as in
  (5.3).
* `H_i(K*, K^G) ≅ H^σ_i(K)` (3.4) and the sequence of the triple `(K*, K^G, ∅)` give the
  homology of `K* = K/G`: `Smith.rankENat_quotient_homology_of_isEmpty` (`K^G = ∅`) and
  `Smith.rankENat_quotient_homology_of_sphere` (`K^G` an `r`-sphere, `0 ≤ r < n`).
-/

noncomputable section

open CategoryTheory HomologicalComplex TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u

section Exact

variable {R : Type*} [Ring R] {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}

/-- In an exact sequence `A → B → C`, `g` is injective if `A = 0`. -/
theorem injective_of_exact_of_subsingleton (h : Function.Exact f g) (hA : Subsingleton A) :
    Function.Injective g :=
  (injective_iff_map_eq_zero g).mpr fun x hx => by
    obtain ⟨a, rfl⟩ := (h x).mp hx
    rw [Subsingleton.elim a 0, map_zero]

/-- In an exact sequence `A → B → C`, `f` is onto if `C = 0`. -/
theorem surjective_of_exact_of_subsingleton (h : Function.Exact f g) (hC : Subsingleton C) :
    Function.Surjective f :=
  fun y => (h y).mp (Subsingleton.elim _ _)

/-- In an exact sequence `A → B → C`, `B = 0` if `A = 0` and `C = 0`. -/
theorem subsingleton_of_exact (h : Function.Exact f g) (hA : Subsingleton A)
    (hC : Subsingleton C) : Subsingleton B :=
  ⟨fun x y => injective_of_exact_of_subsingleton h hA (Subsingleton.elim (g x) (g y))⟩

/-- In an exact sequence `A → B → C` of vector spaces with `B → C` onto, `rk A = 1`,
`rk B = a + 1` and `rk C = a < ∞`, the map `A → B` is injective. -/
theorem injective_of_exact_of_rankENat {k : Type*} [Field k] {A B C : Type*} [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] {f : A →ₗ[k] B}
    {g : B →ₗ[k] C} (h : Function.Exact f g) (hg : Function.Surjective g) {a : ℕ∞}
    (ha : a ≠ ⊤) (hA : rankENat k A = 1) (hB : rankENat k B = a + 1) (hC : rankENat k C = a) :
    Function.Injective f := by
  have hfA : FiniteDimensional k A := finiteDimensional_of_rankENat_lt_top (by
    rw [hA]; exact ENat.one_lt_top)
  have hfB : FiniteDimensional k B := finiteDimensional_of_rankENat_lt_top (by
    rw [hB]; exact WithTop.add_lt_top.mpr ⟨Ne.lt_top ha, ENat.one_lt_top⟩)
  have hfC : FiniteDimensional k C := finiteDimensional_of_rankENat_lt_top (by
    rw [hC]; exact Ne.lt_top ha)
  rw [rankENat_eq_finrank] at hA hB hC
  rw [← hC] at hB
  have hA' : Module.finrank k A = 1 := by exact_mod_cast hA
  have hB' : Module.finrank k B = Module.finrank k C + 1 := by exact_mod_cast hB
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.mpr hg, finrank_top, h.linearMap_ker_eq, hB'] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  rw [hA'] at h2
  have h3 : Module.finrank k (LinearMap.ker f) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp h3)

end Exact

section SphereRanks

variable {p : ℕ} {κ : Type u} [LinearOrder κ] {K : AbstractSimplicialComplex κ} {n : ℕ}

/-- A homology `n`-sphere has no homology outside the degrees `0` and `n`. -/
theorem IsModHomologySphere.subsingleton [Fact p.Prime] (h : IsModHomologySphere p K n) {j : ℕ}
    (hj0 : j ≠ 0) (hjn : j ≠ n) : Subsingleton ((relChainComplex K ⊥ (ZMod p)).homology j) := by
  have hj' := h j
  rw [ite_eq_right hj0, ite_eq_right hjn] at hj'
  exact subsingleton_of_rankENat_eq_zero (k := ZMod p) hj'

/-- A homology `n`-sphere with `n ≠ 0` has rank `1` in the degrees `0` and `n`. -/
theorem IsModHomologySphere.rankENat_eq_one (h : IsModHomologySphere p K n) (hn : n ≠ 0)
    {j : ℕ} (hj : j = 0 ∨ j = n) :
    rankENat (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) = 1 := by
  rw [h j]
  rcases hj with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right (Ne.symm hn)]; rfl
  · rw [ite_eq_right hn, ite_eq_left rfl]; rfl

/-- The total rank of a homology `n`-sphere in degrees `≥ m`. -/
theorem IsModHomologySphere.tsum_Ici (h : IsModHomologySphere p K n) (m : ℕ) :
    ∑' j : Set.Ici m, rankENat (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) =
      (((if m = 0 then 1 else 0) + (if m ≤ n then 1 else 0) : ℕ) : ℕ∞) := by
  rw [tsum_congr fun j : Set.Ici m => h j,
    tsum_Ici_eq_sum_Ico (f := fun j => (((if j = 0 then 1 else 0) + (if j = n then 1 else 0) :
      ℕ) : ℕ∞)) m (n + 1) fun j hj => by simp [show j ≠ 0 by omega, show j ≠ n by omega],
    ← Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_Ico]
  congr 2
  · by_cases hm : m = 0
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hm]
    · rw [ite_eq_right (by omega), ite_eq_right hm]
  · by_cases hm : m ≤ n
    · rw [ite_eq_left ⟨hm, Nat.lt_succ_self n⟩, ite_eq_left hm]
    · rw [ite_eq_right (by omega), ite_eq_right hm]

/-- A homology sphere has finite-dimensional homology. -/
theorem IsModHomologySphere.finiteDimensional [Fact p.Prime] (h : IsModHomologySphere p K n)
    (j : ℕ) : FiniteDimensional (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) :=
  finiteDimensional_of_rankENat_lt_top (by rw [h j]; exact ENat.natCast_lt_top _)

end SphereRanks

section SmithSphere

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {G : Type*} [Group G]
  [MulAction G ι] [K.IsSimplicialAction G] {p : ℕ} [Fact p.Prime] {g : G}
  (hS : SmithHypotheses K p g) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
  (hsph : IsModHomologySphere p K n)

include hS hK hsph

/-- **`H^ρ_k(K) = 0` above the dimension of a homology sphere** (Theorem III.4.1). -/
theorem subsingleton_smithHomology_sphere_of_lt {i k : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1)
    (hk : n < k) : Subsingleton (smithHomology K ⊥ p g i k) := by
  have h := rank_smithHomology_le (L := ⊥) hS hK hi hip k
  rw [hsph.tsum_Ici, ite_eq_right (by omega), ite_eq_right (by omega)] at h
  exact subsingleton_of_rankENat_eq_zero (k := ZMod p) (nonpos_iff_eq_zero.mp h)

/-- **`H^ρ_k(K) = 0` up to the dimension of the fixed sphere** (Theorem III.4.1): if `K^G` is a
homology `r`-sphere, `r ≤ n`, and `k ≤ r`. -/
theorem subsingleton_smithHomology_sphere_of_le {r : ℕ}
    (hfix : IsModHomologySphere p (fixedComplex G K) r) (hrn : r ≤ n) {i k : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) (hk : k ≤ r) : Subsingleton (smithHomology K ⊥ p g i k) := by
  have hF := floyd_rank_inequality (L := ⊥) hS hK hi hip k
  have hsumF : ∑' j : Set.Ici k, rankENat (ZMod p) (fixedHomology K ⊥ p G j) =
      (((if k = 0 then 1 else 0) + (if k ≤ r then 1 else 0) : ℕ) : ℕ∞) := by
    rw [← hfix.tsum_Ici k]
    refine tsum_congr fun j => ?_
    rw [fixedHomology_bot]
  rw [hsumF, hsph.tsum_Ici, ite_eq_left hk, ite_eq_left (hk.trans hrn)] at hF
  refine subsingleton_of_rankENat_eq_zero (k := ZMod p) ?_
  have h1 : rankENat (ZMod p) (smithHomology K ⊥ p g i k) +
      (((if k = 0 then 1 else 0) + 1 : ℕ) : ℕ∞) ≤
        0 + (((if k = 0 then 1 else 0) + 1 : ℕ) : ℕ∞) := by
    rwa [zero_add]
  exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h1)

/-- `i_* : H^ρ_n(K) → H_n(K)` is injective. -/
theorem injective_smithInclusion_sphere_top {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) :
    Function.Injective (homologyMap (smithInclusion (K := K) (L := ⊥) (p := p) g i) n).hom := by
  have h := injective_homologyMap_smithInclusion (L := ⊥) hS (i := p - i) (by omega) (by omega)
    n (subsingleton_smithHomology_sphere_of_lt hS hK hsph (by omega) (by omega)
      (Nat.lt_succ_self n))
  rwa [Nat.sub_sub_self (by omega : i ≤ p)] at h

omit hK in
/-- `g` acts trivially on `H_j(K) ≅ 𝔽_p`. -/
theorem homologyMap_relChainComplexSmul_sphere (hn : n ≠ 0) {j : ℕ} (hj : j = 0 ∨ j = n) :
    homologyMap (relChainComplexSmul (K := K) (L := ⊥) (ZMod p) g) j = 𝟙 _ :=
  homologyMap_relChainComplexSmul_eq_id (by rw [← hS.card_eq]; exact pow_card_eq_one')
    (hsph.rankENat_eq_one hn hj)

/-- `ρ_* = 0` on `H_n(K)` for `n ≠ 0`. -/
theorem smithProjection_sphere_top_eq_zero (hn : n ≠ 0) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1)
    (x : relHomology K ⊥ p n) :
    (homologyMap (smithProjection (K := K) (L := ⊥) g i) n).hom x = 0 :=
  homologyMap_smithProjection_eq_zero_of_injective hi n
    (homologyMap_relChainComplexSmul_sphere hS hsph hn (Or.inr rfl))
    (injective_smithInclusion_sphere_top hS hK hsph hi hip) x

/-- `δ_* : H^ρ_{m+1}(K) → H^ρ̄_m(K) ⊕ H_m(K^G)` is bijective for `0 < m < n`. -/
theorem bijective_smithConnecting_sphere {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) {m : ℕ}
    (hm : m ≠ 0) (hmn : m < n) : Function.Bijective (smithConnecting (L := ⊥) hS hi hip m) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := (exact_smithProjection_smithConnecting (L := ⊥) hS hi hip m x).mp hx
    rcases Nat.lt_or_ge (m + 1) n with h | h
    · have := hsph.subsingleton (j := m + 1) (by omega) (by omega)
      rw [Subsingleton.elim z 0, map_zero]
    · obtain rfl : n = m + 1 := by omega
      exact smithProjection_sphere_top_eq_zero hS hK hsph (by omega) hi hip z
  · have := hsph.subsingleton (j := m) hm (by omega)
    exact (exact_smithConnecting_smithInclusion (L := ⊥) hS hi hip m y).mp (Subsingleton.elim _ _)

/-- `i_* : H^ρ_n(K) → H_n(K)` is bijective if `n ≠ 0` and `H_n(K^G) = 0`. -/
theorem bijective_smithInclusion_sphere_top (hn : n ≠ 0)
    (hF : Subsingleton (fixedHomology K ⊥ p G n)) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) :
    Function.Bijective (homologyMap (smithInclusion (K := K) (L := ⊥) (p := p) g i) n).hom := by
  refine ⟨injective_smithInclusion_sphere_top hS hK hsph hi hip, fun x => ?_⟩
  have hex := exact_smithInclusion_smithProjection (L := ⊥) hS (i := p - i) (by omega)
    (by omega) n
  rw [Nat.sub_sub_self (by omega : i ≤ p)] at hex
  obtain ⟨⟨a, b⟩, hab⟩ := (hex x).mp
    (smithProjection_sphere_top_eq_zero hS hK hsph hn (i := p - i) (by omega) (by omega) x)
  rw [Subsingleton.elim b 0] at hab
  exact ⟨a, by simpa [smithHomologyInclusion] using hab⟩

/-- **`H^ρ_m(K) ≅ 𝔽_p` for `m₀ ≤ m ≤ n`**, for every `ρ = τ^i`, if `0 < m₀` and `H_m(K^G) = 0`
for `m₀ ≤ m ≤ n`: `H^ρ_n ≅ H_n(K)` by `i_*`, and the connecting maps `H^ρ_{m+1} ≅ H^ρ̄_m`. -/
theorem rankENat_smithHomology_sphere_eq_one {m₀ : ℕ} (hm₀ : m₀ ≠ 0)
    (hF : ∀ m, m₀ ≤ m → m ≤ n → Subsingleton (fixedHomology K ⊥ p G m)) {m : ℕ}
    (hm : m₀ ≤ m) (hmn : m ≤ n) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) :
    rankENat (ZMod p) (smithHomology K ⊥ p g i m) = 1 := by
  induction h : n - m generalizing m i with
  | zero =>
    obtain rfl : m = n := by omega
    rw [← hsph.rankENat_eq_one (by omega) (Or.inr rfl)]
    exact rankENat_congr (LinearEquiv.ofBijective _
      (bijective_smithInclusion_sphere_top hS hK hsph (by omega) (hF _ hm le_rfl) hi hip))
  | succ k ih =>
    have h1 := ih (m := m + 1) (by omega) (by omega) (i := p - i) (by omega) (by omega)
      (by omega)
    have hb := bijective_smithConnecting_sphere hS hK hsph (i := p - i) (by omega) (by omega)
      (m := m) (by omega) (by omega)
    have := hF m hm hmn
    have h2 := rankENat_congr (LinearEquiv.ofBijective _ hb)
    rw [rankENat_prod, rankENat_eq_zero (A := fixedHomology K ⊥ p G m), add_zero, h1,
      Nat.sub_sub_self (by omega : i ≤ p)] at h2
    exact h2.symm

omit hK in
/-- **`H^ρ_0(K) ≅ 𝔽_p` if `K^G = ∅` and `n ≠ 0`**: `ρ_* : H_0(K) → H^ρ_0(K)` is bijective. -/
theorem rankENat_smithHomology_sphere_zero_of_isEmpty (hn : n ≠ 0)
    (hF : Subsingleton (fixedHomology K ⊥ p G 0)) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) :
    rankENat (ZMod p) (smithHomology K ⊥ p g i 0) = 1 := by
  rw [← hsph.rankENat_eq_one hn (Or.inl rfl)]
  refine (rankENat_congr (LinearEquiv.ofBijective _ ⟨(injective_iff_map_eq_zero _).mpr
    fun x hx => ?_, surjective_homologyMap_smithProjection_zero (L := ⊥) i⟩)).symm
  have hex := exact_smithInclusion_smithProjection (L := ⊥) hS hi hip 0
  obtain ⟨⟨a, b⟩, rfl⟩ := (hex x).mp hx
  rw [Subsingleton.elim b 0]
  simp only [smithHomologyInclusion, LinearMap.coprod_apply, map_zero, add_zero]
  exact homologyMap_smithInclusion_eq_zero_of_surjective (by omega) 0
    (homologyMap_relChainComplexSmul_sphere hS hsph hn (Or.inl rfl))
    (surjective_homologyMap_smithProjection_zero (L := ⊥) (p - i)) a

/-- **The Smith homology of a sphere with fixed sphere** `K^G` of dimension `r < n`:
`H^ρ_m(K) ≅ 𝔽_p` for `r < m ≤ n` and `H^ρ_m(K) = 0` otherwise, for every `ρ = τ^i`. -/
theorem rankENat_smithHomology_sphere {r : ℕ} (hfix : IsModHomologySphere p (fixedComplex G K) r)
    (hrn : r < n) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (m : ℕ) :
    rankENat (ZMod p) (smithHomology K ⊥ p g i m) = if r < m ∧ m ≤ n then 1 else 0 := by
  by_cases hm : r < m ∧ m ≤ n
  · rw [ite_eq_left hm]
    refine rankENat_smithHomology_sphere_eq_one hS hK hsph (m₀ := r + 1) (by omega)
      (fun k hk hkn => ?_) (m := m) (by omega) hm.2 hi hip
    rw [fixedHomology_bot]
    exact hfix.subsingleton (by omega) (by omega)
  · rw [ite_eq_right hm]
    rcases Nat.lt_or_ge n m with h | h
    · have := subsingleton_smithHomology_sphere_of_lt hS hK hsph hi hip h
      exact rankENat_eq_zero
    · have := subsingleton_smithHomology_sphere_of_le hS hK hsph hfix hrn.le hi hip (k := m)
        (by omega)
      exact rankENat_eq_zero

/-- **The Smith homology of a sphere without fixed points**, `n ≠ 0`: `H^ρ_m(K) ≅ 𝔽_p` for
`m ≤ n` and `H^ρ_m(K) = 0` otherwise, for every `ρ = τ^i`. -/
theorem rankENat_smithHomology_sphere_of_isEmpty [IsEmpty (MulAction.fixedPoints G ι)]
    (hn : n ≠ 0) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (m : ℕ) :
    rankENat (ZMod p) (smithHomology K ⊥ p g i m) = if m ≤ n then 1 else 0 := by
  have hF : ∀ k, Subsingleton (fixedHomology K ⊥ p G k) := fun k =>
    subsingleton_homology_of_isEmpty (K := fixedComplex G K) _ k
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm]
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact rankENat_smithHomology_sphere_zero_of_isEmpty hS hsph hn (hF 0) hi hip
    · exact rankENat_smithHomology_sphere_eq_one hS hK hsph (m₀ := 1) one_ne_zero
        (fun k _ _ => hF k) h hm hi hip
  · rw [ite_eq_right hm]
    have := subsingleton_smithHomology_sphere_of_lt hS hK hsph hi hip (not_le.mp hm)
    exact rankENat_eq_zero

/-- **`H^σ_0(K) ≅ 𝔽_p` for a free action on a `0`-sphere**: by `χ(K) = p χ(σ) + χ(K^G)`
(III.4.3), `2 = p χ(σ)`. -/
theorem rankENat_smithHomology_sigma_zero_of_isEmpty [IsEmpty (MulAction.fixedPoints G ι)]
    (hn : n = 0) : rankENat (ZMod p) (smithHomology K ⊥ p g (p - 1) 0) = 1 := by
  subst hn
  have hp := (Fact.out : p.Prime).two_le
  have hfd := hsph.finiteDimensional
  have hfin : ∑' j, rankENat (ZMod p) (relHomology K ⊥ p j) < ⊤ := by
    rw [tsum_eq_single 0 fun j hj => by
      have := hsph.subsingleton hj hj; exact rankENat_eq_zero]
    rw [hsph 0]; exact ENat.natCast_lt_top _
  obtain ⟨-, hχ⟩ := homologyEulerChar_eq_mul_add (L := ⊥) hS hK hfin
  have hσ1 : ∀ j, 1 ≤ j → Subsingleton ((smithChainComplex K ⊥ p g (p - 1)).homology j) :=
    fun j hj => subsingleton_smithHomology_sphere_of_lt hS hK hsph (by omega) le_rfl hj
  have hfdσ : FiniteDimensional (ZMod p) (smithHomology K ⊥ p g (p - 1) 0) := by
    refine finiteDimensional_of_rankENat_lt_top (lt_of_le_of_lt
      (rank_smithHomology_le (L := ⊥) hS hK (i := p - 1) (by omega) le_rfl 0) ?_)
    rw [hsph.tsum_Ici]; exact ENat.natCast_lt_top _
  rw [homologyEulerChar_eq_sum _ 1 fun j hj => hsph.subsingleton (by omega) (by omega),
    homologyEulerChar_eq_sum _ 1 hσ1,
    homologyEulerChar_eq_sum _ 0 fun j _ =>
      subsingleton_homology_of_isEmpty (K := fixedComplex G K) _ j] at hχ
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Finset.range_zero,
    Finset.sum_empty, add_zero] at hχ
  have h2 : Module.finrank (ZMod p) (relHomology K ⊥ p 0) = 2 := by
    have h := hsph 0
    rw [rankENat_eq_finrank] at h
    exact_mod_cast h
  rw [h2] at hχ
  have hf : Module.finrank (ZMod p) (smithHomology K ⊥ p g (p - 1) 0) = 1 := by
    have h' : p * Module.finrank (ZMod p) (smithHomology K ⊥ p g (p - 1) 0) = 2 := by
      exact_mod_cast hχ.symm
    rcases Nat.lt_or_ge (Module.finrank (ZMod p) (smithHomology K ⊥ p g (p - 1) 0)) 2 with h | h
    · interval_cases (Module.finrank (ZMod p) (smithHomology K ⊥ p g (p - 1) 0)) <;> omega
    · nlinarith
  rw [rankENat_eq_finrank, hf]
  rfl

end SmithSphere

section Quotient

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {G : Type*} [Group G]
  [MulAction G ι] [IsRegularAction K G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] {p : ℕ} [Fact p.Prime] {g : G}
  (hS : SmithHypotheses K p g) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
  (hsph : IsModHomologySphere p K n)

omit [LinearOrder ι] [IsRegularAction K G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] in
/-- Without fixed points, `K^G ∪ ∅ = ∅`. -/
theorem fixedSupSubcomplex_bot_of_isEmpty [IsEmpty (MulAction.fixedPoints G ι)] :
    fixedSupSubcomplex G K (⊥ : PreAbstractSimplicialComplex ι) = ⊥ := by
  refine SetLike.ext fun s => ⟨fun h => ?_, fun h => False.elim h⟩
  rcases (mem_fixedSupSubcomplex (G := G)).mp h with ⟨hsK, hfix⟩ | h
  · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hsK).1
    exact isEmptyElim (⟨v, fun g => hfix v hv g⟩ : MulAction.fixedPoints G ι)
  · exact h

include hS hK hsph

/-- **Exercise III.3, mod `p` part, without fixed points** (Bredon, *Introduction to Compact
Transformation Groups*, p. 167): if `G` of prime order `p` acts regularly and without fixed
points on a finite-dimensional mod `p` homology `n`-sphere `K`, then `H_i(K/G; 𝔽_p) ≅ 𝔽_p` for
`0 ≤ i ≤ n` and `H_i(K/G; 𝔽_p) = 0` for `i > n`. -/
theorem rankENat_quotient_homology_of_isEmpty [IsEmpty (MulAction.fixedPoints G ι)] (i : ℕ) :
    rankENat (ZMod p) ((relChainComplex (K.quotient G) ⊥ (ZMod p)).homology i) =
      if i ≤ n then 1 else 0 := by
  have hLK : (⊥ : PreAbstractSimplicialComplex ι) ≤ K.toPreAbstractSimplicialComplex :=
    fun _ h => h.elim
  have hp := (Fact.out : p.Prime).two_le
  have h := rankENat_congr (smithHomologySigmaIso hLK hS i).toLinearEquiv
  rw [fixedSupSubcomplex_bot_of_isEmpty, preQuotient_bot] at h
  rw [← h]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [ite_eq_left le_rfl]
      exact rankENat_smithHomology_sigma_zero_of_isEmpty hS hK hsph rfl
    · rw [ite_eq_right (by omega)]
      have := subsingleton_smithHomology_sphere_of_lt hS hK hsph (i := p - 1) (by omega) le_rfl hi
      exact rankENat_eq_zero
  · exact rankENat_smithHomology_sphere_of_isEmpty hS hK hsph (by omega) (by omega) le_rfl i

/-- **Exercise III.3, mod `p` part** (Bredon, *Introduction to Compact Transformation Groups*,
p. 167): if `G` of prime order `p` acts regularly on a finite-dimensional mod `p` homology
`n`-sphere `K` whose fixed complex `K^G` is a mod `p` homology `r`-sphere, `r < n`, then
`H_i(K/G; 𝔽_p) ≅ 𝔽_p` for `i = 0` and for `r + 2 ≤ i ≤ n`, and `H_i(K/G; 𝔽_p) = 0` otherwise. -/
theorem rankENat_quotient_homology_of_sphere {r : ℕ}
    (hfix : IsModHomologySphere p (fixedComplex G K) r) (hrn : r < n) (i : ℕ) :
    rankENat (ZMod p) ((relChainComplex (K.quotient G) ⊥ (ZMod p)).homology i) =
      if i = 0 ∨ (r + 2 ≤ i ∧ i ≤ n) then 1 else 0 := by
  have hLK : (⊥ : PreAbstractSimplicialComplex ι) ≤ K.toPreAbstractSimplicialComplex :=
    fun _ h => h.elim
  have hp := (Fact.out : p.Prime).two_le
  have hex := quotientTripleShortComplex_shortExact (K := K) (L := ⊥) (G := G) hLK (ZMod p)
  -- the ranks of `H(K*, K^G) ≅ H^σ(K)` and of `H(K^G)`
  have hσ : ∀ m, rankENat (ZMod p) ((relChainComplex (K.quotient G)
      (preQuotient G (fixedSupSubcomplex G K ⊥)) (ZMod p)).homology m) =
        if r < m ∧ m ≤ n then 1 else 0 := fun m => by
    rw [← rankENat_congr (smithHomologySigmaIso hLK hS m).toLinearEquiv]
    exact rankENat_smithHomology_sphere hS hK hsph hfix hrn (by omega) le_rfl m
  have hσ0 : ∀ m, ¬(r < m ∧ m ≤ n) → Subsingleton ((relChainComplex (K.quotient G)
      (preQuotient G (fixedSupSubcomplex G K ⊥)) (ZMod p)).homology m) := fun m hm =>
    subsingleton_of_rankENat_eq_zero (k := ZMod p) (by rw [hσ m, ite_eq_right hm])
  have hF : ∀ m, rankENat (ZMod p) ((relChainComplex (fixedComplex G K) (preFixedComplex G ⊥)
      (ZMod p)).homology m) = (((if m = 0 then 1 else 0) + (if m = r then 1 else 0) : ℕ) : ℕ∞) :=
    fun m => by rw [preFixedComplex_bot]; exact hfix m
  have hF0 : ∀ m, m ≠ 0 → m ≠ r → Subsingleton ((relChainComplex (fixedComplex G K)
      (preFixedComplex G ⊥) (ZMod p)).homology m) := fun m h0 hr =>
    subsingleton_of_rankENat_eq_zero (k := ZMod p) (by
      rw [hF m, ite_eq_right h0, ite_eq_right hr]; rfl)
  have e1 := shortExact_exact_homologyMap₂ hex
  have e2 := shortExact_exact_homologyMap₃ hex
  have e3 := shortExact_exact_homologyMap₁ hex
  -- `f_* : H_m(K^G) → H_m(K*)` factors through `H_m(K)`
  have hfac : ∀ m (x : (relChainComplex (fixedComplex G K) (preFixedComplex G ⊥)
      (ZMod p)).homology m), (homologyMap (quotientTripleShortComplex (K := K) (L := ⊥) (G := G)
        hLK (ZMod p)).f m).hom x = (homologyMap (quotientChainComplexMap (K := K) (L := ⊥)
          (G := G) (ZMod p)) m).hom ((homologyMap (fixedChainComplexMap (K := K) (L := ⊥) G
            (ZMod p)) m).hom x) := fun m x => by
    change (homologyMap (fixedChainComplexMap G (ZMod p) ≫ quotientChainComplexMap (ZMod p))
      m).hom x = _
    rw [homologyMap_comp, ModuleCat.comp_apply]
  -- `H_r(K*)`: `f_*` is onto, since `H_r(K*, K^G) = 0`
  have hfr := surjective_of_exact_of_subsingleton (e1 r) (hσ0 r (by omega))
  have hAr : rankENat (ZMod p) ((relChainComplex (K.quotient G) (preQuotient G ⊥)
      (ZMod p)).homology r) = if r = 0 then 1 else 0 := by
    by_cases hr : r = 0
    · subst hr
      rw [ite_eq_left rfl]
      refine le_antisymm ?_ ?_
      · rw [← hsph.rankENat_eq_one (by omega) (Or.inl rfl)]
        refine OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_surjective
          (homologyMap (quotientChainComplexMap (K := K) (L := ⊥) (G := G) (ZMod p)) 0).hom
          fun y => ?_)
        obtain ⟨x, rfl⟩ := hfr y
        exact ⟨_, (hfac 0 x).symm⟩
      · have : Nonempty ι := by
          by_contra hne
          rw [not_nonempty_iff] at hne
          have := subsingleton_homology_of_isEmpty (K := K) (k := ZMod p) ⊥ 0
          have h1 := hsph.rankENat_eq_one (by omega) (Or.inl rfl)
          rw [rankENat_eq_zero] at h1
          exact zero_ne_one h1
        obtain ⟨v⟩ := this
        rw [preQuotient_bot]
        exact one_le_rankENat_homology_zero (K := K.quotient G) (k := ZMod p) (orbitQuotMk G v)
    · rw [ite_eq_right hr]
      have := hsph.subsingleton (j := r) hr (by omega)
      have : Subsingleton ((relChainComplex (K.quotient G) (preQuotient G ⊥)
          (ZMod p)).homology r) := ⟨fun y y' => by
        obtain ⟨x, rfl⟩ := hfr y
        obtain ⟨x', rfl⟩ := hfr y'
        exact (hfac r x).trans ((congrArg _ (Subsingleton.elim _ _)).trans (hfac r x').symm)⟩
      exact rankENat_eq_zero
  -- `∂ : H_{r+1}(K*, K^G) → H_r(K^G)` is injective
  have hδ := injective_of_exact_of_rankENat (e3 r) hfr
    (a := if r = 0 then 1 else 0) (by split_ifs <;> simp)
    ((hσ (r + 1)).trans (ite_eq_left ⟨by omega, by omega⟩))
    ((hF r).trans (by
      by_cases hr : r = 0
      · simp only [hr, ite_true]; exact one_add_one_eq_two.symm
      · simp [hr])) hAr
  have hA : ∀ m, rankENat (ZMod p) ((relChainComplex (K.quotient G) (preQuotient G ⊥)
      (ZMod p)).homology m) = if m = 0 ∨ (r + 2 ≤ m ∧ m ≤ n) then 1 else 0 := by
    intro m
    rcases lt_trichotomy m r with hm | rfl | hm
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [ite_eq_left (Or.inl rfl)]
        have hinj := injective_of_exact_of_subsingleton (e3 0) (hσ0 1 (by omega))
        have hsurj := surjective_of_exact_of_subsingleton (e1 0) (hσ0 0 (by omega))
        refine (rankENat_congr (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)).symm.trans ?_
        refine (hF 0).trans ?_
        rw [ite_eq_left rfl, ite_eq_right (by omega)]
        rfl
      · rw [ite_eq_right (by omega)]
        have : Subsingleton ((relChainComplex (K.quotient G) (preQuotient G ⊥)
            (ZMod p)).homology m) :=
          subsingleton_of_exact (e1 m) (hF0 m (by omega) (by omega)) (hσ0 m (by omega))
        exact rankENat_eq_zero
    · rw [hAr]
      by_cases hr : m = 0
      · rw [ite_eq_left hr, ite_eq_left (Or.inl hr)]
      · rw [ite_eq_right hr, ite_eq_right (by omega)]
    · rcases Nat.lt_or_ge (r + 1) m with hm' | hm'
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        have hinj := injective_of_exact_of_subsingleton (e1 (j + 1))
          (hF0 (j + 1) (by omega) (by omega))
        have hsurj := surjective_of_exact_of_subsingleton (e2 j) (hF0 j (by omega) (by omega))
        refine (rankENat_congr (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)).trans
          ((hσ (j + 1)).trans ?_)
        by_cases hjn : j + 1 ≤ n
        · rw [ite_eq_left ⟨by omega, hjn⟩, ite_eq_left (Or.inr ⟨by omega, hjn⟩)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · obtain rfl : m = r + 1 := by omega
        rw [ite_eq_right (by omega)]
        have hg := injective_of_exact_of_subsingleton (e1 (r + 1))
          (hF0 (r + 1) (by omega) (by omega))
        have : Subsingleton ((relChainComplex (K.quotient G) (preQuotient G ⊥)
            (ZMod p)).homology (r + 1)) :=
          ⟨fun x y => hg (hδ (((e2 r _).mpr ⟨x, rfl⟩).trans ((e2 r _).mpr ⟨y, rfl⟩).symm))⟩
        exact rankENat_eq_zero
  have := hA i
  rwa [preQuotient_bot] at this

end Quotient

end TopComb.Smith
