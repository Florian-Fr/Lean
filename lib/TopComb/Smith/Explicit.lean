module

public import TopComb.Smith.Spheres
public import TopComb.Smith.Acyclic
public import TopComb.Smith.Naturality

@[expose] public section

/-!
# The explicit isomorphism `H_n(K, L) ≅ H_r(K^G, L^G)` for homology disks

Bredon, *Introduction to Compact Transformation Groups*, (5.3) (p. 130): let `G` be cyclic of
prime order `p`, acting on a finite-dimensional complex `K` with an invariant subcomplex `L`,
such that `(K, L)` is a mod `p` homology `n`-disk and `(K^G, L^G)` a mod `p` homology `r`-disk
(Theorem III.5.2). Then, for `ρ = τ^i` (`1 ≤ i ≤ p − 1`; `τ = 1 − g` and `σ = τ^{p−1}`):

* `r ≤ n` (`Smith.le_of_isModHomologyDisk_fixed`);
* if `r = n`, the inclusion `H_n(K^G, L^G) → H_n(K, L)` is bijective
  (`Smith.bijective_fixedInclusion_top`);
* `i_* : H^ρ_n(K, L) → H_n(K, L)` is injective, `ρ_* = 0` on `H_n(K, L)`, and if `r < n` then
  `i_*` is bijective (`Smith.bijective_smithInclusion_top`);
* the connecting maps of the Smith sequences give bijections
  `δ_* : H^ρ_{m+1}(K, L) → H^ρ̄_m(K, L)` for `r < m < n`
  (`Smith.bijective_fst_smithConnecting_disk`) and `δ_* : H^ρ_{r+1}(K, L) → H_r(K^G, L^G)` if
  `r < n` (`Smith.bijective_snd_smithConnecting_disk`).

The composite (5.3) `H_n(K, L) ≅ H^ρ_n ≅ H^ρ̄_{n−1} ≅ ⋯ ≅ H^η_{r+1} ≅ H_r(K^G, L^G)` is
`Smith.smithDiskEquiv`.
-/

noncomputable section

open CategoryTheory HomologicalComplex

namespace TopComb.Smith

universe u

section Ranks

/-- `∑_{j ≥ m} [j = n] = [m ≤ n]` in `ℕ∞`. -/
theorem tsum_Ici_ite_eq (m n : ℕ) :
    ∑' j : Set.Ici m, ((if (j : ℕ) = n then 1 else 0 : ℕ) : ℕ∞) = if m ≤ n then 1 else 0 := by
  rw [tsum_Ici_eq_sum_Ico (f := fun j => ((if j = n then 1 else 0 : ℕ) : ℕ∞)) m (n + 1)
    fun j hj => by simp [show j ≠ n by omega]]
  push_cast
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_Ico]
  by_cases h : m ≤ n
  · rw [ite_eq_left ⟨h, Nat.lt_succ_self n⟩, ite_eq_left h]
  · rw [ite_eq_right fun h' => h h'.1, ite_eq_right h]

variable {p : ℕ} {κ : Type u} [LinearOrder κ] {K : AbstractSimplicialComplex κ}
  {L : PreAbstractSimplicialComplex κ} {n : ℕ}

/-- A homology disk has no homology outside its dimension. -/
theorem IsModHomologyDisk.subsingleton [Fact p.Prime] (h : IsModHomologyDisk p K L n) {j : ℕ}
    (hj : j ≠ n) : Subsingleton ((relChainComplex K L (ZMod p)).homology j) := by
  have hj' := h j
  rw [ite_eq_right hj] at hj'
  exact subsingleton_of_rankENat_eq_zero (k := ZMod p) hj'

/-- A homology `n`-disk has rank `1` in degree `n`. -/
theorem IsModHomologyDisk.rankENat_self (h : IsModHomologyDisk p K L n) :
    rankENat (ZMod p) ((relChainComplex K L (ZMod p)).homology n) = 1 := by
  rw [h n, ite_eq_left rfl]; rfl

/-- The total rank of a homology `n`-disk in degrees `≥ m`. -/
theorem IsModHomologyDisk.tsum_Ici (h : IsModHomologyDisk p K L n) (m : ℕ) :
    ∑' j : Set.Ici m, rankENat (ZMod p) ((relChainComplex K L (ZMod p)).homology j) =
      if m ≤ n then 1 else 0 := by
  exact (tsum_congr fun j : Set.Ici m => h j).trans (tsum_Ici_ite_eq m n)

/-- A homology disk has finite-dimensional homology. -/
theorem IsModHomologyDisk.finiteDimensional [Fact p.Prime] (h : IsModHomologyDisk p K L n)
    (j : ℕ) : FiniteDimensional (ZMod p) ((relChainComplex K L (ZMod p)).homology j) :=
  finiteDimensional_of_rankENat_lt_top (by rw [h j]; exact ENat.natCast_lt_top _)

/-- A homology `n`-disk has `finrank 1` in degree `n`. -/
theorem IsModHomologyDisk.finrank_self [Fact p.Prime] (h : IsModHomologyDisk p K L n) :
    Module.finrank (ZMod p) ((relChainComplex K L (ZMod p)).homology n) = 1 := by
  have := h.finiteDimensional n
  have h1 := h.rankENat_self
  rw [rankENat_eq_finrank] at h1
  exact_mod_cast h1

end Ranks

/-- The first projection of a product with a subsingleton factor is bijective. -/
theorem bijective_fst_of_subsingleton {A B : Type*} [Zero B] [Subsingleton B] :
    Function.Bijective (Prod.fst : A × B → A) :=
  ⟨fun _ _ h => Prod.ext h (Subsingleton.elim _ _), fun a => ⟨(a, 0), rfl⟩⟩

/-- The second projection of a product with a subsingleton factor is bijective. -/
theorem bijective_snd_of_subsingleton {A B : Type*} [Zero A] [Subsingleton A] :
    Function.Bijective (Prod.snd : A × B → B) :=
  ⟨fun _ _ h => Prod.ext (Subsingleton.elim _ _) h, fun b => ⟨(0, b), rfl⟩⟩

section Disk

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] {p : ℕ} [Fact p.Prime] {g : G}
  (hS : SmithHypotheses K p g) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n r : ℕ}
  (hdisk : IsModHomologyDisk p K L n)
  (hfix : IsModHomologyDisk p (fixedComplex G K) (preFixedComplex G L) r)

include hS hK hdisk

/-- **`H^ρ_k(K, L) = 0` above the dimension of a homology disk** (Theorem III.4.1). -/
theorem subsingleton_smithHomology_of_lt {i k : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (hk : n < k) :
    Subsingleton (smithHomology K L p g i k) := by
  have h := rank_smithHomology_le (L := L) hS hK hi hip k
  rw [hdisk.tsum_Ici, ite_eq_right (by omega)] at h
  exact subsingleton_of_rankENat_eq_zero (k := ZMod p) (nonpos_iff_eq_zero.mp h)

include hfix in
/-- **`r ≤ n`** for the dimensions `n` of `(K, L)` and `r` of `(K^G, L^G)` (Theorem III.5.2),
from Theorem III.4.1. -/
theorem le_of_isModHomologyDisk_fixed : r ≤ n := by
  by_contra h
  have hp := (Fact.out : p.Prime).two_le
  have hF := floyd_rank_inequality (L := L) hS hK (i := 1) le_rfl (by omega) r
  rw [hfix.tsum_Ici, hdisk.tsum_Ici, ite_eq_left le_rfl, ite_eq_right h] at hF
  exact absurd (le_trans le_add_self hF) (by simp)

omit hK in
/-- `g` acts trivially on `H_n(K, L) ≅ 𝔽_p`. -/
theorem homologyMap_relChainComplexSmul_top :
    homologyMap (relChainComplexSmul (K := K) (L := L) (ZMod p) g) n = 𝟙 _ :=
  homologyMap_relChainComplexSmul_eq_id (by rw [← hS.card_eq]; exact pow_card_eq_one')
    hdisk.rankENat_self

/-- **`i_* : H^ρ_n(K, L) → H_n(K, L)` is injective**, since `H^ρ̄_{n+1}(K, L) = 0` (Bredon,
p. 130). -/
theorem injective_smithInclusion_top {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) :
    Function.Injective (homologyMap (smithInclusion (K := K) (L := L) (p := p) g i) n).hom := by
  have h := injective_homologyMap_smithInclusion (L := L) hS (i := p - i) (by omega) (by omega) n
    (subsingleton_smithHomology_of_lt hS hK hdisk (by omega) (by omega) (Nat.lt_succ_self n))
  rwa [Nat.sub_sub_self (by omega : i ≤ p)] at h

/-- **`ρ_* = 0` on `H_n(K, L)`** (Bredon, p. 130): `i_* ρ_*` is the action of `ρ`, which is `0`
since `G` acts trivially on `H_n(K, L) ≅ 𝔽_p`, and `i_*` is injective. -/
theorem smithProjection_top_eq_zero {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1)
    (x : relHomology K L p n) : (homologyMap (smithProjection (K := K) (L := L) g i) n).hom x = 0 :=
  homologyMap_smithProjection_eq_zero_of_injective hi n
    (homologyMap_relChainComplexSmul_top hS hdisk)
    (injective_smithInclusion_top hS hK hdisk hi hip) x

/-- `δ_* : H^ρ_{m+1}(K, L) → H^ρ̄_m(K, L) ⊕ H_m(K^G, L^G)` is bijective below the dimension of
the disk. -/
theorem bijective_smithConnecting_disk {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) {m : ℕ}
    (hmn : m < n) : Function.Bijective (smithConnecting (L := L) hS hi hip m) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := (exact_smithProjection_smithConnecting (L := L) hS hi hip m x).mp hx
    rcases Nat.lt_or_ge (m + 1) n with h | h
    · have := hdisk.subsingleton (j := m + 1) (by omega)
      rw [Subsingleton.elim z 0, map_zero]
    · obtain rfl : n = m + 1 := by omega
      exact smithProjection_top_eq_zero hS hK hdisk hi hip z
  · have := hdisk.subsingleton (j := m) (by omega)
    exact (exact_smithConnecting_smithInclusion (L := L) hS hi hip m y).mp (Subsingleton.elim _ _)

include hfix

/-- **The inclusion `H_n(K^G, L^G) → H_n(K, L)` is bijective if `r = n`** (Bredon, p. 130),
since `H^ρ_{n+1}(K, L) = 0`. -/
theorem bijective_fixedInclusion_top (hrn : r = n) :
    Function.Bijective
      (homologyMap (fixedChainComplexMap (K := K) (L := L) G (ZMod p)) n).hom := by
  subst hrn
  have hp := (Fact.out : p.Prime).two_le
  have hinj : Function.Injective
      (homologyMap (fixedChainComplexMap (K := K) (L := L) G (ZMod p)) r).hom := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    have h0 : smithHomologyInclusion (K := K) (L := L) (p := p) g (p - 1) r (0, y) = 0 := by
      simpa [smithHomologyInclusion] using hy
    obtain ⟨x, hx⟩ := (exact_smithConnecting_smithInclusion (L := L) hS (i := 1) le_rfl
      (by omega) r (0, y)).mp h0
    have := subsingleton_smithHomology_of_lt (L := L) hS hK hdisk (g := g) (i := 1) le_rfl
      (by omega) (Nat.lt_succ_self r)
    rw [Subsingleton.elim x 0, map_zero] at hx
    exact (congrArg Prod.snd hx).symm
  have := hfix.finiteDimensional r
  have := hdisk.finiteDimensional r
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  rw [hfix.finrank_self, hdisk.finrank_self]

/-- **`i_* : H^ρ_n(K, L) → H_n(K, L)` is bijective if `r < n`** (Bredon, p. 130). -/
theorem bijective_smithInclusion_top (hrn : r < n) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) :
    Function.Bijective (homologyMap (smithInclusion (K := K) (L := L) (p := p) g i) n).hom := by
  refine ⟨injective_smithInclusion_top hS hK hdisk hi hip, fun x => ?_⟩
  have hex := exact_smithInclusion_smithProjection (L := L) hS (i := p - i) (by omega)
    (by omega) n
  rw [Nat.sub_sub_self (by omega : i ≤ p)] at hex
  obtain ⟨⟨a, b⟩, hab⟩ :=
    (hex x).mp (smithProjection_top_eq_zero hS hK hdisk (i := p - i) (by omega) (by omega) x)
  have := hfix.subsingleton (j := n) (by omega)
  rw [Subsingleton.elim b 0] at hab
  exact ⟨a, by simpa [smithHomologyInclusion] using hab⟩

/-- **`H^ρ_r(K, L) = 0` if `r < n`**, by Theorem III.4.1: `rk H^ρ_r + rk H_r(K^G, L^G) ≤
rk H_n(K, L)`. -/
theorem subsingleton_smithHomology_fixedDegree (hrn : r < n) {i : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) : Subsingleton (smithHomology K L p g i r) := by
  have hF := floyd_rank_inequality (L := L) hS hK hi hip r
  rw [hfix.tsum_Ici, hdisk.tsum_Ici, ite_eq_left le_rfl, ite_eq_left hrn.le] at hF
  refine subsingleton_of_rankENat_eq_zero (k := ZMod p) ?_
  have h1 : rankENat (ZMod p) (smithHomology K L p g i r) + 1 ≤ 0 + 1 := by rwa [zero_add]
  exact nonpos_iff_eq_zero.mp ((ENat.add_le_add_iff_right ENat.one_ne_top).mp h1)

/-- **`δ_* : H^ρ_{m+1}(K, L) → H^ρ̄_m(K, L)` is bijective for `r < m < n`** (Bredon, p. 130). -/
theorem bijective_fst_smithConnecting_disk {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) {m : ℕ}
    (hrm : r < m) (hmn : m < n) :
    Function.Bijective (LinearMap.fst (ZMod p) _ _ ∘ₗ smithConnecting (L := L) hS hi hip m) := by
  have := hfix.subsingleton (j := m) (by omega)
  exact bijective_fst_of_subsingleton.comp (bijective_smithConnecting_disk hS hK hdisk hi hip hmn)

/-- **`δ_* : H^ρ_{r+1}(K, L) → H_r(K^G, L^G)` is bijective if `r < n`** (Bredon, p. 130). -/
theorem bijective_snd_smithConnecting_disk (hrn : r < n) {i : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) :
    Function.Bijective (LinearMap.snd (ZMod p) _ _ ∘ₗ smithConnecting (L := L) hS hi hip r) := by
  have := subsingleton_smithHomology_fixedDegree hS hK hdisk hfix hrn (i := p - i) (by omega)
    (by omega)
  exact bijective_snd_of_subsingleton.comp (bijective_smithConnecting_disk hS hK hdisk hi hip hrn)

/-- The composite `H^ρ_{r+1+m}(K, L) ≅ H^ρ̄_{r+m}(K, L) ≅ ⋯ ≅ H^η_{r+1}(K, L) ≅ H_r(K^G, L^G)`
of the connecting maps of the Smith sequences, for `r + 1 + m ≤ n`. -/
def smithDiskChainEquiv (hrn : r < n) :
    ∀ (m : ℕ) {i : ℕ} (_ : 1 ≤ i) (_ : i ≤ p - 1), r + 1 + m ≤ n →
      (smithHomology K L p g i (r + 1 + m) ≃ₗ[ZMod p] fixedHomology K L p G r)
  | 0, _, hi, hip, _ =>
    LinearEquiv.ofBijective _ (bijective_snd_smithConnecting_disk hS hK hdisk hfix hrn hi hip)
  | m + 1, i, hi, hip, hm =>
    (LinearEquiv.ofBijective _ (bijective_fst_smithConnecting_disk hS hK hdisk hfix hi hip
      (m := r + 1 + m) (by omega) (by omega))).trans
      (smithDiskChainEquiv hrn m (i := p - i) (by omega) (by omega) (by omega))

/-- **The explicit isomorphism (5.3)** `H_n(K, L; 𝔽_p) ≅ H_r(K^G, L^G; 𝔽_p)` (Bredon,
*Introduction to Compact Transformation Groups*, p. 130), for `ρ = τ^i`: if `r < n`, the inverse
of `i_* : H^ρ_n(K, L) ≅ H_n(K, L)` followed by the connecting maps
`H^ρ_n ≅ H^ρ̄_{n−1} ≅ ⋯ ≅ H^η_{r+1} ≅ H_r(K^G, L^G)`; if `r = n`, the inverse of the inclusion
`H_n(K^G, L^G) ≅ H_n(K, L)`. -/
def smithDiskEquiv {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) :
    relHomology K L p n ≃ₗ[ZMod p] fixedHomology K L p G r :=
  if hrn : r < n then
    (LinearEquiv.ofBijective _ (bijective_smithInclusion_top hS hK hdisk hfix hrn hi hip)).symm
      ≪≫ₗ (eqToIso (congrArg (smithHomology K L p g i) (by omega :
        n = r + 1 + (n - (r + 1))))).toLinearEquiv
      ≪≫ₗ smithDiskChainEquiv hS hK hdisk hfix hrn (n - (r + 1)) hi hip (by omega)
  else
    (LinearEquiv.ofBijective _ (bijective_fixedInclusion_top hS hK hdisk hfix (g := g)
      (le_antisymm (le_of_isModHomologyDisk_fixed hS hK hdisk hfix) (not_lt.mp hrn)))).symm
      ≪≫ₗ (eqToIso (congrArg (fixedHomology K L p G) (le_antisymm
        (not_lt.mp hrn) (le_of_isModHomologyDisk_fixed hS hK hdisk hfix)))).toLinearEquiv

end Disk

end TopComb.Smith
