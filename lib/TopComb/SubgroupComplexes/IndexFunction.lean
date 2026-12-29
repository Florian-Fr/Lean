module

public import TopComb.SubgroupComplexes.MoebiusIndexCongruence
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import TauCeti.RepresentationTheory.Induction.Permutation

/-! # The index function in the incidence algebra of the subgroup lattice

For a finite group `G` the incidence algebra of the subgroup lattice contains the index function
`(H, K) ↦ [K : H]` (`indexFunction`) and Euler's totient function `φ = [· : ·] * μ`
(`totientFunction`). The number `γ (H, K)` of the elements `g` with `⟨H, g⟩ = K` is
`|H| * φ (H, K)` (`card_singleGenerators_eq`). With the theorem of Hawkes, Isaacs and Özaydin it
follows that a divisor `n` of `|G|` divides the number of conjugates of a subgroup `F` times the
number of `g` such that the order of `⟨F, g⟩` divides `n` (`dvd_card_conjugates_mul_card`). For
`F = 1` this is the theorem of Frobenius.

The inverse of the totient function (`totientInverse`) is related to a question of K. S. Brown on
the coset poset. The function `g ↦ φ⁻¹ (⟨g⟩, G)` is an integral linear combination of permutation
characters, and hence of irreducible characters (`totientInverse_zpowers_eq_sum`,
`totientInverse_zpowers_mem_closure`). The values of `φ⁻¹ (K, G)` and `φ⁻¹ (F, H)`, for `F ≤ K` and
all `H ≥ F` that generate `G` together with `K`, are related by a sum formula
(`totientInverse_eq_sum`).

## References

* M. van der Lee, *Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydin*, arXiv:1907.00513.
-/

@[expose] public section

namespace TopComb

namespace SubgroupComplexes

open Finset IncidenceAlgebra
open scoped Pointwise

variable {G : Type*} [Group G]

/-- The elements `g` such that `H` and `g` generate `K`. -/
def singleGenerators (H K : Subgroup G) : Set G :=
  {g | H ⊔ Subgroup.zpowers g = K}

open Classical in
/-- The index function `(H, K) ↦ [K : H]` for `H ≤ K` in the incidence algebra of the subgroup
lattice. -/
noncomputable def indexFunction (G : Type*) [Group G] : IncidenceAlgebra ℤ (Subgroup G) :=
  ⟨fun H K => if H ≤ K then (H.relIndex K : ℤ) else 0, fun _ _ h => by simp [h]⟩

theorem indexFunction_of_le {H K : Subgroup G} (h : H ≤ K) :
    indexFunction G H K = H.relIndex K := by
  simp [indexFunction, h]

theorem indexFunction_mul_of_le {H K L : Subgroup G} (h : H ≤ K) (h' : K ≤ L) :
    indexFunction G H K * indexFunction G K L = indexFunction G H L := by
  rw [indexFunction_of_le h, indexFunction_of_le h', indexFunction_of_le (h.trans h'),
    ← Nat.cast_mul, Subgroup.relIndex_mul_relIndex _ _ _ h h']

theorem indexFunction_self (H : Subgroup G) : indexFunction G H H = 1 := by
  simp [indexFunction_of_le le_rfl]

variable [DecidableEq (Subgroup G)] [LocallyFiniteOrder (Subgroup G)]

variable (G) in
/-- Euler's totient function `φ` in the incidence algebra of the subgroup lattice, the product of
the index function and the Möbius function. -/
noncomputable def totientFunction : IncidenceAlgebra ℤ (Subgroup G) :=
  indexFunction G * mu ℤ

variable (G) in
/-- The function `(H, K) ↦ [K : H] * μ (H, K)`. -/
noncomputable def indexInverse : IncidenceAlgebra ℤ (Subgroup G) :=
  ⟨fun H K => indexFunction G H K * mu ℤ H K, fun _ _ h => by
    rw [apply_eq_zero_of_not_le h, zero_mul]⟩

theorem indexInverse_apply (H K : Subgroup G) :
    indexInverse G H K = indexFunction G H K * mu ℤ H K := rfl

/-- The function `(H, K) ↦ [K : H] * μ (H, K)` is the inverse of the index function. Formula (13)
of arXiv:1907.00513 (M. van der Lee). -/
theorem indexFunction_mul_indexInverse : indexFunction G * indexInverse G = 1 := by
  ext H L hHL
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
  calc ∑ K ∈ Icc H L, indexFunction G H K * indexInverse G K L
      = indexFunction G H L * ∑ K ∈ Icc H L, mu ℤ K L := by
        rw [mul_sum]
        refine sum_congr rfl fun K hK => ?_
        rw [mem_Icc] at hK
        rw [indexInverse_apply, ← mul_assoc, indexFunction_mul_of_le hK.1 hK.2]
    _ = _ := by
        rw [sum_Icc_mu_left]
        split_ifs with h
        · rw [h, indexFunction_self, mul_one]
        · rw [mul_zero]

theorem indexInverse_mul_indexFunction : indexInverse G * indexFunction G = 1 := by
  ext H L hHL
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
  calc ∑ K ∈ Icc H L, indexInverse G H K * indexFunction G K L
      = indexFunction G H L * ∑ K ∈ Icc H L, mu ℤ H K := by
        rw [mul_sum]
        refine sum_congr rfl fun K hK => ?_
        rw [mem_Icc] at hK
        rw [indexInverse_apply, mul_right_comm, indexFunction_mul_of_le hK.1 hK.2]
    _ = _ := by
        rw [sum_Icc_mu_right]
        split_ifs with h
        · rw [h, indexFunction_self, mul_one]
        · rw [mul_zero]

variable (G) in
open Classical in
/-- The inverse of the totient function, `φ⁻¹ (H, L) = ∑_{H ≤ K ≤ L} [L : K] * μ (K, L)`. -/
noncomputable def totientInverse : IncidenceAlgebra ℤ (Subgroup G) :=
  zeta ℤ * indexInverse G

/-- Formula (14) of arXiv:1907.00513 (M. van der Lee). -/
theorem totientInverse_apply (H L : Subgroup G) :
    totientInverse G H L = ∑ K ∈ Icc H L, (K.relIndex L : ℤ) * mu ℤ K L := by
  classical
  rw [totientInverse, IncidenceAlgebra.mul_apply]
  refine sum_congr rfl fun K hK => ?_
  rw [mem_Icc] at hK
  rw [zeta_of_le hK.1, one_mul, indexInverse_apply, indexFunction_of_le hK.2]

theorem totientFunction_mul_totientInverse : totientFunction G * totientInverse G = 1 := by
  classical
  rw [totientFunction, totientInverse, mul_assoc, ← mul_assoc (mu ℤ), mu_mul_zeta, one_mul,
    indexFunction_mul_indexInverse]

theorem totientInverse_mul_totientFunction : totientInverse G * totientFunction G = 1 := by
  classical
  rw [totientFunction, totientInverse, mul_assoc, ← mul_assoc (indexInverse G),
    indexInverse_mul_indexFunction, one_mul, zeta_mul_mu]

section Generators

variable [Finite G]

/-- Every element of `L ≥ H` generates together with `H` exactly one subgroup between `H` and
`L`. -/
theorem sum_card_singleGenerators {H L : Subgroup G} (h : H ≤ L) :
    ∑ K ∈ Icc H L, Nat.card (singleGenerators H K) = Nat.card L := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have h1 : Nat.card L = #{g : G | g ∈ L} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (by simp)
  rw [h1, card_eq_sum_card_fiberwise (f := fun g : G => H ⊔ Subgroup.zpowers g) (t := Icc H L)]
  · refine sum_congr rfl fun K hK => ?_
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_of_subtype _ fun g => ?_
    simp only [mem_filter, mem_univ, true_and, singleGenerators, Set.mem_ofPred_eq]
    refine ⟨fun h => h.2, fun hg => ⟨?_, hg⟩⟩
    exact (mem_Icc.mp hK).2 (hg ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
    exact mem_coe.mpr (mem_Icc.mpr ⟨le_sup_left, sup_le h (Subgroup.zpowers_le.mpr hg)⟩)

/-- The number of `g` such that `H` and `g` generate `K` is `|H| * φ (H, K)`. Formula (12) of
arXiv:1907.00513 (M. van der Lee). -/
theorem card_singleGenerators_eq (H K : Subgroup G) :
    (Nat.card (singleGenerators H K) : ℤ) = Nat.card H * totientFunction G H K := by
  classical
  let γ : IncidenceAlgebra ℤ (Subgroup G) := ⟨fun H K => (Nat.card (singleGenerators H K) : ℤ), by
    intro H K h
    have : singleGenerators H K = ∅ := by
      ext g
      simp only [singleGenerators, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hg => h (hg ▸ le_sup_left)
    simp [this]⟩
  have h1 {L : Subgroup G} (h : H ≤ L) :
      (γ * zeta ℤ : IncidenceAlgebra ℤ (Subgroup G)) H L = Nat.card H * indexFunction G H L := by
    rw [IncidenceAlgebra.mul_apply, indexFunction_of_le h, ← Nat.cast_mul,
      card_mul_relIndex_of_le h, ← sum_card_singleGenerators h]
    push_cast
    refine sum_congr rfl fun K hK => ?_
    rw [zeta_of_le (mem_Icc.mp hK).2, mul_one]
    rfl
  change γ H K = _
  calc γ H K = (γ * zeta ℤ * mu ℤ : IncidenceAlgebra ℤ (Subgroup G)) H K := by
        rw [mul_assoc, zeta_mul_mu, mul_one]
    _ = _ := by
      rw [IncidenceAlgebra.mul_apply, totientFunction, IncidenceAlgebra.mul_apply, mul_sum]
      refine sum_congr rfl fun L hL => ?_
      rw [h1 (mem_Icc.mp hL).1, mul_assoc]

variable [Fintype (Subgroup G)]

open Classical in
/-- **Generators over the conjugates of a subgroup.** If `n` divides `|G|`, then `n` divides the
sum of the numbers of the elements `g` with `⟨H, g⟩ = K`, over all conjugates `H` of `F` and all
subgroups `K ≥ H` such that `|K|` divides `n`. Theorem 6.1 of arXiv:1907.00513
(M. van der Lee). -/
theorem dvd_sum_card_singleGenerators (F : Subgroup G) {n : ℕ} (hn : n ∣ Nat.card G) :
    n ∣ ∑ H ∈ conjugates F, ∑ K with H ≤ K ∧ Nat.card K ∣ n,
      Nat.card (singleGenerators H K) := by
  have hn0 : 0 < n := Nat.pos_of_dvd_of_pos hn Nat.card_pos
  have key : ((∑ H ∈ conjugates F, ∑ K with H ≤ K ∧ Nat.card K ∣ n,
      Nat.card (singleGenerators H K) : ℕ) : ℤ) =
      ∑ L with Nat.card (L : Subgroup G) ∣ n, (#{H ∈ conjugates F | H ≤ L} * Nat.card L : ℤ) *
        ∑ K with L ≤ K ∧ L.relIndex K ∣ n / Nat.card L, mu ℤ L K := by
    push_cast
    have h1 (L : Subgroup G) (hL : L ∈ ({L | Nat.card L ∣ n} : Finset (Subgroup G))) :
        ∑ K with L ≤ K ∧ L.relIndex K ∣ n / Nat.card L, mu ℤ L K =
          ∑ K with Nat.card (K : Subgroup G) ∣ n, mu ℤ L K := by
      have hL' := (mem_filter.mp hL).2
      refine sum_subset (fun K hK => ?_) fun K hK hK' => ?_
      · obtain ⟨-, h2, h3⟩ := mem_filter.mp hK
        rw [mem_filter, ← card_mul_relIndex_of_le h2, ← Nat.mul_div_cancel' hL']
        exact ⟨mem_univ _, Nat.mul_dvd_mul_left _ h3⟩
      · refine apply_eq_zero_of_not_le (fun h2 => hK' (mem_filter.mpr ⟨mem_univ _, h2, ?_⟩)) _
        have h3 := (mem_filter.mp hK).2
        rw [← card_mul_relIndex_of_le h2, ← Nat.mul_div_cancel' hL'] at h3
        exact Nat.dvd_of_mul_dvd_mul_left Nat.card_pos h3
    have h2 (H : Subgroup G) : ∑ K with H ≤ K ∧ Nat.card K ∣ n,
        (Nat.card (singleGenerators H K) : ℤ) = ∑ L with Nat.card (L : Subgroup G) ∣ n,
          if H ≤ L then (Nat.card L : ℤ) * ∑ K with Nat.card (K : Subgroup G) ∣ n, mu ℤ L K
          else 0 := by
      have h3 (K : Subgroup G) (hK : K ∈ ({K | H ≤ K ∧ Nat.card K ∣ n} : Finset (Subgroup G))) :
          (Nat.card (singleGenerators H K) : ℤ) = ∑ L with Nat.card (L : Subgroup G) ∣ n,
            if H ≤ L then (Nat.card L : ℤ) * mu ℤ L K else 0 := by
        rw [card_singleGenerators_eq, totientFunction, IncidenceAlgebra.mul_apply, mul_sum,
          ← sum_filter]
        obtain ⟨-, hK1, hK2⟩ := mem_filter.mp hK
        refine (sum_subset (fun L hL => ?_) fun L hL hL' => ?_).trans
          (sum_congr rfl fun L hL => ?_)
        · rw [mem_Icc] at hL
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            (Subgroup.card_dvd_of_le hL.2).trans hK2⟩, hL.1⟩
        · rw [apply_eq_zero_of_not_le (fun h => hL' (mem_Icc.mpr ⟨(mem_filter.mp hL).2, h⟩)),
            mul_zero, mul_zero]
        · rw [← mul_assoc, indexFunction_of_le (mem_filter.mp hL).2, ← Nat.cast_mul,
            card_mul_relIndex_of_le (mem_filter.mp hL).2]
      rw [sum_congr rfl h3, sum_comm]
      refine sum_congr rfl fun L _ => ?_
      split_ifs with h
      · rw [mul_sum]
        refine sum_subset (fun K hK => ?_) fun K hK hK' => ?_
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hK).2.2⟩
        · rw [apply_eq_zero_of_not_le (fun h' => hK' (mem_filter.mpr
            ⟨mem_univ _, h.trans h', (mem_filter.mp hK).2⟩)), mul_zero]
      · simp
    rw [sum_congr rfl fun H _ => h2 H, sum_comm]
    refine sum_congr rfl fun L hL => ?_
    rw [h1 L hL, ← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
  refine Int.natCast_dvd_natCast.mp ?_
  rw [key]
  refine dvd_sum_of_forall_dvd_sum_conjugates (fun H hH K hK => ?_) _ fun L hL => ?_
  · simp only [mem_filter, mem_univ, true_and] at hH ⊢
    rwa [card_eq_of_mem_conjugates hK]
  · have hL' := (mem_filter.mp hL).2
    have hcard {L' : Subgroup G} (h : L' ∈ conjugates L) :
        #{H ∈ conjugates F | H ≤ L'} = #{H ∈ conjugates F | H ≤ L} := by
      obtain ⟨g, rfl⟩ := mem_conjugates.mp h
      symm
      refine card_bij (fun H _ => MulAut.conj g • H) (fun H hH => ?_) (fun H _ K _ h => ?_)
        fun H hH => ?_
      · rw [mem_filter] at hH ⊢
        exact ⟨conj_smul_mem_conjugates hH.1 g, Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr
          hH.2⟩
      · exact smul_left_cancel _ h
      · rw [mem_filter] at hH
        refine ⟨(MulAut.conj g)⁻¹ • H, mem_filter.mpr ⟨?_, ?_⟩, smul_inv_smul _ _⟩
        · rw [← map_inv]
          exact conj_smul_mem_conjugates hH.1 g⁻¹
        · exact Subgroup.subset_pointwise_smul_iff.mp hH.2
    rw [sum_congr rfl fun K hK => by rw [hcard hK, card_eq_of_mem_conjugates hK], ← mul_sum]
    have h3 : n / Nat.card L ∣ L.index := by
      rw [← L.card_mul_index, ← Nat.mul_div_cancel' hL'] at hn
      exact Nat.dvd_of_mul_dvd_mul_left Nat.card_pos hn
    have h4 := mul_dvd_mul_left ((#{H ∈ conjugates F | H ≤ L} : ℤ) * Nat.card L)
      (dvd_sum_mu_conjugates L h3)
    refine Dvd.dvd.trans ⟨#{H ∈ conjugates F | H ≤ L}, ?_⟩ h4
    rw [mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hL', mul_comm]

/-- **The number of elements that generate a subgroup of order dividing `n` over `F`.** If `n`
divides `|G|`, then `n` divides the number of conjugates of `F` times the number of the elements
`g` such that the order of `⟨F, g⟩` divides `n`. The theorem of Frobenius is the case `F = 1`.
Second part of Theorem 6.1 of arXiv:1907.00513 (M. van der Lee). -/
theorem dvd_card_conjugates_mul_card (F : Subgroup G) {n : ℕ} (hn : n ∣ Nat.card G) :
    n ∣ #(conjugates F) * Nat.card {g : G // Nat.card ↥(F ⊔ Subgroup.zpowers g) ∣ n} := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have h1 (H : Subgroup G) : ∑ K with H ≤ K ∧ Nat.card K ∣ n, Nat.card (singleGenerators H K) =
      Nat.card {g : G // Nat.card ↥(H ⊔ Subgroup.zpowers g) ∣ n} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
      ({g : G | Nat.card ↥(H ⊔ Subgroup.zpowers g) ∣ n} : Finset G) (by simp),
      card_eq_sum_card_fiberwise (f := fun g : G => H ⊔ Subgroup.zpowers g)
        (t := {K | H ≤ K ∧ Nat.card K ∣ n})]
    · refine sum_congr rfl fun K hK => ?_
      rw [Nat.card_eq_fintype_card]
      refine Fintype.card_of_subtype _ fun g => ?_
      simp only [mem_filter, mem_univ, true_and, singleGenerators, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun hg => ⟨hg ▸ (mem_filter.mp hK).2.2, hg⟩⟩
    · intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      exact ⟨le_sup_left, hg⟩
  have h2 {H : Subgroup G} (hH : H ∈ conjugates F) :
      Nat.card {g : G // Nat.card ↥(H ⊔ Subgroup.zpowers g) ∣ n} =
        Nat.card {g : G // Nat.card ↥(F ⊔ Subgroup.zpowers g) ∣ n} := by
    obtain ⟨x, rfl⟩ := mem_conjugates.mp hH
    refine (Nat.card_congr ((MulAut.conj x).toEquiv.subtypeEquiv fun g => ?_)).symm
    have h3 : MulAut.conj x • F ⊔ Subgroup.zpowers (MulAut.conj x g) =
        MulAut.conj x • (F ⊔ Subgroup.zpowers g) := by
      rw [Subgroup.smul_sup]
      congr 1
      exact (MonoidHom.map_zpowers (MulAut.conj x).toMonoidHom g).symm
    change _ ↔ Nat.card ↥(MulAut.conj x • F ⊔ Subgroup.zpowers (MulAut.conj x g)) ∣ n
    rw [h3, card_eq_of_mem_conjugates (mem_conjugates.mpr ⟨x, rfl⟩)]
  have h4 := dvd_sum_card_singleGenerators F hn
  rwa [sum_congr rfl fun H hH => (h1 H).trans (h2 hH), sum_const, smul_eq_mul] at h4

end Generators

section Inverse

/-- Möbius numbers are invariant under automorphisms of the order. -/
theorem mu_apply_orderIso (e : Subgroup G ≃o Subgroup G) (H K : Subgroup G) :
    mu ℤ (e H) (e K) = mu ℤ H K := by
  classical
  let ν : IncidenceAlgebra ℤ (Subgroup G) := ⟨fun H K => mu ℤ (e H) (e K), fun H K h =>
    apply_eq_zero_of_not_le (fun h' => h (e.le_iff_le.mp h')) _⟩
  have h : ν * zeta ℤ = 1 := by
    ext H K hHK
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply,
      sum_congr rfl (g := fun x => mu ℤ (e H) (e x))
        fun x hx => by rw [zeta_of_le (mem_Icc.mp hx).2, mul_one]; rfl]
    have h1 : ∑ x ∈ Icc H K, mu ℤ (e H) (e x) = ∑ y ∈ Icc (e H) (e K), mu ℤ (e H) y := by
      refine sum_bij (fun x _ => e x) (fun x hx => ?_) (fun x _ y _ h => e.injective h)
        (fun y hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩) fun _ _ => rfl
      · simpa using hx
      · rw [mem_Icc] at hy ⊢
        exact ⟨(e.le_symm_apply).mpr hy.1, (e.symm_apply_le).mpr hy.2⟩
    rw [h1, sum_Icc_mu_right]
    simp
  have h2 : ν = mu ℤ := by
    calc ν = ν * (zeta ℤ * mu ℤ) := by rw [zeta_mul_mu, mul_one]
      _ = mu ℤ := by rw [← mul_assoc, h, one_mul]
  exact congrFun (congrFun (congrArg DFunLike.coe h2) H) K

variable [Finite G]

variable [Fintype (Subgroup G)]

/-- **The inverse totient function as a combination of permutation characters.** The value
`φ⁻¹ (⟨g⟩, G)` is the sum over all subgroups `H` of `μ (H, G)` times the number of the fixed points
of `g` in `G ⧸ H`. This gives the coefficients in Proposition 6.2 of arXiv:1907.00513
(M. van der Lee). -/
theorem totientInverse_zpowers_eq_sum (g : G) :
    totientInverse G (Subgroup.zpowers g) ⊤ =
      ∑ H : Subgroup G, mu ℤ H ⊤ * Nat.card {x : G ⧸ H // g • x = x} := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let f : G → Subgroup G → ℤ := fun g H => if g ∈ H then (H.index : ℤ) * mu ℤ H ⊤ else 0
  have h1 : totientInverse G (Subgroup.zpowers g) ⊤ = ∑ H, f g H := by
    rw [totientInverse_apply, ← sum_filter]
    refine sum_congr ?_ fun H _ => by rw [Subgroup.relIndex_top_right]
    ext H
    simp
  have h2 (x : G) : ∑ H, f (x⁻¹ * g * x) H = ∑ H, f g H := by
    refine Fintype.sum_equiv (MulAction.toPerm (MulAut.conj x)) _ _ fun H => ?_
    have h3 : x⁻¹ * g * x ∈ H ↔ g ∈ MulAut.conj x • H := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
      simp
    have h4 : mu ℤ (MulAut.conj x • H) ⊤ = mu ℤ H ⊤ := by
      let e : Subgroup G ≃o Subgroup G :=
        ⟨MulAction.toPerm (MulAut.conj x), Subgroup.pointwise_smul_le_pointwise_smul_iff⟩
      have h5 := mu_apply_orderIso e H ⊤
      rwa [map_top] at h5
    simp only [f, h3, MulAction.toPerm_apply, h4,
      index_eq_of_mem_conjugates (mem_conjugates.mpr ⟨x, rfl⟩)]
  have h6 (H : Subgroup G) : ∑ x : G, f (x⁻¹ * g * x) H =
      Nat.card G * (mu ℤ H ⊤ * Nat.card {x : G ⧸ H // g • x = x}) := by
    have h7 : #{x : G | x⁻¹ * g * x ∈ H} = Nat.card H * Nat.card {x : G ⧸ H // g • x = x} := by
      have h8 := QuotientGroup.card_preimage_mk H {x : G ⧸ H | g • x = x}
      rw [← Fintype.card_of_subtype (p := fun x => x ∈ QuotientGroup.mk ⁻¹' {x : G ⧸ H | g • x = x})
        _ (fun x => ?_), ← Nat.card_eq_fintype_card]
      · exact h8
      · simp only [mem_filter, mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq]
        change x⁻¹ * g * x ∈ H ↔ ((g * x : G) : G ⧸ H) = (x : G ⧸ H)
        rw [QuotientGroup.eq, ← H.inv_mem_iff]
        simp [mul_assoc]
    simp only [f]
    rw [← sum_filter, sum_const, nsmul_eq_mul, h7, ← H.card_mul_index]
    push_cast
    ring
  have h9 : (Nat.card G : ℤ) * ∑ H, f g H =
      Nat.card G * ∑ H : Subgroup G, mu ℤ H ⊤ * Nat.card {x : G ⧸ H // g • x = x} := by
    rw [mul_sum (s := univ) (f := fun H : Subgroup G => mu ℤ H ⊤ * _), ← sum_congr rfl
      fun H _ => h6 H, sum_comm, sum_congr rfl fun x _ => h2 x, sum_const, nsmul_eq_mul,
      Nat.card_eq_fintype_card, card_univ]
  rw [h1]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') h9

/-- **The inverse totient function is a virtual character.** The function `g ↦ φ⁻¹ (⟨g⟩, G)` is an
integral linear combination of irreducible characters of `G`. Proposition 6.2 of arXiv:1907.00513
(M. van der Lee). -/
theorem totientInverse_zpowers_mem_closure :
    (fun g : G => (totientInverse G (Subgroup.zpowers g) ⊤ : ℂ)) ∈
      AddSubgroup.closure (TauCeti.irreducibleCharacters ℂ G) := by
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← TauCeti.virtualCharacters_eq_closure_irreducibleCharacters]
  have h1 : (fun g : G => (totientInverse G (Subgroup.zpowers g) ⊤ : ℂ)) =
      ∑ H : Subgroup G, mu ℤ H ⊤ • fun g : G => (Nat.card {x : G ⧸ H // g • x = x} : ℂ) := by
    ext g
    rw [totientInverse_zpowers_eq_sum]
    simp
  rw [h1]
  refine AddSubgroup.sum_mem _ fun H _ => AddSubgroup.zsmul_mem _ ?_ _
  let X := Shrink.{0} (G ⧸ H)
  have : Finite X := Finite.of_surjective _ (equivShrink.{0} (G ⧸ H)).surjective
  have : Module.Finite ℂ (MonoidAlgebra ℂ X) := Module.Finite.of_basis (MonoidAlgebra.basis _ _)
  have h2 : (fun g : G => (Nat.card {x : G ⧸ H // g • x = x} : ℂ)) =
      (FDRep.of (Representation.ofMulAction ℂ G X)).character := by
    ext g
    change _ = (Representation.ofMulAction ℂ G X).character g
    rw [TauCeti.char_ofMulAction]
    refine congrArg _ (Nat.card_congr ((equivShrink.{0} (G ⧸ H)).subtypeEquiv fun x => ?_))
    rw [← equivShrink_smul, Equiv.apply_eq_iff_eq]
  rw [h2]
  exact TauCeti.character_mem_virtualCharacters _

omit [Finite G] [Fintype (Subgroup G)] in
/-- **The sum formula for the inverse totient function.** For `F ≤ K` the value `φ⁻¹ (K, L)` is
the sum of `φ⁻¹ (F, H) * [L : H]` over the subgroups `H` between `F` and `L` that generate `L`
together with `K`. -/
theorem totientInverse_eq_sum_Icc {F K L : Subgroup G} (hFK : F ≤ K) :
    totientInverse G K L =
      ∑ H ∈ Icc F L with H ⊔ K = L, totientInverse G F H * (H.relIndex L : ℤ) := by
  classical
  let a : IncidenceAlgebra ℤ (Subgroup G) := ⟨fun K' L => if K' = K then
    ∑ H ∈ Icc F L with H ⊔ K = L, totientInverse G F H * (H.relIndex L : ℤ) else 0, by
      intro K' L h
      split_ifs with h1
      · rw [filter_eq_empty_iff.mpr, sum_empty]
        intro H _ h2
        exact h (h1 ▸ h2 ▸ le_sup_right)
      · rfl⟩
  have ha (M : Subgroup G) : a K M =
      ∑ H ∈ Icc F M with H ⊔ K = M, totientInverse G F H * (H.relIndex M : ℤ) :=
    ite_eq_left rfl
  have h1 {M : Subgroup G} (hM : K ≤ M) :
      (a * indexFunction G : IncidenceAlgebra ℤ (Subgroup G)) K M = 1 := by
    have h2 : (totientInverse G * indexFunction G) F M = 1 := by
      rw [totientInverse, mul_assoc, indexInverse_mul_indexFunction, mul_one,
        zeta_of_le (hFK.trans hM)]
    rw [← h2, IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply,
      ← sum_fiberwise_of_maps_to (g := fun H => H ⊔ K) (s := Icc F M) (t := Icc K M)
        fun H hH => mem_Icc.mpr ⟨le_sup_right, sup_le (mem_Icc.mp hH).2 hM⟩]
    refine sum_congr rfl fun L hL => ?_
    rw [mem_Icc] at hL
    rw [ha, sum_mul]
    refine sum_congr ?_ fun H hH => ?_
    · ext H
      simp only [mem_filter, mem_Icc]
      exact ⟨fun h => ⟨⟨h.1.1, h.1.2.trans hL.2⟩, h.2⟩,
        fun h => ⟨⟨h.1.1, h.2 ▸ le_sup_left⟩, h.2⟩⟩
    · have hHL : H ≤ L := (mem_filter.mp hH).2 ▸ le_sup_left
      rw [mul_assoc, ← indexFunction_of_le hHL, indexFunction_mul_of_le hHL hL.2]
  rw [← ha]
  calc totientInverse G K L = ∑ M ∈ Icc K L, indexInverse G M L := by
        rw [totientInverse, IncidenceAlgebra.mul_apply]
        exact sum_congr rfl fun M hM => by rw [zeta_of_le (mem_Icc.mp hM).1, one_mul]
    _ = (a * indexFunction G * indexInverse G : IncidenceAlgebra ℤ (Subgroup G)) K L := by
        rw [IncidenceAlgebra.mul_apply]
        exact sum_congr rfl fun M hM => by rw [h1 (mem_Icc.mp hM).1, one_mul]
    _ = a K L := by rw [mul_assoc, indexFunction_mul_indexInverse, mul_one]

omit [Finite G] in
open Classical in
/-- **The sum formula for the inverse totient function at `G`.** For `F ≤ K` the value
`φ⁻¹ (K, G)` is the sum of `φ⁻¹ (F, H) * [G : H]` over the subgroups `H ≥ F` that generate `G`
together with `K`. Proposition 6.3 of arXiv:1907.00513 (M. van der Lee). -/
theorem totientInverse_eq_sum {F K : Subgroup G} (hFK : F ≤ K) :
    totientInverse G K ⊤ =
      ∑ H with F ≤ H ∧ H ⊔ K = ⊤, totientInverse G F H * (H.index : ℤ) := by
  rw [totientInverse_eq_sum_Icc hFK]
  refine sum_congr ?_ fun H _ => by rw [Subgroup.relIndex_top_right]
  ext H
  simp

end Inverse

end SubgroupComplexes

end TopComb
