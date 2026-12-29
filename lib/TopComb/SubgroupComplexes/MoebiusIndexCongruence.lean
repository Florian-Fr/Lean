module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TopComb.NumberTheory.DivisorSumCongruences

/-! # The theorem of Hawkes, Isaacs and Özaydin

Let `F` be a subgroup of a finite group `G` and let `d` divide the index of `F`. The sum of the
Möbius numbers `μ (H, K)` of the subgroup lattice over all conjugates `H` of `F` and all subgroups
`K ≥ H` such that `[K : H]` divides `d` is divisible by `d` (`dvd_sum_mu_conjugates`). The proof
counts the subsets of `G` with a given stabilizer under left translation by Möbius inversion.
Taking all conjugacy
classes together gives the same statement for all subgroups `H` of a given order
(`dvd_sum_mu_card_eq`).

## References

* M. van der Lee, *Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydin*, arXiv:1907.00513.
-/

@[expose] public section

namespace TopComb

namespace SubgroupComplexes

open Finset
open scoped Pointwise

variable {G : Type*} [Group G]

/-- The conjugates `g F g⁻¹` of a subgroup `F` of a finite group. -/
noncomputable def conjugates [Finite G] (F : Subgroup G) : Finset (Subgroup G) :=
  (Set.toFinite {H : Subgroup G | ∃ g : G, MulAut.conj g • F = H}).toFinset

theorem mem_conjugates [Finite G] {F H : Subgroup G} :
    H ∈ conjugates F ↔ ∃ g : G, MulAut.conj g • F = H := by
  simp [conjugates]

theorem self_mem_conjugates [Finite G] (F : Subgroup G) : F ∈ conjugates F :=
  mem_conjugates.mpr ⟨1, by simp⟩

theorem card_eq_of_mem_conjugates [Finite G] {F H : Subgroup G} (h : H ∈ conjugates F) :
    Nat.card H = Nat.card F := by
  obtain ⟨g, rfl⟩ := mem_conjugates.mp h
  exact (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) F).toEquiv).symm

theorem index_eq_of_mem_conjugates [Finite G] {F H : Subgroup G} (h : H ∈ conjugates F) :
    H.index = F.index := by
  have h1 := H.card_mul_index
  rw [card_eq_of_mem_conjugates h, ← F.card_mul_index] at h1
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1

theorem conj_smul_mem_conjugates [Finite G] {F H : Subgroup G} (h : H ∈ conjugates F) (g : G) :
    MulAut.conj g • H ∈ conjugates F := by
  obtain ⟨x, rfl⟩ := mem_conjugates.mp h
  exact mem_conjugates.mpr ⟨g * x, by rw [map_mul, mul_smul]⟩

/-- `|H| * [K : H] = |K|` for `H ≤ K`. -/
theorem card_mul_relIndex_of_le {H K : Subgroup G} (h : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  rw [← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_bot_left,
    Subgroup.relIndex_mul_relIndex _ _ _ bot_le h]

theorem conjugates_eq_of_mem [Finite G] {F H : Subgroup G} (h : H ∈ conjugates F) :
    conjugates H = conjugates F := by
  obtain ⟨x, rfl⟩ := mem_conjugates.mp h
  ext K
  simp only [mem_conjugates, smul_smul, ← map_mul]
  exact ⟨fun ⟨g, hg⟩ => ⟨g * x, hg⟩, fun ⟨g, hg⟩ => ⟨g * x⁻¹, by simpa using hg⟩⟩

/-- A sum over a set of subgroups that is closed under conjugation is divisible by `d` if the sums
over the conjugacy classes are. -/
theorem dvd_sum_of_forall_dvd_sum_conjugates [Finite G] {S : Finset (Subgroup G)}
    (hS : ∀ H ∈ S, conjugates H ⊆ S) (f : Subgroup G → ℤ) {d : ℤ}
    (h : ∀ H ∈ S, d ∣ ∑ K ∈ conjugates H, f K) : d ∣ ∑ H ∈ S, f H := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := conjugates) (t := S.image conjugates)
    fun H hH => mem_image_of_mem _ hH]
  refine dvd_sum fun C hC => ?_
  obtain ⟨H, hH, rfl⟩ := mem_image.mp hC
  convert h H hH using 2
  ext K
  rw [mem_filter]
  exact ⟨fun hK => hK.2 ▸ self_mem_conjugates K,
    fun hK => ⟨hS H hH hK, conjugates_eq_of_mem hK⟩⟩

section Moebius

variable [Fintype (Subgroup G)] [DecidableEq (Subgroup G)] [LocallyFiniteOrder (Subgroup G)]

open Classical in
/-- The weighted form of the congruence, with binomial coefficients as weights. -/
theorem dvd_sum_mu_mul_choose [Finite G] (F : Subgroup G) {d m : ℕ} (hd : d * m = F.index) :
    (d : ℤ) ∣ ∑ H ∈ conjugates F, ∑ K with H ≤ K ∧ H.relIndex K ∣ d,
      IncidenceAlgebra.mu ℤ H K *
        ((d / H.relIndex K * m - 1).choose (d / H.relIndex K - 1) : ℤ) := by
  have : Fintype G := Fintype.ofFinite G
  have hdm : 0 < d * m := hd ▸ Nat.pos_of_ne_zero F.index_ne_zero_of_finite
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right hdm
  have hm : 0 < m := Nat.pos_of_mul_pos_left hdm
  set t := Nat.card F * d with ht
  let X : Finset (Finset G) := powersetCard t univ
  let lam : Subgroup G → ℤ := fun K => #{T ∈ X | MulAction.stabilizer G T = K}
  let fix : Subgroup G → ℤ := fun K => #{T ∈ X | K ≤ MulAction.stabilizer G T}
  have hinv (H : Subgroup G) : lam H = ∑ K ∈ Ici H, IncidenceAlgebra.mu ℤ H K * fix K := by
    refine IncidenceAlgebra.moebius_inversion_top lam fix (fun K => ?_) H
    simp only [lam, fix]
    rw [card_eq_sum_card_fiberwise (f := fun T : Finset G => MulAction.stabilizer G T) (t := Ici K)
      (by intro T hT; simpa using (mem_filter.mp hT).2)]
    push_cast
    refine sum_congr rfl fun L hL => ?_
    congr 2
    ext T
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ mem_Ici.mp hL⟩, h.2⟩⟩
  have hlam : ((d * m : ℕ) : ℤ) ∣ ∑ H ∈ conjugates F, lam H := by
    have h1 : ∑ H ∈ conjugates F, lam H =
        (#{T ∈ X | MulAction.stabilizer G T ∈ conjugates F} : ℤ) := by
      rw [card_eq_sum_card_fiberwise (f := fun T : Finset G => MulAction.stabilizer G T)
        (t := conjugates F) (by intro T hT; exact (mem_filter.mp hT).2)]
      push_cast
      refine sum_congr rfl fun L hL => ?_
      simp only [lam]
      congr 2
      ext T
      simp only [mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hL⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [h1, hd]
    refine Int.natCast_dvd_natCast.mpr
      (SubsetTranslations.dvd_card_of_dvd_index_stabilizer (G := G) (fun g T hT => ?_)
        fun T hT => ?_)
    · simp only [mem_filter, X, mem_powersetCard_univ] at hT ⊢
      refine ⟨by rw [card_smul_finset, hT.1], ?_⟩
      rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      exact conj_smul_mem_conjugates hT.2 g
    · rw [index_eq_of_mem_conjugates (mem_filter.mp hT).2]
  have hmain : ∑ H ∈ conjugates F, lam H = m * ∑ H ∈ conjugates F,
      ∑ K with H ≤ K ∧ H.relIndex K ∣ d, IncidenceAlgebra.mu ℤ H K *
        ((d / H.relIndex K * m - 1).choose (d / H.relIndex K - 1) : ℤ) := by
    rw [mul_sum]
    refine sum_congr rfl fun H hH => ?_
    have hHF := card_eq_of_mem_conjugates hH
    rw [hinv, mul_sum]
    symm
    refine sum_subset_zero_on_sdiff (fun K hK => mem_Ici.mpr (mem_filter.mp hK).2.1)
      (fun K hK => ?_) fun K hK => ?_
    · obtain ⟨hK1, hK2⟩ := mem_sdiff.mp hK
      have hHK := mem_Ici.mp hK1
      have h2 : ¬ Nat.card K ∣ t := by
        intro h
        refine hK2 (mem_filter.mpr ⟨mem_univ _, hHK, ?_⟩)
        rw [← card_mul_relIndex_of_le hHK, hHF, ht] at h
        exact Nat.dvd_of_mul_dvd_mul_left Nat.card_pos h
      simp only [fix, X]
      rw [SubsetTranslations.card_filter_le_stabilizer, ite_eq_right h2]
      simp
    · obtain ⟨-, hHK, h2⟩ := mem_filter.mp hK
      have h3 := card_mul_relIndex_of_le hHK
      rw [hHF] at h3
      have h4 : Nat.card K ∣ t := by
        rw [← h3, ht]
        exact Nat.mul_dvd_mul_left _ h2
      have h5 : t / Nat.card K = d / H.relIndex K := by
        rw [← h3, ht, Nat.mul_div_mul_left _ _ Nat.card_pos]
      have hk : 0 < H.relIndex K := Nat.pos_of_dvd_of_pos h2 hd0
      have h6 : K.index = d / H.relIndex K * m := by
        have h7 := H.relIndex_mul_index hHK
        rw [index_eq_of_mem_conjugates hH, ← hd] at h7
        refine Nat.eq_of_mul_eq_mul_left hk (h7.trans ?_)
        rw [← mul_assoc, Nat.mul_div_cancel' h2]
      simp only [fix, X]
      rw [SubsetTranslations.card_filter_le_stabilizer, ite_eq_left h4, h5, h6,
        SubsetTranslations.choose_mul_eq (Nat.div_pos (Nat.le_of_dvd hd0 h2) hk) hm]
      push_cast
      ring
  rw [hmain, Nat.cast_mul, mul_comm (d : ℤ)] at hlam
  exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hm.ne') hlam

open Classical in
/-- **The theorem of Hawkes, Isaacs and Özaydin.** Let `F` be a subgroup of a finite group `G` and
let `d` divide `[G : F]`. Then `d` divides the sum of the Möbius numbers `μ (H, K)` of the
subgroup lattice of `G` over all conjugates `H` of `F` and all subgroups `K ≥ H` such that
`[K : H]` divides `d`. Theorem 5.1 of arXiv:1907.00513 (M. van der Lee), Theorem 5.1 of
T. Hawkes, I. M. Isaacs, M. Özaydin, *On the Möbius function of a finite group*. -/
theorem dvd_sum_mu_conjugates [Finite G] (F : Subgroup G) {d : ℕ} (hd : d ∣ F.index) :
    (d : ℤ) ∣ ∑ H ∈ conjugates F, ∑ K with H ≤ K ∧ H.relIndex K ∣ d,
      IncidenceAlgebra.mu ℤ H K := by
  let h : ℕ → ℤ := fun k => ∑ H ∈ conjugates F, ∑ K with H ≤ K ∧ H.relIndex K = k,
    IncidenceAlgebra.mu ℤ H K
  have hidx : F.index ≠ 0 := F.index_ne_zero_of_finite
  have hsum {e : ℕ} (he : e ∣ F.index) (w : ℕ → ℤ) : ∑ k ∈ e.divisors, h k * w k =
      ∑ H ∈ conjugates F, ∑ K with H ≤ K ∧ H.relIndex K ∣ e,
        IncidenceAlgebra.mu ℤ H K * w (H.relIndex K) := by
    have he0 : e ≠ 0 := fun h0 => hidx (Nat.eq_zero_of_zero_dvd (h0 ▸ he))
    simp only [h, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [← sum_fiberwise_of_maps_to (g := fun K => H.relIndex K) (t := e.divisors)
      fun K hK => Nat.mem_divisors.mpr ⟨(mem_filter.mp hK).2.2, he0⟩]
    refine sum_congr rfl fun k hk => ?_
    refine sum_congr ?_ fun K hK => by rw [(mem_filter.mp hK).2]
    ext K
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨⟨h.1, h.2 ▸ Nat.dvd_of_mem_divisors hk⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have h1 := (DivisorSums.forall_dvd_sum_divisors_iff F.index h).mpr (fun e he => by
    obtain ⟨m, hm⟩ := he
    refine ⟨m, Nat.pos_of_ne_zero fun h0 => hidx (by simp [hm, h0]), ?_⟩
    rw [hsum ⟨m, hm⟩ fun k => ((e / k * m - 1).choose (e / k - 1) : ℤ)]
    exact dvd_sum_mu_mul_choose F hm.symm) d hd
  have h2 := hsum hd fun _ => 1
  simp only [mul_one] at h2
  rwa [h2] at h1

open Classical in
/-- **All subgroups of a given order.** If `a * d` divides `|G|`, then `d` divides the sum of the
Möbius numbers `μ (H, K)` over all subgroups `H` of order `a` and all subgroups `K ≥ H` such that
`[K : H]` divides `d`. Formula (8) of arXiv:1907.00513 (M. van der Lee). -/
theorem dvd_sum_mu_card_eq [Finite G] {a d : ℕ} (had : a * d ∣ Nat.card G) :
    (d : ℤ) ∣ ∑ H with Nat.card (H : Subgroup G) = a, ∑ K with H ≤ K ∧ H.relIndex K ∣ d,
      IncidenceAlgebra.mu ℤ H K := by
  refine dvd_sum_of_forall_dvd_sum_conjugates (fun H hH K hK => ?_) _ fun H hH => ?_
  · simp only [mem_filter, mem_univ, true_and] at hH ⊢
    rw [card_eq_of_mem_conjugates hK, hH]
  · refine dvd_sum_mu_conjugates H ?_
    rw [← H.card_mul_index, (mem_filter.mp hH).2] at had
    refine Nat.dvd_of_mul_dvd_mul_left ?_ had
    rw [← (mem_filter.mp hH).2]
    exact Nat.card_pos

end Moebius

end SubgroupComplexes

end TopComb
