module

public import TopComb.GroupTheory.DimensionTest

/-!
# Detection on a cyclic p-group

All faithful irreducibles of a cyclic p-group have the same dimension table
when their degrees coincide. Their coefficient is detected by the difference
between the trivial subgroup and the unique subgroup of order p.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Subgroup CategoryTheory

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

theorem table_faithful_cyclic [IsCyclic G] (V : FDRep k G) [Simple V]
    (hf : Function.Injective V.ρ) (H : Subgroup G) (hn : H ≠ ⊥) : table V H = 0 := by
  have : H.Normal := H.normal_of_isMulCommutative
  exact table_zero_normal V H (by rwa [V.ρ.ker_eq_bot hf, le_bot_iff])

variable {p d : ℕ} [hp : Fact p.Prime]

theorem hasTest_of_cyclic [IsCyclic G] [Nontrivial G] (hG : IsPGroup p G)
    (hdeg : ∀ (U : FDRep k G) [Simple U], Function.Injective U.ρ → Module.finrank k U = d)
    (V : FDRep k G) [Simple V] (hf : Function.Injective V.ρ) : HasTest p d V := by
  have hd : p ∣ Nat.card G := hG.card_eq_or_dvd.resolve_left fun h =>
    (not_subsingleton G) (Nat.card_eq_one_iff_unique.mp h).1
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) p (by rwa [← Nat.card_eq_fintype_card])
  let K := zpowers x
  have hk : Nat.card K = p := (Nat.card_zpowers x).trans hx
  have hne : K ≠ ⊥ := fun h => hp.out.ne_one (hk.symm.trans (card_eq_one.mpr h))
  refine ⟨⊥, K, (V.ρ.ker_eq_bot hf).le, bot_le, (relIndex_bot_left K).trans hk, ?_, ?_, ?_⟩
  · intro z _ hz
    rw [← zpowers_le, IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, hk]
    exact orderOf_dvd_of_pow_eq_one hz
  · rw [table_faithful_cyclic V hf K hne, table, dim_bot, hdeg V hf, sub_zero]
  · intro U _ hn
    have hu : Function.Injective U.ρ := by
      apply (U.ρ.ker_eq_bot_iff).mp
      by_contra hh
      have hle : K ≤ U.ρ.ker := IsCyclic.subgroup_le_iff_card_dvd.mpr
        (hk.symm ▸ (hG.to_subgroup U.ρ.ker).card_eq_or_dvd.resolve_left
          (fun h => hh (card_eq_one.mp h)))
      exact hn ((dim_bot U).trans (table_of_le_ker U hle).symm)
    funext H
    by_cases hb : H = ⊥
    · rw [hb, table, table, dim_bot, dim_bot, hdeg U hu, hdeg V hf]
    exact (table_faithful_cyclic U hu H hb).trans (table_faithful_cyclic V hf H hb).symm

end TopComb.BorelSmith
