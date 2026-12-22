module

public import TopComb.GroupTheory.EffectiveTest
public import TopComb.GroupTheory.CyclicTwoTest
public import TopComb.GroupTheory.NormalPlaneDegree

/-!
# The detecting pairs with drops larger than one at the prime two

Cyclic groups of order divisible by four give the evenness relation.
In the quaternion and semidihedral cases the central involution lies in
a quaternion subgroup. Its fixed-point difference is divisible by four,
the real dimension of each faithful irreducible and twice its complex degree.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Subgroup CategoryTheory TopComb.NormalPlane
open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

theorem testWith_two_cyclic [IsCyclic G] [Nontrivial G] (hG : IsPGroup 2 G)
    (V : FDRep ℝ G) [Simple V] (hf : Function.Injective V.ρ) :
    TestWith 2 V (DividesDrop 1) := by
  rcases cyclic_two_real_test hG V hf with h | ⟨⟨H, K, hk, hle, hi, hz, hd, hs⟩, hdiv⟩
  · exact testWith_of_one h
  have hb : H = ⊥ := by
    by_contra hn
    have h0 := table_faithful_cyclic V hf H hn
    have h1 := table_nonneg V K
    omega
  subst H
  rw [relIndex_bot_left] at hi
  refine ⟨2, ⊥, K, by decide, ?_, hk, hle, (relIndex_bot_left K).trans hi, hz, hd, hs⟩
  intro f h _
  simpa using hdiv f h K hi

omit [Fintype G] in
theorem quaternion_difference {n : ℕ} {Q L : Subgroup G}
    (e : QuaternionGroup (2 ^ (n + 1)) ≃* Q) (hl : L ≤ Q) (hc : Nat.card L = 2)
    {f : Subgroup G → ℤ} (hf : IsBorelSmith f) : 4 ∣ f ⊥ - f L := by
  let π := QuotientGroup.mk' (⊥ : Subgroup Q)
  have hi : Function.Injective π := π.ker_eq_bot_iff.mp (QuotientGroup.ker_mk' _)
  let u := MulEquiv.ofBijective π ⟨hi, QuotientGroup.mk'_surjective _⟩
  let D := (L.subgroupOf Q).map π
  have hD : Nat.card D = 2 := (card_map_of_injective hi).trans
    ((Nat.card_congr (subgroupOfEquivOfLe hl).toEquiv).trans hc)
  have h := hf.quaternion Q ⊥ n ⟨(e.trans u).symm⟩ D hD
  have he : D.comap (QuotientGroup.mk' ⊥) = L.subgroupOf Q :=
    comap_map_eq_self_of_injective hi _
  rwa [Subgroup.map_bot, he, map_subgroupOf_eq_of_le hl] at h

variable {k : Type*} [Field k] [CharZero k] {q d : ℕ}

/-- In the two exceptional families the central line detects all faithful simples. -/
theorem testWith_exceptional (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G)
    (hnc : ¬ IsCyclic G) (hnd : ¬ ∃ a : ℕ, Nonempty (DihedralGroup (4 * 2 ^ a) ≃* G))
    (hd : q * d = 4)
    (he : ∀ (U : FDRep k G) [Simple U], Function.Injective U.ρ → Module.finrank k U = d)
    (V : FDRep k G) [Simple V] (hf : Function.Injective V.ρ) :
    TestWith 2 V (DividesDrop q) := by
  obtain ⟨a, Q, L, ⟨e⟩, hl, hc, hz, hall⟩ := quaternion_line hG hn hnc hnd
  have hpos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hd)
  have : L.Normal := by
    exact ⟨fun x hx g => by rw [mem_center_iff.mp (hz hx) g, mul_inv_cancel_right]; exact hx⟩
  have hn' : ¬ L ≤ V.ρ.ker := by
    rw [V.ρ.ker_eq_bot hf, le_bot_iff, ← card_eq_one, hc]
    decide
  refine ⟨d, ⊥, L, hpos, ?_, (V.ρ.ker_eq_bot hf).le, bot_le,
    (relIndex_bot_left L).trans hc, hall, ?_, ?_⟩
  · intro f h _
    rw [← Nat.cast_mul, hd]
    exact quaternion_difference e hl hc h
  · rw [table_zero_normal V L hn', table, dim_bot, he V hf, sub_zero]
  · intro U _ hu
    have hnU : ¬ L ≤ U.ρ.ker := fun h => hu ((dim_bot U).trans (table_of_le_ker U h).symm)
    have hu' := U.ρ.ker_eq_bot_iff.mp (ker_eq_bot_of_line hG hc hall hnU)
    exact table_eq_exceptional hG hn hnc hnd U V hu' hf ((he U hu').trans (he V hf).symm)

end TopComb.BorelSmith
