module

public import TopComb.GroupTheory.FixedTest
public import TopComb.GroupTheory.TestCondition
public import TopComb.GroupTheory.AdamsDetection

/-!
# Detecting an irreducible representation using a normal plane

A detecting pair for the representation on the L-fixed space is also a
detecting pair in the ambient p-group. Irreducibles trivial on the plane give
zero difference because the larger member of the pair contains the central
line. All remaining irreducibles detected by the pair are induced from their
own L-fixed spaces, so the comparison of dimension tables descends to the
normalizer and returns by induction.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Subgroup CategoryTheory
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {k : Type*} [Field k] [CharZero k]
    {p : ℕ} [hp : Fact p.Prime] {N : Subgroup G} [N.Normal]

omit [Fintype G] [N.Normal] in
theorem plane_le_centralizer (e : N ≃* Plane p) : N ≤ centralizer (N : Set G) := by
  intro a ha
  refine mem_centralizer_iff.mpr fun b hb => ?_
  have h : (⟨b, hb⟩ : N) * ⟨a, ha⟩ = ⟨a, ha⟩ * ⟨b, hb⟩ :=
    e.injective (by rw [map_mul, map_mul, mul_comm])
  exact congrArg Subtype.val h

omit [Fintype G] hp [N.Normal] in
theorem central_elements_mem_map (L : Subgroup G)
    (K : Subgroup (normalizer (L : Set G)))
    (hz : ∀ z ∈ center (normalizer (L : Set G)), z ^ p = 1 → z ∈ K) :
    ∀ z ∈ center G, z ^ p = 1 → z ∈ K.map (normalizer (L : Set G)).subtype := by
  intro z hc he
  let x : normalizer (L : Set G) := ⟨z, center_le_normalizer _ hc⟩
  have hx : x ∈ center (normalizer (L : Set G)) :=
    mem_center_iff.mpr fun g => Subtype.ext (mem_center_iff.mp hc g.val)
  exact ⟨x, hz x hx (Subtype.ext he), rfl⟩

theorem testWith_of_plane [Group.IsNilpotent G] {P : ℕ → Subgroup G → Subgroup G → Prop}
    (V : FDRep k G) [Simple V]
    (hf : Function.Injective V.ρ) (e : N ≃* Plane p)
    (ih : ∀ (J : Subgroup G), J ≠ ⊤ → ∀ (W : FDRep k J) [Simple W],
      W.ρ.ker ≠ ⊤ → TestWith p W (fun d H K => P d (H.map J.subtype) (K.map J.subtype))) :
    TestWith p V P := by
  obtain ⟨L, hl, hpJ, hs, ⟨i⟩, _⟩ := faithful_induced_plane V hf e
  let J := normalizer (L.val : Set G)
  have hNJ : N ≤ J := (plane_le_centralizer e).trans
    (normalizer_line_eq_centralizer e L hpJ).1.ge
  have hn : ¬ N ≤ V.ρ.ker := by
    rw [V.ρ.ker_eq_bot hf, le_bot_iff]
    have he := (Nat.card_congr e.toEquiv).trans (card_plane p)
    intro h
    rw [h, card_bot] at he
    have := hp.out.two_le
    nlinarith
  have hk := fixedRep_kernel_ne_top V L.val hn L.property.1 hNJ hl
  obtain ⟨d, H, K, hd, hP, hH, hle, hi, hZ, hD, hdet⟩ := ih J hpJ (fixedRep V L.val) hk
  let A := H.map J.subtype
  let B := K.map J.subtype
  have hLA : L.val ≤ A := map_contains_line V L.val hH
  have hAB : A ≤ B := map_mono hle
  have hLB := hLA.trans hAB
  have hidx : A.relIndex B = p := (relIndex_map_map_of_injective H K J.subtype_injective).trans hi
  have hC := central_elements_mem_map L.val K hZ
  rw [table_fixedRep _ _ _ hLA, table_fixedRep _ _ _ hLB] at hD
  refine ⟨d, A, B, hd, hP, (V.ρ.ker_eq_bot hf).le.trans bot_le, hAB, hidx, hC, hD, ?_⟩
  intro U _ hu
  have ha : table U A ≠ 0 := by
    have := table_antitone U hAB
    have := table_nonneg U B
    omega
  have hul : table U L.val ≠ 0 := by
    have := table_antitone U hLA
    have := table_nonneg U A
    omega
  have hun : ¬ N ≤ U.ρ.ker := by
    intro he
    apply hu
    apply table_eq_of_prime_section U hAB hidx he
    intro h
    have hc : N ⊓ center G ≤ A := by
      intro z hz
      have hpow : z ^ p = 1 := congrArg Subtype.val
        (e.injective (by rw [map_pow, plane_pow, map_one]) :
          (⟨z, hz.1⟩ : N) ^ p = 1)
      exact h ⟨hC z hz.2 hpow, hz.1⟩
    have hva : table V A ≠ 0 := by
      have := table_nonneg V B
      change table V A - table V B = d at hD
      omega
    have ht := kernel_le_of_table_ne_zero V hc hva
    rw [V.ρ.ker_eq_bot hf, le_bot_iff] at ht
    exact Group.IsNilpotent.inf_center_ne_bot_of_normal
      (fun h => hn (h.le.trans bot_le)) ht
  obtain ⟨_, ⟨j⟩, _⟩ := induced_fixed_line U hun e L hul
  have eq := hdet (fixedRep U L.val) (by
    rw [table_fixedRep _ _ _ hLA, table_fixedRep _ _ _ hLB]
    exact hu)
  have he := dim_ind_eq_of_dim_eq (fixedRep U L.val) (fixedRep V L.val) eq
  rw [SplitK0.of_congr j, SplitK0.of_congr i] at he
  exact he

end TopComb.BorelSmith
