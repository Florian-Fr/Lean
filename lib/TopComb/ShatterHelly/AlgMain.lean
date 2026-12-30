module

public import TopComb.ShatterHelly.AlgLift

/-!
# The counting argument

From the data collected in `HellyData` the file derives the inequality

`∑_{s=1}^{d+1} d.choose (s-1) |{S ∈ 𝒯 : |S| = s}| ≤ ∑_{r=1}^d t.choose r * B_{r-1}(d+1-r)`

for the family `𝒯` of the intersecting sets of labels (`HellyData.strong_inequality`). The term
with `s = d + 1` on the left side is the number of intersecting `(d + 1)`-tuples.
-/

@[expose] public section

open Finset Module

namespace TopComb.ShatterHelly

open TopComb.AlgebraicHelly TopComb.AlgebraicHelly.SubchainDiagram

universe u v

variable {K : Type u} [Field K] {n : ℕ}
variable {E : ℕ → Type v} [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)]
variable {bd : ∀ q, E (q + 1) →ₗ[K] E q}
variable {d t : ℕ} {b : Finset (Fin n) → ℕ → ℕ} {𝒯 : Finset (Finset (Fin n))}

/-- The exponent vectors of degree `d + 1` with a support in `𝒯`. -/
abbrev witnessIndex (𝒯 : Finset (Finset (Fin n))) (d : ℕ) : Finset (Fin n → ℕ) :=
  (degSet n (d + 1)).filter (msupp · ∈ 𝒯)

namespace HellyData

variable (H : HellyData bd d t b 𝒯)

/-- The combination of the chosen points with given coefficients, as a family of chains of degree
zero. -/
noncomputable def start : (↥(witnessIndex 𝒯 d) → K) →ₗ[K] (Fin n → ℕ) → ∀ q, E q :=
  LinearMap.pi fun a => if h : a ∈ witnessIndex 𝒯 d then
    (LinearMap.single K E 0).comp ((LinearMap.toSpanSingleton K (E 0) (H.z (msupp a))).comp
      (LinearMap.proj ⟨a, h⟩)) else 0

theorem start_of_mem (x : ↥(witnessIndex 𝒯 d) → K) {a : Fin n → ℕ}
    (h : a ∈ witnessIndex 𝒯 d) : H.start x a = Pi.single 0 (x ⟨a, h⟩ • H.z (msupp a)) := by
  simp only [start, LinearMap.pi_apply, h, dite_true]
  rfl

theorem start_of_notMem (x : ↥(witnessIndex 𝒯 d) → K) {a : Fin n → ℕ}
    (h : a ∉ witnessIndex 𝒯 d) : H.start x a = 0 := by
  simp only [start, LinearMap.pi_apply, h, dite_false]
  rfl

theorem start_mem (x : ↥(witnessIndex 𝒯 d) → K) :
    H.start x ∈ baseG (H.D 0) (nonemptySets n) 0 ((d + 1 : ℕ) : ℤ) := by
  intro a q
  by_cases h : a ∈ witnessIndex 𝒯 d
  · rw [H.start_of_mem x h]
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    rw [mem_degSet] at h1
    rcases eq_or_ne q 0 with rfl | hq
    · rw [Pi.single_eq_same]
      exact ⟨Submodule.smul_mem _ _ (H.z_mem _ h2), fun _ => ⟨rfl, by rw [h1],
        msupp_nonempty (by omega)⟩⟩
    · rw [Pi.single_eq_of_ne hq]
      exact ⟨zero_mem _, fun h => (h rfl).elim⟩
  · rw [H.start_of_notMem x h]
    exact ⟨zero_mem _, fun h => (h rfl).elim⟩

theorem baseD_start (x : ↥(witnessIndex 𝒯 d) → K) : baseD n bd (H.start x) = 0 := by
  funext a q
  rw [baseD_apply]
  by_cases h : a ∈ witnessIndex 𝒯 d
  · rw [H.start_of_mem x h, Pi.single_eq_of_ne (by omega), map_zero]
    rfl
  · rw [H.start_of_notMem x h, Pi.zero_apply, map_zero]
    rfl

/-- The lifts up to Koszul degree `r ≤ d` exist on a subspace whose codimension is at most the sum
of the first `r` terms of the bound. -/
theorem exists_lift (l : ℕ → Fin n → K) : ∀ r ≤ d,
    ∃ (X : Submodule K (↥(witnessIndex 𝒯 d) → K)) (L : X →ₗ[K] Fam n E),
      PartialLift (H.D r) l t (d + 1) r L ∧ (∀ x, L x ∅ = H.start x) ∧
      (witnessIndex 𝒯 d).card ≤ finrank K X +
        ∑ s ∈ range r, t.choose (s + 1) * weightedSum b s (d - s) := by
  classical
  intro r
  induction r with
  | zero =>
    intro _
    let L : ↥(⊤ : Submodule K (↥(witnessIndex 𝒯 d) → K)) →ₗ[K] Fam n E :=
      (LinearMap.single K (fun _ : Finset ℕ => (Fin n → ℕ) → ∀ q, E q) ∅).comp
        (H.start.comp (Submodule.subtype _))
    have hL (x) : L x = Pi.single ∅ (H.start x) := rfl
    refine ⟨⊤, L, ⟨fun x I _ hr => ?_, fun x I _ hr => ?_, fun x I hI => ?_⟩, fun x => ?_, ?_⟩
    · obtain rfl : I = ∅ := card_eq_zero.mp (by omega)
      rw [hL, Pi.single_eq_same]
      simpa using H.start_mem x
    · obtain rfl : I = ∅ := card_eq_zero.mp (by omega)
      rw [hL, Pi.single_eq_same, H.baseD_start, smul_zero, zero_add, formD, sum_empty]
    · rw [hL, Pi.single_eq_of_ne]
      rintro rfl
      exact hI ⟨empty_subset _, by simp⟩
    · rw [hL, Pi.single_eq_same]
    · rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      exact Nat.le_add_right _ _
  | succ r ih =>
    intro hr
    obtain ⟨X, L, hL, hL0, hX⟩ := ih (by omega)
    obtain ⟨X', L', hL', hL0', hX'⟩ := exists_lift_succ (V' := H.D (r + 1)) H.bd_bd
      (H.mono r (by omega)) hL (by omega) (fun S => b S r)
      (fun S hS hS' => H.rank r (by omega) S hS (by omega))
    let e := Submodule.equivSubtypeMap X X'
    refine ⟨X'.map X.subtype, L'.comp e.symm.toLinearMap, ⟨fun x => hL'.mem _,
      fun x => hL'.cycle _, fun x => hL'.zero _⟩, fun x => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := e.surjective x
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, hL0', hL0]
      rfl
    · rw [sum_range_succ, ← e.finrank_eq, weightedSum, ← sum_degSet (by omega) fun S => b S r]
      rw [show d + 1 - (r + 1) = d - r by omega] at hX'
      omega

/-- The number of exponent vectors of degree `d + 1` with the support in `𝒯`. -/
theorem card_witnessIndex : (witnessIndex 𝒯 d).card =
    ∑ s ∈ Icc 1 (d + 1), d.choose (s - 1) * (𝒯.filter (·.card = s)).card := by
  classical
  rw [card_filter, sum_degSet (by omega) fun S => if S ∈ 𝒯 then 1 else 0]
  refine sum_congr rfl fun s _ => ?_
  rw [Nat.add_sub_cancel, ← card_filter]
  congr 2
  ext S
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact and_comm

/-- **The counting inequality.** -/
theorem strong_inequality (H : HellyData bd d t b 𝒯) {a : Fin n → K}
    (ha : Function.Injective a) :
    ∑ s ∈ Icc 1 (d + 1), d.choose (s - 1) * (𝒯.filter (·.card = s)).card ≤
      ∑ r ∈ Icc 1 d, t.choose r * weightedSum b (r - 1) (d + 1 - r) := by
  classical
  let l : ℕ → Fin n → K := fun s k => a k ^ s
  obtain ⟨X, L, hL, hL0, hX⟩ := H.exists_lift l d le_rfl
  have hzero : X = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hmem (I : Finset ℕ) (hI : I ⊆ range t) : L ⟨x, hx⟩ I ∈
        baseG H.C (nonemptySets n) (0 + I.card) ((d + 1 : ℕ) - I.card) := by
      rw [zero_add]
      by_cases h1 : I.card ≤ d
      · exact baseG_mono_diagram H.le_C (hL.mem ⟨x, hx⟩ I hI h1)
      · rw [hL.zero _ I fun h => h1 h.2]
        exact zero_mem _
    have hacyc := acyclic_kos_of_cech H.bd_bd H.C H.cech H.zero_C H.exact_C
      (spansForms_vandermonde ha t) 0 ((d + 1 : ℕ) : ℤ) (by push_cast; omega)
    obtain ⟨u, hu, hu'⟩ := exists_of_acyclic_kos hacyc (L ⟨x, hx⟩) hmem fun I hI => by
      rw [famD_base]
      by_cases h1 : I.card ≤ d
      · exact hL.cycle ⟨x, hx⟩ I hI h1
      · rw [hL.zero _ I fun h => h1 h.2, map_zero, smul_zero, zero_add]
        have h2 : formD l (L ⟨x, hx⟩) I ∈ baseG H.C (nonemptySets n) d (1 - 1) := by
          refine formD_mem H.bd_bd H.C fun i hi => ?_
          have h3 := card_erase_add_one hi
          by_cases h4 : (I.erase i).card ≤ d
          · have h5 := baseG_mono_diagram H.le_C
              (hL.mem ⟨x, hx⟩ (I.erase i) ((erase_subset _ _).trans hI) h4)
            rwa [show (I.erase i).card = d by omega,
              show ((d + 1 : ℕ) : ℤ) - d = 1 by omega] at h5
          · rw [hL.zero _ _ fun h => h4 h.2]
            exact zero_mem _
        funext c q
        by_contra h3
        obtain ⟨-, h4, k, hk⟩ := (h2 c q).2 h3
        have h5 : c k ≤ ∑ i, c i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k)
        have h6 := mem_msupp.mp hk
        omega
    funext c
    have h1 := congrFun (congrFun (hu'.trans (hL0 ⟨x, hx⟩)) c) 0
    rw [H.start_of_mem _ c.2, Pi.single_eq_same] at h1
    have h2 := congrArg H.aug h1
    rw [map_smul, H.aug_z _ (mem_filter.mp c.2).2, smul_eq_mul, mul_one] at h2
    exact h2.symm.trans (H.aug_bd _)
  subst hzero
  rw [finrank_bot, zero_add, card_witnessIndex] at hX
  refine hX.trans_eq ?_
  have h1 : Icc 1 d = Ico 1 (d + 1) := by
    ext r
    simp only [mem_Icc, mem_Ico]
    omega
  rw [h1, sum_Ico_eq_sum_range]
  refine sum_congr (by simp) fun r _ => ?_
  rw [add_comm 1 r, Nat.add_sub_cancel, Nat.add_sub_add_right]

end HellyData

end TopComb.ShatterHelly
