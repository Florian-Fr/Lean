module

public import TopComb.EquitableKneser.Parts
public import TopComb.EquitableKneser.Product

/-! # Reduction to a prime divisor, Theorem 3 -/

@[expose] public section

namespace TopComb.EquitableKneser

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Set (Finset α)}
  {s : α → ℕ} {p q r k : ℕ}

omit [Fintype α] in
theorem exists_monochromatic_tuple {U : Finset α} {c : Finset α → ℕ}
    (hk : ∀ E ∈ F, c E < k) (h : ¬ Colorable q k (unitOn U) F) :
    ∃ B : Fin q → Finset α, (∀ j, B j ∈ F) ∧ Admissible (unitOn U) B ∧
      ∀ i j, c (B i) = c (B j) := by
  by_contra! hno
  exact h ⟨c,hk,fun A hA hd => hno A hA hd⟩

/-- If every edge of the auxiliary hypergraph supports a monochromatic inner
tuple, its common color yields a proper coloring of the auxiliary hypergraph. -/
theorem auxiliary_coloring (hq : 2 ≤ q) (hc : Colorable (p*q) k s F)
    (hlocal : ∀ U ∈ large q ((q-1)*k) F, ¬ Colorable q k (unitOn U) F) :
    Colorable p k s (large q ((q-1)*k) F) := by
  classical
  obtain ⟨c,hk,hc⟩ := hc
  let Γ := large q ((q-1)*k) F
  choose! B hB ha hm using fun U (hU : U ∈ Γ) =>
    exists_monochromatic_tuple hk (hlocal U hU)
  let j₀ : Fin q := ⟨0,by omega⟩
  refine ⟨fun U => c (B U j₀), fun U hu => hk _ (hB U hu j₀), ?_⟩
  intro A hA hd
  let C (i) := B (A i)
  obtain ⟨x,y,hxy⟩ := hc (combine C) (fun z => hB _ (hA _) _)
    (combine_admissible hd (fun i => ha _ (hA i)))
  let i := (finProdFinEquiv.symm x).1
  let j := (finProdFinEquiv.symm y).1
  exact ⟨i,j,fun he => hxy ((hm _ (hA i) _ j₀).trans (he.trans (hm _ (hA j) j₀ _)))⟩

theorem budget (hp : 2 ≤ p) (hq : 2 ≤ q) (k : ℕ) :
    (p-1)*k + p*((q-1)*k) = (p*q-1)*k := by
  obtain ⟨a,rfl⟩ : ∃ a, p = a+1 := ⟨p-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q = b+1 := ⟨q-1,by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc,
    Nat.add_sub_cancel]
  ring

/-- Any prime divisor larger than every multiplicity suffices. For a restricted
inner tuple, unused vertices are assigned multiplicity zero. -/
theorem defect_le_mul (hr : 2 ≤ r) (hs : ∃ p, Nat.Prime p ∧ p ∣ r ∧ ∀ x, s x < p)
    (hF : ∅ ∉ F) (hc : Colorable r k s F) : defect r s F ≤ (r-1)*k := by
  induction r using Nat.strong_induction_on generalizing s with
  | ind r ih =>
    obtain ⟨p,hp,⟨q,rfl⟩,hs⟩ := hs
    have hp2 := hp.two_le
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at hr
    by_cases he : q = 1
    · rw [he, Nat.mul_one] at hc ⊢
      exact prime_bound hp hs hF hc
    have hq2 : 2 ≤ q := by omega
    have hlt : q < p*q := by nlinarith
    have hlocal (U) (hu : U ∈ large q ((q-1)*k) F) :
        ¬ Colorable q k (unitOn U) F := by
      intro hcol
      obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd he
      have hu' : (q-1)*k < defect q (unitOn U) F := hu
      refine hu'.not_ge (ih q hlt hq2 ⟨l,hl,hld,fun x => ?_⟩ hcol)
      have := hl.two_le
      unfold unitOn
      split <;> omega
    have haux := auxiliary_coloring hq2 hc hlocal
    have hle := prime_bound hp hs (empty_not_large _ _ F) haux
    exact (defect_product p hq2 s _ hF).trans
      ((Nat.add_le_add_right hle _).trans_eq (budget hp2 hq2 k))

end TopComb.EquitableKneser
