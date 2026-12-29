module

public import TopComb.MaxPlus.Exchange
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max

/-! # Maximal assignments with a prescribed free column -/

@[expose] public section
noncomputable section
namespace TopComb.MaxPlus

open Finset Equiv
open scoped Classical
variable {I J G : Type} [Fintype I] [Fintype J]
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- For each column, the best assignment leaving that column free gives a
weight for it. After adding these weights, every optimal assignment attains
the maximum in each of its rows. -/
theorem prices (a : I → I → G) (r : I) (hz : ∀ j, a r j = 0)
    (opt : ∀ p, score a p ≤ score a 1) :
    ∃ L : I → G,
      (∀ i, L i ≤ L r) ∧ (∀ i, i ≠ r → ∀ j, L j + a i j ≤ L i + a i i) ∧
      ∀ k, ∃ p : Perm I, p r = k ∧
        ∀ i, i ≠ r → L (p i) + a i (p i) = L i + a i i := by
  have best (k : I) : ∃ p : Perm I, p r = k ∧
      ∀ q : Perm I, q r = k → score a q ≤ score a p := by
    let s := univ.filter fun p : Perm I => p r = k
    obtain ⟨p,hp,hq⟩ := exists_max_image s (score a) ⟨swap r k, by simp [s]⟩
    exact ⟨p, (mem_filter.mp hp).2, fun q h => hq q (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  choose f hf hmax using best
  let L i := score a (f i)
  have lr : L r = score a 1 := le_antisymm (opt _) (hmax r 1 rfl)
  have main (i : I) (hi : i ≠ r) (j : I) : L j + a i j ≤ L i + a i i := by
    obtain ⟨q,hq,he⟩ := exchange a r i hi hz opt (f j)
    rw [hf j] at he
    exact he.trans (add_le_add_left (hmax i q hq) _)
  refine ⟨L, fun i => (opt _).trans_eq lr.symm, main, fun k => ⟨f k, hf k, ?_⟩⟩
  let g (p : Perm I) (i : I) := L (p i) + a i (p i) - if i = r then L (p i) else 0
  have tot (p : Perm I) (h : score a p = L (p r)) : ∑ i, g p i = ∑ i, L i := by
    unfold score at h
    simp only [g, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
      Equiv.sum_comp p, h, add_sub_cancel_right]
  have hle (i) (_ : i ∈ univ) : g (f k) i ≤ g 1 i := by
    by_cases hi : i = r
    · simp [hi, g, hz]
    simpa [g, hi] using main i hi (f k i)
  have ht := (tot (f k) (by rw [hf])).trans (tot 1 lr.symm).symm
  intro i hi
  simpa [g, hi] using (sum_eq_sum_iff_of_le hle).mp ht i (mem_univ _)

/-- Simultaneous row maxima with different witnesses after omission of
any one column. -/
theorem flexible_assignment (a : I → J → G)
    (hj : Fintype.card J = Fintype.card I + 1) :
    ∃ (e : Option I ≃ J) (L : Option I → G), (∀ j, L j ≤ 0) ∧ L none = 0 ∧
      (∀ i j, L j + a i (e j) ≤ L (some i) + a i (e (some i))) ∧
      ∀ k, ∃ p : Perm (Option I), p none = k ∧
        ∀ i, L (p (some i)) + a i (e (p (some i))) = L (some i) + a i (e (some i)) := by
  let b (i : Option I) (j : J) := i.elim 0 fun t => a t j
  let _ : Nonempty (Option I ≃ J) :=
    ⟨Fintype.equivOfCardEq (by simp [hj])⟩
  obtain ⟨e, _, he⟩ := exists_max_image univ (fun e : Option I ≃ J => ∑ i, b i (e i))
    univ_nonempty
  obtain ⟨L,hl,hm,hp⟩ := prices (fun i j => b i (e j)) none (fun _ => rfl)
    (fun p => he (p.trans e) (mem_univ _))
  refine ⟨e, fun j => L j - L none, fun j => sub_nonpos.mpr (hl j), sub_self _, ?_, ?_⟩
  · intro i j
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub]
    exact sub_le_sub (hm (some i) (by simp) j) le_rfl
  · intro k
    obtain ⟨p, hp, he⟩ := hp k
    refine ⟨p, hp, fun i => ?_⟩
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub]
    exact congrArg (· - L none) (he (some i) (by simp))

end TopComb.MaxPlus
