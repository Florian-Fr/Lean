module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# Balancing integer weights

For the clique count used in Corollary 6.2 of arXiv:2611.08071, a fixed
integer average maximizes the elementary symmetric sum when every weight
is equal to that average. A unit transfer preserves the terms linear in
the two weights and increases their product.
-/

@[expose] public section

open Finset

namespace TopComb.CliqueWeights

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {x y : ι}

private def elementary (A : Finset ι) (w : ι → ℕ) (q : ℕ) :=
  ∑ T ∈ A.powersetCard q, ∏ i ∈ T, w i

omit [DecidableEq ι] in
private theorem elementary_congr {w v : ι → ℕ} (h : ∀ i ∈ S, w i = v i) (q : ℕ) :
    elementary S w q = elementary S v q :=
  sum_congr rfl fun _ hT => prod_congr rfl fun i hi => h i ((mem_powersetCard.1 hT).1 hi)

private theorem elementary_insert (hx : x ∉ S) (w : ι → ℕ) (q : ℕ) :
    elementary (insert x S) w (q + 1) =
      elementary S w (q + 1) + w x * elementary S w q := by
  have hd : Disjoint (S.powersetCard (q + 1)) ((S.powersetCard q).image (insert x)) := by
    apply disjoint_left.2
    intro T ht ht'
    obtain ⟨U, _, rfl⟩ := mem_image.1 ht'
    exact hx ((mem_powersetCard.1 ht).1 (mem_insert_self _ _))
  have hn (T) (ht : T ∈ S.powersetCard q) : x ∉ T := fun h => hx ((mem_powersetCard.1 ht).1 h)
  have hi : Set.InjOn (insert x) (S.powersetCard q : Set (Finset ι)) := by
    intro U hu V hv h
    simpa only [erase_insert (hn U hu), erase_insert (hn V hv)] using
      congrArg (fun T : Finset ι => T.erase x) h
  unfold elementary
  rw [powersetCard_succ_insert hx, sum_union hd, sum_image hi, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun T ht => prod_insert (hn T ht))

private theorem elementary_pair (hx : x ∉ insert y S) (hy : y ∉ S) (w : ι → ℕ) (q : ℕ) :
    elementary (insert x (insert y S)) w (q + 2) =
      elementary S w (q + 2) + (w x + w y) * elementary S w (q + 1) +
        w x * w y * elementary S w q := by
  rw [elementary_insert hx, elementary_insert hy, elementary_insert hy]
  ring

private theorem transfer (hx : x ∉ insert y S) (hy : y ∉ S) {w v : ι → ℕ}
    (hc : ∀ i ∈ S, v i = w i) (h : w x < w y) (hx' : v x = w x + 1)
    (hy' : v y + 1 = w y) {q : ℕ} (hq : 2 ≤ q) :
    elementary (insert x (insert y S)) w q ≤ elementary (insert x (insert y S)) v q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hp : w x * w y ≤ v x * v y := by
    rw [← hy', hx', Nat.mul_succ, Nat.succ_mul]
    omega
  rw [Nat.add_comm 2, elementary_pair hx hy, elementary_pair hx hy,
    elementary_congr hc, elementary_congr hc, elementary_congr hc,
    show v x + v y = w x + w y by omega]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _

/-- The elementary symmetric sum is bounded by its value on constant
weights with the same integer average. -/
theorem balanced (A : Finset ι) (w : ι → ℕ) (n q : ℕ) (hq : 2 ≤ q)
    (h : ∑ x ∈ A, w x = A.card * n) :
    (∑ T ∈ A.powersetCard q, ∏ x ∈ T, w x) ≤ A.card.choose q * n ^ q := by
  change elementary A w q ≤ _
  generalize he : ∑ x ∈ A, (w x - n) = t
  induction t using Nat.strong_induction_on generalizing w with
  | ind t ih =>
    have hs : ∑ x ∈ A, w x = ∑ _x ∈ A, n := by simpa using h
    by_cases hc : ∀ x ∈ A, w x = n
    · rw [elementary_congr (v := fun _ => n) hc]
      have heq (T) (hT : T ∈ A.powersetCard q) : ∏ _x ∈ T, n = n ^ q := by
        rw [prod_const, (mem_powersetCard.1 hT).2]
      rw [elementary, sum_congr rfl heq]
      simp
    have hlo : ∃ x ∈ A, w x < n := by
      by_contra! hle
      exact hc fun x hx => ((sum_eq_sum_iff_of_le hle).1 hs.symm x hx).symm
    have hhi : ∃ y ∈ A, n < w y := by
      by_contra! hle
      exact hc ((sum_eq_sum_iff_of_le hle).1 hs)
    obtain ⟨x, hx, hxw⟩ := hlo
    obtain ⟨y, hy, hyw⟩ := hhi
    have hxy : x ≠ y := fun h => hxw.not_ge (h.symm ▸ hyw.le)
    let S := (A.erase x).erase y
    have hxS : x ∉ insert y S := by simp [S, hxy]
    have hyS : y ∉ S := notMem_erase _ _
    have hA : A = insert x (insert y S) := by
      rw [show insert y S = A.erase x from insert_erase (mem_erase.2 ⟨hxy.symm, hy⟩),
        insert_erase hx]
    let v := fun i => if i = x then w x + 1 else if i = y then w y - 1 else w i
    have hv (i) (hi : i ∈ S) : v i = w i := by
      simp [v, (mem_erase.1 hi).1, (mem_erase.1 (mem_erase.1 hi).2).1]
    have hx' : v x = w x + 1 := by simp [v]
    have hy' : v y + 1 = w y := by simp [v, hxy.symm]; omega
    have eq (f : ℕ → ℕ) :
        ∑ i ∈ A, f (v i) = f (v x) + (f (v y) + ∑ i ∈ S, f (w i)) := by
      rw [hA, sum_insert hxS, sum_insert hyS,
        sum_congr rfl (fun i hi => congrArg f (hv i hi))]
    have hvsum : ∑ i ∈ A, v i = A.card * n := by
      rw [← h, eq (fun a => a), hA, sum_insert hxS, sum_insert hyS]
      omega
    have hlt : ∑ i ∈ A, (v i - n) < t := by
      rw [← he, eq (fun a => a - n), hA, sum_insert hxS, sum_insert hyS]
      omega
    refine le_trans ?_ (ih _ hlt v hvsum rfl)
    rw [hA]
    exact transfer hxS hyS hv (hxw.trans hyw) hx' hy' hq

end TopComb.CliqueWeights
