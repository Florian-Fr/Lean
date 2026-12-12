module

public import TopComb.LinAlg.PerlesSigron
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Cardinality and affine codimension

Cardinality bounds for point sets in strong general position, used in Theorem 2.4 of
arXiv:1608.04279. The codimension convention assigns codimension `d + 1` to the empty set.
-/

noncomputable section

open Finset

namespace TopComb

/-- Cardinality plus affine codimension is at least the ambient dimension plus one. -/
theorem dim_add_one_le_card_add_acodim {m d : ℕ} (p : Fin m → Fin d → ℝ)
    (S : Finset (Fin m)) :
    d + 1 ≤ #S + acodim d (affineSpan ℝ (p '' (S : Set (Fin m)))) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [acodim]
  have hne : affineSpan ℝ (p '' (S : Set (Fin m))) ≠ ⊥ := by
    rw [ne_eq, affineSpan_eq_bot]
    exact ((Finset.coe_nonempty.2 hS).image p).ne_empty
  have hcard : #S = (#S - 1) + 1 := by have := hS.card_pos; omega
  have hdim := finrank_vectorSpan_image_finset_le ℝ p S hcard
  rw [Finset.coe_image] at hdim
  have hdim' : Module.finrank ℝ (affineSpan ℝ (p '' (S : Set (Fin m)))).direction ≤
      #S - 1 := by
    rw [direction_affineSpan]
    exact hdim
  simp only [acodim, hne, ↓reduceIte]
  omega

/-- Intersecting affine hulls of disjoint subsets in strong general position have total
codimension at most the ambient dimension. -/
theorem StrongGenPos.sum_acodim_le_of_mem {m d : ℕ} {p : Fin m → Fin d → ℝ}
    (hp : StrongGenPos p) {ι : Type*} [Fintype ι] (S : ι → Finset (Fin m))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) (x : Fin d → ℝ)
    (hx : ∀ i, x ∈ affineSpan ℝ (p '' (S i : Set (Fin m)))) :
    ∑ i, acodim d (affineSpan ℝ (p '' (S i : Set (Fin m)))) ≤ d := by
  classical
  let e := (Fintype.equivFin ι).symm
  let A i := affineSpan ℝ (p '' (S (e i) : Set (Fin m)))
  have hinf : (⨅ i, A i) ≠ ⊥ := by
    intro hbot
    have hm : x ∈ ⨅ i, A i := (AffineSubspace.mem_iInf_iff _ _).2 (fun i => hx (e i))
    rw [hbot] at hm
    exact AffineSubspace.notMem_bot ℝ _ _ hm
  have hle : acodim d (⨅ i, A i) ≤ d := by simp [acodim, hinf]
  rw [hp _ (fun i => S (e i)) (fun i j hij => hdisj (fun h => hij (e.injective h)))]
    at hle
  have heq : (∑ i, acodim d (A i)) =
      ∑ i, acodim d (affineSpan ℝ (p '' (S i : Set (Fin m)))) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  change min (∑ i, acodim d (A i)) (d + 1) ≤ d at hle
  rw [heq] at hle
  omega

/-- If every `k`-element subfamily has sum at least `b`, then the entire sum has
average at least `b / k`, stated without division. -/
theorem card_mul_le_mul_sum_of_subsets {α : Type*} (s : Finset α) (f : α → ℕ)
    {k b : ℕ} (hk : k ≤ #s)
    (h : ∀ t ⊆ s, #t = k → b ≤ ∑ i ∈ t, f i) :
    #s * b ≤ k * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases heq : k = #s
    · simpa [heq] using Nat.mul_le_mul_left #s (h s Subset.rfl heq.symm)
    have hlt : k < #s := lt_of_le_of_ne hk heq
    have hi (i : α) (hi : i ∈ s) :
        (#s - 1) * b + k * f i ≤ k * ∑ j ∈ s, f j := by
      have hki : k ≤ #(s.erase i) := by rw [card_erase_of_mem hi]; omega
      have hrec := ih (s.erase i) (erase_ssubset hi) hki
        (fun t ht htk => h t (ht.trans (erase_subset _ _)) htk)
      rw [card_erase_of_mem hi] at hrec
      have hsum := sum_erase_add s f hi
      nlinarith
    have hsum := sum_le_sum hi
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hsum
    by_cases hs : #s = 1
    · have hk0 : k = 0 := by omega
      have hb0 := h ∅ (empty_subset _) hk0.symm
      simp only [sum_empty, Nat.le_zero] at hb0
      simp [hb0]
    · have hn : 1 ≤ #s := by omega
      have hc := Nat.sub_add_cancel hn
      have hright : #s * (k * ∑ i ∈ s, f i) =
          (#s - 1) * (k * ∑ i ∈ s, f i) + k * ∑ i ∈ s, f i := by
        calc
          _ = (#s - 1 + 1) * (k * ∑ i ∈ s, f i) := by rw [hc]
          _ = _ := by ring
      rw [hright] at hsum
      have hleft : #s * ((#s - 1) * b) = (#s - 1) * (#s * b) := by ring
      rw [hleft] at hsum
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hsum) (by omega)

end TopComb
