module

public import TopComb.TolerantTverberg.Centers
public import TopComb.Convex.TverbergCenter
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Universal centers of affine maps and in dimension one (Remark A.2)

* `TopComb.TolerantTverberg.exists_isUniversalCenter_of_affine`: a map of a simplex with at least
  `(r - 1) (d + 1)` vertices to a `d`-dimensional space that is affine on the simplex has a
  universal center with `(r - 1) (d + 1)` vertices. This is a theorem of M. Kim and A. Lew
  (`TopComb.exists_isTverbergCenter`); images of vertices may coincide.
* `TopComb.TolerantTverberg.exists_isUniversalCenter_real`,
  `TopComb.TolerantTverberg.centerConjectureAt_one`: for `d = 1` every continuous map has such a
  center, for every `r ≥ 1`.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

open Finset Module

namespace TopComb.TolerantTverberg

variable {V E : Type*} [Fintype V] {r : ℕ}

/-! ### Affine maps -/

/-- The image of a face under an affine map is the convex hull of the images of its vertices. -/
theorem image_face_of_affine [DecidableEq V] [AddCommGroup E] [Module ℝ E] (g : (V → ℝ) →ᵃ[ℝ] E)
    (A : Set V) : g '' face A = convexHull ℝ ((fun v => g (Pi.single v 1)) '' A) := by
  have h : face A = convexHull ℝ ((fun v => (Pi.single v 1 : V → ℝ)) '' A) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (convexHull_min ?_ (convex_face A))
    · have hsum : ∑ v with v ∈ {v | x v ≠ 0}, x v = 1 := by
        rw [← hx.1.2]
        exact sum_filter_ne_zero _
      have hxs : x = ∑ v with v ∈ {v | x v ≠ 0}, x v • (Pi.single v 1 : V → ℝ) := by
        ext w
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq]
        by_cases hw : x w = 0 <;> simp [hw]
      rw [hxs]
      refine (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1.1 v) hsum fun v hv =>
        subset_convexHull ℝ _ ⟨v, ?_, rfl⟩
      by_contra hvA
      exact (mem_filter.1 hv).2 (hx.2 v hvA)
    · rintro _ ⟨v, hv, rfl⟩
      exact single_mem_face hv
  rw [h, AffineMap.image_convexHull, Set.image_image]

/-- **Remark A.2 of arXiv:2612.30206**, affine maps. Let `f` agree on the simplex with an affine map
to a vector space of dimension `d`. If the simplex has at least `(r - 1) (d + 1)` vertices, `f` has
a universal center with `(r - 1) (d + 1)` vertices. -/
theorem exists_isUniversalCenter_of_affine [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hr : 1 ≤ r) (hV : (r - 1) * (finrank ℝ E + 1) ≤ Fintype.card V) {f : (V → ℝ) → E}
    (g : (V → ℝ) →ᵃ[ℝ] E) (hfg : Set.EqOn f g (simplex V)) :
    ∃ C : Fin r → Finset V, ∑ i, #(C i) = (r - 1) * (finrank ℝ E + 1) ∧
      IsUniversalCenter f C := by
  classical
  suffices h : ∃ C : Fin r → Finset V, ∑ i, #(C i) = (r - 1) * (finrank ℝ E + 1) ∧
      IsUniversalCenter g C by
    obtain ⟨C, hC, h⟩ := h
    exact ⟨C, hC, h.congr hfg.symm⟩
  rcases hV.eq_or_lt with hV | hV
  · -- all vertices belong to the center
    refine ⟨fun i => if i = ⟨0, hr⟩ then univ else ∅, ?_, fun i j hij => ?_, fun v hv => ?_⟩
    · rw [hV, sum_eq_single ⟨0, hr⟩ (fun i _ hi => by simp [hi]) (by simp)]
      simp
    · beta_reduce
      split_ifs with hi hj
      · exact absurd (hi.trans hj.symm) hij
      all_goals simp
    · exact absurd (by simp) (hv ⟨0, hr⟩)
  · obtain ⟨c, J, hJ, hne, h⟩ := TopComb.exists_isTverbergCenter hr hV fun v => g (Pi.single v 1)
    refine (exists_isUniversalCenter_iff_exists_isTverbergCenter hV).2
      ⟨c, J, hJ, hne, fun v hv => ?_⟩
    simpa only [image_face_of_affine] using h v hv

/-! ### Dimension one -/

/-- **Remark A.2 of arXiv:2612.30206**, dimension one: a continuous real function on a simplex with
at least `2 (r - 1)` vertices has a universal center with `2 (r - 1)` vertices. If the values at the
vertices are `f(v₁) ≤ … ≤ f(v_n)`, the parts are `{v_i, v_{n+1-i}}` for `i < r`, and the last part
is empty. -/
theorem exists_isUniversalCenter_real {n : ℕ} (hr : 1 ≤ r) (hn : (r - 1) * 2 ≤ n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (simplex (Fin n))) :
    ∃ C : Fin r → Finset (Fin n), ∑ i, #(C i) = (r - 1) * 2 ∧ IsUniversalCenter f C := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hn ⊢
  let h : Fin n → ℝ := fun v => f (Pi.single v 1)
  let σ := Tuple.sort h
  have hσ : Monotone (h ∘ σ) := Tuple.monotone_sort h
  let a : Fin q → Fin n := fun i => ⟨i, by omega⟩
  let b : Fin q → Fin n := fun i => ⟨n - 1 - i, by omega⟩
  let C : Fin (q + 1) → Finset (Fin n) := Fin.snoc (fun i => {σ (a i), σ (b i)}) ∅
  have hC : ∀ i : Fin q, C i.castSucc = {σ (a i), σ (b i)} := fun i => by simp [C]
  have hC' : C (Fin.last q) = ∅ := by simp [C]
  have hab : ∀ i j, a i ≠ b j := fun i j hij => by
    have := Fin.val_eq_of_eq hij
    simp only [a, b] at this
    omega
  refine ⟨C, ?_, ?_, fun v hv => ⟨Fin.last q, h v, Set.mem_iInter.2 fun i => ?_⟩⟩
  · rw [Fin.sum_univ_castSucc, hC', card_empty, add_zero, sum_congr rfl fun i _ => by
      rw [hC i, card_pair (σ.injective.ne (hab i i))]]
    simp
  · intro i j hij
    induction i using Fin.lastCases with
    | last => simp [hC']
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [hC']
      | cast j =>
        have hij' : (i : ℕ) ≠ j := fun h => hij (by rw [Fin.ext h])
        rw [hC, hC, disjoint_left]
        intro u hu hu'
        simp only [mem_insert, mem_singleton] at hu hu'
        rcases hu with rfl | rfl <;> rcases hu' with hu' | hu' <;>
          · have := Fin.val_eq_of_eq (σ.injective hu')
            simp only [a, b] at this
            omega
  · induction i using Fin.lastCases with
    | last => exact ⟨Pi.single v 1, by simpa [hC'] using single_mem_face (Set.mem_singleton v), rfl⟩
    | cast i =>
      rw [ite_eq_right (Fin.castSucc_ne_last i), hC]
      obtain ⟨w, rfl⟩ := σ.surjective v
      -- `w` lies between the two indices
      have hw := hv i.castSucc
      rw [hC, mem_insert, mem_singleton, σ.injective.eq_iff, σ.injective.eq_iff] at hw
      have hwC : ∀ j : Fin q, (w : ℕ) ≠ j ∧ (w : ℕ) ≠ n - 1 - j := fun j => by
        have hw := hv j.castSucc
        rw [hC, mem_insert, mem_singleton, σ.injective.eq_iff, σ.injective.eq_iff, not_or] at hw
        exact ⟨fun h => hw.1 (Fin.ext h), fun h => hw.2 (Fin.ext h)⟩
      have h1 : a i ≤ w := by
        by_contra! hlt
        have hlt' : (w : ℕ) < i := hlt
        exact (hwC ⟨w, by omega⟩).1 rfl
      have h2 : w ≤ b i := by
        by_contra! hlt
        have hlt' : n - 1 - (i : ℕ) < w := hlt
        have := w.isLt
        refine (hwC ⟨n - 1 - w, by omega⟩).2 ?_
        simp only
        omega
      have hconn := (convex_face ((({σ (a i), σ (b i)} : Finset (Fin n)) : Set (Fin n)))
        ).isPreconnected.image f (hf.mono (face_subset_simplex _))
      exact hconn.ordConnected.out
        (Set.mem_image_of_mem f (single_mem_face (v := σ (a i)) (by simp)))
        (Set.mem_image_of_mem f (single_mem_face (v := σ (b i)) (by simp)))
        ⟨hσ h1, hσ h2⟩

/-- **Remark A.2 of arXiv:2612.30206**, dimension one: the statement of Conjecture A.1 holds for
`d = 1`, every `r ≥ 1` and at least `(r - 1) (d + 1)` vertices. -/
theorem centerConjectureAt_one {n : ℕ} (hr : 1 ≤ r) (hn : (r - 1) * (1 + 1) ≤ n) :
    CenterConjectureAt r 1 n := by
  intro f hf
  obtain ⟨C, hC, hd, hcen⟩ := exists_isUniversalCenter_real hr hn (f := fun x => f x 0)
    ((continuous_apply 0).comp_continuousOn hf)
  refine ⟨C, hC, hd, fun v hv => ?_⟩
  obtain ⟨j, y, hy⟩ := hcen v hv
  refine ⟨j, fun _ => y, Set.mem_iInter.2 fun i => ?_⟩
  obtain ⟨x, hx, hxy⟩ := Set.mem_iInter.1 hy i
  exact ⟨x, hx, funext fun l => by rw [Subsingleton.elim l 0]; exact hxy⟩

end TopComb.TolerantTverberg
