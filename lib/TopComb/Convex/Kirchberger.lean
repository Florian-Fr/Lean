module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# The multipartite Kirchberger theorem

`IsTverbergTuple x S`: the index sets `S 0, …, S (r-1)` are pairwise disjoint and the convex hulls
of the point sets `x(S j)` share a point.

`exists_isTverbergTuple_card_le` (Pór; Arocha, Bárány, Bracho, Fabila and Montejano, Corollary 4
of *Very colorful theorems*; Proposition 9 of arXiv:2205.04776): a Tverberg `r`-tuple in a real
vector space of dimension `D` contains a Tverberg `r`-tuple with at most `(r - 1)(D + 1) + 1`
points in all.

`Kirchberger.exists_weights` and `Kirchberger.exists_subset_card_le`: weights for a point of the
convex hull of an indexed family, and Carathéodory's theorem for such families.

The proof is Sarkaria's lift followed by Carathéodory's theorem. A point `x i` of the class `j`
goes to the vector `v i ∈ (E × ℝ)^{r-1}` whose component `k` is `(x i, 1)` if `k = j`, `-(x i, 1)`
if `j = r - 1`, and `0` otherwise. A weighted sum of these vectors vanishes if and only if the
weighted class sums of the `(x i, 1)` all agree; so a common point of the hulls puts `0` into the
convex hull of the `v i`. Carathéodory in dimension `(r - 1)(D + 1)` leaves at most
`(r - 1)(D + 1) + 1` of the `v i`, and their weights give a common point of the smaller hulls.
-/

noncomputable section

open Finset

namespace TopComb

/-- `S` is a Tverberg `r`-tuple of `x`: pairwise disjoint index sets whose convex hulls meet. -/
def IsTverbergTuple {E ι : Type*} [AddCommGroup E] [Module ℝ E] (x : ι → E) {r : ℕ}
    (S : Fin r → Finset ι) : Prop :=
  (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ (⋂ j, convexHull ℝ (x '' (S j : Set ι))).Nonempty

namespace Kirchberger

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- Weights for a point of the convex hull of an indexed finite family. -/
theorem exists_weights (x : ι → E) (B : Finset ι) {p : E}
    (hp : p ∈ convexHull ℝ (x '' ↑B)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i ∈ B, w i = 1 ∧ ∑ i ∈ B, w i • x i = p := by
  classical
  suffices H : convexHull ℝ (x '' ↑B) ⊆ {q | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      ∑ i ∈ B, w i = 1 ∧ ∑ i ∈ B, w i • x i = q} from H hp
  refine convexHull_min ?_ ?_
  · rintro _ ⟨k, hk, rfl⟩
    refine ⟨Pi.single k 1, fun i => ?_, ?_, ?_⟩
    · by_cases h : i = k
      · subst h; simp
      · simp [h]
    · simp only [Pi.single_apply, sum_ite_eq', mem_coe.1 hk, ite_true]
    · simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_coe.1 hk,
        ite_true]
  · rintro _ ⟨w₁, h0₁, h1₁, rfl⟩ _ ⟨w₂, h0₂, h1₂, rfl⟩ a b ha hb hab
    refine ⟨a • w₁ + b • w₂, fun i => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (h0₁ i)) (mul_nonneg hb (h0₂ i))
    · simp [sum_add_distrib, ← mul_sum, h1₁, h1₂, hab]
    · simp [add_smul, mul_smul, sum_add_distrib, smul_sum]

/-- **Carathéodory's theorem for an indexed family.** A point of the convex hull of finitely many
points `x i` lies in the convex hull of at most `dim E + 1` of them. -/
theorem exists_subset_card_le [FiniteDimensional ℝ E] (x : ι → E) {P : Finset ι} {p : E}
    (hp : p ∈ convexHull ℝ (x '' ↑P)) :
    ∃ B ⊆ P, #B ≤ Module.finrank ℝ E + 1 ∧ p ∈ convexHull ℝ (x '' ↑B) := by
  rw [convexHull_eq_union] at hp
  simp only [Set.mem_iUnion, exists_prop] at hp
  obtain ⟨t, ht, hai, hpt⟩ := hp
  obtain ⟨s, hs, hb⟩ := (show Set.SurjOn x ↑P ↑t from ht).exists_bijOn_subset
  lift s to Finset ι using P.finite_toSet.subset hs
  refine ⟨s, mod_cast hs, ?_, by rwa [hb.image_eq]⟩
  rw [hb.finsetCard_eq, ← Fintype.card_coe]
  exact hai.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))

end Kirchberger

open Kirchberger in
/-- **Multipartite Kirchberger theorem** (Pór; Arocha–Bárány–Bracho–Fabila–Montejano,
*Very colorful theorems*, Corollary 4; Proposition 9 of arXiv:2205.04776): a Tverberg `r`-tuple
contains one with at most `(r - 1)(dim E + 1) + 1` points. -/
theorem exists_isTverbergTuple_card_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (x : ι → E) {r : ℕ} {S : Fin r → Finset ι}
    (hS : IsTverbergTuple x S) :
    ∃ S' : Fin r → Finset ι, (∀ j, S' j ⊆ S j) ∧ IsTverbergTuple x S' ∧
      ∑ j, (S' j).card ≤ (r - 1) * (Module.finrank ℝ E + 1) + 1 := by
  classical
  rcases r with _ | r
  · exact ⟨S, fun _ => subset_rfl, hS, by simp⟩
  obtain ⟨p, hp⟩ := hS.2
  rw [Set.mem_iInter] at hp
  choose lam hlam0 hlam1 hlamp using fun j => exists_weights x (S j) (hp j)
  -- the class of an index
  set col : ι → Fin (r + 1) := fun i => if h : ∃ j, i ∈ S j then h.choose else 0 with hcoldef
  have hcol : ∀ j, ∀ i ∈ S j, col i = j := by
    intro j i hi
    have h : ∃ j, i ∈ S j := ⟨j, hi⟩
    simp only [hcoldef, dite_eq_left h]
    by_contra hne
    exact disjoint_left.1 (hS.1 _ _ hne) h.choose_spec hi
  set U := univ.biUnion S with hU
  have hdisj : (↑(univ : Finset (Fin (r + 1))) : Set (Fin (r + 1))).PairwiseDisjoint S :=
    fun i _ j _ hij => hS.1 i j hij
  have hUj : ∀ j, U.filter (col · = j) = S j := by
    intro j
    ext i
    simp only [hU, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j', hj'⟩, rfl⟩
      rw [hcol j' i hj']
      exact hj'
    · intro hi
      exact ⟨⟨j, hi⟩, hcol j i hi⟩
  -- Sarkaria's lift
  set y : ι → E × ℝ := fun i => (x i, 1) with hy
  set v : ι → (Fin r → E × ℝ) := fun i k =>
    (if col i = k.castSucc then y i else 0) - (if col i = Fin.last r then y i else 0) with hv
  have hcomp : ∀ (T : Finset ι) (f : ι → ℝ) (k : Fin r),
      (∑ a ∈ T, f a • v a) k = ∑ a ∈ T with col a = k.castSucc, f a • y a -
        ∑ a ∈ T with col a = Fin.last r, f a • y a := by
    intro T f k
    simp only [Finset.sum_apply, Pi.smul_apply, hv, smul_sub, sum_sub_distrib, smul_ite,
      smul_zero, sum_filter]
  -- `0` is a convex combination of the lifted points
  have h0 : (0 : Fin r → E × ℝ) ∈ convexHull ℝ (v '' ↑U) := by
    set μ : ι → ℝ := fun i => lam (col i) i / (r + 1) with hμ
    have hμS : ∀ j, ∀ i ∈ S j, μ i = lam j i / (r + 1) := fun j i hi => by
      simp only [hμ, hcol j i hi]
    have hclass : ∀ j, ∑ i ∈ U with col i = j, μ i • y i = ((r : ℝ) + 1)⁻¹ • (p, 1) := by
      intro j
      rw [hUj j, sum_congr rfl fun i hi => by rw [hμS j i hi]]
      simp only [div_eq_mul_inv, mul_comm _ ((r : ℝ) + 1)⁻¹, mul_smul, ← smul_sum]
      congr 1
      ext
      · simp [hy, Prod.fst_sum, hlamp j]
      · simp [hy, Prod.snd_sum, hlam1 j]
    have hμ1 : ∑ i ∈ U, μ i = 1 := by
      rw [sum_biUnion hdisj, sum_congr rfl fun j _ =>
        sum_congr rfl fun i hi => by rw [hμS j i hi]]
      simp only [← sum_div, hlam1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      push_cast
      field_simp
    have hμv : ∑ i ∈ U, μ i • v i = 0 := by
      funext k
      rw [hcomp U μ k, hclass, hclass, sub_self, Pi.zero_apply]
    rw [← hμv]
    exact (convex_convexHull ℝ _).sum_mem
      (fun i hi => div_nonneg (hlam0 _ i) (by positivity)) hμ1
      fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  -- Carathéodory
  obtain ⟨κ, _, z, w, hz, hai, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hcard : Fintype.card κ ≤ r * (Module.finrank ℝ E + 1) + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self] at h2
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  have hzU : ∀ a, ∃ i ∈ U, v i = z a := fun a => by
    obtain ⟨i, hi, hiz⟩ := hz ⟨a, rfl⟩
    exact ⟨i, hi, hiz⟩
  choose g hgU hgz using hzU
  have hginj : Function.Injective g := fun a b h => hai.injective (by rw [← hgz, ← hgz, h])
  have hcomp' : ∀ (f : κ → ℝ) (k : Fin r),
      (∑ a, f a • v (g a)) k = ∑ a with col (g a) = k.castSucc, f a • y (g a) -
        ∑ a with col (g a) = Fin.last r, f a • y (g a) := by
    intro f k
    simp only [Finset.sum_apply, Pi.smul_apply, hv, smul_sub, sum_sub_distrib, smul_ite,
      smul_zero, sum_filter]
  set S' : Fin (r + 1) → Finset ι := fun j => (univ.image g).filter (col · = j) with hS'
  have hS'S : ∀ j, S' j ⊆ S j := by
    intro j i hi
    rw [← hUj j]
    simp only [hS', mem_filter, mem_image, mem_univ, true_and] at hi ⊢
    obtain ⟨⟨a, rfl⟩, hc⟩ := hi
    exact ⟨hgU a, hc⟩
  refine ⟨S', hS'S, ⟨fun i j hij => (hS.1 i j hij).mono (hS'S i) (hS'S j), ?_⟩, ?_⟩
  · -- the class sums of the reduced weights agree
    set a : Fin (r + 1) → E × ℝ := fun j => ∑ b with col (g b) = j, w b • y (g b) with ha
    have hz' : ∑ b, w b • v (g b) = 0 := by
      rw [← hwz]
      exact sum_congr rfl fun b _ => by rw [hgz]
    have heq : ∀ j, a j = a (Fin.last r) := by
      intro j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
      · have := congrFun hz' k
        rw [hcomp'] at this
        exact sub_eq_zero.1 this
      · rfl
    set q := (a (Fin.last r)).1
    set s := (a (Fin.last r)).2
    have hsum1 : ∑ j, (a j).2 = 1 := by
      rw [← hw1, ← sum_fiberwise univ (fun b => col (g b)) w]
      refine sum_congr rfl fun j _ => ?_
      simp [ha, hy, Prod.snd_sum]
    have hs : s = ((r : ℝ) + 1)⁻¹ := by
      rw [sum_congr rfl fun j _ => by rw [heq j]] at hsum1
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1
      push_cast at hsum1
      field_simp
      linarith
    have hs0 : 0 < s := by rw [hs]; positivity
    refine ⟨s⁻¹ • q, Set.mem_iInter.2 fun j => ?_⟩
    have hsdef : s = ∑ b with col (g b) = Fin.last r, w b := by
      simp [s, ha, hy, Prod.snd_sum]
    have hqdef : q = ∑ b with col (g b) = Fin.last r, w b • x (g b) := by
      simp [q, ha, hy, Prod.fst_sum]
    have hj1 : ∑ b with col (g b) = j, w b = s := by
      have := congrArg Prod.snd (heq j)
      rw [hsdef]
      simpa [ha, hy, Prod.snd_sum] using this
    have hjq : ∑ b with col (g b) = j, w b • x (g b) = q := by
      have := congrArg Prod.fst (heq j)
      rw [hqdef]
      simpa [ha, hy, Prod.fst_sum] using this
    have hmem := (convex_convexHull ℝ (x '' ↑(S' j))).sum_mem
      (t := univ.filter fun b => col (g b) = j) (w := fun b => w b / s) (z := fun b => x (g b))
      (fun b _ => div_nonneg (hw0 b).le hs0.le)
      (by rw [← sum_div, hj1, div_self hs0.ne'])
      (fun b hb => subset_convexHull ℝ _ ⟨g b, by
        simp only [hS', coe_filter, mem_image, mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨⟨b, rfl⟩, (mem_filter.1 hb).2⟩, rfl⟩)
    convert hmem using 1
    simp only [div_eq_inv_mul, mul_smul, ← smul_sum, hjq]
  · -- the number of points
    have h1 : ∑ j, #(S' j) = #(univ.image g) :=
      (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
    rw [h1, card_image_of_injective _ hginj, card_univ]
    simpa using hcard

end TopComb
