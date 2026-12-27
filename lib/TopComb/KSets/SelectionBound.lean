module

public import TopComb.KSets.LevelBounds
public import TopComb.KSets.LovaszLemma
public import TopComb.Convex.SecondSelection
public import TopComb.Convex.SpannedHyperplanes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Halving facets and the second selection lemma

Let `n` points of `ℝ^(d+1)` be in general position. After a projection to `ℝ^d` the halving facets
become simplices with `d + 1` vertices. If there are many of them, then by the second selection
lemma in dimension `d` some point lies in many of these simplices, and since a point lies on the
boundary of few simplices, it lies in the interior of many of them. So a line meets the relative
interiors of many halving facets. By the Lovász lemma there are at most `C(n, d) / 2` such halving
facets, and this bounds the number of all halving facets.

## Main results

* `TopComb.KSets.maxHalvingFacets_le_of_selection`: **if the second selection lemma holds in
  dimension `d` with the exponent `s`, then `n` points in general position in `ℝ^(d+1)` have
  `O(n ^ (d + 1 - 1 / s))` halving facets**.
* `TopComb.KSets.exists_maxHalvingFacets_le`: in every dimension there are `O(n ^ (d - 1 / s))`
  halving facets for some natural number `s ≤ (2 d - 1) ^ d`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 11.3.3.
* I. Bárány, Z. Füredi, L. Lovász, *On the number of halving planes*, Combinatorica 10 (1990).
* N. Alon, I. Bárány, Z. Füredi, D. J. Kleitman, *Point selections and weak ε-nets for convex
  hulls*, Combin. Probab. Comput. 1 (1992).
-/

noncomputable section

open Module Finset EuclideanSpace Real TopComb.Vertical
open scoped Nat

namespace TopComb.KSets

variable {ι : Type*} {d : ℕ}

/-- The numbers of halving facets do not change under linear automorphisms. -/
private theorem ncard_halvingFacets_linearEquiv [Finite ι]
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : InGeneralPosition fun i => A (p i)) :
    (halvingFacets fun i => A (p i)).ncard = (halvingFacets p).ncard := by
  have h1 : ∀ q : ι → EuclideanSpace ℝ (Fin d), InGeneralPosition q →
      (∀ k, Nat.card ι ≠ 2 * k + d) → (halvingFacets q).ncard = 0 := fun q hq h => by
    refine (Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_iff_forall_notMem.2 fun T hT => ?_)
    obtain ⟨k, hk⟩ := exists_of_mem_halvingFacets hq hT
    exact h k hk
  by_cases h : ∃ k, Nat.card ι = 2 * k + d
  · obtain ⟨k, hk⟩ := h
    have h2 := two_mul_ncard_halvingFacets hA hk
    have h3 := two_mul_ncard_halvingFacets hp hk
    have h4 := ncard_kFacets_affineEquiv A.toAffineEquiv p k
    have h5 : (kFacets (fun i => A (p i)) k).ncard = (kFacets p k).ncard := h4
    omega
  · rw [h1 _ hA (not_exists.1 h), h1 _ hp (not_exists.1 h)]

/-- **Vertical lines and projected halving facets**: if the projections of `n` points of `ℝ^(d+1)`
to `ℝ^d` are also in general position, then every point of `ℝ^d` lies in the interiors of the
projections of at most `n ^ d` halving facets. -/
theorem ncard_mem_interior_projection_le [Finite ι] {p : ι → EuclideanSpace ℝ (Fin (d + 1))}
    (hp : InGeneralPosition p) (hp' : InGeneralPosition fun i => (splitLast d (p i)).1)
    (a : EuclideanSpace ℝ (Fin d)) :
    {T ∈ halvingFacets p | a ∈ interior (convexHull ℝ ((fun i => (splitLast d (p i)).1) ''
      (T : Set ι)))}.ncard ≤ Nat.card ι ^ d := by
  classical
  have hcard : ∀ T ∈ halvingFacets p, #T = d + 1 := fun T hT =>
    hT.1.trans finrank_euclideanSpace_fin
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [pow_zero]
    exact (Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _)).trans
      (ncard_halvingFacets_le_one le_rfl hp)
  have hup : splitLast d (up d) = (0, 1) := by
    refine Prod.ext ?_ (by simp [splitLast_apply])
    ext i
    simp [splitLast_apply, Fin.castSucc_ne_last]
  -- no halving facet is vertical
  have hv : ∀ T ∈ halvingFacets p, up d ∉ vectorSpan ℝ (p '' T) := by
    intro T hT h
    have h1 : p '' T = Set.range fun i : T => p i := by
      ext x
      simp
    rw [h1, mem_vectorSpan_iff_eq_weightedVSub] at h
    obtain ⟨s, w, hw, h⟩ := h
    rw [weightedVSub_eq_linear_combination _ hw] at h
    have h2 := affineIndependent_iff.1 (hp' T (hcard T hT).le) s w hw (by
      have h3 := congrArg (fun x => (splitLast d x).1) h
      simp only [hup, map_sum, map_smul, Prod.fst_sum, Prod.smul_fst] at h3
      exact h3.symm)
    have h3 : up d = 0 := h.trans (Finset.sum_eq_zero fun i hi => by rw [h2 i hi, zero_smul])
    have h4 := congrArg Prod.snd hup
    rw [h3, map_zero] at h4
    exact zero_ne_one h4
  have h1 := two_mul_ncard_halvingFacets_line_le (by omega) hp ((splitLast d).symm (a, 0)) hv
  rw [Nat.add_sub_cancel] at h1
  have h2 := Nat.choose_le_pow (Nat.card ι) d
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    ((Nat.le_mul_of_pos_left _ two_pos).trans (h1.trans h2))
  rintro T ⟨hT, haT⟩
  -- positive barycentric coordinates
  have hr : Set.range (fun i : T => (splitLast d (p i)).1) =
      (fun i => (splitLast d (p i)).1) '' (T : Set ι) := by
    ext x
    simp
  have hind := hp' T (hcard T hT).le
  let b : AffineBasis T ℝ (EuclideanSpace ℝ (Fin d)) := ⟨fun i => (splitLast d (p i)).1, hind,
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by
      rw [Fintype.card_coe, hcard T hT, finrank_euclideanSpace_fin])⟩
  have hb : ∀ i : T, b i = (splitLast d (p i)).1 := fun _ => rfl
  rw [← hr, show (fun i : T => (splitLast d (p i)).1) = b from rfl, b.interior_convexHull] at haT
  have h3 : a = ∑ i, b.coord i a • (splitLast d (p i)).1 := by
    conv_lhs => rw [← b.linear_combination_coord_eq_self a]
    rfl
  let w : ι → ℝ := fun i => if h : i ∈ T then b.coord ⟨i, h⟩ a else 0
  have hw : ∀ i : T, w i = b.coord i a := fun i => by simp [w]
  refine ⟨hT, ∑ i ∈ T, w i * (splitLast d (p i)).2, w, fun i hi => ?_, ?_, ?_⟩
  · rw [hw ⟨i, hi⟩]
    exact haT ⟨i, hi⟩
  · rw [← sum_coe_sort T]
    simp only [hw]
    exact b.sum_coord_apply_eq_one a
  · apply (splitLast d).injective
    rw [map_add, map_smul, LinearEquiv.apply_symm_apply, hup, map_sum]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_sum, ← sum_coe_sort T]
      simp only [map_smul, Prod.smul_fst, hw]
      exact h3
    · rw [Prod.snd_add, Prod.smul_snd, zero_add, Prod.snd_sum, smul_eq_mul, mul_one]
      simp only [map_smul, Prod.smul_snd, smul_eq_mul]

/-- The constant in `maxHalvingFacets_le_of_selection`. -/
def selectionBoundConstant (d : ℕ) (c : ℝ) : ℝ :=
  (d + 1) * ((d + 1)! * (d + 1 : ℝ) ^ (d + 1)) / c

/-- If `c α ^ s N ≤ (d + 1) n ^ d` for `α = m / N` and `N = C(n, d + 1)`, then
`m = O(n ^ (d + 1 - 1 / s))`. -/
private theorem le_of_mul_rpow_le {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {m n : ℕ} (hn : d + 1 ≤ n)
    (h1 : c * ((m : ℝ) / n.choose (d + 1)) ^ s * n.choose (d + 1) ≤ (d + 1) * (n : ℝ) ^ d) :
    (m : ℝ) ≤ selectionBoundConstant d c ^ (1 / s) * (n : ℝ) ^ ((d : ℝ) + 1 - 1 / s) := by
  set K := selectionBoundConstant d c with hK
  have hK0 : 0 < K := by
    rw [hK, selectionBoundConstant]
    positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_pos d).trans_le hn
  have hN : (0 : ℝ) < n.choose (d + 1) := by exact_mod_cast Nat.choose_pos hn
  have hN2 : (n.choose (d + 1) : ℝ) ≤ (n : ℝ) ^ (d + 1) := by
    exact_mod_cast Nat.choose_le_pow n (d + 1)
  -- `n ^ (d + 1) ≤ (d + 1)! (d + 1) ^ (d + 1) N`
  have hN1 : (n : ℝ) ^ (d + 1) ≤ (d + 1)! * (d + 1 : ℝ) ^ (d + 1) * n.choose (d + 1) := by
    have h1 : n ≤ (d + 1) * (n + 1 - (d + 1)) := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show d + 1 + e + 1 - (d + 1) = e + 1 by omega]
      nlinarith
    have h2 := Nat.pow_sub_le_descFactorial n (d + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
    have h3 : n ^ (d + 1) ≤ (d + 1) ^ (d + 1) * ((d + 1)! * n.choose (d + 1)) :=
      (Nat.pow_le_pow_left h1 _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ h2)
    calc (n : ℝ) ^ (d + 1) ≤ (d + 1 : ℝ) ^ (d + 1) * ((d + 1)! * n.choose (d + 1)) := by
          exact_mod_cast h3
      _ = _ := by ring
  generalize (n.choose (d + 1) : ℝ) = N at *
  set α : ℝ := m / N with hα
  have hα0 : 0 ≤ α := by positivity
  have h2 : α ^ s ≤ K / n := by
    rw [le_div_iff₀ hn0]
    have h3 : c * α ^ s * (n : ℝ) ^ (d + 1) ≤
        (d + 1) * (n : ℝ) ^ d * ((d + 1)! * (d + 1 : ℝ) ^ (d + 1)) := by
      calc c * α ^ s * (n : ℝ) ^ (d + 1) ≤
            c * α ^ s * ((d + 1)! * (d + 1 : ℝ) ^ (d + 1) * N) :=
            mul_le_mul_of_nonneg_left hN1 (by positivity)
        _ = c * α ^ s * N * ((d + 1)! * (d + 1 : ℝ) ^ (d + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [hK, selectionBoundConstant, le_div_iff₀ hc]
    refine le_of_mul_le_mul_right ?_ (pow_pos hn0 d)
    calc _ = c * α ^ s * (n : ℝ) ^ (d + 1) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have h3 : α ≤ (K / n) ^ (1 / s) := by
    calc α = (α ^ s) ^ (1 / s) := by rw [← rpow_mul hα0, mul_one_div_cancel hs.ne', rpow_one]
      _ ≤ _ := rpow_le_rpow (by positivity) h2 (by positivity)
  calc (m : ℝ) = α * N := (div_mul_cancel₀ _ hN.ne').symm
    _ ≤ (K / n) ^ (1 / s) * (n : ℝ) ^ (d + 1) := mul_le_mul h3 hN2 hN.le (by positivity)
    _ = _ := by
      rw [div_rpow hK0.le hn0.le, rpow_sub hn0, rpow_add hn0, rpow_natCast, rpow_one, pow_succ]
      ring

/-- The bound for simplices that contain a point on the boundary, for points of `ℝ^d`. -/
private theorem ncard_mem_convexHull_le {n : ℕ} {q : Fin n → EuclideanSpace ℝ (Fin d)}
    (hq : InGeneralPosition q) {F : Finset (Finset (Fin n))} (hF : ∀ S ∈ F, #S = d + 1)
    (a : EuclideanSpace ℝ (Fin d)) :
    {S | S ∈ F ∧ a ∈ convexHull ℝ (q '' (S : Set (Fin n)))}.ncard ≤
      {S | S ∈ F ∧ a ∈ interior (convexHull ℝ (q '' (S : Set (Fin n))))}.ncard + d * n ^ d := by
  have h2 := ncard_mem_convexHull_le_add (d := d) (p := q) (F := F)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) hq hF a
  rwa [Fintype.card_fin] at h2

/-- The bound for `n` points in good coordinates. -/
private theorem ncard_halvingFacets_le_of_selection {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin (d + 1))} (hp : InGeneralPosition p)
    (hp' : InGeneralPosition fun i => (splitLast d (p i)).1)
    (h : ∀ F : Finset (Finset (Fin n)), (∀ S ∈ F, #S = d + 1) →
      ∀ α : ℝ, 0 ≤ α → (#F : ℝ) = α * n.choose (d + 1) →
      ∃ a : EuclideanSpace ℝ (Fin d), c * α ^ s * n.choose (d + 1) ≤ {S | S ∈ F ∧
        a ∈ convexHull ℝ ((fun i => (splitLast d (p i)).1) '' (S : Set (Fin n)))}.ncard) :
    ((halvingFacets p).ncard : ℝ) ≤
      selectionBoundConstant d c ^ (1 / s) * (n : ℝ) ^ ((d : ℝ) + 1 - 1 / s) := by
  classical
  obtain ⟨F, hFp⟩ : ∃ F : Finset (Finset (Fin n)), (F : Set (Finset (Fin n))) = halvingFacets p :=
    ⟨_, (Set.toFinite (halvingFacets p)).coe_toFinset⟩
  have hmem : ∀ T, T ∈ F ↔ T ∈ halvingFacets p := fun T => by rw [← hFp, mem_coe]
  have hF : ∀ T ∈ F, #T = d + 1 := fun T hT =>
    ((hmem T).1 hT).1.trans finrank_euclideanSpace_fin
  rw [← hFp, Set.ncard_coe_finset]
  rcases lt_or_ge n (d + 1) with hn | hn
  · -- there are too few points
    have h0 : F = ∅ := eq_empty_iff_forall_notMem.2 fun T hT => by
      have h1 := card_le_univ T
      rw [hF T hT, Fintype.card_fin] at h1
      omega
    rw [h0, card_empty, Nat.cast_zero]
    have : 0 < selectionBoundConstant d c := by
      rw [selectionBoundConstant]
      positivity
    positivity
  have hN : (0 : ℝ) < n.choose (d + 1) := by exact_mod_cast Nat.choose_pos hn
  obtain ⟨a, ha⟩ := h F hF (#F / n.choose (d + 1)) (by positivity)
    (by rw [div_mul_cancel₀ _ hN.ne'])
  -- the point lies in at most `(d + 1) n ^ d` of the simplices
  refine le_of_mul_rpow_le hs hc hn (ha.trans ?_)
  have h2 := ncard_mem_convexHull_le hp' hF a
  have h3 := ncard_mem_interior_projection_le hp hp' a
  simp only [hmem] at h2 ⊢
  rw [Nat.card_fin] at h3
  calc _ ≤ ((n ^ d + d * n ^ d : ℕ) : ℝ) := Nat.cast_le.2 (h2.trans (Nat.add_le_add_right h3 _))
    _ = _ := by push_cast; ring

/-- **Halving facets from the second selection lemma.** Suppose that the second selection lemma
holds in `ℝ^d` for points in general position with the constant `c > 0` and the exponent `s > 0`:
for `n` points and `α C(n, d + 1)` of the simplices with `d + 1` vertices some point lies in at
least `c α ^ s C(n, d + 1)` of these simplices. Then `n` points in general position in `ℝ^(d+1)`
have at most `C n ^ (d + 1 - 1 / s)` halving facets, where `C` depends only on `d`, `c`
and `s`. -/
theorem maxHalvingFacets_le_of_selection {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (h : ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin d)), InGeneralPosition p →
      ∀ F : Finset (Finset (Fin n)), (∀ S ∈ F, #S = d + 1) →
      ∀ α : ℝ, 0 ≤ α → (#F : ℝ) = α * n.choose (d + 1) →
      ∃ a : EuclideanSpace ℝ (Fin d), c * α ^ s * n.choose (d + 1) ≤
        {S | S ∈ F ∧ a ∈ convexHull ℝ (p '' (S : Set (Fin n)))}.ncard) (n : ℕ) :
    (maxHalvingFacets (d + 1) n : ℝ) ≤
      selectionBoundConstant d c ^ (1 / s) * (n : ℝ) ^ ((d : ℝ) + 1 - 1 / s) := by
  obtain ⟨p, hp, hmax⟩ := exists_ncard_halvingFacets_eq (d + 1) n
  obtain ⟨A, h1, h2⟩ := exists_linearEquiv_inGeneralPosition hp
  rw [← hmax, ← ncard_halvingFacets_linearEquiv hp A h1]
  exact ncard_halvingFacets_le_of_selection hs hc h1 h2 (h n _ h2)

/-- **Halving facets in every dimension**: for `d ≥ 1` there are a natural number `s ≥ 1`, at most
`(2 d - 1) ^ d`, and a constant `C`, such that any `n` points in general position in `ℝ^d` have at
most `C n ^ (d - 1 / s)` halving facets. -/
theorem exists_maxHalvingFacets_le {d : ℕ} (hd : 0 < d) : ∃ s : ℕ, 0 < s ∧ s ≤ (2 * d - 1) ^ d ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n, (maxHalvingFacets d n : ℝ) ≤ C * (n : ℝ) ^ ((d : ℝ) - 1 / s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨c, hc, s, hs, hs', h⟩ := exists_second_selection.{0, 0} d
  refine ⟨s, hs, by rwa [show 2 * (d + 1) - 1 = 2 * d + 1 by omega],
    selectionBoundConstant d c ^ (1 / (s : ℝ)), ?_, fun n => ?_⟩
  · refine rpow_pos_of_pos ?_ _
    rw [selectionBoundConstant]
    positivity
  · rw [Nat.cast_add_one]
    refine maxHalvingFacets_le_of_selection (Nat.cast_pos.2 hs) hc (fun n p _ F hF α hα h1 => ?_) n
    simpa using h finrank_euclideanSpace_fin p F hF α hα (by simpa using h1.ge)

end TopComb.KSets
