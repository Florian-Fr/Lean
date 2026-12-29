module

public import TopComb.TolerantTverberg.Dimension.BaseCone

/-!
# The estimate (B.4) for the intersection numbers of a cone map

At an `r`-fold point `x` of a balanced tuple the least coordinate of `x i` on `A i` is attained at
one vertex `w i`, which names the cone piece that contains the image. If two `r`-fold points have
the same pieces except for one index, their signs are opposite (`localSign_coneMap_eq_neg`). So
there are at most two `r`-fold points with given pieces for `i ≠ 0`, and together they contribute
`-1`, `0` or `1`. There are `(s + 1)^{r - 1}` choices of these pieces.

* `boundStmt`: the estimate (B.4).

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s : ℕ} {g : Fin (N + 1) → Fin e → ℝ} {a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ}

theorem card_colSet_of_isTuple (hr : 1 ≤ r) (hrs : r * s = (r - 1) * (e + 1))
    {A : Fin r → Finset (Fin (N + 1))} (hA : IsTuple (s + 1) A) :
    #(colSet (e + 1) A) = r * (e + 1) := by
  rw [card_colSet, prodDim_of_isTuple hA, hrs, ← Nat.succ_mul, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hr]

/-- **Opposite signs.** Let `x ≠ y` be `r`-fold points of a cone map on a balanced tuple, with
least coordinates attained at `w i` and `w' i` only. If `w i = w' i` for all `i ≠ i₀`, the signs of
`x` and `y` are opposite. -/
theorem localSign_coneMap_eq_neg (hr : 1 ≤ r) (hrs : r * s = (r - 1) * (e + 1))
    {A : Fin r → Finset (Fin (N + 1))} (hA : IsTuple (s + 1) A) {x y : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ interPts (coneMap s g a) A) (hy : y ∈ interPts (coneMap s g a) A)
    (hxo : ∀ i, x i ∈ openFace (A i)) (hyo : ∀ i, y i ∈ openFace (A i)) {w w' : Fin r → Fin (N + 1)}
    (hw : ∀ i, w i ∈ A i ∧ ∀ v ∈ A i, v ≠ w i → x i (w i) < x i v)
    (hw' : ∀ i, w' i ∈ A i ∧ ∀ v ∈ A i, v ≠ w' i → y i (w' i) < y i v)
    {i₀ : Fin r} (hww : ∀ i ≠ i₀, w' i = w i) (hxy : x ≠ y)
    (hsx : localSign (coneMap s g a) A x ≠ 0) (hsy : localSign (coneMap s g a) A y ≠ 0) :
    localSign (coneMap s g a) A y = - localSign (coneMap s g a) A x := by
  have hmin : ∀ i, ∀ v ∈ A i, x i (w i) ≤ x i v := fun i v hv => by
    by_cases h : v = w i
    · rw [h]
    · exact ((hw i).2 v hv h).le
  have hmin' : ∀ i, ∀ v ∈ A i, y i (w' i) ≤ y i v := fun i v hv => by
    by_cases h : v = w' i
    · rw [h]
    · exact ((hw' i).2 v hv h).le
  have hfx : ∀ i, pieceMap s g a (A i) (w i) (x i) = coneMap s g a (x i₀) := fun i => by
    rw [← coneMap_eq_pieceMap (hA.1 i) (hx.1 i) (hw i).1 (hmin i)]
    exact hx.2 i i₀
  have hfy : ∀ i, pieceMap s g a (A i) (w' i) (y i) = coneMap s g a (y i₀) := fun i => by
    rw [← coneMap_eq_pieceMap (hA.1 i) (hy.1 i) (hw' i).1 (hmin' i)]
    exact hy.2 i i₀
  refine localSign_eq_neg (card_colSet_of_isTuple hr hrs hA)
    (fun i => card_pos.1 (by rw [hA.1 i]; omega))
    (L := fun i => pieceMap s g a (A i) (w i)) (L' := fun i => pieceMap s g a (A i) (w' i))
    (fun i v hv => lineDeriv_coneMap (hA.1 i) (hxo i) (hw i).1 (hw i).2 hv)
    (fun i v hv => lineDeriv_coneMap (hA.1 i) (hyo i) (hw' i).1 (hw' i).2 hv)
    (i₀ := i₀) (fun i hi => by rw [hww i hi]) (b := coneVec s g a (A i₀)) (w := w i₀)
    (w' := w' i₀) (fun z => pieceMap_sub _ _ z) (u := fun i => x i - y i) (fun i v hv => ?_)
    (fun i => ?_) (fun h => hxy ?_) (q := coneMap s g a (x i₀) - coneMap s g a (y i₀))
    (t := y i₀ (w' i₀) - y i₀ (w i₀)) (fun i hi => ?_) ?_ ?_ ?_ hsx hsy
  · rw [Pi.sub_apply, eq_zero_of_mem_face (hx.1 i) hv, eq_zero_of_mem_face (hy.1 i) hv, sub_zero]
  · simp only [Pi.sub_apply, sum_sub_distrib, (hx.1 i).1.2, (hy.1 i).1.2, sub_self]
  · exact funext fun i => sub_eq_zero.1 (congrFun h i)
  · rw [map_sub, hfx, ← hww i hi, hfy]
  · rw [map_sub, hfx, ← hfy i₀, pieceMap_sub (w i₀) (w' i₀)]
    abel
  · exact sub_nonpos.2 (hmin' i₀ _ (hw i₀).1)
  · have := hmin i₀ _ (hw' i₀).1
    simp only [Pi.sub_apply]
    linarith

/-- Numbers `±1` that are pairwise opposite have a sum of absolute value at most `1`. -/
theorem abs_sum_le_one_of_pairwise_neg {X : Type*} (S : Finset X) (f : X → ℤ)
    (h1 : ∀ x ∈ S, f x = 1 ∨ f x = -1) (h2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f y = - f x) :
    |∑ x ∈ S, f x| ≤ 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rw [← add_sum_erase _ _ hx]
    rcases (S.erase x).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h, sum_empty, add_zero]
      rcases h1 x hx with h | h <;> simp [h]
    · have hyS := mem_of_mem_erase hy
      have hyx := ne_of_mem_erase hy
      have h3 : S.erase x = {y} := by
        refine eq_singleton_iff_unique_mem.2 ⟨hy, fun z hz => ?_⟩
        by_contra hzy
        have hzS := mem_of_mem_erase hz
        have e1 := h2 x hx y hyS hyx.symm
        have e2 := h2 x hx z hzS (ne_of_mem_erase hz).symm
        have e3 := h2 y hyS z hzS (Ne.symm hzy)
        rcases h1 x hx with h | h <;> omega
      rw [h3, sum_singleton, h2 x hx y hyS hyx.symm]
      simp

/-- **The estimate (B.4) of arXiv:2612.30206** for a cone map in general position. -/
theorem IsConeData.abs_interNum_le (hr : 1 ≤ r) (hrs : r * s = (r - 1) * (e + 1))
    (h : IsConeData r s g a) {A : Fin r → Finset (Fin (N + 1))} (hA : IsTuple (s + 1) A) :
    |interNum (coneMap s g a) A| ≤ (s + 1) ^ (r - 1) := by
  classical
  have hcell := isCell_of_isTuple hrs hA
  have hfin := h.isGPCont.finite A hcell
  have htr := h.isGPCont.transverse A hcell
  have hW : ∀ x : Fin r → Fin (N + 1) → ℝ, ∃ w : Fin r → Fin (N + 1),
      x ∈ interPts (coneMap s g a) A →
        ∀ i, w i ∈ A i ∧ ∀ v ∈ A i, v ≠ w i → x i (w i) < x i v := by
    intro x
    by_cases hx : x ∈ interPts (coneMap s g a) A
    · have := fun i => exists_min_of_isAffineNear (hA.1 i) (h.height_pos _ (hA.1 i))
        ((htr x hx).1 i).1 ((htr x hx).1 i).2
      choose w hw hw' using this
      exact ⟨w, fun _ i => ⟨hw i, hw' i⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose W hW using hW
  let i₀ : Fin r := ⟨0, hr⟩
  -- the pieces for `i ≠ i₀`
  let T : Finset (Fin r → Fin (N + 1)) := Fintype.piFinset fun i => if i = i₀ then {0} else A i
  let κ : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin (N + 1) := fun x i =>
    if i = i₀ then 0 else W x i
  have hT : #T = (s + 1) ^ (r - 1) := by
    rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i₀), prod_congr rfl fun i hi => by
      rw [ite_eq_right (ne_of_mem_erase hi), hA.1 i], prod_const, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    simp
  have hκ : ∀ x ∈ hfin.toFinset, κ x ∈ T := fun x hx => by
    refine Fintype.mem_piFinset.2 fun i => ?_
    by_cases hi : i = i₀
    · simp [κ, hi]
    · simp only [κ, hi, ite_false]
      exact (hW x (hfin.mem_toFinset.1 hx) i).1
  rw [interNum, finsum_mem_eq_finite_toFinset_sum _ hfin, ← sum_fiberwise_of_maps_to hκ]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans ?_)
  · refine abs_sum_le_one_of_pairwise_neg _ _ (fun x hx => ?_) fun x hx y hy hxy => ?_
    · exact localSign_eq_one_or (htr x (hfin.mem_toFinset.1 (mem_filter.1 hx).1)).2
    · obtain ⟨hx, hxt⟩ := mem_filter.1 hx
      obtain ⟨hy, hyt⟩ := mem_filter.1 hy
      have hx := hfin.mem_toFinset.1 hx
      have hy := hfin.mem_toFinset.1 hy
      refine localSign_coneMap_eq_neg hr hrs hA hx hy (fun i => ((htr x hx).1 i).1)
        (fun i => ((htr y hy).1 i).1) (hW x hx) (hW y hy) (i₀ := i₀) (fun i hi => ?_) hxy
        (htr x hx).2 (htr y hy).2
      have := congrFun (hyt.trans hxt.symm) i
      simpa only [κ, hi, ite_false] using this
  · rw [hT]
    simp

/-- The estimate (B.4), for `d = r k` with `r ≥ 2` and `k ≥ 3`. -/
theorem boundStmt {k : ℕ} (hr : 2 ≤ r) (_hk : 3 ≤ k) (he : r * k = e + 1) :
    BoundStmt r ((r - 1) * k) e := fun _ _ _ h _ hA => by
  have := h.abs_interNum_le (by omega) (by rw [← he]; ring) hA
  exact_mod_cast this

end TopComb.TolerantTverberg.Dimension
