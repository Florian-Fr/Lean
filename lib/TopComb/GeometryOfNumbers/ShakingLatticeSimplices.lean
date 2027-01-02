module

public import TopComb.GeometryOfNumbers.LatticeSimplices

/-!
# Convex bodies that are shaken to lattice simplices

Let `K` be a compact convex set in `ℝ^n` such that `shake i K` is a multiple `m ≥ 1` of a unimodular
lattice simplex with integer vertices. If `K` and `shake i K` have the same number of integer
points, then `K` is a simplex of the same kind, the image of `shake i K` under an integral shear.

* `LatticeSimplex.shear`: the image of a lattice simplex under a shear in the direction `i`;
* `LatticeSimplex.height_shear`: the affine functions of the image;
* `LatticeSimplex.exists_int_coordFiber`: the intersections of `K` with the lines in the direction
  `i` through integer points start at integer points;
* `LatticeSimplex.exists_of_shake`: **the reversal of a shaking**.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Lemma 6.2.
-/

@[expose] public section

open Finset Function

namespace TopComb.GeometryOfNumbers

namespace LatticeSimplex

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {m : ℕ}

/-- The image of a lattice simplex under the shear `x ↦ x + (∑ k, g k * x k + c) e_i`, where
`g k = ∑ q, coef q k * h q` and `c = a + ∑ q, const q * h q`, for an integer `a` and integers `h q`
with `g i = 0`. It moves the vertex `v_q` by `(a + m * h q) e_i`. -/
def shear (D : LatticeSimplex κ ι m) (i : ι) (a : ℤ) (h : κ → ℤ)
    (hi : ∑ q, D.coef q i * h q = 0) : LatticeSimplex κ ι m :=
  let g : ι → ℤ := fun k => ∑ q, D.coef q k * h q
  let c : ℤ := a + ∑ q, D.const q * h q
  have hv (p : κ) : ∑ k, g k * D.vertex p k + c = a + m * h p := by
    have h1 : ∑ k, g k * D.vertex p k = ∑ q, h q * ∑ k, D.coef q k * D.vertex p k := by
      simp only [g, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun k _ => by ring
    have h2 : ∑ q, h q * ∑ k, D.coef q k * D.vertex p k + ∑ q, D.const q * h q =
        ∑ q, h q * if q = p then (m : ℤ) else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun q _ => by rw [← D.eval_vertex q p]; ring
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at h2
    rw [h1]
    simp only [c]
    linarith
  { vertex := fun q k => D.vertex q k + if k = i then a + m * h q else 0
    coef := fun q k => D.coef q k - D.coef q i * g k
    const := fun q => D.const q - D.coef q i * c
    sum_coef := fun k => by rw [sum_sub_distrib, ← sum_mul, D.sum_coef, D.sum_coef]; simp
    sum_const := by rw [sum_sub_distrib, ← sum_mul, D.sum_coef, D.sum_const]; simp
    sum_coef_mul := fun k l => by
      have h1 : ∑ q, (D.coef q k - D.coef q i * g k) * (D.vertex q l +
          if l = i then a + m * h q else 0) = ∑ q, D.coef q k * D.vertex q l -
            g k * ∑ q, D.coef q i * D.vertex q l +
            (if l = i then 1 else 0) * (a * ∑ q, D.coef q k + m * ∑ q, D.coef q k * h q -
              g k * (a * ∑ q, D.coef q i + m * ∑ q, D.coef q i * h q)) := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [h1, D.sum_coef_mul, D.sum_coef_mul, D.sum_coef, D.sum_coef, hi,
        show ∑ q, D.coef q k * h q = g k from rfl]
      by_cases hl : l = i
      · subst hl; simp; ring
      · simp [hl, Ne.symm hl]
    sum_const_mul := fun l => by
      have h1 : ∑ q, (D.const q - D.coef q i * c) * (D.vertex q l +
          if l = i then a + m * h q else 0) = ∑ q, D.const q * D.vertex q l -
            c * ∑ q, D.coef q i * D.vertex q l +
            (if l = i then 1 else 0) * (a * ∑ q, D.const q + m * ∑ q, D.const q * h q -
              c * (a * ∑ q, D.coef q i + m * ∑ q, D.coef q i * h q)) := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [h1, D.sum_const_mul, D.sum_coef_mul, D.sum_coef, D.sum_const, hi]
      by_cases hl : l = i
      · subst hl; simp [c]; ring
      · simp [hl, Ne.symm hl]
    eval_vertex := fun q p => by
      have h1 : ∑ k, (D.coef q k - D.coef q i * g k) * (D.vertex p k +
          if k = i then a + m * h p else 0) + (D.const q - D.coef q i * c) =
            (∑ k, D.coef q k * D.vertex p k + D.const q) -
            D.coef q i * (∑ k, g k * D.vertex p k + c) +
            (a + m * h p) * (D.coef q i - D.coef q i * g i) := by
        have h2 (k : ι) : (D.coef q k - D.coef q i * g k) * (D.vertex p k +
            if k = i then a + m * h p else 0) = D.coef q k * D.vertex p k -
              D.coef q i * (g k * D.vertex p k) +
              if k = i then (a + m * h p) * (D.coef q k - D.coef q i * g k) else 0 := by
          split_ifs <;> ring
        rw [sum_congr rfl fun k _ => h2 k, sum_add_distrib, sum_sub_distrib, ← mul_sum,
          sum_ite_eq' univ i]
        simp only [mem_univ, ite_true]
        ring
      have h3 : g i = 0 := hi
      rw [h1, D.eval_vertex, hv, h3]
      ring
    dvd_sub := fun q p k => by
      obtain ⟨u, hu⟩ := D.dvd_sub q p k
      split_ifs
      · exact ⟨u + h q - h p, by linear_combination hu⟩
      · exact ⟨u, by linear_combination hu⟩ }

/-- The function `∑ k, g k * x k + c` of a shear. -/
def shearAmount (D : LatticeSimplex κ ι m) (a : ℤ) (h : κ → ℤ) (x : ι → ℝ) : ℝ :=
  ∑ k, ((∑ q, D.coef q k * h q : ℤ) : ℝ) * x k + ((a + ∑ q, D.const q * h q : ℤ) : ℝ)

theorem height_shear (D : LatticeSimplex κ ι m) (i : ι) (a : ℤ) (h : κ → ℤ)
    (hi : ∑ q, D.coef q i * h q = 0) (q : κ) (x : ι → ℝ) :
    (D.shear i a h hi).height q x = D.height q x - D.coef q i * D.shearAmount a h x := by
  have h1 (k : ι) : (((D.coef q k - D.coef q i * ∑ p, D.coef p k * h p : ℤ)) : ℝ) * x k =
      D.coef q k * x k - D.coef q i * (((∑ p, D.coef p k * h p : ℤ) : ℝ) * x k) := by
    push_cast; ring
  change ∑ k, (((D.coef q k - D.coef q i * ∑ p, D.coef p k * h p : ℤ)) : ℝ) * x k +
    ((D.const q - D.coef q i * (a + ∑ p, D.const p * h p) : ℤ) : ℝ) = _
  rw [sum_congr rfl fun k _ => h1 k, sum_sub_distrib, ← mul_sum, height, shearAmount]
  push_cast
  ring

theorem shearAmount_update (D : LatticeSimplex κ ι m) {i : ι} (a : ℤ) {h : κ → ℤ}
    (hi : ∑ q, D.coef q i * h q = 0) (x : ι → ℝ) (t : ℝ) :
    D.shearAmount a h (update x i t) = D.shearAmount a h x := by
  rw [shearAmount, shearAmount]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst hk; rw [hi]; simp
  · rw [update_of_ne hk]

section Shake

variable (D : LatticeSimplex κ ι m) {i : ι} {K : Set (ι → ℝ)}

/-- The fibres of the simplex in a direction as in `exists_direction`. -/
theorem coordFiber_carrier {r s : κ} (hr : D.coef r i = 1) (hs : D.coef s i = -1)
    (h0 : ∀ q, q ≠ r → q ≠ s → D.coef q i = 0) {x : ι → ℝ} (hx : x ∈ D.carrier)
    (hxr : D.height r x = 0) (hxi : x i = 0) :
    coordFiber i D.carrier x = Set.Icc 0 (D.height s x) := by
  ext t
  rw [mem_coordFiber]
  constructor
  · intro h
    have h1 := h r
    have h2 := h s
    rw [height_update, hxi, sub_zero, hr, hxr] at h1
    rw [height_update, hxi, sub_zero, hs] at h2
    push_cast at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ q
    rw [height_update, hxi, sub_zero]
    by_cases hqr : q = r
    · rw [hqr, hr, hxr]; push_cast; linarith
    · by_cases hqs : q = s
      · rw [hqs, hs]; push_cast; linarith
      · rw [h0 q hqr hqs]; simpa using hx q

/-- The fibre of `K` over a point of the base of `shake i K`. -/
theorem exists_coordFiber (hc : IsCompact K) (hK : Convex ℝ K) (hP : shake i K = D.carrier)
    {x : ι → ℝ} {L : ℝ} (hL : 0 ≤ L) (h : coordFiber i D.carrier x = Set.Icc 0 L) :
    ∃ a, coordFiber i K x = Set.Icc a (a + L) := by
  rcases coordFiber_cases hc hK i x with ⟨_, h1⟩ | ⟨a, b, hab, h1, h2⟩
  · rw [hP, h] at h1
    exact absurd h1 (Set.nonempty_Icc.2 hL).ne_empty
  · rw [hP, h] at h2
    have h3 := ((Set.Icc_eq_Icc_iff hL).1 h2).2
    exact ⟨a, by rw [h1, h3]; congr 1; ring⟩

/-- If `K` and `shake i K` have the same number of integer points, then the fibres of `K` over
integer points start at integers if their lengths are integers. -/
theorem exists_int_coordFiber (hc : IsCompact K) (hK : Convex ℝ K) (hP : shake i K = D.carrier)
    (hcard : (integerPoints K).ncard = (integerPoints (shake i K)).ncard) {z : ι → ℤ} {L : ℕ}
    (h : coordFiber i D.carrier (fun k => z k) = Set.Icc 0 (L : ℝ)) :
    ∃ a : ℤ, coordFiber i K (fun k => z k) = Set.Icc (a : ℝ) (a + L) := by
  obtain ⟨a, ha⟩ := D.exists_coordFiber hc hK hP (Nat.cast_nonneg L) h
  have h1 := ncard_coordFiber_eq_of_ncard_eq hc hK hcard z
  rw [hP, h, ha] at h1
  obtain ⟨k, rfl⟩ := exists_int_eq_of_ncard_eq (a := a) (b := a + L) (m := L) (by ring)
    (by rw [add_sub_cancel_left]; exact h1)
  exact ⟨k, ha⟩

/-- **The reversal of a shaking.** Let `K` be a compact convex set such that `shake i K` is a
multiple `m ≥ 1` of a unimodular lattice simplex. If both sets have the same number of integer
points, then `K` is a multiple `m` of a unimodular lattice simplex. -/
theorem exists_of_shake (hm : 0 < m) (hc : IsCompact K) (hK : Convex ℝ K)
    (hP : shake i K = D.carrier)
    (hcard : (integerPoints K).ncard = (integerPoints (shake i K)).ncard) :
    ∃ D' : LatticeSimplex κ ι m, K = D'.carrier := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨r, s, hrs, hr, hs, h0, hv, hvr⟩ := D.exists_direction hm
    (by rw [← hP]; exact isDownClosed_shake hK)
  -- the function of `r` is the `i`-th coordinate
  have hxr (x : ι → ℝ) : D.height r x = x i := by
    have h1 := D.sum_height_mul x i
    rw [sum_eq_single (f := fun q => D.height q x * D.realVertex q i) r
      (fun q _ hq => by rw [realVertex, hv q hq]; simp) fun h => absurd (mem_univ r) h,
      realVertex, hvr] at h1
    push_cast at h1
    exact mul_right_cancel₀ hm'.ne' (h1.trans (mul_comm _ _))
  have hfib (x : ι → ℝ) (hx : x ∈ D.carrier) (hxi : x i = 0) :
      coordFiber i D.carrier x = Set.Icc 0 (D.height s x) :=
    D.coordFiber_carrier hr hs h0 hx ((hxr x).trans hxi) hxi
  have hmem {x : ι → ℝ} {t : ℝ} : t ∈ coordFiber i K x ↔ update x i t ∈ K := mem_coordFiber
  -- the fibre over the vertex `s`
  obtain ⟨a, ha⟩ := D.exists_int_coordFiber hc hK hP hcard (z := D.vertex s) (L := m) (by
    have h1 := hfib _ (D.realVertex_mem s) (by rw [realVertex, hv s hrs.symm]; simp)
    rwa [height_realVertex, ite_eq_left rfl] at h1)
  have hs1 : update (D.realVertex s) i a ∈ K := hmem.1 (by
    change _ ∈ coordFiber i K fun k => (D.vertex s k : ℝ)
    rw [ha]; exact ⟨le_rfl, by linarith⟩)
  have hs2 : update (D.realVertex s) i (a + m) ∈ K := hmem.1 (by
    change _ ∈ coordFiber i K fun k => (D.vertex s k : ℝ)
    rw [ha]; exact ⟨by linarith, le_rfl⟩)
  -- the fibres over the other vertices
  have hq (q : κ) : ∃ h : ℤ, ((q = r ∨ q = s) → h = 0) ∧
      (q ≠ r → update (D.realVertex q) i ((a + m * h : ℤ) : ℝ) ∈ K) := by
    by_cases hqr : q = r
    · exact ⟨0, fun _ => rfl, fun h => absurd hqr h⟩
    by_cases hqs : q = s
    · exact ⟨0, fun _ => rfl, fun _ => by rw [hqs]; simpa using hs1⟩
    obtain ⟨b, hb⟩ := D.exists_int_coordFiber hc hK hP hcard (z := D.vertex q) (L := 0) (by
      have h1 := hfib _ (D.realVertex_mem q) (by rw [realVertex, hv q hqr]; simp)
      rw [height_realVertex, ite_eq_right (Ne.symm hqs)] at h1
      rw [Nat.cast_zero]; exact h1)
    have hb1 : update (D.realVertex q) i b ∈ K := hmem.1 (by
      change _ ∈ coordFiber i K fun k => (D.vertex q k : ℝ)
      rw [hb]; simp)
    choose u hu using D.dvd_sub q s
    -- the integer point that divides the edge from `s` to `q` in the ratio `1 : m - 1`
    let w : ι → ℤ := fun k => D.vertex s k + u k
    have hw (k : ι) : (m : ℝ) * w k = (m - 1) * D.realVertex s k + D.realVertex q k := by
      have h1 : (D.vertex q k : ℝ) - D.vertex s k = m * u k := by exact_mod_cast hu k
      simp only [w, realVertex]; push_cast
      linear_combination -h1
    have hwh (p : κ) : (m : ℝ) * D.height p (fun k => w k) =
        (m - 1) * D.height p (D.realVertex s) + D.height p (D.realVertex q) := by
      simp only [height, mul_add, mul_sum]
      rw [add_add_add_comm, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun k _ => ?_
        linear_combination (D.coef p k : ℝ) * hw k
      · ring
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hwi : (w i : ℝ) = 0 := by
      have h1 := hw i
      rw [realVertex, realVertex, hv s hrs.symm, hv q hqr] at h1
      simpa [hm'.ne'] using h1
    have hwmem : (fun k => (w k : ℝ)) ∈ D.carrier := fun p => by
      refine nonneg_of_mul_nonneg_right ?_ hm'
      rw [hwh]
      exact add_nonneg (mul_nonneg (by linarith) (D.realVertex_mem s p)) (D.realVertex_mem q p)
    have hws : D.height s (fun k => w k) = ((m - 1 : ℕ) : ℝ) := by
      have h1 := hwh s
      rw [height_realVertex, height_realVertex, ite_eq_left rfl, ite_eq_right (Ne.symm hqs)] at h1
      rw [Nat.cast_sub hm, Nat.cast_one]
      refine mul_left_cancel₀ hm'.ne' (h1.trans ?_)
      ring
    obtain ⟨e, he⟩ := D.exists_int_coordFiber hc hK hP hcard (z := w) (L := m - 1)
      (by rw [← hws]; exact hfib _ hwmem hwi)
    have hcomb (t : ℝ) (ht : update (D.realVertex s) i t ∈ K) :
        (e : ℝ) * m ≤ (m - 1) * t + b ∧ (m - 1) * t + b ≤ (e + (m - 1)) * m := by
      have h1 := hK ht hb1 (a := (m - 1) / m) (b := 1 / m) (div_nonneg (by linarith) hm'.le)
        (by positivity) (by field_simp; ring)
      have h2 : ((m - 1) * t + b) / m ∈ coordFiber i K fun k => (w k : ℝ) := hmem.2 (by
        convert h1 using 1
        ext k
        by_cases hk : k = i
        · subst hk; simp; ring
        · simp only [update_of_ne hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h3 := hw k
          field_simp
          linear_combination h3)
      rw [he, Nat.cast_sub hm, Nat.cast_one] at h2
      exact ⟨(le_div_iff₀ hm').1 h2.1, (div_le_iff₀ hm').1 h2.2⟩
    have h1 := (hcomb a hs1).1
    have h2 := (hcomb (a + m) hs2).2
    have h3 : (e : ℝ) * m = (m - 1) * a + b := le_antisymm h1 (by linarith)
    have h4 : b = a + m * (e - a) := by
      have h5 : (b : ℝ) = ((a + m * (e - a) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h5
    exact ⟨e - a, fun h => absurd h (by simp [hqr, hqs]), fun _ => by rw [← h4]; exact hb1⟩
  choose h hh0 hhK using hq
  have hhi : ∑ q, D.coef q i * h q = 0 := sum_eq_zero fun q _ => by
    by_cases hq : q = r ∨ q = s
    · rw [hh0 q hq, mul_zero]
    · rw [not_or] at hq
      rw [h0 q hq.1 hq.2, zero_mul]
  let D' := D.shear i a h hhi
  have hD' : D'.carrier ⊆ K := by
    refine D'.carrier_subset hm hK fun q => ?_
    have hD (k : ι) : D'.realVertex q k =
        D.realVertex q k + if k = i then (a + m * h q : ℝ) else 0 := by
      change ((D.vertex q k + if k = i then a + m * h q else 0 : ℤ) : ℝ) = _
      rw [realVertex]; split_ifs <;> push_cast <;> ring
    by_cases hqr : q = r
    · subst hqr
      convert hs2 using 1
      ext k
      have h1 : D.vertex q k - D.vertex s k = if i = k then (m : ℤ) else 0 := by
        rw [← D.sum_coef_mul i k, ← add_sum_erase _ _ (mem_univ q),
          ← add_sum_erase _ _ (mem_erase.2 ⟨hrs.symm, mem_univ s⟩), sum_eq_zero fun p hp => ?_]
        · rw [hr, hs]; ring
        · rw [h0 p (ne_of_mem_erase (mem_of_mem_erase hp)) (ne_of_mem_erase hp), zero_mul]
      rw [hD, hh0 q (Or.inl rfl)]
      by_cases hk : k = i
      · subst hk
        simp [realVertex, hvr]
        ring
      · rw [update_of_ne hk, ite_eq_right hk, add_zero]
        rw [ite_eq_right (Ne.symm hk), sub_eq_zero] at h1
        rw [realVertex, realVertex, h1]
    · convert hhK q hqr using 1
      ext k
      rw [hD]
      by_cases hk : k = i
      · subst hk; rw [realVertex, hv q hqr]; simp
      · rw [update_of_ne hk, ite_eq_right hk, add_zero]
  refine ⟨D', subset_antisymm (fun x hx => ?_) hD'⟩
  -- the fibre over the projection of `x`
  let y := update x i 0
  let A := D.shearAmount a h x
  have hy : y ∈ D.carrier := by rw [← hP]; exact update_zero_mem_shake hx
  have hyi : y i = 0 := update_self _ _ _
  have hL : 0 ≤ D.height s y := hy s
  obtain ⟨b, hb⟩ := D.exists_coordFiber hc hK hP hL (hfib y hy hyi)
  have hheight (q : κ) (t : ℝ) :
      D'.height q (update x i t) = D.height q y + D.coef q i * (t - A) := by
    have h1 : update x i t = update y i t := by simp [y]
    rw [D.height_shear, D.shearAmount_update a hhi, h1, height_update, hyi]
    ring
  have hfibK (t : ℝ) (h1 : A ≤ t) (h2 : t ≤ A + D.height s y) : update x i t ∈ K := by
    refine hD' fun q => ?_
    rw [hheight]
    by_cases hqr : q = r
    · rw [hqr, hxr, hyi, hr]; push_cast; linarith
    · by_cases hqs : q = s
      · rw [hqs, hs]; push_cast; linarith
      · rw [h0 q hqr hqs]; simpa using hy q
  have hmemy {t : ℝ} : update x i t ∈ K ↔ t ∈ Set.Icc b (b + D.height s y) := by
    rw [← hb, hmem]; simp [y]
  have h1 := (hmemy.1 (hfibK A le_rfl (by linarith))).1
  have h2 := (hmemy.1 (hfibK (A + D.height s y) (by linarith) le_rfl)).2
  have h3 : A = b := by linarith
  have h4 : x i ∈ Set.Icc b (b + D.height s y) := hmemy.1 (by rwa [update_eq_self])
  intro q
  rw [← update_eq_self i x, hheight]
  by_cases hqr : q = r
  · rw [hqr, hxr, hyi, hr]; push_cast; linarith [h4.1]
  · by_cases hqs : q = s
    · rw [hqs, hs]; push_cast; linarith [h4.2]
    · rw [h0 q hqr hqs]; simpa using hy q

end Shake

end LatticeSimplex

end TopComb.GeometryOfNumbers
