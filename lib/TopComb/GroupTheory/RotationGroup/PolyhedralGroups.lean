module

public import TopComb.GroupTheory.RotationGroup.StandardPositions
public import Mathlib.GroupTheory.IndexNormal

/-!
# Uniqueness of the polyhedral rotation groups

Let `H` be a finite group of rotations such that the stabilizer of the last basis vector `e₃` is the
standard cyclic group of order `m`. If `(m, |H|)` is `(3, 12)`, `(4, 24)` or `(5, 60)`, and if in
the last two cases `-e₃` is in the orbit of `e₃`, then after a rotation about the last coordinate
axis the orbit of `e₃` is the set of vertices of a regular tetrahedron, octahedron or icosahedron,
and `H` consists of all rotations which preserve this set. If `|H| = 2m` with `m ≥ 2`, then after a
rotation about the last coordinate axis `H` is the standard dihedral group.
-/

@[expose] public section

noncomputable section

open Matrix MulAction Real
open scoped Pointwise

namespace TopComb.RotationGroup

/-- The vertices of a regular tetrahedron with one vertex `e₃`. -/
def tetrahedron : Set (Fin 3 → ℝ) := insert e₃ (polygon 3 √(8 / 9) (-(1 / 3)))

/-- The vertices of a regular octahedron with one vertex `e₃`. -/
def octahedron : Set (Fin 3 → ℝ) := {e₃, -e₃} ∪ polygon 4 1 0

/-- The vertices of a regular icosahedron with one vertex `e₃`. -/
def icosahedron : Set (Fin 3 → ℝ) :=
  insert e₃ (polygon 5 √(4 / 5) √(1 / 5)) ∪ {v | -v ∈ insert e₃ (polygon 5 √(4 / 5) √(1 / 5))}

variable {H : Subgroup SO3}

lemma e₃_dotProduct_cyl (s c : ℝ) : e₃ ⬝ᵥ cyl s c 0 = c := by
  rw [dotProduct_comm, dotProduct_e₃, cyl_two]

lemma e₃_notMem_polygon {m : ℕ} {s c : ℝ} (hc : c ≠ 1) : e₃ ∉ polygon m s c := fun h =>
  hc (apply_two_of_mem_polygon h).symm

lemma eq_sqrt_of_sq_add {s c r : ℝ} (hs : 0 < s) (h : s ^ 2 + c ^ 2 = 1) (hr : 1 - c ^ 2 = r) :
    s = √r := by
  rw [← hr, ← h, add_sub_cancel_right, sqrt_sq hs.le]

lemma finite_of_natCard_eq {n : ℕ} (hn : 0 < n) (h : Nat.card H = n) : Finite H :=
  Nat.finite_of_card_ne_zero (by rw [h]; exact hn.ne')

lemma ncard_axisOrbit {m n : ℕ} (hm : 0 < m) (h : H ⊓ axisRotations = cyclicRotations m)
    (hN : Nat.card H = n * m) : (axisOrbit H).ncard = n := by
  have h1 := ncard_axisOrbit_mul H
  rw [h, card_cyclicRotations hm, hN] at h1
  exact Nat.eq_of_mul_eq_mul_right hm h1

/-- A rotation group of order `12` in which the stabilizer of `e₃` has order `3` is conjugate to the
group of rotations of a regular tetrahedron. -/
theorem exists_conj_eq_tetrahedron (h : H ⊓ axisRotations = cyclicRotations 3)
    (hN : Nat.card H = 12) : ∃ g : SO3, MulAut.conj g • H = setRotations tetrahedron := by
  have hfin := finite_of_natCard_eq (by norm_num) hN
  have hc := ncard_axisOrbit (n := 4) (by norm_num) h (by rw [hN])
  obtain ⟨w, hw, hw1, hw2⟩ := exists_mem_axisOrbit (H := H) (by rw [hc]; norm_num)
  obtain ⟨θ, s, hs, hsc, h0, hsub⟩ := exists_conj_cyl h hw hw1 hw2
  generalize w 2 = c at *
  let K : Subgroup SO3 := MulAut.conj (rotation θ) • H
  have hKfin : Finite K := finite_conj _
  have hK : K ⊓ axisRotations = cyclicRotations 3 := conj_rotation_inf θ h
  have hKN : Nat.card K = 12 := (card_conj_smul _ H).trans hN
  have hVc := ncard_axisOrbit (n := 4) (by norm_num) hK (by rw [hKN])
  have hVfin := finite_axisOrbit K
  have hc1 : c ≠ 1 := fun h1 => by
    rw [h1] at hsc
    have := pow_pos hs 2
    linarith
  have hV : insert e₃ (polygon 3 s c) = axisOrbit K := by
    refine Set.eq_of_subset_of_ncard_le (Set.insert_subset (e₃_mem_axisOrbit K) hsub) ?_ hVfin
    rw [hVc, Set.ncard_insert_of_notMem (e₃_notMem_polygon hc1) (finite_polygon (by norm_num) hs c),
      ncard_polygon (by norm_num) hs]
  have hcos : cos (0 - ((1 : ℤ) : ℝ) * (2 * π / (3 : ℕ))) = -(1 / 2) := by
    have h1 : 0 - ((1 : ℤ) : ℝ) * (2 * π / (3 : ℕ)) = -(π - π / 3) := by
      push_cast
      ring
    rw [h1, cos_neg, cos_pi_sub, cos_pi_div_three]
  have hc3 : c = -(1 / 3) := by
    obtain ⟨u, hu, hu1, hu2, -⟩ := exists_dotProduct_eq h0 (hsub ⟨1, rfl⟩)
    change u 2 = _ ⬝ᵥ cyl _ _ _ at hu1
    rw [cyl_dotProduct, hcos] at hu1
    have hu3 : u 2 = c := by
      rw [← hV] at hu
      rcases hu with hu | hu
      · have h1 := congrArg (fun v => cyl s c 0 ⬝ᵥ v) (hu2 hu)
        change _ ⬝ᵥ cyl _ _ _ = _ at h1
        rw [cyl_dotProduct, hcos, cyl_dotProduct_self] at h1
        nlinarith [pow_pos hs 2]
      · exact apply_two_of_mem_polygon hu
    have h1 : (3 * c + 1) * (c - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exact absurd (sub_eq_zero.mp h2) hc1
  have hsr : s = √(8 / 9) := eq_sqrt_of_sq_add hs hsc (by rw [hc3]; norm_num)
  have hVt : axisOrbit K = tetrahedron := by rw [← hV, hc3, hsr]; rfl
  refine ⟨rotation θ, ?_⟩
  change K = _
  rw [← hVt]
  have hcr := e₃_cross_cyl_ne_zero hs c
  have := (card_setRotations_le hVfin (e₃_mem_axisOrbit K) h0 hcr).1
  refine Subgroup.eq_of_le_of_card_ge (le_setRotations_axisOrbit K) ?_
  have h3 := card_setRotations_le_offDiag hVfin (fun _ => dotProduct_self_of_mem_axisOrbit)
    (e₃_mem_axisOrbit K) h0 hcr (by rwa [e₃_dotProduct_cyl])
  rw [hVc] at h3
  rw [hKN]
  exact h3

/-- A rotation group of order `24` in which the stabilizer of `e₃` has order `4` and in which some
element maps `e₃` to `-e₃` is conjugate to the group of rotations of a regular octahedron. -/
theorem exists_conj_eq_octahedron (h : H ⊓ axisRotations = cyclicRotations 4)
    (hN : Nat.card H = 24) (hneg : -e₃ ∈ axisOrbit H) :
    ∃ g : SO3, MulAut.conj g • H = setRotations octahedron := by
  have hfin := finite_of_natCard_eq (by norm_num) hN
  have hc := ncard_axisOrbit (n := 6) (by norm_num) h (by rw [hN])
  obtain ⟨w, hw, hw1, hw2⟩ := exists_mem_axisOrbit (H := H) (by rw [hc]; norm_num)
  obtain ⟨θ, s, hs, hsc, h0, hsub⟩ := exists_conj_cyl h hw hw1 hw2
  generalize w 2 = c at *
  let K : Subgroup SO3 := MulAut.conj (rotation θ) • H
  have hKfin : Finite K := finite_conj _
  have hK : K ⊓ axisRotations = cyclicRotations 4 := conj_rotation_inf θ h
  have hKN : Nat.card K = 24 := (card_conj_smul _ H).trans hN
  have hKneg : -e₃ ∈ axisOrbit K := neg_e₃_mem_conj θ hneg
  have hVc := ncard_axisOrbit (n := 6) (by norm_num) hK (by rw [hKN])
  have hVfin := finite_axisOrbit K
  have hs2 := pow_pos hs 2
  have hc1 : c ≠ 1 := fun h1 => by rw [h1] at hsc; linarith
  have hc2 : c ≠ -1 := fun h1 => by rw [h1] at hsc; linarith
  have hV : {e₃, -e₃} ∪ polygon 4 s c = axisOrbit K := by
    refine Set.eq_of_subset_of_ncard_le (Set.union_subset (Set.insert_subset (e₃_mem_axisOrbit K)
      (Set.singleton_subset_iff.mpr hKneg)) hsub) ?_ hVfin
    rw [hVc, Set.ncard_union_eq ?_ (Set.toFinite _) (finite_polygon (by norm_num) hs c),
      ncard_polygon (by norm_num) hs, Set.ncard_pair fun h1 => e₃_ne_zero (self_eq_neg.mp h1)]
    refine Set.disjoint_left.mpr ?_
    rintro _ (rfl | rfl) h1
    · exact e₃_notMem_polygon hc1 h1
    · exact hc2 (apply_two_of_mem_polygon h1).symm
  have hc0 : c = 0 := by
    have h1 := neg_mem_axisOrbit hKneg h0
    rw [← hV] at h1
    rcases h1 with (h1 | h1) | h1
    · have h2 : -c = 1 := congrFun h1 2
      exact absurd (by linarith) hc2
    · have h2 : -c = -1 := congrFun h1 2
      exact absurd (by linarith) hc1
    · have h2 : -c = c := apply_two_of_mem_polygon h1
      linarith
  have hsr : s = 1 := by
    rw [eq_sqrt_of_sq_add hs hsc rfl, hc0]
    norm_num
  have hVt : axisOrbit K = octahedron := by rw [← hV, hc0, hsr]; rfl
  refine ⟨rotation θ, ?_⟩
  change K = _
  rw [← hVt]
  have hcr := e₃_cross_cyl_ne_zero hs c
  have := (card_setRotations_le hVfin (e₃_mem_axisOrbit K) h0 hcr).1
  refine Subgroup.eq_of_le_of_card_ge (le_setRotations_axisOrbit K) ?_
  have h3 := (card_setRotations_le_of_neg hVfin (fun _ => dotProduct_self_of_mem_axisOrbit)
    (fun _ => neg_mem_axisOrbit hKneg) (e₃_mem_axisOrbit K) h0 hcr
    (by rwa [e₃_dotProduct_cyl]) (by rwa [e₃_dotProduct_cyl])).1
  rw [hVc] at h3
  rw [hKN]
  lia

/-- If the orbit of `e₃` is closed under taking opposites and has more than `6` elements, then it
contains an element with last coordinate strictly between `0` and `1`. -/
lemma exists_mem_axisOrbit_pos (hneg : -e₃ ∈ axisOrbit H)
    (hc : 6 < (axisOrbit H).ncard) : ∃ w ∈ axisOrbit H, w ≠ e₃ ∧ w ≠ -e₃ ∧ 0 < w 2 := by
  by_contra! hne
  have h0 (w : Fin 3 → ℝ) (hw : w ∈ axisOrbit H) (h1 : w ≠ e₃) (h2 : w ≠ -e₃) : w 2 = 0 := by
    refine le_antisymm (hne w hw h1 h2) ?_
    have h3 : (-w) 2 ≤ 0 := hne (-w) (neg_mem_axisOrbit hneg hw)
      (fun h => h2 (by rw [← h, neg_neg])) fun h => h1 (neg_injective h)
    change -w 2 ≤ 0 at h3
    linarith
  obtain ⟨w, hw, hw1, hw2⟩ := exists_mem_axisOrbit (H := H) (by lia)
  let n := e₃ ⨯₃ w
  have hsub : axisOrbit H ⊆ {e₃, -e₃, w, -w, n, -n} := by
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra! hall
    obtain ⟨u', hu', h3, h4, h5⟩ := exists_dotProduct_eq hw hu
    have h6 : w ⬝ᵥ u = 0 := by
      rw [← h3]
      exact h0 u' hu' (fun h => hall.2.2.1 (h4 h)) fun h => hall.2.2.2.1 (h5 h)
    have hu2 := h0 u hu hall.1 hall.2.1
    have hw3 := h0 w hw hw1 hw2
    have hww := dotProduct_self_of_mem_axisOrbit hw
    have huu := dotProduct_self_of_mem_axisOrbit hu
    have hn : n = ![-w 1, w 0, 0] := by
      ext i
      fin_cases i <;> simp [n, cross_apply, e₃]
    simp only [dotProduct, Fin.sum_univ_three, hw3, hu2, mul_zero, add_zero] at h6 hww huu
    let t := w 0 * u 1 - w 1 * u 0
    have hu0 : u 0 = t * (-w 1) := by
      linear_combination w 0 * h6 - u 0 * hww
    have hu1 : u 1 = t * w 0 := by
      linear_combination w 1 * h6 - u 1 * hww
    have ht : t * t = 1 := by
      rw [hu0, hu1] at huu
      linear_combination huu - t * t * hww
    rcases mul_self_eq_one_iff.mp ht with h7 | h7
    · refine hall.2.2.2.2.1 ?_
      rw [hn]
      ext i
      fin_cases i
      · exact hu0.trans (by rw [h7, one_mul]; rfl)
      · exact hu1.trans (by rw [h7, one_mul]; rfl)
      · exact hu2
    · refine hall.2.2.2.2.2 ?_
      rw [hn]
      ext i
      fin_cases i
      · exact hu0.trans (by rw [h7, neg_one_mul]; rfl)
      · exact hu1.trans (by rw [h7, neg_one_mul]; rfl)
      · exact hu2.trans neg_zero.symm
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({e₃, -e₃, w, -w, n, -n} : Set (Fin 3 → ℝ)).ncard ≤ 6 := by
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Set.ncard_singleton _).le
  lia

lemma cos_two_pi_div_five : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h1 : 2 * π / 5 = 2 * (π / 5) := by ring
  have h2 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  rw [h1, cos_two_mul, cos_pi_div_five]
  linear_combination h2 / 8

lemma cos_four_pi_div_five : cos (4 * π / 5) = -(√5 + 1) / 4 := by
  have h1 : 4 * π / 5 = π - π / 5 := by ring
  rw [h1, cos_pi_sub, cos_pi_div_five]
  ring

/-- A rotation group of order `60` in which the stabilizer of `e₃` has order `5` and in which some
element maps `e₃` to `-e₃` is conjugate to the group of rotations of a regular icosahedron. -/
theorem exists_conj_eq_icosahedron (h : H ⊓ axisRotations = cyclicRotations 5)
    (hN : Nat.card H = 60) (hneg : -e₃ ∈ axisOrbit H) :
    ∃ g : SO3, MulAut.conj g • H = setRotations icosahedron := by
  have hfin := finite_of_natCard_eq (by norm_num) hN
  have hc := ncard_axisOrbit (n := 12) (by norm_num) h (by rw [hN])
  obtain ⟨w, hw, hw1, hw2, hw0⟩ := exists_mem_axisOrbit_pos hneg (by rw [hc]; norm_num)
  obtain ⟨θ, s, hs, hsc, h0, hsub⟩ := exists_conj_cyl h hw hw1 hw2
  generalize w 2 = c at *
  let K : Subgroup SO3 := MulAut.conj (rotation θ) • H
  have hKfin : Finite K := finite_conj _
  have hK : K ⊓ axisRotations = cyclicRotations 5 := conj_rotation_inf θ h
  have hKN : Nat.card K = 60 := (card_conj_smul _ H).trans hN
  have hKneg : -e₃ ∈ axisOrbit K := neg_e₃_mem_conj θ hneg
  have hVc := ncard_axisOrbit (n := 12) (by norm_num) hK (by rw [hKN])
  have hVfin := finite_axisOrbit K
  have hs2 := pow_pos hs 2
  have hc1 : c < 1 := by nlinarith
  let A := insert e₃ (polygon 5 s c)
  have hA0 {v : Fin 3 → ℝ} (hv : v ∈ A) : v 2 = 1 ∨ v 2 = c := by
    rcases hv with rfl | hv
    · exact Or.inl rfl
    · exact Or.inr (apply_two_of_mem_polygon hv)
  have hAc : A.ncard = 6 := by
    rw [Set.ncard_insert_of_notMem (e₃_notMem_polygon hc1.ne) (finite_polygon (by norm_num) hs c),
      ncard_polygon (by norm_num) hs]
  have hAfin : A.Finite := (finite_polygon (by norm_num) hs c).insert _
  have hA : {v | -v ∈ A} = (fun v : Fin 3 → ℝ => -v) '' A := by
    ext v
    exact ⟨fun hv => ⟨-v, hv, neg_neg v⟩, by rintro ⟨u, hu, rfl⟩; simpa using hu⟩
  have hV : A ∪ {v | -v ∈ A} = axisOrbit K := by
    have hAsub : A ⊆ axisOrbit K := Set.insert_subset (e₃_mem_axisOrbit K) hsub
    refine Set.eq_of_subset_of_ncard_le (Set.union_subset hAsub fun v hv => ?_) ?_ hVfin
    · rw [← neg_neg v]
      exact neg_mem_axisOrbit hKneg (hAsub hv)
    · rw [hVc, Set.ncard_union_eq ?_ hAfin (hA ▸ hAfin.image _), hA,
        Set.ncard_image_of_injective _ neg_injective, hAc]
      refine Set.disjoint_left.mpr fun v hv hv' => ?_
      have h1 := hA0 hv
      have h2 : -v 2 = 1 ∨ -v 2 = c := hA0 hv'
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  have hprod (k : ℤ) (hk : s ^ 2 * cos (0 - k * (2 * π / (5 : ℕ))) + c ^ 2 ≠ 1)
      (hk' : s ^ 2 * cos (0 - k * (2 * π / (5 : ℕ))) + c ^ 2 ≠ -1) :
      s ^ 2 * cos (0 - k * (2 * π / (5 : ℕ))) + c ^ 2 = c ∨
        s ^ 2 * cos (0 - k * (2 * π / (5 : ℕ))) + c ^ 2 = -c := by
    obtain ⟨u, hu, hu1, -⟩ := exists_dotProduct_eq h0 (hsub ⟨k, rfl⟩)
    change u 2 = _ ⬝ᵥ cyl _ _ _ at hu1
    rw [cyl_dotProduct] at hu1
    rw [← hu1] at hk hk' ⊢
    rw [← hV] at hu
    rcases hu with hu | hu
    · exact Or.inl ((hA0 hu).resolve_left hk)
    · have h2 : -u 2 = 1 ∨ -u 2 = c := hA0 hu
      rcases h2 with h2 | h2
      · exact absurd (by linarith) hk'
      · exact Or.inr (by linarith)
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h50 : 0 < √5 := sqrt_pos.mpr (by norm_num)
  have hcos1 : cos (0 - ((1 : ℤ) : ℝ) * (2 * π / (5 : ℕ))) = (√5 - 1) / 4 := by
    rw [← cos_two_pi_div_five, ← cos_neg]
    congr 1
    push_cast
    ring
  have hcos2 : cos (0 - ((2 : ℤ) : ℝ) * (2 * π / (5 : ℕ))) = -(√5 + 1) / 4 := by
    rw [← cos_four_pi_div_five, ← cos_neg]
    congr 1
    push_cast
    ring
  have h1 := hprod 1
  have h2 := hprod 2
  rw [hcos1] at h1
  rw [hcos2] at h2
  have h53 : √5 < 3 := by nlinarith
  have h51 : 1 < √5 := by nlinarith
  have hsc' : c ^ 2 = 1 - s ^ 2 := by linarith
  have h1' := h1 (by nlinarith) (by nlinarith)
  have h2' := h2 (by nlinarith) (by nlinarith)
  have hcc : c ^ 2 = 1 / 5 := by
    have hsum : s ^ 2 * ((√5 - 1) / 4) + c ^ 2 + (s ^ 2 * (-(√5 + 1) / 4) + c ^ 2) = 0 := by
      have hne : s ^ 2 * ((√5 - 1) / 4) + c ^ 2 ≠ s ^ 2 * (-(√5 + 1) / 4) + c ^ 2 := by
        intro h3
        have : 0 < s ^ 2 * √5 := mul_pos hs2 h50
        nlinarith
      rcases h1' with h3 | h3 <;> rcases h2' with h4 | h4
      · exact absurd (h3.trans h4.symm) hne
      · rw [h3, h4, add_neg_cancel]
      · rw [h3, h4, neg_add_cancel]
      · exact absurd (h3.trans h4.symm) hne
    linarith
  have hcr' : c = √(1 / 5) := by rw [← hcc, sqrt_sq hw0.le]
  have hsr : s = √(4 / 5) := eq_sqrt_of_sq_add hs hsc (by rw [hcc]; norm_num)
  have hVt : axisOrbit K = icosahedron := by
    rw [← hV]
    simp only [A]
    rw [hsr, hcr']
    rfl
  refine ⟨rotation θ, ?_⟩
  change K = _
  rw [← hVt]
  have hcr := e₃_cross_cyl_ne_zero hs c
  have := (card_setRotations_le hVfin (e₃_mem_axisOrbit K) h0 hcr).1
  refine Subgroup.eq_of_le_of_card_ge (le_setRotations_axisOrbit K) ?_
  have h3 := (card_setRotations_le_of_neg hVfin (fun _ => dotProduct_self_of_mem_axisOrbit)
    (fun _ => neg_mem_axisOrbit hKneg) (e₃_mem_axisOrbit K) h0 hcr
    (by rw [e₃_dotProduct_cyl]; exact hc1.ne)
    (by rw [e₃_dotProduct_cyl]; exact fun h => by linarith)).2
    (by rw [e₃_dotProduct_cyl]; exact hw0.ne')
  rw [hVc] at h3
  rw [hKN]
  lia

/-- A rotation group of order `2m` in which the stabilizer of `e₃` has order `m ≥ 2` is conjugate to
the standard dihedral group. -/
theorem exists_conj_eq_dihedralRotations {m : ℕ} (hm : 2 ≤ m)
    (h : H ⊓ axisRotations = cyclicRotations m) (hN : Nat.card H = 2 * m) :
    ∃ g : SO3, MulAut.conj g • H = dihedralRotations m := by
  have hfin := finite_of_natCard_eq (by lia) hN
  have hle : H ≤ axisSymmetries := by
    intro A hA
    have hR : rotation (2 * π / m) ∈ cyclicRotations m := Subgroup.mem_zpowers _
    have hnorm : ((axisRotations).subgroupOf H).Normal := by
      refine Subgroup.normal_of_index_eq_two ?_
      have h1 := Subgroup.card_mul_index (axisRotations.subgroupOf H)
      have h2 : Nat.card (axisRotations.subgroupOf H) = m := by
        rw [← card_cyclicRotations (by lia : 0 < m), ← h, ← Subgroup.inf_subgroupOf_left]
        exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
      rw [h2, hN, mul_comm] at h1
      exact Nat.eq_of_mul_eq_mul_right (by lia) h1
    have h1 : A * rotation (2 * π / m) * A⁻¹ ∈ axisRotations :=
      hnorm.conj_mem ⟨_, (h.ge hR).1⟩ (rotation_mulVec_e₃ _) ⟨A, hA⟩
    have h2 : A * rotation (2 * π / m) * A⁻¹ ≠ 1 := by
      rw [Ne, conj_eq_one_iff]
      intro h3
      have h4 := (rotation_eq_one_iff (by lia : 0 < m) 1).mp (by rw [Int.cast_one, one_mul, h3])
      have := Int.le_of_dvd one_pos h4
      lia
    exact eq_or_eq_neg_of_fixed h2 e₃_ne_zero h1 (conj_mulVec (rotation_mulVec_e₃ _))
      (dotProduct_mulVec_mulVec A _ _)
  obtain ⟨A, hA, hA'⟩ : ∃ A ∈ H, A ∉ axisRotations := by
    by_contra! hne
    rw [inf_eq_left.mpr hne] at h
    rw [h, card_cyclicRotations (by lia)] at hN
    lia
  obtain ⟨θ, hθ | hθ⟩ := mem_axisSymmetries_iff.mp (hle hA)
  · exact absurd (mem_axisRotations_iff.mpr ⟨θ, hθ⟩) hA'
  refine ⟨rotation (-(θ / 2)), ?_⟩
  let K : Subgroup SO3 := MulAut.conj (rotation (-(θ / 2))) • H
  have hK : K ⊓ axisRotations = cyclicRotations m := conj_rotation_inf _ h
  have hflip : flip ∈ K := by
    refine mem_conj_smul.mpr ?_
    rw [← rotation_neg, neg_neg, mul_assoc, flip_mul_rotation, ← mul_assoc, ← rotation_add,
      neg_neg, add_halves, ← hθ]
    exact hA
  have hKle : K ≤ axisSymmetries := by
    rintro B hB
    have h1 := hle (mem_conj_smul.mp hB)
    have h2 (η : ℝ) : rotation η ∈ axisSymmetries := Or.inl (rotation_mulVec_e₃ η)
    have h3 := mul_mem (mul_mem (h2 (-(θ / 2))) h1) (inv_mem (h2 (-(θ / 2))))
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using h3
  change K = _
  refine le_antisymm (fun B hB => ?_) ?_
  · rcases hKle hB with h1 | h1
    · exact cyclicRotations_le_dihedralRotations m (hK.le ⟨hB, h1⟩)
    · have h2 : B * flip ∈ cyclicRotations m := hK.le ⟨mul_mem hB hflip, by
        change (B * flip).1 *ᵥ e₃ = e₃
        rw [mul_mulVec, flip_mulVec_e₃, mulVec_neg, h1, neg_neg]⟩
      have h3 := mul_mem (cyclicRotations_le_dihedralRotations m h2)
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl) : flip ∈ dihedralRotations m)
      rwa [mul_assoc, flip_mul_self, mul_one] at h3
  · refine (Subgroup.closure_le K).mpr ?_
    rintro _ (rfl | rfl)
    · exact (hK.ge (Subgroup.mem_zpowers _)).1
    · exact hflip

end TopComb.RotationGroup
