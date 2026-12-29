module

public import TopComb.PolynomialMethod.GenericProjections
public import TopComb.PolynomialMethod.VanishingPolynomials

/-!
# Joints of curves with polynomial parametrizations

Let `Fᵢ`, `i ∈ I`, be curves in `Kᵈ` with polynomial parametrizations, where `K` is a field of
characteristic zero. An `s`-*joint* is a point in which `s` of the curves have linearly independent
tangent vectors. If the curve `Fᵢ` has degree at most `nᵢ` and `n = ∑ nᵢ`, then the number `m` of
the `s`-joints satisfies `m^{s-1} ≤ 2ˢ s! nˢ`, that is `m ≤ (2ˢ s!)^{1/(s-1)} n^{s/(s-1)}`.

* `TopComb.IsCurveJoint s F I a`: the point `a` is an `s`-joint of the curves `Fᵢ`, `i ∈ I`;
* `TopComb.card_le_of_isCurveJoint`: for `s = d` there are at most `2 b n` joints, if `b` is a
  number with `m < C(b + d, d)`;
* `TopComb.card_pow_le_of_isCurveJoint`: the bound for the number of the `s`-joints.

## Implementation notes

The curves are pruned so that each remaining curve contains many of the remaining joints. A nonzero
polynomial of least degree that vanishes at the remaining joints then vanishes on the remaining
curves, so that its gradient vanishes at the joints. This is impossible, because a partial
derivative has smaller degree. For `s < d` the curves are projected to `Kˢ`.

## References

* H. Kaplan, M. Sharir, E. Shustin, *On lines and joints*, arXiv:0906.0558.
-/

@[expose] public section

open Finset Polynomial

namespace TopComb

open PolynomialMethod

variable {ι K : Type*} [Field K] {d s : ℕ}

/-- The point `a` is an `s`-*joint* of the curves `F i`, `i ∈ I`, with polynomial parametrizations:
some `s` of the curves pass through `a` with linearly independent tangent vectors. -/
def IsCurveJoint (s : ℕ) (F : ι → Fin d → K[X]) (I : Finset ι) (a : Fin d → K) : Prop :=
  ∃ (c : Fin s → ι) (t : Fin s → K), (∀ k, c k ∈ I ∧ ∀ j, (F (c k) j).eval (t k) = a j) ∧
    LinearIndependent K fun k j => (F (c k) j).derivative.eval (t k)

/-- A joint of a set of curves that does not lie on the curve `F i` is a joint of the other
curves. -/
theorem IsCurveJoint.erase [DecidableEq ι] {F : ι → Fin d → K[X]} {I : Finset ι} {a : Fin d → K}
    (h : IsCurveJoint s F I a) {i : ι} (hi : ¬ ∃ t, ∀ j, (F i j).eval t = a j) :
    IsCurveJoint s F (I.erase i) a := by
  obtain ⟨c, t, h1, h2⟩ := h
  exact ⟨c, t, fun k => ⟨mem_erase.2 ⟨fun hk => hi ⟨t k, hk ▸ (h1 k).2⟩, (h1 k).1⟩, (h1 k).2⟩, h2⟩

/-- **The number of joints, with the degree of a vanishing polynomial.** Let the curves `F i`,
`i ∈ I`, in `Kᵈ` have degree at most `n i`, let `S` be a set of joints of these curves, and let `b`
be a number with `|S| < C(b + d, d)`. Then `|S| ≤ 2 b ∑ n i`. -/
theorem card_le_of_isCurveJoint [CharZero K] (hd : d ≠ 0) {F : ι → Fin d → K[X]} {I : Finset ι}
    {n : ι → ℕ} (hF : ∀ i ∈ I, ∀ j, (F i j).natDegree ≤ n i) {S : Finset (Fin d → K)}
    (hS : ∀ a ∈ S, IsCurveJoint d F I a) {b : ℕ} (hb : #S < (b + d).choose d) :
    #S ≤ 2 * b * ∑ i ∈ I, n i := by
  classical
  by_contra! hlt
  set N := ∑ i ∈ I, n i with hN
  -- the curves are not all constant
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      obtain ⟨a, ha⟩ := card_pos.1 (Nat.zero_le _ |>.trans_lt hlt)
      obtain ⟨c, t, h1, h2⟩ := hS a ha
      refine h2.ne_zero ⟨0, Nat.pos_of_ne_zero hd⟩ (funext fun j => ?_)
      have h3 := hF _ (h1 ⟨0, Nat.pos_of_ne_zero hd⟩).1 j
      rw [sum_eq_zero_iff.1 (hN.symm.trans h0) _ (h1 ⟨0, Nat.pos_of_ne_zero hd⟩).1] at h3
      rw [natDegree_eq_zero_iff_degree_le_zero.1 (Nat.le_zero.1 h3) |> eq_C_of_degree_le_zero]
      simp
    · exact h0
  -- pruning
  let J : Finset ι → Finset (Fin d → K) := fun I' => S.filter fun a => IsCurveJoint d F I' a
  let 𝓠 : Finset (Finset ι) :=
    I.powerset.filter fun I' => 2 * N * #S ≤ 2 * N * #(J I') + #S * ∑ i ∈ I \ I', n i
  have hJI : J I = S := filter_true_of_mem hS
  have hI : I ∈ 𝓠 := mem_filter.2 ⟨mem_powerset_self I, by rw [hJI]; exact Nat.le_add_right _ _⟩
  obtain ⟨I', hI', hmin⟩ := exists_min_image 𝓠 card ⟨I, hI⟩
  obtain ⟨hI'I, hQ⟩ := mem_filter.1 hI'
  have hI'I := mem_powerset.1 hI'I
  have hS0 : 0 < #S := (Nat.zero_le _).trans_lt hlt
  have hJ0 : (J I').Nonempty := by
    rw [← card_pos]
    by_contra h0
    have h0 : #(J I') = 0 := by omega
    have h1 : ∑ i ∈ I \ I', n i ≤ N := sum_le_sum_of_subset sdiff_subset
    rw [h0] at hQ
    have h2 : #S * ∑ i ∈ I \ I', n i ≤ #S * N := Nat.mul_le_mul_left _ h1
    have h3 : 0 < N * #S := Nat.mul_pos hN0 hS0
    nlinarith
  have hrich : ∀ i ∈ I', b * n i < #{a ∈ J I' | ∃ t, ∀ j, (F i j).eval t = a j} := by
    intro i hi
    have hnot : I'.erase i ∉ 𝓠 := fun h => by
      have := hmin _ h
      rw [card_erase_of_mem hi] at this
      have := card_pos.2 ⟨i, hi⟩
      omega
    have h1 : 2 * N * #(J (I'.erase i)) + #S * ∑ i ∈ I \ I'.erase i, n i < 2 * N * #S := by
      by_contra! h
      exact hnot (mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans hI'I), h⟩)
    have h2 : ∑ i ∈ I \ I'.erase i, n i = n i + ∑ i ∈ I \ I', n i := by
      rw [sdiff_erase (hI'I hi), sum_insert (by simp [hi])]
    have h3 : #(J I') ≤ #(J (I'.erase i)) + #{a ∈ J I' | ∃ t, ∀ j, (F i j).eval t = a j} := by
      refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
      by_cases hai : ∃ t, ∀ j, (F i j).eval t = a j
      · exact mem_union_right _ (mem_filter.2 ⟨ha, hai⟩)
      · obtain ⟨ha, ha'⟩ := mem_filter.1 ha
        exact mem_union_left _ (mem_filter.2 ⟨ha, ha'.erase hai⟩)
    rw [h2] at h1
    have h4 := Nat.mul_le_mul_left (2 * N) h3
    have h5 := Nat.mul_le_mul_right (n i) hlt.le
    refine lt_of_mul_lt_mul_left (a := 2 * N) ?_ (Nat.zero_le _)
    nlinarith
  -- a vanishing polynomial of least degree
  have hex : ∃ k, ∃ p : MvPolynomial (Fin d) K, p ≠ 0 ∧ p.totalDegree = k ∧
      ∀ a ∈ J I', MvPolynomial.eval a p = 0 := by
    obtain ⟨p, hp0, -, hp⟩ := exists_vanishing_polynomial (J I') (b := b) (by
      rw [Fintype.card_fin]
      exact (card_filter_le _ _).trans_lt hb)
    exact ⟨_, p, hp0, rfl, hp⟩
  obtain ⟨p, hp0, hpk, hp⟩ := Nat.find_spec hex
  have hpb : p.totalDegree ≤ b := by
    obtain ⟨p', hp0', hpb', hp'⟩ := exists_vanishing_polynomial (J I') (b := b) (by
      rw [Fintype.card_fin]
      exact (card_filter_le _ _).trans_lt hb)
    rw [hpk]
    exact (Nat.find_min' hex ⟨p', hp0', rfl, hp'⟩).trans hpb'
  have hcurve : ∀ i ∈ I', MvPolynomial.aeval (F i) p = 0 := fun i hi =>
    aeval_eq_zero_of_card_lt (hF i (hI'I hi)) hpb (hrich i hi) fun a ha =>
      ⟨hp a (mem_filter.1 ha).1, (mem_filter.1 ha).2⟩
  have hgrad : ∀ a ∈ J I', ∀ j, MvPolynomial.eval a (MvPolynomial.pderiv j p) = 0 := by
    intro a ha
    obtain ⟨c, t, h1, h2⟩ := (mem_filter.1 ha).2
    let A : Matrix (Fin d) (Fin d) K :=
      Matrix.of fun k j => (F (c k) j).derivative.eval (t k)
    have hu : IsUnit A := Matrix.linearIndependent_row_iff_isUnit.1 h2
    refine congrFun (Matrix.mulVec_injective_of_isUnit hu (a₂ := 0) ?_)
    rw [Matrix.mulVec_zero]
    funext k
    have h3 := sum_pderiv_mul_derivative_eq_zero (hcurve _ (h1 k).1) (t k)
    rw [show (fun j => (F (c k) j).eval (t k)) = a from funext (h1 k).2] at h3
    refine Eq.trans ?_ h3
    rw [Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun j _ => mul_comm _ _
  rcases Nat.eq_zero_or_pos p.totalDegree with h0 | h0
  · obtain ⟨a, ha⟩ := hJ0
    have h1 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0
    have h2 := hp a ha
    rw [h1, MvPolynomial.eval_C] at h2
    exact hp0 (by rw [h1, h2, map_zero])
  · obtain ⟨j, hj0, hj⟩ := exists_pderiv_ne_zero_totalDegree_lt h0
    refine Nat.find_min hex (hpk ▸ hj) ⟨_, hj0, rfl, fun a ha => hgrad a ha j⟩

/-- **The number of joints of curves in `Kᵈ`** with polynomial parametrizations of degree at
most `n i` (H. Kaplan, M. Sharir and E. Shustin, *On lines and joints*, arXiv:0906.0558,
Extension (1)): it satisfies `m^{d-1} ≤ 2ᵈ d! (∑ n i)ᵈ`. -/
theorem card_pow_le_of_isCurveJoint_self [CharZero K] (hd2 : 2 ≤ d) {F : ι → Fin d → K[X]}
    {I : Finset ι} {n : ι → ℕ} (hF : ∀ i ∈ I, ∀ j, (F i j).natDegree ≤ n i)
    {S : Finset (Fin d → K)} (hS : ∀ a ∈ S, IsCurveJoint d F I a) :
    #S ^ (d - 1) ≤ 2 ^ d * d.factorial * (∑ i ∈ I, n i) ^ d := by
  have hd : d ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos #S with h0 | h0
  · rw [h0]
    rw [zero_pow (by omega)]
    exact Nat.zero_le _
  have hchoose : ∀ b, (b + 1) ^ d ≤ d.factorial * (b + d).choose d := fun b =>
    (Nat.pow_succ_le_ascFactorial _ _).trans (Nat.ascFactorial_eq_factorial_mul_choose _ _).le
  have hex : ∃ b, #S < (b + d).choose d := by
    refine ⟨d.factorial * #S, lt_of_mul_lt_mul_left (a := d.factorial) ?_ (Nat.zero_le _)⟩
    exact (Nat.lt_succ_self _).trans_le ((Nat.le_self_pow hd _).trans (hchoose _))
  set b := Nat.find hex with hb
  have h1 := card_le_of_isCurveJoint hd hF hS (Nat.find_spec hex)
  have h2 : b ^ d ≤ d.factorial * #S := by
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · rw [hb0, zero_pow hd]
      exact Nat.zero_le _
    · have h3 := Nat.find_min hex (Nat.sub_lt hb0 one_pos)
      have h4 := hchoose (b - 1)
      rw [Nat.sub_add_cancel hb0] at h4
      exact h4.trans (Nat.mul_le_mul_left _ (not_lt.1 h3))
  refine Nat.le_of_mul_le_mul_right (c := #S) ?_ h0
  calc #S ^ (d - 1) * #S = #S ^ d := pow_sub_one_mul hd _
    _ ≤ (2 * b * ∑ i ∈ I, n i) ^ d := Nat.pow_le_pow_left h1 d
    _ = 2 ^ d * (∑ i ∈ I, n i) ^ d * b ^ d := by rw [mul_pow, mul_pow]; ring
    _ ≤ 2 ^ d * (∑ i ∈ I, n i) ^ d * (d.factorial * #S) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- **The number of `s`-joints of curves in `Kᵈ`** with polynomial parametrizations of degree at
most `n i` (H. Kaplan, M. Sharir and E. Shustin, *On lines and joints*, arXiv:0906.0558,
Extensions (1) and (2)): every finite set of `m` such points satisfies
`m^{s-1} ≤ 2ˢ s! (∑ n i)ˢ`. -/
theorem card_pow_le_of_isCurveJoint [CharZero K] (hs : 2 ≤ s) {F : ι → Fin d → K[X]}
    {I : Finset ι} {n : ι → ℕ} (hF : ∀ i ∈ I, ∀ j, (F i j).natDegree ≤ n i)
    {S : Finset (Fin d → K)} (hS : ∀ a ∈ S, IsCurveJoint s F I a) :
    #S ^ (s - 1) ≤ 2 ^ s * s.factorial * (∑ i ∈ I, n i) ^ s := by
  classical
  have : NeZero s := ⟨by omega⟩
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · rw [card_empty, zero_pow (by omega)]
    exact Nat.zero_le _
  have : Nonempty ι := ⟨(hS a₀ ha₀).choose 0⟩
  choose! c t h1 h2 using hS
  obtain ⟨M, hM, hM'⟩ := exists_projection
    (S.image fun a k j => (F (c a k) j).derivative.eval (t a k)) (by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hw
      exact h2 a ha)
    (S.offDiag.image fun p => p.1 - p.2) (by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
      exact sub_ne_zero.2 (mem_offDiag.1 hp).2.2)
  have hinj : Set.InjOn M.mulVec (S : Set (Fin d → K)) := by
    intro a ha a' ha' haa
    by_contra hne
    refine hM' (a - a') (mem_image.2 ⟨(a, a'), mem_offDiag.2 ⟨ha, ha', hne⟩, rfl⟩) ?_
    rw [Matrix.mulVec_sub, haa, sub_self]
  rw [← card_image_of_injOn hinj]
  refine card_pow_le_of_isCurveJoint_self hs (F := fun i k => ∑ j, C (M k j) * F i j)
    (fun i hi k => natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans (hF i hi j)) ?_
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
  refine ⟨c a, t a, fun k => ⟨(h1 a ha k).1, fun i => ?_⟩, ?_⟩
  · rw [eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, (h1 a ha k).2 j]
  · convert hM _ (mem_image_of_mem _ ha) using 2 with k
    funext i
    rw [derivative_sum, eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [derivative_C_mul, eval_mul, eval_C]

end TopComb
