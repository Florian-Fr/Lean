module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Abel

/-!
# M. Hall's theorem on zero-sum sequences

M. Hall, *A combinatorial problem on abelian groups*, Proc. Amer. Math. Soc. 3 (1952): if `G` is a
finite abelian group and `a : ι → G` is a family indexed by a set of size `|G|` with
`∑ a = 0`, then there are bijections `b, c : ι ≃ G` with `a i = b i − c i` for all `i`
(`exists_equiv_sub_of_sum_eq_zero`); conversely the differences of two such bijections sum to
zero (`sum_eq_zero_iff_exists_equiv_sub`). Equivalently there is a bijection `π : G ≃ ι` such that
`g ↦ a (π g) + g` is bijective (`exists_equiv_bijective_add`).

## Proof

Hall's induction changes the family two entries at a time. Let `c, b : ι ≃ G` satisfy
`b i = c i + a i` for all `i ≠ u, v`, where `u ≠ v`, and `b u + b v = c u + c v + a u + a v`
(the pair sum is right). Put `s = c u`, `t = c v`, `K = s + t + a u` and let `Q` be the
permutation `z ↦ c (b⁻¹ (K − z))` of `G` (`exchPerm`). Hall's alternating sequence of swaps
visits the elements `t, Q t, Q² t, …`; since `Q` is a permutation they do not repeat before the
sequence reaches `s` or returns to `t`, and this is the termination argument. In closed form:

* if `s` is not in the cycle `C` of `Q` through `t`, then `c' i = K − b i` for `c i ∈ C` and
  `c' i = c i` otherwise is injective, and so is `c' + a`: on `C` it takes the values `K − z`,
  `z ∈ C`, off `C` (and at `v`) the values of `b` (`exists_injective_of_not_sameCycle`);
* if `s` is in that cycle, replacing `b` by `b ∘ (u v)` replaces `Q` by `(s t) * Q`, whose cycle
  through `t` does not contain `s` (`not_sameCycle_swap_mul`).

This gives `exists_injective_of_two_change`. The theorem follows by induction on the support of
`a` off a fixed index `v`: moving the entry at `w` into the entry at `v` keeps the sum zero and
reduces the support, and `exists_injective_of_two_change` undoes the move.
-/

@[expose] public section

open Function Equiv Finset

namespace TopComb

namespace HallZeroSum

/-- If `s ≠ t` lie in one cycle of `Q`, then `(s t) * Q` splits it: its cycle through `t` does
not contain `s`. -/
theorem not_sameCycle_swap_mul {α : Type*} [Finite α] [DecidableEq α] (Q : Perm α) {s t : α}
    (hst : s ≠ t) (h : Q.SameCycle t s) : ¬ (swap s t * Q).SameCycle t s := by
  classical
  obtain ⟨j, hj, hmin⟩ : ∃ j : ℕ, (Q ^ j) t = s ∧ ∀ k < j, (Q ^ k) t ≠ s := by
    have hex : ∃ j : ℕ, (Q ^ j) t = s := h.exists_nat_pow_eq
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hj0 : 0 < j := by
    refine Nat.pos_of_ne_zero fun h0 => hst ?_
    rw [← hj, h0, pow_zero, Perm.one_apply]
  have hne : ∀ k, 0 < k → k < j → (Q ^ k) t ≠ t := by
    intro k hk0 hkj hk
    refine hmin (j - k) (by omega) ?_
    rw [← hj, ← Nat.sub_add_cancel hkj.le, pow_add, Perm.mul_apply, hk, Nat.sub_add_cancel hkj.le]
  have hiter : ∀ n : ℕ, ∃ k < j, ((swap s t * Q) ^ n) t = (Q ^ k) t := by
    intro n
    induction n with
    | zero => exact ⟨0, hj0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk, hkn⟩ := ih
      rw [pow_succ', Perm.mul_apply, hkn, Perm.mul_apply, ← Perm.mul_apply Q, ← pow_succ']
      rcases Nat.lt_or_ge (k + 1) (j) with hk1 | hk1
      · exact ⟨k + 1, hk1, swap_apply_of_ne_of_ne (hmin _ hk1) (hne _ k.succ_pos hk1)⟩
      · refine ⟨0, hj0, ?_⟩
        rw [show k + 1 = j by omega, hj, swap_apply_left, pow_zero, Perm.one_apply]
  intro h'
  obtain ⟨n, hn⟩ := h'.exists_nat_pow_eq
  obtain ⟨k, hk, hkn⟩ := hiter n
  exact hmin k hk (hkn.symm.trans hn)

variable {ι G : Type*} [AddCommGroup G]

/-- The permutation `z ↦ c (b⁻¹ (K − z))` of `G` along whose cycles Hall's exchange runs. -/
def exchPerm (c b : ι ≃ G) (K : G) : Perm G :=
  (Equiv.subLeft K).trans (b.symm.trans c)

theorem exchPerm_apply (c b : ι ≃ G) (K z : G) : exchPerm c b K z = c (b.symm (K - z)) := rfl

theorem exchPerm_symm_apply (c b : ι ≃ G) (K z : G) :
    (exchPerm c b K).symm z = K - b (c.symm z) := by
  apply (exchPerm c b K).injective
  rw [Equiv.apply_symm_apply, exchPerm_apply, sub_sub_cancel, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]

/-- Hall's exchange when `c u` is not in the cycle of `exchPerm` through `c v`: an injective
`c'` with `c' + a` injective. -/
theorem exists_injective_of_not_sameCycle (c b : ι ≃ G) (a : ι → G) {u v : ι} (huv : u ≠ v)
    (hb : ∀ i, i ≠ u → i ≠ v → b i = c i + a i)
    (hsum : b u + b v = c u + c v + a u + a v)
    (hcyc : ¬ (exchPerm c b (c u + c v + a u)).SameCycle (c v) (c u)) :
    ∃ c' : ι → G, Injective c' ∧ Injective fun i => c' i + a i := by
  classical
  set K := c u + c v + a u with hK
  set Q := exchPerm c b K with hQ
  have hCv : Q.SameCycle (c v) (c v) := Perm.SameCycle.refl _ _
  -- the values of `c' + a`, before the transposition `(u v)` of the indices
  let h : ι → G := fun j => if Q.SameCycle (c v) (c j) then K - c j else b j
  have key : ∀ z j, Q.SameCycle (c v) z → ¬ Q.SameCycle (c v) (c j) → K - z ≠ b j := by
    intro z j hz hj hzj
    refine hj ?_
    have : Q z = c j := by rw [hQ, exchPerm_apply, hzj, symm_apply_apply]
    rw [← this]
    exact Perm.sameCycle_apply_right.2 hz
  have hinj : Injective h := by
    intro i j hij
    simp only [h] at hij
    split_ifs at hij with hi hj hj
    · exact c.injective (sub_right_injective hij)
    · exact absurd hij (key _ _ hi hj)
    · exact absurd hij.symm (key _ _ hj hi)
    · exact b.injective hij
  let c' : ι → G := fun i => if Q.SameCycle (c v) (c i) then K - b i else c i
  have hc' : ∀ i, c' i + a i = h (swap u v i) := by
    intro i
    by_cases hiu : i = u
    · subst hiu
      simp only [c', h, swap_apply_left, hcyc, hCv, ↓reduceIte, hK]
      abel
    by_cases hiv : i = v
    · subst hiv
      simp only [c', h, swap_apply_right, hcyc, hCv, ↓reduceIte, hK]
      rw [show c u + c i + a u - b i + a i = (c u + c i + a u + a i) - b i by abel, ← hsum]
      abel
    rw [swap_apply_of_ne_of_ne hiu hiv]
    simp only [c', h]
    split_ifs
    · rw [hb i hiu hiv]
      abel
    · exact (hb i hiu hiv).symm
  refine ⟨c', fun i j hij => ?_, fun i j hij => ?_⟩
  · simp only [c'] at hij
    split_ifs at hij with hi hj hj
    · exact b.injective (sub_right_injective hij)
    · refine absurd ?_ hj
      have : Q.symm (c i) = c j := by rw [exchPerm_symm_apply, symm_apply_apply, hij]
      rw [← this]
      exact Perm.sameCycle_symm_apply_right.2 hi
    · refine absurd ?_ hi
      have : Q.symm (c j) = c i := by rw [exchPerm_symm_apply, symm_apply_apply, hij]
      rw [← this]
      exact Perm.sameCycle_symm_apply_right.2 hj
    · exact c.injective hij
  · have := (hc' i).symm.trans (hij.trans (hc' j))
    exact (swap u v).injective (hinj this)

/-- **Hall's exchange.** Let `c, b : ι ≃ G` with `b i = c i + a i` for all `i ≠ u, v` and
`b u + b v = c u + c v + a u + a v`. Then some injective `c'` makes `c' + a` injective. -/
theorem exists_injective_of_two_change [Finite G] (c b : ι ≃ G) (a : ι → G) {u v : ι} (huv : u ≠ v)
    (hb : ∀ i, i ≠ u → i ≠ v → b i = c i + a i)
    (hsum : b u + b v = c u + c v + a u + a v) :
    ∃ c' : ι → G, Injective c' ∧ Injective fun i => c' i + a i := by
  classical
  by_cases h : (exchPerm c b (c u + c v + a u)).SameCycle (c v) (c u)
  · let b₂ : ι ≃ G := (swap u v).trans b
    refine exists_injective_of_not_sameCycle c b₂ a huv (fun i hiu hiv => ?_) ?_ ?_
    · simp only [b₂, trans_apply, swap_apply_of_ne_of_ne hiu hiv, hb i hiu hiv]
    · simp only [b₂, trans_apply, swap_apply_left, swap_apply_right]
      rw [add_comm]
      exact hsum
    · have hQ : exchPerm c b₂ (c u + c v + a u) =
          swap (c u) (c v) * exchPerm c b (c u + c v + a u) := by
        ext z
        simp only [exchPerm_apply, Perm.mul_apply, b₂, symm_trans_apply, symm_swap]
        generalize b.symm (c u + c v + a u - z) = x
        rw [swap_apply_def, swap_apply_def]
        by_cases hxu : x = u
        · simp [hxu]
        by_cases hxv : x = v
        · simp [hxv, Ne.symm huv]
        simp [hxu, hxv]
      rw [hQ]
      exact not_sameCycle_swap_mul _ (c.injective.ne huv) h
  · exact exists_injective_of_not_sameCycle c b a huv hb hsum h

section Finite

variable [Fintype ι] [Fintype G]

/-- An injective map between finite types of the same cardinality, as an equivalence. -/
noncomputable def equivOfInjective (hcard : Fintype.card ι = Fintype.card G) (f : ι → G)
    (hf : Injective f) : ι ≃ G :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩)

/-- **M. Hall's theorem** (1952): if `|ι| = |G|` and `∑ a = 0`, there are bijections
`b, c : ι ≃ G` with `a i = b i − c i`. -/
theorem exists_equiv_sub_of_sum_eq_zero (hcard : Fintype.card ι = Fintype.card G) (a : ι → G)
    (ha : ∑ i, a i = 0) : ∃ b c : ι ≃ G, ∀ i, a i = b i - c i := by
  classical
  let e : ι ≃ G := Fintype.equivOfCardEq hcard
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨v⟩⟩
  · exact ⟨e, e, fun i => isEmptyElim i⟩
  suffices H : ∀ T : Finset ι, ∀ a : ι → G, ∑ i, a i = 0 → (∀ i, i ∉ T → i ≠ v → a i = 0) →
      ∃ c b : ι ≃ G, ∀ i, b i = c i + a i by
    obtain ⟨c, b, hcb⟩ := H univ a ha fun i hi => absurd (mem_univ i) hi
    exact ⟨b, c, fun i => by rw [hcb i, add_sub_cancel_left]⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro a ha hT
    have h0 : ∀ i, i ≠ v → a i = 0 := fun i hi => hT i (notMem_empty i) hi
    have hv : a v = 0 := by
      rwa [sum_eq_single v (fun i _ hi => h0 i hi) (fun h => absurd (mem_univ v) h)] at ha
    refine ⟨e, e, fun i => ?_⟩
    by_cases hi : i = v
    · rw [hi, hv, add_zero]
    · rw [h0 i hi, add_zero]
  | insert w T hw ih =>
    intro a ha hT
    by_cases hwv : w = v
    · refine ih a ha fun i hi hiv => hT i ?_ hiv
      rw [mem_insert, not_or]
      exact ⟨fun h => hiv (h.trans hwv), hi⟩
    -- move the entry at `w` into the entry at `v`
    let a₂ : ι → G := fun i => if i = w then 0 else if i = v then a v + a w else a i
    have ha₂ : ∑ i, a₂ i = 0 := by
      have hd : ∑ i, (a₂ i - a i) = 0 := by
        rw [sum_eq_add w v hwv (fun i _ hi => by simp [a₂, hi.1, hi.2])
          (fun h => absurd (mem_univ w) h) (fun h => absurd (mem_univ v) h)]
        simp only [a₂, Ne.symm hwv, ↓reduceIte]
        abel
      rwa [sum_sub_distrib, ha, sub_zero] at hd
    obtain ⟨c, b, hcb⟩ := ih a₂ ha₂ fun i hi hiv => by
      by_cases hiw : i = w
      · simp [a₂, hiw]
      · simp only [a₂, hiw, hiv, ↓reduceIte]
        exact hT i (by rw [mem_insert, not_or]; exact ⟨hiw, hi⟩) hiv
    obtain ⟨c', hc', hb'⟩ := exists_injective_of_two_change c b a hwv
      (fun i hiw hiv => by rw [hcb i]; simp [a₂, hiw, hiv])
      (by rw [hcb w, hcb v]; simp only [a₂, Ne.symm hwv, ↓reduceIte]; abel)
    exact ⟨equivOfInjective hcard c' hc', equivOfInjective hcard _ hb', fun i => rfl⟩

/-- **M. Hall's theorem** with its converse: for `|ι| = |G|`, a family `a : ι → G` sums to zero
if and only if `a i = b i − c i` for two bijections `b, c : ι ≃ G`. -/
theorem sum_eq_zero_iff_exists_equiv_sub (hcard : Fintype.card ι = Fintype.card G)
    (a : ι → G) : ∑ i, a i = 0 ↔ ∃ b c : ι ≃ G, ∀ i, a i = b i - c i := by
  refine ⟨exists_equiv_sub_of_sum_eq_zero hcard a, ?_⟩
  rintro ⟨b, c, h⟩
  simp only [h, sum_sub_distrib]
  rw [show ∑ i, b i = ∑ x : G, x from Equiv.sum_comp b id,
    show ∑ i, c i = ∑ x : G, x from Equiv.sum_comp c id, sub_self]

/-- **M. Hall's theorem**, indexed by the group: if `|ι| = |G|` and `∑ a = 0`, there is a
bijection `π : G ≃ ι` such that `g ↦ a (π g) + g` is a bijection of `G`. -/
theorem exists_equiv_bijective_add (hcard : Fintype.card ι = Fintype.card G) (a : ι → G)
    (ha : ∑ i, a i = 0) : ∃ π : G ≃ ι, Bijective fun g => a (π g) + g := by
  obtain ⟨b, c, h⟩ := exists_equiv_sub_of_sum_eq_zero hcard a ha
  refine ⟨c.symm, ?_⟩
  have : (fun g => a (c.symm g) + g) = fun g => b (c.symm g) := by
    funext g
    rw [h, apply_symm_apply, sub_add_cancel]
  rw [this]
  exact b.bijective.comp c.symm.bijective

end Finite

end HallZeroSum

end TopComb
