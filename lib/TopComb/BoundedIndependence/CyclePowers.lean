module

public import TopComb.BoundedIndependence.ClawFree
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic

/-!
# Powers of cycles and rainbow independent sets

Let `G` be the graph on `ℤ / (r + 1) n` in which two vertices are adjacent if their distance in the
cycle is at most `r`. This is the graph `G_{k,n}` of arXiv:1912.12605 with `k = 2r`. It is
claw-free, and it is `2r`-regular for `n ≥ 2`. The independent sets with `n` elements are the
`r + 1` residue classes modulo `r + 1`.

For this graph the collapsibility number and the Leray number of the complex `Iₙ(G)` are both
`(r + 1) (n - 1)`, and `(r + 1) (n - 1) + 1` independent sets are needed for a rainbow independent
set with `n` elements. So the bound for claw-free graphs is attained for even `Δ`.

* `TopComb.BoundedIndependence.cyclePower N r`: the `r`-th power of the cycle on `ℤ / N`;
* `TopComb.BoundedIndependence.residueClass r n i`: the residue classes modulo `r + 1`;
* `TopComb.BoundedIndependence.isIndepSet_cyclePower_iff_exists`: the independent sets with `n`
  elements are the residue classes;
* `TopComb.BoundedIndependence.isClawFree_cyclePower`,
  `TopComb.BoundedIndependence.isRegularOfDegree_cyclePower`;
* `TopComb.BoundedIndependence.rainbowIndepNumber_cyclePower`: **`f_G(n) = (r + 1) (n - 1) + 1`**;
* `TopComb.BoundedIndependence.lerayNumber_cyclePower`,
  `TopComb.BoundedIndependence.collapsibilityNumber_cyclePower`:
  **`L(Iₙ(G)) = C(Iₙ(G)) = (r + 1) (n - 1)`**.

The lower bound for the Leray number is a consequence of the lower bound for `f_G(n)`, which uses
`n - 1` copies of each residue class.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Section 7.1.
* R. Aharoni, J. Briggs, J. Kim, M. Kim, *Rainbow independent sets in certain classes of graphs*,
  arXiv:1909.13143.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray

namespace TopComb.BoundedIndependence

/-! ### The graphs -/

/-- The `r`-th power of the cycle on `ℤ / N`: two different vertices are adjacent if they differ by
one of the numbers `1, …, r`. For `N = (k / 2 + 1) n` and `r = k / 2` this is the graph `G_{k,n}` of
arXiv:1912.12605. -/
def cyclePower (N r : ℕ) : SimpleGraph (ZMod N) :=
  SimpleGraph.circulantGraph ((Nat.cast : ℕ → ZMod N) '' Set.Icc 1 r)

theorem cyclePower_adj {N r : ℕ} {x y : ZMod N} :
    (cyclePower N r).Adj x y ↔ x ≠ y ∧ ∃ i ≤ r, x = y + i ∨ y = x + i := by
  rw [cyclePower, SimpleGraph.circulantGraph_adj]
  refine and_congr_right fun hxy => ?_
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi.2, .inl (by rw [h]; ring)⟩
    · exact ⟨i, hi.2, .inr (by rw [h]; ring)⟩
  · rintro ⟨i, hi, h | h⟩
    · refine .inl ⟨i, ⟨Nat.one_le_iff_ne_zero.2 fun h0 => hxy ?_, hi⟩, by rw [h]; ring⟩
      rw [h, h0, Nat.cast_zero, add_zero]
    · refine .inr ⟨i, ⟨Nat.one_le_iff_ne_zero.2 fun h0 => hxy ?_, hi⟩, by rw [h]; ring⟩
      rw [h, h0, Nat.cast_zero, add_zero]

/-- Two vertices `v + i` and `v + j` with `i ≤ j ≤ i + r` are equal or adjacent. -/
theorem eq_or_adj_of_le {N r i j : ℕ} (v : ZMod N) (hij : i ≤ j) (hj : j ≤ i + r) :
    v + i = v + j ∨ (cyclePower N r).Adj (v + i) (v + j) := by
  refine or_iff_not_imp_left.2 fun h => cyclePower_adj.2 ⟨h, j - i, by omega, .inr ?_⟩
  rw [Nat.cast_sub hij]
  ring

theorem isClawFree_cyclePower (N r : ℕ) : IsClawFree (cyclePower N r) := by
  classical
  intro v s hs hsi
  -- the neighbours on each side of `v` are equal or adjacent
  have hside : ∀ e : ZMod N, #{u ∈ s | ∃ i ≤ r, u = e + i} ≤ 1 := fun e =>
    card_le_one.2 fun a ha b hb => by
      obtain ⟨ha, i, hi, rfl⟩ := mem_filter.1 ha
      obtain ⟨hb, j, hj, rfl⟩ := mem_filter.1 hb
      by_contra hab
      rcases le_total i j with hij | hij
      · exact hsi ha hb hab ((eq_or_adj_of_le e hij (by omega)).resolve_left hab)
      · exact hsi hb ha (Ne.symm hab) ((eq_or_adj_of_le e hij (by omega)).resolve_left
          (Ne.symm hab))
  have hcov : s ⊆ {u ∈ s | ∃ i ≤ r, u = v + i} ∪ {u ∈ s | ∃ i ≤ r, u = (v - r) + i} := by
    intro u hu
    obtain ⟨-, i, hi, h | h⟩ := cyclePower_adj.1 (hs u hu)
    · refine mem_union_right _ (mem_filter.2 ⟨hu, r - i, by omega, ?_⟩)
      rw [Nat.cast_sub hi, h]
      ring
    · exact mem_union_left _ (mem_filter.2 ⟨hu, i, hi, h⟩)
  exact (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add (hside v) (hside _)))

/-- Different numbers less than `N` give different vertices `v + i`. -/
theorem add_natCast_injOn {N : ℕ} (v : ZMod N) :
    Set.InjOn (fun i : ℕ => v + i) (Set.Iio N) := fun i hi j hj h => by
  have h1 : (i : ZMod N) = j := add_left_cancel h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
  exact h1

theorem mem_image_sub_add {N : ℕ} (r : ℕ) (v : ZMod N) :
    v ∈ (range (2 * r + 1)).image fun i : ℕ => (v - r) + i :=
  mem_image.2 ⟨r, mem_range.2 (by omega), by ring⟩

section Finite

variable {N : ℕ} [NeZero N] (r : ℕ) [DecidableRel (cyclePower N r).Adj]

theorem neighborFinset_cyclePower (v : ZMod N) : (cyclePower N r).neighborFinset v =
    ((range (2 * r + 1)).image fun i : ℕ => (v - r) + i).erase v := by
  ext u
  rw [SimpleGraph.mem_neighborFinset, cyclePower_adj, mem_erase, ne_comm]
  refine and_congr_right fun _ => ?_
  rw [mem_image]
  constructor
  · rintro ⟨i, hi, h | h⟩
    · refine ⟨r - i, mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_sub hi, h]
      ring
    · refine ⟨r + i, mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_add, h]
      ring
  · rintro ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    rcases le_total i r with h | h
    · refine ⟨r - i, by omega, .inl ?_⟩
      rw [Nat.cast_sub h]
      ring
    · refine ⟨i - r, by omega, .inr ?_⟩
      rw [Nat.cast_sub h]
      ring

theorem degree_cyclePower_le (v : ZMod N) : (cyclePower N r).degree v ≤ 2 * r := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_cyclePower,
    card_erase_of_mem (mem_image_sub_add r v)]
  have := card_image_le (s := range (2 * r + 1)) (f := fun i : ℕ => (v - r) + (i : ZMod N))
  rw [card_range] at this
  omega

/-- The graph is `2r`-regular if the cycle has at least `2r + 1` vertices. -/
theorem isRegularOfDegree_cyclePower (hN : 2 * r + 1 ≤ N) :
    (cyclePower N r).IsRegularOfDegree (2 * r) := fun v => by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_cyclePower,
    card_erase_of_mem (mem_image_sub_add r v), card_image_of_injOn, card_range]
  · rfl
  · exact (add_natCast_injOn _).mono fun i hi => (mem_range.1 (mem_coe.1 hi)).trans_le hN

end Finite

/-! ### Independent sets -/

section IndepSets

variable (r n : ℕ)

/-- The residue modulo `r + 1` of a vertex of the cycle with `(r + 1) n` vertices. -/
def residue : ZMod ((r + 1) * n) →+* ZMod (r + 1) := ZMod.castHom (dvd_mul_right _ _) _

variable [NeZero n]

/-- The vertices of the cycle with `(r + 1) n` vertices with residue `i` modulo `r + 1`. -/
def residueClass (i : ZMod (r + 1)) : Finset (ZMod ((r + 1) * n)) := {x | residue r n x = i}

variable {r n}

theorem mem_residueClass {i : ZMod (r + 1)} {x : ZMod ((r + 1) * n)} :
    x ∈ residueClass r n i ↔ residue r n x = i := by simp [residueClass]

theorem isIndepSet_residueClass (i : ZMod (r + 1)) :
    (cyclePower ((r + 1) * n) r).IsIndepSet (residueClass r n i : Set (ZMod ((r + 1) * n))) := by
  intro x hx y hy hxy hadj
  obtain ⟨-, j, hj, h⟩ := cyclePower_adj.1 hadj
  have hx' := mem_residueClass.1 (mem_coe.1 hx)
  have hy' := mem_residueClass.1 (mem_coe.1 hy)
  have h0 : (j : ZMod (r + 1)) = 0 := by
    rcases h with h | h
    · rwa [h, map_add, hy', map_natCast, add_eq_left] at hx'
    · rwa [h, map_add, hx', map_natCast, add_eq_left] at hy'
  have h1 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 h0) (by omega)
  rw [h1, Nat.cast_zero, add_zero, add_zero] at h
  exact hxy (h.elim id Eq.symm)

/-- The arcs `{x, x + 1, …, x + r}` that start at the elements `x` of an independent set are
disjoint. -/
theorem injOn_arcs {J : Finset (ZMod ((r + 1) * n))}
    (hJ : (cyclePower ((r + 1) * n) r).IsIndepSet (J : Set (ZMod ((r + 1) * n)))) :
    Set.InjOn (fun p : ZMod ((r + 1) * n) × ℕ => p.1 + p.2) (J ×ˢ range (r + 1) : Finset _) := by
  have hN : r + 1 ≤ (r + 1) * n := Nat.le_mul_of_pos_right _ (NeZero.pos n)
  have key : ∀ x ∈ J, ∀ y ∈ J, ∀ i j : ℕ, i ≤ j → j < r + 1 →
      x + (i : ZMod ((r + 1) * n)) = y + j → x = y ∧ i = j := by
    intro x hx y hy i j hij hj h
    have h1 : x = y + ((j - i : ℕ) : ZMod ((r + 1) * n)) := by
      rw [Nat.cast_sub hij]
      linear_combination h
    have h2 : x = y := by
      by_contra hne
      exact hJ hx hy hne (cyclePower_adj.2 ⟨hne, j - i, by omega, .inl h1⟩)
    refine ⟨h2, ?_⟩
    rw [h2] at h
    exact add_natCast_injOn y (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
  rintro ⟨x, i⟩ hx ⟨y, j⟩ hy h
  obtain ⟨hx, hi⟩ := mem_product.1 (mem_coe.1 hx)
  obtain ⟨hy, hj⟩ := mem_product.1 (mem_coe.1 hy)
  rw [mem_range] at hi hj
  rcases le_total i j with hij | hij
  · obtain ⟨h1, h2⟩ := key x hx y hy i j hij hj h
    exact Prod.ext h1 h2
  · obtain ⟨h1, h2⟩ := key y hy x hx j i hij hi h.symm
    exact Prod.ext h1.symm h2.symm

theorem card_le_of_isIndepSet_cyclePower {J : Finset (ZMod ((r + 1) * n))}
    (hJ : (cyclePower ((r + 1) * n) r).IsIndepSet (J : Set (ZMod ((r + 1) * n)))) : #J ≤ n := by
  have h := card_le_univ ((J ×ˢ range (r + 1)).image
    fun p : ZMod ((r + 1) * n) × ℕ => p.1 + (p.2 : ZMod ((r + 1) * n)))
  rw [card_image_of_injOn (injOn_arcs hJ), card_product, card_range, ZMod.card, mul_comm] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.succ_pos r)

theorem card_residueClass (i : ZMod (r + 1)) : #(residueClass r n i) = n := by
  have h1 : ∑ i, #(residueClass r n i) = ∑ _i : ZMod (r + 1), n := by
    rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
    have h2 := card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod ((r + 1) * n))))
      (f := residue r n) (t := univ) fun x _ => mem_coe.2 (mem_univ _)
    rw [card_univ, ZMod.card] at h2
    exact h2.symm
  exact (sum_eq_sum_iff_of_le fun i _ =>
    card_le_of_isIndepSet_cyclePower (isIndepSet_residueClass i)).1 h1 i (mem_univ i)

/-- An independent set with `n` elements is a residue class modulo `r + 1`. -/
theorem residueClass_subset {J : Finset (ZMod ((r + 1) * n))}
    (hJ : (cyclePower ((r + 1) * n) r).IsIndepSet (J : Set (ZMod ((r + 1) * n)))) (hJn : #J = n)
    {x : ZMod ((r + 1) * n)} (hx : x ∈ J) : residueClass r n (residue r n x) ⊆ J := by
  have hN : r + 1 ≤ (r + 1) * n := Nat.le_mul_of_pos_right _ (NeZero.pos n)
  -- the arcs cover the cycle
  have hsurj : (J ×ˢ range (r + 1)).image
      (fun p : ZMod ((r + 1) * n) × ℕ => p.1 + (p.2 : ZMod ((r + 1) * n))) = univ := by
    rw [← card_eq_iff_eq_univ, card_image_of_injOn (injOn_arcs hJ), card_product, card_range,
      ZMod.card, mul_comm, hJn]
  -- the independent set is closed under the addition of `r + 1`
  have hstep : ∀ x ∈ J, x + ((r + 1 : ℕ) : ZMod ((r + 1) * n)) ∈ J := by
    intro x hx
    obtain ⟨⟨y, j⟩, hy, h⟩ := mem_image.1 (hsurj ▸ mem_univ (x + ((r + 1 : ℕ) : ZMod _)))
    obtain ⟨hy, hj⟩ := mem_product.1 hy
    rw [mem_range] at hj
    change y + (j : ZMod ((r + 1) * n)) = _ at h
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [← h, Nat.cast_zero, add_zero]
      exact hy
    · exfalso
      have h1 : y = x + ((r + 1 - j : ℕ) : ZMod ((r + 1) * n)) := by
        rw [Nat.cast_sub hj.le]
        linear_combination h
      by_cases hxy : x = y
      · rw [← hxy] at h1
        have h2 := (ZMod.natCast_eq_zero_iff _ _).1 (left_eq_add.1 h1)
        have := Nat.le_of_dvd (by omega) h2
        omega
      · exact hJ hx hy hxy (cyclePower_adj.2 ⟨hxy, r + 1 - j, by omega, .inr h1⟩)
  have hmul : ∀ k : ℕ, x + (((r + 1) * k : ℕ) : ZMod ((r + 1) * n)) ∈ J := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have := hstep _ ih
      rwa [add_assoc, ← Nat.cast_add, ← Nat.mul_succ] at this
  intro y hy
  have h1 : residue r n (y - x) = 0 := by
    rw [map_sub, mem_residueClass.1 hy, sub_self]
  rw [← ZMod.natCast_zmod_val (y - x), map_natCast, ZMod.natCast_eq_zero_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 := hmul k
  rwa [← hk, ZMod.natCast_zmod_val, add_sub_cancel] at h2

/-- **The independent sets with `n` elements** of the `r`-th power of the cycle with `(r + 1) n`
vertices are the residue classes modulo `r + 1`. -/
theorem isIndepSet_cyclePower_iff_exists {J : Finset (ZMod ((r + 1) * n))} :
    (cyclePower ((r + 1) * n) r).IsIndepSet (J : Set (ZMod ((r + 1) * n))) ∧ #J = n ↔
      ∃ i, J = residueClass r n i := by
  constructor
  · rintro ⟨hJ, hJn⟩
    obtain ⟨x, hx⟩ : J.Nonempty := card_pos.1 (by
      rw [hJn]
      exact NeZero.pos n)
    exact ⟨_, (eq_of_subset_of_card_le (residueClass_subset hJ hJn hx)
      (by rw [card_residueClass, hJn])).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨isIndepSet_residueClass i, card_residueClass i⟩

/-- The faces of `Iₙ(G)` are the sets that contain no residue class. -/
theorem mem_boundedIndepComplex_cyclePower_iff {s : Finset (ZMod ((r + 1) * n))} :
    s ∈ boundedIndepComplex (cyclePower ((r + 1) * n) r) n ↔ ∀ i, ¬ residueClass r n i ⊆ s := by
  rw [← not_iff_not, notMem_boundedIndepComplex_iff]
  push Not
  constructor
  · rintro ⟨I, hI, h⟩
    obtain ⟨i, rfl⟩ := isIndepSet_cyclePower_iff_exists.1 h
    exact ⟨i, hI⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, hi, isIndepSet_cyclePower_iff_exists.2 ⟨i, rfl⟩⟩

theorem card_le_of_mem_boundedIndepComplex_cyclePower {s : Finset (ZMod ((r + 1) * n))}
    (hs : s ∈ boundedIndepComplex (cyclePower ((r + 1) * n) r) n) : #s ≤ (r + 1) * (n - 1) := by
  rw [mem_boundedIndepComplex_cyclePower_iff] at hs
  rw [card_eq_sum_card_fiberwise (f := residue r n) (t := univ) fun x _ => mem_coe.2 (mem_univ _)]
  refine (sum_le_card_nsmul univ _ (n - 1) fun i _ => ?_).trans
    (by rw [card_univ, ZMod.card, smul_eq_mul])
  have h1 : {x ∈ s | residue r n x = i} ⊂ residueClass r n i := by
    refine ⟨fun x hx => mem_residueClass.2 (mem_filter.1 hx).2, fun h => hs i fun x hx => ?_⟩
    exact (mem_filter.1 (h hx)).1
  have h2 := card_lt_card h1
  rw [card_residueClass] at h2
  omega

end IndepSets

/-! ### Rainbow independent sets and the Leray number -/

section Numbers

variable (r n : ℕ) [NeZero n]

/-- The family with `n - 1` copies of each residue class has no rainbow independent set with `n`
elements. -/
theorem not_hasRainbowIndepSets_cyclePower :
    ¬ HasRainbowIndepSets (cyclePower ((r + 1) * n) r) n ((r + 1) * (n - 1)) := by
  intro h
  let e : Fin ((r + 1) * (n - 1)) ≃ ZMod (r + 1) × Fin (n - 1) := finProdFinEquiv.symm
  obtain ⟨I, ⟨c, hc, hcI⟩, hI⟩ := h (fun a => residueClass r n (e a).1)
    (fun a => isIndepSet_residueClass _) fun a => card_residueClass _
  obtain ⟨i, rfl⟩ := isIndepSet_cyclePower_iff_exists.1 hI
  have h1 : Function.Injective fun x : residueClass r n i => (e (c x)).2 := fun x y hxy => by
    refine hc (e.injective (Prod.ext ?_ hxy))
    rw [← mem_residueClass.1 (hcI x), ← mem_residueClass.1 (hcI y), mem_residueClass.1 x.2,
      mem_residueClass.1 y.2]
  have h2 := Fintype.card_le_of_injective _ h1
  rw [Fintype.card_coe, card_residueClass, Fintype.card_fin] at h2
  have := NeZero.pos n
  omega

theorem mul_add_one_le_rainbowIndepNumber_cyclePower :
    (((r + 1) * (n - 1) + 1 : ℕ) : ℕ∞) ≤ rainbowIndepNumber (cyclePower ((r + 1) * n) r) n := by
  rw [Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top _), ← not_le,
    rainbowIndepNumber_le_iff]
  exact not_hasRainbowIndepSets_cyclePower r n

/-- **Rainbow independent sets in powers of cycles** (Section 7.1 of arXiv:1912.12605, after
R. Aharoni, J. Briggs, J. Kim and M. Kim): `f_G(n) = (r + 1) (n - 1) + 1` for the `r`-th power of
the cycle with `(r + 1) n` vertices. So the bound of `IsClawFree.rainbowIndepNumber_le` is attained
for the even number `Δ = 2r`. -/
theorem rainbowIndepNumber_cyclePower :
    rainbowIndepNumber (cyclePower ((r + 1) * n) r) n = (((r + 1) * (n - 1) + 1 : ℕ) : ℕ∞) := by
  classical
  refine le_antisymm ?_ (mul_add_one_le_rainbowIndepNumber_cyclePower r n)
  refine ((isClawFree_cyclePower _ r).rainbowIndepNumber_le (degree_cyclePower_le r) n).trans ?_
  rw [show (2 * r + 2) * (n - 1) / 2 = (r + 1) * (n - 1) by
    rw [show (2 * r + 2) * (n - 1) = 2 * ((r + 1) * (n - 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos]]

/-- **The Leray number for powers of cycles** (Proposition 7.1 of arXiv:1912.12605):
`L(Iₙ(G)) = (r + 1) (n - 1)` over every field, for the `r`-th power `G` of the cycle with
`(r + 1) n` vertices. -/
theorem lerayNumber_cyclePower [LinearOrder (ZMod ((r + 1) * n))] (K : Type*) [Field K] :
    lerayNumber K (boundedIndepComplex (cyclePower ((r + 1) * n) r) n) =
      (((r + 1) * (n - 1) : ℕ) : ℕ∞) := by
  refine le_antisymm (isLeray_of_card_le fun s hs =>
    card_le_of_mem_boundedIndepComplex_cyclePower hs).lerayNumber_le ?_
  have h := (mul_add_one_le_rainbowIndepNumber_cyclePower r n).trans
    (rainbowIndepNumber_le_lerayNumber_add_one K)
  rw [Nat.cast_add_one] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h

/-- **The collapsibility number for powers of cycles** (Section 7.1 of arXiv:1912.12605):
`C(Iₙ(G)) = (r + 1) (n - 1)` for the `r`-th power `G` of the cycle with `(r + 1) n` vertices. -/
theorem collapsibilityNumber_cyclePower :
    collapsibilityNumber (boundedIndepComplex (cyclePower ((r + 1) * n) r) n) =
      (((r + 1) * (n - 1) : ℕ) : ℕ∞) := by
  refine le_antisymm (isCollapsible_of_card_le (Set.toFinite _) fun s hs =>
    card_le_of_mem_boundedIndepComplex_cyclePower hs).collapsibilityNumber_le ?_
  have h := (mul_add_one_le_rainbowIndepNumber_cyclePower r n).trans
    rainbowIndepNumber_le_collapsibilityNumber_add_one
  rw [Nat.cast_add_one] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h

end Numbers

end TopComb.BoundedIndependence
