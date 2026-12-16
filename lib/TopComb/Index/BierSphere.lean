module

public import TopComb.Index.Spaces

@[expose] public section

/-!
# The coindex of the deleted join of a self-dual skeleton

Let `K = Δ_{2n+2}^{(n)}` be the `n`-skeleton of the simplex on `2n + 3` vertices. A set of
vertices is a face of `K` exactly when its complement is not, so the deleted join `K^{*2}_Δ` is the
Bier sphere of `K`, a triangulation of `S^{2n+1}` on which the exchange of the factors is a free
simplicial involution (A. Björner, A. Paffenholz, J. Sjöstrand, G. M. Ziegler, *Bier spheres and
posets*, arXiv:math/0311356, Theorem 4.1 and Proposition 6.1; J. Matoušek, *Using the Borsuk–Ulam
Theorem*, Section 5.6). In coordinates, `K^{*2}_Δ = TopComb.Z2.skeletonDeletedJoin (2n+2) n`: the
points `t x ⊕ (1 - t) y` of `(Δ_{2n+2})^{*2}_Δ` whose factors `x`, `y` have at most `n + 1`
nonzero coordinates each, that is, the vectors `t x - (1 - t) y` of the boundary of the
cross-polytope with at most `n + 1` positive and at most `n + 1` negative coordinates.

The index of this space is at most `2n + 1` (`TopComb.Z2.indexLE_skeletonDeletedJoin`). This module
proves that its coindex is at least `2n + 1` by an explicit odd map from `S^{2n+1}`, which needs
neither the homeomorphism with the sphere nor a shelling. For `u ∈ S^{2n+1} ⊂ ℝ^{2n+2}` let
`y = (u, 0) ∈ ℝ^{2n+3}` and let `med y` be its median, the `(n + 2)`-nd largest coordinate. The
vector `y - (med y) 𝟙` has at most `n + 1` positive coordinates (those above the median) and at
most `n + 1` negative ones (those below it); it is nonzero, because `y` is not constant (its last
coordinate is `0` and `u ≠ 0`); and it is odd in `u`, because `med (-y) = -med y`. Normalizing it
on the boundary of the cross-polytope and splitting it into its positive and negative parts gives
an odd map `S^{2n+1} → K^{*2}_Δ`.

The median is `max_{|S| = n+2} min_{i ∈ S} yᵢ`, a continuous function of `y`. It is the only real
number `m` with at most `n + 1` coordinates above and at most `n + 1` below it
(`TopComb.Z2.BierSphere.eq_median_of_card`), which gives `med (-y) = -med y`.

* `TopComb.Z2.BierSphere.median`, `TopComb.Z2.BierSphere.continuous_median`,
  `TopComb.Z2.BierSphere.median_neg`;
* `TopComb.Z2.coindexGE_skeletonDeletedJoin`: `coind K^{*2}_Δ ≥ 2n + 1`;
* `TopComb.Z2.ind_skeletonDeletedJoin`, `TopComb.Z2.coind_skeletonDeletedJoin`,
  `TopComb.Z2.ht_skeletonDeletedJoin`: `ind = coind = ht = 2n + 1`.
-/

noncomputable section

open Finset Topology

namespace TopComb.Z2

open Examples

/-! ### The median of `2n + 3` numbers -/

namespace BierSphere

theorem nonempty_powersetCard_median (n : ℕ) :
    (powersetCard (n + 2) (univ : Finset (Fin (2 * n + 2 + 1)))).attach.Nonempty :=
  attach_nonempty_iff.2 (powersetCard_nonempty.2 (by simp; omega))

theorem nonempty_of_mem_powersetCard_median {n : ℕ} {S : Finset (Fin (2 * n + 2 + 1))}
    (hS : S ∈ powersetCard (n + 2) (univ : Finset (Fin (2 * n + 2 + 1)))) : S.Nonempty :=
  card_pos.1 (by rw [(mem_powersetCard.1 hS).2]; omega)

/-- The median of `2n + 3` real numbers, `max_{|S| = n+2} min_{i ∈ S} yᵢ`: the `(n + 2)`-nd
largest coordinate. -/
def median (n : ℕ) (y : Fin (2 * n + 2 + 1) → ℝ) : ℝ :=
  (powersetCard (n + 2) univ).attach.sup' (nonempty_powersetCard_median n)
    fun S => S.1.inf' (nonempty_of_mem_powersetCard_median S.2) y

theorem continuous_median (n : ℕ) : Continuous (median n) := by
  unfold median
  refine Continuous.finset_sup'_apply _ fun S _ => ?_
  exact Continuous.finset_inf'_apply _ fun i _ => continuous_apply i

/-- At most `n + 1` coordinates lie above the median. -/
theorem card_lt_median_le (n : ℕ) (y : Fin (2 * n + 2 + 1) → ℝ) :
    #(univ.filter fun i => median n y < y i) ≤ n + 1 := by
  by_contra! h
  obtain ⟨S, hSF, hS⟩ := exists_subset_card_eq (show n + 2 ≤ #(univ.filter
    fun i => median n y < y i) by omega)
  have hSmem : S ∈ powersetCard (n + 2) (univ : Finset (Fin (2 * n + 2 + 1))) :=
    mem_powersetCard.2 ⟨subset_univ S, hS⟩
  have hle : S.inf' (nonempty_of_mem_powersetCard_median hSmem) y ≤ median n y :=
    le_sup' (f := fun S : {x // x ∈ powersetCard (n + 2) univ} =>
      S.1.inf' (nonempty_of_mem_powersetCard_median S.2) y) (mem_attach _ ⟨S, hSmem⟩)
  have hlt : median n y < S.inf' (nonempty_of_mem_powersetCard_median hSmem) y :=
    (lt_inf'_iff _).2 fun i hi => (mem_filter.1 (hSF hi)).2
  exact hlt.not_ge hle

/-- At most `n + 1` coordinates lie below the median. -/
theorem card_gt_median_le (n : ℕ) (y : Fin (2 * n + 2 + 1) → ℝ) :
    #(univ.filter fun i => y i < median n y) ≤ n + 1 := by
  obtain ⟨S, -, hS⟩ := exists_mem_eq_sup' (nonempty_powersetCard_median n)
    fun S : {x // x ∈ powersetCard (n + 2) (univ : Finset (Fin (2 * n + 2 + 1)))} =>
      S.1.inf' (nonempty_of_mem_powersetCard_median S.2) y
  have hsub : (univ.filter fun i => y i < median n y) ⊆ univ \ S.1 := by
    intro i hi
    refine mem_sdiff.2 ⟨mem_univ i, fun hiS => ?_⟩
    have h1 := (mem_filter.1 hi).2
    have h2 : median n y ≤ y i := by
      rw [median, hS]
      exact inf'_le _ hiS
    exact h1.not_ge h2
  have hc := card_le_card hsub
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    (mem_powersetCard.1 S.2).2] at hc
  omega

/-- If `a < b` and at most `n + 1` coordinates lie below `b`, more than `n + 1` lie above `a`. -/
theorem lt_card_of_lt {n : ℕ} {y : Fin (2 * n + 2 + 1) → ℝ} {a b : ℝ} (hab : a < b)
    (hb : #(univ.filter fun i => y i < b) ≤ n + 1) :
    n + 1 < #(univ.filter fun i => a < y i) := by
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * n + 2 + 1))))
    (fun i => y i < b)
  rw [card_univ, Fintype.card_fin] at hsplit
  have hsub : (univ.filter fun i => ¬ y i < b) ⊆ univ.filter fun i => a < y i := by
    intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, hab.trans_le (not_lt.1 hi.2)⟩
  have := card_le_card hsub
  omega

/-- **The median is characterized by the counts**: a number with at most `n + 1` coordinates above
it and at most `n + 1` below it is the median. -/
theorem eq_median_of_card {n : ℕ} {y : Fin (2 * n + 2 + 1) → ℝ} {m : ℝ}
    (h₁ : #(univ.filter fun i => m < y i) ≤ n + 1)
    (h₂ : #(univ.filter fun i => y i < m) ≤ n + 1) : m = median n y := by
  rcases lt_trichotomy m (median n y) with h | h | h
  · exact absurd (lt_card_of_lt h (card_gt_median_le n y)) (by omega)
  · exact h
  · exact absurd (lt_card_of_lt h h₂) (by have := card_lt_median_le n y; omega)

/-- The median is odd: `med (-y) = -med y`. -/
theorem median_neg (n : ℕ) (y : Fin (2 * n + 2 + 1) → ℝ) : median n (-y) = -median n y := by
  refine (eq_median_of_card ?_ ?_).symm
  · have : (univ.filter fun i => -median n y < (-y) i) = univ.filter fun i => y i < median n y :=
      filter_congr fun i _ => by simp
    rw [this]
    exact card_gt_median_le n y
  · have : (univ.filter fun i => (-y) i < -median n y) = univ.filter fun i => median n y < y i :=
      filter_congr fun i _ => by simp
    rw [this]
    exact card_lt_median_le n y

end BierSphere

open BierSphere

/-! ### The odd map from `S^{2n+1}` -/

/-- The point `(u, 0) ∈ ℝ^{2n+3}` of `u ∈ S^{2n+1}`. -/
def padCoords {n : ℕ} (x : Sphere (2 * n + 1)) : Fin (2 * n + 2 + 1) → ℝ :=
  fun i => if h : (i : ℕ) < 2 * n + 2 then x.val ⟨i, h⟩ else 0

theorem continuous_padCoords (n : ℕ) : Continuous (padCoords (n := n)) := by
  refine continuous_pi fun i => ?_
  unfold padCoords
  split_ifs
  · exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val
  · exact continuous_const

theorem padCoords_neg {n : ℕ} (x : Sphere (2 * n + 1)) : padCoords (-x) = -padCoords x := by
  funext i
  by_cases h : (i : ℕ) < 2 * n + 2 <;> simp [padCoords, h]

/-- The centered vector `y - (med y) 𝟙` of `y = (u, 0)`. -/
def centerCoords {n : ℕ} (x : Sphere (2 * n + 1)) : Fin (2 * n + 2 + 1) → ℝ :=
  fun i => padCoords x i - median n (padCoords x)

theorem continuous_centerCoords (n : ℕ) : Continuous (centerCoords (n := n)) :=
  continuous_pi fun i => ((continuous_apply i).comp (continuous_padCoords n)).sub
    ((continuous_median n).comp (continuous_padCoords n))

theorem centerCoords_neg {n : ℕ} (x : Sphere (2 * n + 1)) :
    centerCoords (-x) = -centerCoords x := by
  ext i
  simp only [centerCoords, padCoords_neg, median_neg, Pi.neg_apply]
  ring

theorem centerCoords_ne_zero {n : ℕ} (x : Sphere (2 * n + 1)) : centerCoords x ≠ 0 := by
  intro h
  have hc (i : Fin (2 * n + 2 + 1)) : padCoords x i = median n (padCoords x) := by
    have := congrFun h i
    simp only [centerCoords, Pi.zero_apply, sub_eq_zero] at this
    exact this
  have hm : median n (padCoords x) = 0 := by
    rw [← hc (Fin.last _)]
    simp [padCoords]
  refine sphere_vector_ne_zero x (PiLp.ext fun j => ?_)
  have := hc ⟨j, by omega⟩
  simp only [padCoords, hm] at this
  simpa using this

theorem card_posSupp_centerCoords_le {n : ℕ} (x : Sphere (2 * n + 1)) :
    #(posSupp (centerCoords x)) ≤ n + 1 := by
  have : posSupp (centerCoords x) = univ.filter fun i =>
      median n (padCoords x) < padCoords x i :=
    filter_congr fun i _ => by simp [centerCoords]
  rw [this]
  exact card_lt_median_le n _

theorem card_negSupp_centerCoords_le {n : ℕ} (x : Sphere (2 * n + 1)) :
    #(negSupp (centerCoords x)) ≤ n + 1 := by
  have : negSupp (centerCoords x) = univ.filter fun i =>
      padCoords x i < median n (padCoords x) :=
    filter_congr fun i _ => by simp [centerCoords]
  rw [this]
  exact card_gt_median_le n _

/-- The positive and negative parts `(z⁺, z⁻)` of `z = crossNormalize w` for a nonzero vector `w`:
a point of the deleted join `J 2 N`. -/
def signedSplit {N : ℕ} (w : Fin (N + 1) → ℝ) : Fin 2 → Fin (N + 1) → ℝ :=
  ![posCoords (crossNormalize w), posCoords (-crossNormalize w)]

theorem signedSplit_mem {N : ℕ} {w : Fin (N + 1) → ℝ} (hw : w ≠ 0) : signedSplit w ∈ J 2 N := by
  set z := crossNormalize w
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> exact le_max_right _ _
  · simp only [Fin.sum_univ_two, signedSplit, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (posMass_add_posMass_neg z).trans (sum_abs_crossNormalize hw)
  · have h := (disjoint_posSupp_negSupp z).mono (supp_posCoords_subset z)
      ((supp_posCoords_subset (-z)).trans (posSupp_neg z).le)
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h
    · exact h.symm
    · exact (hij rfl).elim

theorem card_supp_signedSplit_zero_le {N : ℕ} {w : Fin (N + 1) → ℝ} (hw : w ≠ 0) :
    #(supp (signedSplit w 0)) ≤ #(posSupp w) := by
  refine card_le_card ?_
  rw [← posSupp_crossNormalize hw]
  exact supp_posCoords_subset _

theorem card_supp_signedSplit_one_le {N : ℕ} {w : Fin (N + 1) → ℝ} (hw : w ≠ 0) :
    #(supp (signedSplit w 1)) ≤ #(negSupp w) := by
  refine card_le_card ?_
  rw [← negSupp_crossNormalize hw, ← posSupp_neg]
  exact supp_posCoords_subset _

/-- The odd map `S^{2n+1} → (Δ_{2n+2}^{(n)})^{*2}_Δ`, `u ↦` the positive and negative parts of the
normalized centered vector `(u, 0) - med(u, 0) 𝟙`. -/
def sphereToSkeletonDeletedJoin (n : ℕ) :
    C(Sphere (2 * n + 1), skeletonDeletedJoin (2 * n + 2) n) where
  toFun x := ⟨SimplexDeletedJoin.mk ⟨signedSplit (centerCoords x),
    signedSplit_mem (centerCoords_ne_zero x)⟩,
    ⟨(card_supp_signedSplit_zero_le (centerCoords_ne_zero x)).trans
      (card_posSupp_centerCoords_le x),
    (card_supp_signedSplit_one_le (centerCoords_ne_zero x)).trans
      (card_negSupp_centerCoords_le x)⟩⟩
  continuous_toFun := by
    have hz : Continuous fun x : Sphere (2 * n + 1) => crossNormalize (centerCoords x) :=
      continuousOn_crossNormalize.comp_continuous (continuous_centerCoords n)
        centerCoords_ne_zero
    have hs : Continuous fun x : Sphere (2 * n + 1) => signedSplit (centerCoords x) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_posCoords.comp hz
      · exact continuous_posCoords.comp hz.neg
    exact ((SimplexDeletedJoin.continuous_mk _).comp (hs.subtype_mk _)).subtype_mk _

theorem sphereToSkeletonDeletedJoin_neg (n : ℕ) (x : Sphere (2 * n + 1)) :
    sphereToSkeletonDeletedJoin n (-x) = (-1 : ℤˣ) • sphereToSkeletonDeletedJoin n x := by
  refine Subtype.ext ?_
  change SimplexDeletedJoin.mk _ = (-1 : ℤˣ) • SimplexDeletedJoin.mk _
  rw [neg_one_smul_simplexDeletedJoin]
  refine Subtype.ext ?_
  change signedSplit (centerCoords (-x)) = tupAct (Equiv.swap 0 1) (signedSplit (centerCoords x))
  rw [centerCoords_neg]
  ext i v
  fin_cases i <;> simp [signedSplit, tupAct, crossNormalize_neg]

/-- **The deleted join of the `n`-skeleton of `Δ_{2n+2}` has coindex at least `2n + 1`**: the
positive and negative parts of the normalized vector `(u, 0) - med(u, 0) 𝟙` give an odd map from
`S^{2n+1}`. With the Bier sphere `(Δ_{2n+2}^{(n)})^{*2}_Δ ≅ S^{2n+1}` (Theorem 4.1 of
arXiv:math/0311356) this is the coindex of the sphere. -/
theorem coindexGE_skeletonDeletedJoin (n : ℕ) :
    CoindexGE (skeletonDeletedJoin (2 * n + 2) n) (2 * n + 1) :=
  ⟨sphereToSkeletonDeletedJoin n, sphereToSkeletonDeletedJoin_neg n⟩

/-- **The deleted join of the `n`-skeleton of `Δ_{2n+2}` has index `2n + 1`.** -/
theorem ind_skeletonDeletedJoin (n : ℕ) :
    ind (skeletonDeletedJoin (2 * n + 2) n) = (2 * n + 1 : ℕ) :=
  ind_eq_of_indexLE_of_coindexGE (indexLE_skeletonDeletedJoin n)
    (coindexGE_skeletonDeletedJoin n)

/-- **The deleted join of the `n`-skeleton of `Δ_{2n+2}` has coindex `2n + 1`.** -/
theorem coind_skeletonDeletedJoin (n : ℕ) :
    coind (skeletonDeletedJoin (2 * n + 2) n) = (2 * n + 1 : ℕ) :=
  coind_eq_of_indexLE_of_coindexGE (indexLE_skeletonDeletedJoin n)
    (coindexGE_skeletonDeletedJoin n)

/-- **The deleted join of the `n`-skeleton of `Δ_{2n+2}` has Stiefel–Whitney height `2n + 1`.** -/
theorem ht_skeletonDeletedJoin (n : ℕ) :
    ht (skeletonDeletedJoin (2 * n + 2) n) = (2 * n + 1 : ℕ) :=
  ht_eq_of_indexLE_of_coindexGE (indexLE_skeletonDeletedJoin n)
    (coindexGE_skeletonDeletedJoin n)

end TopComb.Z2
