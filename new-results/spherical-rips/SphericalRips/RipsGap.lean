import SphericalRips.RipsGapSimple
import SphericalRips.RipsUnique
import SphericalRips.RipsStationary

/-!
# The stationary gap (Theorem `thm:gap`, Corollary `cor:nopentstat`)

Manuscript, Section `sec:gap`. A stationary configuration is given in the stress form of
(MW2) (`StationaryDiam`, `IsStress`): labels `x : ι → ℝ^{n+1}` on the unit sphere with pair
bound `-α`, `α = -cos D`, and a nonzero nonnegative equilibrium stress `w` on tight pairs.
Repeated labels are allowed. Its *stressed support* (`stressedSupport`) is the finite set of
points carried by labels of positive stressed degree; after merging repeated labels it carries a
stress with positive degree at every point (`stressedSupport_spec`).

* `alpha_eq_of_pentFree`: **Corollary `cor:nopentstat`**. A stationary configuration in the
  no-small-circuit band whose point set is pentagon-free (no `d + 3` of its points have a
  balancing polygon with five or more vertices) has `α = 1/d`, i.e. diameter `ζ_n`; its
  stressed support is a regular simplex.
* `not_stationaryDiam_of_lt_rStar`: **Theorem `thm:gap`, first part.** There is no stationary
  diameter in `(ζ_n, r*_n)`, for `n ≥ 2`.
* `stressedSupport_congr_crit`: **Theorem `thm:gap`, second part.** At `D = r*_n` the stressed
  support of every stationary configuration is congruent to `X^*_d`.

The two halves of Theorem `thm:pent` enter as the propositions below, taken here as explicit
hypotheses so that this module does not depend on the threshold modules. Both are theorems:
they are discharged by `pentagonBound` and `pentagonEquality` (module `RipsThresholdBridge`),
and the unconditional forms of the results of this module are in `RipsFinal`.
* `PentagonBound n`: the inequality part of Theorem `thm:pent`: `d + 3` distinct points of
  `S^n` of diameter less than `r*_n` have a balancing polytope with at most four vertices (no
  `m`-gon with `m ≥ 5`).
* `PentagonEquality k`: the equality clause of Theorem `thm:pent`: `d + 3` distinct points of
  diameter at most `r*_n` whose balancing polytope has five or more vertices are congruent to
  `X^*_d`.

Vertices of balancing polytopes are counted as positive bases (`IsPosBasisPts`); within the
band these are exactly the vertices (`vertSupps_eq_posBases` and Lemma `lem:band`).
-/

noncomputable section

open Finset Module Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## Positive bases as sets of points -/

section PosBasis

variable {m : ℕ}

/-- A positive basis of `ℝ^m`: `m + 1` points carrying a dependence with positive coefficients
summing to one (the vertex supports of balancing polytopes in the band). -/
def IsPosBasisPts (B : Finset (Eu m)) : Prop :=
  B.card = m + 1 ∧ ∃ p : Eu m → ℝ, (∀ v ∈ B, 0 < p v) ∧ ∑ v ∈ B, p v = 1 ∧ ∑ v ∈ B, p v • v = 0

open Classical in
/-- The positive bases contained in `T`: the vertices of the balancing polytope `P(T)`. -/
def posBases (T : Finset (Eu m)) : Finset (Finset (Eu m)) := T.powerset.filter IsPosBasisPts

/-- A finite set of points is *pentagon-free* if no `m + 3 = d + 3` of its points have a
balancing polytope with five or more vertices (manuscript, before Corollary
`cor:nopentstat`; with Theorem `thm:pent` a polygon has at most five vertices). -/
def PentFreePts (P : Finset (Eu m)) : Prop :=
  ∀ T ⊆ P, T.card = m + 3 → (posBases T).card ≤ 4

theorem mem_posBases {T B : Finset (Eu m)} : B ∈ posBases T ↔ B ⊆ T ∧ IsPosBasisPts B := by
  classical
  simp [posBases]

/-- The vertex supports of `P(S)` inside `T ⊆ S` are exactly the positive bases in `T`. -/
theorem vertSupps_eq_posBases {S T : Finset (Eu m)} (hTS : T ⊆ S) :
    vertSupps id S T = posBases T := by
  classical
  ext B
  rw [mem_vertSupps, mem_posBases]
  constructor
  · rintro ⟨hBT, p, hp, rfl⟩
    refine ⟨hBT, hp.2, p, fun v hv => hp.1.pos_of_mem hv, ?_, ?_⟩
    · rw [spt, sum_filter_ne_zero, hp.1.2.2.1]
    · rw [← hp.1.2.2.2]
      exact sum_subset (spt_subset p) fun v _ hv => by
        rw [hp.1.eq_zero_of_not_mem hv, zero_smul]
  · rintro ⟨hBT, hcard, p, hpos, hsum, hsmul⟩
    have hBS := hBT.trans hTS
    set q : Eu m → ℝ := fun v => if v ∈ B then p v else 0 with hq
    have hqbal : IsBal id S q := by
      refine ⟨fun v => ?_, fun v hv => ?_, ?_, ?_⟩
      · simp only [hq]; split_ifs with h
        · exact (hpos v h).le
        · exact le_rfl
      · simp only [hq]; rw [ite_eq_right (fun h => hv (hBS h))]
      · rw [← sum_subset hBS (fun v _ hv => by simp [hq, hv])]
        rw [← hsum]; exact sum_congr rfl fun v hv => by simp [hq, hv]
      · rw [← sum_subset hBS (fun v _ hv => by simp [hq, hv])]
        rw [← hsmul]; exact sum_congr rfl fun v hv => by simp [hq, hv]
    have hspt : spt S q = B := by
      ext v
      simp only [mem_spt, hq]
      constructor
      · rintro ⟨-, h⟩; by_contra hv; simp [hv] at h
      · intro hv; exact ⟨hBS hv, by simp [hv, (hpos v hv).ne']⟩
    exact ⟨hBT, q, ⟨hqbal, by rw [hspt, hcard]⟩, hspt⟩

/-- In the band, the positive bases contained in `T` are exactly the supports of the extreme
points (vertices) of the balancing polytope `P(T)`, and distinct vertices have distinct
supports: `(posBases T).card` is the number of vertices of `P(T)`. -/
theorem mem_posBases_iff_extreme {T : Finset (Eu m)} (hN : NoSmall id T) (B : Finset (Eu m)) :
    B ∈ posBases T ↔ ∃ p ∈ Set.extremePoints ℝ {q | IsBal id T q}, spt T p = B := by
  classical
  rw [← vertSupps_eq_posBases (le_refl T), mem_vertSupps]
  constructor
  · rintro ⟨-, p, hp, rfl⟩
    exact ⟨p, (isVert_iff_mem_extremePoints hN p).mp hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨spt_subset p, p, (isVert_iff_mem_extremePoints hN p).mpr hp, rfl⟩

theorem extreme_eq_of_spt_eq {T : Finset (Eu m)} (hN : NoSmall id T) {p q : Eu m → ℝ}
    (hp : p ∈ Set.extremePoints ℝ {q | IsBal id T q})
    (hq : q ∈ Set.extremePoints ℝ {q | IsBal id T q}) (h : spt T p = spt T q) : p = q := by
  classical
  exact ((isVert_iff_mem_extremePoints hN q).mpr hq).eq_of_spt_eq hN
    ((isVert_iff_mem_extremePoints hN p).mpr hp) h

theorem fewVerts_of_pentFree {S : Finset (Eu m)} (h : PentFreePts S) : FewVerts id S :=
  fun T hTS hT => by rw [vertSupps_eq_posBases hTS]; exact h T hTS hT

theorem PentFreePts.mono {P Q : Finset (Eu m)} (h : PentFreePts P) (hQP : Q ⊆ P) :
    PentFreePts Q := fun T hT => h T (hT.trans hQP)

end PosBasis

/-! ## The two halves of Theorem `thm:pent` as propositions -/

/-- **Theorem `thm:pent`, inequality part, as a proposition** ("every set of
`d + 3` distinct points of `S^n` of diameter less than `ζ_{n-1}` whose balancing polytope is an
`m`-gon with `m ≥ 5` has `m = 5` and diameter at least `r*_n`"), in contrapositive form: `n + 4`
distinct unit vectors of `ℝ^{n+1}` with all pairwise inner products greater than
`-α*_n = cos r*_n` (diameter less than `r*_n`) contain at most four positive bases.
It holds for every `n ≥ 2`: `pentagonBound` (module `RipsThresholdBridge`). -/
def PentagonBound (n : ℕ) : Prop :=
  ∀ T : Finset (Eu (n + 1)), T.card = n + 4 → (∀ v ∈ T, ‖v‖ = 1) →
    (∀ v ∈ T, ∀ w ∈ T, v ≠ w → -alphaStar n < ⟪v, w⟫) → (posBases T).card ≤ 4

/-- **Theorem `thm:pent`, equality clause, as a proposition** (diameter `r*_n`
"with equality only for the configurations congruent to `X^*_d`"): `k + 5 = d + 3` distinct unit
vectors of `ℝ^{k+2}` with pair bound `-α*_{k+1}` (diameter at most `r*_{k+1}`) containing at
least five positive bases are the critical configuration up to a linear isometry.
It holds for every `k ≥ 1`: `pentagonEquality` (module `RipsThresholdBridge`). -/
def PentagonEquality (k : ℕ) : Prop :=
  ∀ T : Finset (Eu (k + 2)), T.card = k + 5 → (∀ v ∈ T, ‖v‖ = 1) →
    (∀ v ∈ T, ∀ w ∈ T, v ≠ w → -alphaStar (k + 1) ≤ ⟪v, w⟫) → 5 ≤ (posBases T).card →
      ∃ e : Idx k ≃ T, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i

/-! ## The stressed support -/

section Support

variable {m : ℕ} {ι : Type*} [Fintype ι]

open Classical in
/-- The stressed support: the points carried by labels of positive stressed degree. -/
def stressedSupport (x : ι → Eu m) (w : ι → ι → ℝ) : Finset (Eu m) :=
  (univ.filter (fun i => 0 < ∑ j, w i j)).image x

open Classical in
/-- The merged stress on the points of the support. -/
def mergedStress (x : ι → Eu m) (w : ι → ι → ℝ) (v u : Eu m) : ℝ :=
  ∑ i ∈ univ.filter (fun i => x i = v), ∑ j ∈ univ.filter (fun j => x j = u), w i j

theorem sum_fiber {E : Type*} [AddCommMonoid E] [DecidableEq (Eu m)] (x : ι → Eu m)
    (S : Finset (Eu m)) (f : ι → E) :
    ∑ u ∈ S, ∑ j ∈ univ.filter (fun j => x j = u), f j =
      ∑ j ∈ univ.filter (fun j => x j ∈ S), f j := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun j => x j ∈ S)) (t := S) (g := x)
    (fun j hj => (mem_filter.mp hj).2)]
  refine sum_congr rfl fun u hu => sum_congr ?_ fun _ _ => rfl
  ext j; simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨h ▸ hu, h⟩
  · exact fun h => h.2

/-- **The stressed support** (manuscript, §`subsec:critical`): merging repeated labels
and deleting labels of stressed degree zero gives a set of distinct unit vectors with pair bound
`-α`, carrying an equilibrium stress on tight pairs with positive degree at every point. -/
theorem stressedSupport_spec (x : ι → Eu m) (hx : IsUnit x) {α : ℝ} (hα : α ≠ -1)
    (hb : PairBound x α) {w : ι → ι → ℝ} (hw : IsStress x α w) (hw0 : w ≠ 0) :
    let S := stressedSupport x w
    let W := mergedStress x w
    S.Nonempty ∧ (∀ v ∈ S, ‖v‖ = 1) ∧ (∀ v ∈ S, ∀ u ∈ S, v ≠ u → -α ≤ ⟪v, u⟫) ∧
      (∀ v u, 0 ≤ W v u) ∧ (∀ v u, W v u ≠ 0 → u ∈ S ∧ v ≠ u ∧ ⟪v, u⟫ = -α) ∧
      (∀ v ∈ S, ∑ u ∈ S, W v u • u = (-α * ∑ u ∈ S, W v u) • v) ∧
      (∀ v ∈ S, 0 < ∑ u ∈ S, W v u) ∧ (∀ v u, W v u = W u v) := by
  classical
  intro S W
  obtain ⟨hsym, hnn, hsupp, heq⟩ := hw
  have hdeg0 : ∀ i, 0 ≤ ∑ j, w i j := fun i => sum_nonneg fun j _ => hnn i j
  have hmemS : ∀ i, 0 < ∑ j, w i j → x i ∈ S := fun i h =>
    mem_image_of_mem x (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hwpos : ∀ i j, w i j ≠ 0 → x i ∈ S ∧ x j ∈ S := by
    intro i j h
    have hij : 0 < w i j := lt_of_le_of_ne (hnn i j) (Ne.symm h)
    refine ⟨hmemS i (lt_of_lt_of_le hij (single_le_sum (fun l _ => hnn i l) (mem_univ j))),
      hmemS j (lt_of_lt_of_le (hsym i j ▸ hij) (single_le_sum (fun l _ => hnn j l)
        (mem_univ i)))⟩
  have hdegS : ∀ i, x i ∉ S → ∀ j, w i j = 0 := fun i hi j => by
    by_contra h; exact hi (hwpos i j h).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- nonempty: some label has positive degree
    by_contra hS
    rw [not_nonempty_iff_eq_empty] at hS
    apply hw0; funext i j
    exact hdegS i (by rw [hS]; exact notMem_empty _) j
  · intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact hx i
  · intro v hv u hu hvu
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    obtain ⟨j, -, rfl⟩ := mem_image.mp hu
    exact hb i j (fun e => hvu (by rw [e]))
  · intro v u; exact sum_nonneg fun i _ => sum_nonneg fun j _ => hnn i j
  · intro v u h
    obtain ⟨i, hi, h'⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨j, hj, h''⟩ := exists_ne_zero_of_sum_ne_zero h'
    have hiv := (mem_filter.mp hi).2
    have hju := (mem_filter.mp hj).2
    obtain ⟨hne, htight⟩ := hsupp i j h''
    have hin : ⟪v, u⟫ = -α := by rw [← hiv, ← hju]; exact htight
    refine ⟨hju ▸ (hwpos i j h'').2, fun e => ?_, hin⟩
    rw [e, real_inner_self_eq_norm_sq, ← hju, hx j] at hin
    exact hα (by linarith)
  · intro v _
    have e1 : ∑ u ∈ S, W v u • u = ∑ i ∈ univ.filter (fun i => x i = v),
        ∑ j, w i j • x j := by
      simp only [W, mergedStress, sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [show (∑ u ∈ S, ∑ j ∈ univ.filter (fun j => x j = u), w i j • u) =
          ∑ u ∈ S, ∑ j ∈ univ.filter (fun j => x j = u), w i j • x j from
        sum_congr rfl fun u _ => sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]]
      rw [sum_fiber x S (fun j => w i j • x j)]
      exact sum_subset (subset_univ _) fun j _ hj => by
        have : w i j = 0 := by
          by_contra h; exact hj (mem_filter.mpr ⟨mem_univ _, (hwpos i j h).2⟩)
        rw [this, zero_smul]
    have e2 : ∑ u ∈ S, W v u = ∑ i ∈ univ.filter (fun i => x i = v), ∑ j, w i j := by
      simp only [W, mergedStress]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_fiber x S (fun j => w i j)]
      exact sum_subset (subset_univ _) fun j _ hj => by
        by_contra h; exact hj (mem_filter.mpr ⟨mem_univ _, (hwpos i j h).2⟩)
    rw [e1, e2, mul_sum, sum_smul]
    refine sum_congr rfl fun i hi => ?_
    rw [heq i, (mem_filter.mp hi).2]
  · intro v hv
    obtain ⟨i₀, hi₀, rfl⟩ := mem_image.mp hv
    have hpos := (mem_filter.mp hi₀).2
    have e2 : ∑ u ∈ S, W (x i₀) u = ∑ i ∈ univ.filter (fun i => x i = x i₀), ∑ j, w i j := by
      simp only [W, mergedStress]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_fiber x S (fun j => w i j)]
      exact sum_subset (subset_univ _) fun j _ hj => by
        by_contra h; exact hj (mem_filter.mpr ⟨mem_univ _, (hwpos i j h).2⟩)
    rw [e2]
    exact lt_of_lt_of_le hpos (single_le_sum (fun i _ => hdeg0 i)
      (mem_filter.mpr ⟨mem_univ _, rfl⟩))
  · intro v u
    simp only [W, mergedStress]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hsym i j

/-- A *positively stressed set*: distinct unit vectors with pair bound `-α`, carrying an
equilibrium stress on tight pairs with positive stressed degree at every point (the stressed
support of a stationary configuration, manuscript §`subsec:critical`). -/
def IsStressedSet {m : ℕ} (S : Finset (Eu m)) (α : ℝ) : Prop :=
  S.Nonempty ∧ (∀ v ∈ S, ‖v‖ = 1) ∧ (∀ v ∈ S, ∀ u ∈ S, v ≠ u → -α ≤ ⟪v, u⟫) ∧
    ∃ W : Eu m → Eu m → ℝ, (∀ v u, 0 ≤ W v u) ∧
      (∀ v u, W v u ≠ 0 → u ∈ S ∧ v ≠ u ∧ ⟪v, u⟫ = -α) ∧
      (∀ v ∈ S, ∑ u ∈ S, W v u • u = (-α * ∑ u ∈ S, W v u) • v) ∧
      (∀ v ∈ S, 0 < ∑ u ∈ S, W v u) ∧ (∀ v u, W v u = W u v)

/-- The stressed support of a stationary configuration is a positively stressed set. -/
theorem isStressedSet_stressedSupport (x : ι → Eu m) (hx : IsUnit x) {α : ℝ} (hα : α ≠ -1)
    (hb : PairBound x α) {w : ι → ι → ℝ} (hw : IsStress x α w) (hw0 : w ≠ 0) :
    IsStressedSet (stressedSupport x w) α := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := stressedSupport_spec x hx hα hb hw hw0
  exact ⟨h1, h2, h3, _, h4, h5, h6, h7, h8⟩

/-- A positively stressed set in the band with no pentagonal two-face is a regular simplex. -/
theorem IsStressedSet.small_of_fewVerts {m : ℕ} {S : Finset (Eu m)} {α : ℝ}
    (hS : IsStressedSet S α) (hα : 0 < α) (hk : α * ((m : ℝ) - 1) < 1) (hF : FewVerts id S) :
    α * m = 1 ∧ S.card = m + 1 ∧ ∀ v ∈ S, ∀ u ∈ S, v ≠ u → ⟪v, u⟫ = -α := by
  classical
  obtain ⟨hne, hunit, hpair, W, hW0, hWt, hWeq, hWdeg, -⟩ := hS
  exact stressed_small_of_fewVerts (x := id) (fun _ _ _ _ e => e) hunit hα hk hpair W hW0 hWt
    hWeq hWdeg hF hne

/-- Every label of a stationary configuration is compatible with its stressed support. -/
theorem compatible_stressedSupport (x : ι → Eu m) (hx : IsUnit x) {α : ℝ} (hα : -1 ≤ α)
    (hb : PairBound x α) (w : ι → ι → ℝ) (i : ι) :
    ∀ v ∈ stressedSupport x w, -α ≤ ⟪x i, v⟫ := by
  classical
  intro v hv
  obtain ⟨j, -, rfl⟩ := mem_image.mp hv
  by_cases hij : i = j
  · subst hij; rw [real_inner_self_eq_norm_sq, hx i]; norm_num; linarith
  · exact hb i j hij

end Support

/-! ## Corollary `cor:nopentstat` -/

section Main

variable {ι : Type*} [Fintype ι]

/-- The stressed support carries the data of `stressed_small_of_fewVerts`. -/
theorem stressedSupport_small {m : ℕ} (x : ι → Eu m) (hx : IsUnit x) {α : ℝ} (hα : 0 < α)
    (hk : α * ((m : ℝ) - 1) < 1) (hb : PairBound x α) {w : ι → ι → ℝ} (hw : IsStress x α w)
    (hw0 : w ≠ 0) (hF : FewVerts id (stressedSupport x w)) :
    α * m = 1 ∧ (stressedSupport x w).card = m + 1 ∧
      ∀ v ∈ stressedSupport x w, ∀ u ∈ stressedSupport x w, v ≠ u → ⟪v, u⟫ = -α := by
  classical
  obtain ⟨hne, hunit, hpair, hW0, hWt, hWeq, hWdeg, -⟩ :=
    stressedSupport_spec x hx (by linarith) hb hw hw0
  exact stressed_small_of_fewVerts (x := id) (fun _ _ _ _ e => e) hunit hα hk hpair _ hW0 hWt
    hWeq hWdeg hF hne

/-- **Corollary `cor:nopentstat`.** A stationary configuration on `S^n` (stress form, any labels)
in the no-small-circuit band (`α = -cos D`, `0 < α < 1/n`) whose point set is pentagon-free has
`α = 1/(n+1)`, i.e. diameter `ζ_n`; its stressed support is a regular simplex of `n + 2`
points. -/
theorem alpha_eq_of_pentFree {n : ℕ} (x : ι → Eu (n + 1)) (hx : IsUnit x) {α : ℝ}
    (hα : 0 < α) (hk : α * n < 1) (hb : PairBound x α) {w : ι → ι → ℝ} (hw : IsStress x α w)
    (hw0 : w ≠ 0) (hpf : PentFreePts (Finset.univ.image x)) :
    α * (n + 1) = 1 ∧ (stressedSupport x w).card = n + 2 ∧
      ∀ v ∈ stressedSupport x w, ∀ u ∈ stressedSupport x w, v ≠ u → ⟪v, u⟫ = -α := by
  classical
  have hsub : stressedSupport x w ⊆ Finset.univ.image x :=
    image_subset_image (filter_subset _ _)
  have := stressedSupport_small x hx hα (by push_cast; linarith) hb hw hw0
    (fewVerts_of_pentFree (hpf.mono hsub))
  push_cast at this
  exact this

/-- `cos D` in the no-small-circuit band. -/
theorem band_of_mem {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (h1 : zeta n < D) (h2 : D < zeta (n - 1)) :
    1 / ((n : ℝ) + 1) < -cos D ∧ -cos D * n < 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz0 : 0 ≤ zeta n := arccos_nonneg _
  have hzp : zeta (n - 1) ≤ π := arccos_le_pi _
  have hc1 : cos D < cos (zeta n) := cos_lt_cos_of_nonneg_of_le_pi hz0 (h2.le.trans hzp) h1
  have hc2 : cos (zeta (n - 1)) < cos D :=
    cos_lt_cos_of_nonneg_of_le_pi (hz0.trans h1.le) hzp h2
  have e1 : cos (zeta n) = -1 / ((n : ℝ) + 1) := by
    rw [zeta, cos_arccos]
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  have hcast : (((n - 1 : ℕ) : ℝ) + 1) = n := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have e2 : cos (zeta (n - 1)) = -1 / (n : ℝ) := by
    rw [zeta, hcast, cos_arccos]
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  rw [e1] at hc1; rw [e2] at hc2
  constructor
  · have : 1 / ((n : ℝ) + 1) = -(-1 / ((n : ℝ) + 1)) := by ring
    linarith
  · have h3 : -1 < cos D * n := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mp hc2; linarith
    linarith

/-- **Corollary `cor:nopentstat`, diameter form.** For `ζ_n < D < ζ_{n-1}` no stationary
configuration (stress form, any labels) with a pentagon-free point set has diameter `D`. -/
theorem not_stationary_of_pentFree {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (h1 : zeta n < D)
    (h2 : D < zeta (n - 1)) (x : ι → Eu (n + 1)) (hx : IsUnit x) (hb : PairBound x (-cos D))
    {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0)
    (hpf : PentFreePts (Finset.univ.image x)) : False := by
  obtain ⟨hlo, hhi⟩ := band_of_mem hn h1 h2
  have hpos : 0 < -cos D := lt_of_le_of_lt (by positivity) hlo
  obtain ⟨he, -⟩ := alpha_eq_of_pentFree x hx hpos hhi hb hw hw0 hpf
  have : (1 : ℝ) < -cos D * (n + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hlo; linarith
  linarith

/-! ## Theorem `thm:gap` -/

theorem alphaStar_mul_lt {n : ℕ} (hn : 1 ≤ n) : alphaStar n * n < 1 := by
  have h2 := two_lt_sqrt5
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold alphaStar
  rw [one_div, inv_mul_lt_iff₀ (by linarith)]; linarith

theorem rStar_le_zeta_pred {n : ℕ} (hn : 1 ≤ n) : rStar n < zeta (n - 1) :=
  rStar_lt_zeta_pred hn

/-- Pentagon-freeness of a stressed support below `r*_n`, from `PentagonBound`. -/
theorem pentFree_of_bound {n : ℕ} (hP : PentagonBound n) {S : Finset (Eu (n + 1))}
    (hunit : ∀ v ∈ S, ‖v‖ = 1) {α : ℝ} (hα : α < alphaStar n)
    (hpair : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → -α ≤ ⟪v, u⟫) : PentFreePts S := by
  intro T hTS hT
  exact hP T (by rw [hT]) (fun v hv => hunit v (hTS hv))
    (fun v hv u hu hvu => by linarith [hpair v (hTS hv) u (hTS hu) hvu])

/-- **Theorem `thm:gap`, first part.** For `n ≥ 2` there is no stationary diameter of `S^n` in
the open interval `(ζ_n, r*_n)`, given the pentagon threshold `PentagonBound n` (Theorem
`thm:pent`; discharged by `pentagonBound`, unconditional form `stationary_gap` in `RipsFinal`).
Stationarity is the stress form `StationaryDiam` (any labels, repeated labels allowed), so this
excludes every configuration. -/
theorem not_stationaryDiam_of_lt_rStar {n : ℕ} (hn : 2 ≤ n) (hP : PentagonBound n) {D : ℝ}
    (h1 : zeta n < D) (h2 : D < rStar n) : ¬ StationaryDiam n D := by
  classical
  rintro ⟨-, -, ι, _, x, hx, hb, w, hw, hw0⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hlo, hhi⟩ := band_of_mem hn1 h1 (h2.trans (rStar_lt_zeta_pred hn1))
  have hpos : 0 < -cos D := lt_of_le_of_lt (by positivity) hlo
  -- `-cos D < α*_n`
  have hlt : -cos D < alphaStar n := by
    have hr := rStar_lt_pi hn1
    have hc : cos (rStar n) < cos D :=
      cos_lt_cos_of_nonneg_of_le_pi ((arccos_nonneg _).trans h1.le) hr.le h2
    rw [cos_rStar hn1] at hc; linarith
  obtain ⟨-, hunit, hpair, -⟩ := stressedSupport_spec x hx (by linarith) hb hw hw0
  have hF := fewVerts_of_pentFree (pentFree_of_bound hP hunit hlt hpair)
  obtain ⟨he, -⟩ := stressedSupport_small x hx hpos (by push_cast; linarith) hb hw hw0 hF
  push_cast at he
  have : (1 : ℝ) < -cos D * (n + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hlo; linarith
  linarith

/-- **Theorem `thm:gap`, second part, for a positively stressed set.** A positively stressed
set in `ℝ^{k+2}` at pair bound `-α*_{k+1}` (diameter `r*_{k+1}`) is congruent to `X^*_{k+2}`,
given `PentagonEquality k` (discharged by `pentagonEquality`; unconditional form
`IsStressedSet.congr_crit_of_rStar` in `RipsFinal`). -/
theorem IsStressedSet.congr_crit {k : ℕ} (hE : PentagonEquality k) {S : Finset (Eu (k + 2))}
    (hS : IsStressedSet S (alphaStar (k + 1))) :
    ∃ e : Idx k ≃ S, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i := by
  classical
  set α := alphaStar (k + 1) with hαdef
  have hα : 0 < α := alphaStar_pos (by omega)
  have hα1 : α ≤ 1 := alphaStar_le_one (by omega)
  have hunit := hS.2.1
  have hpair := hS.2.2.1
  -- a pentagonal two-face exists, since `α (k+2) ≠ 1`
  have hnotF : ¬ FewVerts id S := by
    intro hF
    have hk : α * (((k + 2 : ℕ) : ℝ) - 1) < 1 := by
      have := alphaStar_mul_lt (n := k + 1) (by omega)
      push_cast at this ⊢; linarith
    obtain ⟨he, -⟩ := hS.small_of_fewVerts hα hk hF
    have h2 := two_lt_sqrt5
    have h3 := sqrt5_lt_three
    have : 1 < α * ((k : ℝ) + 2) := by
      rw [hαdef, alphaStar]; push_cast
      rw [one_div, inv_mul_eq_div, one_lt_div (by linarith)]; linarith
    push_cast at he; linarith
  simp only [FewVerts, not_forall, not_le] at hnotF
  obtain ⟨T, hTS, hTcard, hT5⟩ := hnotF
  rw [vertSupps_eq_posBases hTS] at hT5
  obtain ⟨e, L, hL⟩ := hE T (by rw [hTcard]) (fun v hv => hunit v (hTS hv))
    (fun v hv u hu hvu => hpair v (hTS hv) u (hTS hu) hvu) (by omega)
  -- every point of `S` is a point of `T` (Lemma `lem:rigid`)
  have hST : S ⊆ T := by
    intro v hv
    have hcompat : ∀ i, -α ≤ ⟪L.symm v, crit k i⟫ := by
      intro i
      rw [← L.inner_map_map, L.apply_symm_apply, hL]
      by_cases h : v = e i
      · rw [h, real_inner_self_eq_norm_sq, hunit _ (hTS (e i).2)]; norm_num; linarith
      · exact hpair v hv _ (hTS (e i).2) h
    obtain ⟨i, hi⟩ := crit_rigid k (L.symm v)
      (by rw [LinearIsometryEquiv.norm_map]; exact hunit v hv) hcompat
    have : v = e i := by rw [← hL, ← hi, L.apply_symm_apply]
    rw [this]; exact (e i).2
  have hTeq : T = S := Subset.antisymm hTS hST
  subst hTeq
  exact ⟨e, L, hL⟩

/-- **Theorem `thm:gap`, second part.** For `n = k + 1 ≥ 1`, the stressed support of every
stationary configuration of diameter `r*_n` (stress form, any labels) is congruent to the
critical configuration `X^*_d`, given the equality clause `PentagonEquality k` of Theorem
`thm:pent` (discharged by `pentagonEquality`; unconditional form
`stressedSupport_congr_crit_of_rStar` in `RipsFinal`). The proof uses Proposition
`prop:nopentstat` (a pentagonal two-face must exist) and Lemma `lem:rigid` (`crit_rigid`: no
further point is compatible). -/
theorem stressedSupport_congr_crit {k : ℕ} (hE : PentagonEquality k)
    (x : ι → Eu (k + 2)) (hx : IsUnit x) (hb : PairBound x (alphaStar (k + 1)))
    {w : ι → ι → ℝ} (hw : IsStress x (alphaStar (k + 1)) w) (hw0 : w ≠ 0) :
    ∃ e : Idx k ≃ stressedSupport x w, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
      ∀ i, L (crit k i) = e i :=
  (isStressedSet_stressedSupport x hx
    (by have := alphaStar_pos (n := k + 1) (by omega); linarith) hb hw hw0).congr_crit hE

end Main

end SphericalRips
