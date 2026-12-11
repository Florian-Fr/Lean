module

public import TopComb.Unknot.Lemma20Contact

@[expose] public section

/-!
# The base step of Lemma 20 with contacts (for C3)

`TopComb.L20Contact.baseStepStmt` proves `BaseStepStmt`. The base simplex `Q × {lo}` of the
column `P = Q × [lo, top]` (`Q = conv B`) collapses onto `(y, lo)` for every `y ∈ int Q`. Every
step is a `StepC P`: a prism collapse with its contact with `∂P` recorded by a
`PrismFacetModel`.

## Edge cuts

Let `U` be an `n`-simplex in `Q`. Moving its vertex `U i` along the edge towards `U j` (to
`s • U i + (1 - s) • U j`) removes the cells
`R_T = {z | z only uses U i, U j, U T; s c_j ≤ (1 - s) c_i}` (`c` the `U`-coordinates), one for
each set `T` of the other vertices. These cells are removed in order of decreasing dimension
(`chain_iUnion_cells`). Each `R_T` is a horizontal corner prism: its direction is `U i - U j`, its
top is the face `conv (U i, U T)`, and its bottom is the cut `(1 - s) c_i = s c_j`.

A non-kept point of `R_T` uses every vertex `U i`, `U T` with positive weight. So a side facet
`F_m` of `Q` meets it only if `F_m` contains the top, and then `F_m` is either tangent (it also
contains `U j`) or the unique top facet. Uniqueness needs at most one `m` with `U i ∈ F_m` and
`U j ∉ F_m` (`cut_uniq`). `isCellR_cut` records all of this.

## The schedule

Measured in the `Q`-coordinates, a move of `U i` towards `U j` is allowed when the support of `U j`
has at most one element outside that of `U i`. Supports that are intervals `[l q, r q] ∋ q`, with
`l` and `r` monotone in steps of at most `1`, can always be enlarged by one allowed move
(`exists_move`). After finitely many moves every vertex lies in `int Q`. Then
`collapses_convexHull_point` finishes, by steps inside the interior of the base facet
(`chainC_base_interior`).
-/

noncomputable section

open Set Finset

namespace TopComb

namespace L20Contact

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Affine algebra -/

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Affine functionals commute with convex combinations. -/
theorem affine_sum_smul {G : Type*} [AddCommGroup G] [Module ℝ G] {ι : Type*} [Fintype ι]
    (f : G →ᵃ[ℝ] ℝ) (P : ι → G) (W : ι → ℝ) (hW : ∑ q, W q = 1) :
    f (∑ q, W q • P q) = ∑ q, W q * f (P q) := by
  rw [← Finset.affineCombination_eq_linear_combination _ _ _ hW,
    Finset.map_affineCombination _ _ _ hW, Finset.affineCombination_eq_linear_combination _ _ _ hW]
  simp [smul_eq_mul]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The coordinates of a convex combination of a basis. -/
theorem coord_sum_smul {G : Type*} [AddCommGroup G] [Module ℝ G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (U : AffineBasis ι ℝ G) (W : ι → ℝ) (hW : ∑ q, W q = 1) (q : ι) :
    U.coord q (∑ r, W r • U r) = W q := by
  rw [← Finset.affineCombination_eq_linear_combination _ _ _ hW]
  exact U.coord_apply_combination_of_mem (Finset.mem_univ q) hW

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- An affine functional in the coordinates of a basis. -/
theorem affine_eq_sum_coord {G : Type*} [AddCommGroup G] [Module ℝ G] {ι : Type*} [Fintype ι]
    (U : AffineBasis ι ℝ G) (f : G →ᵃ[ℝ] ℝ) (z : G) :
    f z = ∑ q, U.coord q z * f (U q) := by
  conv_lhs => rw [← U.linear_combination_coord_eq_self z]
  exact affine_sum_smul f U _ (U.sum_coord_apply_eq_one z)

/-! ### The cut cells -/

section Cut

variable {n : ℕ} (U : AffineBasis (Fin (n + 1)) ℝ F) (i j : Fin (n + 1))
  (T : Finset (Fin (n + 1)))

/-- The linear part of the cut prism: `(x, t) ↦ x₀ U j + ∑ x_{l+1} U (T l) + t (U i - U j)`. -/
def cutLin : ((Fin (T.card + 1) → ℝ) × ℝ) →ₗ[ℝ] F :=
  (((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (T.card + 1) => ℝ) 0).smulRight (U j)) +
    ∑ l : Fin T.card, (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (T.card + 1) => ℝ)
      l.succ).smulRight (U (T.orderEmbOfFin rfl l))).comp (LinearMap.fst ℝ _ ℝ) +
    (LinearMap.snd ℝ _ ℝ).smulRight (U i - U j)

theorem cutLin_apply (p : (Fin (T.card + 1) → ℝ) × ℝ) :
    cutLin U i j T p = p.1 0 • U j + ∑ l : Fin T.card, p.1 l.succ • U (T.orderEmbOfFin rfl l) +
      p.2 • (U i - U j) := by
  simp [cutLin]

/-- The weights of `cutLin p` on the vertices of `U`. -/
def cutW (p : (Fin (T.card + 1) → ℝ) × ℝ) (q : Fin (n + 1)) : ℝ :=
  (if q = i then p.2 else 0) + (if q = j then p.1 0 - p.2 else 0) +
    ∑ l : Fin T.card, if q = T.orderEmbOfFin rfl l then p.1 l.succ else 0

theorem cutLin_eq (p : (Fin (T.card + 1) → ℝ) × ℝ) :
    cutLin U i j T p = ∑ q, cutW i j T p q • U q := by
  simp only [cutW, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, cutLin_apply, sub_smul, smul_sub]
  abel

theorem sum_cutW (p : (Fin (T.card + 1) → ℝ) × ℝ) : ∑ q, cutW i j T p q = ∑ l, p.1 l := by
  simp only [cutW, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.sum_univ_succ (f := p.1)]
  ring

variable {i j T}

theorem cutW_i (hi : i ∉ T) (p : (Fin (T.card + 1) → ℝ) × ℝ) : cutW i j T p i = p.2 +
    (if i = j then p.1 0 - p.2 else 0) := by
  have : ∀ l, i ≠ T.orderEmbOfFin rfl l := fun l h => hi (h ▸ T.orderEmbOfFin_mem rfl l)
  simp [cutW, this]

theorem cutW_i' (hi : i ∉ T) (hij : i ≠ j) (p : (Fin (T.card + 1) → ℝ) × ℝ) :
    cutW i j T p i = p.2 := by
  rw [cutW_i hi, ite_eq_right hij, add_zero]

theorem cutW_j (hj : j ∉ T) (hij : i ≠ j) (p : (Fin (T.card + 1) → ℝ) × ℝ) :
    cutW i j T p j = p.1 0 - p.2 := by
  have : ∀ l, j ≠ T.orderEmbOfFin rfl l := fun l h => hj (h ▸ T.orderEmbOfFin_mem rfl l)
  simp [cutW, this, Ne.symm hij]

theorem cutW_T (hi : i ∉ T) (hj : j ∉ T) (p : (Fin (T.card + 1) → ℝ) × ℝ) (l : Fin T.card) :
    cutW i j T p (T.orderEmbOfFin rfl l) = p.1 l.succ := by
  have h1 : T.orderEmbOfFin rfl l ≠ i := fun h => hi (h ▸ T.orderEmbOfFin_mem rfl l)
  have h2 : T.orderEmbOfFin rfl l ≠ j := fun h => hj (h ▸ T.orderEmbOfFin_mem rfl l)
  simp only [cutW, h1, h2, ite_false, zero_add, (T.orderEmbOfFin rfl).injective.eq_iff]
  simp

theorem cutW_out {q : Fin (n + 1)} (hqi : q ≠ i) (hqj : q ≠ j) (hqT : q ∉ T)
    (p : (Fin (T.card + 1) → ℝ) × ℝ) : cutW i j T p q = 0 := by
  have : ∀ l, q ≠ T.orderEmbOfFin rfl l := fun l h => hqT (h ▸ T.orderEmbOfFin_mem rfl l)
  simp [cutW, hqi, hqj, this]

/-- Every vertex index is `i`, `j`, in `T`, or outside all three. -/
theorem cut_cases (q : Fin (n + 1)) :
    q = i ∨ q = j ∨ (∃ l, q = T.orderEmbOfFin rfl l) ∨ (q ≠ i ∧ q ≠ j ∧ q ∉ T) := by
  by_cases hqi : q = i
  · exact Or.inl hqi
  by_cases hqj : q = j
  · exact Or.inr (Or.inl hqj)
  by_cases hqT : q ∈ T
  · refine Or.inr (Or.inr (Or.inl ?_))
    have : q ∈ Set.range (T.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hqT
    obtain ⟨l, hl⟩ := this
    exact ⟨l, hl.symm⟩
  · exact Or.inr (Or.inr (Or.inr ⟨hqi, hqj, hqT⟩))

theorem coord_cutLin {p : (Fin (T.card + 1) → ℝ) × ℝ}
    (hp : ∑ l, p.1 l = 1) (q : Fin (n + 1)) : U.coord q (cutLin U i j T p) = cutW i j T p q := by
  classical
  rw [cutLin_eq]
  exact coord_sum_smul U _ (by rw [sum_cutW]; exact hp) q

variable (i j T)

/-- The cut cell `R_T`, in the coordinates of `U`. -/
def cutCell (s : ℝ) : Set F :=
  {z | (∀ q, 0 ≤ U.coord q z) ∧ (∀ q, q ≠ i → q ≠ j → q ∉ T → U.coord q z = 0) ∧
    s * U.coord j z ≤ (1 - s) * U.coord i z}

/-- The kept part of the cut cell: the cut and the faces missing a vertex of `T`. -/
def cutKept (s : ℝ) : Set F :=
  {z | z ∈ cutCell U i j T s ∧ ((1 - s) * U.coord i z = s * U.coord j z ∨ ∃ q ∈ T, U.coord q z = 0)}

/-- The bottom `a = s x₀` of the cut prism. -/
def cutA (s : ℝ) : (Fin (T.card + 1) → ℝ) →ᵃ[ℝ] ℝ :=
  (s • LinearMap.proj (R := ℝ) (φ := fun _ : Fin (T.card + 1) => ℝ) 0).toAffineMap

/-- The top `b = x₀` of the cut prism. -/
def cutB : (Fin (T.card + 1) → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (T.card + 1) => ℝ) 0).toAffineMap

@[simp] theorem cutA_apply (s : ℝ) (x : Fin (T.card + 1) → ℝ) : cutA T s x = s * x 0 := rfl

@[simp] theorem cutB_apply (x : Fin (T.card + 1) → ℝ) : cutB T x = x 0 := rfl

/-- The model point of a point of the cut cell. -/
def cutPt (z : F) : (Fin (T.card + 1) → ℝ) × ℝ :=
  (Fin.cons (U.coord i z + U.coord j z) fun l => U.coord (T.orderEmbOfFin rfl l) z, U.coord i z)

variable {i j T}

theorem cutW_cutPt (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j) {z : F}
    (hz : ∀ q, q ≠ i → q ≠ j → q ∉ T → U.coord q z = 0) (q : Fin (n + 1)) :
    cutW i j T (cutPt U i j T z) q = U.coord q z := by
  rcases cut_cases (T := T) (i := i) (j := j) q with rfl | rfl | ⟨l, rfl⟩ | ⟨hqi, hqj, hqT⟩
  · rw [cutW_i' hi hij]; rfl
  · rw [cutW_j hj hij]; simp [cutPt]
  · rw [cutW_T hi hj]; simp [cutPt]
  · rw [cutW_out hqi hqj hqT, hz q hqi hqj hqT]

theorem sum_cutPt (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j) {z : F}
    (hz : ∀ q, q ≠ i → q ≠ j → q ∉ T → U.coord q z = 0) : ∑ l, (cutPt U i j T z).1 l = 1 := by
  rw [← sum_cutW i j T]
  simp_rw [cutW_cutPt U hi hj hij hz]
  exact U.sum_coord_apply_eq_one z

theorem cutLin_cutPt (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j) {z : F}
    (hz : ∀ q, q ≠ i → q ≠ j → q ∉ T → U.coord q z = 0) : cutLin U i j T (cutPt U i j T z) = z := by
  classical
  refine U.ext_elem fun q => ?_
  rw [coord_cutLin U (i := i) (j := j) (sum_cutPt U hi hj hij hz), cutW_cutPt U hi hj hij hz]

/-- **The cut prism is the cut cell.** -/
theorem image_cutLin_prism (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j) {s : ℝ} (hs0 : 0 ≤ s) :
    cutLin U i j T '' prism (cutA T s) (cutB T) = cutCell U i j T s := by
  ext z
  constructor
  · rintro ⟨p, ⟨⟨hx0, hx1⟩, ha, hb⟩, rfl⟩
    simp only [cutA_apply, cutB_apply] at ha hb
    have hc := coord_cutLin U (i := i) (j := j) hx1
    refine ⟨fun q => ?_, fun q hqi hqj hqT => ?_, ?_⟩
    · rw [hc]
      rcases cut_cases (T := T) (i := i) (j := j) q with rfl | rfl | ⟨l, rfl⟩ | ⟨hqi, hqj, hqT⟩
      · rw [cutW_i' hi hij]; nlinarith [hx0 0]
      · rw [cutW_j hj hij]; linarith
      · rw [cutW_T hi hj]; exact hx0 _
      · rw [cutW_out hqi hqj hqT]
    · rw [hc, cutW_out hqi hqj hqT]
    · rw [hc, hc, cutW_i' hi hij, cutW_j hj hij]; nlinarith
  · rintro ⟨h0, hz, hcut⟩
    refine ⟨cutPt U i j T z, ⟨⟨fun l => ?_, sum_cutPt U hi hj hij hz⟩, ?_, ?_⟩,
      cutLin_cutPt U hi hj hij hz⟩
    · refine Fin.cases ?_ (fun l => ?_) l
      · simp only [cutPt, Fin.cons_zero]; linarith [h0 i, h0 j]
      · simp only [cutPt, Fin.cons_succ]; exact h0 _
    · simp only [cutA_apply, cutPt, Fin.cons_zero]; linarith
    · simp only [cutB_apply, cutPt, Fin.cons_zero]; linarith [h0 j]

/-- **The kept part of the cut prism is the kept part of the cut cell.** -/
theorem image_cutLin_kept (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j) {s : ℝ} (hs0 : 0 ≤ s) :
    cutLin U i j T '' prismKept (cutA T s) (cutB T) = cutKept U i j T s := by
  ext z
  constructor
  · rintro ⟨p, ⟨hp, hk⟩, rfl⟩
    refine ⟨(image_cutLin_prism U hi hj hij hs0) ▸ mem_image_of_mem _ hp, ?_⟩
    have hc := coord_cutLin U (i := i) (j := j) hp.1.2
    rw [hc, hc, cutW_i' hi hij, cutW_j hj hij]
    rcases hk with hk | ⟨l, hl⟩
    · left; simp only [cutA_apply] at hk; rw [hk]; ring
    · revert hl
      refine Fin.cases (fun hl => ?_) (fun l hl => ?_) l
      · left
        have h1 := hp.2.1
        have h2 := hp.2.2
        simp only [cutA_apply, cutB_apply] at h1 h2
        rw [hl] at h1 h2
        have : p.2 = 0 := by nlinarith
        rw [this, hl]; ring
      · right
        refine ⟨T.orderEmbOfFin rfl l, T.orderEmbOfFin_mem rfl l, ?_⟩
        rw [hc, cutW_T hi hj, hl]
  · rintro ⟨hz, hk⟩
    rw [← image_cutLin_prism U hi hj hij hs0] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    have hc := coord_cutLin U (i := i) (j := j) hp.1.2
    rw [hc, hc, cutW_i' hi hij, cutW_j hj hij] at hk
    rcases hk with hk | ⟨q, hqT, hq⟩
    · left; simp only [cutA_apply]; linarith
    · right
      rw [hc] at hq
      rcases cut_cases (T := T) (i := i) (j := j) q with rfl | rfl | ⟨l, rfl⟩ | ⟨-, -, hqT'⟩
      · exact absurd hqT hi
      · exact absurd hqT hj
      · rw [cutW_T hi hj] at hq; exact ⟨l.succ, hq⟩
      · exact absurd hqT hqT'

end Cut

/-! ### The cut cells are annotated collapse cells -/

section CutCell

variable {n : ℕ} (U : AffineBasis (Fin (n + 1)) ℝ F) (i j : Fin (n + 1))
  (T : Finset (Fin (n + 1)))

/-- The cut prism at height `lo`. -/
def cutMap (lo : ℝ) : ((Fin (T.card + 1) → ℝ) × ℝ) →ᵃ[ℝ] F × ℝ :=
  ((LinearMap.inl ℝ F ℝ).comp (cutLin U i j T)).toAffineMap + AffineMap.const ℝ _ ((0 : F), lo)

theorem cutMap_apply (lo : ℝ) (p : (Fin (T.card + 1) → ℝ) × ℝ) :
    cutMap U i j T lo p = (cutLin U i j T p, lo) := by
  simp [cutMap]

theorem cutMap_linear (lo : ℝ) :
    (cutMap U i j T lo).linear (0, 1) = (U i - U j, (0 : ℝ)) := by
  simp [cutMap, cutLin_apply]

theorem image_cutMap (lo : ℝ) (S : Set ((Fin (T.card + 1) → ℝ) × ℝ)) :
    cutMap U i j T lo '' S = base (cutLin U i j T '' S) lo := by
  ext q
  simp only [mem_image, base, mem_ofPred_eq, cutMap_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨⟨p, hp, hpq⟩, hq⟩
    exact ⟨p, hp, Prod.ext hpq hq.symm⟩

variable {U i j T} [FiniteDimensional ℝ F]

/-- **The cut cells are annotated collapse cells of the column.** The side facets of `Q` through
the top `conv (U i, U T)` are tangent if they contain `U j` as well, and otherwise there is at
most one of them (`huniq`), the top facet. -/
theorem isCellR_cut (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ} (hlt : lo < top)
    (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hUQ : ∀ q r, 0 ≤ B.coord r (U q))
    (huniq : ∀ r r', B.coord r (U i) = 0 → 0 < B.coord r (U j) → B.coord r' (U i) = 0 →
      0 < B.coord r' (U j) → r = r') :
    IsCellR (StepC (colP (⇑B) lo top)) (base (cutCell U i j T s) lo)
      (base (cutKept U i j T s) lo) := by
  classical
  set φ := cutMap U i j T lo
  have had : PrismAdmissible (cutA T s) (cutB T) :=
    ⟨fun x hx => by simp only [cutA_apply, cutB_apply]; nlinarith [hx.1 0],
      fun x _ hpos => by simp only [cutA_apply, cutB_apply]; nlinarith [hpos 0]⟩
  have hinj : InjOn φ (prism (cutA T s) (cutB T)) := by
    rintro p hp p' hp' h
    have h1 : cutLin U i j T p = cutLin U i j T p' := by
      have := congrArg Prod.fst h
      simpa [φ, cutMap_apply] using this
    have hc : ∀ q, cutW i j T p q = cutW i j T p' q := fun q => by
      rw [← coord_cutLin U (i := i) (j := j) hp.1.2, ← coord_cutLin U (i := i) (j := j) hp'.1.2, h1]
    have ht : p.2 = p'.2 := by
      have := hc i; rwa [cutW_i' hi hij, cutW_i' hi hij] at this
    have hx0 : p.1 0 = p'.1 0 := by
      have := hc j; rw [cutW_j hj hij, cutW_j hj hij] at this; linarith
    refine Prod.ext (funext fun l => Fin.cases hx0 (fun l => ?_) l) ht
    have := hc (T.orderEmbOfFin rfl l)
    rwa [cutW_T hi hj, cutW_T hi hj] at this
  have hcell := isCollapseCell_image_prism φ had hinj
  have himg : φ '' prism (cutA T s) (cutB T) = base (cutCell U i j T s) lo := by
    rw [image_cutMap, image_cutLin_prism U hi hj hij hs0.le]
  have hkept : φ '' prismKept (cutA T s) (cutB T) = base (cutKept U i j T s) lo := by
    rw [image_cutMap, image_cutLin_kept U hi hj hij hs0.le]
  rw [← himg, ← hkept]
  refine ⟨hcell.isClosed, hcell.subset, fun Y hY hCY => ?_⟩
  refine ⟨T.card, φ, cutA T s, cutB T, ⟨had, hinj, hY, rfl, hCY⟩, Or.inr ?_⟩
  -- the facet model
  have hB : ∀ (r : Fin (n + 1)) {p : (Fin (T.card + 1) → ℝ) × ℝ}, ∑ l, p.1 l = 1 →
      B.coord r (φ p).1 = ∑ q, cutW i j T p q * B.coord r (U q) := fun r p hp => by
    rw [cutMap_apply, affine_eq_sum_coord U (B.coord r)]
    simp_rw [coord_cutLin U (i := i) (j := j) hp]
  have hlin : φ.linear (0, 1) = (U i - U j, (0 : ℝ)) := cutMap_linear U i j T lo
  have hdiff : ∀ r, (B.coord r).linear (U i - U j) = B.coord r (U i) - B.coord r (U j) :=
    fun r => by rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub]
  set topZ : Fin (n + 1) → Prop := fun r => B.coord r (U i) = 0 ∧ ∀ q ∈ T, B.coord r (U q) = 0
  let kind : ColIdx n → Fin 3 := fun l => match l with
    | .inl r => if topZ r then (if B.coord r (U j) = 0 then 1 else 2) else 0
    | .inr (.inl _) => 1
    | .inr (.inr _) => 0
  set c : F := Finset.univ.centroid ℝ ⇑B
  refine ⟨univ, ColIdx n, inferInstance, colLam B lo top, kind, isOpen_univ, subset_univ _,
    fun y _ => mem_colP_iff B lo top y, ?_, ?_, ?_, ?_, (c - U i, 1), ?_⟩
  · -- kind 0: contact only in the kept part
    rintro (r | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl p hp h0
    · have hr : ¬ topZ r := by
        intro h; simp only [kind, h, ite_true] at hl; split_ifs at hl <;> simp at hl
      by_contra hpk
      have hpos : ∀ l, 0 < p.1 l := fun l =>
        lt_of_le_of_ne (hp.1.1 l) fun h => hpk ⟨hp, Or.inr ⟨l, h.symm⟩⟩
      have hta : cutA T s p.1 < p.2 :=
        lt_of_le_of_ne hp.2.1 fun h => hpk ⟨hp, Or.inl h.symm⟩
      simp only [cutA_apply] at hta
      have ht0 : 0 < p.2 := lt_of_le_of_lt (by nlinarith [hpos 0]) hta
      rw [colLam_inl, hB r hp.1.2] at h0
      have hnn : ∀ q ∈ Finset.univ, 0 ≤ cutW i j T p q * B.coord r (U q) := by
        intro q _
        refine mul_nonneg ?_ (hUQ q r)
        rcases cut_cases (T := T) (i := i) (j := j) q with rfl | rfl | ⟨l, rfl⟩ | ⟨hqi, hqj, hqT⟩
        · rw [cutW_i' hi hij]; exact ht0.le
        · rw [cutW_j hj hij]; linarith [hp.2.2, show p.2 ≤ p.1 0 from hp.2.2]
        · rw [cutW_T hi hj]; exact (hpos _).le
        · rw [cutW_out hqi hqj hqT]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0
      refine hr ⟨?_, fun q hq => ?_⟩
      · have := hz i (Finset.mem_univ _)
        rw [cutW_i' hi hij] at this
        exact (mul_eq_zero.1 this).resolve_left ht0.ne'
      · obtain ⟨l, rfl⟩ : ∃ l, q = T.orderEmbOfFin rfl l := by
          rcases cut_cases (T := T) (i := i) (j := j) q with rfl | rfl | h | ⟨-, -, h⟩
          · exact absurd hq hi
          · exact absurd hq hj
          · exact h
          · exact absurd hq h
        have := hz (T.orderEmbOfFin rfl l) (Finset.mem_univ _)
        rw [cutW_T hi hj] at this
        exact (mul_eq_zero.1 this).resolve_left (hpos _).ne'
    · simp [kind] at hl
    · rw [colLam_top, cutMap_apply] at h0
      simp only at h0
      linarith
  · -- kind 1: tangent facets
    rintro (r | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl
    · rw [colLam_linear_inl, hlin, hdiff]
      by_cases hr : topZ r
      · by_cases hj0 : B.coord r (U j) = 0
        · rw [hr.1, hj0, sub_self]
        · simp [kind, hr, hj0] at hl
      · simp [kind, hr] at hl
    · rw [colLam_linear_lo, hlin]
    · simp [kind] at hl
  · -- kind 2: the top facet
    rintro (r | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl
    · by_cases hr : topZ r
      · by_cases hj0 : B.coord r (U j) = 0
        · simp [kind, hr, hj0] at hl
        · refine ⟨?_, fun x hx => ?_⟩
          · rw [colLam_linear_inl, hlin, hdiff, hr.1]
            simp only [zero_sub, neg_neg_iff_pos]
            exact lt_of_le_of_ne (hUQ j r) (Ne.symm hj0)
          · rw [colLam_inl, hB r (p := (x, cutB T x)) hx.2]
            refine Finset.sum_eq_zero fun q _ => ?_
            rcases cut_cases (T := T) (i := i) (j := j) q with rfl | rfl | ⟨l, rfl⟩ | ⟨hqi, hqj, hqT⟩
            · rw [hr.1, mul_zero]
            · rw [cutW_j hj hij]; simp
            · rw [hr.2 _ (T.orderEmbOfFin_mem rfl l), mul_zero]
            · rw [cutW_out hqi hqj hqT, zero_mul]
      · simp [kind, hr] at hl
    · simp [kind] at hl
    · simp [kind] at hl
  · -- uniqueness of the top facet
    have h2 : ∀ l, kind l = 2 → ∃ r, l = .inl r ∧ B.coord r (U i) = 0 ∧ 0 < B.coord r (U j) := by
      rintro (r | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl
      · by_cases hr : topZ r
        · by_cases hj0 : B.coord r (U j) = 0
          · simp [kind, hr, hj0] at hl
          · exact ⟨r, rfl, hr.1, lt_of_le_of_ne (hUQ j r) (Ne.symm hj0)⟩
        · simp [kind, hr] at hl
      · simp [kind] at hl
      · simp [kind] at hl
    intro l l' hl hl'
    obtain ⟨r, rfl, hr1, hr2⟩ := h2 l hl
    obtain ⟨r', rfl, hr1', hr2'⟩ := h2 l' hl'
    rw [huniq r r' hr1 hr2 hr1' hr2']
  · -- transversality
    rintro (r | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl -
    · have hr : topZ r := by by_contra hr; simp [kind, hr] at hl
      rw [colLam_linear_inl, ← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub, hr.1, sub_zero,
        B.coord_apply_centroid (Finset.mem_univ r)]
      simp only [Finset.card_univ, Fintype.card_fin]
      positivity
    · rw [colLam_linear_lo]; norm_num
    · simp [kind] at hl

end CutCell

/-! ### One edge cut -/

section CutChain

variable {n : ℕ} {U : AffineBasis (Fin (n + 1)) ℝ F} {i j : Fin (n + 1)}

omit [NormedSpace ℝ F] in
theorem isClosed_base {S : Set F} (hS : IsClosed S) (lo : ℝ) : IsClosed (base S lo) :=
  (hS.preimage continuous_fst).inter (isClosed_eq continuous_snd continuous_const)

variable [FiniteDimensional ℝ F]

theorem continuous_coord (U : AffineBasis (Fin (n + 1)) ℝ F) (q : Fin (n + 1)) :
    Continuous (U.coord q) :=
  (U.coord q).continuous_of_finiteDimensional

variable (U i j) in
/-- The simplex after the cut: `U i` replaced by `s • U i + (1 - s) • U j`. -/
def cutNew (s : ℝ) : Set F :=
  {z | (∀ q, 0 ≤ U.coord q z) ∧ (1 - s) * U.coord i z ≤ s * U.coord j z}

/-- **One edge cut**: `conv U × {lo} ↘ (cut simplex) × {lo}` by steps recording their contacts. -/
theorem chainC_cut (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ} (hlt : lo < top)
    (hij : i ≠ j) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hUQ : ∀ q r, 0 ≤ B.coord r (U q))
    (huniq : ∀ r r', B.coord r (U i) = 0 → 0 < B.coord r (U j) → B.coord r' (U i) = 0 →
      0 < B.coord r' (U j) → r = r') :
    Relation.ReflTransGen (StepC (colP (⇑B) lo top)) (base {z | ∀ q, 0 ≤ U.coord q z} lo)
      (base (cutNew U i j s) lo) := by
  classical
  let ι := {T : Finset (Fin (n + 1)) // i ∉ T ∧ j ∉ T}
  let C : ι → Set (F × ℝ) := fun T => base (cutCell U i j T.1 s) lo
  let K : ι → Set (F × ℝ) := fun T => base (cutKept U i j T.1 s) lo
  have hY : IsClosed (base (cutNew U i j s) lo) := by
    refine isClosed_base ?_ lo
    have : cutNew U i j s = (⋂ q, {z | 0 ≤ U.coord q z}) ∩
        {z | (1 - s) * U.coord i z ≤ s * U.coord j z} := by
      ext z; simp [cutNew]
    rw [this]
    exact (isClosed_iInter fun q => isClosed_le continuous_const (continuous_coord U q)).inter
      (isClosed_le (continuous_const.mul (continuous_coord U i))
        (continuous_const.mul (continuous_coord U j)))
  have H := chain_iUnion_cells (StepC (colP (⇑B) lo top)) C K (fun T => T.1.card)
    (fun T => isCellR_cut B hlt T.2.1 T.2.2 hij hs0 hs1 hUQ huniq) hY ?_ ?_ ?_
  · convert H using 1
    ext ⟨z, t⟩
    simp only [base, mem_ofPred_eq, mem_union, mem_iUnion, C, cutNew, cutCell]
    constructor
    · rintro ⟨h0, rfl⟩
      by_cases hc : (1 - s) * U.coord i z ≤ s * U.coord j z
      · exact Or.inl ⟨⟨h0, hc⟩, rfl⟩
      · refine Or.inr ⟨⟨univ.filter fun r => r ≠ i ∧ r ≠ j ∧ 0 < U.coord r z, by simp, by simp⟩,
          ⟨h0, fun q hqi hqj hqT => ?_, by linarith⟩, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hqT
        exact le_antisymm (hqT hqi hqj) (h0 q)
    · rintro (⟨⟨h0, -⟩, rfl⟩ | ⟨T, ⟨h0, -, -⟩, rfl⟩)
      · exact ⟨h0, rfl⟩
      · exact ⟨h0, rfl⟩
  · -- the kept parts lie in `Y` and the smaller cells
    rintro ⟨T, hiT, hjT⟩ ⟨z, t⟩ ⟨⟨hz, hk⟩, rfl⟩
    rcases hk with hk | ⟨r, hrT, hr⟩
    · exact Or.inl ⟨⟨hz.1, hk.le⟩, rfl⟩
    · refine Or.inr (mem_iUnion₂.2 ⟨⟨T.erase r, fun h => hiT (Finset.mem_of_mem_erase h),
        fun h => hjT (Finset.mem_of_mem_erase h)⟩, Finset.card_erase_lt_of_mem hrT,
        ⟨hz.1, fun q hqi hqj hqT => ?_, hz.2.2⟩, rfl⟩)
      by_cases hqr : q = r
      · rw [hqr, hr]
      · exact hz.2.1 q hqi hqj fun h => hqT (Finset.mem_erase.2 ⟨hqr, h⟩)
  · -- non-kept points of a cell miss the other cells of no larger dimension
    rintro ⟨T, hiT, hjT⟩ ⟨T', hiT', hjT'⟩ hne hle
    refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨z, t⟩ ⟨⟨⟨hz, ht⟩, hk⟩, ⟨hz', -⟩⟩
    have hTT : ¬ T ⊆ T' := fun h => hne (Subtype.ext (Finset.eq_of_subset_of_card_le h hle).symm)
    obtain ⟨r, hrT, hrT'⟩ := Finset.not_subset.1 hTT
    have hr0 : U.coord r z = 0 :=
      hz'.2.1 r (fun h => hiT (h ▸ hrT)) (fun h => hjT (h ▸ hrT)) hrT'
    exact hk ⟨⟨hz, Or.inr ⟨r, hrT, hr0⟩⟩, ht⟩
  · -- non-kept points of a cell miss `Y`
    rintro ⟨T, hiT, hjT⟩
    refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨z, t⟩ ⟨⟨⟨hz, ht⟩, hk⟩, ⟨hY', -⟩⟩
    exact hk ⟨⟨hz, Or.inl (le_antisymm hY'.2 hz.2.2)⟩, ht⟩

end CutChain

/-! ### The basis after a cut -/

section NewBasis

variable {n : ℕ} (U : AffineBasis (Fin (n + 1)) ℝ F) (i j : Fin (n + 1))

/-- The vertices after the cut. -/
def cutVerts (s : ℝ) : Fin (n + 1) → F := Function.update U i (s • U i + (1 - s) • U j)

theorem sum_smul_cutVerts (s : ℝ) (w : Fin (n + 1) → ℝ) :
    ∑ q, w q • cutVerts U i j s q =
      ∑ q, w q • U q + w i • ((s - 1) • U i + (1 - s) • U j) := by
  have : ∀ q, w q • cutVerts U i j s q =
      w q • U q + if q = i then w i • ((s - 1) • U i + (1 - s) • U j) else 0 := by
    intro q
    by_cases hq : q = i
    · subst hq; simp only [cutVerts, Function.update_self, ite_true]; module
    · simp [cutVerts, hq]
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {i j}

theorem affineIndependent_cutVerts (hij : i ≠ j) {s : ℝ} (hs0 : s ≠ 0) :
    AffineIndependent ℝ (cutVerts U i j s) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum q
  rw [Finset.univ.weightedVSub_eq_linear_combination hw, sum_smul_cutVerts] at hsum
  -- rewrite as a combination of `U`
  set v : Fin (n + 1) → ℝ := fun q => w q + (if q = i then w i * (s - 1) else 0) +
    (if q = j then w i * (1 - s) else 0)
  have hv : ∑ q, v q = 0 := by
    simp only [v, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hw]
    ring
  have hvU : ∑ q, v q • U q = 0 := by
    rw [← hsum]
    simp only [v, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    module
  have hU := U.ind
  rw [affineIndependent_iff_of_fintype] at hU
  have hv0 := hU v hv (by rw [Finset.univ.weightedVSub_eq_linear_combination hv]; exact hvU)
  have hwi : w i = 0 := by
    have := hv0 i
    simp only [v, ite_true, ite_eq_right hij] at this
    have : w i * s = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hs0
  have := hv0 q
  simp only [v, hwi, zero_mul, ite_self, add_zero] at this
  exact this

variable [FiniteDimensional ℝ F]

/-- The basis after the cut. -/
def cutBasis (hij : i ≠ j) {s : ℝ} (hs0 : s ≠ 0) : AffineBasis (Fin (n + 1)) ℝ F :=
  ⟨cutVerts U i j s, affineIndependent_cutVerts U hij hs0, by
    rw [(affineIndependent_cutVerts U hij hs0).affineSpan_eq_top_iff_card_eq_finrank_add_one,
      ← U.ind.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    exact U.tot⟩

theorem cutBasis_apply (hij : i ≠ j) {s : ℝ} (hs0 : s ≠ 0) (q : Fin (n + 1)) :
    cutBasis U hij hs0 q = cutVerts U i j s q := rfl

/-- The coordinates after the cut. -/
theorem coord_cutBasis (hij : i ≠ j) {s : ℝ} (hs0 : s ≠ 0) (z : F) (q : Fin (n + 1)) :
    (cutBasis U hij hs0).coord q z = U.coord q z +
      (if q = i then U.coord i z / s - U.coord i z else 0) +
      (if q = j then -((1 - s) / s * U.coord i z) else 0) := by
  classical
  set w : Fin (n + 1) → ℝ := fun q => U.coord q z +
      (if q = i then U.coord i z / s - U.coord i z else 0) +
      (if q = j then -((1 - s) / s * U.coord i z) else 0)
  have hw : ∑ q, w q = 1 := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      U.sum_coord_apply_eq_one]
    field_simp
    ring
  have hwi : w i = U.coord i z / s := by simp only [w, ite_true, ite_eq_right hij]; ring
  have hz : ∑ q, w q • cutBasis U hij hs0 q = z := by
    simp only [cutBasis_apply]
    rw [sum_smul_cutVerts, hwi]
    have h1 : ∑ q, w q • U q = z + (U.coord i z / s - U.coord i z) • U i +
        (-((1 - s) / s * U.coord i z)) • U j := by
      simp only [w, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, U.linear_combination_coord_eq_self]
    rw [h1]
    set u := U.coord i z / s
    have hu : U.coord i z = u * s := by simp only [u]; field_simp
    have h2 : (1 - s) / s * U.coord i z = (1 - s) * u := by rw [hu]; field_simp
    rw [h2, hu]
    module
  conv_lhs => rw [← hz]
  exact coord_sum_smul _ w hw q

theorem cutNew_eq (hij : i ≠ j) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    cutNew U i j s = {z | ∀ q, 0 ≤ (cutBasis U hij hs0.ne').coord q z} := by
  ext z
  simp only [cutNew, mem_ofPred_eq, coord_cutBasis]
  constructor
  · rintro ⟨h0, hc⟩ q
    by_cases hqi : q = i
    · subst hqi
      simp only [ite_true, ite_eq_right hij, add_zero]
      have := h0 q
      have : 0 ≤ U.coord q z / s := div_nonneg this hs0.le
      linarith
    · by_cases hqj : q = j
      · subst hqj
        simp only [ite_eq_right hqi, ite_true, add_zero]
        rw [div_mul_eq_mul_div, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ hs0]
        linarith
      · simp only [ite_eq_right hqi, ite_eq_right hqj, add_zero]
        exact h0 q
  · intro h
    have hi := h i
    have hj := h j
    simp only [ite_true, ite_eq_right hij, add_zero] at hi
    simp only [ite_eq_right (Ne.symm hij), ite_true] at hj
    have hci : 0 ≤ U.coord i z := by
      have : U.coord i z + (U.coord i z / s - U.coord i z) = U.coord i z / s := by ring
      rw [this] at hi
      exact (div_nonneg_iff.1 hi).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hs0)
    rw [div_mul_eq_mul_div, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ hs0] at hj
    refine ⟨fun q => ?_, by linarith⟩
    by_cases hqi : q = i
    · rw [hqi]; exact hci
    · by_cases hqj : q = j
      · rw [hqj]; nlinarith [mul_nonneg (sub_nonneg.2 hs1.le) hci]
      · have := h q
        simpa [hqi, hqj] using this

end NewBasis

/-! ### Collapses inside the interior of the base facet -/

section Interior

variable {n : ℕ} [FiniteDimensional ℝ F]

/-- **Collapses in the interior of the base facet**: a collapse of a set lying over `int Q` at
height `lo` is a chain of `StepC` steps. Every prism is horizontal and touches only the base
facet, which is tangent. -/
theorem chainC_base_interior (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ} (hlt : lo < top)
    {X Y : Set (F × ℝ)} (h : Collapses X Y)
    (hX : ∀ q ∈ X, q.1 ∈ interior (convexHull ℝ (range ⇑B)) ∧ q.2 = lo) :
    Relation.ReflTransGen (StepC (colP (⇑B) lo top)) X Y := by
  classical
  suffices H : ∀ Z, Relation.ReflTransGen ElemCollapse X Z →
      Relation.ReflTransGen (StepC (colP (⇑B) lo top)) X Z from H Y h
  intro Z hXZ
  induction hXZ with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Z Z' hXZ hZZ' ih =>
    refine ih.tail ?_
    obtain ⟨k, φ, a, b, hc⟩ := hZZ'
    have hCX : ∀ p ∈ prism a b, φ p ∈ X := fun p hp =>
      Collapses.subset hXZ (by rw [hc.2.2.2.1]; exact Or.inr ⟨p, hp, rfl⟩)
    refine ⟨k, φ, a, b, hc, Or.inr ?_⟩
    -- the prism is horizontal
    set x₀ : Fin (k + 1) → ℝ := fun _ => 1 / (k + 1)
    have hx₀ : x₀ ∈ modelSimplex k := ⟨fun _ => by positivity, by simp [x₀]; field_simp⟩
    have hab := hc.1.2 x₀ hx₀ fun _ => by positivity
    have hp1 : (x₀, a x₀) ∈ prism a b := ⟨hx₀, le_rfl, hab.le⟩
    have hp2 : (x₀, b x₀) ∈ prism a b := ⟨hx₀, hab.le, le_rfl⟩
    have hlin : (φ.linear (0, 1)).2 = 0 := by
      have hv : ((x₀, b x₀) : (Fin (k + 1) → ℝ) × ℝ) -ᵥ (x₀, a x₀) = (b x₀ - a x₀) • (0, 1) := by
        ext <;> simp
      have := φ.linear_apply_vsub (x₀, b x₀) (x₀, a x₀)
      rw [hv, map_smul, vsub_eq_sub] at this
      have h2 := congrArg Prod.snd this
      simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_sub, (hX _ (hCX _ hp1)).2,
        (hX _ (hCX _ hp2)).2, sub_self] at h2
      exact (mul_eq_zero.1 h2).resolve_left (sub_pos.2 hab).ne'
    let kind : ColIdx n → Fin 3 := fun l => match l with
      | .inl _ => 0
      | .inr (.inl _) => 1
      | .inr (.inr _) => 0
    refine ⟨univ, ColIdx n, inferInstance, colLam B lo top, kind, isOpen_univ, subset_univ _,
      fun y _ => mem_colP_iff B lo top y, ?_, ?_, ?_, ?_, (0, 1), ?_⟩
    · rintro (r | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl p hp h0
      · have := (hX _ (hCX p hp)).1
        rw [B.interior_convexHull] at this
        rw [colLam_inl] at h0
        exact absurd h0 (this r).ne'
      · simp [kind] at hl
      · rw [colLam_top, (hX _ (hCX p hp)).2] at h0
        linarith
    · rintro (r | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl
      · simp [kind] at hl
      · rw [colLam_linear_lo, hlin]
      · simp [kind] at hl
    · rintro (r | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl <;> simp [kind] at hl
    · rintro (r | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) l' hl <;> simp [kind] at hl
    · rintro (r | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hl -
      · simp [kind] at hl
      · rw [colLam_linear_lo]; norm_num
      · simp [kind] at hl

end Interior

/-! ### The schedule of cuts -/

section Schedule

variable {n : ℕ}

/-- The interval invariant of the supports: `[l q, r q] ∋ q`, monotone, in steps of at most
`1`. -/
def GoodLR (n : ℕ) (l r : Fin (n + 1) → ℕ) : Prop :=
  (∀ q, l q ≤ q.val ∧ q.val ≤ r q ∧ r q ≤ n) ∧
    ∀ q q' : Fin (n + 1), q.val + 1 = q'.val →
      l q ≤ l q' ∧ l q' ≤ l q + 1 ∧ r q ≤ r q' ∧ r q' ≤ r q + 1

/-- The distance of the supports from being full. -/
def measLR (n : ℕ) (l r : Fin (n + 1) → ℕ) : ℕ := ∑ q, (l q + (n - r q))

/-- **A move of the schedule**: one vertex `i` absorbs the support of a neighbour `j`, which has
at most one element outside that of `i`. -/
theorem exists_move {l r : Fin (n + 1) → ℕ} (h : GoodLR n l r) (hm : 0 < measLR n l r) :
    ∃ (i j : Fin (n + 1)) (l' r' : Fin (n + 1) → ℕ), i ≠ j ∧ GoodLR n l' r' ∧
      measLR n l' r' < measLR n l r ∧ (∀ q, q ≠ i → l' q = l q ∧ r' q = r q) ∧
      (∀ m : ℕ, (l' i ≤ m ∧ m ≤ r' i) ↔ (l i ≤ m ∧ m ≤ r i) ∨ (l j ≤ m ∧ m ≤ r j)) ∧
      ∀ m m' : ℕ, (l j ≤ m ∧ m ≤ r j) → ¬ (l i ≤ m ∧ m ≤ r i) → (l j ≤ m' ∧ m' ≤ r j) →
        ¬ (l i ≤ m' ∧ m' ≤ r i) → m = m' := by
  classical
  have h0 : l 0 = 0 := by have := (h.1 0).1; simpa using this
  have hn : r (Fin.last n) = n := le_antisymm (h.1 _).2.2 (by simpa using (h.1 (Fin.last n)).2.1)
  by_cases hA : ∃ q, 0 < l q
  · -- a lower end moves down
    set L := Finset.univ.sup l
    have hLq : ∀ q, l q ≤ L := fun q => Finset.le_sup (Finset.mem_univ q)
    obtain ⟨q₀, hq₀⟩ : ∃ q, l q = L := by
      obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty l
      exact ⟨q, hq.symm⟩
    have hL : 0 < L := by obtain ⟨q, hq⟩ := hA; exact lt_of_lt_of_le hq (hLq q)
    set S := Finset.univ.filter fun q => l q = L
    have hS : S.Nonempty := ⟨q₀, by simp [S, hq₀]⟩
    set i := S.min' hS
    have hiS : l i = L := by have := S.min'_mem hS; simpa [S] using this
    have hi0 : 0 < i.val := by
      rcases Nat.eq_zero_or_pos i.val with h' | h'
      · have hi : i = 0 := Fin.ext (by simpa using h')
        have := hiS
        rw [hi, h0] at this
        omega
      · exact h'
    set j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have hji : j.val + 1 = i.val := by simp [j]; omega
    have hstep := h.2 j i hji
    have hjL : l j ≠ L := by
      intro hj
      have : i ≤ j := S.min'_le j (by simp [S, hj])
      rw [Fin.le_def] at this; simp [j] at this; omega
    have hlj : l j + 1 = l i := by have := hLq j; omega
    refine ⟨i, j, Function.update l i (l j), r, fun hij => ?_, ⟨fun q => ?_, fun q q' hqq => ?_⟩,
      ?_, fun q hq => ⟨by simp [hq], rfl⟩, fun m => ?_, fun m m' hm1 hm2 hm1' hm2' => ?_⟩
    · rw [← hij] at hji; omega
    · by_cases hq : q = i
      · subst hq; simp only [Function.update_self]
        exact ⟨by have := (h.1 j).1; simp [j] at this ⊢; omega, (h.1 _).2⟩
      · simp only [Function.update_of_ne hq]; exact h.1 q
    · obtain ⟨h1, h2, h3, h4⟩ := h.2 q q' hqq
      by_cases hq' : q' = i
      · have hqj : q = j := Fin.ext (by rw [hq'] at hqq; simp [j]; omega)
        have hqi : q ≠ i := fun e => by rw [e, hq'] at hqq; omega
        rw [hq'] at h1 h2 h3 h4 ⊢
        rw [hqj] at h1 h2 h3 h4 hqi ⊢
        simp only [Function.update_self, Function.update_of_ne hqi]
        exact ⟨le_rfl, by omega, h3, h4⟩
      · by_cases hq : q = i
        · rw [hq] at h1 h2 h3 h4 ⊢
          simp only [Function.update_self, Function.update_of_ne hq']
          have : l q' = L := le_antisymm (hLq q') (hiS ▸ h1)
          exact ⟨by omega, by omega, h3, h4⟩
        · simp only [Function.update_of_ne hq, Function.update_of_ne hq']
          exact ⟨h1, h2, h3, h4⟩
    · unfold measLR
      apply Finset.sum_lt_sum
      · intro q _
        by_cases hq : q = i
        · subst hq; simp; omega
        · simp [hq]
      · exact ⟨i, Finset.mem_univ _, by simp; omega⟩
    · simp only [Function.update_self]
      have := (h.1 j).1
      have hrj : r j ≤ r i := hstep.2.2.1
      have hljr : l j ≤ r j := le_trans (h.1 j).1 (h.1 j).2.1
      omega
    · have hrj : r j ≤ r i := hstep.2.2.1
      omega
  · -- all lower ends are `0`: an upper end moves up
    push Not at hA
    have hl0 : ∀ q, l q = 0 := fun q => Nat.le_zero.1 (hA q)
    have hB : ∃ q, r q < n := by
      by_contra hB
      push Not at hB
      have : measLR n l r = 0 := by
        unfold measLR
        refine Finset.sum_eq_zero fun q _ => ?_
        have := hB q; have := (h.1 q).2.2; rw [hl0 q]; omega
      omega
    set R := Finset.univ.inf' Finset.univ_nonempty r
    have hRq : ∀ q, R ≤ r q := fun q => Finset.inf'_le _ (Finset.mem_univ q)
    obtain ⟨q₀, hq₀⟩ : ∃ q, r q = R := by
      obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
      exact ⟨q, hq.symm⟩
    have hRn : R < n := by obtain ⟨q, hq⟩ := hB; exact lt_of_le_of_lt (hRq q) hq
    set S := Finset.univ.filter fun q => r q = R
    have hS : S.Nonempty := ⟨q₀, by simp [S, hq₀]⟩
    set i := S.max' hS
    have hiS : r i = R := by have := S.max'_mem hS; simpa [S] using this
    have hin : i.val < n := by
      by_contra h'
      have : i = Fin.last n := Fin.ext (by simp; omega)
      rw [this, hn] at hiS; omega
    set j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    have hij' : i.val + 1 = j.val := rfl
    have hstep := h.2 i j hij'
    have hjR : r j ≠ R := by
      intro hj
      have : j ≤ i := S.le_max' j (by simp [S, hj])
      rw [Fin.le_def] at this; simp [j] at this
    have hrj : r j = r i + 1 := by have := hRq j; omega
    refine ⟨i, j, l, Function.update r i (r j), fun hij => ?_, ⟨fun q => ?_, fun q q' hqq => ?_⟩,
      ?_, fun q hq => ⟨rfl, by simp [hq]⟩, fun m => ?_, fun m m' hm1 hm2 hm1' hm2' => ?_⟩
    · rw [← hij] at hij'; omega
    · by_cases hq : q = i
      · rw [hq]; simp only [Function.update_self]
        have := (h.1 i).2.1
        exact ⟨(h.1 i).1, by omega, (h.1 j).2.2⟩
      · simp only [Function.update_of_ne hq]; exact h.1 q
    · obtain ⟨h1, h2, h3, h4⟩ := h.2 q q' hqq
      by_cases hq : q = i
      · have hqj : q' = j := Fin.ext (by rw [hq] at hqq; simp [j]; omega)
        have hqi : q' ≠ i := fun e => by rw [e, hq] at hqq; omega
        rw [hq] at h1 h2 h3 h4 ⊢
        rw [hqj] at h1 h2 h3 h4 hqi ⊢
        simp only [Function.update_self, Function.update_of_ne hqi]
        exact ⟨h1, h2, le_rfl, by omega⟩
      · by_cases hq' : q' = i
        · rw [hq'] at h1 h2 h3 h4 ⊢
          simp only [Function.update_self, Function.update_of_ne hq]
          have : r q = R := le_antisymm (hiS ▸ h3) (hRq q)
          exact ⟨h1, h2, by omega, by omega⟩
        · simp only [Function.update_of_ne hq, Function.update_of_ne hq']
          exact ⟨h1, h2, h3, h4⟩
    · unfold measLR
      apply Finset.sum_lt_sum
      · intro q _
        by_cases hq : q = i
        · subst hq; simp; omega
        · simp [hq]
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        simp only [Function.update_self]
        have := (h.1 j).2.2
        omega
    · simp only [Function.update_self, hl0]
      omega
    · rw [hl0, hl0] at *
      omega

end Schedule

/-! ### The base step -/

section Main

variable {n : ℕ}

theorem coord_smul_add (B : AffineBasis (Fin (n + 1)) ℝ F) (m : Fin (n + 1)) (a b : F) (s : ℝ) :
    B.coord m (s • a + (1 - s) • b) = s * B.coord m a + (1 - s) * B.coord m b := by
  have h := (B.coord m).apply_lineMap b a s
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at h
  rw [show s • a + (1 - s) • b = (1 - s) • b + s • a from add_comm _ _, h, smul_eq_mul,
    smul_eq_mul]
  ring

variable [FiniteDimensional ℝ F]

/-- **The schedule**: from a simplex `U ⊆ Q` around `y` with interval supports, the base
`conv U × {lo}` collapses onto `(y, lo)`. -/
theorem chainC_schedule (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ} (hlt : lo < top)
    {y : F} : ∀ (N : ℕ) (U : AffineBasis (Fin (n + 1)) ℝ F) (l r : Fin (n + 1) → ℕ),
      (∀ q m, 0 ≤ B.coord m (U q)) →
      (∀ q (m : Fin (n + 1)), 0 < B.coord m (U q) ↔ l q ≤ m.val ∧ m.val ≤ r q) →
      GoodLR n l r → measLR n l r = N → (∀ q, 0 < U.coord q y) →
      Relation.ReflTransGen (StepC (colP (⇑B) lo top)) (base {z | ∀ q, 0 ≤ U.coord q z} lo)
        {(y, lo)} := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro U l r hUQ hsupp hgood hN hyU
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · -- every vertex is interior: collapse inside the interior of the base facet
    have hlr : ∀ q, l q = 0 ∧ r q = n := by
      intro q
      have := (Finset.sum_eq_zero_iff.1 (hN.trans hN0)) q (Finset.mem_univ q)
      have := (hgood.1 q).2.2
      omega
    have hfull : ∀ q m, 0 < B.coord m (U q) := fun q m =>
      (hsupp q m).2 ⟨by rw [(hlr q).1]; exact Nat.zero_le _, by rw [(hlr q).2]; omega⟩
    let g : F →ᵃ[ℝ] F × ℝ := (LinearMap.inl ℝ F ℝ).toAffineMap + AffineMap.const ℝ F ((0 : F), lo)
    have hg : ∀ z, g z = (z, lo) := fun z => by simp [g]
    have hginj : Function.Injective g := fun z z' h => by
      rw [hg, hg] at h; exact congrArg Prod.fst h
    have hc : AffineIndependent ℝ (g ∘ ⇑U) := U.ind.map' g hginj
    have hconv : convexHull ℝ (range (g ∘ ⇑U)) = base {z | ∀ q, 0 ≤ U.coord q z} lo := by
      rw [range_comp, ← AffineMap.image_convexHull, U.convexHull_eq_nonneg_coord]
      ext ⟨z, t⟩
      simp only [mem_image, base, mem_ofPred_eq, hg]
      constructor
      · rintro ⟨z', hz', h⟩
        rw [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hz', rfl⟩
      · rintro ⟨hz, rfl⟩
        exact ⟨z, hz, rfl⟩
    have hyc : (y, lo) ∈ convexHull ℝ (range (g ∘ ⇑U)) := by
      rw [hconv]; exact ⟨fun q => (hyU q).le, rfl⟩
    have hcol := collapses_convexHull_point hc hyc
    rw [hconv] at hcol
    refine chainC_base_interior B hlt hcol fun q hq => ⟨?_, hq.2⟩
    rw [B.interior_convexHull]
    intro m
    rw [affine_eq_sum_coord U (B.coord m)]
    obtain ⟨q₀, hq₀⟩ : ∃ p, 0 < U.coord p q.1 := by
      by_contra hne
      push Not at hne
      have : ∑ p, U.coord p q.1 ≤ 0 := Finset.sum_nonpos fun p _ => hne p
      rw [U.sum_coord_apply_eq_one] at this
      linarith
    exact Finset.sum_pos' (fun p _ => mul_nonneg (hq.1 p) (hfull p m).le)
      ⟨q₀, Finset.mem_univ _, mul_pos hq₀ (hfull q₀ m)⟩
  · -- one cut
    obtain ⟨i, j, l', r', hij, hgood', hlt', hother, hunion, hdiff⟩ :=
      exists_move hgood (hN ▸ hNpos)
    set ci := U.coord i y
    set cj := U.coord j y
    have hci := hyU i
    have hcj := hyU j
    set s := (2 * ci + cj) / (2 * (ci + cj))
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hsupp0 : ∀ q m, B.coord m (U q) = 0 ↔ ¬ (l q ≤ m.val ∧ m.val ≤ r q) := fun q m => by
      rw [← hsupp q m]
      exact ⟨fun h => by rw [h]; exact lt_irrefl 0, fun h => le_antisymm (not_lt.1 h) (hUQ q m)⟩
    have huniq : ∀ m m', B.coord m (U i) = 0 → 0 < B.coord m (U j) → B.coord m' (U i) = 0 →
        0 < B.coord m' (U j) → m = m' := fun m m' h1 h2 h1' h2' =>
      Fin.ext (hdiff m.val m'.val ((hsupp j m).1 h2) ((hsupp0 i m).1 h1) ((hsupp j m').1 h2')
        ((hsupp0 i m').1 h1'))
    have hstep := chainC_cut B hlt hij hs0 hs1 hUQ huniq
    rw [cutNew_eq U hij hs0 hs1] at hstep
    have hU' : ∀ q, cutBasis U hij hs0.ne' q =
        if q = i then s • U i + (1 - s) • U j else U q := fun q => by
      rw [cutBasis_apply, cutVerts]
      by_cases hq : q = i
      · rw [hq, Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne hq, ite_eq_right hq]
    refine hstep.trans (ih _ (hN ▸ hlt') (cutBasis U hij hs0.ne') l' r' (fun q m => ?_)
      (fun q m => ?_) hgood' rfl fun q => ?_)
    · rw [hU']
      split_ifs
      · rw [coord_smul_add]
        exact add_nonneg (mul_nonneg hs0.le (hUQ i m)) (mul_nonneg (by linarith) (hUQ j m))
      · exact hUQ q m
    · rw [hU']
      split_ifs with hq
      · rw [coord_smul_add, hq, hunion, ← hsupp i m, ← hsupp j m]
        have hi0 := hUQ i m
        have hj0 := hUQ j m
        constructor
        · intro h
          by_contra h'
          rw [not_or, not_lt, not_lt] at h'
          have e1 : B.coord m (U i) = 0 := le_antisymm h'.1 hi0
          have e2 : B.coord m (U j) = 0 := le_antisymm h'.2 hj0
          rw [e1, e2, mul_zero, mul_zero, add_zero] at h
          exact lt_irrefl _ h
        · rintro (h | h)
          · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith) hj0]
          · nlinarith [mul_nonneg hs0.le hi0]
      · rw [hsupp q m, (hother q hq).1, (hother q hq).2]
    · rw [coord_cutBasis]
      by_cases hqi : q = i
      · rw [hqi]
        simp only [ite_true, ite_eq_right hij, add_zero]
        have : ci + (ci / s - ci) = ci / s := by ring
        rw [this]
        positivity
      · by_cases hqj : q = j
        · rw [hqj]
          simp only [ite_eq_right (Ne.symm hij), ite_true]
          have hs' : (1 - s) / s = cj / (2 * ci + cj) := by
            have h1 : ci + cj ≠ 0 := by positivity
            have h2 : 2 * ci + cj ≠ 0 := by positivity
            rw [div_eq_div_iff hs0.ne' h2]
            simp only [s]
            field_simp
            ring
          rw [hs', ← sub_eq_add_neg, sub_pos, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        · simp only [ite_eq_right hqi, ite_eq_right hqj, add_zero]
          exact hyU q

/-- **The base step** (`BaseStepStmt`): the base simplex `Q × {lo}` collapses onto
`(y, lo)` for every `y ∈ int Q`, by steps recording their contact with the column. -/
theorem baseStepStmt (B : AffineBasis (Fin (n + 1)) ℝ F) {lo top : ℝ} (hlt : lo < top) :
    BaseStepStmt B lo top := by
  classical
  intro y hy
  rw [B.interior_convexHull] at hy
  rw [B.convexHull_eq_nonneg_coord]
  refine chainC_schedule B hlt _ B (fun q => q.val) (fun q => q.val) (fun q m => ?_)
    (fun q m => ?_) ⟨fun q => ⟨le_rfl, le_rfl, Nat.lt_succ_iff.1 q.isLt⟩, fun q q' h => by
      dsimp only; omega⟩ rfl hy
  · rw [B.coord_apply]; split_ifs <;> norm_num
  · rw [B.coord_apply]
    split_ifs with h
    · subst h; simp
    · constructor
      · intro h'; norm_num at h'
      · intro h'; exact absurd (Fin.ext (le_antisymm h'.2 h'.1)) h

end Main

end L20Contact

/-- **The base step on every column** with `lo < top`, in the shape of `TopComb.BaseStepColumnStmt`
(UnknotInduction.lean). That statement has no `lo < top`, and is false at `lo = top` for `k ≥ 1`.
There the column is the flat slab `Q × {lo}` with empty interior, and the first step removes a
full-dimensional prism. Its facet model would need one direction `w` along which both `t - lo` and
`lo - t` increase. -/
theorem baseStepColumnStmt_lt : ∀ (k : ℕ) (B : AffineBasis (Fin (k + 1)) ℝ (Fin k → ℝ))
    (lo top : ℝ), lo < top → L20Contact.BaseStepStmt B lo top :=
  fun _ B _ _ h => L20Contact.baseStepStmt B h

end TopComb
