module

public import TopComb.Combinatorics.Pseudomanifold.Carried
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Path following for facewise affine maps

Lemma 4.5 of M. Asada, F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang, Z. Wellner,
*Fair division and generalizations of Sperner- and KKM-type results*, arXiv:1701.04955 (an
extension of a result of Ramos): for a non-degenerate facewise affine map `f : K → ℝ^d` on a
weak `d`-pseudomanifold `K`, the number `r(f)` of zeros of `f` and the number `r₊(f)` of zeros of
`(f₁, …, f_{d-1})` in `∂K` with positive last component have the same parity
(`even_ncard_zeroSet_add_ncard_posBoundarySet`).

Points of the realization of `K` are written in barycentric coordinates: `IsPointOf σ w` says
that `w : ι → ℝ` is a point of the simplex spanned by the face `σ`, and the facewise affine map
with values `f v` at the vertices takes the value `∑ v ∈ σ, w v • f v` there. Here `d = n + 1`,
`f₁, …, f_{d-1}` are the components `Fin.castSucc i` and `f_d` is the component `Fin.last n`.

Non-degeneracy (`IsNondegenerate`) is a general position condition: `f` has no zero on a face of
dimension less than `d`, and `(f₁, …, f_{d-1})` has no zero on a face of dimension less than
`d - 1`. Under it the zeros of `(f₁, …, f_{d-1})` in a facet form a segment between points of two
of its ridges (or are empty), along which `f_d` is affine; this gives the parity in each facet,
and the interior ridges are counted twice.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex

namespace TopComb.Pseudomanifold

variable {ι : Type*} {n : ℕ}

/-! ### Points of simplices -/

/-- `w` is a point of the simplex spanned by `σ`, in barycentric coordinates. -/
def IsPointOf (σ : Finset ι) (w : ι → ℝ) : Prop :=
  (∀ v, v ∉ σ → w v = 0) ∧ (∀ v, 0 ≤ w v) ∧ ∑ v ∈ σ, w v = 1

/-- The value at `w` of the facewise affine map with values `f v` at the vertices `v ∈ σ`. -/
def affineValue (f : ι → Fin (n + 1) → ℝ) (σ : Finset ι) (w : ι → ℝ) : Fin (n + 1) → ℝ :=
  ∑ v ∈ σ, w v • f v

/-- The first `d - 1` components of the value vanish at `w`. -/
def IsHeadZero (f : ι → Fin (n + 1) → ℝ) (σ : Finset ι) (w : ι → ℝ) : Prop :=
  ∀ i : Fin n, affineValue f σ w (Fin.castSucc i) = 0

/-- A facewise affine map `f` on `K` is non-degenerate: it has no zero on a face with at most
`d = n + 1` vertices, and its first `d - 1` components have no common zero on a face with at
most `d - 1` vertices. -/
structure IsNondegenerate (K : PreAbstractSimplicialComplex ι) (f : ι → Fin (n + 1) → ℝ) :
    Prop where
  ne_zero : ∀ σ ∈ K, σ.card ≤ n + 1 → ∀ w, IsPointOf σ w → affineValue f σ w ≠ 0
  not_isHeadZero : ∀ σ ∈ K, σ.card ≤ n → ∀ w, IsPointOf σ w → ¬ IsHeadZero f σ w

/-- The zeros `r(f)` of `f` on `K`. -/
def zeroSet (K : PreAbstractSimplicialComplex ι) (f : ι → Fin (n + 1) → ℝ) : Set (ι → ℝ) :=
  {w | ∃ σ ∈ K, IsPointOf σ w ∧ affineValue f σ w = 0}

/-- The zeros `r₊(f)` of the first `d - 1` components of `f` on `∂K` at which the last component
is positive. -/
def posBoundarySet (K : PreAbstractSimplicialComplex ι) (f : ι → Fin (n + 1) → ℝ) :
    Set (ι → ℝ) :=
  {w | ∃ ρ ∈ K.pseudomanifoldBoundary (n + 1), IsPointOf ρ w ∧ IsHeadZero f ρ w ∧
    0 < affineValue f ρ w (Fin.last n)}

section Points

variable {f : ι → Fin (n + 1) → ℝ}

theorem affineValue_eq_of_subset {σ τ : Finset ι} {w : ι → ℝ} (hw : ∀ v, v ∉ σ → w v = 0)
    (h : σ ⊆ τ) : affineValue f τ w = affineValue f σ w := by
  unfold affineValue
  refine (Finset.sum_subset h fun v _ hv => ?_).symm
  rw [hw v hv, zero_smul]

theorem sum_eq_of_subset {σ τ : Finset ι} {w : ι → ℝ} (hw : ∀ v, v ∉ σ → w v = 0)
    (h : σ ⊆ τ) : ∑ v ∈ τ, w v = ∑ v ∈ σ, w v :=
  (Finset.sum_subset h fun v _ hv => hw v hv).symm

/-- The support of a point. -/
def supp (σ : Finset ι) (w : ι → ℝ) : Finset ι := σ.filter fun v => w v ≠ 0

theorem supp_subset (σ : Finset ι) (w : ι → ℝ) : supp σ w ⊆ σ := Finset.filter_subset _ _

theorem isPointOf_supp {σ : Finset ι} {w : ι → ℝ} (hw : IsPointOf σ w) :
    IsPointOf (supp σ w) w := by
  refine ⟨fun v hv => ?_, hw.2.1, ?_⟩
  · by_contra h
    by_cases hvσ : v ∈ σ
    · exact hv (Finset.mem_filter.mpr ⟨hvσ, h⟩)
    · exact h (hw.1 v hvσ)
  · rw [← hw.2.2]
    refine Finset.sum_subset (supp_subset σ w) fun v hv hv' => ?_
    by_contra h
    exact hv' (Finset.mem_filter.mpr ⟨hv, h⟩)

theorem supp_nonempty {σ : Finset ι} {w : ι → ℝ} (hw : IsPointOf σ w) : (supp σ w).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := (isPointOf_supp hw).2.2
  rw [h, Finset.sum_empty] at this
  exact zero_ne_one this

theorem affineValue_supp {σ : Finset ι} {w : ι → ℝ} (hw : IsPointOf σ w) :
    affineValue f (supp σ w) w = affineValue f σ w :=
  (affineValue_eq_of_subset (isPointOf_supp hw).1 (supp_subset σ w)).symm

theorem isPointOf_of_subset {σ τ : Finset ι} {w : ι → ℝ} (hw : IsPointOf σ w) (h : σ ⊆ τ) :
    IsPointOf τ w :=
  ⟨fun v hv => hw.1 v fun hv' => hv (h hv'), hw.2.1, by rw [sum_eq_of_subset hw.1 h, hw.2.2]⟩

variable {K : PreAbstractSimplicialComplex ι}

/-- Under non-degeneracy a common zero of the first `d - 1` components on a face has at least
`d` nonzero coordinates. -/
theorem card_supp_of_isHeadZero (hN : IsNondegenerate K f) {σ : Finset ι} (hσ : σ ∈ K)
    {w : ι → ℝ} (hw : IsPointOf σ w) (hz : IsHeadZero f σ w) : n + 1 ≤ (supp σ w).card := by
  by_contra h
  refine hN.not_isHeadZero (supp σ w) (mem_of_mem_of_subset hσ (supp_subset σ w)
    (supp_nonempty hw)) (by omega) w (isPointOf_supp hw) fun i => ?_
  rw [affineValue_supp hw]
  exact hz i

/-- Under non-degeneracy a zero of `f` on a face has at least `d + 1` nonzero coordinates. -/
theorem card_supp_of_zero (hN : IsNondegenerate K f) {σ : Finset ι} (hσ : σ ∈ K)
    {w : ι → ℝ} (hw : IsPointOf σ w) (hz : affineValue f σ w = 0) :
    n + 2 ≤ (supp σ w).card := by
  by_contra h
  refine hN.ne_zero (supp σ w) (mem_of_mem_of_subset hσ (supp_subset σ w)
    (supp_nonempty hw)) (by omega) w (isPointOf_supp hw) ?_
  rw [affineValue_supp hw, hz]

/-- Points of a face `ρ` of `K` with at least `ρ.card` nonzero coordinates have no zero
coordinate in `ρ`. -/
theorem pos_of_card_supp {σ : Finset ι} {w : ι → ℝ} (hw : IsPointOf σ w)
    (h : σ.card ≤ (supp σ w).card) {v : ι} (hv : v ∈ σ) : 0 < w v := by
  have heq : supp σ w = σ := Finset.eq_of_subset_of_card_le (supp_subset σ w) h
  have : v ∈ supp σ w := by rw [heq]; exact hv
  exact lt_of_le_of_ne (hw.2.1 v) (Finset.mem_filter.mp this).2.symm

end Points

/-! ### Moving along the zero set of the first `d - 1` components -/

section Segment

variable {f : ι → Fin (n + 1) → ℝ}

/-- `d` is a direction in which the first `d - 1` components of the facewise affine map on `σ`
are constant, staying in the hyperplane of barycentric coordinates. -/
def IsKer (f : ι → Fin (n + 1) → ℝ) (σ : Finset ι) (d : ι → ℝ) : Prop :=
  (∀ v, v ∉ σ → d v = 0) ∧ ∑ v ∈ σ, d v = 0 ∧ IsHeadZero f σ d

theorem affineValue_add_smul (σ : Finset ι) (w d : ι → ℝ) (t : ℝ) :
    affineValue f σ (w + t • d) = affineValue f σ w + t • affineValue f σ d := by
  unfold affineValue
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
    Finset.smul_sum, mul_smul]

theorem feasible_add_smul {σ : Finset ι} {w d : ι → ℝ} (hw : IsPointOf σ w)
    (hwz : IsHeadZero f σ w) (hd : IsKer f σ d) {t : ℝ} (ht : ∀ v, 0 ≤ w v + t * d v) :
    IsPointOf σ (w + t • d) ∧ IsHeadZero f σ (w + t • d) := by
  refine ⟨⟨fun v hv => ?_, fun v => ?_, ?_⟩, fun i => ?_⟩
  · simp [hw.1 v hv, hd.1 v hv]
  · simpa using ht v
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw.2.2, hd.2.1, mul_zero, add_zero]
  · rw [affineValue_add_smul, Pi.add_apply, Pi.smul_apply, hwz i, hd.2.2 i, smul_zero, add_zero]

theorem isKer_sub {σ : Finset ι} {w w' : ι → ℝ} (hw : IsPointOf σ w) (hwz : IsHeadZero f σ w)
    (hw' : IsPointOf σ w') (hwz' : IsHeadZero f σ w') : IsKer f σ (w' - w) := by
  refine ⟨fun v hv => by simp [hw.1 v hv, hw'.1 v hv], ?_, fun i => ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hw.2.2, hw'.2.2, sub_self]
  · have h := affineValue_add_smul (f := f) σ w (w' - w) 1
    rw [one_smul, add_sub_cancel] at h
    have := congrFun h (Fin.castSucc i)
    rw [Pi.add_apply, hwz' i, hwz i, zero_add] at this
    simpa using this.symm

theorem isKer_sub_smul {σ : Finset ι} {d d' : ι → ℝ} (hd : IsKer f σ d) (hd' : IsKer f σ d')
    (c : ℝ) : IsKer f σ (d' - c • d) := by
  refine ⟨fun v hv => by simp [hd.1 v hv, hd'.1 v hv], ?_, fun i => ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hd.2.1, hd'.2.1, mul_zero, sub_zero]
  · have h := affineValue_add_smul (f := f) σ d' d (-c)
    have := congrFun h (Fin.castSucc i)
    rw [Pi.add_apply, Pi.smul_apply, hd'.2.2 i, hd.2.2 i, smul_zero, add_zero] at this
    rw [sub_eq_add_neg, ← neg_smul]
    exact this

theorem exists_neg_of_isKer {σ : Finset ι} {d : ι → ℝ} (hd : IsKer f σ d)
    (hne : ∃ v ∈ σ, d v ≠ 0) : ∃ v ∈ σ, d v < 0 := by
  by_contra h
  push Not at h
  obtain ⟨v, hv, hdv⟩ := hne
  exact hdv ((Finset.sum_eq_zero_iff_of_nonneg h).mp hd.2.1 v hv)

/-- Moving from a point `w` in direction `d`, until a coordinate vanishes. -/
theorem exists_exit {σ : Finset ι} {w d : ι → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hd0 : ∀ v, v ∉ σ → d v = 0) (hd : ∃ v ∈ σ, d v < 0) :
    ∃ t, 0 ≤ t ∧ ∃ u ∈ σ, d u < 0 ∧ w u + t * d u = 0 ∧ ∀ v, 0 ≤ w v + t * d v := by
  classical
  set S := σ.filter fun v => d v < 0
  obtain ⟨v₀, hv₀, hdv₀⟩ := hd
  have hS : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, hdv₀⟩⟩
  obtain ⟨u, huS, hmin⟩ := S.exists_min_image (fun v => w v / -d v) hS
  obtain ⟨hu, hdu⟩ := Finset.mem_filter.mp huS
  refine ⟨w u / -d u, div_nonneg (hw u) (by linarith), u, hu, hdu, ?_, fun v => ?_⟩
  · rw [div_neg, neg_mul, div_mul_cancel₀ _ hdu.ne, add_neg_cancel]
  · by_cases hv : v ∈ S
    · obtain ⟨-, hdv⟩ := Finset.mem_filter.mp hv
      have h1 := (le_div_iff₀ (by linarith)).mp (hmin v hv)
      linarith
    · have hdv : 0 ≤ d v := by
        by_cases hvσ : v ∈ σ
        · by_contra h
          exact hv (Finset.mem_filter.mpr ⟨hvσ, by linarith⟩)
        · rw [hd0 v hvσ]
      have : 0 ≤ w u / -d u := div_nonneg (hw u) (by linarith)
      nlinarith [hw v]

end Segment

theorem between_nonneg {a b s s₂ : ℝ} (h1 : s₂ ≤ s) (h2 : s ≤ 0) (ha : 0 ≤ a)
    (hb : 0 ≤ a + s₂ * b) : 0 ≤ a + s * b := by
  rcases le_total 0 b with hb0 | hb0 <;> nlinarith

theorem between_pos {a b s s₂ : ℝ} (h1 : s₂ ≤ s) (h2 : s ≤ 0) (ha : 0 < a)
    (hb : 0 < a + s₂ * b) : 0 < a + s * b := by
  rcases le_total 0 b with hb0 | hb0 <;> nlinarith

/-! ### The zeros in a facet -/

section Facet

variable [DecidableEq ι] {f : ι → Fin (n + 1) → ℝ} {K : PreAbstractSimplicialComplex ι}

/-- A facet has a nonzero direction in which the first `d - 1` components are constant. -/
theorem exists_isKer {σ : Finset ι} (hσ : σ.card = n + 2) :
    ∃ d, IsKer f σ d ∧ ∃ v ∈ σ, d v ≠ 0 := by
  let G : σ → (Fin n → ℝ) × ℝ := fun v => (fun i => f v (Fin.castSucc i), 1)
  have hnot : ¬ LinearIndependent ℝ G := by
    intro hli
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at h
    omega
  obtain ⟨g, hg, v, hv⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let d : ι → ℝ := fun x => if h : x ∈ σ then g ⟨x, h⟩ else 0
  have hdg : ∀ x : σ, d x = g x := fun x => dite_eq_left x.2
  refine ⟨d, ⟨fun x hx => dite_eq_right hx, ?_, fun i => ?_⟩, v, v.2, by rw [hdg]; exact hv⟩
  · have h2 := congrArg Prod.snd hg
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one, Prod.snd_zero, G] at h2
    rw [← Finset.sum_coe_sort σ d]
    simpa [hdg] using h2
  · have h1 := congrFun (congrArg Prod.fst hg) i
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Prod.fst_zero, Pi.zero_apply, G] at h1
    unfold affineValue
    rw [Finset.sum_apply, ← Finset.sum_coe_sort σ]
    simpa [hdg] using h1

/-- A common zero of the first `d - 1` components in a facet vanishes in at most one
coordinate. -/
theorem pos_of_eq_zero (hN : IsNondegenerate K f) {σ : Finset ι} (hσ : σ ∈ K)
    (hσc : σ.card = n + 2) {w : ι → ℝ} (hw : IsPointOf σ w) (hwz : IsHeadZero f σ w) {u v : ι}
    (huσ : u ∈ σ) (hu : w u = 0) (hv : v ∈ σ) (hvu : v ≠ u) : 0 < w v := by
  have h1 := card_supp_of_isHeadZero hN hσ hw hwz
  have hsub : supp σ w ⊆ σ.erase u := fun x hx => Finset.mem_erase.mpr
    ⟨fun h => (Finset.mem_filter.mp hx).2 (h ▸ hu), supp_subset σ w hx⟩
  have hc : (σ.erase u).card = n + 1 := by rw [Finset.card_erase_of_mem huσ, hσc]; rfl
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have : v ∈ supp σ w := by rw [heq]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩
  exact lt_of_le_of_ne (hw.2.1 v) (Finset.mem_filter.mp this).2.symm

/-- At a common zero of the first `d - 1` components in a facet with a vanishing coordinate, the
last component does not vanish. -/
theorem last_ne_zero (hN : IsNondegenerate K f) {σ : Finset ι} (hσ : σ ∈ K)
    (hσc : σ.card = n + 2) {w : ι → ℝ} (hw : IsPointOf σ w) (hwz : IsHeadZero f σ w) {u : ι}
    (huσ : u ∈ σ) (hu : w u = 0) : affineValue f σ w (Fin.last n) ≠ 0 := by
  intro h
  have hz : affineValue f σ w = 0 := by
    funext i
    induction i using Fin.lastCases with
    | last => exact h
    | cast i => exact hwz i
  have h2 := card_supp_of_zero hN hσ hw hz
  have hsub : supp σ w ⊆ σ.erase u := fun x hx => Finset.mem_erase.mpr
    ⟨fun h => (Finset.mem_filter.mp hx).2 (h ▸ hu), supp_subset σ w hx⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem huσ, hσc] at this
  omega

/-- The directions in a facet form a line. -/
theorem exists_eq_smul (hN : IsNondegenerate K f) {σ : Finset ι} (hσ : σ ∈ K)
    (hσc : σ.card = n + 2) {p : ι → ℝ} (hp : IsPointOf σ p) (hpz : IsHeadZero f σ p) {u : ι}
    (hu : u ∈ σ) (hpu : p u = 0) {d d' : ι → ℝ} (hd : IsKer f σ d) (hdu : d u ≠ 0)
    (hd' : IsKer f σ d') : ∃ c : ℝ, d' = c • d := by
  set c := d' u / d u
  refine ⟨c, ?_⟩
  set e := d' - c • d with hedef
  have he : IsKer f σ e := isKer_sub_smul hd hd' c
  have heu : e u = 0 := by
    simp only [e, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hdu, sub_self]
  by_contra hne
  have hne' : ∃ v ∈ σ, e v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    funext v
    by_cases hv : v ∈ σ
    · have := h v hv
      simp only [e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    · simp [hd.1 v hv, hd'.1 v hv]
  obtain ⟨t, -, v, hv, hev, hq, hpos⟩ := exists_exit hp.2.1 he.1 (exists_neg_of_isKer he hne')
  have hvu : v ≠ u := fun h => by rw [h, heu] at hev; exact lt_irrefl 0 hev
  obtain ⟨hq1, hq2⟩ := feasible_add_smul hp hpz he hpos
  have := pos_of_eq_zero hN hσ hσc hq1 hq2 hu (by simp [hpu, heu]) hv hvu
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  linarith

/-- **The zeros of the first `d - 1` components in a facet form a segment** `p + s d`,
`s₂ ≤ s ≤ 0`, between points with vanishing coordinates `u₁` and `u₂`. -/
theorem exists_segment (hN : IsNondegenerate K f) {σ : Finset ι} (hσ : σ ∈ K)
    (hσc : σ.card = n + 2) {w : ι → ℝ} (hw : IsPointOf σ w) (hwz : IsHeadZero f σ w) :
    ∃ (p d : ι → ℝ) (s₂ : ℝ) (u₁ u₂ : ι), u₁ ∈ σ ∧ u₂ ∈ σ ∧ u₁ ≠ u₂ ∧ s₂ < 0 ∧
      d u₁ < 0 ∧ p u₁ = 0 ∧ (p + s₂ • d) u₂ = 0 ∧
      IsPointOf σ p ∧ IsHeadZero f σ p ∧ IsPointOf σ (p + s₂ • d) ∧
      IsHeadZero f σ (p + s₂ • d) ∧
      ∀ q, IsPointOf σ q ∧ IsHeadZero f σ q ↔ ∃ s, s₂ ≤ s ∧ s ≤ 0 ∧ q = p + s • d := by
  obtain ⟨d, hd, hdne⟩ := exists_isKer (f := f) hσc
  have hneg := exists_neg_of_isKer hd hdne
  have hpos : ∃ v ∈ σ, (-d) v < 0 := by
    by_contra h
    push Not at h
    obtain ⟨v, hv, hdv⟩ := hdne
    refine hdv ?_
    have := (Finset.sum_eq_zero_iff_of_nonpos fun x hx => by
      have := h x hx; simp only [Pi.neg_apply] at this; linarith).mp hd.2.1 v hv
    exact this
  obtain ⟨t₁, ht₁, u₁, hu₁, hdu₁, hwu₁, hpos₁⟩ := exists_exit hw.2.1 hd.1 hneg
  obtain ⟨t₂, ht₂, u₂, hu₂, hdu₂, hwu₂, hpos₂⟩ := exists_exit hw.2.1
    (fun v hv => by simp [hd.1 v hv]) hpos
  simp only [Pi.neg_apply, mul_neg] at hdu₂ hwu₂ hpos₂
  set p := w + t₁ • d with hpdef
  obtain ⟨hp, hpz⟩ := feasible_add_smul hw hwz hd hpos₁
  have hpv : ∀ v, p v = w v + t₁ * d v := fun v => by simp [p]
  have hu₁₂ : u₁ ≠ u₂ := fun h => by rw [h] at hdu₁; linarith
  set s₂ := -(t₁ + t₂)
  have hp₂v : ∀ v, (p + s₂ • d) v = w v - t₂ * d v := fun v => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpv, s₂]
    ring
  obtain ⟨hp₂, hp₂z⟩ := feasible_add_smul hp hpz hd (t := s₂) fun v => by
    have := hp₂v v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    linarith [hpos₂ v]
  have hpu₁ : p u₁ = 0 := by rw [hpv]; exact hwu₁
  have hp₂u₂ : (p + s₂ • d) u₂ = 0 := by rw [hp₂v]; linarith
  have hs₂ : s₂ < 0 := by
    rcases (neg_nonpos.mpr (add_nonneg ht₁ ht₂)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : t₁ = 0 ∧ t₂ = 0 := by constructor <;> linarith
      have := pos_of_eq_zero hN hσ hσc hp hpz hu₁ hpu₁ hu₂ hu₁₂.symm
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0.1, zero_mul, add_zero] at this
      have h2 := hwu₂
      rw [h0.2] at h2
      linarith
  refine ⟨p, d, s₂, u₁, u₂, hu₁, hu₂, hu₁₂, hs₂, hdu₁, hpu₁, hp₂u₂, hp, hpz, hp₂, hp₂z,
    fun q => ⟨fun ⟨hq, hqz⟩ => ?_, fun ⟨s, hs1, hs2, hqs⟩ => ?_⟩⟩
  · obtain ⟨c, hc⟩ := exists_eq_smul hN hσ hσc hp hpz hu₁ hpu₁ hd hdu₁.ne
      (isKer_sub hp hpz hq hqz)
    have hqv : ∀ v, q v = p v + c * d v := fun v => by
      have := congrFun hc v
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    refine ⟨c, ?_, ?_, ?_⟩
    · have h1 := hq.2.1 u₂
      rw [hqv] at h1
      have h2 := hp₂u₂
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
      nlinarith
    · have h1 := hq.2.1 u₁
      rw [hqv, hpu₁] at h1
      nlinarith
    · funext v
      simp [hqv]
  · have hp₂' : ∀ v, 0 ≤ p v + s₂ * d v := fun v => by
      have := hp₂.2.1 v
      rw [hpv]
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [hqs]
    exact feasible_add_smul hp hpz hd fun v => between_nonneg hs1 hs2 (hp.2.1 v) (hp₂' v)

/-- The zeros of `f` in the simplex of `σ`. -/
def zeroIn (f : ι → Fin (n + 1) → ℝ) (σ : Finset ι) : Set (ι → ℝ) :=
  {w | IsPointOf σ w ∧ affineValue f σ w = 0}

/-- The first `d - 1` components of `f` have a common zero in the simplex of `ρ` at which the last
component is positive. -/
def IsPosRidge (f : ι → Fin (n + 1) → ℝ) (ρ : Finset ι) : Prop :=
  ∃ w, IsPointOf ρ w ∧ IsHeadZero f ρ w ∧ 0 < affineValue f ρ w (Fin.last n)

theorem isPointOf_erase_iff {σ : Finset ι} {u : ι} {w : ι → ℝ} :
    IsPointOf (σ.erase u) w ↔ IsPointOf σ w ∧ w u = 0 := by
  constructor
  · intro hw
    exact ⟨isPointOf_of_subset hw (Finset.erase_subset u σ), hw.1 u (Finset.notMem_erase u σ)⟩
  · rintro ⟨hw, hwu⟩
    refine ⟨fun v hv => ?_, hw.2.1, ?_⟩
    · by_cases hvu : v = u
      · rw [hvu, hwu]
      · exact hw.1 v fun h => hv (Finset.mem_erase.mpr ⟨hvu, h⟩)
    · rw [Finset.sum_erase σ hwu, hw.2.2]

theorem affineValue_erase {σ : Finset ι} {u : ι} {w : ι → ℝ}
    (hw : IsPointOf (σ.erase u) w) : affineValue f (σ.erase u) w = affineValue f σ w :=
  (affineValue_eq_of_subset hw.1 (Finset.erase_subset u σ)).symm

omit [DecidableEq ι] in
theorem isHeadZero_of_eq_zero {σ : Finset ι} {w : ι → ℝ} (h : affineValue f σ w = 0) :
    IsHeadZero f σ w := fun i => by rw [h, Pi.zero_apply]

omit [DecidableEq ι] in
theorem eq_zero_of_isHeadZero {σ : Finset ι} {w : ι → ℝ} (hz : IsHeadZero f σ w)
    (h : affineValue f σ w (Fin.last n) = 0) : affineValue f σ w = 0 := by
  funext i
  induction i using Fin.lastCases with
  | last => exact h
  | cast i => exact hz i

/-- **Parity in a facet.** The number of zeros of `f` in a facet `σ` and the number of ridges of
`σ` containing a common zero of the first `d - 1` components with positive last component have
the same parity; the zeros of `f` in `σ` are at most one. -/
theorem even_facet (hN : IsNondegenerate K f) {σ : Finset ι} (hσ : σ ∈ K)
    (hσc : σ.card = n + 2) :
    Even ((zeroIn f σ).ncard + {u | u ∈ σ ∧ IsPosRidge f (σ.erase u)}.ncard) ∧
      (zeroIn f σ).Subsingleton := by
  by_cases hT : ∃ w, IsPointOf σ w ∧ IsHeadZero f σ w
  swap
  · push Not at hT
    have hZ : zeroIn f σ = ∅ := Set.eq_empty_of_forall_notMem fun w hw =>
      hT w hw.1 (isHeadZero_of_eq_zero hw.2)
    have hR : {u | u ∈ σ ∧ IsPosRidge f (σ.erase u)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u ⟨hu, w, hw, hwz, _⟩ => by
        refine hT w (isPointOf_erase_iff.mp hw).1 fun i => ?_
        rw [← affineValue_erase hw]
        exact hwz i
    rw [hZ, hR]
    exact ⟨by simp, Set.subsingleton_empty⟩
  obtain ⟨w, hw, hwz⟩ := hT
  obtain ⟨p, d, s₂, u₁, u₂, hu₁, hu₂, hu₁₂, hs₂, hdu₁, hpu₁, hp₂u₂, hp, hpz, hp₂, hp₂z, hchar⟩ :=
    exists_segment hN hσ hσc hw hwz
  set a := affineValue f σ p (Fin.last n)
  set b := affineValue f σ d (Fin.last n)
  have hL : ∀ s : ℝ, affineValue f σ (p + s • d) (Fin.last n) = a + s * b := fun s => by
    rw [affineValue_add_smul]
    simp [a, b]
  have ha : a ≠ 0 := last_ne_zero hN hσ hσc hp hpz hu₁ hpu₁
  have ha' : a + s₂ * b ≠ 0 := by
    rw [← hL]
    exact last_ne_zero hN hσ hσc hp₂ hp₂z hu₂ hp₂u₂
  have hpu : ∀ u ∈ σ, u ≠ u₁ → 0 < p u := fun u hu h =>
    pos_of_eq_zero hN hσ hσc hp hpz hu₁ hpu₁ hu h
  have hp₂u : ∀ u ∈ σ, u ≠ u₂ → 0 < p u + s₂ * d u := fun u hu h => by
    have := pos_of_eq_zero hN hσ hσc hp₂ hp₂z hu₂ hp₂u₂ hu h
    simpa using this
  have hp₂u₂' : p u₂ + s₂ * d u₂ = 0 := by simpa using hp₂u₂
  have hdu₂ : 0 < d u₂ := by
    have := hpu u₂ hu₂ hu₁₂.symm
    nlinarith
  -- the ridges
  have hR : {u | u ∈ σ ∧ IsPosRidge f (σ.erase u)} =
      {u | (u = u₁ ∧ 0 < a) ∨ (u = u₂ ∧ 0 < a + s₂ * b)} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, w', hw', hw'z, hw'pos⟩
      obtain ⟨hw'σ, hw'u⟩ := isPointOf_erase_iff.mp hw'
      rw [affineValue_erase hw'] at hw'pos
      have hw'z' : IsHeadZero f σ w' := fun i => by rw [← affineValue_erase hw']; exact hw'z i
      obtain ⟨s, hs1, hs2, rfl⟩ := (hchar w').mp ⟨hw'σ, hw'z'⟩
      rw [hL] at hw'pos
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw'u
      by_cases h1 : u = u₁
      · subst h1
        rw [hpu₁, zero_add] at hw'u
        have : s = 0 := by
          rcases mul_eq_zero.mp hw'u with h | h
          · exact h
          · exact absurd h hdu₁.ne
        subst this
        left
        exact ⟨rfl, by simpa using hw'pos⟩
      by_cases h2 : u = u₂
      · subst h2
        have : s = s₂ := by
          have : (s - s₂) * d u = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact absurd h hdu₂.ne'
        subst this
        right
        exact ⟨rfl, hw'pos⟩
      exfalso
      have := between_pos hs1 hs2 (hpu u hu h1) (hp₂u u hu h2)
      linarith
    · rintro (⟨hu, hpos⟩ | ⟨hu, hpos⟩) <;> rw [hu]
      · refine ⟨hu₁, p, (isPointOf_erase_iff (u := u₁)).mpr ⟨hp, hpu₁⟩, fun i => ?_, ?_⟩
        · rw [affineValue_erase ((isPointOf_erase_iff (u := u₁)).mpr ⟨hp, hpu₁⟩)]
          exact hpz i
        · rw [affineValue_erase ((isPointOf_erase_iff (u := u₁)).mpr ⟨hp, hpu₁⟩)]
          exact hpos
      · have hpt := (isPointOf_erase_iff (u := u₂)).mpr ⟨hp₂, hp₂u₂⟩
        refine ⟨hu₂, p + s₂ • d, hpt, fun i => ?_, ?_⟩
        · rw [affineValue_erase hpt]
          exact hp₂z i
        · rw [affineValue_erase hpt, hL]
          exact hpos
  -- the zeros
  have hZ : zeroIn f σ = {w | ∃ s, s₂ ≤ s ∧ s ≤ 0 ∧ w = p + s • d ∧ a + s * b = 0} := by
    ext w
    simp only [zeroIn, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hw, hz⟩
      obtain ⟨s, hs1, hs2, rfl⟩ := (hchar w).mp ⟨hw, isHeadZero_of_eq_zero hz⟩
      refine ⟨s, hs1, hs2, rfl, ?_⟩
      rw [← hL, hz, Pi.zero_apply]
    · rintro ⟨s, hs1, hs2, rfl, hs⟩
      obtain ⟨hq, hqz⟩ := (hchar _).mpr ⟨s, hs1, hs2, rfl⟩
      exact ⟨hq, eq_zero_of_isHeadZero hqz (by rw [hL]; exact hs)⟩
  have hsub : (zeroIn f σ).Subsingleton := by
    rw [hZ]
    rintro _ ⟨s, -, -, rfl, hs⟩ _ ⟨s', -, -, rfl, hs'⟩
    have hb : b ≠ 0 := fun hb => ha (by rw [hb, mul_zero, add_zero] at hs; exact hs)
    have : s = s' := by
      have : (s - s') * b = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hb
    rw [this]
  refine ⟨?_, hsub⟩
  have hR1 : ∀ (A B : Prop) [Decidable A] [Decidable B],
      {u | (u = u₁ ∧ A) ∨ (u = u₂ ∧ B)}.ncard = (if A then 1 else 0) + (if B then 1 else 0) := by
    intro A B _ _
    by_cases hA : A <;> by_cases hB : B <;> simp only [hA, hB, and_true, and_false, or_false,
      false_or, ite_true, ite_false]
    · rw [show {u | u = u₁ ∨ u = u₂} = ({u₁, u₂} : Set ι) from rfl, Set.ncard_pair hu₁₂]
    · rw [show {u | u = u₁} = ({u₁} : Set ι) from rfl, Set.ncard_singleton]
    · rw [show {u | u = u₂} = ({u₂} : Set ι) from rfl, Set.ncard_singleton]
    · simp
  have hone : ∀ {s : ℝ}, s₂ ≤ s → s ≤ 0 → a + s * b = 0 → (zeroIn f σ).ncard = 1 := by
    intro s hs1 hs2 hs
    have hmem : p + s • d ∈ zeroIn f σ := by rw [hZ]; exact ⟨s, hs1, hs2, rfl, hs⟩
    rw [hsub.eq_singleton_of_mem hmem, Set.ncard_singleton]
  have hnone : (∀ s : ℝ, s₂ ≤ s → s ≤ 0 → a + s * b ≠ 0) → (zeroIn f σ).ncard = 0 := by
    intro h
    have hempty : {w : ι → ℝ | ∃ s, s₂ ≤ s ∧ s ≤ 0 ∧ w = p + s • d ∧ a + s * b = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => by
        obtain ⟨s, hs1, hs2, _, hs⟩ := hw
        exact h s hs1 hs2 hs
    rw [hZ, hempty, Set.ncard_empty]
  rw [hR, hR1]
  rcases lt_or_gt_of_ne ha with ha0 | ha0 <;> rcases lt_or_gt_of_ne ha' with ha0' | ha0'
  · have hneg : ∀ s : ℝ, s₂ ≤ s → s ≤ 0 → a + s * b ≠ 0 := fun s hs1 hs2 => by
      have := between_pos (a := -a) (b := -b) hs1 hs2 (by linarith) (by linarith)
      linarith
    rw [hnone hneg]
    simp [not_lt.mpr ha0.le, not_lt.mpr ha0'.le]
  · have hb : b < 0 := by nlinarith
    rw [hone (s := -a / b) ((le_div_iff_of_neg hb).mpr (by linarith))
      (div_nonpos_of_nonneg_of_nonpos (by linarith) hb.le)
      (by rw [div_mul_cancel₀ _ hb.ne]; ring)]
    simp [not_lt.mpr ha0.le, ha0']
  · have hb : 0 < b := by nlinarith
    rw [hone (s := -a / b) ((le_div_iff₀ hb).mpr (by linarith))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
      (by rw [div_mul_cancel₀ _ hb.ne']; ring)]
    simp [ha0, not_lt.mpr ha0'.le]
  · rw [hnone fun s hs1 hs2 => (between_pos hs1 hs2 ha0 ha0').ne']
    simp [ha0, ha0']

end Facet

/-! ### Lemma 4.5 -/

section Global

variable [DecidableEq ι] {f : ι → Fin (n + 1) → ℝ} {K : PreAbstractSimplicialComplex ι}

omit [DecidableEq ι] in
theorem supp_eq_supp {σ σ' : Finset ι} {w : ι → ℝ} (hw : IsPointOf σ w) (hw' : IsPointOf σ' w) :
    supp σ w = supp σ' w := by
  ext v
  simp only [supp, Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨by_contra fun hv => h (hw'.1 v hv), h⟩
  · rintro ⟨-, h⟩
    exact ⟨by_contra fun hv => h (hw.1 v hv), h⟩

omit [DecidableEq ι] in
theorem supp_eq_self {σ : Finset ι} {w : ι → ℝ}
    (h : σ.card ≤ (supp σ w).card) : supp σ w = σ :=
  Finset.eq_of_subset_of_card_le (supp_subset σ w) h

/-- A common zero of the first `d - 1` components on a ridge is unique. -/
theorem subsingleton_ridge (hN : IsNondegenerate K f) {ρ : Finset ι} (hρ : ρ ∈ K)
    (hρc : ρ.card = n + 1) :
    {w | IsPointOf ρ w ∧ IsHeadZero f ρ w}.Subsingleton := by
  rintro w ⟨hw, hwz⟩ w' ⟨hw', hw'z⟩
  by_contra hne
  have hd := isKer_sub hw hwz hw' hw'z
  have hne' : ∃ v ∈ ρ, (w' - w) v ≠ 0 := by
    by_contra h
    push Not at h
    refine hne (funext fun v => ?_)
    by_cases hv : v ∈ ρ
    · have := h v hv
      simp only [Pi.sub_apply] at this
      linarith
    · rw [hw.1 v hv, hw'.1 v hv]
  obtain ⟨t, -, u, hu, -, hq, hpos⟩ := exists_exit hw.2.1 hd.1 (exists_neg_of_isKer hd hne')
  obtain ⟨hq1, hq2⟩ := feasible_add_smul hw hwz hd hpos
  have h1 := card_supp_of_isHeadZero hN hρ hq1 hq2
  have hsub : supp ρ (w + t • (w' - w)) ⊆ ρ.erase u := fun x hx => Finset.mem_erase.mpr
    ⟨fun h => (Finset.mem_filter.mp hx).2 (by rw [h]; simpa using hq), supp_subset _ _ hx⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hu, hρc] at this
  omega

omit [DecidableEq ι] in
/-- **Lemma 4.5 of arXiv:1701.04955** (after Ramos). Let `K` be a finite weak
`d`-pseudomanifold (`d = n + 1`) and `f` a non-degenerate facewise affine map from `K` to `ℝ^d`.
Then the number `r(f)` of zeros of `f` and the number `r₊(f)` of zeros of `(f₁, …, f_{d-1})` in
`∂K` with positive last component `f_d` have the same parity. -/
theorem even_ncard_zeroSet_add_ncard_posBoundarySet (hK : K.IsWeakPseudomanifold (n + 1))
    (hfin : K.faces.Finite) (hN : IsNondegenerate K f) :
    Even ((zeroSet K f).ncard + (posBoundarySet K f).ncard) := by
  classical
  set F := hfin.toFinset.filter fun σ => σ.card = n + 2 with hFdef
  set Rs := hfin.toFinset.filter fun ρ => ρ.card = n + 1 with hRsdef
  have hF : ∀ {σ}, σ ∈ F ↔ σ ∈ K ∧ σ.card = n + 2 := by
    intro σ
    rw [hFdef, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  have hRs : ∀ {ρ}, ρ ∈ Rs ↔ ρ ∈ K ∧ ρ.card = n + 1 := by
    intro ρ
    rw [hRsdef, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  -- the zeros of `f`, facet by facet
  have hZfin : ∀ σ ∈ F, (zeroIn f σ).Finite := fun σ hσ =>
    (even_facet hN (hF.mp hσ).1 (hF.mp hσ).2).2.finite
  have hZ : zeroSet K f = ↑(F.attach.biUnion fun σ => (hZfin σ.1 σ.2).toFinset) := by
    ext w
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, Set.Finite.coe_toFinset,
      Set.iUnion_true, Set.mem_iUnion]
    constructor
    · rintro ⟨τ, hτ, hw, hz⟩
      have h1 := card_supp_of_zero hN hτ hw hz
      have hsK : supp τ w ∈ K := mem_of_mem_of_subset hτ (supp_subset τ w) (supp_nonempty hw)
      have h2 := hK.isPure.card_le hsK
      refine ⟨⟨supp τ w, hF.mpr ⟨hsK, by omega⟩⟩, isPointOf_supp hw, ?_⟩
      rw [affineValue_supp hw, hz]
    · rintro ⟨⟨σ, hσ⟩, hw, hz⟩
      exact ⟨σ, (hF.mp hσ).1, hw, hz⟩
  have hsuppσ : ∀ σ ∈ F, ∀ w ∈ zeroIn f σ, supp σ w = σ := fun σ hσ w hw => supp_eq_self
    (by rw [(hF.mp hσ).2]; exact card_supp_of_zero hN (hF.mp hσ).1 hw.1 hw.2)
  have hZcard : (zeroSet K f).ncard = ∑ σ ∈ F, (zeroIn f σ).ncard := by
    rw [hZ, Set.ncard_coe_finset, Finset.card_biUnion]
    · rw [← Finset.sum_attach F fun σ => (zeroIn f σ).ncard]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Set.ncard_eq_toFinset_card _ (hZfin σ.1 σ.2)]
    · intro σ _ σ' _ hne
      refine Finset.disjoint_left.mpr fun w hw hw' => hne (Subtype.ext ?_)
      rw [Set.Finite.mem_toFinset] at hw hw'
      rw [← hsuppσ σ.1 σ.2 w hw, ← hsuppσ σ'.1 σ'.2 w hw', supp_eq_supp hw.1 hw'.1]
  -- the zeros on the boundary, ridge by ridge
  set Rb := Rs.filter fun ρ => K.IsBoundaryRidge (n + 1) ρ ∧ IsPosRidge f ρ with hRbdef
  have hPB : posBoundarySet K f = ⋃ ρ ∈ Rb, {w | IsPointOf ρ w ∧ IsHeadZero f ρ w ∧
      0 < affineValue f ρ w (Fin.last n)} := by
    ext w
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨τ, hτ, hw, hwz, hpos⟩
      obtain ⟨-, R, hR, hτR⟩ := mem_pseudomanifoldBoundary_iff.mp hτ
      obtain ⟨hRK, hRc⟩ := isRidge_iff.mp (isBoundaryRidge_iff.mp hR).1
      have hτK : τ ∈ K := pseudomanifoldBoundary_le K (n + 1) hτ
      have h1 := card_supp_of_isHeadZero hN hτK hw hwz
      have hsR : supp τ w = R := Finset.eq_of_subset_of_card_le
        ((supp_subset τ w).trans hτR) (by omega)
      have hwR : IsPointOf R w := hsR ▸ isPointOf_supp hw
      have hval : affineValue f R w = affineValue f τ w := by
        rw [← hsR, affineValue_supp hw]
      refine ⟨R, Finset.mem_filter.mpr ⟨hRs.mpr ⟨hRK, hRc⟩, hR, w, hwR, ?_, ?_⟩, hwR, ?_, ?_⟩
      · intro i; rw [hval]; exact hwz i
      · rw [hval]; exact hpos
      · intro i; rw [hval]; exact hwz i
      · rw [hval]; exact hpos
    · rintro ⟨R, hR, hw⟩
      obtain ⟨-, hRb, -⟩ := Finset.mem_filter.mp hR
      exact ⟨R, mem_pseudomanifoldBoundary_iff.mpr ⟨nonempty_of_mem
        (isRidge_iff.mp (isBoundaryRidge_iff.mp hRb).1).1, R, hRb, subset_rfl⟩, hw⟩
  have hPBcard : (posBoundarySet K f).ncard = Rb.card := by
    rw [hPB]
    have hsing : ∀ ρ ∈ Rb, ∃ w, {w | IsPointOf ρ w ∧ IsHeadZero f ρ w ∧
        0 < affineValue f ρ w (Fin.last n)} = {w} := by
      intro ρ hρ
      obtain ⟨hρRs, -, w, hw⟩ := Finset.mem_filter.mp hρ
      refine ⟨w, Set.Subsingleton.eq_singleton_of_mem (fun x hx y hy => ?_) hw⟩
      exact subsingleton_ridge hN (hRs.mp hρRs).1 (hRs.mp hρRs).2 ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩
    choose! g hg using hsing
    have : (⋃ ρ ∈ Rb, {w | IsPointOf ρ w ∧ IsHeadZero f ρ w ∧
        0 < affineValue f ρ w (Fin.last n)}) = ↑(Rb.image g) := by
      ext w
      simp only [Set.mem_iUnion, exists_prop, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨ρ, hρ, hw⟩
        rw [hg ρ hρ] at hw
        exact ⟨ρ, hρ, hw.symm⟩
      · rintro ⟨ρ, hρ, rfl⟩
        refine ⟨ρ, hρ, ?_⟩
        rw [hg ρ hρ]
        rfl
    rw [this, Set.ncard_coe_finset, Finset.card_image_of_injOn]
    intro ρ hρ ρ' hρ' heq
    have hw : g ρ ∈ {w | IsPointOf ρ w ∧ IsHeadZero f ρ w ∧ 0 < affineValue f ρ w (Fin.last n)} :=
      by rw [hg ρ hρ]; rfl
    have hw' : g ρ' ∈ {w | IsPointOf ρ' w ∧ IsHeadZero f ρ' w ∧
        0 < affineValue f ρ' w (Fin.last n)} := by rw [hg ρ' hρ']; rfl
    have hρs := hRs.mp (Finset.mem_filter.mp hρ).1
    have hρs' := hRs.mp (Finset.mem_filter.mp hρ').1
    have e1 : supp ρ (g ρ) = ρ := supp_eq_self
      (by rw [hρs.2]; exact card_supp_of_isHeadZero hN hρs.1 hw.1 hw.2.1)
    have e2 : supp ρ' (g ρ') = ρ' := supp_eq_self
      (by rw [hρs'.2]; exact card_supp_of_isHeadZero hN hρs'.1 hw'.1 hw'.2.1)
    rw [heq] at hw e1
    calc ρ = supp ρ (g ρ') := e1.symm
      _ = supp ρ' (g ρ') := supp_eq_supp hw.1 hw'.1
      _ = ρ' := e2
  -- double counting
  have hfacet : ∀ σ ∈ F, {u | u ∈ σ ∧ IsPosRidge f (σ.erase u)}.ncard =
      (Rs.filter fun ρ => ρ ⊆ σ ∧ IsPosRidge f ρ).card := by
    intro σ hσ
    obtain ⟨hσK, hσc⟩ := hF.mp hσ
    have : {u | u ∈ σ ∧ IsPosRidge f (σ.erase u)} = ↑(σ.filter fun u => IsPosRidge f (σ.erase u)) :=
      by ext u; simp
    rw [this, Set.ncard_coe_finset]
    refine Finset.card_bij (fun u _ => σ.erase u) (fun u hu => ?_) (fun u hu u' hu' h => ?_)
      (fun ρ hρ => ?_)
    · obtain ⟨hu, hQ⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨hRs.mpr ⟨mem_of_mem_of_subset hσK (Finset.erase_subset u σ)
        ?_, ?_⟩, Finset.erase_subset u σ, hQ⟩
      · rw [← Finset.card_pos, Finset.card_erase_of_mem hu]
        omega
      · rw [Finset.card_erase_of_mem hu]
        omega
    · exact (Finset.erase_inj σ (Finset.mem_filter.mp hu).1).mp h
    · obtain ⟨hρRs, hρσ, hQ⟩ := Finset.mem_filter.mp hρ
      have hρc := (hRs.mp hρRs).2
      have hcard : (σ \ ρ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hρσ]
        omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
      have huσ : u ∈ σ := (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).1
      have hρeq : σ.erase u = ρ := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
        · refine Finset.mem_erase.mpr ⟨fun h => ?_, hρσ hx⟩
          have : u ∈ σ \ ρ := hu ▸ Finset.mem_singleton_self u
          exact (Finset.mem_sdiff.mp this).2 (h ▸ hx)
        · rw [Finset.card_erase_of_mem huσ]
          omega
      exact ⟨u, Finset.mem_filter.mpr ⟨huσ, hρeq ▸ hQ⟩, hρeq⟩
  have hinc : ∀ ρ ∈ Rs, ((F.filter fun σ => ρ ⊆ σ) : Set (Finset ι)) =
      K.incidentFacets (n + 1) ρ := by
    intro ρ _
    ext σ
    rw [Finset.coe_filter, Set.mem_ofPred_eq, mem_incidentFacets_iff, hF]
    tauto
  have hc : ∀ ρ ∈ Rs, ((F.filter fun σ => ρ ⊆ σ).card = 1 ↔ K.IsBoundaryRidge (n + 1) ρ) ∧
      ((F.filter fun σ => ρ ⊆ σ).card = 1 ∨ (F.filter fun σ => ρ ⊆ σ).card = 2) := by
    intro ρ hρ
    have hρr : K.IsRidge (n + 1) ρ := isRidge_iff.mpr (hRs.mp hρ)
    have he : (K.incidentFacets (n + 1) ρ).encard = (F.filter fun σ => ρ ⊆ σ).card := by
      rw [← hinc ρ hρ, Set.encard_coe_eq_coe_finsetCard]
    have h2 := (isWeakPseudomanifold_iff.mp hK).2 hρr
    rw [he] at h2
    obtain ⟨σ, hσ, hρσ, hσc⟩ := hK.isPure.exists_coface (hRs.mp hρ).1
    have h1 : 1 ≤ (F.filter fun σ => ρ ⊆ σ).card :=
      Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hF.mpr ⟨hσ, hσc⟩, hρσ⟩⟩
    refine ⟨?_, ?_⟩
    · rw [isBoundaryRidge_iff, he]
      exact ⟨fun h => ⟨hρr, by rw [h]; rfl⟩, fun ⟨_, h⟩ => by exact_mod_cast h⟩
    · have : (F.filter fun σ => ρ ⊆ σ).card ≤ 2 := by exact_mod_cast h2
      omega
  -- parity in `ZMod 2`
  rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_add, hZcard, hPBcard, Nat.cast_sum]
  have hz : ∀ σ ∈ F, ((zeroIn f σ).ncard : ZMod 2) =
      ((Rs.filter fun ρ => ρ ⊆ σ ∧ IsPosRidge f ρ).card : ZMod 2) := by
    intro σ hσ
    have h := (even_facet hN (hF.mp hσ).1 (hF.mp hσ).2).1
    rw [hfacet σ hσ, ← ZMod.natCast_eq_zero_iff_even, Nat.cast_add] at h
    rw [eq_neg_of_add_eq_zero_left h, ZMod.neg_eq_self_mod_two]
  rw [Finset.sum_congr rfl hz]
  have hswap : ∑ σ ∈ F, ((Rs.filter fun ρ => ρ ⊆ σ ∧ IsPosRidge f ρ).card : ZMod 2) =
      ∑ ρ ∈ Rs.filter (IsPosRidge f), ((F.filter fun σ => ρ ⊆ σ).card : ZMod 2) := by
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases hQ : IsPosRidge f ρ <;> simp [hQ]
  rw [hswap]
  have hbd : ∀ ρ ∈ Rs.filter (IsPosRidge f), ((F.filter fun σ => ρ ⊆ σ).card : ZMod 2) =
      if K.IsBoundaryRidge (n + 1) ρ then 1 else 0 := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := hc ρ (Finset.mem_filter.mp hρ).1
    by_cases hb : K.IsBoundaryRidge (n + 1) ρ
    · rw [ite_eq_left hb, h1.mpr hb, Nat.cast_one]
    · rw [ite_eq_right hb]
      rcases h2 with h | h
      · exact absurd (h1.mp h) hb
      · rw [h]
        rfl
  rw [Finset.sum_congr rfl hbd, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_filter]
  have hfeq : (Rs.filter fun ρ => IsPosRidge f ρ ∧ K.IsBoundaryRidge (n + 1) ρ) = Rb := by
    rw [hRbdef]
    congr 1
    funext ρ
    exact propext and_comm
  rw [hfeq]
  exact ZModModule.add_self _

end Global

end TopComb.Pseudomanifold

end
