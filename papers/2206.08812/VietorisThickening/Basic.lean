module

public import TopComb.MetricThickening.Complex
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex

@[expose] public section

/-!
# Vietoris complexes, Vietoris thickenings and masses of sets: Section 2 of arXiv:2206.08812

H. Adams, F. Frick, Ž. Virk, *Vietoris thickenings and complexes have isomorphic homotopy groups*.
For a cover `𝒰 = (U i)_{i : ι}` of a metric space `X`, the Vietoris complex `𝒱(𝒰)` has as faces
the nonempty finite sets contained in some `U i` (`vietorisComplex`), and the Vietoris thickening
`𝒱^m(𝒰)` is its metric thickening, the space of finitely supported probability laws whose
support lies in some `U i`, with the first Wasserstein metric (`TopComb.ComplexThickening`). A
cover is uniformly bounded if the distances within its sets are bounded by one constant
(`UniformlyBounded`).

* `M_Y`, the laws supported in `Y` (`M`), and the mass `μ(Y)` of a set (`FiniteProbability.mass`,
  the integral of its indicator).
* Moving mass out of an open set costs: if every point of `supp μ ∩ U` is at distance at least `ε`
  from the complement of `U`, then `(μ(U) − ν(U)) ε ≤ d_W(μ, ν)` (`mass_sub_mul_le_dist`).
  Hence `{μ | p < μ(U)}` is open for open `U` (`isOpen_lt_mass`).
* The Vietoris–Rips complex `VR(X; r)` (diameters `< r`) is the Vietoris complex of the cover by
  the open sets of diameter `< r` (`vietorisComplex_ripsCover`), and the Čech complex `Č(X; r)`
  (open balls) is both the Vietoris complex and the nerve of the cover by open `r`-balls
  (`vietorisComplex_ballCover`, `nerve_ballCover`); the covers are `r`- and `2r`-bounded.
-/

noncomputable section

open Set Metric TopComb

namespace VietorisThickening

variable {X : Type*} {ι : Type*}

/-- The Vietoris complex `𝒱(𝒰)` of a cover: the nonempty finite sets contained in a set of the
cover. -/
def vietorisComplex (U : ι → Set X) (hU : ⋃ i, U i = univ) : AbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∃ i, (σ : Set X) ⊆ U i}
  isRelLowerSet_faces := fun _ ⟨hσ, i, hi⟩ =>
    ⟨hσ, fun _ hτσ hτ => ⟨hτ, i, (Finset.coe_subset.mpr hτσ).trans hi⟩⟩
  singleton_mem x := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hU ▸ mem_univ x : x ∈ ⋃ i, U i)
    exact ⟨Finset.singleton_nonempty x, i, by simpa using hi⟩

theorem mem_vietorisComplex {U : ι → Set X} {hU : ⋃ i, U i = univ} {σ : Finset X} :
    σ ∈ vietorisComplex U hU ↔ σ.Nonempty ∧ ∃ i, (σ : Set X) ⊆ U i := ⟨id, id⟩

/-- The Vietoris thickening `𝒱^m(𝒰)`. -/
abbrev Thickening (U : ι → Set X) (hU : ⋃ i, U i = univ) : Type _ :=
  ComplexThickening (vietorisComplex U hU)

variable [MetricSpace X] in
/-- A cover is uniformly bounded if the distances within its sets have a common bound. -/
def UniformlyBounded (U : ι → Set X) : Prop :=
  ∃ D, ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ D

/-- `M_Y`: the finitely supported probability laws supported in `Y`. -/
def M (Y : Set X) : Set (FiniteProbability X) := {μ | (μ.weights.support : Set X) ⊆ Y}

theorem mem_M {Y : Set X} {μ : FiniteProbability X} :
    μ ∈ M Y ↔ (μ.weights.support : Set X) ⊆ Y := Iff.rfl

theorem M_mono {Y Z : Set X} (h : Y ⊆ Z) : M Y ⊆ M Z := fun _ hμ => hμ.trans h

theorem M_inter (Y Z : Set X) : M (Y ∩ Z) = M Y ∩ M Z := by
  ext μ
  simp [mem_M, subset_inter_iff]

theorem M_iInter {κ : Type*} (Y : κ → Set X) : M (⋂ k, Y k) = ⋂ k, M (Y k) := by
  ext μ
  simp [mem_M, subset_iInter_iff]

theorem dirac_mem_M {Y : Set X} {x : X} : FiniteProbability.dirac x ∈ M Y ↔ x ∈ Y := by
  simp [mem_M]

theorem M_nonempty {Y : Set X} : (M Y).Nonempty ↔ Y.Nonempty := by
  refine ⟨fun ⟨μ, hμ⟩ => ?_, fun ⟨x, hx⟩ => ⟨_, dirac_mem_M.mpr hx⟩⟩
  obtain ⟨x, hx⟩ := μ.support_nonempty
  exact ⟨x, hμ hx⟩

namespace FiniteProbability

open TopComb.FiniteProbability

/-- The mass `μ(Y)` of a set: the integral of its indicator. -/
def mass (μ : FiniteProbability X) (Y : Set X) : ℝ := linearExt (Y.indicator 1) μ

theorem mass_eq_sum (μ : FiniteProbability X) (Y : Set X) [DecidablePred (· ∈ Y)] :
    mass μ Y = ∑ x ∈ μ.weights.support with x ∈ Y, μ.weights x := by
  rw [mass, linearExt, Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ Y <;> simp [hx]

theorem mass_nonneg (μ : FiniteProbability X) (Y : Set X) : 0 ≤ mass μ Y := by
  classical
  rw [mass_eq_sum]
  exact Finset.sum_nonneg fun x _ => μ.nonneg x

theorem mass_le_one (μ : FiniteProbability X) (Y : Set X) : mass μ Y ≤ 1 := by
  calc mass μ Y ≤ linearExt (fun _ => (1 : ℝ)) μ :=
        linearExt_mono μ fun x _ => by
          by_cases hx : x ∈ Y <;> simp [indicator, hx]
    _ = 1 := linearExt_const 1 μ

theorem mass_of_subset {μ : FiniteProbability X} {Y : Set X} (h : μ ∈ M Y) : mass μ Y = 1 := by
  rw [mass, ← linearExt_const 1 μ]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [h hx]

theorem mass_compl (μ : FiniteProbability X) (Y : Set X) : mass μ Yᶜ = 1 - mass μ Y := by
  rw [mass, mass, ← linearExt_const 1 μ, ← linearExt_sub]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ Y <;> simp [hx]

theorem mass_mono (μ : FiniteProbability X) {Y Z : Set X} (h : Y ⊆ Z) : mass μ Y ≤ mass μ Z :=
  linearExt_mono μ fun x _ => by
    by_cases hx : x ∈ Y
    · simp [hx, h hx]
    · by_cases hz : x ∈ Z <;> simp [hx, hz]

theorem mass_mix (s : unitInterval) (μ ν : FiniteProbability X) (Y : Set X) :
    mass (mix s μ ν) Y = (1 - (s : ℝ)) * mass μ Y + s * mass ν Y :=
  linearExt_mix _ s μ ν

/-- A law of positive mass on `Y` has a support point in `Y`. -/
theorem exists_mem_support_of_mass_pos {μ : FiniteProbability X} {Y : Set X}
    (h : 0 < mass μ Y) : ∃ x ∈ μ.weights.support, x ∈ Y := by
  classical
  rw [mass_eq_sum] at h
  obtain ⟨x, hx, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

/-- The mass of a set that contains no support point vanishes. -/
theorem mass_eq_zero {μ : FiniteProbability X} {Y : Set X}
    (h : ∀ x ∈ μ.weights.support, x ∉ Y) : mass μ Y = 0 :=
  le_antisymm (not_lt.mp fun hpos => by
    obtain ⟨x, hx, hxY⟩ := exists_mem_support_of_mass_pos hpos
    exact h x hx hxY) (mass_nonneg μ Y)

end FiniteProbability

section Metric

variable [MetricSpace X]

namespace FiniteProbability

open TopComb.FiniteProbability

/-- Moving the mass `μ(U) − ν(U)` out of `U` costs at least `ε` per unit when every point of
`supp μ ∩ U` is at distance at least `ε` from the complement of `U`. -/
theorem mass_sub_mul_le_dist {μ ν : FiniteProbability X} {U : Set X} {ε : ℝ} (hε : 0 ≤ ε)
    (hsep : ∀ x ∈ μ.weights.support, x ∈ U → ∀ y ∉ U, ε ≤ dist x y) :
    (mass μ U - mass ν U) * ε ≤ dist μ ν := by
  rcases eq_empty_or_nonempty Uᶜ with hc | hc
  · rw [compl_empty_iff] at hc
    subst hc
    rw [mass_of_subset (subset_univ _), mass_of_subset (subset_univ _), sub_self, zero_mul]
    exact dist_nonneg
  -- the `1`-Lipschitz function `min ε (d(·, Uᶜ))`
  set h : X → ℝ := fun z => min ε (infDist z Uᶜ) with hh
  have hlip : LipschitzWith 1 h := by
    simpa [hh] using (LipschitzWith.const ε).min (lipschitz_infDist_pt (Uᶜ))
  have hμ : mass μ U * ε = linearExt h μ := by
    rw [mass, linearExt, linearExt, Finsupp.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hxU : x ∈ U
    · have : ε ≤ infDist x Uᶜ := (le_infDist hc).mpr fun y hy => hsep x hx hxU y hy
      simp [hh, hxU, min_eq_left this]
    · have : infDist x Uᶜ = 0 := infDist_zero_of_mem hxU
      simp [hh, hxU, this, min_eq_right hε]
  have hν : linearExt h ν ≤ mass ν U * ε := by
    rw [mass, linearExt, linearExt, Finsupp.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxU : x ∈ U
    · simp only [hh, indicator_of_mem hxU, Pi.one_apply, mul_one]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (ν.nonneg x)
    · have : infDist x Uᶜ = 0 := infDist_zero_of_mem hxU
      simp [hh, hxU, this, min_eq_right hε]
  have hd := linearExt_sub_le_dist hlip μ ν
  nlinarith

/-- A positive separation from the complement for the finitely many points of `s` in an open
set. -/
theorem exists_pos_sep (s : Finset X) {U : Set X} (hU : IsOpen U) :
    ∃ ε > 0, ∀ x ∈ s, x ∈ U → ∀ y ∉ U, ε ≤ dist x y := by
  have hev : ∀ x ∈ s, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), x ∈ U → ball x ε ⊆ U := by
    intro x _
    by_cases hxU : x ∈ U
    · obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε _
      exact (ball_subset_ball hε.2.le).trans hball
    · exact Filter.Eventually.of_forall fun _ h => absurd h hxU
  obtain ⟨ε, hεs, hε⟩ := (((Filter.eventually_all_finset s).mpr hev).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))).exists
  refine ⟨ε, hε, fun x hx hxU y hy => ?_⟩
  by_contra hlt
  exact hy (hεs x hx hxU (mem_ball'.mpr (not_le.mp hlt)))

/-- A law within `(μ(U) − p) ε` of `μ` has mass more than `p` on `U` when the points of
`supp μ ∩ U` are at distance at least `ε` from the complement of `U`. -/
theorem lt_mass_of_dist_lt {μ ν : FiniteProbability X} {U : Set X} {ε p : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ μ.weights.support, x ∈ U → ∀ y ∉ U, ε ≤ dist x y)
    (h : dist μ ν < (mass μ U - p) * ε) : p < mass ν U := by
  have := mass_sub_mul_le_dist hε.le hsep (ν := ν)
  by_contra hle
  have : (mass μ U - p) * ε ≤ (mass μ U - mass ν U) * ε :=
    mul_le_mul_of_nonneg_right (by linarith [not_lt.mp hle]) hε.le
  linarith

/-- Having mass more than `p` on an open set is an open condition. -/
theorem isOpen_lt_mass {U : Set X} (hU : IsOpen U) (p : ℝ) :
    IsOpen {μ : FiniteProbability X | p < mass μ U} := by
  refine Metric.isOpen_iff.mpr fun μ hμ => ?_
  obtain ⟨ε, hε, hsep⟩ := exists_pos_sep μ.weights.support hU
  refine ⟨(mass μ U - p) * ε, mul_pos (sub_pos.mpr hμ) hε, fun ν hν => ?_⟩
  exact lt_mass_of_dist_lt hε hsep (by simpa [dist_comm] using hν)

end FiniteProbability

section Covers

variable (X) in
/-- The cover `𝒰_r` of `X` by the open sets of diameter less than `r`. -/
def ripsCover (r : ℝ) : {V : Set X // IsOpen V ∧ Bornology.IsBounded V ∧ diam V < r} → Set X :=
  Subtype.val

theorem iUnion_ripsCover {r : ℝ} (hr : 0 < r) : ⋃ i, ripsCover X r i = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⟨ball x (r / 3), isOpen_ball, isBounded_ball,
    (diam_ball (by positivity)).trans_lt (by linarith)⟩, mem_ball_self (by positivity)⟩

theorem uniformlyBounded_ripsCover (r : ℝ) : UniformlyBounded (ripsCover X r) :=
  ⟨r, fun i _ hx _ hy => (dist_le_diam_of_mem i.2.2.1 hx hy).trans i.2.2.2.le⟩

/-- The Vietoris–Rips complex `VR(X; r)` (finite sets of diameter less than `r`) is the Vietoris
complex of the cover by the open sets of diameter less than `r`. -/
theorem vietorisComplex_ripsCover {r : ℝ} (hr : 0 < r) :
    vietorisComplex (ripsCover X r) (iUnion_ripsCover hr) = vietorisRipsLtComplex X hr := by
  classical
  ext σ
  change σ ∈ vietorisComplex _ _ ↔ σ ∈ vietorisRipsLt X r
  rw [mem_vietorisComplex, mem_vietorisRipsLt]
  refine ⟨fun ⟨hσ, i, hi⟩ => ⟨hσ, fun x hx y hy =>
    (dist_le_diam_of_mem i.2.2.1 (hi hx) (hi hy)).trans_lt i.2.2.2⟩, fun ⟨hσ, hd⟩ => ⟨hσ, ?_⟩⟩
  -- the largest distance `m < r` in `σ` and the union of the `(r − m)/3`-balls around `σ`
  set m := (σ ×ˢ σ).sup' (hσ.product hσ) fun q => dist q.1 q.2 with hm
  have hmr : m < r := by
    obtain ⟨q, hq, hqe⟩ := (σ ×ˢ σ).exists_mem_eq_sup' (hσ.product hσ) fun q => dist q.1 q.2
    rw [hm, hqe]
    exact hd _ (Finset.mem_product.mp hq).1 _ (Finset.mem_product.mp hq).2
  have hle : ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ m := fun x hx y hy =>
    Finset.le_sup' (fun q : X × X => dist q.1 q.2) (b := (x, y)) (Finset.mem_product.mpr ⟨hx, hy⟩)
  obtain ⟨x₀, hx₀⟩ := hσ
  have hm0 : 0 ≤ m := (dist_nonneg).trans (hle x₀ hx₀ x₀ hx₀)
  set ε := (r - m) / 3 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set V := ⋃ x ∈ σ, ball x ε
  have hVb : Bornology.IsBounded V :=
    (Bornology.isBounded_biUnion_finset σ).mpr fun _ _ => isBounded_ball
  have hVd : diam V ≤ m + 2 * ε := by
    refine diam_le_of_forall_dist_le (by linarith) fun a ha b hb => ?_
    obtain ⟨x, hx, hax⟩ := mem_iUnion₂.mp ha
    obtain ⟨y, hy, hby⟩ := mem_iUnion₂.mp hb
    have := dist_triangle4 a x y b
    have h1 := mem_ball.mp hax
    have h2 := mem_ball'.mp hby
    linarith [hle x hx y hy]
  refine ⟨⟨V, isOpen_biUnion fun _ _ => isOpen_ball, hVb, hVd.trans_lt (by rw [hε]; linarith)⟩,
    fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hεpos⟩⟩

variable (X) in
/-- The cover of `X` by the open balls of radius `r`, indexed by their centers. -/
def ballCover (r : ℝ) : X → Set X := fun x => ball x r

theorem iUnion_ballCover {r : ℝ} (hr : 0 < r) : ⋃ x, ballCover X r x = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, mem_ball_self hr⟩

theorem uniformlyBounded_ballCover (r : ℝ) : UniformlyBounded (ballCover X r) :=
  ⟨2 * r, fun z x hx y hy => by
    have := dist_triangle_right x y z
    have h1 := mem_ball.mp hx
    have h2 := mem_ball.mp hy
    linarith⟩

/-- The Čech complex `Č(X; r)` (finite sets whose open `r`-balls meet) is the Vietoris complex of
the cover by open `r`-balls. -/
theorem vietorisComplex_ballCover {r : ℝ} (hr : 0 < r) :
    vietorisComplex (ballCover X r) (iUnion_ballCover hr) = cechLtComplex X hr := by
  ext σ
  change σ ∈ vietorisComplex _ _ ↔ σ ∈ cechLt X r
  rw [mem_vietorisComplex, mem_cechLt]
  exact and_congr_right fun _ => exists_congr fun z =>
    ⟨fun h x hx => mem_ball_comm.mp (h hx), fun h x hx => mem_ball_comm.mp (h x hx)⟩

/-- The Čech complex `Č(X; r)` is the nerve of the cover by open `r`-balls. -/
theorem nerve_ballCover {r : ℝ} (hr : 0 < r) :
    AbstractSimplicialComplex.nerve (ballCover X r) (fun x => ⟨x, mem_ball_self hr⟩) =
      cechLtComplex X hr := by
  ext σ
  change σ ∈ AbstractSimplicialComplex.nerve _ _ ↔ σ ∈ cechLt X r
  rw [mem_cechLt]
  refine and_congr_right fun _ => ⟨fun ⟨z, hz⟩ => ⟨z, fun x hx => mem_iInter₂.mp hz x hx⟩,
    fun ⟨z, hz⟩ => ⟨z, mem_iInter₂.mpr hz⟩⟩

end Covers

end Metric

end VietorisThickening
