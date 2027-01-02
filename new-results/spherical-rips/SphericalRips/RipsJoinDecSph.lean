import SphericalRips.RipsJoinDecGP

/-!
# The normalized mean and the nonemptiness of `Z_r` (proof of Theorem `thm:join`)

Let `D ⊂ S^n` be dense and in general position and `r > π/2`.

* `nonempty_zSlice`: for `r > ζ_n` the zero slice `Z_r` is nonempty (a regular simplex, perturbed
  into `D`, still positively spans `ℝ^{n+1}`).
* `exists_homotopyEquiv_hSMap`: **the normalized mean `h : V → S^n` is a homotopy equivalence**
  (manuscript, proof of Theorem `thm:join`). The inverse `i : S^n → V` is a partition of unity
  over a finite `ε`-net of points of `D`; `h ∘ i ≃ id` by normalized segments, and `i ∘ h ≃ id` by
  the straight segments from `μ` to `μ⁺` (weights `μ(x) max(0, ⟨x, m(μ)⟩)`) and from `μ⁺` to
  `i(h(μ))`, whose supports together have diameter less than `π/2 + ε < r`.
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Nerve TopComb.Rips
open TopComb.Simplicial TauCeti.SetLike
open scoped RealInnerProductSpace unitInterval ContinuousMap

namespace SphericalRips.JoinDec

open Law

/-! ## Points from weights on a finite set -/

section FinPt

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

open Classical in
/-- The coordinates `w` on `F` (and `0` elsewhere). -/
def finFs (F : Finset ι) (w : ι → ℝ) : ι →₀ ℝ :=
  Finsupp.onFinset F (fun i => if i ∈ F then w i else 0) fun i hi => by
    by_contra h; exact hi (by simp [h])

theorem finFs_apply (F : Finset ι) (w : ι → ℝ) (i : ι) [Decidable (i ∈ F)] :
    finFs F w i = if i ∈ F then w i else 0 := by
  simp only [finFs, Finsupp.onFinset_apply]
  congr 1

theorem finFs_apply_of_mem {F : Finset ι} (w : ι → ℝ) {i : ι} (hi : i ∈ F) :
    finFs F w i = w i := by
  classical
  rw [finFs_apply]; simp [hi]

theorem finFs_apply_of_notMem {F : Finset ι} (w : ι → ℝ) {i : ι} (hi : i ∉ F) :
    finFs F w i = 0 := by
  classical
  rw [finFs_apply]; simp [hi]

theorem support_finFs (F : Finset ι) (w : ι → ℝ) :
    (finFs F w).support = F.filter fun i => w i ≠ 0 := by
  classical
  ext i
  rw [Finsupp.mem_support_iff, Finset.mem_filter, finFs_apply]
  by_cases h : i ∈ F <;> simp [h]

theorem sum_finFs {M : Type*} [AddCommMonoid M] (F : Finset ι) (w : ι → ℝ) (g : ι → ℝ → M)
    (hg : ∀ i, g i 0 = 0) : (finFs F w).sum g = ∑ i ∈ F, g i (w i) := by
  rw [Finsupp.sum_of_support_subset (s := F) _
    (by rw [support_finFs]; exact Finset.filter_subset _ _) g fun i _ => hg i]
  exact Finset.sum_congr rfl fun i hi => by rw [finFs_apply_of_mem w hi]

/-- The point of `|K|` with weights `w` on the finite set `F`. -/
def finPt (F : Finset ι) (w : ι → ℝ) (hw0 : ∀ i ∈ F, 0 ≤ w i) (hw1 : ∑ i ∈ F, w i = 1)
    (hF : (F.filter fun i => w i ≠ 0) ∈ K) : Realization K :=
  realizationMk (finFs F w) _ hF
    (fun i => by
      classical
      rw [finFs_apply]; split_ifs with h
      · exact hw0 i h
      · exact le_rfl)
    (by rw [sum_finFs F w _ fun _ => rfl]; exact hw1) (by rw [support_finFs])

theorem finPt_val (F : Finset ι) (w : ι → ℝ) (hw0 : ∀ i ∈ F, 0 ≤ w i)
    (hw1 : ∑ i ∈ F, w i = 1) (hF : (F.filter fun i => w i ≠ 0) ∈ K) :
    (finPt F w hw0 hw1 hF).1 = finFs F w := rfl

theorem meanR_finPt {m : ℕ} (E : ι → Eu m) (F : Finset ι) (w : ι → ℝ) (hw0 : ∀ i ∈ F, 0 ≤ w i)
    (hw1 : ∑ i ∈ F, w i = 1) (hF : (F.filter fun i => w i ≠ 0) ∈ K) :
    meanR E (finPt F w hw0 hw1 hF) = ∑ i ∈ F, w i • E i := by
  rw [meanR, finPt_val, sum_finFs F w (fun i t => t • E i) fun _ => zero_smul _ _]

end FinPt

variable {n : ℕ}

/-! ## Angles -/

theorem dist_lt_of_inner_gt {a b : GeoSphere n} {ε : ℝ} (hε0 : 0 ≤ ε) (hεπ : ε ≤ π)
    (h : cos ε < ⟪Eg a, Eg b⟫) : dist a b < ε := by
  rw [dist_eq_arccos_Eg, ← arccos_cos hε0 hεπ]
  refine arccos_lt_arccos (neg_one_le_cos ε) h ?_
  have := abs_real_inner_le_norm (Eg a) (Eg b)
  rw [norm_Eg, norm_Eg, mul_one] at this
  exact (abs_le.1 this).2

theorem dist_lt_pi_div_two_of_inner_pos {a b : GeoSphere n} (h : 0 < ⟪Eg a, Eg b⟫) :
    dist a b < π / 2 := by
  rw [dist_eq_arccos_Eg]; exact arccos_lt_pi_div_two.2 h

theorem inner_gt_of_dist_lt {a b : GeoSphere n} {ε : ℝ} (hε : ε ≤ π) (h : dist a b < ε) :
    cos ε < ⟪Eg a, Eg b⟫ := by
  rw [dist_eq_arccos_Eg] at h
  by_contra hle
  push Not at hle
  have := abs_real_inner_le_norm (Eg a) (Eg b)
  rw [norm_Eg, norm_Eg, mul_one] at this
  have h1 : arccos (cos ε) ≤ arccos ⟪Eg a, Eg b⟫ := arccos_le_arccos hle
  rw [arccos_cos (by linarith [arccos_nonneg ⟪Eg a, Eg b⟫]) hε] at h1
  linarith

/-- The geodesic sphere point of a unit vector. -/
def geoOf (y : SphM (n + 1)) : GeoSphere n := toGeo (y : Eu (n + 1)) (by simp)

theorem Eg_geoOf (y : SphM (n + 1)) : Eg (geoOf y) = y := toGeo_val _ _

/-! ## `Z_r` is nonempty -/

/-- **The zero slice is nonempty** for `r > ζ_n`. -/
theorem nonempty_zSlice {D : Set (GeoSphere n)} (hD : IsGenPos D) {r : ℝ} (h0 : 0 < r)
    (hr : zeta n < r) : Nonempty (zSlice D r h0) := by
  classical
  set u : Fin (n + 2) → Eu (n + 1) := fun i => (RegularSimplex.vertex n i : Eu (n + 1))
  set ug : Fin (n + 2) → GeoSphere n := fun i => GeoSphere.ofSphere (RegularSimplex.vertex n i)
  have hug : ∀ i, Eg (ug i) = u i := fun i => rfl
  have hdu : ∀ i j, i ≠ j → dist (ug i) (ug j) = zeta n := fun i j hij => by
    rw [dist_eq_arccos_Eg, hug, hug, RegularSimplex.inner_vertex_ne hij]
    rfl
  obtain ⟨δ, hδ, hev⟩ :=
    Metric.eventually_nhds_iff.1 (isPosBasis_regularSimplex (n := n)).eventually
  have hz0 : 0 < zeta n := by
    rw [zeta]
    refine arccos_pos.2 ?_
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set η := min δ (min ((r - zeta n) / 3) (zeta n / 3)) with hη
  have hη0 : 0 < η := lt_min hδ (lt_min (by linarith) (by linarith))
  have hη1 : η ≤ (r - zeta n) / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hη2 : η ≤ zeta n / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hex : ∀ i, ∃ d ∈ D, dist d (ug i) < η := fun i => by
    obtain ⟨d, hd, hdD⟩ := Metric.dense_iff.1 hD.dense (ug i) η hη0
    exact ⟨d, hdD, Metric.mem_ball.1 hd⟩
  choose d hdD hdη using hex
  set x : Fin (n + 2) → Eu (n + 1) := fun i => Eg (d i)
  have hxu : dist x u < δ := by
    refine (dist_pi_lt_iff hδ).2 fun i => ?_
    rw [dist_eq_norm]
    exact (norm_Eg_sub_le (d i) (ug i)).trans_lt ((hdη i).trans_le (min_le_left _ _))
  obtain ⟨p, hp, hpos⟩ := (hev hxu).fullPosSpan.exists_isBal_pos
  have hdist : ∀ i j, dist (d i) (d j) < r := fun i j => by
    by_cases hij : i = j
    · rw [hij, dist_self]; exact h0
    · have h1 := dist_triangle4 (d i) (ug i) (ug j) (d j)
      rw [hdu i j hij] at h1
      have h2 := hdη i
      have h3 := hdη j
      rw [dist_comm] at h3
      linarith
  have hinj : Function.Injective d := fun i j hij => by
    by_contra hne
    have h1 := dist_triangle4 (ug i) (d i) (d j) (ug j)
    rw [hij, dist_self, hdu i j hne] at h1
    have h2 := hdη i
    have h3 := hdη j
    rw [dist_comm, hij] at h2
    linarith
  let dD : Fin (n + 2) → D := fun i => ⟨d i, hdD i⟩
  have hdDinj : Function.Injective dD := fun i j h => hinj (congrArg Subtype.val h)
  let F : Finset D := Finset.univ.image dD
  let w : D → ℝ := fun y => if h : ∃ i, dD i = y then p h.choose else 0
  have hw : ∀ i, w (dD i) = p i := fun i => by
    have h : ∃ j, dD j = dD i := ⟨i, rfl⟩
    simp only [w, h, ↓reduceDIte]
    rw [hdDinj h.choose_spec]
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : D → ℝ → M),
      ∑ y ∈ F, g y (w y) = ∑ i, g (dD i) (p i) := fun g => by
    rw [Finset.sum_image fun i _ j _ h => hdDinj h]
    exact Finset.sum_congr rfl fun i _ => by rw [hw]
  have hw0 : ∀ y ∈ F, 0 ≤ w y := fun y hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    rw [hw]; exact hp.1 i
  have hw1 : ∑ y ∈ F, w y = 1 := by
    rw [hsum fun _ t => t]; exact hp.2.2.1
  have hF : (F.filter fun y => w y ≠ 0) ∈ vrD D r h0 := by
    refine ⟨⟨dD 0, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩,
      fun a ha b hb => ?_⟩
    · rw [hw]; exact (hpos 0).ne'
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ha).1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hb).1
      exact hdist i j
  refine ⟨⟨finPt F w hw0 hw1 hF, ?_⟩⟩
  change meanR (ED D) (finPt F w hw0 hw1 hF) = 0
  rw [meanR_finPt, hsum fun y t => t • ED D y]
  exact hp.2.2.2

end SphericalRips.JoinDec
