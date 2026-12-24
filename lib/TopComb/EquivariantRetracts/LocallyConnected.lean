module

public import TopComb.EquivariantRetracts.SimplexExtension
public import TopComb.Dimension.NerveMap
public import TopComb.Homotopy.EuclideanRetractExtension
public import PaperLib.Topology.Dimension.NobelingPontryagin
public import PaperLib.Topology.Dimension.EuclideanDimension
public import PaperLib.Topology.Dimension.TotallyNormal
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.LocallyClosed

/-!
# Locally connected spaces are neighborhood retracts

Borsuk's theorem (A. Dold, *Lectures on Algebraic Topology*, IV.8.12; T. tom Dieck,
*Transformation Groups*, II (8.8), p. 159).

* `TopComb.exists_simplexwise_map`: let `X` be a locally `(n - 1)`-connected metric space and
  `a : ι → X` a family of points with positive weights `e i`. There is a function `g` on
  barycentric coordinates `ι → ℝ` with values in `X` which is continuous on every simplex with at
  most `n + 1` vertices close to a given point of `X`, with small images: for `x ∈ X` and `ε > 0`
  there is `δ > 0` such that `g` maps every simplex with at most `n + 1` vertices `i`, all with
  `d(a i, x) < δ` and `e i < δ`, continuously into the ball of radius `ε` about `x`. The
  function is built by induction on the dimension of the simplices; on each new simplex an
  extension with nearly the smallest possible image is chosen.
* `TopComb.IsLocallyConnBelow.exists_retraction`: let `X` be a closed subset of a metric space `M`
  such that `dim (M ∖ X) ≤ n` and `X` is locally `(n - 1)`-connected. Then `X` is a retract of an
  open neighbourhood in `M`.
* `TopComb.IsLocallyConnBelow.isEuclideanNeighborhoodRetract`: a nonempty locally compact, locally
  `(n - 1)`-connected subset of `ℝⁿ` is a Euclidean neighborhood retract.
* `TopComb.isEuclideanNeighborhoodRetract_iff`: a nonempty space is a Euclidean neighborhood
  retract if and only if it is separable, metrizable, locally compact, of finite covering
  dimension and locally contractible.
-/

@[expose] public section

open Set Topology Metric ContinuousMap TopologicalSpace

namespace TopComb

/-! ### Maps on simplices with small images -/

section Simplexwise

variable {ι X : Type*} [PseudoMetricSpace X]

/-- The function `g` on barycentric coordinates is continuous with small images on small simplices
with at most `m` vertices. -/
private def IsSmallOn (a : ι → X) (e : ι → ℝ) (g : (ι → ℝ) → X) (m : ℕ) : Prop :=
  ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ τ : Finset ι, τ.card ≤ m → (∀ i ∈ τ, dist (a i) x < δ ∧ e i < δ) →
    ContinuousOn g (simplexFace τ) ∧ MapsTo g (simplexFace τ) (ball x ε)

private theorem exists_isSmallOn_one [Nonempty X] (a : ι → X) (e : ι → ℝ) :
    ∃ g, IsSmallOn a e g 1 := by
  classical
  let g : (ι → ℝ) → X := fun w ↦ if h : ∃ i, w i ≠ 0 then a h.choose else Classical.arbitrary X
  refine ⟨g, fun x ε hε ↦ ⟨ε, hε, fun τ hτ hs ↦ ?_⟩⟩
  have key : ∀ w ∈ simplexFace τ, ∃ i ∈ τ, τ = {i} ∧ g w = a i ∧ w = Pi.single i 1 := by
    intro w hw
    obtain ⟨i, hi⟩ := simplexFace_nonempty_of_mem hw
    have h1 : τ = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun j hj ↦ Finset.card_le_one.1 hτ j hj i hi⟩
    subst h1
    have hwi : w i = 1 := by simpa using hw.2.2
    have hw' : w = Pi.single i 1 := funext fun j ↦ by
      by_cases hj : j = i
      · rw [hj, hwi, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, hw.2.1 j (by simpa using hj)]
    have hex : ∃ j, w j ≠ 0 := ⟨i, by simp [hwi]⟩
    refine ⟨i, hi, rfl, ?_, hw'⟩
    have hc := hex.choose_spec
    have : hex.choose = i := by
      by_contra hne
      exact hc (hw.2.1 _ (by simpa using hne))
    simp only [g, hex, dite_true, this]
  constructor
  · refine Set.Subsingleton.continuousOn (fun w hw w' hw' ↦ ?_) g
    obtain ⟨i, -, h, -, h'⟩ := key w hw
    obtain ⟨j, -, hj, -, hj'⟩ := key w' hw'
    rw [h] at hj
    rw [h', hj', Finset.singleton_inj.1 hj]
  · intro w hw
    obtain ⟨i, hi, -, hg, -⟩ := key w hw
    rw [hg]
    exact (hs i hi).1

private theorem exists_isSmallOn_succ {a : ι → X} {e : ι → ℝ} (he : ∀ i, 0 < e i) {n k : ℕ}
    (hX : IsLocallyConnBelow n X) (hk : k < n) {g : (ι → ℝ) → X}
    (hg : IsSmallOn a e g (k + 1)) : ∃ g', IsSmallOn a e g' (k + 2) := by
  classical
  -- extensions over one simplex, and the size of the smallest one
  let P : Finset ι → ((ι → ℝ) → X) → ℝ → Prop := fun τ h r ↦
    ContinuousOn h (simplexFace τ) ∧ EqOn h g {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0} ∧
      ∀ i ∈ τ, ∀ w ∈ simplexFace τ, dist (h w) (a i) < r
  let S : Finset ι → Set ℝ := fun τ ↦ {r | 0 < r ∧ ∃ h, P τ h r}
  have hSb : ∀ τ, BddBelow (S τ) := fun τ ↦ ⟨0, fun r hr ↦ hr.1.le⟩
  have hch : ∀ τ : Finset ι, ∃ h : (ι → ℝ) → X, (S τ).Nonempty → ∀ i ∈ τ,
      ContinuousOn h (simplexFace τ) ∧ EqOn h g {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0} ∧
        ∀ w ∈ simplexFace τ, dist (h w) (a i) < sInf (S τ) + e i := by
    intro τ
    by_cases hne : (S τ).Nonempty ∧ τ.Nonempty
    · obtain ⟨m, hm, hmin⟩ := τ.exists_min_image e hne.2
      obtain ⟨r, ⟨-, h, hP⟩, hr⟩ := exists_lt_of_csInf_lt hne.1
        (lt_add_of_pos_right (sInf (S τ)) (he m))
      exact ⟨h, fun _ i hi ↦ ⟨hP.1, hP.2.1, fun w hw ↦ (hP.2.2 i hi w hw).trans
        (hr.trans_le (add_le_add_right (hmin i hi) _))⟩⟩
    · exact ⟨g, fun h i hi ↦ (hne ⟨h, i, hi⟩).elim⟩
  choose H hH using hch
  let g' : (ι → ℝ) → X := fun w ↦
    if h : ∃ τ : Finset ι, τ.card = k + 2 ∧ ∀ i, i ∈ τ ↔ w i ≠ 0 then H h.choose w else g w
  refine ⟨g', fun x ε hε ↦ ?_⟩
  obtain ⟨W, hWV, hW, hnull⟩ := hX x (ball x (ε / 8)) (ball_mem_nhds x (by positivity))
  obtain ⟨δ₁, hδ₁, hδW⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨δ₂, hδ₂, hsmall⟩ := hg x (min δ₁ ε) (lt_min hδ₁ hε)
  refine ⟨min δ₂ (ε / 8), lt_min hδ₂ (by positivity), fun τ hτ hs ↦ ?_⟩
  have hs₂ : ∀ i ∈ τ, dist (a i) x < δ₂ ∧ e i < δ₂ := fun i hi ↦
    ⟨(hs i hi).1.trans_le (min_le_left _ _), (hs i hi).2.trans_le (min_le_left _ _)⟩
  have hs₈ : ∀ i ∈ τ, dist (a i) x < ε / 8 ∧ e i < ε / 8 := fun i hi ↦
    ⟨(hs i hi).1.trans_le (min_le_right _ _), (hs i hi).2.trans_le (min_le_right _ _)⟩
  rcases Nat.lt_or_ge τ.card (k + 2) with hlt | hge
  · -- on simplices of smaller dimension nothing changes
    have heq : EqOn g' g (simplexFace τ) := fun w hw ↦ by
      refine dite_eq_right fun ⟨σ, hσ, hσw⟩ ↦ ?_
      have : σ ⊆ τ := fun i hi ↦ by
        by_contra hiτ
        exact (hσw i).1 hi (hw.2.1 i hiτ)
      have := Finset.card_le_card this
      omega
    obtain ⟨h1, h2⟩ := hsmall τ (by omega) hs₂
    exact ⟨h1.congr heq, fun w hw ↦ heq hw ▸ ball_subset_ball (min_le_right _ _) (h2 hw)⟩
  · have hcard : τ.card = k + 2 := le_antisymm hτ hge
    set B := {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0}
    have hBeq : B = ⋃ i ∈ τ, simplexFace (τ.erase i) := by
      ext w
      simp only [B, mem_ofPred_eq, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hw, i, hi, hwi⟩
        exact ⟨i, hi, mem_simplexFace_erase hw hwi⟩
      · rintro ⟨i, hi, hw⟩
        exact ⟨simplexFace_mono (Finset.erase_subset i τ) hw, i, hi,
          hw.2.1 i (Finset.notMem_erase i τ)⟩
    have herase : ∀ i ∈ τ, ContinuousOn g (simplexFace (τ.erase i)) ∧
        MapsTo g (simplexFace (τ.erase i)) (ball x (min δ₁ ε)) := fun i hi ↦
      hsmall _ (by rw [Finset.card_erase_of_mem hi]; omega)
        fun j hj ↦ hs₂ j (Finset.mem_of_mem_erase hj)
    have hBc : ContinuousOn g B := by
      have hU : ⋃ i ∈ τ, simplexFace (τ.erase i) = ⋃ i : τ, simplexFace (τ.erase i.1) := by
        ext w
        simp
      rw [hBeq, hU]
      exact (locallyFinite_of_finite _).continuousOn_iUnion (fun i ↦ isClosed_simplexFace _)
        fun i ↦ (herase i i.2).1
    have hBW : MapsTo g B W := by
      intro w hw
      rw [hBeq] at hw
      obtain ⟨i, hi, hw⟩ := mem_iUnion₂.1 hw
      exact hδW (ball_subset_ball (min_le_left _ _) ((herase i hi).2 hw))
    obtain ⟨h, hc, hV, hh⟩ := exists_extension_simplexFace hcard hWV (hnull k hk) hBc hBW
    have hmem : ε / 4 ∈ S τ := by
      refine ⟨by positivity, h, hc, hh, fun i hi w hw ↦ ?_⟩
      have h1 : dist (h w) x < ε / 8 := hV hw
      have h2 := (hs₈ i hi).1
      rw [dist_comm] at h2
      linarith [dist_triangle (h w) x (a i)]
    obtain ⟨i₀, hi₀⟩ : τ.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hHc, hHg, hHd⟩ := hH τ ⟨_, hmem⟩ i₀ hi₀
    have heq : EqOn g' (H τ) (simplexFace τ) := fun w hw ↦ by
      by_cases hfull : ∃ i ∈ τ, w i = 0
      · have hno : ¬∃ σ : Finset ι, σ.card = k + 2 ∧ ∀ i, i ∈ σ ↔ w i ≠ 0 := by
          rintro ⟨σ, hσ, hσw⟩
          obtain ⟨i, hi, hwi⟩ := hfull
          have : σ ⊆ τ.erase i := fun j hj ↦ Finset.mem_erase.2
            ⟨fun hji ↦ (hσw j).1 hj (hji ▸ hwi), by
              by_contra hjτ
              exact (hσw j).1 hj (hw.2.1 j hjτ)⟩
          have := Finset.card_le_card this
          rw [Finset.card_erase_of_mem hi] at this
          omega
        exact (dite_eq_right hno).trans (hHg ⟨hw, hfull⟩).symm
      · push Not at hfull
        have hex : ∃ σ : Finset ι, σ.card = k + 2 ∧ ∀ i, i ∈ σ ↔ w i ≠ 0 :=
          ⟨τ, hcard, fun i ↦ ⟨hfull i, fun hi ↦ by
            by_contra hiτ
            exact hi (hw.2.1 i hiτ)⟩⟩
        have : hex.choose = τ := Finset.ext fun i ↦ (hex.choose_spec.2 i).trans
          ⟨fun hi ↦ by
            by_contra hiτ
            exact hi (hw.2.1 i hiτ), hfull i⟩
        exact (dite_eq_left hex).trans (by rw [this])
    refine ⟨hHc.congr heq, fun w hw ↦ ?_⟩
    rw [heq hw, mem_ball]
    have h1 := hHd w hw
    have h2 : sInf (S τ) ≤ ε / 4 := csInf_le (hSb τ) hmem
    have h3 := hs₈ i₀ hi₀
    linarith [dist_triangle (H τ w) (a i₀) x]

/-- **Maps on simplices with small images.** Let `X` be locally `(n - 1)`-connected and let
`a : ι → X` be a family of points with positive weights `e i`. There is a function `g` from
barycentric coordinates to `X` such that for `x ∈ X` and `ε > 0` there is `δ > 0` for which `g` is
continuous on every simplex with at most `n + 1` vertices `i`, all with `d(a i, x) < δ` and
`e i < δ`, and maps it into the ball of radius `ε` about `x`. -/
theorem exists_simplexwise_map [Nonempty X] {n : ℕ} (hX : IsLocallyConnBelow n X) (a : ι → X)
    {e : ι → ℝ} (he : ∀ i, 0 < e i) :
    ∃ g : (ι → ℝ) → X, ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ τ : Finset ι, τ.card ≤ n + 1 →
      (∀ i ∈ τ, dist (a i) x < δ ∧ e i < δ) →
        ContinuousOn g (simplexFace τ) ∧ MapsTo g (simplexFace τ) (ball x ε) := by
  suffices h : ∀ k ≤ n, ∃ g, IsSmallOn a e g (k + 1) from h n le_rfl
  intro k
  induction k with
  | zero => exact fun _ ↦ exists_isSmallOn_one a e
  | succ k ih =>
    intro hk
    obtain ⟨g, hg⟩ := ih (by omega)
    exact exists_isSmallOn_succ he hX hk hg

end Simplexwise

/-! ### The retraction -/

/-- **Closed locally connected subsets are neighborhood retracts.** Let `X` be a closed nonempty
subset of a metric space `M`, locally `(n - 1)`-connected, with `dim (M ∖ X) ≤ n`. Then `X` is a
retract of an open neighbourhood of `X` in `M`. -/
theorem IsLocallyConnBelow.exists_retraction {M : Type*} [MetricSpace M] {X : Set M} {n : ℕ}
    (hX : IsLocallyConnBelow n X) (hcl : IsClosed X) (hne : X.Nonempty)
    (hdim : HasCoveringDimLE (Xᶜ : Set M) n) :
    ∃ (U : Set M) (r : M → X), IsOpen U ∧ X ⊆ U ∧ ContinuousOn r U ∧ ∀ x : X, r x = x := by
  classical
  have : Nonempty X := hne.to_subtype
  have hpos : ∀ u : (Xᶜ : Set M), 0 < infDist (u : M) X := fun u ↦
    (hcl.notMem_iff_infDist_pos hne).1 u.2
  -- a partition of unity of order at most `n + 1` on the complement
  let U : (Xᶜ : Set M) → Set (Xᶜ : Set M) := fun u ↦ {z | dist (z : M) u < infDist (u : M) X / 4}
  obtain ⟨ρ, hρ, hcard⟩ := exists_partitionOfUnity_card_finsupport_le hdim U
    (fun u ↦ isOpen_lt (by fun_prop) continuous_const)
    (eq_univ_of_forall fun u ↦ mem_iUnion.2 ⟨u, by simpa [U] using hpos u⟩)
  have ha : ∀ u : (Xᶜ : Set M), ∃ x : X, dist (u : M) x < 2 * infDist (u : M) X := fun u ↦ by
    obtain ⟨y, hy, h⟩ := (infDist_lt_iff hne).1
      (show infDist (u : M) X < 2 * infDist (u : M) X by linarith [hpos u])
    exact ⟨⟨y, hy⟩, h⟩
  choose a ha using ha
  obtain ⟨g, hg⟩ := exists_simplexwise_map hX a (e := fun u ↦ infDist (u : M) X) hpos
  let w : (Xᶜ : Set M) → (Xᶜ : Set M) → ℝ := fun z u ↦ ρ u z
  have hw : Continuous w := continuous_pi fun u ↦ (ρ u).continuous
  have hwmem : ∀ z, w z ∈ simplexFace (ρ.finsupport z) := fun z ↦
    ⟨fun u ↦ ρ.nonneg u z, fun u hu ↦ by
      by_contra h
      exact hu ((ρ.mem_finsupport z).2 h), ρ.sum_finsupport (mem_univ z)⟩
  let r : M → X := fun z ↦ if h : z ∈ X then ⟨z, h⟩ else g (w ⟨z, h⟩)
  have hrX : ∀ x : X, r x = x := fun x ↦ dite_eq_left x.2
  -- the vertices of the simplices used near `x` are near `x`
  have hnear : ∀ (x : X) (δ : ℝ) (z : (Xᶜ : Set M)), dist (z : M) x < δ / 5 →
      ∀ u ∈ ρ.finsupport z, dist (a u) x < δ ∧ infDist (u : M) X < δ := by
    intro x δ z hz u hu
    have hzu : dist (z : M) u < infDist (u : M) X / 4 :=
      hρ u (subset_closure ((ρ.mem_finsupport z).1 hu))
    have h1 : infDist (z : M) X ≤ dist (z : M) x := infDist_le_dist_of_mem x.2
    have h2 : infDist (u : M) X ≤ infDist (z : M) X + dist (u : M) z := infDist_le_infDist_add_dist
    rw [dist_comm (u : M)] at h2
    have h3 := ha u
    have h4 : dist (a u : M) x ≤ dist (a u : M) u + dist (u : M) z + dist (z : M) x :=
      dist_triangle4 _ _ _ _
    rw [dist_comm (a u : M) u, dist_comm (u : M) z] at h4
    change dist (a u : M) x < δ ∧ _
    constructor <;> linarith [hpos u]
  have hball : ∀ x : X, ∀ ε > 0, ∃ η > 0, ∀ z ∈ ball (x : M) η, dist (r z) x < ε := by
    intro x ε hε
    obtain ⟨δ, hδ, h⟩ := hg x ε hε
    refine ⟨min ε (δ / 5), lt_min hε (by positivity), fun z hz ↦ ?_⟩
    by_cases hzX : z ∈ X
    · rw [show r z = ⟨z, hzX⟩ from dite_eq_left hzX]
      exact hz.trans_le (min_le_left _ _)
    · rw [show r z = g (w ⟨z, hzX⟩) from dite_eq_right hzX]
      exact (h _ (hcard _) (hnear x δ ⟨z, hzX⟩ (hz.trans_le (min_le_right _ _)))).2 (hwmem _)
  have hcont : ∀ x : X, ∃ η > 0, ∀ z ∈ ball (x : M) η, ContinuousAt r z := by
    intro x
    obtain ⟨δ, hδ, h⟩ := hg x 1 one_pos
    refine ⟨δ / 5, by positivity, fun z hz ↦ ?_⟩
    by_cases hzX : z ∈ X
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨η, hη, h'⟩ := hball ⟨z, hzX⟩ ε hε
      exact ⟨η, hη, fun {y} hy ↦ by
        rw [show r z = ⟨z, hzX⟩ from dite_eq_left hzX]
        exact h' y hy⟩
    · -- near `z` finitely many simplices occur
      let z₀ : (Xᶜ : Set M) := ⟨z, hzX⟩
      let O : Set (Xᶜ : Set M) :=
        {y | dist (y : M) x < δ / 5} ∩ {y | ρ.finsupport y ⊆ ρ.fintsupport z₀}
      have hO : O ∈ 𝓝 z₀ := Filter.inter_mem
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hz)
        (ρ.eventually_finsupport_subset z₀)
      let F : Set (Finset (Xᶜ : Set M)) := ρ.finsupport '' O
      have hF : F.Finite := (ρ.fintsupport z₀).powerset.finite_toSet.subset (by
        rintro _ ⟨y, hy, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_powerset.2 hy.2))
      have : Finite F := hF
      have hcF : ContinuousOn (fun y ↦ g (w y)) (⋃ σ : F, w ⁻¹' simplexFace σ.1) := by
        refine (locallyFinite_of_finite _).continuousOn_iUnion
          (fun σ ↦ (isClosed_simplexFace _).preimage hw) ?_
        rintro ⟨_, y, hy, rfl⟩
        exact (h _ (hcard y) (hnear x δ y hy.1)).1.comp hw.continuousOn (mapsTo_preimage _ _)
      have hmem : (⋃ σ : F, w ⁻¹' simplexFace σ.1) ∈ 𝓝 z₀ := Filter.mem_of_superset hO
        fun y hy ↦ mem_iUnion.2 ⟨⟨_, y, hy, rfl⟩, hwmem y⟩
      have hat : ContinuousAt (fun y ↦ g (w y)) z₀ := hcF.continuousAt hmem
      have hXc : IsOpen (Xᶜ : Set M) := hcl.isOpen_compl
      rw [← (hXc.isOpenEmbedding_subtypeVal).continuousAt_iff (x := z₀)]
      refine hat.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      have h3 : r y = g (w y) := dite_eq_right y.2
      exact h3.symm
  choose η hη hc using hcont
  refine ⟨⋃ x : X, ball (x : M) (η x), r, isOpen_iUnion fun _ ↦ isOpen_ball,
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hη _)⟩, fun z hz ↦ ?_, hrX⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 hz
  exact (hc x z hx).continuousWithinAt

/-! ### Subsets of Euclidean spaces -/

/-- The image of a locally compact space under an embedding into a Hausdorff space is locally
closed. -/
theorem isLocallyClosed_range_of_locallyCompactSpace {P W : Type*} [TopologicalSpace P]
    [TopologicalSpace W] [T2Space W] [LocallyCompactSpace P] {i : P → W} (hi : IsEmbedding i) :
    IsLocallyClosed (range i) := by
  refine isLocallyClosed_iff_isLocallyClosedAt.2 ?_
  rintro _ ⟨x, rfl⟩
  rw [isLocallyClosedAt_iff_closure_eventuallySubset]
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds x
  rw [hi.isInducing.nhds_eq_comap, Filter.mem_comap] at hK
  obtain ⟨t, ht, htK⟩ := hK
  filter_upwards [interior_mem_nhds.2 ht] with z hz hzc
  have hclosed : IsClosed (i '' K) := (hKc.image hi.continuous).isClosed
  have hsub : interior t ∩ range i ⊆ i '' K := by
    rintro _ ⟨hy, x', rfl⟩
    exact ⟨x', htK (show i x' ∈ t from interior_subset hy), rfl⟩
  have : z ∈ closure (interior t ∩ range i) :=
    isOpen_interior.inter_closure ⟨hz, hzc⟩
  obtain ⟨x', -, rfl⟩ := hclosed.closure_subset_iff.2 hsub (closure_mono subset_rfl this)
  exact ⟨x', rfl⟩

/-- **Borsuk's theorem** (Dold, *Lectures on Algebraic Topology*, IV.8.12; tom Dieck,
*Transformation Groups*, II (8.8), p. 159). A nonempty, locally compact and locally
`(n - 1)`-connected space that embeds in `ℝⁿ` is a Euclidean neighborhood retract. -/
theorem IsLocallyConnBelow.isEuclideanNeighborhoodRetract {P : Type*} [TopologicalSpace P]
    [LocallyCompactSpace P] [Nonempty P] {n : ℕ} (hP : IsLocallyConnBelow n P)
    {e : P → EuclideanSpace ℝ (Fin n)} (he : IsEmbedding e) :
    IsEuclideanNeighborhoodRetract P := by
  classical
  -- `e(P)` is closed in an open set `O`
  have hlc := isLocallyClosed_range_of_locallyCompactSpace he
  obtain ⟨O, Z, hO, hZ, hOZ⟩ := hlc
  have hsub : range e ⊆ O := hOZ ▸ inter_subset_left
  let X : Set O := Subtype.val ⁻¹' range e
  have hXcl : IsClosed X := by
    have : X = Subtype.val ⁻¹' Z := by
      ext y
      simp only [X, mem_preimage, hOZ, mem_inter_iff, y.2, true_and]
    rw [this]
    exact hZ.preimage continuous_subtype_val
  -- `P` is homeomorphic to `X`
  let j : P → O := fun p ↦ ⟨e p, hsub (mem_range_self p)⟩
  have hj : IsEmbedding j := he.codRestrict O _
  have hjr : range j = X := by
    ext y
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩⟩
  let h : P ≃ₜ X := hj.toHomeomorph.trans (Homeomorph.setCongr hjr)
  have hhj : ∀ p, (h p : O) = j p := fun p ↦ rfl
  have hXc : IsLocallyConnBelow n X := by
    intro x V hV
    obtain ⟨W, hWV, hW, hnull⟩ := hP (h.symm x) (h ⁻¹' V)
      (h.continuous.continuousAt.preimage_mem_nhds (by rwa [h.apply_symm_apply]))
    have hsub' : h.symm ⁻¹' W ⊆ V := fun y hy ↦ by simpa using hWV hy
    refine ⟨h.symm ⁻¹' W, hsub', h.symm.continuous.continuousAt.preimage_mem_nhds hW,
      fun k hk f ↦ ?_⟩
    have h1 := hnull k hk ⟨fun s ↦ ⟨h.symm (f s), (f s).2⟩, by fun_prop⟩
    let φ : C((h ⁻¹' V : Set P), V) := ⟨fun p ↦ ⟨h p, p.2⟩, by fun_prop⟩
    have h2 := h1.comp_right φ
    convert h2 using 1
    ext s
    simp [φ]
  have hdim : HasCoveringDimLE (Xᶜ : Set O) n :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).hasCoveringDimLE
      (hasCoveringDimLE_euclideanSpace n)
  have hXne : X.Nonempty := ⟨j (Classical.arbitrary P), mem_range_self _⟩
  obtain ⟨U, r, hU, hXU, hr, hrX⟩ := hXc.exists_retraction hXcl hXne hdim
  let r' : EuclideanSpace ℝ (Fin n) → P := fun v ↦
    if hv : v ∈ O then h.symm (r ⟨v, hv⟩) else Classical.arbitrary P
  refine ⟨n, e, Subtype.val '' U, r', he, hO.isOpenMap_subtype_val U hU, ?_, ?_, fun p ↦ ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨j p, hXU (mem_range_self p), rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hO.isOpenEmbedding_subtypeVal.continuousAt_iff]
    refine (h.symm.continuous.continuousAt.comp (hr.continuousAt (hU.mem_nhds hy))).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have h3 : r' y = h.symm (r y) := dite_eq_left y.2
    exact h3.symm
  · have h1 : r' (e p) = h.symm (r (j p)) := dite_eq_left (hsub (mem_range_self p))
    rw [h1, ← hhj, hrX, h.symm_apply_apply]

/-- A Euclidean neighborhood retract is locally contractible (Dold, *Lectures on Algebraic
Topology*, p. 81; tom Dieck, *Transformation Groups*, p. 159). -/
theorem IsEuclideanNeighborhoodRetract.locallyContractibleSpace {P : Type*} [TopologicalSpace P]
    (hP : IsEuclideanNeighborhoodRetract P) : LocallyContractibleSpace P := by
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ := hP
  intro p V hV
  have hcont : ContinuousAt r (e p) := hr.continuousAt (hU.mem_nhds (heU (mem_range_self p)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (hU.mem_nhds (heU (mem_range_self p))) (hcont.preimage_mem_nhds (by rwa [hre])))
  have hWV : e ⁻¹' ball (e p) ε ⊆ V := fun q hq ↦ by simpa [hre] using (hball hq).2
  refine ⟨_, hWV, he.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε),
    ⟨p, mem_of_mem_nhds hV⟩, ⟨?_⟩⟩
  -- the segment to `e p`, followed by the retraction
  have hseg : ∀ (t : unitInterval) (q : e ⁻¹' ball (e p) ε),
      (1 - (t : ℝ)) • e q + (t : ℝ) • e p ∈ ball (e p) ε := fun t q ↦
    (convex_ball (e p) ε) q.2 (mem_ball_self hε) (by linarith [t.2.2]) t.2.1 (by ring)
  refine
    { toFun := fun x ↦ ⟨r ((1 - (x.1 : ℝ)) • e x.2 + (x.1 : ℝ) • e p), (hball (hseg x.1 x.2)).2⟩
      continuous_toFun := ?_
      map_zero_left := fun q ↦ ?_
      map_one_left := fun q ↦ ?_ }
  · refine Continuous.subtype_mk ?_ _
    refine hr.comp_continuous (((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst)).smul (he.continuous.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
      fun x ↦ (hball (hseg x.1 x.2)).1
  · ext
    simp [hre]
  · ext
    simp [hre]

/-- A Euclidean neighborhood retract is locally compact. -/
theorem IsEuclideanNeighborhoodRetract.locallyCompactSpace {P : Type*} [TopologicalSpace P]
    (hP : IsEuclideanNeighborhoodRetract P) : LocallyCompactSpace P := by
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ := hP
  refine he.isInducing.locallyCompactSpace ⟨U, closure (range e), hU, isClosed_closure, ?_⟩
  refine Subset.antisymm (fun v hv ↦ ⟨heU hv, subset_closure hv⟩) ?_
  rintro v ⟨hvU, hvc⟩
  by_contra hve
  let ψ := fun w ↦ e (r w) - w
  have hψ : ContinuousAt ψ v :=
    (he.continuous.continuousAt.comp (hr.continuousAt (hU.mem_nhds hvU))).sub continuousAt_id
  have hne : ψ v ≠ 0 := sub_ne_zero.2 fun h ↦ hve ⟨r v, h⟩
  obtain ⟨_, hw, x, rfl⟩ := mem_closure_iff_nhds.1 hvc _ (hψ.eventually_ne hne)
  exact (show ψ (e x) ≠ 0 from hw) (by simp [ψ, hre])

/-- **Characterization of Euclidean neighborhood retracts** (tom Dieck, *Transformation Groups*,
p. 159, after II (8.8)): a nonempty separable metrizable space of finite covering dimension is a
Euclidean neighborhood retract if it is locally compact and locally contractible. -/
theorem isEuclideanNeighborhoodRetract_of_locallyContractibleSpace {P : Type*} [TopologicalSpace P]
    [MetrizableSpace P] [SeparableSpace P] [LocallyCompactSpace P] [Nonempty P] {n : ℕ}
    (hdim : HasCoveringDimLE P n) (hP : LocallyContractibleSpace P) :
    IsEuclideanNeighborhoodRetract P := by
  obtain ⟨e, he⟩ := hdim.exists_isEmbedding_euclideanSpace
  exact (IsLocallyConnBelow.of_locallyContractibleSpace hP _).isEuclideanNeighborhoodRetract he

/-- **Characterization of Euclidean neighborhood retracts** (tom Dieck, *Transformation Groups*,
p. 159): a space is a Euclidean neighborhood retract if and only if it is nonempty, separable and
metrizable, locally compact, of finite covering dimension and locally contractible. -/
theorem isEuclideanNeighborhoodRetract_iff {P : Type*} [TopologicalSpace P] :
    IsEuclideanNeighborhoodRetract P ↔ Nonempty P ∧ MetrizableSpace P ∧ SeparableSpace P ∧
      LocallyCompactSpace P ∧ (∃ n, HasCoveringDimLE P n) ∧ LocallyContractibleSpace P := by
  constructor
  · intro hP
    refine ⟨hP.nonempty, ?_, ?_, hP.locallyCompactSpace, ?_, hP.locallyContractibleSpace⟩
    all_goals obtain ⟨N, e, U, r, he, -⟩ := hP
    · exact he.metrizableSpace
    · have : SecondCountableTopology P := he.secondCountableTopology
      infer_instance
    · exact ⟨N, he.hasCoveringDimLE (hasCoveringDimLE_euclideanSpace N)⟩
  · rintro ⟨_, _, _, _, ⟨n, hn⟩, h⟩
    exact isEuclideanNeighborhoodRetract_of_locallyContractibleSpace hn h

end TopComb
