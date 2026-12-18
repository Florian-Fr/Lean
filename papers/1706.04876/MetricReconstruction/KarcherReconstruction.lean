module

public import MetricReconstruction.Frechet
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-!
# Karcher mean retractions on proper metric spaces

In a thickening whose faces have uniformly bounded diameter, nearby laws have support in a
common bounded ball. The Karcher functions are continuous on such families, even if the
ambient space is unbounded. With a uniform bound on the distance of a mean to the support,
properness then gives continuity of the unique mean by a local closed-graph argument.

If adjoining the mean preserves each face, the Dirac embedding is a homotopy inverse to
the mean map. For Vietoris–Rips faces this amounts to a distance bound; for Čech faces an
intersection witness can also witness the enlarged face if it is within range of the mean.
-/

noncomputable section

open TopComb MeasureTheory
open scoped ContinuousMap Classical NNReal

namespace MetricReconstruction

variable {X : Type*} [MetricSpace X]

/-- In a geodesic metric space a closed ball of positive radius is the closure of the
corresponding open ball. -/
theorem closure_ball_eq_closedBall_of_isGeodesicSpace [TauCeti.IsGeodesicSpace X]
    (c : X) {r : ℝ} (hr : 0 < r) :
    closure (Metric.ball c r) = Metric.closedBall c r := by
  apply subset_antisymm Metric.closure_ball_subset_closedBall
  intro x hx
  have hxle := Metric.mem_closedBall.mp hx
  by_cases hxr : dist x c < r
  · exact subset_closure (Metric.mem_ball.mpr hxr)
  have hdist : dist x c = r := le_antisymm hxle (not_lt.mp hxr)
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x c
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min (1 / 2 : ℝ) (ε / (2 * r))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
  have hsmall := (le_div_iff₀ (show 0 < 2 * r by positivity)).mp
    (show t ≤ ε / (2 * r) from min_le_right _ _)
  refine ⟨γ t, Metric.mem_ball.mpr ?_, ?_⟩
  · rw [hγ.dist_apply_target ht, hdist]
    nlinarith [mul_pos ht0 hr]
  · rw [hγ.dist_source_apply ht, hdist]
    linarith [show t * (2 * r) = 2 * (t * r) by ring]

private theorem continuous_karcherFun_fixed_of_bounded_support
    {A : Type*} [TopologicalSpace A] {p : A → FiniteProbability X} (hp : Continuous p)
    {c : X} {R : ℝ} (hs : ∀ a x, x ∈ (p a).weights.support → dist x c ≤ R) (y : X) :
    Continuous fun a => karcherFun (p a) y := by
  let C : ℝ := (dist y c + R) ^ 2
  let f : X → ℝ := fun x => min (dist y x ^ 2) C
  have hf : Continuous f := ((continuous_const.dist continuous_id).pow 2).min continuous_const
  have hb (x : X) : |f x| ≤ C := by
    rw [abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_right _ _
  have heq (a : A) : karcherFun (p a) y = (p a).linearExt f := by
    simp only [karcherFun, FiniteProbability.linearExt, Finsupp.sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hd : dist y x ≤ dist y c + R := by
      calc
        dist y x ≤ dist y c + dist c x := dist_triangle _ _ _
        _ ≤ dist y c + R := add_le_add le_rfl (by simpa [dist_comm] using hs a x hx)
    change (p a).weights x * dist y x ^ 2 = (p a).weights x * min (dist y x ^ 2) C
    rw [min_eq_left (pow_le_pow_left₀ dist_nonneg hd 2)]
  simp only [heq]
  exact (FiniteProbability.continuous_linearExt hf ⟨C, hb⟩).comp hp

private theorem continuous_karcherFun_of_bounded_support
    {A : Type*} [TopologicalSpace A] {p : A → FiniteProbability X} (hp : Continuous p)
    {c : X} {R S : ℝ} (hRS : 0 ≤ S + R)
    (hs : ∀ a x, x ∈ (p a).weights.support → dist x c ≤ R) :
    Continuous fun u : A × Metric.closedBall c S => karcherFun (p u.1) u.2 := by
  have hdist (a : A) (y : Metric.closedBall c S) (x : X) (hx : x ∈ (p a).weights.support) :
      dist (y : X) x ≤ S + R :=
    (dist_triangle _ c _).trans (add_le_add y.property (by simpa [dist_comm] using hs a x hx))
  let C : ℝ≥0 := ⟨2 * (S + R), by positivity⟩
  have hsq (a : A) (y z : Metric.closedBall c S) (x : X) (hx : x ∈ (p a).weights.support) :
      dist (y : X) x ^ 2 - dist (z : X) x ^ 2 ≤ C * dist y z := by
    have h := (abs_le.mp (abs_dist_sub_le (y : X) (z : X) x)).2
    have hsum : dist (y : X) x + dist (z : X) x ≤ 2 * (S + R) := by
      linarith only [hdist a y x hx, hdist a z x hx]
    have hmul := (mul_le_mul_of_nonneg_right h (add_nonneg dist_nonneg dist_nonneg)).trans
      (mul_le_mul_of_nonneg_left hsum (dist_nonneg (x := (y : X)) (y := (z : X))))
    change dist (y : X) x ^ 2 - dist (z : X) x ^ 2 ≤
      2 * (S + R) * dist (y : X) (z : X)
    nlinarith only [hmul]
  have hle (a : A) (y z : Metric.closedBall c S) :
      karcherFun (p a) y - karcherFun (p a) z ≤ C * dist y z := by
    simp only [karcherFun, ← FiniteProbability.linearExt_sub]
    rw [← FiniteProbability.linearExt_const (C * dist y z) (p a)]
    exact FiniteProbability.linearExt_mono _ (hsq a y z)
  refine continuous_prod_of_continuous_lipschitzWith' _ C
    (fun a => LipschitzWith.of_dist_le_mul fun y z => ?_)
    (fun y => continuous_karcherFun_fixed_of_bounded_support hp hs y)
  rw [Real.dist_eq, abs_le]
  have h := hle a z y
  rw [dist_comm z y] at h
  exact ⟨by linarith, hle a y z⟩

private theorem dist_supportPoint_le_of_diameter
    (μ : FiniteProbability X) {x : X} {D : ℝ}
    (hD : ∀ y ∈ μ.weights.support, dist x y ≤ D) (c : X) :
    dist x c ≤ D + dist μ (FiniteProbability.dirac c) := by
  rw [FiniteProbability.dist_dirac_right, ← FiniteProbability.linearExt_const (dist x c) μ,
    ← FiniteProbability.linearExt_const D μ, ← FiniteProbability.linearExt_add]
  refine FiniteProbability.linearExt_mono _ fun y hy => ?_
  exact (dist_triangle x y c).trans (add_le_add (hD y hy) le_rfl)

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
variable (K : PreAbstractSimplicialComplex X)

/-- On a proper space a unique Karcher mean is continuous on a thickening if the diameters
of the supports and the distances of their points to their means have uniform bounds. -/
theorem continuous_karcherMean_of_proper {g : ComplexThickening K → X} {D : ℝ}
    (hD : ∀ s ∈ K, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (hg : ∀ μ y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y ↔ y = g μ)
    (hmean : ∀ μ x, x ∈ μ.1.weights.support → dist (g μ) x ≤ D) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro μ
  obtain ⟨c, hc⟩ := μ.1.support_nonempty
  let A := Metric.closedBall μ 1
  have hμA : μ ∈ A := Metric.mem_closedBall_self zero_le_one
  apply (continuousWithinAt_iff_continuousAt (Metric.closedBall_mem_nhds μ zero_lt_one)).mp
  apply (continuousWithinAt_iff_continuousAt_domRestrict g hμA).mpr
  let p : A → FiniteProbability X := fun ν => ν.1.1
  have hp : Continuous p := continuous_subtype_val.comp continuous_subtype_val
  let R := D + (1 + dist μ.1 (FiniteProbability.dirac c))
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD _ μ.2 c hc c hc)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hs (ν : A) (x : X) (hx : x ∈ (p ν).weights.support) : dist x c ≤ R := by
    have hν : dist (p ν) μ.1 ≤ 1 := ν.property
    have ht := dist_triangle (p ν) μ.1 (FiniteProbability.dirac c)
    exact (dist_supportPoint_le_of_diameter (p ν) (hD _ ν.1.2 x hx) c).trans
      (add_le_add le_rfl (ht.trans (add_le_add hν le_rfl)))
  let B := Metric.closedBall c (D + R)
  let q : A → B := fun ν => ⟨g ν.1, by
    obtain ⟨x, hx⟩ := ν.1.1.support_nonempty
    exact (dist_triangle _ x _).trans (add_le_add (hmean ν.1 x hx) (hs ν x hx))⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hq : Continuous q := by
    apply continuous_of_isClosed_graph
    have hgraph : q.graph = {u : A × B | ∀ z, karcherFun (p u.1) u.2 ≤ karcherFun (p u.1) z} := by
      ext u
      change q u.1 = u.2 ↔ ∀ z, karcherFun (p u.1) u.2 ≤ karcherFun (p u.1) z
      rw [← isFrechetBarycenter_two_iff, hg]
      exact ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩
    rw [hgraph]
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun z => isClosed_le
      (continuous_karcherFun_of_bounded_support hp (show 0 ≤ D + R + R by positivity) hs)
      ((continuous_karcherFun_fixed_of_bounded_support hp hs z).comp continuous_fst)
  exact (continuous_subtype_val.comp hq).continuousAt

/-- If adjoining the unique Karcher mean preserves faces, the mean map and the Dirac embedding
give a homotopy equivalence. The ambient space is proper and the faces have bounded diameter. -/
theorem exists_karcher_homotopyEquiv_of_face (hsing : ∀ x : X, {x} ∈ K) {D : ℝ}
    (hD : ∀ s ∈ K, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (hK : ∀ μ : ComplexThickening K, ∃! y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y)
    (hface : ∀ μ : ComplexThickening K, ∀ y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y →
      μ.1.weights.support ∪ {y} ∈ K) :
    ∃ e : ComplexThickening K ≃ₕ X,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap hsing x := by
  choose g hg hu using hK
  have hstar (μ : ComplexThickening K) : μ.1.weights.support ∪ {g μ} ∈ K :=
    hface μ (g μ) (hg μ)
  have hc : Continuous g := by
    apply continuous_karcherMean_of_proper K hD
    · intro μ y
      refine ⟨hu μ y, ?_⟩
      rintro rfl
      exact hg μ
    · intro μ x hx
      exact hD _ (hstar μ) (g μ) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        x (Finset.mem_union_left _ hx)
  have hgi (x : X) : g (ComplexThickening.diracMap hsing x) = x :=
    (hu (ComplexThickening.diracMap hsing x) x (isFrechetBarycenter_two_dirac x)).symm
  let e := retractionHomotopyEquiv K hsing ⟨g, hc⟩ hgi hstar
  refine ⟨e, ?_, ?_⟩
  · intro μ
    change TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (g μ)
    exact hg μ
  · intro x
    change ComplexThickening.diracMap hsing x = ComplexThickening.diracMap hsing x
    rfl

/-- The Vietoris–Rips mean retraction for the strict distance convention on proper spaces. -/
theorem karcherHomotopyEquiv_vietorisRipsLt {r : ℝ} (hr : 0 < r)
    (hK : ∀ μ : ComplexThickening (vietorisRipsLt X r),
      ∃! y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y)
    (hmean : ∀ μ : ComplexThickening (vietorisRipsLt X r), ∀ y,
      TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y → ∀ x ∈ μ.1.weights.support, dist x y < r) :
    ∃ e : ComplexThickening (vietorisRipsLt X r) ≃ₕ X,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hr) x := by
  refine exists_karcher_homotopyEquiv_of_face _ (singleton_mem_vietorisRipsLt hr)
    (D := r) (fun _ hs x hx y hy => ((mem_vietorisRipsLt.mp hs).2 x hx y hy).le) hK ?_
  intro μ y hy
  exact ⟨μ.1.support_nonempty.mono Finset.subset_union_left,
    forall_mem_union_singleton (R := fun a b => dist a b < r) (fun a b h => by rwa [dist_comm])
      (by rwa [dist_self]) μ.2.2 (hmean μ y hy)⟩

/-- The Vietoris–Rips mean retraction for the weak distance convention on proper spaces. -/
theorem karcherHomotopyEquiv_vietorisRipsLe {r : ℝ} (hr : 0 ≤ r)
    (hK : ∀ μ : ComplexThickening (vietorisRipsLe X r),
      ∃! y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y)
    (hmean : ∀ μ : ComplexThickening (vietorisRipsLe X r), ∀ y,
      TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y → ∀ x ∈ μ.1.weights.support, dist x y ≤ r) :
    ∃ e : ComplexThickening (vietorisRipsLe X r) ≃ₕ X,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr) x := by
  refine exists_karcher_homotopyEquiv_of_face _ (singleton_mem_vietorisRipsLe hr)
    (D := r) (fun _ hs => (mem_vietorisRipsLe.mp hs).2) hK ?_
  intro μ y hy
  exact ⟨μ.1.support_nonempty.mono Finset.subset_union_left,
    forall_mem_union_singleton (R := fun a b => dist a b ≤ r) (fun a b h => by rwa [dist_comm])
      (by rwa [dist_self]) μ.2.2 (hmean μ y hy)⟩

/-- The Čech mean retraction for open balls, when every intersection witness remains a witness
after adjoining the mean. -/
theorem karcherHomotopyEquiv_cechLt {r : ℝ} (hr : 0 < r)
    (hK : ∀ μ : ComplexThickening (cechLt X r),
      ∃! y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y)
    (hmean : ∀ μ : ComplexThickening (cechLt X r), ∀ y,
      TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y →
      ∀ z, (∀ x ∈ μ.1.weights.support, z ∈ Metric.ball x r) → z ∈ Metric.ball y r) :
    ∃ e : ComplexThickening (cechLt X r) ≃ₕ X,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLt hr) x := by
  refine exists_karcher_homotopyEquiv_of_face _ (singleton_mem_cechLt hr)
    (D := 2 * r) (fun _ hs => dist_le_of_mem_cechLt hs) hK ?_
  intro μ y hy
  obtain ⟨z, hz⟩ := (mem_cechLt.mp μ.2).2
  refine ⟨μ.1.support_nonempty.mono Finset.subset_union_left, z, fun x hx => ?_⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hz x hx
  · rw [Finset.mem_singleton.mp hx]
    exact hmean μ y hy z hz

/-- The Čech mean retraction for closures of open balls, when every intersection witness
remains a witness after adjoining the mean. -/
theorem karcherHomotopyEquiv_cechLe {r : ℝ} (hr : 0 < r)
    (hK : ∀ μ : ComplexThickening (cechLe X r),
      ∃! y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y)
    (hmean : ∀ μ : ComplexThickening (cechLe X r), ∀ y,
      TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y →
      ∀ z, (∀ x ∈ μ.1.weights.support, z ∈ closure (Metric.ball x r)) →
        z ∈ closure (Metric.ball y r)) :
    ∃ e : ComplexThickening (cechLe X r) ≃ₕ X,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLe hr) x := by
  refine exists_karcher_homotopyEquiv_of_face _ (singleton_mem_cechLe hr)
    (D := 2 * r) (fun _ hs => dist_le_of_mem_cechLe hs) hK ?_
  intro μ y hy
  obtain ⟨z, hz⟩ := (mem_cechLe.mp μ.2).2
  refine ⟨μ.1.support_nonempty.mono Finset.subset_union_left, z, fun x hx => ?_⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hz x hx
  · rw [Finset.mem_singleton.mp hx]
    exact hmean μ y hy z hz

end MetricReconstruction
