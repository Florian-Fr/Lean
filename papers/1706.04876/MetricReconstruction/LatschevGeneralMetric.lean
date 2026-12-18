module

public import MetricReconstruction.LatschevGeneral
public import MetricReconstruction.FinitePartitionIntegration
public import MetricReconstruction.Reweight

import Mathlib.Topology.EMetricSpace.Paracompact
import MetricReconstruction.KarcherHemisphereRips
import MetricReconstruction.LatschevHemisphere
import TopComb.MetricThickening.Isometry

@[expose] public section

/-!
# Metric Rips thickenings of arbitrary approximating spaces

A finite partition of unity sends laws on the approximating space continuously
to laws on the manifold. A Karcher mean of the resulting law is close to at
least one atom because the squared distance energy is bounded by a small
circumradius. Reweighting the original law retains atoms near this mean and
gives a homotopy through Rips laws.
-/

noncomputable section

open Bundle GromovHausdorff Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open TauCeti.SetLike TopComb.Nerve
open scoped ContDiff ContinuousMap ENNReal Manifold

namespace MetricReconstruction

universe u

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The infimum of the distance to the selected image plus the source distance.
It gives a continuous distance test even for a discontinuous correspondence selection. -/
private def distanceEnvelope (f : Y → X) (p : X) (y : Y) : ℝ :=
  ⨅ z : Y, dist p (f z) + dist y z

private theorem distanceEnvelope_le (f : Y → X) (p : X) (y z : Y) :
    distanceEnvelope f p y ≤ dist p (f z) + dist y z :=
  ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩ z

private theorem distanceEnvelope_nonneg (f : Y → X) (p : X) (y : Y) :
    0 ≤ distanceEnvelope f p y := by
  have : Nonempty Y := ⟨y⟩
  exact le_ciInf fun _ => by positivity

private theorem dist_le_distanceEnvelope_add {ε : ℝ} {f : Y → X}
    (hf : ∀ y z, dist (f y) (f z) ≤ dist y z + ε) (p : X) (y : Y) :
    dist p (f y) ≤ distanceEnvelope f p y + ε := by
  have : Nonempty Y := ⟨y⟩
  apply sub_le_iff_le_add.mp
  refine le_ciInf fun z => ?_
  linarith [dist_triangle p (f z) (f y), hf y z, dist_comm (f y) (f z)]

private theorem lipschitzWith_distanceEnvelope_left (f : Y → X) (y : Y) :
    LipschitzWith 1 (fun p => distanceEnvelope f p y) := by
  have : Nonempty Y := ⟨y⟩
  have h (p q : X) : distanceEnvelope f p y - distanceEnvelope f q y ≤ dist p q := by
    apply (sub_le_comm.mp (le_ciInf fun z => ?_))
    linarith [distanceEnvelope_le f p y z, dist_triangle p q (f z)]
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
  exact ⟨h p q, (dist_comm q p) ▸ h q p⟩

private theorem lipschitzWith_distanceEnvelope_right (f : Y → X) (p : X) :
    LipschitzWith 1 (distanceEnvelope f p) := by
  have h (y w : Y) : distanceEnvelope f p y - distanceEnvelope f p w ≤ dist y w := by
    have : Nonempty Y := ⟨w⟩
    apply (sub_le_comm.mp (le_ciInf fun z => ?_))
    linarith [distanceEnvelope_le f p y z, dist_triangle y w z]
  apply LipschitzWith.of_dist_le_mul
  intro y w
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
  exact ⟨h y w, (dist_comm w y) ▸ h w y⟩

private def trimWeight (f : Y → X) (s : ℝ) (p : X) (y : Y) : ℝ :=
  max 0 (s - distanceEnvelope f p y)

private theorem lipschitzWith_trimWeight_left (f : Y → X) (s : ℝ) (y : Y) :
    LipschitzWith 1 (fun p => trimWeight f s p y) := by
  simpa [trimWeight] using (LipschitzWith.const (α := X) (0 : ℝ)).max
    ((LipschitzWith.const s).sub (lipschitzWith_distanceEnvelope_left f y))

private theorem lipschitzWith_trimWeight_right (f : Y → X) (s : ℝ) (p : X) :
    LipschitzWith 1 (trimWeight f s p) := by
  change LipschitzWith 1 (fun y => max 0 (s - distanceEnvelope f p y))
  simpa using (LipschitzWith.const (α := Y) (0 : ℝ)).max
    ((LipschitzWith.const s).sub (lipschitzWith_distanceEnvelope_right f p))

/-- A minimizing law's center has a support point within the radius of any ball
containing that support. -/
private theorem exists_support_dist_le_of_karcherMinimizer {μ : FiniteProbability X}
    {p c : X} {R : ℝ}
    (hp : ∀ q, karcherFun μ p ≤ karcherFun μ q)
    (hc : ∀ b ∈ μ.weights.support, b ∈ closedBall c R) :
    ∃ b ∈ μ.weights.support, dist p b ≤ R := by
  classical
  by_contra! h
  exact (karcherFun_lt_of_forall_support_dist_lt (μ := μ) fun b hb =>
    ((dist_comm c b).trans_le (mem_closedBall.mp (hc b hb))).trans_lt (h b hb)).not_ge (hp c)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

private theorem ripsThickening_reconstruction_of_complex [DecidableEq Y] {κ r ε δ s : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal (r + 8 * ε) ≤ convexityRadius M)
    (hsmall : √κ * (r + 8 * ε) ≤ π / 2)
    (hε : 0 < ε) (hεδ : 4 * ε < δ) (hs : 0 ≤ s) (hmargin : s + 3 * ε ≤ r)
    (henclose : ∀ {A : Set M}, A.Finite → A.Nonempty → diam A ≤ r + 7 * ε →
      ∃ c, A ⊆ closedBall c (s - 3 * ε))
    (hhom : ∀ a : C(M, M), (∀ x, dist x (a x) < δ) → (ContinuousMap.id M).Homotopic a)
    {S : Set (M × Y)} (hS : IsCorrespondence S) (hdS : edistortion S < ENNReal.ofReal ε)
    {K : PreAbstractSimplicialComplex Y} (hlow : vietorisRipsLe Y (3 * ε) ≤ K)
    (hupp : K ≤ vietorisRipsLe Y r)
    (hunion : ∀ {A B : Finset Y}, A ∈ K → B ∈ K →
      (∀ a ∈ A, ∀ b ∈ B, dist a b < r) → A ∪ B ∈ K) :
    ∃ e : ComplexThickening K ≃ₕ M,
      ∀ x y, y ∈ (e.invFun x).1.weights.support → ∃ z, (z, y) ∈ S ∧ dist z x < ε := by
  classical
  have hb {x x' : M} {y y' : Y} (h₁ : (x, y) ∈ S) (h₂ : (x', y') ∈ S) :
      |dist x x' - dist y y'| < ε := by
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
    rw [← Real.dist_eq, ← edist_dist]
    exact (edist_dist_le_edistortion h₁ h₂).trans_lt hdS
  choose f hf using hS.exists_left
  choose g hg using hS.exists_right
  have hf' (y z : Y) : dist (f y) (f z) ≤ dist y z + ε := by
    linarith [(abs_lt.mp (hb (hf y) (hf z))).2]
  obtain ⟨A, hA⟩ := isCompact_univ.elim_finite_subcover (fun x : M => ball x ε)
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hε⟩)
  let V := {x : M // x ∈ A}
  obtain ⟨ρ, hρsub⟩ := PartitionOfUnity.exists_isSubordinate
    (s := (univ : Set Y)) isClosed_univ (fun a : V => ball (g a) (2 * ε))
    (fun _ => isOpen_ball) (by
      intro y _
      obtain ⟨a, ha⟩ := mem_iUnion.mp (hA (mem_univ (f y)))
      obtain ⟨haA, hy⟩ := mem_iUnion.mp ha
      refine mem_iUnion.mpr ⟨⟨a, haA⟩, mem_ball.mpr ?_⟩
      linarith [mem_ball.mp hy, (abs_lt.mp (hb (hf y) (hg a))).1])
  have hρdist {a : V} {y : Y} (ha : ρ a y ≠ 0) : dist (a : M) (f y) < 3 * ε := by
    have hd := mem_ball.mp (mem_of_isSubordinate ρ hρsub ha)
    linarith [(abs_lt.mp (hb (hf y) (hg (a : M)))).2, dist_comm (f y) (a : M)]
  let Q (μ : ComplexThickening K) : FiniteProbability M :=
    (FiniteProbability.integratePartition ρ μ.1).map (Subtype.val : V → M)
  have hQcontinuous : Continuous Q :=
    ((FiniteProbability.isometry_map _ isometry_subtype_coe).continuous.comp
      (FiniteProbability.continuous_integratePartition ρ)).comp continuous_subtype_val
  have hQ {μ : ComplexThickening K} {a : M} (ha : a ∈ (Q μ).weights.support) :
      ∃ y ∈ μ.1.weights.support, dist a (f y) < 3 * ε := by
    rw [show Q μ = (FiniteProbability.integratePartition ρ μ.1).map Subtype.val from rfl,
      FiniteProbability.support_map] at ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, hby⟩ := FiniteProbability.mem_integratePartition_support_iff.mp hb'
    exact ⟨y, hy, hρdist hby⟩
  have hQdiam {μ : ComplexThickening K} {a b : M} (ha : a ∈ (Q μ).weights.support)
      (hb' : b ∈ (Q μ).weights.support) : dist a b < r + 7 * ε := by
    obtain ⟨y, hy, hya⟩ := hQ ha
    obtain ⟨z, hz, hzb⟩ := hQ hb'
    linarith [dist_triangle a (f y) b, dist_triangle (f y) (f z) b, dist_comm (f z) b,
      (hupp μ.2).2 y hy z hz, hf' y z]
  let t := r + 8 * ε
  have ht : 0 < t := by dsimp [t]; positivity
  let q : C(ComplexThickening K, ComplexThickening (vietorisRipsLt M t)) :=
    { toFun := fun μ =>
        ⟨Q μ, (Q μ).support_nonempty, fun _ ha _ hb' =>
          (hQdiam ha hb').trans (by dsimp [t]; linarith)⟩
      continuous_toFun := hQcontinuous.subtype_mk _ }
  obtain ⟨e, he, _⟩ := karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_le_hemisphereRadius
    hκ ht hK hρ hsmall
  let P := e.toFun.comp q
  obtain ⟨j₀, hj₀⟩ := exists_ripsPartitionSection (r := 3 * ε) hε le_rfl hS hdS f hf
  let j : C(M, ComplexThickening K) :=
    { toFun := fun x => ⟨(j₀ x).1, hlow (j₀ x).2⟩
      continuous_toFun := (continuous_subtype_val.comp j₀.continuous).subtype_mk _ }
  let w (μ : ComplexThickening K) := trimWeight f s (P μ)
  have hw (μ : ComplexThickening K) (y : Y) : 0 ≤ w μ y := le_max_left _ _
  have hwle (μ : ComplexThickening K) (y : Y) : w μ y ≤ s :=
    max_le hs (sub_le_self _ (distanceEnvelope_nonneg f (P μ) y))
  have hpos (μ : ComplexThickening K) : 0 < μ.1.linearExt (w μ) := by
    let B : Set M := (Q μ).weights.support
    have hne : B.Nonempty := Finset.coe_nonempty.mpr (Q μ).support_nonempty
    have hfin : B.Finite := (Q μ).weights.support.finite_toSet
    have hdiam : diam B ≤ r + 7 * ε := by
      refine diam_le_of_forall_dist_le (by positivity) fun a ha b hb' => ?_
      exact (hQdiam ha hb').le
    obtain ⟨c, hc⟩ := henclose hfin hne hdiam
    obtain ⟨b, hb', hp⟩ := exists_support_dist_le_of_karcherMinimizer
      ((isFrechetBarycenter_two_iff (Q μ) (P μ)).mp (he (q μ))) (fun a ha => hc ha)
    obtain ⟨y, hy, hyb⟩ := hQ hb'
    have hp' : distanceEnvelope f (P μ) y < s := by
      have h := distanceEnvelope_le f (P μ) y y
      rw [dist_self, add_zero] at h
      linarith [dist_triangle (P μ) b (f y)]
    have hypos : 0 < w μ y := (sub_pos.mpr hp').trans_le (le_max_right _ _)
    exact (mul_pos (lt_of_le_of_ne (μ.1.nonneg y) (Finsupp.mem_support_iff.mp hy).symm)
      hypos).trans_le (Finset.single_le_sum (fun z _ => mul_nonneg (μ.1.nonneg z) (hw μ z)) hy)
  have hvar (μ : ComplexThickening K) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ ν in nhds μ, ∀ y, |w μ y - w ν y| ≤ η := by
    have hnear : ∀ᶠ ν in nhds μ, dist (P ν) (P μ) < η :=
      P.continuous.continuousAt.eventually (ball_mem_nhds _ hη)
    exact hnear.mono fun ν hν y => by
      have h := (lipschitzWith_trimWeight_left f s y).dist_le_mul (P μ) (P ν)
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm (P μ)] at h
      exact h.trans (le_of_lt hν)
  have htrim (μ : ComplexThickening K) :
      (μ.1.reweight (w μ) (hw μ) (hpos μ)).weights.support ⊆ μ.1.weights.support :=
    μ.1.support_reweight_subset _ _ _
  let T : C(ComplexThickening K, ComplexThickening K) :=
    { toFun := fun μ => ⟨μ.1.reweight (w μ) (hw μ) (hpos μ),
        K.isRelLowerSet_faces.mem_of_le μ.2 (htrim μ) (FiniteProbability.support_nonempty _)⟩
      continuous_toFun := (FiniteProbability.continuous_reweight_of_uniformVariation
        Subtype.val continuous_subtype_val hr.le hs (fun μ => (hupp μ.2).2)
        w hw hwle (fun μ => (lipschitzWith_trimWeight_right f s (P μ)).continuous)
        hvar hpos).subtype_mk _ }
  have hfirst : (ContinuousMap.id (ComplexThickening K)).Homotopic T :=
    complexThickening_homotopic_of_support_union _ _ fun μ => by
      change μ.1.weights.support ∪ (T μ).1.weights.support ∈ K
      have hsub : (T μ).1.weights.support ⊆ μ.1.weights.support := htrim μ
      rw [Finset.union_eq_left.mpr hsub]
      exact μ.2
  have hsecond : T.Homotopic (j.comp P) :=
    complexThickening_homotopic_of_support_union _ _ fun μ => by
      refine hunion (T μ).2 (j (P μ)).2 fun y hy z hz => ?_
      have hy' : 0 < w μ y := FiniteProbability.pos_of_mem_support_reweight
        (hw := hw μ) (hZ := hpos μ) hy
      have hy'' : distanceEnvelope f (P μ) y < s :=
        sub_pos.mp ((lt_max_iff.mp hy').resolve_left (lt_irrefl 0))
      have hz' := hj₀ (P μ) z hz
      have hd := dist_le_distanceEnvelope_add hf' (P μ) y
      linarith [dist_triangle (f y) (P μ) (f z), dist_comm (f y) (P μ),
        dist_comm (P μ) (f z), (abs_lt.mp (hb (hf y) (hf z))).1]
  have hright : (P.comp j).Homotopic (ContinuousMap.id _) := by
    apply ContinuousMap.Homotopic.symm
    apply hhom
    intro x
    have hloc (a : M) (ha : a ∈ (Q (j x)).weights.support) : a ∈ ball x (4 * ε) := by
      obtain ⟨y, hy, hya⟩ := hQ ha
      exact mem_ball.mpr (lt_of_le_of_lt (dist_triangle a (f y) x)
        (by linarith [hj₀ x y hy]))
    have hεt : 4 * ε ≤ r + 8 * ε := by linarith
    have hερ := (ENNReal.ofReal_le_ofReal hεt).trans hρ
    have hεκ := (mul_le_mul_of_nonneg_left hεt (sqrt_nonneg κ)).trans hsmall
    rw [dist_comm]
    exact (mem_ball.mp ((unique_karcherMean_mem_openBall_of_le_hemisphereRadius
      hκ hK hερ hεκ hloc).2 (P (j x)) (he (q (j x))))).trans hεδ
  exact ⟨⟨P, j, (hfirst.trans hsecond).symm, hright⟩,
    fun x y hy => ⟨f y, hf y, hj₀ x y hy⟩⟩

private theorem union_pairs {Z : Type*} [DecidableEq Z] {L : Z → Z → Prop}
    (hL : ∀ {a b}, L a b → L b a)
    {A B : Finset Z} (hA : ∀ a ∈ A, ∀ b ∈ A, L a b) (hB : ∀ a ∈ B, ∀ b ∈ B, L a b)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, L a b) : ∀ a ∈ A ∪ B, ∀ b ∈ A ∪ B, L a b := by
  intro a ha b hb
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact hA a ha b hb
  · exact hcross a ha b hb
  · exact hL (hcross b hb a ha)
  · exact hB a ha b hb

private theorem openClosedRips_reconstruction_of_enclosingBall {κ r ε δ s : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal (r + 8 * ε) ≤ convexityRadius M)
    (hsmall : √κ * (r + 8 * ε) ≤ π / 2)
    (hε : 0 < ε) (hεr : 3 * ε < r) (hεδ : 4 * ε < δ)
    (hs : 0 ≤ s) (hmargin : s + 3 * ε ≤ r)
    (henclose : ∀ {A : Set M}, A.Finite → A.Nonempty → diam A ≤ r + 7 * ε →
      ∃ c, A ⊆ closedBall c (s - 3 * ε))
    (hhom : ∀ a : C(M, M), (∀ x, dist x (a x) < δ) → (ContinuousMap.id M).Homotopic a)
    {S : Set (M × Y)} (hS : IsCorrespondence S) (hdS : edistortion S < ENNReal.ofReal ε) :
    (∃ e : ComplexThickening (vietorisRipsLt Y r) ≃ₕ M,
      ∀ x y, y ∈ (e.invFun x).1.weights.support → ∃ z, (z, y) ∈ S ∧ dist z x < ε) ∧
    (∃ e : ComplexThickening (vietorisRipsLe Y r) ≃ₕ M,
      ∀ x y, y ∈ (e.invFun x).1.weights.support → ∃ z, (z, y) ∈ S ∧ dist z x < ε) := by
  classical
  have hltLe : vietorisRipsLt Y r ≤ vietorisRipsLe Y r := fun σ hσ =>
    ⟨hσ.1, fun a ha b hb => (hσ.2 a ha b hb).le⟩
  have hleLt : vietorisRipsLe Y (3 * ε) ≤ vietorisRipsLt Y r := fun σ hσ =>
    ⟨hσ.1, fun a ha b hb => (hσ.2 a ha b hb).trans_lt hεr⟩
  refine ⟨ripsThickening_reconstruction_of_complex hκ hK hr hρ hsmall hε hεδ hs hmargin
    henclose hhom hS hdS hleLt hltLe ?_, ripsThickening_reconstruction_of_complex
    hκ hK hr hρ hsmall hε hεδ hs hmargin henclose hhom hS hdS (hleLt.trans hltLe) le_rfl ?_⟩
  · intro A B hA hB hcross
    exact ⟨hA.1.mono Finset.subset_union_left, union_pairs
      (fun {a b} h => (dist_comm a b) ▸ h) hA.2 hB.2 hcross⟩
  · intro A B hA hB hcross
    exact ⟨hA.1.mono Finset.subset_union_left, union_pairs
      (fun {a b} h => (dist_comm a b) ▸ h) hA.2 hB.2 (fun a ha b hb => (hcross a ha b hb).le)⟩

/-- A small-distortion correspondence reconstructs a compact Riemannian manifold from
both open and closed Rips metric thickenings of an arbitrary metric space. -/
theorem metricApprox_openClosedRips_thickening_reconstruction {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal (3 * r) < convexityRadius M) (hsmall : √κ * (2 * r) ≤ 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Type*) [MetricSpace Y],
      ∀ {S : Set (M × Y)}, IsCorrespondence S → edistortion S < ENNReal.ofReal ε →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  obtain ⟨δ, hδ, hhom⟩ := exists_pos_homotopic_id_of_dist_lt (I := I) (M := M)
  let ε := min (δ / 4) (r / 100) / 2
  have hε : 0 < ε := half_pos (lt_min (by positivity) (by positivity))
  have hεr : ε < r / 100 := by dsimp [ε]; linarith [min_le_right (δ / 4) (r / 100)]
  have hεδ : 4 * ε < δ := by dsimp [ε]; linarith [min_le_left (δ / 4) (r / 100)]
  have htρ : ENNReal.ofReal (r + 8 * ε) ≤ convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hρ.le
  have htκ : √κ * (r + 8 * ε) ≤ π / 2 :=
    ((mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans hsmall).trans
      (by linarith [two_le_pi])
  let s := 7 / 8 * r
  refine ⟨ε, hε, fun Y _ _ hS hdS => ?_⟩
  have hrec := openClosedRips_reconstruction_of_enclosingBall hκ hK hr htρ htκ hε
    (by linarith) hεδ (show 0 ≤ s by dsimp [s]; positivity)
    (show s + 3 * ε ≤ r by dsimp [s]; linarith) ?_ hhom hS hdS
  exact ⟨hrec.1.nonempty, hrec.2.nonempty⟩
  intro A hA hne hAd
  obtain ⟨c, -, hc⟩ := exists_small_circumcenter hκ hK hA hne
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hρ)
    ((mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans hsmall)
  exact ⟨c, hc.trans (closedBall_subset_closedBall (by dsimp [s]; linarith))⟩

/-- The inverse maps of the metric Rips reconstructions use vertices that correspond
to manifold points within the distortion threshold of their argument. One threshold
works throughout the scale band `(R / 2, R]`. -/
theorem metricApprox_openClosedRips_thickening_reconstruction_with_local_sections_of_lt_hemisphereRadius
    {κ R : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρ : ENNReal.ofReal R < convexityRadius M) (hRκ : √κ * R < π / 2) :
    ∃ ε : ℝ, 0 < ε ∧ 3 * ε < R / 2 ∧ ∀ {r : ℝ}, R / 2 < r → r ≤ R →
      ∀ (Y : Type*) [MetricSpace Y],
      ∀ {S : Set (M × Y)}, IsCorrespondence S → edistortion S < ENNReal.ofReal ε →
        (∃ e : ComplexThickening (vietorisRipsLt Y r) ≃ₕ M,
          ∀ x y, y ∈ (e.invFun x).1.weights.support → ∃ z, (z, y) ∈ S ∧ dist z x < ε) ∧
        (∃ e : ComplexThickening (vietorisRipsLe Y r) ≃ₕ M,
          ∀ x y, y ∈ (e.invFun x).1.weights.support → ∃ z, (z, y) ∈ S ∧ dist z x < ε) := by
  have hk := sqrt_pos.mpr hκ
  obtain ⟨d₀, -, hRd₀, hd₀ρ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hρ
  let d := min d₀ (π / (2 * √κ))
  have hRd : R < d := lt_min ((ENNReal.ofReal_lt_ofReal_iff'.mp hRd₀).1) (by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * √κ)).2
    nlinarith)
  have hdρ : ENNReal.ofReal d < convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hd₀ρ
  have hdκ : √κ * d ≤ π / 2 := by
    calc
      √κ * d ≤ √κ * (π / (2 * √κ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le
      _ = π / 2 := by field_simp
  obtain ⟨q, hq, hJ⟩ :=
    exists_uniform_circumradius_factor_of_le_hemisphereDiameter hκ hK (hR.trans hRd).le hdκ
  obtain ⟨δ, hδ, hhom⟩ := exists_pos_homotopic_id_of_dist_lt (I := I) (M := M)
  let margin := (1 - q) * R / 4
  let cutoff := min (δ / 4) (min (R / 200) (min ((d - R) / 8) (margin / 10)))
  let ε := cutoff / 2
  have hcut : 0 < cutoff := by
    have := sub_pos.mpr hRd
    have := sub_pos.mpr hq.2
    dsimp [cutoff, margin]
    positivity
  have hε : 0 < ε := half_pos hcut
  have hεcut : ε < cutoff := half_lt_self hcut
  have hεscale := hεcut.trans_le (min_le_right (δ / 4) _)
  have hεdiam := hεscale.trans_le (min_le_right (R / 200) _)
  have hεδ : 4 * ε < δ := by linarith [hεcut.trans_le (min_le_left (δ / 4) _)]
  have hεR : 3 * ε < R / 2 := by linarith [hεscale.trans_le (min_le_left (R / 200) _)]
  have hεd : R + 8 * ε ≤ d := by linarith [hεdiam.trans_le (min_le_left ((d - R) / 8) _)]
  have hεmargin : 10 * ε < margin := by linarith [hεdiam.trans_le (min_le_right _ (margin / 10))]
  refine ⟨ε, hε, hεR, fun {r} hlow hupp Y _ _ hS hdS => ?_⟩
  have hr : 0 < r := (half_pos hR).trans hlow
  let s := (q * r + r) / 2
  have hmargin : margin ≤ (1 - q) * r / 2 := by
    have h := mul_le_mul_of_nonneg_left hlow.le (sub_nonneg.mpr hq.2.le)
    dsimp [margin]
    linarith
  have hs : 0 ≤ s := by dsimp [s]; have := hq.1; positivity
  have hεs : s + 3 * ε ≤ r := by dsimp [s]; linarith
  have hεq : q * (r + 7 * ε) ≤ s - 3 * ε := by
    dsimp [s]
    nlinarith [mul_le_mul_of_nonneg_right hq.2.le hε.le]
  have hrd : r + 8 * ε ≤ d := by linarith
  refine openClosedRips_reconstruction_of_enclosingBall hκ hK hr
    ((ENNReal.ofReal_le_ofReal hrd).trans hdρ.le)
    ((mul_le_mul_of_nonneg_left hrd hk.le).trans hdκ)
    hε (hεR.trans hlow) hεδ hs hεs ?_ hhom hS hdS
  intro A hA hne hAd
  have hAd' : diam A ≤ d := by linarith
  have hR_A := hJ hA.isCompact hne ((ENNReal.ofReal_le_ofReal hAd').trans_lt hdρ) hAd'
  let : Nonempty M := hne.to_type
  obtain ⟨c, hc⟩ := exists_isCircumcenter hA.isBounded
  refine ⟨c, fun x hx => mem_closedBall.mpr ?_⟩
  have hxc := dist_le_radiusAt hA.isBounded hx c
  rw [hc] at hxc
  exact hxc.trans (hR_A.trans ((mul_le_mul_of_nonneg_left hAd hq.1.le).trans hεq))

/-- Open and closed Rips metric thickenings of sufficiently close approximating spaces
reconstruct a compact Riemannian manifold below the convexity and hemisphere radii. -/
theorem metricApprox_openClosedRips_thickening_reconstruction_of_lt_hemisphereRadius
    {κ r : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r < π / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Type*) [MetricSpace Y],
      ∀ {S : Set (M × Y)}, IsCorrespondence S → edistortion S < ENNReal.ofReal ε →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  obtain ⟨ε, hε, -, hrec⟩ :=
    metricApprox_openClosedRips_thickening_reconstruction_with_local_sections_of_lt_hemisphereRadius
      hκ hK hr hρ hrκ
  refine ⟨ε, hε, fun Y _ _ hS hdS => ?_⟩
  have h := hrec (r := r) (by linarith) le_rfl Y hS hdS
  exact ⟨h.1.nonempty, h.2.nonempty⟩

private theorem exists_openClosedRips_threshold_of_correspondence {r : ℝ}
    (happrox : ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Type u) [MetricSpace Y],
      ∀ {S : Set (X × Y)}, IsCorrespondence S → edistortion S < ENNReal.ofReal ε →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ X) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ X)) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type u) [MetricSpace Y],
      correspondenceEGHDist X Y < ENNReal.ofReal η →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ X) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ X) := by
  obtain ⟨ε, hε, hreconstruct⟩ := happrox
  refine ⟨ε / 2, half_pos hε, fun Y _ hGH => ?_⟩
  rw [correspondenceEGHDist_def,
    ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (half_pos hε).le,
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hGH
  obtain ⟨S, hS⟩ := iInf_lt_iff.mp hGH
  obtain ⟨hS', hSd⟩ := iInf_lt_iff.mp hS
  exact hreconstruct Y hS' hSd

/-- Corollary 6.8 under sufficient radius bounds, using the correspondence definition
of the extended Gromov–Hausdorff distance on arbitrary metric spaces. -/
theorem corollary_6_8_of_correspondenceEGHDist {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal (3 * r) < convexityRadius M) (hsmall : √κ * (2 * r) ≤ 1 / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type*) [MetricSpace Y],
      correspondenceEGHDist M Y < ENNReal.ofReal η →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) :=
  exists_openClosedRips_threshold_of_correspondence
    (metricApprox_openClosedRips_thickening_reconstruction hκ hK hr hρ hsmall)

/-- Sufficiently close approximants in extended Gromov–Hausdorff distance reconstruct a
compact Riemannian manifold by their Rips metric thickenings below the convexity and
hemisphere radii. -/
theorem corollary_6_8_of_correspondenceEGHDist_of_lt_hemisphereRadius {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r < π / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type*) [MetricSpace Y],
      correspondenceEGHDist M Y < ENNReal.ofReal η →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) :=
  exists_openClosedRips_threshold_of_correspondence
    (metricApprox_openClosedRips_thickening_reconstruction_of_lt_hemisphereRadius hκ hK hr hρ hrκ)

/-- Corollary 6.8 under sufficient radius bounds, for the ordinary
Gromov–Hausdorff distance between nonempty compact metric spaces. -/
theorem corollary_6_8_of_ghDist [Nonempty M] {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal (3 * r) < convexityRadius M) (hsmall : √κ * (2 * r) ≤ 1 / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
      ghDist M Y < η →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  obtain ⟨ε, hε, hreconstruct⟩ :=
    metricApprox_openClosedRips_thickening_reconstruction hκ hK hr hρ hsmall
  refine ⟨ε / 2, half_pos hε, fun Y _ _ _ hGH => ?_⟩
  refine hreconstruct Y (isCorrespondence_optimalCorrespondence M Y) ?_
  rw [edistortion_optimalCorrespondence]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

/-- Sufficiently close compact approximants in Gromov–Hausdorff distance reconstruct a
compact Riemannian manifold by their Rips metric thickenings below the convexity and
hemisphere radii. -/
theorem corollary_6_8_of_ghDist_of_lt_hemisphereRadius [Nonempty M] {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hr : 0 < r)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r < π / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
      ghDist M Y < η →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  obtain ⟨η, hη, hrec⟩ :=
    corollary_6_8_of_correspondenceEGHDist_of_lt_hemisphereRadius hκ hK hr hρ hrκ
  refine ⟨η, hη, fun Y _ _ _ hGH => hrec Y ?_⟩
  rw [correspondenceEGHDist_eq_ofReal_ghDist]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr hGH

/-- A positive convexity radius and a positive upper curvature bound give
a positive interval of reconstruction scales for arbitrary approximating spaces. -/
theorem exists_openClosedRips_reconstruction_scale {κ : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : 0 < convexityRadius M) :
    ∃ R > 0, ∀ r ∈ Ioo (0 : ℝ) R, ∃ η > 0,
      ∀ (Y : Type*) [MetricSpace Y], correspondenceEGHDist M Y < ENNReal.ofReal η →
        Nonempty (ComplexThickening (vietorisRipsLt Y r) ≃ₕ M) ∧
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  obtain ⟨b, hb, hbρ⟩ := exists_between hρ
  have hbTop : b ≠ ⊤ := hbρ.ne_top
  have hbReal : 0 < b.toReal := ENNReal.toReal_pos (ne_of_gt hb) hbTop
  let R := min (b.toReal / 3) (1 / (4 * √κ))
  refine ⟨R, lt_min (by positivity) (by positivity), ?_⟩
  intro r hr
  have hbr : r < b.toReal / 3 := hr.2.trans_le (min_le_left _ _)
  have hρr : ENNReal.ofReal (3 * r) < convexityRadius M := by
    have h := (ENNReal.ofReal_lt_ofReal_iff hbReal).mpr (show 3 * r < b.toReal by linarith)
    rw [ENNReal.ofReal_toReal hbTop] at h
    exact h.trans hbρ
  have hcr : r < 1 / (4 * √κ) := hr.2.trans_le (min_le_right _ _)
  have hκr : √κ * (2 * r) ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (show 0 < 4 * √κ by positivity)).mp hcr
    nlinarith
  exact corollary_6_8_of_correspondenceEGHDist hκ hK hr.1 hρr hκr

end MetricReconstruction
