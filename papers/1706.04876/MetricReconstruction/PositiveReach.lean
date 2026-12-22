module

public import MetricReconstruction.Basic
public import TopComb.MetricThickening.LipschitzBarycenter
public import TopComb.MetricThickening.ReachNormal
public import TopComb.MetricThickening.ReachVariance

/-!
# Vietoris–Rips metric thickenings of sets of positive reach

H. Adams and J. Mirth, *Vietoris–Rips thickenings of Euclidean submanifolds*,
arXiv:1709.02492, Lemma 3.3 and Theorem 3.4. Distances on the subset are inherited
from the ambient Euclidean space. The projection of the barycenter to its nearest
point gives a deformation retraction onto the Dirac copy, for both strict and closed
Vietoris–Rips scales below the reach.
-/

@[expose] public section

noncomputable section

open TopComb Set
open scoped Classical ContinuousMap

namespace MetricReconstruction.PositiveReach

variable {Y : Type*} [MetricSpace Y]

/-- A Dirac retraction for which adjoining the image to the support preserves faces
is a strong deformation retraction. The homotopy uses linear interpolation of laws. -/
theorem exists_equiv_of_star [DecidableEq Y] {K : PreAbstractSimplicialComplex Y}
    (hv : ∀ y : Y, {y} ∈ K) (g : C(ComplexThickening K, Y))
    (hg : ∀ y, g (ComplexThickening.diracMap hv y) = y)
    (hstar : ∀ μ : ComplexThickening K, μ.1.weights.support ∪ {g μ} ∈ K) :
    ∃ e : ComplexThickening K ≃ₕ Y, e.toFun = g ∧
      (∀ y, e.invFun y = ComplexThickening.diracMap hv y) ∧
      Function.LeftInverse e.toFun e.invFun ∧
      (ContinuousMap.id _).HomotopicRel (e.invFun.comp e.toFun) (range e.invFun) := by
  let i : C(Y, ComplexThickening K) :=
    ⟨ComplexThickening.diracMap hv, (ComplexThickening.isometry_diracMap hv).continuous⟩
  have hface (q : unitInterval × ComplexThickening K) :
      (FiniteProbability.mix q.1 q.2.1 (i (g q.2)).1).weights.support ∈ K := by
    refine (K.isRelLowerSet_faces (hstar q.2)).2 (fun x hx => ?_)
      (FiniteProbability.mix _ _ _).support_nonempty
    have h := FiniteProbability.support_mix_subset q.1 _ _ hx
    change x ∈ (q.2.1.weights.support : Set Y) ∪
      ((FiniteProbability.dirac (g q.2)).weights.support : Set Y) at h
    simpa only [FiniteProbability.support_dirac, mem_union, Finset.mem_coe,
      Finset.mem_union] using h
  have hrel : (ContinuousMap.id _).HomotopicRel (i.comp g) (range i) := by
    refine ⟨{ toFun := fun q =>
                ⟨FiniteProbability.mix q.1 q.2.1 (i (g q.2)).1, hface q⟩
              continuous_toFun := ComplexThickening.continuous_mix_of_continuous continuous_fst
                continuous_snd ((i.continuous.comp g.continuous).comp continuous_snd) hface
              map_zero_left := fun μ => Subtype.ext (FiniteProbability.mix_zero _ _)
              map_one_left := fun μ => Subtype.ext (FiniteProbability.mix_one _ _)
              prop' := ?_ }⟩
    rintro t μ ⟨y, rfl⟩
    apply Subtype.ext
    change FiniteProbability.mix t (i y).1 (i (g (i y))).1 = (i y).1
    rw [show g (i y) = y from hg y]
    apply FiniteProbability.ext
    rw [FiniteProbability.weights_mix, ← add_smul, sub_add_cancel, one_smul]
  have hgi : g.comp i = ContinuousMap.id _ := ContinuousMap.ext hg
  let e : ComplexThickening K ≃ₕ Y :=
    { toFun := g
      invFun := i
      left_inv := hrel.symm.homotopic
      right_inv := by rw [hgi] }
  exact ⟨e, rfl, fun _ => rfl, hg, hrel⟩

local notation "E" n:max => EuclideanSpace ℝ (Fin n)

variable {d : ℕ} {X : Set (E d)} {τ r : ℝ}

/-- The barycenter in the ambient Euclidean space. -/
abbrev mean (μ : FiniteProbability X) : E d :=
  FiniteProbability.linearExtVec (fun x : X => (x : E d)) μ

/-- A law of support diameter at most `r < τ` has barycenter in the open
`τ`-tube of `X`. This also applies to unbounded sets. -/
theorem mean_mem_tube (hrt : r < τ) {μ : FiniteProbability X}
    (hd : ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, dist x y ≤ r) :
    mean μ ∈ Metric.thickening τ X := by
  obtain ⟨x, hx⟩ := μ.support_nonempty
  refine Metric.mem_thickening_iff.mpr ⟨x, x.2, ?_⟩
  rw [dist_comm]
  refine lt_of_le_of_lt ?_ hrt
  exact MetricThickening.dist_weightedMean_le (x := fun y : X => (y : E d))
    (w := μ.weights) (s := μ.weights.support) (fun y _ => μ.nonneg y) μ.total rfl hd x hx

variable (h : HasReachAtLeast X τ) (hrt : r < τ)
    {K : PreAbstractSimplicialComplex X}
    (hd : ∀ μ : ComplexThickening K, ∀ x ∈ μ.1.weights.support,
      ∀ y ∈ μ.1.weights.support, dist x y ≤ r)

/-- Nearest-point projection of the barycenter on the metric thickening. -/
def retract : C(ComplexThickening K, X) where
  toFun μ := ⟨h.proj (mean μ.1), h.proj_mem (mean_mem_tube hrt (hd μ))⟩
  continuous_toFun := by
    have hc : Continuous (fun μ : ComplexThickening K => mean μ.1) :=
      (FiniteProbability.continuous_barycenter X).comp continuous_subtype_val
    exact (h.continuousOn_proj.comp_continuous hc
      (fun μ => mean_mem_tube hrt (hd μ))).subtype_mk _

theorem retract_dirac (hr : 0 < r) (hv : ∀ x : X, {x} ∈ K) (x : X) :
    retract h hrt hd (ComplexThickening.diracMap hv x) = x := by
  apply Subtype.ext
  change h.proj (mean (FiniteProbability.dirac x)) = (x : E d)
  rw [mean, FiniteProbability.linearExtVec_dirac]
  exact h.proj_eq_self (hr.trans hrt) x.2

/-- Barycenter projection on the strict Rips thickening. -/
def retractLt : C(ComplexThickening (vietorisRipsLt X r), X) :=
  retract h hrt (fun μ => dist_le_of_mem_vietorisRipsLt μ.2)

/-- Lemma 3.3 of arXiv:1709.02492, strict scale. The nearest point to the
barycenter can be adjoined to the support. -/
theorem adams_mirth_lemma_3_3_lt (hr : 0 < r)
    (μ : ComplexThickening (vietorisRipsLt X r)) :
    μ.1.weights.support ∪ {retractLt h hrt μ} ∈ vietorisRipsLt X r := by
  have hz : mean μ.1 ∈ Metric.thickening τ X :=
    mean_mem_tube hrt (dist_le_of_mem_vietorisRipsLt μ.2)
  refine ⟨⟨_, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩,
    forall_mem_union_singleton (R := fun x y : X => dist x y < r)
      (fun x y hxy => by rwa [dist_comm]) (by simpa using hr) μ.2.2 ?_⟩
  exact MetricThickening.dist_reach_lt (x := fun x : X => (x : E d))
    (w := μ.1.weights) (s := μ.1.weights.support) (z := mean μ.1)
    (fun x _ => μ.1.nonneg x) μ.1.total rfl μ.2.2 hr hrt (h.proj_dist_lt hz)
    (fun x _ => h.normal_inequality hz x.2)

include hrt in
/-- Theorem 3.4 of arXiv:1709.02492, strict scale. The homotopy equivalence
is nearest-point projection of the barycenter, with Dirac inverse. The deformation
fixes the entire Dirac image pointwise. -/
theorem adams_mirth_theorem_3_4_lt (hr : 0 < r) :
    ∃ e : ComplexThickening (vietorisRipsLt X r) ≃ₕ X,
      (∀ μ, (e.toFun μ : E d) = h.proj (mean μ.1)) ∧
      (∀ x, e.invFun x = ComplexThickening.diracMap
        (singleton_mem_vietorisRipsLt (X := X) hr) x) ∧
      Function.LeftInverse e.toFun e.invFun ∧
      (ContinuousMap.id _).HomotopicRel (e.invFun.comp e.toFun) (range e.invFun) := by
  obtain ⟨e, he, hi, hg, hrel⟩ :=
    exists_equiv_of_star (singleton_mem_vietorisRipsLt hr) (retractLt h hrt)
      (retract_dirac h hrt _ hr _) (adams_mirth_lemma_3_3_lt h hrt hr)
  exact ⟨e, fun μ => by rw [he]; rfl, hi, hg, hrel⟩

/-- Barycenter projection on the closed Rips thickening. -/
def retractLe : C(ComplexThickening (vietorisRipsLe X r), X) :=
  retract h hrt (fun μ => μ.2.2)

/-- Lemma 3.3 of arXiv:1709.02492, closed scale. The nearest point to the
barycenter can be adjoined to the support. -/
theorem adams_mirth_lemma_3_3_le (hr : 0 < r)
    (μ : ComplexThickening (vietorisRipsLe X r)) :
    μ.1.weights.support ∪ {retractLe h hrt μ} ∈ vietorisRipsLe X r := by
  have hz : mean μ.1 ∈ Metric.thickening τ X := mean_mem_tube hrt μ.2.2
  refine ⟨⟨_, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩,
    forall_mem_union_singleton (R := fun x y : X => dist x y ≤ r)
      (fun x y hxy => by rwa [dist_comm]) (by simpa using hr.le) μ.2.2 ?_⟩
  exact MetricThickening.dist_reach_le (x := fun x : X => (x : E d))
    (w := μ.1.weights) (s := μ.1.weights.support) (z := mean μ.1)
    (fun x _ => μ.1.nonneg x) μ.1.total rfl μ.2.2 hr hrt (h.proj_dist_lt hz)
    (fun x _ => h.normal_inequality hz x.2)

include hrt in
/-- Theorem 3.4 of arXiv:1709.02492, closed scale. The homotopy equivalence
is nearest-point projection of the barycenter, with Dirac inverse. The deformation
fixes the entire Dirac image pointwise. -/
theorem adams_mirth_theorem_3_4_le (hr : 0 < r) :
    ∃ e : ComplexThickening (vietorisRipsLe X r) ≃ₕ X,
      (∀ μ, (e.toFun μ : E d) = h.proj (mean μ.1)) ∧
      (∀ x, e.invFun x = ComplexThickening.diracMap
        (singleton_mem_vietorisRipsLe (X := X) hr.le) x) ∧
      Function.LeftInverse e.toFun e.invFun ∧
      (ContinuousMap.id _).HomotopicRel (e.invFun.comp e.toFun) (range e.invFun) := by
  obtain ⟨e, he, hi, hg, hrel⟩ :=
    exists_equiv_of_star (singleton_mem_vietorisRipsLe hr.le) (retractLe h hrt)
      (retract_dirac h hrt _ hr _) (adams_mirth_lemma_3_3_le h hrt hr)
  exact ⟨e, fun μ => by rw [he]; rfl, hi, hg, hrel⟩

end MetricReconstruction.PositiveReach
