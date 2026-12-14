module

public import TopComb.MetricThickening.LinearHomotopy
public import TopComb.GromovHausdorff.RThickening
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

@[expose] public section

/-!
# Metric thickenings of simplicial complexes

Let `K` be a simplicial complex whose vertices are points of a metric space `X`; `K` may be any
type of finite vertex sets with a membership relation, such as Mathlib's
`PreAbstractSimplicialComplex X` or `AbstractSimplicialComplex X`. Its metric thickening `K^m`
(Definition 3.5 of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via optimal
transport*, arXiv:1706.04876) is the space of finitely supported probability laws on `X` whose
support is a face of `K`, with the first Wasserstein metric (`TopComb.ComplexThickening`).

* Dirac masses embed `X` isometrically (`ComplexThickening.isometry_diracMap`); the distance from a
  law to a Dirac mass is the integral of the distance to its point
  (`FiniteProbability.dist_dirac_right`). If every face has diameter at most `r`, then `K^m` is an
  `r`-thickening of `X` (`ComplexThickening.isRThickening_diracMap`, Lemma 3.6 of
  arXiv:1706.04876).
* A `c`-Lipschitz vertex map sending faces to faces induces a `c`-Lipschitz map of thickenings
  (`ComplexThickening.lipschitzWith_map`, Lemma 3.7 of arXiv:1706.04876). The push-forwards of a
  law along two maps are within the integral of their distance
  (`FiniteProbability.dist_map_map_le`).
* Convex combinations `(1 − t)μ + tν` that stay in `K^m` depend continuously on `(t, μ, ν)`
  (`ComplexThickening.continuous_mix_of_continuous`, the continuity of Lemma 3.9 of
  arXiv:1706.04876).
* The Vietoris–Rips and Čech complexes `VR_<(X; r)`, `VR_≤(X; r)`, `Č_<(X; r)`, `Č_≤(X; r)` for
  every real `r` (`vietorisRipsLt`, `vietorisRipsLe`, `cechLt`, `cechLe`, as in §2 of
  arXiv:1706.04876). `VR^m_≤(X; r)` is isometric to `MetricThickening X r`
  (`vietorisRipsLeIsometryEquiv`); `VR^m_<(X; r)` is empty for `r ≤ 0`, and `VR^m_≤(X; 0)` is
  isometric to `X` (`vietorisRipsLeZeroIsometryEquiv`), the conventions after Definition 3.1 of
  arXiv:1706.04876. For positive scales they are also Mathlib simplicial complexes containing every
  vertex (`vietorisRipsLtComplex`, `vietorisRipsLeComplex`, `cechLtComplex`, `cechLeComplex`).
-/

noncomputable section

open Finsupp

namespace TopComb

/-- The metric thickening `K^m` of a simplicial complex `K` on `X`: the finitely supported
probability laws on `X` whose support is a face of `K`, with the first Wasserstein metric
(Definition 3.5 of arXiv:1706.04876). -/
abbrev ComplexThickening {X S : Type*} [SetLike S (Finset X)] (K : S) : Type _ :=
  {μ : FiniteProbability X // μ.weights.support ∈ K}

namespace FiniteProbability

variable {X Y : Type*}

/-- The support of a push-forward is the image of the support (the masses are nonnegative). -/
theorem support_map [DecidableEq Y] (f : X → Y) (μ : FiniteProbability X) :
    (map f μ).weights.support = μ.weights.support.image f := by
  refine le_antisymm Finsupp.mapDomain_support fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hpos : 0 < μ.weights x :=
    lt_of_le_of_ne (μ.nonneg x) (Finsupp.mem_support_iff.mp hx).symm
  have hle : μ.weights x ≤ (map f μ).weights (f x) := by
    rw [weights_map, Finsupp.mapDomain, Finsupp.sum_apply]
    have h := Finset.single_le_sum (f := fun a => (Finsupp.single (f a) (μ.weights a)) (f x))
      (fun a _ => by
        simp only [Finsupp.single_apply]
        split_ifs
        · exact μ.nonneg a
        · exact le_rfl) hx
    simpa [Finsupp.sum] using h
  exact Finsupp.mem_support_iff.mpr (hpos.trans_le hle).ne'

theorem support_dirac (x : X) : (dirac x).weights.support = {x} := by
  simp [weights_dirac]

/-- Integration against `(1 − s)μ + sν` is the convex combination of the integrals. -/
theorem linearExt_mix (f : X → ℝ) (s : unitInterval) (μ ν : FiniteProbability X) :
    linearExt f (mix s μ ν) = (1 - (s : ℝ)) * linearExt f μ + s * linearExt f ν := by
  simp only [linearExt, weights_mix]
  rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_smul_index' (by simp), Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum,
    Finsupp.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

variable [MetricSpace X] [MetricSpace Y]

/-- The distance from a finite law to a Dirac mass is the integral of the distance to its point. -/
theorem dist_dirac_right (μ : FiniteProbability X) (x : X) :
    dist μ (dirac x) = linearExt (fun y => dist y x) μ := by
  classical
  apply le_antisymm
  · refine (dist_le_cost (Coupling.prod μ (dirac x))).trans_eq ?_
    rw [Coupling.cost, Coupling.sum_eq, support_dirac]
    simp [linearExt, Finsupp.sum]
  · have h := linearExt_sub_le_dist (f := fun y => dist y x) (LipschitzWith.dist_left x) μ
      (dirac x)
    simpa using h

/-- Transport costs scale at most by `c` under a `c`-Lipschitz map. -/
theorem Coupling.cost_map_le_mul {μ ν : FiniteProbability X} {c : NNReal} {f : X → Y}
    (hf : LipschitzWith c f) (π : Coupling μ ν) : (π.map f f).cost ≤ c * π.cost := by
  unfold Coupling.cost Coupling.map
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  calc π.weights p * dist (f p.1) (f p.2) ≤ π.weights p * (c * dist p.1 p.2) :=
        mul_le_mul_of_nonneg_left (hf.dist_le_mul p.1 p.2) (π.nonneg p)
    _ = c * (π.weights p * dist p.1 p.2) := by ring

/-- A quantity bounded by `c` times the cost of every coupling of `μ` and `ν` is bounded by `c`
times their first Wasserstein distance. -/
theorem le_mul_dist_of_forall_coupling {μ ν : FiniteProbability X} {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ π : Coupling μ ν, a ≤ c * π.cost) : a ≤ c * dist μ ν := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hc1 : 0 < c + 1 := by linarith
  obtain ⟨π, hπ⟩ := exists_cost_lt (show wasserstein1 μ ν < wasserstein1 μ ν + ε / (c + 1) by
    linarith [div_pos hε hc1])
  have hcε : c * (ε / (c + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hc1]
    nlinarith
  calc a ≤ c * π.cost := h π
    _ ≤ c * (wasserstein1 μ ν + ε / (c + 1)) := mul_le_mul_of_nonneg_left hπ.le hc
    _ < c * dist μ ν + ε := by rw [dist_eq_wasserstein1, mul_add]; linarith

/-- Push-forward along a `c`-Lipschitz map is `c`-Lipschitz for the first Wasserstein metric. This
generalizes `lipschitzWith_map` (the case `c = 1`). -/
theorem lipschitzWith_map_of_lipschitzWith {c : NNReal} {f : X → Y} (hf : LipschitzWith c f) :
    LipschitzWith c (map f : FiniteProbability X → FiniteProbability Y) :=
  LipschitzWith.of_dist_le_mul fun _ _ => le_mul_dist_of_forall_coupling c.2 fun π =>
    (dist_le_cost (π.map f f)).trans (π.cost_map_le_mul hf)

omit [MetricSpace X] in
/-- The transport distance between the push-forwards of one law along two maps is at most the
integral of the distance between the maps. -/
theorem dist_map_map_le (f g : X → Y) (μ : FiniteProbability X) :
    dist (map f μ) (map g μ) ≤ μ.linearExt fun x => dist (f x) (g x) := by
  refine (dist_le_cost ((Coupling.diag μ).map f g)).trans_eq ?_
  show ((μ.weights.mapDomain fun x => (x, x)).mapDomain (Prod.map f g)).sum
      (fun p t => t * dist p.1 p.2) = μ.weights.sum fun x t => t * dist (f x) (g x)
  rw [← Finsupp.mapDomain_comp, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

end FiniteProbability

namespace ComplexThickening

variable {X Y S T : Type*} [MetricSpace X] [MetricSpace Y] [SetLike S (Finset X)]
  [SetLike T (Finset Y)] {K : S} {L : T}

theorem dist_eq (μ ν : ComplexThickening K) :
    dist μ ν = FiniteProbability.wasserstein1 μ.1 ν.1 := rfl

/-- The Dirac mass at a vertex of `K`. -/
def dirac {x : X} (hx : ({x} : Finset X) ∈ K) : ComplexThickening K :=
  ⟨FiniteProbability.dirac x, by rwa [FiniteProbability.support_dirac]⟩

/-- The Dirac embedding `X → K^m`, when every point of `X` is a vertex of `K`. -/
def diracMap (hK : ∀ x : X, ({x} : Finset X) ∈ K) (x : X) : ComplexThickening K :=
  dirac (hK x)

/-- Dirac masses embed `X` isometrically into `K^m`. -/
theorem isometry_diracMap (hK : ∀ x : X, ({x} : Finset X) ∈ K) : Isometry (diracMap hK) :=
  Isometry.of_dist_eq fun x y => FiniteProbability.dist_dirac x y

/-- A law is within distance `r` of the Dirac mass at a point of its support when its support has
diameter at most `r`. -/
theorem dist_dirac_le {μ : ComplexThickening K} {x : X} (hx : x ∈ μ.1.weights.support)
    (hxK : ({x} : Finset X) ∈ K) {r : ℝ}
    (hr : ∀ y ∈ μ.1.weights.support, ∀ z ∈ μ.1.weights.support, dist y z ≤ r) :
    dist μ (dirac hxK) ≤ r := by
  change dist μ.1 (FiniteProbability.dirac x) ≤ r
  rw [FiniteProbability.dist_dirac_right]
  calc FiniteProbability.linearExt (fun y => dist y x) μ.1
      ≤ FiniteProbability.linearExt (fun _ => r) μ.1 :=
        FiniteProbability.linearExt_mono _ fun y hy => hr y hy x hx
    _ = r := FiniteProbability.linearExt_const r _

/-- If every face of `K` has diameter at most `r`, then `K^m` is an `r`-thickening of `X` through
the Dirac embedding (Lemma 3.6 of arXiv:1706.04876). -/
theorem isRThickening_diracMap (hK : ∀ x : X, ({x} : Finset X) ∈ K) {r : ℝ}
    (hr : ∀ σ ∈ K, ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r) : IsRThickening r (diracMap hK) := by
  refine IsRThickening.of_exists_dist_le (isometry_diracMap hK) fun μ => ?_
  obtain ⟨x, hx⟩ := μ.1.support_nonempty
  exact ⟨x, dist_dirac_le hx (hK x) (hr _ μ.2)⟩

/-- The map `Σ λᵢ xᵢ ↦ Σ λᵢ f(xᵢ)` induced by a vertex map sending faces of `K` to faces of
`L`. -/
def map [DecidableEq Y] (f : X → Y) (hf : ∀ σ ∈ K, σ.image f ∈ L) (μ : ComplexThickening K) :
    ComplexThickening L :=
  ⟨FiniteProbability.map f μ.1, by rw [FiniteProbability.support_map]; exact hf _ μ.2⟩

/-- A `c`-Lipschitz vertex map induces a `c`-Lipschitz map of metric thickenings (Lemma 3.7 of
arXiv:1706.04876). -/
theorem lipschitzWith_map [DecidableEq Y] {c : NNReal} {f : X → Y} (hc : LipschitzWith c f)
    (hf : ∀ σ ∈ K, σ.image f ∈ L) : LipschitzWith c (map f hf) :=
  LipschitzWith.of_dist_le_mul fun μ ν =>
    (FiniteProbability.lipschitzWith_map_of_lipschitzWith hc).dist_le_mul μ.1 ν.1

/-- Convex combinations `(1 − t(z)) g(z) + t(z) h(z)` that stay in `K^m` depend continuously on
`z` when `t`, `g` and `h` do (the continuity in Lemma 3.9 of arXiv:1706.04876). -/
theorem continuous_mix_of_continuous {Z : Type*} [TopologicalSpace Z] {t : Z → unitInterval}
    {g h : Z → ComplexThickening K} (ht : Continuous t) (hg : Continuous g) (hh : Continuous h)
    (hK : ∀ z, (FiniteProbability.mix (t z) (g z).1 (h z).1).weights.support ∈ K) :
    Continuous fun z =>
      (⟨FiniteProbability.mix (t z) (g z).1 (h z).1, hK z⟩ : ComplexThickening K) :=
  (FiniteProbability.continuous_mix.comp (ht.prodMk
    ((continuous_subtype_val.comp hg).prodMk (continuous_subtype_val.comp hh)))).subtype_mk _

end ComplexThickening

section Complexes

variable (X : Type*) [MetricSpace X] (r : ℝ)

/-- The Vietoris–Rips complex `VR_<(X; r)`: the nonempty finite sets of diameter less than `r`. -/
def vietorisRipsLt : PreAbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y < r}
  isRelLowerSet_faces := fun _ ⟨hσ, hd⟩ =>
    ⟨hσ, fun _ hτσ hτ => ⟨hτ, fun x hx y hy => hd x (hτσ hx) y (hτσ hy)⟩⟩

/-- The Vietoris–Rips complex `VR_≤(X; r)`: the nonempty finite sets of diameter at most `r`. -/
def vietorisRipsLe : PreAbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r}
  isRelLowerSet_faces := fun _ ⟨hσ, hd⟩ =>
    ⟨hσ, fun _ hτσ hτ => ⟨hτ, fun x hx y hy => hd x (hτσ hx) y (hτσ hy)⟩⟩

/-- The Čech complex `Č_<(X; r)`: the nonempty finite sets whose open `r`-balls in `X` have a
common point. -/
def cechLt : PreAbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∃ z : X, ∀ x ∈ σ, z ∈ Metric.ball x r}
  isRelLowerSet_faces := fun _ ⟨hσ, z, hz⟩ =>
    ⟨hσ, fun _ hτσ hτ => ⟨hτ, z, fun x hx => hz x (hτσ hx)⟩⟩

/-- The Čech complex `Č_≤(X; r)`: the nonempty finite sets whose closures of open `r`-balls in `X`
have a common point. -/
def cechLe : PreAbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∃ z : X, ∀ x ∈ σ, z ∈ closure (Metric.ball x r)}
  isRelLowerSet_faces := fun _ ⟨hσ, z, hz⟩ =>
    ⟨hσ, fun _ hτσ hτ => ⟨hτ, z, fun x hx => hz x (hτσ hx)⟩⟩

variable {X r}

@[simp] theorem mem_vietorisRipsLt {σ : Finset X} :
    σ ∈ vietorisRipsLt X r ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y < r := Iff.rfl

@[simp] theorem mem_vietorisRipsLe {σ : Finset X} :
    σ ∈ vietorisRipsLe X r ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r := Iff.rfl

@[simp] theorem mem_cechLt {σ : Finset X} :
    σ ∈ cechLt X r ↔ σ.Nonempty ∧ ∃ z : X, ∀ x ∈ σ, z ∈ Metric.ball x r := Iff.rfl

@[simp] theorem mem_cechLe {σ : Finset X} :
    σ ∈ cechLe X r ↔ σ.Nonempty ∧ ∃ z : X, ∀ x ∈ σ, z ∈ closure (Metric.ball x r) := Iff.rfl

theorem singleton_mem_vietorisRipsLt (hr : 0 < r) (x : X) : ({x} : Finset X) ∈ vietorisRipsLt X r :=
  ⟨Finset.singleton_nonempty x, by simpa using hr⟩

theorem singleton_mem_vietorisRipsLe (hr : 0 ≤ r) (x : X) : ({x} : Finset X) ∈ vietorisRipsLe X r :=
  ⟨Finset.singleton_nonempty x, by simpa using hr⟩

theorem singleton_mem_cechLt (hr : 0 < r) (x : X) : ({x} : Finset X) ∈ cechLt X r :=
  ⟨Finset.singleton_nonempty x, x, by simpa using hr⟩

theorem singleton_mem_cechLe (hr : 0 < r) (x : X) : ({x} : Finset X) ∈ cechLe X r :=
  ⟨Finset.singleton_nonempty x, x, by simpa using subset_closure (Metric.mem_ball_self hr)⟩

/-- The faces of `VR_<(X; r)` have diameter at most `r`. -/
theorem dist_le_of_mem_vietorisRipsLt {σ : Finset X} (hσ : σ ∈ vietorisRipsLt X r) :
    ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r :=
  fun x hx y hy => (hσ.2 x hx y hy).le

/-- The faces of `Č_≤(X; r)`, and hence of `Č_<(X; r)`, have diameter at most `2r`. -/
theorem dist_le_of_mem_cechLe {σ : Finset X} (hσ : σ ∈ cechLe X r) :
    ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 2 * r := by
  obtain ⟨-, z, hz⟩ := hσ
  intro x hx y hy
  have hzx : dist z x ≤ r := by
    simpa using Metric.closure_ball_subset_closedBall (hz x hx)
  have hzy : dist z y ≤ r := by
    simpa using Metric.closure_ball_subset_closedBall (hz y hy)
  linarith [dist_triangle_left x y z]

theorem cechLt_le_cechLe : cechLt X r ≤ cechLe X r :=
  fun _ ⟨hσ, z, hz⟩ => ⟨hσ, z, fun x hx => subset_closure (hz x hx)⟩

theorem dist_le_of_mem_cechLt {σ : Finset X} (hσ : σ ∈ cechLt X r) :
    ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 2 * r :=
  dist_le_of_mem_cechLe (cechLt_le_cechLe hσ)

/-- `VR^m_≤(X; r)` is the metric thickening `MetricThickening X r` of laws with support diameter
at most `r`. -/
def vietorisRipsLeIsometryEquiv : ComplexThickening (vietorisRipsLe X r) ≃ᵢ MetricThickening X r
    where
  toFun μ := ⟨μ.1, μ.2.2⟩
  invFun μ := ⟨μ.toFiniteProbability, μ.support_nonempty, μ.dist_le⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

/-- `VR^m_<(X; r)` is empty for `r ≤ 0`; in particular `VR^m_<(X; 0) = ∅`. -/
theorem isEmpty_vietorisRipsLt (hr : r ≤ 0) : IsEmpty (ComplexThickening (vietorisRipsLt X r)) := by
  refine ⟨fun μ => ?_⟩
  obtain ⟨x, hx⟩ := μ.1.support_nonempty
  have h := μ.2.2 x hx x hx
  rw [dist_self] at h
  exact absurd hr (not_le.mpr h)

/-- A law of `VR^m_≤(X; 0)` is the Dirac mass at any point of its support. -/
theorem eq_dirac_of_vietorisRipsLe_zero (μ : ComplexThickening (vietorisRipsLe X 0)) {x : X}
    (hx : x ∈ μ.1.weights.support) :
    μ = ComplexThickening.dirac (singleton_mem_vietorisRipsLe le_rfl x) := by
  have hsupp : μ.1.weights.support = {x} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => dist_le_zero.mp (μ.2.2 y hy x hx)⟩
  apply Subtype.ext
  have h := (Convexity.StdSimplex.support_weights_eq_singleton (w := μ.1.toStdSimplex)).mp hsupp
  change μ.1 = ⟨Convexity.StdSimplex.single x⟩
  rw [← h]

/-- `VR^m_≤(X; 0)` is `X` as a metric space, through the Dirac embedding. -/
def vietorisRipsLeZeroIsometryEquiv : X ≃ᵢ ComplexThickening (vietorisRipsLe X 0) where
  toFun := ComplexThickening.diracMap (singleton_mem_vietorisRipsLe le_rfl)
  invFun μ := μ.1.support_nonempty.choose
  left_inv x := by
    have h := (ComplexThickening.diracMap (singleton_mem_vietorisRipsLe (X := X) le_rfl)
      x).1.support_nonempty.choose_spec
    change _ ∈ (FiniteProbability.dirac x).weights.support at h
    rw [FiniteProbability.support_dirac] at h
    exact Finset.mem_singleton.mp h
  right_inv μ := (eq_dirac_of_vietorisRipsLe_zero μ μ.1.support_nonempty.choose_spec).symm
  isometry_toFun := ComplexThickening.isometry_diracMap _

end Complexes

section SimplicialComplexes

/-! The complexes above as Mathlib's `AbstractSimplicialComplex`, which contains every vertex.
`vietorisRipsLtComplex X hr` has the faces of the vendored `vietorisRipsComplex X r hr`. -/

variable {X : Type*} [MetricSpace X]

/-- `VR_<(X; r)` for `r > 0`, as a simplicial complex containing every vertex. -/
def vietorisRipsLtComplex (X : Type*) [MetricSpace X] {r : ℝ} (hr : 0 < r) :
    AbstractSimplicialComplex X :=
  { toPreAbstractSimplicialComplex := vietorisRipsLt X r
    singleton_mem := singleton_mem_vietorisRipsLt hr }

/-- `VR_≤(X; r)` for `r ≥ 0`, as a simplicial complex containing every vertex. -/
def vietorisRipsLeComplex (X : Type*) [MetricSpace X] {r : ℝ} (hr : 0 ≤ r) :
    AbstractSimplicialComplex X :=
  { toPreAbstractSimplicialComplex := vietorisRipsLe X r
    singleton_mem := singleton_mem_vietorisRipsLe hr }

theorem mem_vietorisRipsLtComplex {r : ℝ} {hr : 0 < r} {σ : Finset X} :
    σ ∈ vietorisRipsLtComplex X hr ↔ σ ∈ vietorisRipsLt X r := Iff.rfl

theorem mem_vietorisRipsLeComplex {r : ℝ} {hr : 0 ≤ r} {σ : Finset X} :
    σ ∈ vietorisRipsLeComplex X hr ↔ σ ∈ vietorisRipsLe X r := Iff.rfl

/-- The pair `{x, y}` is an edge of `VR_<(X; r)` when `d(x, y) < r`. -/
theorem exists_mem_vietorisRipsLtComplex {r : ℝ} (hr : 0 < r) {x y : X} (h : dist x y < r) :
    ∃ σ ∈ vietorisRipsLtComplex X hr, x ∈ σ ∧ y ∈ σ := by
  classical
  refine ⟨{x, y}, ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩, by simp, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | simpa using hr | exact h | (rw [dist_comm]; exact h)

/-- The pair `{x, y}` is an edge of `VR_≤(X; r)` when `d(x, y) < r`. -/
theorem exists_mem_vietorisRipsLeComplex {r : ℝ} (hr : 0 < r) {x y : X} (h : dist x y < r) :
    ∃ σ ∈ vietorisRipsLeComplex X hr.le, x ∈ σ ∧ y ∈ σ := by
  obtain ⟨σ, hσ, hx, hy⟩ := exists_mem_vietorisRipsLtComplex hr h
  exact ⟨σ, ⟨hσ.1, fun a ha b hb => (hσ.2 a ha b hb).le⟩, hx, hy⟩

/-- `Č_<(X; r)` for `r > 0`, as a simplicial complex containing every vertex. -/
def cechLtComplex (X : Type*) [MetricSpace X] {r : ℝ} (hr : 0 < r) :
    AbstractSimplicialComplex X :=
  { toPreAbstractSimplicialComplex := cechLt X r
    singleton_mem := singleton_mem_cechLt hr }

/-- `Č_≤(X; r)` for `r > 0`, as a simplicial complex containing every vertex. -/
def cechLeComplex (X : Type*) [MetricSpace X] {r : ℝ} (hr : 0 < r) :
    AbstractSimplicialComplex X :=
  { toPreAbstractSimplicialComplex := cechLe X r
    singleton_mem := singleton_mem_cechLe hr }

end SimplicialComplexes

end TopComb
