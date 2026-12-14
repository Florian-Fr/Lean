module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

/-!
# Geodesic motion planning: definitions

Definitions 1.1, 1.2 and 1.4–1.8 of the paper (free path space, motion planning rules,
geodesics, the space `GX` of geodesics with the sup metric, geodesic motion planning rules,
geodesic complexity), the cut locus of Definition 2.9, and the embedded simplices of Section 2.1
with their relative interiors (Definition 2.2) and faces (hypothesis (c)(i) of Theorem 2.1).

The standard simplex `Δ i` is Mathlib's `stdSimplex ℝ (Fin (i + 1))`, which is deprecated at
the pinned Mathlib in favour of a structure `StdSimplex`; the deprecation linter is switched
off where its lemmas are used.
-/

open Set Function Topology unitInterval

namespace GeodesicComplexity

section Paths

variable (X : Type*) [TopologicalSpace X]

/-- **Definition 1.1.** The free path space `PX = C([0,1], X)` with the compact-open topology
(for a metric space `X` this is the topology of the sup metric). -/
abbrev PX := C(I, X)

variable {X}

/-- **Definition 1.1.** The projection `PX → X × X`, `γ ↦ (γ 0, γ 1)`. -/
def pathEnds (γ : C(I, X)) : X × X := (γ 0, γ 1)

@[simp] lemma pathEnds_apply (γ : C(I, X)) : pathEnds γ = (γ 0, γ 1) := rfl

lemma continuous_pathEnds : Continuous (pathEnds : C(I, X) → X × X) :=
  (continuous_eval_const 0).prodMk (continuous_eval_const 1)

variable (X) in
/-- **Definition 1.2.** A motion planning rule on `U ⊆ X × X`: a continuous map `σ : U → PX`
with `π ∘ σ = id`. -/
structure MotionPlanningRule (U : Set (X × X)) where
  /-- The path chosen for each pair of endpoints. -/
  toFun : U → C(I, X)
  continuous_toFun : Continuous toFun
  pathEnds_toFun : ∀ u, pathEnds (toFun u) = u

end Paths

section Geodesics

variable {X : Type*} [MetricSpace X]

/-- **Definition 1.4.** A path `γ` is a geodesic if there is `c : ℝ` with
`d(γ t, γ t') = c |t - t'|` for all `t, t'`. -/
def IsGeodesic (γ : C(I, X)) : Prop :=
  ∃ c : ℝ, ∀ t t' : I, dist (γ t) (γ t') = c * |(t : ℝ) - t'|

variable (X) in
/-- **Definitions 1.5 and 1.6.** The space `GX ⊆ PX` of geodesics, with the metric
`d(f, g) = sup_t d(f t, g t)` induced from `C([0,1], X)` (see `GX.dist_eq_iSup`). -/
abbrev GX := {γ : C(I, X) // IsGeodesic γ}

/-- **Definition 1.6.** The metric of `GX` is the sup metric. -/
lemma GX.dist_eq_iSup (f g : GX X) : dist f g = ⨆ t, dist (f.1 t) (g.1 t) := by
  rw [Subtype.dist_eq, ContinuousMap.dist_eq_iSup]

/-- **Definition 1.5.** The projection `π_GX : GX → X × X`, `γ ↦ (γ 0, γ 1)`. -/
def π (γ : GX X) : X × X := pathEnds γ.1

lemma π_apply (γ : GX X) : π γ = (γ.1 0, γ.1 1) := rfl

lemma continuous_π : Continuous (π : GX X → X × X) :=
  continuous_pathEnds.comp continuous_subtype_val

variable (X) in
/-- **Definition 1.7.** A geodesic motion planning rule (GMPR) on `E ⊆ X × X`: a continuous map
`σ : E → GX` with `π_GX ∘ σ = id`. -/
structure GMPR (E : Set (X × X)) where
  /-- The geodesic chosen for each pair of endpoints. -/
  toFun : E → GX X
  continuous_toFun : Continuous toFun
  π_toFun : ∀ e, π (toFun e) = e

namespace GMPR

variable {E E' : Set (X × X)}

instance : FunLike (GMPR X E) E (GX X) where
  coe := toFun
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    congr

@[ext] lemma ext {Γ Γ' : GMPR X E} (h : ∀ e, Γ e = Γ' e) : Γ = Γ' := DFunLike.ext _ _ h

@[continuity, fun_prop] lemma continuous (Γ : GMPR X E) : Continuous Γ := Γ.continuous_toFun

@[simp] lemma π_apply (Γ : GMPR X E) (e : E) : π (Γ e) = e := Γ.π_toFun e

/-- **Definition 1.7.** A set `𝒢` of geodesics extends to the GMPR `Γ` if `Γ (π G) = G` for
all `G ∈ 𝒢`. -/
def Extends (Γ : GMPR X E) (𝒢 : Set (GX X)) : Prop :=
  ∀ G ∈ 𝒢, ∃ h : π G ∈ E, Γ ⟨π G, h⟩ = G

lemma extends_singleton_iff (Γ : GMPR X E) (G : GX X) :
    Γ.Extends {G} ↔ ∃ h : π G ∈ E, Γ ⟨π G, h⟩ = G := by
  simp [Extends]

/-- A GMPR restricts to subsets. -/
def restrict (Γ : GMPR X E) (h : E' ⊆ E) : GMPR X E' where
  toFun e := Γ ⟨e, h e.2⟩
  continuous_toFun := Γ.continuous.comp (continuous_inclusion h)
  π_toFun e := Γ.π_apply ⟨e, h e.2⟩

@[simp] lemma restrict_apply (Γ : GMPR X E) (h : E' ⊆ E) (e : E') :
    Γ.restrict h e = Γ ⟨e, h e.2⟩ := rfl

lemma range_restrict_subset (Γ : GMPR X E) (h : E' ⊆ E) : range (Γ.restrict h) ⊆ range Γ := by
  rintro _ ⟨e, rfl⟩
  exact ⟨_, rfl⟩

end GMPR

/-- A family of sets `E i` is a partition: the sets are pairwise disjoint and cover everything.
(Empty parts are allowed.) -/
def IsPartition {α ι : Type*} (E : ι → Set α) : Prop :=
  Pairwise (Disjoint on E) ∧ ⋃ i, E i = univ

variable (X) in
/-- **Definition 1.8.** The geodesic complexity `GC(X)`: the least `k` such that `X × X` is the
disjoint union of `k + 1` locally compact sets `E₀, …, E_k`, each with a GMPR (`⊤` if there is
no such `k`). -/
noncomputable def GC : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ E : Fin (k + 1) → Set (X × X), IsPartition E ∧
    (∀ i, LocallyCompactSpace (E i)) ∧ ∀ i, Nonempty (GMPR X (E i))), (k : ℕ∞)

/-- **Definition 2.9.** The cut locus of `p`: the points `q` joined to `p` by two distinct
geodesics. -/
def cutLocus (p : X) : Set X :=
  {q | ∃ γ γ' : GX X, γ ≠ γ' ∧ π γ = (p, q) ∧ π γ' = (p, q)}

variable (X) in
/-- **Definition 2.9.** The total cut locus `{(p, q) ∈ X × X | q ∈ cutLocus p}`. -/
def totalCutLocus : Set (X × X) := {x | x.2 ∈ cutLocus x.1}

end Geodesics

/-! ### Embedded simplices -/

-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false in
/-- The standard simplex `Δ_i = {t ∈ ℝ^{i+1} | t ≥ 0, ∑ t = 1}`, Mathlib's `stdSimplex`. -/
abbrev Δ (i : ℕ) : Set (Fin (i + 1) → ℝ) := stdSimplex ℝ (Fin (i + 1))

-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false in
lemma mem_Δ {i : ℕ} {t : Fin (i + 1) → ℝ} : t ∈ Δ i ↔ (∀ j, 0 ≤ t j) ∧ ∑ j, t j = 1 := Iff.rfl

/-- An embedding `Δ_i ↪ X × X` of the `i`-dimensional simplex. -/
structure EmbSimplex (X : Type*) [TopologicalSpace X] (i : ℕ) where
  /-- The underlying map. -/
  toFun : Δ i → X × X
  isEmbedding : IsEmbedding toFun

namespace EmbSimplex

variable {X : Type*} [TopologicalSpace X] {i : ℕ}

instance : FunLike (EmbSimplex X i) (Δ i) (X × X) where
  coe := toFun
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    congr

lemma isEmbedding_coe (F : EmbSimplex X i) : IsEmbedding F := F.isEmbedding

@[continuity, fun_prop] lemma continuous (F : EmbSimplex X i) : Continuous F :=
  F.isEmbedding.continuous

end EmbSimplex

/-- The open simplex: the points of `Δ_i` with all coordinates positive. -/
def openSimplex (i : ℕ) : Set (Δ i) := {t | ∀ j, 0 < t.1 j}

/-- **Definition 2.2** for an embedded simplex: `relint F = F (relint Δ_i)`, where the relative
interior of `Δ_i` is the set of its points with all coordinates positive. -/
def relint {X : Type*} [TopologicalSpace X] {i : ℕ} (F : EmbSimplex X i) : Set (X × X) :=
  F '' openSimplex i

/-- The face inclusion `Δ_i → Δ_{i+1}` that inserts a zero coordinate at position `j`. -/
def faceMap {i : ℕ} (j : Fin (i + 2)) (t : Δ i) : Δ (i + 1) :=
  ⟨Fin.insertNth j 0 t.1, by
    refine ⟨fun a => ?_, ?_⟩
    · rcases j.eq_self_or_eq_succAbove a with rfl | ⟨a, rfl⟩
      · simp
      · simpa using t.2.1 a
    · rw [Fin.sum_univ_succAbove _ j]
      simpa using t.2.2⟩

@[simp] lemma faceMap_apply_same {i : ℕ} (j : Fin (i + 2)) (t : Δ i) : (faceMap j t).1 j = 0 := by
  simp [faceMap]

@[simp] lemma faceMap_apply_succAbove {i : ℕ} (j : Fin (i + 2)) (t : Δ i) (a : Fin (i + 1)) :
    (faceMap j t).1 (j.succAbove a) = t.1 a := by
  simp [faceMap]

/-- The affine map `Δ_i → Δ_{i+1}` that sends the vertex `b` to the vertex `v b`: the `a`-th
coordinate of the image of `t` is `∑_{v b = a} t_b`. -/
def vertexMap {i : ℕ} (v : Fin (i + 1) → Fin (i + 2)) (t : Δ i) : Δ (i + 1) :=
  ⟨fun a => ∑ b with v b = a, t.1 b, by
    refine ⟨fun a => Finset.sum_nonneg fun b _ => t.2.1 b, ?_⟩
    rw [Finset.sum_fiberwise]
    exact t.2.2⟩

/-- `faceMap j` is the map of the vertex map `j.succAbove`. -/
lemma vertexMap_succAbove {i : ℕ} (j : Fin (i + 2)) (t : Δ i) :
    vertexMap j.succAbove t = faceMap j t := by
  refine Subtype.ext (funext fun a => ?_)
  rcases j.eq_self_or_eq_succAbove a with rfl | ⟨c, rfl⟩
  · simp [vertexMap, Fin.succAbove_ne]
  · simp [vertexMap, Finset.filter_eq']

/-- Hypothesis (c)(i) of Theorem 2.1: `F` is a face of `F'`, that is, `F` is the restriction of
`F'` to a face of `Δ_{i+1}`, identified with `Δ_i` by any injective map of the vertices. -/
def IsFace {X : Type*} [TopologicalSpace X] {i : ℕ} (F : EmbSimplex X i)
    (F' : EmbSimplex X (i + 1)) : Prop :=
  ∃ v : Fin (i + 1) → Fin (i + 2), Injective v ∧ ∀ t, F t = F' (vertexMap v t)

/-- The restriction to the facet `t_j = 0`, with the vertex order preserved, is a face. -/
lemma IsFace.of_faceMap {X : Type*} [TopologicalSpace X] {i : ℕ} {F : EmbSimplex X i}
    {F' : EmbSimplex X (i + 1)} (j : Fin (i + 2)) (h : ∀ t, F t = F' (faceMap j t)) :
    IsFace F F' :=
  ⟨j.succAbove, Fin.succAbove_right_injective, fun t => by rw [vertexMap_succAbove, h]⟩

section Lemmas

variable {X : Type*} [TopologicalSpace X] {i : ℕ}

/-- The barycenter of `Δ_i` lies in the open simplex. -/
noncomputable def barycenter (i : ℕ) : Δ i :=
  ⟨fun _ => ((i : ℝ) + 1)⁻¹, by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp⟩

lemma barycenter_mem_openSimplex (i : ℕ) : barycenter i ∈ openSimplex i :=
  fun _ => by simp only [barycenter]; positivity

/-- Every point of `Δ_i` is a limit of points of the open simplex. -/
lemma closure_openSimplex (i : ℕ) : closure (openSimplex i) = univ := by
  refine eq_univ_of_forall fun t => ?_
  rw [closure_subtype]
  set b := (barycenter i).1
  have hlim : Filter.Tendsto (fun ε : ℝ => (1 - ε) • t.1 + ε • b) (𝓝[>] 0) (𝓝 t.1) := by
    have hc : Continuous (fun ε : ℝ => (1 - ε) • t.1 + ε • b) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  have hmem : (1 - ε) • t.1 + ε • b ∈ Δ i := by
    refine ⟨fun j => ?_, ?_⟩
    · have := t.2.1 j
      have hb : 0 ≤ b j := (barycenter_mem_openSimplex i j).le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hε.1, hε.2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, t.2.2, b, (barycenter i).2.2]
      ring
  refine ⟨⟨_, hmem⟩, fun j => ?_, rfl⟩
  have := t.2.1 j
  have hb : 0 < b j := barycenter_mem_openSimplex i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [hε.1, hε.2]

lemma relint_subset_range (F : EmbSimplex X i) : relint F ⊆ range F :=
  image_subset_range _ _

lemma relint_nonempty (F : EmbSimplex X i) : (relint F).Nonempty :=
  ⟨_, mem_image_of_mem _ (barycenter_mem_openSimplex i)⟩

/-- The image of `Δ_i` lies in the closure of the relative interior. -/
lemma range_subset_closure_relint (F : EmbSimplex X i) : range F ⊆ closure (relint F) := by
  rw [← image_univ, ← closure_openSimplex]
  exact image_closure_subset_closure_image F.continuous

lemma IsFace.range_subset {F : EmbSimplex X i} {F' : EmbSimplex X (i + 1)} (h : IsFace F F') :
    range F ⊆ range F' := by
  obtain ⟨v, -, hv⟩ := h
  rintro _ ⟨t, rfl⟩
  exact ⟨_, (hv t).symm⟩

/-- A face lies in the closure of the relative interior of the larger simplex. -/
lemma IsFace.range_subset_closure_relint {F : EmbSimplex X i} {F' : EmbSimplex X (i + 1)}
    (h : IsFace F F') : range F ⊆ closure (relint F') :=
  h.range_subset.trans (GeodesicComplexity.range_subset_closure_relint F')

lemma isCompact_range (F : EmbSimplex X i) : IsCompact (range F) :=
  _root_.isCompact_range F.continuous

lemma isClosed_range [T2Space X] (F : EmbSimplex X i) : IsClosed (range F) :=
  (isCompact_range F).isClosed

end Lemmas

end GeodesicComplexity
