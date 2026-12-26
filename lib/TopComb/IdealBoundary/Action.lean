module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TopComb.IdealBoundary.ConeTopology
import Mathlib.Tactic.Linarith

/-!
# Isometries and the ideal boundary

An isometric embedding `i : X → Y` of metric spaces maps rays to rays and asymptotic rays to
asymptotic rays, and so it induces a map `mapIdeal hi : IdealBoundary X → IdealBoundary Y`.

* `idealRay_mapIdeal`, `isClosedEmbedding_mapIdeal`: for complete CAT(0) spaces this map is
  compatible with the rays from a point, and it is a closed embedding for the cone topology.
* `Bordification.map`, `Bordification.isClosedEmbedding_map`: the same for the spaces with their
  ideal boundary.
* `idealBoundaryCongr`, `Bordification.congr`: the homeomorphisms given by an isometry onto.
* A group `G` that acts on `X` by isometries acts on `IdealBoundary X` (instance), by
  homeomorphisms; it is continuous if `G` is a topological group that acts continuously on
  `X`.
* `busemannCocycle_smul`: the Busemann cocycle is invariant.
* `busemannCharacter ξ w`: **the elements `g` that fix a point `ξ` at infinity change the Busemann
  functions of `ξ` by a constant**, and this constant is a homomorphism from the stabilizer of `ξ`
  to `ℝ`; its kernel consists of the elements that preserve every horosphere
  (`mem_ker_busemannCharacter_iff`).

Compare Section II.8 of M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999).
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces Topology
open scoped NNReal

namespace TopComb.IdealBoundary

/-! ### Isometric embeddings -/

section Map

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {i : X → Y} {j : Y → Z}

/-- The map of the ideal boundaries that is induced by an isometric embedding. -/
def mapIdeal (hi : Isometry i) : IdealBoundary X → IdealBoundary Y :=
  Quotient.map' (fun γ => ⟨i ∘ γ.1, hi.comp γ.2⟩)
    fun _ _ h => (atBoundedDist_comp_isometry hi).2 h

@[simp]
theorem mapIdeal_rayEnd (hi : Isometry i) {γ : ℝ≥0 → X} (hγ : Isometry γ) :
    mapIdeal hi (rayEnd hγ) = rayEnd (hi.comp hγ) := rfl

theorem mapIdeal_mapIdeal (hi : Isometry i) (hj : Isometry j) (ξ : IdealBoundary X) :
    mapIdeal hj (mapIdeal hi ξ) = mapIdeal (hj.comp hi) ξ := by
  induction ξ using Quotient.inductionOn with
  | h γ => rfl

theorem mapIdeal_id (ξ : IdealBoundary X) : mapIdeal isometry_id ξ = ξ := by
  induction ξ using Quotient.inductionOn with
  | h γ => rfl

theorem mapIdeal_injective (hi : Isometry i) : Function.Injective (mapIdeal hi) := by
  intro ξ η h
  induction ξ using Quotient.inductionOn with
  | h γ =>
    induction η using Quotient.inductionOn with
    | h σ => exact Quotient.sound ((atBoundedDist_comp_isometry hi).1 (Quotient.exact h))

/-- The map of the bordifications that is induced by an isometric embedding. -/
def Bordification.map (hi : Isometry i) : Bordification X → Bordification Y
  | point x => point (i x)
  | ideal ξ => ideal (mapIdeal hi ξ)

@[simp]
theorem Bordification.map_point (hi : Isometry i) (x : X) : map hi (point x) = point (i x) := rfl

@[simp]
theorem Bordification.map_ideal (hi : Isometry i) (ξ : IdealBoundary X) :
    map hi (ideal ξ) = ideal (mapIdeal hi ξ) := rfl

theorem Bordification.map_injective (hi : Isometry i) : Function.Injective (map hi) := by
  intro z z' h
  cases z <;> cases z' <;> simp only [map_point, map_ideal, point.injEq, ideal.injEq,
    reduceCtorEq] at h ⊢
  · exact hi.injective h
  · exact mapIdeal_injective hi h

variable [IsCATZeroSpace X] [IsCATZeroSpace Y]

theorem stoppedGeodesic_map (hi : Isometry i) (p x : X) (t : ℝ≥0) :
    stoppedGeodesic (i p) (i x) t = i (stoppedGeodesic p x t) := by
  rcases le_total (t : ℝ) (dist p x) with h | h
  · refine (eq_stoppedGeodesic ?_ ?_).symm
    · rw [hi.dist_eq, dist_left_stoppedGeodesic]
      exact min_le_left _ _
    · rw [hi.dist_eq, hi.dist_eq, dist_comm x, dist_stoppedGeodesic_right, min_eq_left h,
        dist_comm p]
  · rw [stoppedGeodesic_of_le h, stoppedGeodesic_of_le (by rwa [hi.dist_eq])]

variable [CompleteSpace X] [CompleteSpace Y]

/-- An isometric embedding carries the ray from `p` to `ξ` to the ray from `i p` to the image of
`ξ`. -/
theorem idealRay_mapIdeal (hi : Isometry i) (p : X) (ξ : IdealBoundary X) :
    idealRay (i p) (mapIdeal hi ξ) = i ∘ idealRay p ξ := by
  have h := idealRay_rayEnd (hi.comp (isometry_idealRay p ξ))
  rw [← mapIdeal_rayEnd hi (isometry_idealRay p ξ), rayEnd_idealRay] at h
  simpa using h

namespace Bordification

theorem geodesicTo_map (hi : Isometry i) (p : X) (z : Bordification X) (t : ℝ≥0) :
    geodesicTo (i p) (map hi z) t = i (geodesicTo p z t) := by
  cases z with
  | point x => exact stoppedGeodesic_map hi p x t
  | ideal ξ => exact congrFun (idealRay_mapIdeal hi p ξ) t

/-- The Busemann cocycle is invariant under isometric embeddings. -/
theorem busemannCocycle_map (hi : Isometry i) (z : Bordification X) (v w : X) :
    busemannCocycle (map hi z) (i v) (i w) = busemannCocycle z v w := by
  cases z with
  | point x => simp [hi.dist_eq]
  | ideal ξ =>
    rw [map_ideal, busemannCocycle_ideal, idealRay_mapIdeal, busemann_comp_isometry hi,
      busemannCocycle_ideal]

theorem isInducing_map (hi : Isometry i) : IsInducing (map hi) := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨p⟩⟩
  · have : IsEmpty (Bordification X) := ⟨fun z => h.false (by
      cases z with
      | point x => exact x
      | ideal ξ => exact (Quotient.out ξ).1 0)⟩
    exact (IsEmbedding.of_subsingleton _).isInducing
  · have h1 : geodesicTo (i p) ∘ map hi = (fun f : ℝ≥0 → X => i ∘ f) ∘ geodesicTo p := by
      funext z t
      exact geodesicTo_map hi p z t
    have h2 : IsInducing (fun f : ℝ≥0 → X => i ∘ f) :=
      .piMap (f := fun _ => i) fun _ => hi.isUniformInducing.isInducing
    have h3 := h2.comp (isInducing_geodesicTo p)
    rw [← h1] at h3
    exact (isInducing_geodesicTo (i p)).of_comp_iff.1 h3

/-- A point of the bordification of `Y` is in the image of that of `X` if the geodesic to it from a
point of the image of `X` stays in the image of `X`. -/
theorem range_map (hi : Isometry i) (p : X) :
    range (map hi) = ⋂ t : ℝ≥0, (fun z => geodesicTo (i p) z t) ⁻¹' range i := by
  ext z
  simp only [mem_iInter, mem_preimage]
  constructor
  · rintro ⟨w, rfl⟩ t
    exact ⟨_, (geodesicTo_map hi p w t).symm⟩
  · intro h
    choose σ hσ using h
    cases z with
    | point y =>
      refine ⟨point (σ (nndist (i p) y)), ?_⟩
      rw [map_point, hσ, geodesicTo_point, stoppedGeodesic_of_le (by simp)]
    | ideal ξ =>
      have h1 : i ∘ σ = idealRay (i p) ξ := funext hσ
      have h2 : Isometry σ := by
        have h3 := isometry_idealRay (i p) ξ
        rw [← h1] at h3
        exact Isometry.of_dist_eq fun s t => by rw [← hi.dist_eq]; exact h3.dist_eq s t
      refine ⟨ideal (rayEnd h2), ?_⟩
      rw [map_ideal, mapIdeal_rayEnd]
      conv_rhs => rw [← rayEnd_idealRay (i p) ξ]
      congr 1
      exact (rayEnd_eq_iff _ _).2 (h1 ▸ .refl _)

/-- **An isometric embedding of Hadamard spaces extends to a closed embedding of the spaces with
their ideal boundaries.** -/
theorem isClosedEmbedding_map (hi : Isometry i) : IsClosedEmbedding (map hi) := by
  refine ⟨⟨isInducing_map hi, map_injective hi⟩, ?_⟩
  rcases isEmpty_or_nonempty X with h | ⟨⟨p⟩⟩
  · have : IsEmpty (Bordification X) := ⟨fun z => h.false (by
      cases z with
      | point x => exact x
      | ideal ξ => exact (Quotient.out ξ).1 0)⟩
    rw [range_eq_empty]
    exact isClosed_empty
  · rw [range_map hi p]
    exact isClosed_iInter fun t =>
      hi.isClosedEmbedding.isClosed_range.preimage (continuous_geodesicTo (i p) t)

/-- The homeomorphism of the bordifications that is induced by an isometry onto. -/
def congr (e : X ≃ᵢ Y) : Bordification X ≃ₜ Bordification Y where
  toFun := map e.isometry
  invFun := map e.symm.isometry
  left_inv z := by
    cases z with
    | point x => simp
    | ideal ξ =>
      induction ξ using Quotient.inductionOn with
      | h γ => exact congrArg ideal (congrArg (Quotient.mk _) (Subtype.ext (by
          funext t; exact e.symm_apply_apply _)))
  right_inv z := by
    cases z with
    | point x => simp
    | ideal ξ =>
      induction ξ using Quotient.inductionOn with
      | h γ => exact congrArg ideal (congrArg (Quotient.mk _) (Subtype.ext (by
          funext t; exact e.apply_symm_apply _)))
  continuous_toFun := (isInducing_map _).continuous
  continuous_invFun := (isInducing_map _).continuous

@[simp]
theorem congr_apply (e : X ≃ᵢ Y) (z : Bordification X) : congr e z = map e.isometry z := rfl

end Bordification

open Bordification

/-- **An isometric embedding of Hadamard spaces induces a closed embedding of the ideal
boundaries.** -/
theorem isClosedEmbedding_mapIdeal (hi : Isometry i) : IsClosedEmbedding (mapIdeal hi) :=
  isClosedEmbedding_ideal.of_comp_iff.1
    ((isClosedEmbedding_map hi).comp isClosedEmbedding_ideal)

/-- The homeomorphism of the ideal boundaries that is induced by an isometry onto. -/
def idealBoundaryCongr (e : X ≃ᵢ Y) : IdealBoundary X ≃ₜ IdealBoundary Y where
  toFun := mapIdeal e.isometry
  invFun := mapIdeal e.symm.isometry
  left_inv ξ := ideal_injective ((Bordification.congr e).left_inv (ideal ξ))
  right_inv ξ := ideal_injective ((Bordification.congr e).right_inv (ideal ξ))
  continuous_toFun := (isClosedEmbedding_mapIdeal _).continuous
  continuous_invFun := (isClosedEmbedding_mapIdeal _).continuous

@[simp]
theorem idealBoundaryCongr_apply (e : X ≃ᵢ Y) (ξ : IdealBoundary X) :
    idealBoundaryCongr e ξ = mapIdeal e.isometry ξ := rfl

end Map

/-! ### Group actions -/

section Action

open Bordification

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- A group of isometries acts on the ideal boundary. -/
instance : MulAction G (IdealBoundary X) where
  smul g := mapIdeal (isometry_smul X g)
  one_smul ξ := by
    induction ξ using Quotient.inductionOn with
    | h γ => exact congrArg (Quotient.mk _) (Subtype.ext (by funext t; exact one_smul G _))
  mul_smul g h ξ := by
    induction ξ using Quotient.inductionOn with
    | h γ => exact congrArg (Quotient.mk _) (Subtype.ext (by funext t; exact mul_smul g h _))

theorem smul_eq_mapIdeal (g : G) (ξ : IdealBoundary X) :
    g • ξ = mapIdeal (isometry_smul X g) ξ := rfl

theorem smul_rayEnd (g : G) {γ : ℝ≥0 → X} (hγ : Isometry γ) :
    g • rayEnd hγ = rayEnd ((isometry_smul X g).comp hγ) := rfl

variable [IsCATZeroSpace X] [CompleteSpace X]

theorem idealRay_smul (g : G) (p : X) (ξ : IdealBoundary X) (t : ℝ≥0) :
    idealRay (g • p) (g • ξ) t = g • idealRay p ξ t :=
  congrFun (idealRay_mapIdeal (isometry_smul X g) p ξ) t

/-- Every isometry acts on the ideal boundary as a homeomorphism. -/
instance : ContinuousConstSMul G (IdealBoundary X) :=
  ⟨fun g => (isClosedEmbedding_mapIdeal (isometry_smul X g)).continuous⟩

/-- The ray to a point at infinity depends continuously on both ends. -/
theorem continuous_idealRay_uncurry (t : ℝ≥0) :
    Continuous fun q : X × IdealBoundary X => idealRay q.1 q.2 t :=
  continuous_prod_of_continuous_lipschitzWith (fun q : X × IdealBoundary X => idealRay q.1 q.2 t) 1
    (fun p => continuous_idealRay p t) fun ξ => LipschitzWith.of_dist_le_mul fun p q => by
      simpa using dist_idealRay_le p q ξ t

/-- **A topological group that acts continuously by isometries on a Hadamard space acts continuously
on the ideal boundary.** -/
instance [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] :
    ContinuousSMul G (IdealBoundary X) := by
  refine ⟨?_⟩
  rcases isEmpty_or_nonempty X with h | ⟨⟨p⟩⟩
  · have : IsEmpty (IdealBoundary X) := ⟨fun ξ => h.false ((Quotient.out ξ).1 0)⟩
    exact continuous_of_const fun q => (this.false q.2).elim
  · refine (isEmbedding_idealRay p).continuous_iff.2 (continuous_pi fun t => ?_)
    have h1 (q : G × IdealBoundary X) :
        idealRay p (q.1 • q.2) t = q.1 • idealRay (q.1⁻¹ • p) q.2 t := by
      rw [← idealRay_smul, smul_inv_smul]
    simp only [Function.comp_def, h1]
    exact continuous_fst.smul ((continuous_idealRay_uncurry t).comp
      ((continuous_fst.inv.smul continuous_const).prodMk continuous_snd))

/-- The Busemann cocycle is invariant under isometries. -/
theorem busemannCocycle_smul (g : G) (ξ : IdealBoundary X) (v w : X) :
    busemannCocycle (ideal (g • ξ)) (g • v) (g • w) = busemannCocycle (ideal ξ) v w :=
  busemannCocycle_map (isometry_smul X g) (ideal ξ) v w

/-! ### Isometries that fix a point at infinity -/

variable {ξ : IdealBoundary X}

/-- An isometry that fixes a point at infinity changes its Busemann functions by a constant. -/
theorem busemannCocycle_smul_left {g : G} (hg : g • ξ = ξ) (v w : X) :
    busemannCocycle (ideal ξ) (g • v) v = busemannCocycle (ideal ξ) (g • w) w := by
  have h1 := busemannCocycle_smul g ξ v w
  rw [hg] at h1
  have h2 := busemannCocycle_add (ideal ξ) (g • v) (g • w) v
  have h3 := busemannCocycle_add (ideal ξ) (g • w) w v
  linarith [busemannCocycle_neg (ideal ξ) w v]

variable (G ξ) in
/-- **The Busemann character** of a point `ξ` at infinity: the homomorphism from the stabilizer of
`ξ` to the real numbers that maps `g` to the constant `B(g • v) - B(v)`, where `B` is a Busemann
function of `ξ`. The constant does not depend on the point `v` (`busemannCharacter_eq`). -/
noncomputable def busemannCharacter (w : X) :
    MulAction.stabilizer G ξ →* Multiplicative ℝ where
  toFun g := .ofAdd (busemannCocycle (ideal ξ) (g • w) w)
  map_one' := by simp
  map_mul' g h := by
    rw [← ofAdd_add]
    congr 1
    rw [mul_smul, ← busemannCocycle_add (ideal ξ) (g • h • w) (h • w) w]
    congr 1
    exact busemannCocycle_smul_left (g := (g : G)) g.2 (h • w) w

theorem busemannCharacter_eq (w v : X) (g : MulAction.stabilizer G ξ) :
    (busemannCharacter G ξ w g).toAdd = busemannCocycle (ideal ξ) (g • v) v :=
  busemannCocycle_smul_left (g := (g : G)) g.2 w v

/-- The Busemann functions of `ξ` under the elements that fix `ξ`. -/
theorem busemann_smul_eq_add {γ : ℝ≥0 → X} (hγ : Isometry γ) (w v : X)
    (g : MulAction.stabilizer G (rayEnd hγ)) :
    busemann γ (g • v) = busemann γ v + (busemannCharacter G (rayEnd hγ) w g).toAdd := by
  rw [busemannCharacter_eq w v g, busemannCocycle_rayEnd]
  ring

/-- The kernel of the Busemann character consists of the elements that preserve every
horosphere. -/
theorem mem_ker_busemannCharacter_iff {γ : ℝ≥0 → X} (hγ : Isometry γ) (w : X)
    (g : MulAction.stabilizer G (rayEnd hγ)) :
    g ∈ (busemannCharacter G (rayEnd hγ) w).ker ↔
      ∀ (r : ℝ) (v : X), v ∈ horosphere γ r → g • v ∈ horosphere γ r := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h r v hv
    rw [mem_horosphere, busemann_smul_eq_add hγ w, h, toAdd_one, add_zero]
    exact hv
  · intro h
    have h1 := mem_horosphere.1 (h _ w rfl)
    rw [busemann_smul_eq_add hγ w] at h1
    exact Multiplicative.toAdd.injective (by rw [toAdd_one]; linarith)

end Action

end TopComb.IdealBoundary
