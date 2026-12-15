module

public import TopComb.BorsukUlamBall
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import Mathlib.Data.Finsupp.Order

/-!
# Tucker's lemma for triangulated balls

Theorems 2.3.1 and 2.3.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003):
for a triangulation `T` of the ball `Bⁿ` that is antipodally symmetric on the boundary, there is
no simplicial map from `T` to the boundary complex `◇ⁿ⁻¹` of the crosspolytope that is antipodal
on the boundary (`not_exists_crossLabeling`), and every labeling of the vertices by
`±1, …, ±n` that is antipodal on the boundary has a complementary edge
(`exists_complementary_edge`).

A triangulation of `Bⁿ` antipodally symmetric on the boundary is a `BallTriangulation n V`: an
abstract simplicial complex `K` on `V` with a homeomorphism of its realization with the closed
unit ball, a subcomplex `boundary` whose realization is exactly the part sent to the unit sphere,
and a vertex map `ν` that maps boundary faces to boundary faces and realizes the antipodal map
`x ↦ -x` on the boundary sphere.

The proof is the book's derivation from the ball form (BU2b) of the Borsuk–Ulam theorem
(`TopComb.BorsukUlam.not_exists_odd_on_boundary`). The labels `±i` go to the vectors `±eᵢ`
(`labelVec`); extending linearly over each simplex gives a map `‖T‖ → ℝⁿ` (`labelMap`). On a face
without complementary labels, the coordinate of a label present on the face has the sign of that
label and is positive in absolute value, so the map has no zero; normalized, it is a map
`Bⁿ → Sⁿ⁻¹` antipodal on the boundary.
-/

@[expose] public section

noncomputable section

open Metric Set AbstractSimplicialComplex

attribute [local instance] Classical.decEq

namespace TopComb

/-- A triangulation of the closed unit ball `Bⁿ ⊆ ℝⁿ` that is antipodally symmetric on the
boundary: an abstract simplicial complex `K` with a homeomorphism `h` of its realization with
`Bⁿ`, a subcomplex `boundary` whose realization is the part of `‖K‖` sent to the sphere `Sⁿ⁻¹`,
and a vertex map `ν` of the boundary realizing the antipodal map. -/
structure BallTriangulation (n : ℕ) (V : Type*) where
  /-- The abstract simplicial complex. -/
  K : AbstractSimplicialComplex V
  /-- The homeomorphism of the realization with the closed unit ball. -/
  h : K.Realization ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  /-- The boundary subcomplex. -/
  boundary : PreAbstractSimplicialComplex V
  boundary_le : boundary ≤ K.toPreAbstractSimplicialComplex
  /-- A point lies on the sphere iff its support is a boundary face. -/
  norm_eq_one_iff : ∀ p : K.Realization,
    ‖(h p : EuclideanSpace ℝ (Fin n))‖ = 1 ↔ p.1.support ∈ boundary
  /-- The antipodal vertex map of the boundary. -/
  ν : V → V
  map_boundary : ∀ σ ∈ boundary, σ.image ν ∈ boundary
  /-- `ν`, extended linearly, realizes `x ↦ -x` on the boundary sphere. -/
  equivariant : ∀ p q : K.Realization, p.1.support ∈ boundary →
    q.1 = Finsupp.mapDomain ν p.1 → h q = -h p

/-- The faces of the boundary complex `◇ⁿ⁻¹` of the `n`-dimensional crosspolytope: nonempty sets
of labels in `{±1, …, ±n}` containing no pair `i, -i`. -/
def crossFaces (n : ℕ) : Set (Finset ℤ) :=
  {F | F.Nonempty ∧ (∀ i ∈ F, i ≠ 0 ∧ |i| ≤ n) ∧ ∀ i ∈ F, -i ∉ F}

namespace BallTriangulation

variable {n : ℕ} {V : Type*} (T : BallTriangulation n V)

/-- A triangulated ball has finitely many vertices. -/
theorem finite_vertices (T : BallTriangulation n V) : Finite V := by
  let : CompactSpace T.K.Realization := T.h.symm.compactSpace
  exact (compactSpace_realization_iff_finite T.K).mp inferInstance

/-- A point of `V →₀ ℝ` with nonnegative coordinates summing to `1` and support in a face is a
point of the realization. -/
theorem mem_realization {x : V →₀ ℝ} (hx : 0 ≤ x) (hsum : x.sum (fun _ r => r) = 1)
    {σ : Finset V} (hσ : σ ∈ T.K) (hsupp : x.support ⊆ σ) :
    x ∈ (standardGeometricComplex T.K).space := by
  rw [mem_realization_iff]
  refine ⟨σ, hσ, ?_⟩
  rw [Finset.coe_image]
  exact mem_standardSimplex_iff.mpr ⟨fun v => hx v, hsum, hsupp⟩

/-- The antipode of a boundary point: its coordinates moved along `ν`. -/
def antipode (p : T.K.Realization) (hp : p.1.support ∈ T.boundary) : T.K.Realization :=
  ⟨Finsupp.mapDomain T.ν p.1, by
    have hp0 : 0 ≤ p.1 := fun v => Realization.nonneg T.K p v
    refine T.mem_realization (Finsupp.mapDomain_nonneg hp0) ?_
      (T.boundary_le (T.map_boundary _ hp)) Finsupp.mapDomain_support
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Realization.sum_eq_one T.K p⟩

theorem h_antipode (p : T.K.Realization) (hp : p.1.support ∈ T.boundary) :
    T.h (T.antipode p hp) = -T.h p :=
  T.equivariant p _ hp rfl

end BallTriangulation

/-- The vector `±eᵢ` of the label `±i` (`i = 1, …, n`), and `0` for other integers. -/
def labelVec (n : ℕ) (l : ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if l = (i : ℤ) + 1 then 1 else if l = -((i : ℤ) + 1) then -1 else 0

theorem labelVec_neg (n : ℕ) (l : ℤ) : labelVec n (-l) = -labelVec n l := by
  ext i
  simp only [labelVec, PiLp.neg_apply]
  have hi : (0 : ℤ) ≤ i := by positivity
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem labelVec_apply (n : ℕ) (l : ℤ) (i : Fin n) :
    labelVec n l i = if l = (i : ℤ) + 1 then 1 else if l = -((i : ℤ) + 1) then -1 else 0 :=
  rfl

section LabelMap

variable {n : ℕ} {V : Type*} (K : AbstractSimplicialComplex V) (lab : V → ℤ)

/-- The linear extension `p ↦ ∑ᵥ pᵥ · labelVec (lab v)` of a labeling over the realization. -/
def labelMap (p : K.Realization) : EuclideanSpace ℝ (Fin n) :=
  p.1.sum fun v r => r • labelVec n (lab v)

theorem continuous_labelMap [Finite V] : Continuous (labelMap (n := n) K lab) := by
  have := Fintype.ofFinite V
  have h : labelMap (n := n) K lab = fun p => ∑ v, p.1 v • labelVec n (lab v) := by
    funext p
    exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
  rw [h]
  exact continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp (continuous_realization_coe K)).smul continuous_const

/-- On a face without complementary labels the linear extension has no zero: the coordinate of
a label present on the face has the sign of that label. -/
theorem labelMap_ne_zero (hcross : ∀ σ ∈ K, σ.image lab ∈ crossFaces n) (p : K.Realization) :
    labelMap (n := n) K lab p ≠ 0 := by
  have hσ : p.1.support ∈ K := support_mem K p
  obtain ⟨v₀, hv₀⟩ : p.1.support.Nonempty := (K.isRelLowerSet_faces hσ).1
  obtain ⟨-, hlab, hcomp⟩ := hcross _ hσ
  have hl₀ := hlab (lab v₀) (Finset.mem_image_of_mem lab hv₀)
  have habs : 0 < |lab v₀| := abs_pos.mpr hl₀.1
  let i₀ : Fin n := ⟨(|lab v₀| - 1).toNat, by omega⟩
  have hi₀ : ((i₀ : ℕ) : ℤ) + 1 = |lab v₀| := by
    simp only [i₀]
    omega
  let s : ℝ := if 0 < lab v₀ then 1 else -1
  have hterm : ∀ v ∈ p.1.support, s * labelVec n (lab v) i₀ = if lab v = lab v₀ then 1 else 0 := by
    intro v hv
    have hnot : lab v ≠ -lab v₀ := fun h => hcomp (lab v₀) (Finset.mem_image_of_mem lab hv₀)
      (h ▸ Finset.mem_image_of_mem lab hv)
    rw [labelVec_apply, hi₀]
    rcases lt_or_gt_of_ne hl₀.1 with hsg | hsg
    · rw [abs_of_neg hsg]
      simp only [s]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · rw [abs_of_pos hsg]
      simp only [s]
      split_ifs <;> first | (exfalso; omega) | norm_num
  intro h0
  have hcoord : s * labelMap (n := n) K lab p i₀ =
      ∑ v ∈ p.1.support, p.1 v * (if lab v = lab v₀ then 1 else 0) := by
    simp only [labelMap, Finsupp.sum, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← hterm v hv]
    ring
  rw [h0] at hcoord
  have hpos : 0 < ∑ v ∈ p.1.support, p.1 v * (if lab v = lab v₀ then 1 else 0) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v =>
      p.1 v * (if lab v = lab v₀ then (1 : ℝ) else 0)) (fun v _ => ?_) hv₀)
    · simp only [ite_true, mul_one]
      exact Realization.pos_of_mem_support K p hv₀
    · exact mul_nonneg (Realization.nonneg K p v) (by split_ifs <;> norm_num)
  simp only [PiLp.zero_apply, mul_zero] at hcoord
  linarith

end LabelMap

namespace BallTriangulation

variable {n : ℕ} {V : Type*}

/-- **Tucker's lemma, simplicial form** (Theorem 2.3.2 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*): there is no simplicial map from a triangulation of `Bⁿ`, antipodally symmetric on
the boundary, to the boundary complex `◇ⁿ⁻¹` of the crosspolytope that is antipodal on the
boundary. -/
theorem not_exists_crossLabeling (T : BallTriangulation n V) :
    ¬ ∃ lab : V → ℤ, (∀ σ ∈ T.K, σ.image lab ∈ crossFaces n) ∧
      ∀ v, {v} ∈ T.boundary → lab (T.ν v) = -lab v := by
  rintro ⟨lab, hcross, hanti⟩
  have := T.finite_vertices
  let F : T.K.Realization → EuclideanSpace ℝ (Fin n) := labelMap T.K lab
  have hF : Continuous F := continuous_labelMap T.K lab
  have hF0 : ∀ p, F p ≠ 0 := labelMap_ne_zero T.K lab hcross
  let G : T.K.Realization → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun p =>
    ⟨‖F p‖⁻¹ • F p, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hF0 p))]⟩
  have hG : Continuous G := Continuous.subtype_mk
    ((hF.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hF0 p)).smul hF) _
  -- the antipode of a boundary point has the opposite image
  have hFneg : ∀ p (hp : p.1.support ∈ T.boundary), F (T.antipode p hp) = -F p := by
    intro p hp
    change (Finsupp.mapDomain T.ν p.1).sum (fun v r => r • labelVec n (lab v)) =
      -p.1.sum (fun v r => r • labelVec n (lab v))
    rw [Finsupp.sum_mapDomain_index (h := fun v r => r • labelVec n (lab v))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : {v} ∈ T.boundary :=
      (T.boundary.isRelLowerSet_faces hp).2 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    rw [hanti v hv', labelVec_neg, smul_neg]
  refine BorsukUlam.not_exists_odd_on_boundary n
    ⟨fun x => G (T.h.symm x), hG.comp T.h.symm.continuous, fun x hx => ?_⟩
  have hp : (T.h.symm x).1.support ∈ T.boundary := by
    rw [← T.norm_eq_one_iff, Homeomorph.apply_symm_apply]
    exact hx
  have hq : T.h.symm (-x) = T.antipode _ hp := by
    rw [Homeomorph.symm_apply_eq, T.h_antipode, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  simp only [G, hq, hFneg _ hp, norm_neg, smul_neg]
  rfl

/-- **Tucker's lemma** (Theorem 2.3.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*): for a
triangulation of `Bⁿ` antipodally symmetric on the boundary and a labeling of its vertices by
`±1, …, ±n` that is antipodal on the boundary, some edge is complementary: its two vertices carry
opposite labels. -/
theorem exists_complementary_edge [DecidableEq V] (T : BallTriangulation n V) (lab : V → ℤ)
    (hlab : ∀ v, lab v ≠ 0 ∧ |lab v| ≤ n) (hanti : ∀ v, {v} ∈ T.boundary → lab (T.ν v) = -lab v) :
    ∃ u w, {u, w} ∈ T.K ∧ lab w = -lab u := by
  by_contra hno
  push Not at hno
  refine T.not_exists_crossLabeling ⟨lab, fun σ hσ => ⟨?_, ?_, ?_⟩, hanti⟩
  · exact ((T.K.isRelLowerSet_faces hσ).1).image lab
  · intro i hi
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hi
    exact hlab v
  · intro i hi hi'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp hi'
    have hpair : ({u, w} : Finset V) ∈ T.K :=
      (T.K.isRelLowerSet_faces hσ).2 (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hw))
        (Finset.insert_nonempty _ _)
    exact hno u w hpair hwu

end BallTriangulation

end TopComb
