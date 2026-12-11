module

public import TopComb.Cohomology.Grassmann.Duality
public import TauCeti.Topology.Grassmannian.Projectivization
import all TauCeti.Topology.Algebra.Projectivization
import all Mathlib.Analysis.InnerProductSpace.PiL2

public section

/-!
# Projections of moving lines

Projecting a moving line onto a moving subspace is homotopic to the
original line wherever the projection is nonzero.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ProjectiveProjection.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti ContinuousMap Projectivization
open scoped LinearAlgebra.Projectivization InnerProductSpace unitInterval

abbrev ComplexEuclidean (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev ComplexLines (n : ℕ) := ℙ ℂ (ComplexEuclidean n)

/-- Homogeneous Euclidean coordinates for lines in a finite Grassmannian. -/
def euclideanLinesHomeomorph (n : ℕ) :
    ComplexLines n ≃ₜ finiteGrassmannian ℂ 1 n :=
  ((EuclideanSpace.equiv (Fin n) ℂ).mapProjectivization).trans
    (finiteGrassmannian.projectivizationHomeomorph ℂ n)

@[simp] theorem euclideanLinesHomeomorph_plane {n : ℕ} (L : ComplexLines n) :
    (euclideanLinesHomeomorph n L).toEuclidean = L.submodule := by
  induction L using Projectivization.ind with
  | h v hv =>
    ext w
    simp only [finiteGrassmannian.mem_toEuclidean, euclideanLinesHomeomorph, Homeomorph.trans_apply,
      ContinuousLinearEquiv.mapProjectivization_mk, finiteGrassmannian.coe_projectivizationHomeomorph,
      Projectivization.submodule_mk, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨c, (EuclideanSpace.equiv (Fin n) ℂ).injective (by rw [map_smul]; exact hc)⟩
    · rintro ⟨c,rfl⟩
      exact ⟨c, (map_smul (EuclideanSpace.equiv (Fin n) ℂ) c v).symm⟩

theorem continuous_line_starProjection (n : ℕ) :
    Continuous fun L : ComplexLines n => L.submodule.starProjection := by
  simpa only [Function.comp_def, euclideanLinesHomeomorph_plane] using
    (finiteGrassmannian.continuous_starProjection_toEuclidean.comp (euclideanLinesHomeomorph n).continuous)

namespace LineProjection

variable {n : ℕ} {X : Type} [TopologicalSpace X]
local notation "E" => ComplexEuclidean n

/-- The open locus where an operator does not kill the moving line. -/
@[expose] def domain (P : X → E →L[ℂ] E) (L : X → ComplexLines n) : Set X :=
  {x | L x ∈ linearProjectionDomain (P x).toLinearMap}

theorem isOpen_domain (P : X → E →L[ℂ] E) (hP : Continuous P)
    (L : X → ComplexLines n) (hL : Continuous L) : IsOpen (domain P L) := by
  let D : Set (X × ComplexLines n) := {z | z.2 ∈ linearProjectionDomain (P z.1).toLinearMap}
  have hq : IsOpenQuotientMap (Prod.map id (mk' ℂ) : X × {v : E // v ≠ 0} → X × ComplexLines n) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk'
  have hD : IsOpen D := by
    apply hq.isQuotientMap.isOpen_preimage.mp
    have hc : Continuous (fun z : X × {v : E // v ≠ 0} => P z.1 z.2.val) :=
      (hP.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
    change IsOpen {z : X × {v : E // v ≠ 0} | mk' ℂ z.2 ∈ linearProjectionDomain (P z.1).toLinearMap}
    simpa only [mk'_eq_mk, mk_mem_linearProjectionDomain_iff, ContinuousLinearMap.coe_coe] using
      (isOpen_ne_fun hc (continuous_const (y := (0 : E))))
  exact hD.preimage (continuous_id.prodMk hL)

variable [Nonempty (ComplexLines n)]

/-- Apply the operator to the moving line on its domain. -/
def projected (P : X → E →L[ℂ] E) (hP : Continuous P) (L : C(X,ComplexLines n))
    (h : ∀ x, x ∈ domain P L) : C(X,ComplexLines n) :=
  ⟨fun x => linearProjection (P x).toLinearMap (L x), continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_linearProjection
      (G := fun z : X => (P z).toLinearMap)
      ((hP.comp continuous_fst).clm_apply continuous_snd) (h x)).comp (f := fun z : X => (z,L z))
      ((continuous_id.prodMk L.continuous).continuousAt)⟩

theorem projected_submodule (P : X → E →L[ℂ] E) (hP : Continuous P) (L : C(X,ComplexLines n))
    (h : ∀ x, x ∈ domain P L) (x : X) :
    (projected P hP L h x).submodule = ℂ ∙ (P x (L x).rep) := by
  have hn := (mem_linearProjectionDomain_iff _).mp (h x)
  change (linearProjection _ _).submodule = _
  nth_rw 1 [← mk_rep (L x)]
  rw [linearProjection_mk _ _ hn, submodule_mk]
  rfl

/-- For a continuous family of idempotents, interpolation with the identity
gives a homotopy on any line surviving the projection. -/
theorem homotopic_projected (P : X → E →L[ℂ] E) (hP : Continuous P)
    (hid : ∀ x v, P x (P x v) = P x v) (L : C(X,ComplexLines n)) (h : ∀ x, x ∈ domain P L) :
    L.Homotopic (projected P hP L h) := by
  let G (z : I × X) : E →L[ℂ] E := 1 + ((z.1.val : ℝ) : ℂ) • (P z.2 - 1)
  have hG : Continuous G := continuous_const.add
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
      ((hP.comp continuous_snd).sub continuous_const))
  have hh (z : I × X) : z ∈ domain G (L.comp ContinuousMap.snd) := by
    apply (mem_linearProjectionDomain_iff _).mpr
    intro hz
    have he := congrArg (P z.2) hz
    let v := (L z.2).rep
    change P z.2 (v + ((z.1.val : ℝ) : ℂ) • (P z.2 v - v)) = P z.2 0 at he
    rw [map_add, map_smul, map_sub, hid, sub_self, smul_zero, add_zero, map_zero] at he
    exact (mem_linearProjectionDomain_iff _).mp (h z.2) he
  refine ⟨{ toContinuousMap := projected G hG (L.comp ContinuousMap.snd) hh
            map_zero_left := fun x => ?_, map_one_left := fun x => ?_ }⟩
  · change linearProjection (G (0,x)).toLinearMap (L x) = L x
    have hzero : G (0,x) = 1 := by ext v : 1; change v + (0 : ℂ) • (P x v - v) = v; simp
    rw [hzero, ← mk_rep (L x), linearProjection_mk _ _ (L x).rep_ne_zero]
    rfl
  · change linearProjection (G (1,x)).toLinearMap (L x) = _
    have hone : G (1,x) = P x := by change 1 + (1 : ℂ) • (P x - 1) = _; rw [one_smul]; abel
    rw [hone]
    rfl

end LineProjection
end TopComb.Geometry
