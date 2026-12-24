module

public import TopComb.Index.EquivHopf.NormalCone
import TopComb.Index.EquivHopf.ProductIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The normal coefficient in rank one

For the normal models of Kushkuley and Balanov, Chapter 3, a nonconstant map
of zero-spheres extends to a linear isometry of the ambient lines. Its local
index is a sign. More generally, if a sphere map misses a direction then the
index of its homogeneous extension at the vertex vanishes.
-/

@[expose] public section

noncomputable section

open Metric Set Module TauCeti

namespace TopComb.EquivHopf

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] (u : C(sphere (0 : E) 1, sphere (0 : V) 1))

private theorem sphere_neg_of_ne (hE : finrank ℝ E = 1) {x y : sphere (0 : E) 1}
    (h : x ≠ y) : y.val = -x.val := by
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' x.val
    (ne_zero_of_mem_sphere one_ne_zero x)).mp hE y.val
  have hnorm := congrArg norm ha
  rw [norm_smul, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one,
    Real.norm_eq_abs] at hnorm
  rcases (abs_eq zero_le_one).mp hnorm with rfl | rfl
  · exact (h (Subtype.ext ((one_smul _ _).symm.trans ha))).elim
  · rwa [neg_smul, one_smul, eq_comm] at ha

/-- A nonconstant map between the unit spheres of two real lines extends
homogeneously to a linear isometry of the lines. -/
theorem normalCone_eq_linearIsometry_of_nonconstant
    (hE : finrank ℝ E = 1) (hV : finrank ℝ V = 1)
    (hu : ∃ x y, u x ≠ u y) :
    ∃ e : E ≃ₗᵢ[ℝ] V, ∀ z, normalCone u z = e z := by
  obtain ⟨x, y, h⟩ := hu
  have hneg := sphere_neg_of_ne hE (mt (congrArg u) h)
  have hneg' := sphere_neg_of_ne hV h
  have hline (a : ℝ) : normalCone u (a • x.val) = a • (u x).val := by
    rcases le_total 0 a with ha | ha
    · exact normalCone_smul_coe u ha x
    · have hm := normalCone_smul_coe u (neg_nonneg.mpr ha) y
      rwa [hneg, hneg', neg_smul_neg, neg_smul_neg] at hm
  have hx := (finrank_eq_one_iff_of_ne_zero' x.val
    (ne_zero_of_mem_sphere one_ne_zero x)).mp hE
  let l : E →ₗᵢ[ℝ] V :=
    { toFun := normalCone u
      map_add' := by
        intro z w
        obtain ⟨a, rfl⟩ := hx z
        obtain ⟨b, rfl⟩ := hx w
        rw [← add_smul, hline, add_smul, hline, hline]
      map_smul' := by
        intro a z
        obtain ⟨b, rfl⟩ := hx z
        rw [smul_smul, hline, mul_smul, hline]
        rfl
      norm_map' := normalCone_norm u }
  have hl : Function.Surjective l := by
    intro v
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (u x).val
      (ne_zero_of_mem_sphere one_ne_zero (u x))).mp hV v
    exact ⟨_, hline a⟩
  exact ⟨LinearIsometryEquiv.ofSurjective l hl, fun _ => rfl⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The homogeneous extension of a sphere map between finite-dimensional
spaces is proper since it preserves the radius. -/
theorem isProperMap_normalCone : IsProperMap (normalCone u) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(normalCone u).continuous, ?_⟩
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : E) r).of_isClosed_subset
    (hK.isClosed.preimage (normalCone u).continuous) ?_
  intro x hx
  have hm : normalCone u x ∈ closedBall (0 : V) r := hr hx
  simpa only [mem_closedBall, dist_zero_right, normalCone_norm] using hm

variable {n : ℕ} (s : HomologicalOrientation E E n) (b : HomologicalOrientation V V n)
  (hE : finrank ℝ E = n) (hV : finrank ℝ V = n)

include hV in
/-- The cone has a unique preimage of the vertex, so the index there
equals the degree of the proper map of vector spaces. -/
theorem localIndex_normalCone_eq_degree :
    s.localIndex b (normalCone u) 0 = s.degree b hE (normalCone u) := by
  rw [← s.localDegree_eq_degree b hE hV (isProperMap_normalCone u) 0]
  symm
  apply s.localDegree_eq_localIndex b hE hV
  ext
  simp

include hE hV in
/-- Omitting one direction forces the cone index to vanish. -/
theorem localIndex_normalCone_of_not_surjective (hu : ¬Function.Surjective u) :
    s.localIndex b (normalCone u) 0 = 0 := by
  rw [localIndex_normalCone_eq_degree u s b hE hV]
  by_contra h
  have hs := s.surjective_of_degree_ne_zero b hE hV (isProperMap_normalCone u) h
  apply hu
  intro y
  obtain ⟨x, hx⟩ := hs y.val
  have hnorm : ‖x‖ = 1 :=
    (normalCone_norm u x).symm.trans ((congrArg norm hx).trans (norm_eq_of_mem_sphere y))
  let z : sphere (0 : E) 1 := ⟨x, by simpa using hnorm⟩
  exact ⟨z, Subtype.ext ((normalCone_coe u z).symm.trans hx)⟩

include hE hV in
/-- For an embedded cone the sign is positive precisely when the map takes
the orientation at the vertex to the orientation at its image. -/
theorem localIndex_normalCone_eq_one_iff
    (h : Topology.IsOpenEmbedding (normalCone u)) :
    s.localIndex b (normalCone u) 0 = 1 ↔
      h.localOrientationEquiv 0 n (s 0) = b (normalCone u 0) := by
  have hf : normalCone u ⁻¹' {normalCone u 0} ⊆ {0} := fun _ hx => h.injective hx
  have hv := h.localHomologyMap_localOrientationEquiv_symm 0
    (h.localOrientationEquiv 0 n (s 0)) hf
  rw [Equiv.symm_apply_apply, localHomologyMap_def] at hv
  have hm := pointFibreMap_localIndex s b hE hV (f := normalCone u) (x := 0) hf
  have hw : (h.localOrientationEquiv 0 n (s 0)).val =
      s.localIndex b (normalCone u) 0 • (b (normalCone u 0)).val := hv.symm.trans hm
  constructor
  · intro he
    rw [he, one_zsmul] at hw
    exact Subtype.ext hw
  · intro he
    rw [he] at hw
    apply b.zsmul_left_injective hV (normalCone u 0)
    dsimp only
    rw [one_zsmul]
    exact hw.symm

variable (o : HomologicalOrientation E E 1) (v : HomologicalOrientation V V 1)
  (he : finrank ℝ E = 1) (hv : finrank ℝ V = 1)

include he hv in
/-- The cone index of a nonconstant map of zero-spheres is a sign. -/
theorem localIndex_normalCone_of_nonconstant (hu : ∃ x y, u x ≠ u y) :
    o.localIndex v (normalCone u) 0 = 1 ∨ o.localIndex v (normalCone u) 0 = -1 := by
  obtain ⟨e, heq⟩ := normalCone_eq_linearIsometry_of_nonconstant u he hv hu
  have hh : normalCone u = (e.toHomeomorph : C(E, V)) := ContinuousMap.ext heq
  rw [hh]
  exact o.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn v hv
    e.toHomeomorph.isLocalHomeomorph.isLocalHomeomorphOn (mem_univ _)

include he hv in
/-- The cone index of a map of zero-spheres vanishes exactly for a
constant map. -/
theorem localIndex_normalCone_eq_zero_iff :
    o.localIndex v (normalCone u) 0 = 0 ↔ ∀ x y, u x = u y := by
  constructor
  · intro h x y
    by_contra hne
    rcases localIndex_normalCone_of_nonconstant u o v he hv ⟨x, y, hne⟩ with h1 | h1 <;>
      simp [h] at h1
  · intro h
    apply localIndex_normalCone_of_not_surjective u o v he hv
    intro hs
    have : Nontrivial V := finrank_pos_iff.mp (by rw [hv]; exact Nat.zero_lt_one)
    obtain ⟨z, hz⟩ : (sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    let w : sphere (0 : V) 1 := ⟨z, hz⟩
    let w' : sphere (0 : V) 1 := ⟨-z, by simpa using hz⟩
    obtain ⟨x, hx⟩ := hs w
    obtain ⟨y, hy⟩ := hs w'
    have hw : w' = w := hy.symm.trans ((h y x).trans hx)
    have hz' : -z = z := congrArg Subtype.val hw
    have hsmul : (2 : ℝ) • z = 0 := by
      rw [two_smul]
      simpa only [hz'] using neg_add_cancel z
    exact ne_zero_of_mem_sphere one_ne_zero w ((smul_eq_zero.mp hsmul).resolve_left two_ne_zero)

end TopComb.EquivHopf
