module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.Homotopy.Equiv
public import TopComb.PolyhedralProducts.Basic

/-!
# Polyhedral products of disks and spheres

Let `E i` be normed spaces, for `i` in a finite set, and let `D i` and `S i` be the closed unit ball
and the unit sphere of `E i`. For a simplicial complex `K` on this set, `(D, S)^K` is the subspace
of the product of the `E i` of the points with all coordinates in the balls, such that the
coordinates that do not lie on the spheres belong to a face of `K`.

## Main definitions and statements

* `TopComb.PolyhedralProducts.diskSphereProduct K E`: the space `(D, S)^K`, homeomorphic to the
  polyhedral product of the pairs `(D i, S i)` (`diskSphereProductHomeomorph`).
* `diskSphereJoinHomeomorph`: joins of complexes give products.
* `diskSphereProduct_simplexBoundary`: for the boundary of the simplex it is the unit sphere of the
  product of the `E i`; hence it is a sphere of dimension `∑ dim E i - 1`
  (`diskSphereBoundaryHomeomorph`). For `E i = ℂ` this is `(D², S¹)^{∂Δ^{n-1}} ≅ S^{2n-1}`.
* `coordinateComplement K E`: the set of the points of the product of the `E i` whose zero
  coordinates form a face of `K` or the empty set. It is the complement of the coordinate subspaces
  `{z | z i = 0 for i ∈ σ}` of the nonfaces `σ` (`coordinateComplement_eq`).
* `complementDeformation`: **the complement of the coordinate subspaces deformation retracts to
  `(D, S)^K`**, with `complementHomotopyEquiv` and the compatibility
  `complementDeformation_map` with norm-preserving linear maps of the coordinates.

The retraction is explicit: let `m z` be the minimum of `1` and of the numbers `max_{i ∈ σ} ‖z i‖`
for all nonfaces `σ`. It is positive on the complement, the coordinates with `‖z i‖ < m z` form a
face, and the retraction sends `z i` to `z i / max (m z) ‖z i‖`.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
* G. Denham, A. Suciu, *Moment-angle complexes, monomial ideals, and Massey products*,
  arXiv:math/0512497.
-/

@[expose] public section

open Set Topology Metric PreAbstractSimplicialComplex
open scoped NNReal

namespace TopComb.PolyhedralProducts

/-! ### Subspaces of the pairs -/

/-- Let `A i` and `D i` be subsets of `X i`. The polyhedral product of the pairs `(D i, D i ∩ A i)`
is the subspace of the polyhedral product of the pairs `(X i, A i)` of the points with all
coordinates in `D i`. -/
def subspaceHomeomorph {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (K : PreAbstractSimplicialComplex ι) (A D : ∀ i, Set (X i)) :
    polyhedralProduct K (fun i => {x : D i | x.1 ∈ A i}) ≃ₜ
      ↥{x : ∀ i, X i | (∀ i, x i ∈ D i) ∧ x ∈ polyhedralProduct K A} where
  toFun x := ⟨fun i => x.1 i, fun i => (x.1 i).2, x.2⟩
  invFun x := ⟨fun i => ⟨x.1 i, x.2.1 i⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _).subtype_mk _

section Norm

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι) (E : ι → Type*)
  [∀ i, NormedAddCommGroup (E i)]

/-- **The polyhedral product `(D, S)^K` of the unit balls and the unit spheres** of the normed
spaces `E i`, as a subspace of the product of the `E i`. -/
def diskSphereProduct : Set (∀ i, E i) :=
  {z | (∀ i, z i ∈ closedBall 0 1) ∧ z ∈ polyhedralProduct K fun _ => sphere 0 1}

/-- The points of the product of the `E i` whose zero coordinates form a face of `K` or the empty
set. This is the polyhedral product of the pairs `(E i, E i \ {0})`. -/
def coordinateComplement : Set (∀ i, E i) := polyhedralProduct K fun i => ({0}ᶜ : Set (E i))

/-- The space `(D, S)^K` is the polyhedral product of the pairs of the closed unit ball and the unit
sphere of `E i`. -/
def diskSphereProductHomeomorph :
    polyhedralProduct K (fun i => {x : closedBall (0 : E i) 1 | x.1 ∈ sphere (0 : E i) 1}) ≃ₜ
      diskSphereProduct K E :=
  subspaceHomeomorph K (fun i => sphere (0 : E i) 1) fun _ => closedBall 0 1

variable {K E}

theorem mem_diskSphereProduct {z : ∀ i, E i} :
    z ∈ diskSphereProduct K E ↔ (∀ i, ‖z i‖ ≤ 1) ∧ ∃ σ ∈ augFaces K, ∀ i ∉ σ, ‖z i‖ = 1 := by
  simp [diskSphereProduct, polyhedralProduct]

theorem mem_coordinateComplement {z : ∀ i, E i} :
    z ∈ coordinateComplement K E ↔ ∃ σ ∈ augFaces K, ∀ i ∉ σ, z i ≠ 0 := Iff.rfl

theorem diskSphereProduct_mono {L : PreAbstractSimplicialComplex ι} (h : K ≤ L) :
    diskSphereProduct K E ⊆ diskSphereProduct L E := fun _ hz =>
  ⟨hz.1, polyhedralProduct_mono h (fun _ => subset_rfl) hz.2⟩

theorem diskSphereProduct_subset : diskSphereProduct K E ⊆ coordinateComplement K E := by
  intro z hz
  obtain ⟨-, σ, hσ, h⟩ := mem_diskSphereProduct.mp hz
  exact ⟨σ, hσ, fun i hi => norm_ne_zero_iff.mp (by rw [h i hi]; exact one_ne_zero)⟩

theorem isClosed_diskSphereProduct [Finite ι] : IsClosed (diskSphereProduct K E) := by
  refine IsClosed.inter (s₁ := {z : ∀ i, E i | ∀ i, z i ∈ closedBall 0 1}) ?_
    (isClosed_polyhedralProduct fun _ => isClosed_sphere)
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_closedBall.preimage (continuous_apply i)

theorem isOpen_coordinateComplement [Finite ι] : IsOpen (coordinateComplement K E) :=
  isOpen_polyhedralProduct fun _ => isOpen_compl_singleton

instance [Finite ι] [∀ i, ProperSpace (E i)] : CompactSpace (diskSphereProduct K E) :=
  isCompact_iff_compactSpace.mp <|
    (isCompact_univ_pi fun i => isCompact_closedBall (0 : E i) 1).of_isClosed_subset
      isClosed_diskSphereProduct fun _ hz i _ => hz.1 i

/-- The set `coordinateComplement K E` is the complement of the union of the coordinate subspaces
`{z | z i = 0 for all i ∈ σ}` for the nonempty sets `σ` that are not faces of `K`. -/
theorem coordinateComplement_eq [Finite ι] : coordinateComplement K E =
    (⋃ σ ∈ {σ : Finset ι | σ.Nonempty ∧ σ ∉ K}, {z : ∀ i, E i | ∀ i ∈ σ, z i = 0})ᶜ := by
  classical
  have := Fintype.ofFinite ι
  ext z
  simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
  constructor
  · rintro ⟨τ, hτ, h⟩ σ ⟨hσ, hσK⟩ hz
    have hστ : σ ⊆ τ := fun i hi => by_contra fun h' => h i h' (hz i hi)
    exact hσK ((mem_augFaces_of_nonempty hσ).mp (augFaces_down τ hτ σ hστ))
  · intro h
    refine ⟨Finset.univ.filter fun i => z i = 0, ?_, fun i hi => by simpa using hi⟩
    rcases (Finset.univ.filter fun i => z i = 0).eq_empty_or_nonempty with h' | h'
    · exact .inl h'
    · exact .inr (by_contra fun hK => h _ ⟨h', hK⟩ fun i hi => by simpa using hi)

/-- **Joins of complexes give products**: `(D, S)^(K * L) ≅ (D, S)^K × (D, S)^L`. -/
def diskSphereJoinHomeomorph {α β : Type*} (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) (E : α ⊕ β → Type*) [∀ i, NormedAddCommGroup (E i)] :
    diskSphereProduct (PreAbstractSimplicialComplex.join K L) E ≃ₜ
      diskSphereProduct K (fun i => E (.inl i)) × diskSphereProduct L (fun i => E (.inr i)) where
  toFun z := (⟨fun i => z.1 (.inl i), fun i => z.2.1 _, (mem_polyhedralProduct_join.mp z.2.2).1⟩,
    ⟨fun i => z.1 (.inr i), fun i => z.2.1 _, (mem_polyhedralProduct_join.mp z.2.2).2⟩)
  invFun p := ⟨fun i => Sum.rec p.1.1 p.2.1 i, fun i => by
    cases i
    exacts [p.1.2.1 _, p.2.2.1 _], mem_polyhedralProduct_join.mpr ⟨p.1.2.2, p.2.2.2⟩⟩
  left_inv x := Subtype.ext (funext fun i => by cases i <;> rfl)
  right_inv p := rfl
  continuous_toFun :=
    ((continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    cases i
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)

/-! ### The boundary of the simplex -/

/-- For the boundary of the simplex, `(D, S)^{∂Δ}` is the unit sphere of the product of the spaces
`E i` with the maximum norm. -/
theorem diskSphereProduct_simplexBoundary [Fintype ι] [Nonempty ι] :
    diskSphereProduct (simplexBoundary Finset.univ) E = sphere (0 : ∀ i, E i) 1 := by
  ext z
  rw [diskSphereProduct, mem_ofPred_eq, mem_polyhedralProduct_simplexBoundary]
  simp only [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨h, i, hi⟩
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr h) (hi ▸ norm_le_pi_norm z i)
  · intro h
    refine ⟨fun i => h ▸ norm_le_pi_norm z i, ?_⟩
    by_contra! h'
    have h'' : ∀ i, ‖z i‖ < 1 := fun i => (h ▸ norm_le_pi_norm z i).lt_of_ne (h' i)
    exact ((pi_norm_lt_iff one_pos).mpr h'').ne h

end Norm

section UnitSphere

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (e : E ≃L[ℝ] F)

/-- The map `x ↦ e x / ‖e x‖` of the unit spheres for a continuous linear isomorphism `e`. -/
noncomputable def unitSphereMap (x : sphere (0 : E) 1) : sphere (0 : F) 1 :=
  ⟨‖e x.1‖⁻¹ • e x.1, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr
      ((map_ne_zero_iff e e.injective).mpr (ne_zero_of_mem_unit_sphere x)))])⟩

theorem continuous_unitSphereMap : Continuous (unitSphereMap e) := by
  have hc : Continuous fun x : sphere (0 : E) 1 => e x.1 :=
    e.continuous.comp continuous_subtype_val
  exact ((hc.norm.inv₀ fun x => norm_ne_zero_iff.mpr ((map_ne_zero_iff e e.injective).mpr
    (ne_zero_of_mem_unit_sphere x))).smul hc).subtype_mk _

theorem unitSphereMap_symm (x : sphere (0 : E) 1) :
    unitSphereMap e.symm (unitSphereMap e x) = x := by
  refine Subtype.ext ?_
  change ‖e.symm (‖e x.1‖⁻¹ • e x.1)‖⁻¹ • e.symm (‖e x.1‖⁻¹ • e x.1) = x.1
  have h' := norm_pos_iff.mpr ((map_ne_zero_iff e e.injective).mpr (ne_zero_of_mem_unit_sphere x))
  rw [map_smul, e.symm_apply_apply, norm_smul, norm_inv, norm_norm, norm_eq_of_mem_sphere x,
    mul_one, inv_inv, smul_smul, mul_inv_cancel₀ h'.ne', one_smul]

/-- A continuous linear isomorphism induces a homeomorphism of the unit spheres, by
`x ↦ e x / ‖e x‖`. In particular the unit spheres of two norms on a finite-dimensional space are
homeomorphic. -/
noncomputable def unitSphereHomeomorph : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun := unitSphereMap e
  invFun := unitSphereMap e.symm
  left_inv := unitSphereMap_symm e
  right_inv := unitSphereMap_symm e.symm
  continuous_toFun := continuous_unitSphereMap e
  continuous_invFun := continuous_unitSphereMap e.symm

end UnitSphere

section NormedSpace

variable {ι : Type*} [Fintype ι] {K : PreAbstractSimplicialComplex ι} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **The polyhedral product of disks and spheres over the boundary of a simplex is a sphere**: if
`∑ dim E i = N`, then `(D, S)^{∂Δ}` is homeomorphic to the unit sphere in `ℝ^N`. For `n` copies of
`E i = ℂ` this is `(D², S¹)^{∂Δ^{n-1}} ≅ S^{2n-1}`. -/
noncomputable def diskSphereBoundaryHomeomorph [Nonempty ι] [∀ i, FiniteDimensional ℝ (E i)] {N : ℕ}
    (hN : ∑ i, Module.finrank ℝ (E i) = N) :
    diskSphereProduct (simplexBoundary Finset.univ) E ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
  (Homeomorph.setCongr diskSphereProduct_simplexBoundary).trans
    (unitSphereHomeomorph (ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_pi_fintype, hN, finrank_euclideanSpace_fin])))

/-! ### The complement of the coordinate subspaces -/

section Retraction

open Classical in
variable (K) in
/-- The minimum of `1` and of the numbers `max_{i ∈ σ} ‖z i‖` for all `σ` that are not faces. -/
noncomputable def faceRadius (z : ∀ i, E i) : ℝ≥0 :=
  Finset.univ.inf' (Finset.univ_nonempty (α := Finset ι)) fun σ =>
    if σ ∈ augFaces K then 1 else min 1 (σ.sup fun i => ‖z i‖₊)

omit [∀ i, NormedSpace ℝ (E i)]

theorem continuous_faceRadius : Continuous (faceRadius K : (∀ i, E i) → ℝ≥0) := by
  refine Continuous.finset_inf'_apply _ fun σ _ => ?_
  split_ifs
  · exact continuous_const
  · exact continuous_const.min (Continuous.finset_sup_apply fun i _ =>
      (continuous_apply i).nnNorm)

theorem faceRadius_le_one (z : ∀ i, E i) : faceRadius K z ≤ 1 := by
  refine (Finset.inf'_le _ (Finset.mem_univ ∅)).trans ?_
  rw [ite_eq_left empty_mem_augFaces]

theorem faceRadius_pos {z : ∀ i, E i} (hz : z ∈ coordinateComplement K E) :
    0 < faceRadius K z := by
  obtain ⟨τ, hτ, h⟩ := mem_coordinateComplement.mp hz
  refine (Finset.lt_inf'_iff _).mpr fun σ _ => ?_
  split_ifs with hσ
  · exact one_pos
  · obtain ⟨i, hi, hiτ⟩ : ∃ i ∈ σ, i ∉ τ := by
      by_contra! h'
      exact hσ (augFaces_down τ hτ σ h')
    exact lt_min one_pos ((nnNorm_pos.mpr (h i hiτ)).trans_le
      (Finset.le_sup (f := fun i => ‖z i‖₊) hi))

theorem faceRadius_eq_one {z : ∀ i, E i} (hz : z ∈ diskSphereProduct K E) :
    faceRadius K z = 1 := by
  obtain ⟨-, τ, hτ, h⟩ := mem_diskSphereProduct.mp hz
  refine le_antisymm (faceRadius_le_one z) (Finset.le_inf' _ _ fun σ _ => ?_)
  split_ifs with hσ
  · exact le_rfl
  · obtain ⟨i, hi, hiτ⟩ : ∃ i ∈ σ, i ∉ τ := by
      by_contra! h'
      exact hσ (augFaces_down τ hτ σ h')
    refine le_min le_rfl (le_trans ?_ (Finset.le_sup (f := fun i => ‖z i‖₊) hi))
    exact (NNReal.coe_le_coe.mp (h i hiτ).ge)

/-- The coordinates with a norm less than `faceRadius K z` form a face. -/
theorem filter_lt_faceRadius_mem {z : ∀ i, E i} (hz : z ∈ coordinateComplement K E) :
    Finset.univ.filter (fun i => ‖z i‖₊ < faceRadius K z) ∈ augFaces K := by
  classical
  by_contra h
  have h₁ : faceRadius K z ≤ min 1 ((Finset.univ.filter fun i =>
      ‖z i‖₊ < faceRadius K z).sup fun i => ‖z i‖₊) := by
    conv_lhs => rw [faceRadius]
    refine (Finset.inf'_le _ (Finset.mem_univ
      (Finset.univ.filter fun i => ‖z i‖₊ < faceRadius K z))).trans ?_
    rw [ite_eq_right h]
  refine (h₁.trans (min_le_right _ _)).not_gt ((Finset.sup_lt_iff ?_).mpr fun i hi => ?_)
  · exact faceRadius_pos hz
  · exact (Finset.mem_filter.mp hi).2

/-- The factor of the retraction for the coordinate `i`. -/
noncomputable def retractionFactor (K : PreAbstractSimplicialComplex ι) (z : ∀ i, E i) (i : ι) :
    ℝ := (max (faceRadius K z : ℝ) ‖z i‖)⁻¹

theorem retractionFactor_pos {z : ∀ i, E i} (hz : z ∈ coordinateComplement K E) (i : ι) :
    0 < retractionFactor K z i :=
  inv_pos.mpr (lt_max_of_lt_left (NNReal.coe_pos.mpr (faceRadius_pos hz)))

theorem retractionFactor_eq_one {z : ∀ i, E i} (hz : z ∈ diskSphereProduct K E) (i : ι) :
    retractionFactor K z i = 1 := by
  rw [retractionFactor, faceRadius_eq_one hz, NNReal.coe_one,
    max_eq_left ((mem_diskSphereProduct.mp hz).1 i), inv_one]

theorem continuous_retractionFactor (i : ι) :
    Continuous fun z : coordinateComplement K E => retractionFactor K z.1 i := by
  refine Continuous.inv₀ ?_ fun z => (inv_pos.mp (retractionFactor_pos z.2 i)).ne'
  exact (NNReal.continuous_coe.comp (continuous_faceRadius.comp continuous_subtype_val)).max
    ((continuous_apply i).comp continuous_subtype_val).norm

end Retraction

theorem retraction_mem {z : ∀ i, E i} (hz : z ∈ coordinateComplement K E) :
    (fun i => retractionFactor K z i • z i) ∈ diskSphereProduct K E := by
  have hn : ∀ i, ‖retractionFactor K z i • z i‖ = ‖z i‖ / max (faceRadius K z : ℝ) ‖z i‖ :=
    fun i => by
      rw [norm_smul, Real.norm_of_nonneg (retractionFactor_pos hz i).le, retractionFactor,
        inv_mul_eq_div]
  have hpos : ∀ i, 0 < max (faceRadius K z : ℝ) ‖z i‖ := fun i =>
    inv_pos.mp (retractionFactor_pos hz i)
  refine mem_diskSphereProduct.mpr ⟨fun i => ?_, _, filter_lt_faceRadius_mem hz, fun i hi => ?_⟩
  · rw [hn, div_le_one (hpos i)]
    exact le_max_right _ _
  · have h : (faceRadius K z : ℝ) ≤ ‖z i‖ := by
      have : ¬ ‖z i‖₊ < faceRadius K z := by simpa using hi
      exact_mod_cast not_lt.mp this
    rw [hn, max_eq_right h, div_self]
    exact ((NNReal.coe_pos.mpr (faceRadius_pos hz)).trans_le h).ne'

/-- **The retraction of the complement of the coordinate subspaces to `(D, S)^K`.** It divides the
coordinate `z i` by the maximum of `‖z i‖` and `faceRadius K z`. -/
noncomputable def complementRetraction (K : PreAbstractSimplicialComplex ι) (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] :
    C(coordinateComplement K E, diskSphereProduct K E) where
  toFun z := ⟨fun i => retractionFactor K z.1 i • z.1 i, retraction_mem z.2⟩
  continuous_toFun := (continuous_pi fun i => (continuous_retractionFactor i).smul
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

theorem complementRetraction_apply (z : coordinateComplement K E) (i : ι) :
    (complementRetraction K E z).1 i = retractionFactor K z.1 i • z.1 i := rfl

/-- The retraction is the identity on `(D, S)^K`. -/
theorem complementRetraction_eq_self {z : coordinateComplement K E}
    (hz : z.1 ∈ diskSphereProduct K E) : (complementRetraction K E z).1 = z.1 :=
  funext fun i => by rw [complementRetraction_apply, retractionFactor_eq_one hz, one_smul]

/-- **The complement of the coordinate subspaces deformation retracts to `(D, S)^K`**: the homotopy
from the identity to the retraction. It fixes the points of `(D, S)^K`
(`complementDeformation_eq_self`). -/
noncomputable def complementDeformation (K : PreAbstractSimplicialComplex ι) (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] :
    (ContinuousMap.id (coordinateComplement K E)).Homotopy
      ((ContinuousMap.inclusion diskSphereProduct_subset).comp (complementRetraction K E)) where
  toFun p := ⟨fun i => (1 - (p.1 : ℝ) + p.1 * retractionFactor K p.2.1 i) • p.2.1 i, by
    obtain ⟨σ, hσ, h⟩ := p.2.2
    refine ⟨σ, hσ, fun i hi => smul_ne_zero ?_ (h i hi)⟩
    have h₁ := retractionFactor_pos p.2.2 i
    rcases p.1.2.1.eq_or_lt with h₀ | h₀
    · rw [← h₀]
      norm_num
    · have := mul_pos h₀ h₁
      have := p.1.2.2
      linarith⟩
  continuous_toFun := by
    refine (continuous_pi fun i => Continuous.smul ?_ ?_).subtype_mk _
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_retractionFactor i).comp continuous_snd))
    · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  map_zero_left z := Subtype.ext (funext fun i => by simp)
  map_one_left z := Subtype.ext (funext fun i => by
    simp [complementRetraction_apply])

theorem complementDeformation_apply (t : unitInterval) (z : coordinateComplement K E) (i : ι) :
    (complementDeformation K E (t, z)).1 i =
      (1 - (t : ℝ) + t * retractionFactor K z.1 i) • z.1 i := rfl

/-- The deformation fixes the points of `(D, S)^K`. -/
theorem complementDeformation_eq_self (t : unitInterval) {z : coordinateComplement K E}
    (hz : z.1 ∈ diskSphereProduct K E) : complementDeformation K E (t, z) = z :=
  Subtype.ext (funext fun i => by
    rw [complementDeformation_apply, retractionFactor_eq_one hz, mul_one, sub_add_cancel, one_smul])

/-- The inclusion of `(D, S)^K` into the complement of the coordinate subspaces is a homotopy
equivalence. -/
noncomputable def complementHomotopyEquiv (K : PreAbstractSimplicialComplex ι) (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] :
    ContinuousMap.HomotopyEquiv (diskSphereProduct K E) (coordinateComplement K E) where
  toFun := ContinuousMap.inclusion diskSphereProduct_subset
  invFun := complementRetraction K E
  left_inv := by
    have h : (complementRetraction K E).comp (ContinuousMap.inclusion diskSphereProduct_subset) =
        .id _ := ContinuousMap.ext fun z => Subtype.ext (complementRetraction_eq_self z.2)
    exact h ▸ .refl _
  right_inv := ⟨(complementDeformation K E).symm⟩

omit [∀ i, NormedSpace ℝ (E i)] in
theorem retractionFactor_map {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    {φ : ∀ i, E i → F i} (hφ : ∀ i x, ‖φ i x‖ = ‖x‖) (z : ∀ i, E i) (i : ι) :
    retractionFactor K (fun i => φ i (z i)) i = retractionFactor K z i := by
  have h : ∀ i, ‖φ i (z i)‖₊ = ‖z i‖₊ := fun i => NNReal.eq (hφ i _)
  simp only [retractionFactor, faceRadius, h, hφ]

omit [∀ i, NormedSpace ℝ (E i)] [Fintype ι] in
/-- Norm-preserving maps of the coordinates preserve the complement of the coordinate subspaces. -/
theorem map_mem_coordinateComplement {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    {φ : ∀ i, E i → F i} (hφ : ∀ i x, ‖φ i x‖ = ‖x‖) {z : ∀ i, E i}
    (hz : z ∈ coordinateComplement K E) :
    (fun i => φ i (z i)) ∈ coordinateComplement K F := by
  obtain ⟨σ, hσ, h⟩ := hz
  exact ⟨σ, hσ, fun i hi => norm_ne_zero_iff.mp (by rw [hφ]; exact norm_ne_zero_iff.mpr (h i hi))⟩

omit [∀ i, NormedSpace ℝ (E i)] [Fintype ι] in
/-- Norm-preserving maps of the coordinates preserve `(D, S)^K`. -/
theorem map_mem_diskSphereProduct {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    {φ : ∀ i, E i → F i} (hφ : ∀ i x, ‖φ i x‖ = ‖x‖) {z : ∀ i, E i}
    (hz : z ∈ diskSphereProduct K E) : (fun i => φ i (z i)) ∈ diskSphereProduct K F := by
  rw [mem_diskSphereProduct] at hz ⊢
  simpa only [hφ] using hz

/-- **The deformation commutes with norm-preserving linear maps of the coordinates.** In particular
it is equivariant for the action of a product of orthogonal groups. -/
theorem complementDeformation_map {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] (φ : ∀ i, E i →ₗᵢ[ℝ] F i) (t : unitInterval)
    (z : coordinateComplement K E) :
    (complementDeformation K F (t, ⟨fun i => φ i (z.1 i),
      map_mem_coordinateComplement (fun i => (φ i).norm_map) z.2⟩)).1 =
      fun i => φ i ((complementDeformation K E (t, z)).1 i) := by
  funext i
  rw [complementDeformation_apply, complementDeformation_apply, map_smul,
    retractionFactor_map fun i => (φ i).norm_map]

end NormedSpace

end TopComb.PolyhedralProducts
