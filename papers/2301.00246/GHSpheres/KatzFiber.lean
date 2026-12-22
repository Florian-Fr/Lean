module

public import GHSpheres.KatzZero

@[expose] public section

/-!
# Supports of points of the barycentric zero set

The support of a point of the zero set consists of unit vectors spanning the origin
by convex combinations. Negating these vectors gives the support of the antipodal point.
-/

noncomputable section

namespace GHSpheres.Katz

open TopComb TopComb.Rips AbstractSimplicialComplex

variable {r : ℝ} (hr : r < Real.pi) (h0 : 0 ≤ r)

local notation "E" => EuclideanSpace ℝ (Fin 3)

theorem continuous_flip : Continuous (flip hr h0) := by
  apply Continuous.subtype_mk
  exact (action (whole 2) hr h0).continuous.comp continuous_subtype_val

theorem flip_mapDomain (x : fiber hr h0) :
    (flip hr h0 x).val.val = x.val.val.mapDomain Neg.neg := by
  let : DecidableEq (S 2) := Classical.decEq _
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
    (FlagComplex.deck (Rips.refl (whole 2) hr h0)) x.val

/-- The involution permutes the barycentric coordinates by the antipodal permutation. -/
theorem flip_apply (x : fiber hr h0) (v : S 2) : (flip hr h0 x).val.val (-v) = x.val.val v := by
  rw [flip_mapDomain]
  exact Finsupp.mapDomain_apply_of_injective (Equiv.neg _).injective x.val.val v

theorem flip_involutive : Function.Involutive (flip hr h0) := by
  intro x
  refine Subtype.ext (Subtype.ext (Finsupp.ext fun v => ?_))
  have e := flip_apply hr h0 (flip hr h0 x) (-v)
  rw [neg_neg] at e
  exact e.trans (flip_apply hr h0 x v)

/-- The vertex support viewed as a finite subset of three-space. -/
def supp (x : fiber hr h0) : Finset E := x.val.val.support.map (Function.Embedding.subtype _)

theorem supp_unit (x : fiber hr h0) : ∀ u ∈ supp hr h0 x, ‖u‖ = 1 := by
  intro u hu
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hu
  exact Rips.unit v

theorem supp_dot (x : fiber hr h0) (hr' : r < Real.arccos (-(1 / Real.sqrt 5))) :
    ∀ u ∈ supp hr h0 x, ∀ v ∈ supp hr h0 x, -(1 / Real.sqrt 5) < inner ℝ u v := by
  intro u hu v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
  have e : θ a b ≤ r := (support_mem (vr (whole 2) hr h0) x.val).2 a ha b hb
  rw [angle_formula] at e
  exact lt_of_not_ge fun he => (e.trans_lt hr').not_ge (Real.arccos_le_arccos he)

theorem supp_zero (x : fiber hr h0) : (0 : E) ∈ convexHull ℝ (supp hr h0 x : Set E) := by
  have e : (∑ v ∈ x.val.val.support, x.val.val v • v.val : E) = 0 := x.property
  rw [← e]
  exact (convex_convexHull ℝ _).sum_mem
    (fun v _ => Realization.nonneg _ x.val v) (Realization.sum_eq_one _ x.val)
    fun v hv => subset_convexHull ℝ _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩)

theorem supp_flip (x : fiber hr h0) (a : E) :
    a ∈ supp hr h0 (flip hr h0 x) ↔ -a ∈ supp hr h0 x := by
  constructor
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
    refine Finset.mem_map.mpr ⟨-v, ?_, rfl⟩
    rw [Finsupp.mem_support_iff, ← flip_apply hr h0 x, neg_neg]
    exact Finsupp.mem_support_iff.mp hv
  · intro hu
    obtain ⟨v, hv, he⟩ := Finset.mem_map.mp hu
    refine Finset.mem_map.mpr ⟨-v, ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, flip_apply]
      exact Finsupp.mem_support_iff.mp hv
    · change v.val = -a at he
      change -v.val = a
      rw [he, neg_neg]

/-- Membership of a fixed vertex in the support is open. -/
theorem isOpen_mem_supp (a : E) : IsOpen {x : fiber hr h0 | a ∈ supp hr h0 x} := by
  have he : {x : fiber hr h0 | a ∈ supp hr h0 x} =
      ⋃ v : S 2, ⋃ (_ : v.val = a), {x : fiber hr h0 | x.val.val v ≠ 0} := by
    ext x
    simp only [supp, Set.mem_ofPred_eq, Finset.mem_map, Finsupp.mem_support_iff,
      Function.Embedding.subtype_apply, Set.mem_iUnion, exists_prop, and_comm]
  rw [he]
  refine isOpen_iUnion fun v => isOpen_iUnion fun _ => ?_
  have hc : Continuous fun x : fiber hr h0 => x.val.val v :=
    (continuous_apply v).comp
      ((continuous_realization_coe (vr (whole 2) hr h0)).comp continuous_subtype_val)
  exact (isClosed_eq hc continuous_const).isOpen_compl

/-- Containment of a fixed finite set in the support is open. -/
theorem isOpen_subsupp (T : Finset E) : IsOpen {x : fiber hr h0 | T ⊆ supp hr h0 x} := by
  have he : {x : fiber hr h0 | T ⊆ supp hr h0 x} =
      ⋂ v ∈ T, {x : fiber hr h0 | v ∈ supp hr h0 x} := by
    ext x
    simp [Finset.subset_iff]
  rw [he]
  exact isOpen_biInter_finset fun v _ => isOpen_mem_supp hr h0 v

/-- The cap test at one vertex, extended affinely in the definition of `part`. -/
def partialVertex (a : E) (v : S 2) : E :=
  if 1 / Real.sqrt 5 ≤ inner ℝ a v.val then v.val else 0

/-- Weighted sum of the vertices in the closed cap with pole `a`, using the same
weights as in the full barycenter. The affine extension is continuous in the point
of the weak realization, for each fixed pole. -/
def part (a : E) : C(fiber hr h0, E) :=
  (OddMaps.affineExtension _ (partialVertex a)).restrict (fiber hr h0)

theorem part_flip (a : E) (x : fiber hr h0) :
    part hr h0 (-a) (flip hr h0 x) = -part hr h0 a x := by
  have he (v : S 2) : partialVertex (-a) (-v) = -partialVertex a v := by
    change (if 1 / Real.sqrt 5 ≤ inner ℝ (-a) (-v.val) then -v.val else 0) = _
    rw [inner_neg_neg, partialVertex]
    split <;> simp
  simp only [part, ContinuousMap.restrict_apply, OddMaps.affineExtension_apply, flip_mapDomain]
  rw [Finsupp.sum_mapDomain_index]
  · simp only [he, smul_neg, Finsupp.sum, Finset.sum_neg_distrib]
  · exact fun _ => zero_smul ℝ _
  · exact fun _ _ _ => add_smul _ _ _

/-- The full barycenter and all the partial sums use a common strictly positive
weight function on the finite support. -/
theorem weights (x : fiber hr h0) :
    ∃ w : E → ℝ, (∀ v ∈ supp hr h0 x, 0 < w v) ∧
      (∑ v ∈ supp hr h0 x, w v • v = 0) ∧
      ∀ a : E, part hr h0 a x =
        ∑ v ∈ supp hr h0 x, if 1 / Real.sqrt 5 ≤ inner ℝ a v then w v • v else 0 := by
  let e : S 2 ↪ E := Function.Embedding.subtype _
  let w := Function.extend e x.val.val (fun _ => (0 : ℝ))
  have hw (v) : w (e v) = x.val.val v := e.injective.extend_apply _ _ v
  rw [show supp hr h0 x = x.val.val.support.map e from rfl]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    rw [hw]
    exact lt_of_le_of_ne (Realization.nonneg _ x.val u) (Finsupp.mem_support_iff.mp hu).symm
  · simp only [Finset.sum_map, hw]
    exact x.property
  · intro a
    simp only [Finset.sum_map, hw, part, ContinuousMap.restrict_apply,
      OddMaps.affineExtension_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    change x.val.val v • partialVertex a v =
      if 1 / Real.sqrt 5 ≤ inner ℝ a v.val then x.val.val v • v.val else 0
    rw [partialVertex]
    split <;> simp

end GHSpheres.Katz
