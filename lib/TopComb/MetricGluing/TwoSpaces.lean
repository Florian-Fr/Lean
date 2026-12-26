module

public import TopComb.MetricGluing.MetricQuotient
public import TauCeti.Topology.EMetricSpace.MetricCoupling
public import TopComb.LengthSpaces.Reshetnyak

/-!
# Gluing two spaces

Let `Φ : Z → X` and `Ψ : Z → Y` be maps from a set `Z` to extended metric spaces. The space
`Amalgam Φ Ψ` is obtained from the disjoint union of `X` and `Y`, with distance `∞` between the two
spaces, by gluing `Φ z` with `Ψ z` for all `z`. A bijection `I : X' → Y'` between subsets of `X` and
of `Y` is the case `Z = X'`.

* `Amalgam.instIsLengthSpace`: if `X` and `Y` are length spaces, then so is the glued space.
* `Amalgam.edist_inl_inl`, `Amalgam.edist_inr_inr`, `Amalgam.edist_inl_inr`: the distance, if the
  copies of `Z` in `X` and in `Y` are isometric.
* `Amalgam.isometryEquivGlueSpace`: for metric spaces and isometric embeddings `Φ`, `Ψ` this is
  Mathlib's `Metric.GlueSpace`. So `Metric.GlueSpace` is a length space if `X` and `Y` are
  (`isLengthSpace_glueSpace`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.1.2.
-/

@[expose] public section

noncomputable section

open Set TauCeti Metric TopComb.LengthStructures
open scoped ENNReal NNReal

namespace TopComb.MetricGluing

variable {X Y Z : Type*}

/-! ### The disjoint union of two spaces -/

/-- The **disjoint union of two extended metric spaces**, with distance `∞` between the spaces. -/
def DisjointSum (X Y : Type*) : Type _ := X ⊕ Y

namespace DisjointSum

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The inclusion of the first space. -/
def inl (x : X) : DisjointSum X Y := Sum.inl x

/-- The inclusion of the second space. -/
def inr (y : Y) : DisjointSum X Y := Sum.inr y

omit [PseudoEMetricSpace X] [PseudoEMetricSpace Y] in
@[elab_as_elim, induction_eliminator]
theorem ind {P : DisjointSum X Y → Prop} (inl : ∀ x, P (.inl x)) (inr : ∀ y, P (.inr y))
    (p : DisjointSum X Y) : P p := Sum.rec inl inr p

instance instPseudoEMetricSpace : PseudoEMetricSpace (DisjointSum X Y) :=
  (isMetricCoupling_top (X := X) (Y := Y)).pseudoEMetricSpace

@[simp]
theorem edist_inl_inl (x x' : X) : edist (inl x : DisjointSum X Y) (inl x') = edist x x' :=
  isMetricCoupling_top.pseudoEMetricSpace_edist_inl_inl x x'

@[simp]
theorem edist_inr_inr (y y' : Y) : edist (inr y : DisjointSum X Y) (inr y') = edist y y' :=
  isMetricCoupling_top.pseudoEMetricSpace_edist_inr_inr y y'

@[simp]
theorem edist_inl_inr (x : X) (y : Y) : edist (inl x) (inr y) = ∞ :=
  isMetricCoupling_top.pseudoEMetricSpace_edist_inl_inr x y

@[simp]
theorem edist_inr_inl (x : X) (y : Y) : edist (inr y) (inl x) = ∞ :=
  isMetricCoupling_top.pseudoEMetricSpace_edist_inr_inl y x

theorem isometry_inl : Isometry (inl : X → DisjointSum X Y) := edist_inl_inl

theorem isometry_inr : Isometry (inr : Y → DisjointSum X Y) := edist_inr_inr

instance instIsLengthSpace [IsLengthSpace X] [IsLengthSpace Y] :
    IsLengthSpace (DisjointSum X Y) := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun p q c hc => ?_
  induction p with
  | inl x =>
    induction q with
    | inl x' =>
      obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt
        ((edist_inl_inl x x').symm.trans_lt hc)
      exact ⟨inl ∘ γ, isCurveJoining_comp isometry_inl.continuous hγ,
        (eVariationOn_comp_isometry isometry_inl γ _).trans_lt hlen⟩
    | inr y => simp at hc
  | inr y =>
    induction q with
    | inl x => simp at hc
    | inr y' =>
      obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt
        ((edist_inr_inr y y').symm.trans_lt hc)
      exact ⟨inr ∘ γ, isCurveJoining_comp isometry_inr.continuous hγ,
        (eVariationOn_comp_isometry isometry_inr γ _).trans_lt hlen⟩

end DisjointSum

/-! ### Gluing two spaces -/

section Glue

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {Φ : Z → X} {Ψ : Z → Y}

/-- The relation on the disjoint union of `X` and `Y` that relates `Φ z` to `Ψ z`. -/
def amalgamRel (Φ : Z → X) (Ψ : Z → Y) (p q : DisjointSum X Y) : Prop :=
  ∃ z, p = .inl (Φ z) ∧ q = .inr (Ψ z)

/-- The space obtained from `X` and `Y` by **gluing** `Φ z` with `Ψ z` for all `z`. -/
abbrev Amalgam (Φ : Z → X) (Ψ : Z → Y) : Type _ := MetricQuotient (amalgamRel Φ Ψ)

namespace Amalgam

/-- The map of the first space to the glued space. -/
def inl (Φ : Z → X) (Ψ : Z → Y) (x : X) : Amalgam Φ Ψ := .mk _ (.inl x)

/-- The map of the second space to the glued space. -/
def inr (Φ : Z → X) (Ψ : Z → Y) (y : Y) : Amalgam Φ Ψ := .mk _ (.inr y)

theorem inl_eq_inr (z : Z) : inl Φ Ψ (Φ z) = inr Φ Ψ (Ψ z) :=
  MetricQuotient.mk_eq_of_rel ⟨z, rfl, rfl⟩

theorem lipschitzWith_inl : LipschitzWith 1 (inl Φ Ψ) := fun x x' => by
  simpa [inl] using gluingEDist_le_edist (amalgamRel Φ Ψ) (.inl x) (.inl x')

theorem lipschitzWith_inr : LipschitzWith 1 (inr Φ Ψ) := fun y y' => by
  simpa [inr] using gluingEDist_le_edist (amalgamRel Φ Ψ) (.inr y) (.inr y')

/-- Every point of the glued space comes from one of the two spaces. -/
theorem range_inl_union_range_inr : range (inl Φ Ψ) ∪ range (inr Φ Ψ) = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨p, rfl⟩ := MetricQuotient.mk_surjective p
  induction p with
  | inl x => exact .inl ⟨x, rfl⟩
  | inr y => exact .inr ⟨y, rfl⟩

/-- **The glued space of two length spaces is a length space.** -/
instance instIsLengthSpace [IsLengthSpace X] [IsLengthSpace Y] : IsLengthSpace (Amalgam Φ Ψ) :=
  inferInstance

theorem edist_inl_inr_le (z : Z) (x : X) (y : Y) :
    edist (inl Φ Ψ x) (inr Φ Ψ y) ≤ edist x (Φ z) + edist (Ψ z) y := by
  refine (edist_triangle _ (inl Φ Ψ (Φ z)) _).trans (add_le_add ?_ ?_)
  · simpa using lipschitzWith_inl (Φ := Φ) (Ψ := Ψ) x (Φ z)
  · rw [inl_eq_inr]
    simpa using lipschitzWith_inr (Φ := Φ) (Ψ := Ψ) (Ψ z) y

section Isometric

variable (h : ∀ z z', edist (Φ z) (Φ z') = edist (Ψ z) (Ψ z'))
include h

private theorem isMetricCoupling :
    IsMetricCoupling fun (x : X) (y : Y) => ⨅ z, edist x (Φ z) + edist (Ψ z) y := by
  let := PseudoEMetricSpace.induced Φ ‹_›
  exact (IsMetricCoupling.of_isometry (T := (id : X → X)) (S := Φ) isometry_id fun _ _ => rfl).comp
    (IsMetricCoupling.of_isometry (T := Ψ) (S := (id : Y → Y)) (fun z z' => (h z z').symm)
      isometry_id)

private theorem le_edist_mk (p q : DisjointSum X Y) :
    (isMetricCoupling h).pseudoEMetricSpace.edist p q ≤ gluingEDist (amalgamRel Φ Ψ) p q := by
  refine le_gluingEDist (X := DisjointSum X Y)
    (d := fun p q => (isMetricCoupling h).pseudoEMetricSpace.edist p q)
    (isMetricCoupling h).pseudoEMetricSpace.edist_self
    (isMetricCoupling h).pseudoEMetricSpace.edist_comm
    (isMetricCoupling h).pseudoEMetricSpace.edist_triangle (fun p q => ?_) (fun p q hpq => ?_) p q
  · induction p with
    | inl x =>
      induction q with
      | inl x' =>
        rw [DisjointSum.edist_inl_inl]
        exact ((isMetricCoupling h).pseudoEMetricSpace_edist_inl_inl x x').le
      | inr y => simp
    | inr y =>
      induction q with
      | inl x => simp
      | inr y' =>
        rw [DisjointSum.edist_inr_inr]
        exact ((isMetricCoupling h).pseudoEMetricSpace_edist_inr_inr y y').le
  · obtain ⟨z, rfl, rfl⟩ := hpq
    refine ((isMetricCoupling h).pseudoEMetricSpace_edist_inl_inr (Φ z) (Ψ z)).trans ?_
    exact nonpos_iff_eq_zero.1 (iInf_le_of_le z (by rw [edist_self, edist_self, add_zero]))

/-- **Gluing along isometric subsets**: the distances in the first space do not change. -/
theorem edist_inl_inl (x x' : X) : edist (inl Φ Ψ x) (inl Φ Ψ x') = edist x x' :=
  le_antisymm (by simpa using lipschitzWith_inl (Φ := Φ) (Ψ := Ψ) x x')
    (((isMetricCoupling h).pseudoEMetricSpace_edist_inl_inl x x').ge.trans
      (le_edist_mk h (.inl x) (.inl x')))

/-- **Gluing along isometric subsets**: the distances in the second space do not change. -/
theorem edist_inr_inr (y y' : Y) : edist (inr Φ Ψ y) (inr Φ Ψ y') = edist y y' :=
  le_antisymm (by simpa using lipschitzWith_inr (Φ := Φ) (Ψ := Ψ) y y')
    (((isMetricCoupling h).pseudoEMetricSpace_edist_inr_inr y y').ge.trans
      (le_edist_mk h (.inr y) (.inr y')))

/-- **Gluing along isometric subsets**: the distance between points of the two spaces is the infimum
of the lengths of the ways through one point of the common subset. -/
theorem edist_inl_inr (x : X) (y : Y) :
    edist (inl Φ Ψ x) (inr Φ Ψ y) = ⨅ z, edist x (Φ z) + edist (Ψ z) y :=
  le_antisymm (le_iInf fun z => edist_inl_inr_le z x y)
    (((isMetricCoupling h).pseudoEMetricSpace_edist_inl_inr x y).ge.trans
      (le_edist_mk h (.inl x) (.inr y)))

theorem isometry_inl : Isometry (inl Φ Ψ) := edist_inl_inl h

theorem isometry_inr : Isometry (inr Φ Ψ) := edist_inr_inr h

end Isometric

end Amalgam

end Glue

/-! ### Comparison with Mathlib's glued space -/

section GlueSpace

variable [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty Z] {Φ : Z → X} {Ψ : Z → Y}
  (hΦ : Isometry Φ) (hΨ : Isometry Ψ)

/-- **Comparison with Mathlib's glued space**: for isometric embeddings of a metric space `Z` in `X`
and `Y`, the space `Amalgam Φ Ψ` is isometric to `Metric.GlueSpace hΦ hΨ`. -/
def Amalgam.isometryEquivGlueSpace : Amalgam Φ Ψ ≃ᵢ GlueSpace hΦ hΨ := by
  have h (z z' : Z) : edist (Φ z) (Φ z') = edist (Ψ z) (Ψ z') := by
    rw [hΦ.edist_eq, hΨ.edist_eq]
  have hd (x : X) (y : Y) : edist (Amalgam.inl Φ Ψ x) (Amalgam.inr Φ Ψ y) =
      edist (toGlueL hΦ hΨ x) (toGlueR hΦ hΨ y) := by
    rw [Amalgam.edist_inl_inr h]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (le_iInf fun z => ?_)
    · obtain ⟨z, hz⟩ := LengthSpaces.exists_dist_add_dist_lt_dist_toGlue hΦ hΨ x y
        (NNReal.coe_pos.2 hε)
      refine iInf_le_of_le z ?_
      rw [edist_comm (Ψ z), edist_dist, edist_dist, edist_dist,
        ← ENNReal.ofReal_add dist_nonneg dist_nonneg, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add dist_nonneg ε.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hz.le
    · refine (edist_triangle _ (toGlueL hΦ hΨ (Φ z)) _).trans_eq ?_
      rw [(toGlueL_isometry hΦ hΨ).edist_eq, LengthSpaces.toGlueL_eq_toGlueR,
        (toGlueR_isometry hΦ hΨ).edist_eq]
  have hiso (p q : DisjointSum X Y) : gluingEDist (amalgamRel Φ Ψ) p q =
      edist (Sum.elim (toGlueL hΦ hΨ) (toGlueR hΦ hΨ) p)
        (Sum.elim (toGlueL hΦ hΨ) (toGlueR hΦ hΨ) q) := by
    rcases p with x | y <;> rcases q with x' | y'
    · exact (Amalgam.edist_inl_inl h x x').trans ((toGlueL_isometry hΦ hΨ).edist_eq x x').symm
    · exact hd x y'
    · exact (edist_comm _ _).trans ((hd x' y).trans (edist_comm _ _))
    · exact (Amalgam.edist_inr_inr h y y').trans ((toGlueR_isometry hΦ hΨ).edist_eq y y').symm
  refine MetricQuotient.isometryEquivOfMap
    (Sum.elim (toGlueL hΦ hΨ) (toGlueR hΦ hΨ) : DisjointSum X Y → GlueSpace hΦ hΨ)
    (fun p q => ?_) (fun p q hpq => ?_) (fun w => ?_) fun p q => (hiso p q).le
  · rw [ENNReal.coe_one, one_mul, ← hiso]
    exact gluingEDist_le_edist _ p q
  · obtain ⟨z, rfl, rfl⟩ := hpq
    exact LengthSpaces.toGlueL_eq_toGlueR hΦ hΨ z
  · rcases (LengthSpaces.range_toGlueL_union_range_toGlueR hΦ hΨ).symm.subset (mem_univ w) with
      ⟨x, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨.inl x, rfl⟩, ⟨.inr y, rfl⟩]

@[simp]
theorem Amalgam.isometryEquivGlueSpace_inl (x : X) :
    Amalgam.isometryEquivGlueSpace hΦ hΨ (Amalgam.inl Φ Ψ x) = toGlueL hΦ hΨ x := rfl

@[simp]
theorem Amalgam.isometryEquivGlueSpace_inr (y : Y) :
    Amalgam.isometryEquivGlueSpace hΦ hΨ (Amalgam.inr Φ Ψ y) = toGlueR hΦ hΨ y := rfl

/-- Two length spaces glued along isometric subsets form a length space, for Mathlib's glued space
`Metric.GlueSpace`. -/
theorem isLengthSpace_glueSpace [IsLengthSpace X] [IsLengthSpace Y] :
    IsLengthSpace (GlueSpace hΦ hΨ) :=
  isLengthSpace_of_isometryEquiv (Amalgam.isometryEquivGlueSpace hΦ hΨ).symm

end GlueSpace

end TopComb.MetricGluing
