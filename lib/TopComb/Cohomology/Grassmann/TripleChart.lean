module

public import TopComb.Cohomology.Grassmann.FlagPlane
public import TopComb.Cohomology.Grassmann.PairIncidence
public import TopComb.Cohomology.Grassmann.PlaneLine
public import TopComb.Cohomology.Grassmann.ProjectiveChart

public section

/-!
# Ordered orthogonal triples of lines

After choosing a line in a three-plane, choose an orthogonal pair spanning
its complement. The second choice gives a projective line bundle.
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti Examples ProjectiveConf Postnikov
open scoped RealInnerProductSpace

/-- A three-plane with a marked line and an orthogonal pair spanning its complement. -/
abbrev ThreeFlag (n : ℕ) :=
  {z : PlaneLine 2 n × Fl n //
    planeRest 2 n z.1 = flagPlaneIn (n := n) (N := n+1) le_rfl z.2}

instance (n : ℕ) : CompactSpace (ThreeFlag n) := by
  have h : IsClosed {z : PlaneLine 2 n × Fl n |
      planeRest 2 n z.1 = flagPlaneIn (n := n) (N := n+1) le_rfl z.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact isCompact_iff_compactSpace.mp h.isCompact

/-- Forget the splitting of the orthogonal complement. -/
@[expose] def threeFst (n : ℕ) : C(ThreeFlag n, PlaneLine 2 n) :=
  ⟨fun z => z.val.1, by fun_prop⟩

/-- The pair of remaining lines. -/
@[expose] def threeSnd (n : ℕ) : C(ThreeFlag n, Fl n) :=
  ⟨fun z => z.val.2, by fun_prop⟩

/-- Projective charts for the choice of a line in the orthogonal complement. -/
theorem three_charts (n : ℕ) :
    ∃ w : Height.H (ThreeFlag n) 1, ∀ b : PlaneLine 2 n,
      ∃ U : Set (PlaneLine 2 n), IsOpen U ∧ b ∈ U ∧
        ∃ e : (↥U × RP 1) ≃ₜ ↥(threeFst n ⁻¹' U),
          (∀ z, threeFst n (e z).val = z.1.val) ∧
          ∀ x : U, pull (⟨fun y : RP 1 => (e (x,y)).val, by fun_prop⟩ : C(RP 1, ThreeFlag n))
            Height.R 1 w = antipodalClass 1 := by
  let f := flagPlaneIn (n := n) (N := n+1) le_rfl
  obtain ⟨hi, hm⟩ := pair_incidence f flagPlaneIn_proj₂
  let l : C(ThreeFlag n, RP n) := ⟨fun z => (threeSnd n z).val.1, by fun_prop⟩
  refine ⟨pull l Height.R 1 (rpClass n),
    ProjectiveChart.exists_chart (d := 1) (planeRest 2 n) (threeFst n) l ?_ ?_⟩
  · intro z y h
    obtain ⟨hp, hl⟩ := Prod.mk.inj h
    refine Subtype.ext (Prod.ext hp (hi (Prod.ext ?_ hl)))
    exact z.property.symm.trans ((congrArg (planeRest 2 n) hp).trans y.property)
  · intro b u
    rw [hm]
    constructor
    · rintro ⟨z, hz, hl⟩
      exact ⟨⟨(b,z), hz.symm⟩, rfl, hl⟩
    · rintro ⟨z, hz, hl⟩
      exact ⟨threeSnd n z, z.property.symm.trans (congrArg (planeRest 2 n) hz), hl⟩

/-- The marked line is orthogonal to each of the remaining two lines. -/
theorem three_orthogonal (n : ℕ) (z : ThreeFlag n) :
    cosSq n (planeLine 2 n (threeFst n z), (threeSnd n z).val.1) = 0 ∧
    cosSq n (planeLine 2 n (threeFst n z), (threeSnd n z).val.2) = 0 := by
  rcases z with ⟨⟨x, ⟨y, hy⟩⟩, hxy⟩
  obtain ⟨⟨v, w⟩, rfl⟩ := (isOpenQuotientMap_proj₂ n).surjective y
  obtain ⟨u, hu⟩ := (isOpenQuotientMap_projection n).surjective (planeLine 2 n x)
  obtain ⟨g, hg, hspan⟩ := pair_span v w hy
  have hr : (planeRest 2 n x).toEuclidean = Submodule.span ℝ {v.val, w.val} := by
    rw [hxy, flagPlaneIn_proj₂ v w hy g hg, hspan]
  have ho := (planeLine_mem x u hu).2
  rw [hr] at ho
  change cosSq n (planeLine 2 n x, projection n v) = 0 ∧
    cosSq n (planeLine 2 n x, projection n w) = 0
  rw [← hu]
  change cosSq n (proj₂ n (u,v)) = 0 ∧ cosSq n (proj₂ n (u,w)) = 0
  rw [cosSq_proj₂, cosSq_proj₂, sq_eq_zero_iff, sq_eq_zero_iff]
  exact ⟨ho v.val (Submodule.subset_span (by simp)), ho w.val (Submodule.subset_span (by simp))⟩

end TopComb.Geometry
