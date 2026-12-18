module

public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.ProjectiveConf.Flag
public import TauCeti.Topology.Grassmannian.Tautological

public section

/-!
# Splitting a line off a tautological plane

The incidence space of a plane with a line in it is compact. The orthogonal complement of
that line inside the plane depends continuously on the incident pair.
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti Examples ProjectiveConf Set
open scoped RealInnerProductSpace InnerProductSpace

/-- An `(r+1)`-plane together with a line in that plane. -/
abbrev PlaneLine (r n : ℕ) :=
  {z : RGr (r+1) (n+1) × RP n //
    ∃ u : Sphere n, projection n u = z.2 ∧ u.val ∈ z.1.toEuclidean}

/-- The ambient member of the incident pair. -/
@[expose] def planeBase (r n : ℕ) : C(PlaneLine r n, RGr (r+1) (n+1)) :=
  ⟨fun x => x.val.1, by fun_prop⟩

/-- The line in the incident pair. -/
@[expose] def planeLine (r n : ℕ) : C(PlaneLine r n, RP n) :=
  ⟨fun x => x.val.2, by fun_prop⟩

theorem isClosed_planeLine (r n : ℕ) :
    IsClosed {z : RGr (r+1) (n+1) × RP n |
      ∃ u : Sphere n, projection n u = z.2 ∧ u.val ∈ z.1.toEuclidean} := by
  let S := {x : RGr (r+1) (n+1) × Sphere n | x.2.val ∈ x.1.toEuclidean}
  have hs : IsClosed S := by
    simp only [S, ← Submodule.starProjection_eq_self_iff]
    exact isClosed_eq ((finiteGrassmannian.continuous_starProjection_toEuclidean.comp
      continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd))
      (continuous_subtype_val.comp continuous_snd)
  let q : C(RGr (r+1) (n+1) × Sphere n, RGr (r+1) (n+1) × RP n) :=
    (ContinuousMap.id _).prodMap (projection n)
  convert (hs.isCompact.image q.continuous).isClosed using 1
  ext ⟨V, l⟩
  constructor
  · rintro ⟨u, hu, hv⟩
    exact ⟨(V, u), hv, Prod.ext rfl hu⟩
  · rintro ⟨⟨W, u⟩, hu, h⟩
    change (W, projection n u) = (V, l) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨u, rfl, hu⟩

instance (r n : ℕ) : CompactSpace (PlaneLine r n) :=
  isCompact_iff_compactSpace.mp (isClosed_planeLine r n).isCompact

variable {r n : ℕ}

private def rest (x : PlaneLine r n) : RGr r (n+1) := by
  let u := x.property.choose
  have hu : (ℝ ∙ u.val) ≤ x.val.1.toEuclidean :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr x.property.choose_spec.2
  have hne : u.val ≠ 0 := by
    intro he
    have := inner_self_sphere u
    simp [he] at this
  let e := WithLp.linearEquiv 2 ℝ (Fin (n+1) → ℝ)
  refine ⟨((ℝ ∙ u.val)ᗮ ⊓ x.val.1.toEuclidean).map e.toLinearMap,
    (e.finrank_map_eq _).trans (Submodule.finrank_add_inf_finrank_orthogonal' hu ?_)⟩
  rw [finrank_span_singleton hne, finiteGrassmannian.finrank_toEuclidean, Nat.add_comm]

private lemma rest_eq (x : PlaneLine r n) (u : Sphere n) (hu : projection n u = planeLine r n x) :
    (rest x).toEuclidean = (ℝ ∙ u.val)ᗮ ⊓ x.val.1.toEuclidean := by
  have h : (ℝ ∙ u.val) = (ℝ ∙ x.property.choose.val) := by
    rcases (projection_eq_iff u _).mp (hu.trans x.property.choose_spec.1.symm) with e | e
    · rw [e]
    · rw [e]
      change (ℝ ∙ -x.property.choose.val) = _
      apply le_antisymm
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        simpa only [neg_neg] using
          Submodule.neg_mem (ℝ ∙ -x.property.choose.val) (Submodule.mem_span_singleton_self _)
  rw [h]
  ext v
  rw [finiteGrassmannian.mem_toEuclidean]
  exact Submodule.mem_map_equiv (e := WithLp.linearEquiv 2 ℝ (Fin (n+1) → ℝ)) _

private lemma continuous_rest (r n : ℕ) : Continuous (rest (r := r) (n := n)) := by
  let S := {z : (PlaneLine r n × RGr r (n+1)) × Sphere n | projection n z.2 = planeLine r n z.1.1 ∧
    ∀ v : Vec n, ⟪z.2.val, z.1.2.toEuclidean.starProjection v⟫ = 0 ∧
      (planeBase r n z.1.1).toEuclidean.starProjection (z.1.2.toEuclidean.starProjection v) =
        z.1.2.toEuclidean.starProjection v}
  have hs : IsClosed S := by
    dsimp only [S]
    rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun v => ?_
    have hc : Continuous fun z : (PlaneLine r n × RGr r (n+1)) × Sphere n =>
        z.1.2.toEuclidean.starProjection v :=
      (finiteGrassmannian.continuous_starProjection_toEuclidean.comp
        (continuous_snd.comp continuous_fst)).clm_apply continuous_const
    rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_eq (Continuous.inner (by fun_prop) hc) continuous_const) ?_
    exact isClosed_eq ((finiteGrassmannian.continuous_starProjection_toEuclidean.comp
      ((planeBase r n).continuous.comp (continuous_fst.comp continuous_fst))).clm_apply hc) hc
  apply continuous_of_isClosed_graph
  convert (hs.isCompact.image continuous_fst).isClosed using 1
  ext ⟨x, W⟩
  change rest x = W ↔ _
  constructor
  · rintro rfl
    let u := x.property.choose
    have he : projection n u = planeLine r n x := x.property.choose_spec.1
    refine ⟨((x, rest x), u), ⟨he, fun v => ?_⟩, rfl⟩
    have h := (rest x).toEuclidean.starProjection_apply_mem v
    have h : (rest x).toEuclidean.starProjection v ∈
        (ℝ ∙ u.val)ᗮ ⊓ x.val.1.toEuclidean := by rw [← rest_eq x u he]; exact h
    exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mp h.1,
      Submodule.starProjection_eq_self_iff.mpr h.2⟩
  · rintro ⟨⟨⟨y, V⟩, u⟩, ⟨hu, hv⟩, he⟩
    change (y, V) = (x, W) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    apply finiteGrassmannian.toEuclidean_injective
    symm
    apply Submodule.eq_of_le_of_finrank_le _ (by simp)
    rw [rest_eq y u hu]
    intro v h
    have hv' : ⟪u.val, V.toEuclidean.starProjection v⟫ = 0 ∧
        y.val.1.toEuclidean.starProjection (V.toEuclidean.starProjection v) =
          V.toEuclidean.starProjection v := hv v
    rw [Submodule.starProjection_eq_self_iff.mpr h] at hv'
    exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv'.1,
      Submodule.starProjection_eq_self_iff.mp hv'.2⟩

/-- The orthogonal complement of the marked line inside its plane. -/
def planeRest (r n : ℕ) : C(PlaneLine r n, RGr r (n+1)) :=
  ⟨rest, continuous_rest r n⟩

theorem planeRest_le (x : PlaneLine r n) :
    (planeRest r n x).toEuclidean ≤ (planeBase r n x).toEuclidean := by
  change (rest x).toEuclidean ≤ x.val.1.toEuclidean
  rw [rest_eq x x.property.choose x.property.choose_spec.1]
  exact inf_le_right

theorem planeLine_mem (x : PlaneLine r n) (u : Sphere n) (hu : projection n u = planeLine r n x) :
    u.val ∈ (planeBase r n x).toEuclidean ∧
      ∀ v ∈ (planeRest r n x).toEuclidean, ⟪u.val, v⟫ = 0 := by
  constructor
  · rcases (projection_eq_iff u _).mp (hu.trans x.property.choose_spec.1.symm) with e | e
    · rw [e]
      exact x.property.choose_spec.2
    · rw [e]
      exact Submodule.neg_mem _ x.property.choose_spec.2
  · change ∀ v ∈ (rest x).toEuclidean, ⟪u.val, v⟫ = 0
    rw [rest_eq x u hu]
    exact fun _ hv => Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv.1

end TopComb.Geometry
