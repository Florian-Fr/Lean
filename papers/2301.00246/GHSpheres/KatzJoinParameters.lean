module

public import TopComb.Spaces.QuotientJoinTopology
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

/-!
# Parameters for the join in Remark 5.7

The mass of the first factor is the join parameter. Finite supports give
coordinates without any finiteness hypothesis on the complexes.
-/

@[expose] public section

noncomputable section

namespace GHSpheres.Katz.Join

open TopComb AbstractSimplicialComplex
open scoped unitInterval

variable {α β : Type*} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

def total (x : α →₀ ℝ) := x.sum fun _ a => a

theorem total_smul (c : ℝ) (x : α →₀ ℝ) : total (c • x) = c * total x := by
  rw [total, Finsupp.sum_smul_index (fun _ => rfl)]
  exact (Finset.mul_sum ..).symm

theorem total_sum (x : α →₀ ℝ) (y : β →₀ ℝ) :
    total (x.sumElim y) = total x + total y :=
  Finsupp.sum_sumElim x y (fun _ a => a)

/-- Join coordinates with left weight `t` and right weight `1 - t`. -/
def interpolate (x : K.Realization) (y : L.Realization) (t : I) :
    (K.join L).Realization := by
  let z := (t.val • x.1).sumElim ((1 - t.val) • y.1)
  have ht : total z = 1 := by
    rw [total_sum, total_smul, total_smul, show total x.1 = 1 from Realization.sum_eq_one K x,
      show total y.1 = 1 from Realization.sum_eq_one L y]
    ring
  refine ⟨z, TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨?_, ht, ?_⟩⟩
  · rintro (a | b)
    · exact mul_nonneg t.2.1 (Realization.nonneg K x a)
    exact mul_nonneg (sub_nonneg.mpr t.2.2) (Realization.nonneg L y b)
  refine ((K.join L).isRelLowerSet_faces
    (disjSum_mem_join (support_mem K x) (support_mem L y))).2 ?_ ?_
  · exact Finset.disjSum_mono Finsupp.support_smul Finsupp.support_smul
  exact Finsupp.support_nonempty_iff.mpr fun hz => by simp [hz, total] at ht

private theorem as_normalized [Nonempty α] (v : α →₀ ℝ) (hv : ∀ a, 0 ≤ v a)
    (hf : v.support = ∅ ∨ v.support ∈ K) :
    ∃ x : K.Realization, total v • x.1 = v := by
  by_cases h : v = 0
  · exact ⟨K.vertex (Classical.arbitrary α), by simp [h, total]⟩
  have hp : 0 < total v := by
    apply Finset.sum_pos
    · exact fun i hi => lt_of_le_of_ne (hv i) (Finsupp.mem_support_iff.mp hi).symm
    exact Finsupp.support_nonempty_iff.mpr h
  have hmem := hf.resolve_left (mt Finsupp.support_eq_empty.mp h)
  refine ⟨⟨(total v)⁻¹ • v, TauCeti.mem_standardGeometricComplex_space_iff.mpr
    ⟨fun a => mul_nonneg (inv_nonneg.mpr hp.le) (hv a), ?_, ?_⟩⟩, ?_⟩
  · exact (total_smul _ v).trans (inv_mul_cancel₀ hp.ne')
  · rwa [Finsupp.support_smul_eq (inv_ne_zero hp.ne')]
  exact smul_inv_smul₀ hp.ne' v


/-- Every point of a simplicial join has interpolation parameters. -/
theorem representation [Nonempty α] [Nonempty β] (z : (K.join L).Realization) :
    ∃ (x : K.Realization) (y : L.Realization) (t : I), interpolate x y t = z := by
  let u := z.1.comapDomain Sum.inl Sum.inl_injective.injOn
  let v := z.1.comapDomain Sum.inr Sum.inr_injective.injOn
  have hu : ∀ a, 0 ≤ u a := fun a => Realization.nonneg _ z (.inl a)
  have hv : ∀ b, 0 ≤ v b := fun b => Realization.nonneg _ z (.inr b)
  have hz : u.sumElim v = z.1 := Finsupp.comapDomain_sumElim_comapDomain _
  have ht : total u + total v = 1 :=
    (total_sum u v).symm.trans ((congrArg total hz).trans (Realization.sum_eq_one _ z))
  have h₁ : u.support = z.1.support.toLeft := by ext a; simp [u]
  have h₂ : v.support = z.1.support.toRight := by ext b; simp [v]
  obtain ⟨-, h₃, h₄⟩ := mem_join_iff.mp (support_mem _ z)
  obtain ⟨x, hx⟩ := as_normalized (K := K) u hu (h₁.symm ▸ h₃)
  obtain ⟨y, hy⟩ := as_normalized (K := L) v hv (h₂.symm ▸ h₄)
  have hnv : 0 ≤ total v := Finset.sum_nonneg fun i _ => hv i
  let t : I := ⟨total u, Finset.sum_nonneg fun i _ => hu i, by linarith⟩
  refine ⟨x, y, t, Subtype.ext ?_⟩
  change (total u • x.1).sumElim ((1 - total u) • y.1) = z.1
  rw [show 1 - total u = total v by linarith, hx, hy, hz]


theorem interpolate_zero (x x' : K.Realization) (y : L.Realization) :
    interpolate x y 0 = interpolate x' y 0 := by
  apply Subtype.ext
  simp [interpolate]

theorem interpolate_one (x : K.Realization) (y y' : L.Realization) :
    interpolate x y 1 = interpolate x y' 1 := by
  apply Subtype.ext
  simp [interpolate]

/-- The only ambiguities are the collapsed factors at the endpoints. -/
theorem unique {x x' : K.Realization} {y y' : L.Realization} {t t' : I}
    (h : interpolate x y t = interpolate x' y' t') :
    QuotientJoin.mk (x, y, t) = QuotientJoin.mk (x', y', t') := by
  have he := congrArg (fun z : (K.join L).Realization =>
    z.1.comapDomain Sum.inl Sum.inl_injective.injOn) h
  have hl : t.val • x.1 = t'.val • x'.1 := by
    simpa only [interpolate, Finsupp.comapDomain_inl_sumElim] using he
  have ht : t = t' := by
    have hs := congrArg total hl
    rw [total_smul, total_smul, show total x.1 = 1 from Realization.sum_eq_one K x,
      show total x'.1 = 1 from Realization.sum_eq_one K x', mul_one, mul_one] at hs
    exact Subtype.ext hs
  subst t'
  by_cases hz : t = 0
  · subst t
    have hr := congrArg (fun z : (K.join L).Realization =>
      z.1.comapDomain Sum.inr Sum.inr_injective.injOn) h
    have : y = y' := by
      apply Subtype.ext
      simpa only [interpolate, Finsupp.comapDomain_inr_sumElim,
        show ((0 : I).val) = 0 from rfl, sub_zero,
        one_smul] using hr
    subst y'
    exact QuotientJoin.mk_zero _ _ _
  have hn : t.val ≠ 0 := fun he => hz (Subtype.ext he)
  have hxx : x = x' := Subtype.ext (smul_right_injective _ hn hl)
  subst x'
  by_cases ho : t = 1
  · subst t
    exact QuotientJoin.mk_one _ _ _
  have hr := congrArg (fun z : (K.join L).Realization =>
    z.1.comapDomain Sum.inr Sum.inr_injective.injOn) h
  have hy : (1 - t.val) • y.1 = (1 - t.val) • y'.1 := by
    simpa only [interpolate, Finsupp.comapDomain_inr_sumElim] using hr
  have ht' : (1 - t.val) ≠ 0 := fun he => ho (Subtype.ext (sub_eq_zero.mp he).symm)
  have hyy : y = y' := Subtype.ext (smul_right_injective _ ht' hy)
  rw [hyy]

/-- The parameter class of a point in the weak realization. -/
def extract [Nonempty α] [Nonempty β] (z : (K.join L).Realization) :
    QuotientJoin K.Realization L.Realization :=
  let h := representation z
  QuotientJoin.mk (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)

theorem extract_interpolate [Nonempty α] [Nonempty β] (x : K.Realization)
    (y : L.Realization) (t : I) :
    extract (interpolate x y t) = QuotientJoin.mk (x, y, t) :=
  unique (representation _).choose_spec.choose_spec.choose_spec

end GHSpheres.Katz.Join
