module

public import TopComb.Covering.JoinSphereHomeomorph
public import TopComb.Index.Antipodal
public import TopComb.OrderedCellComplexes.Examples
public import TopComb.Trisp.QuotientComplex

/-!
# A simplicial cell complex of `ℝPⁿ` with `2ⁿ` cells of dimension `n`

The quotient of the boundary of the `(n + 1)`-dimensional cross-polytope by the antipodal action is
a simplicial cell complex homeomorphic to `ℝPⁿ` with `n + 1` vertices and `2ⁿ` cells of dimension
`n`. So the bound `TopComb.two_pow_le_card_cells_realProjectiveSpace` is sharp for every `n`.

## Main results

* `TopComb.crosspolytopeQuotient`: the quotient of the boundary of the cross-polytope;
* `TopComb.crosspolytopeQuotientHomeomorph`: its space is homeomorphic to `ℝPⁿ`;
* `TopComb.card_cells_crosspolytopeQuotient`: it has exactly `2ⁿ` cells of dimension `n`;
* `TopComb.exists_card_cells_realProjectiveSpace_eq`: the summary;
* `TopComb.succ_le_card_vertices_realProjectiveSpace`: no simplicial cell complex homeomorphic to
  `ℝPⁿ` has fewer than `n + 1` vertices.

## References

* S. Avvakumov, R. Karasev, *Tensor rank of the determinant and periodic triangulations of `ℝⁿ`*,
  arXiv:2509.22333.
-/

@[expose] public section

noncomputable section

open MulAction TauCeti TauCeti.SetLike
open scoped LinearAlgebra.Projectivization

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

namespace TopComb

open JoinSphere

/-- If a vertex of the cross-polytope and its translate lie in a face, they are equal. -/
theorem conditionA_joinSphereCx_two (d m : ℕ) : Smith.ConditionA (joinSphereCx 2 d m) (Cyc 2) := by
  rw [Smith.conditionA_iff_conditionA']
  rintro g s hs ⟨j, t⟩ hv hgv
  obtain ⟨u, hu⟩ := (mem_joinSphereCx.1 hs).2.1 j
  have key : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b := by decide
  exact congrArg (Sigma.mk j) (key _ _ u (fun h ↦ hu (h ▸ hgv)) fun h ↦ hu (h ▸ hv))

/-- **The quotient of the boundary of the `(n + 1)`-dimensional cross-polytope** by the antipodal
action, as a simplicial cell complex. -/
def crosspolytopeQuotient (n : ℕ) :
    GeneralizedComplex (orbitRel.Quotient (Cyc 2) (Vert 2 (n + 1))) :=
  quotientComplex (joinSphereCx 2 (n + 1) n) (Cyc 2) (conditionA_joinSphereCx_two _ _)

/-- The orbit space of the antipodal action on the boundary of the cross-polytope is `ℝPⁿ`. -/
theorem nonempty_orbitSpace_homeomorph_realProjectiveSpace (n : ℕ) :
    Nonempty (orbitRel.Quotient (Cyc 2) (joinSphereCx 2 (n + 1) n).Realization ≃ₜ
      RealProjectiveSpace n) := by
  have hcases : ∀ g : Cyc 2, g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by decide
  let e := realizationHomeomorphSphere n
  let f (z : (joinSphereCx 2 (n + 1) n).Realization) : RealProjectiveSpace n :=
    RealProjectiveSpace.mk n (e z)
  have hf : Continuous f := (RealProjectiveSpace.isCoveringMap_mk n).continuous.comp e.continuous
  let F : orbitRel.Quotient (Cyc 2) (joinSphereCx 2 (n + 1) n).Realization →
      RealProjectiveSpace n := Quotient.lift f (by
    rintro _ z ⟨g, rfl⟩
    rcases hcases g with rfl | rfl
    · exact congrArg f (one_smul _ z)
    · exact (congrArg _ (realizationHomeomorphSphere_smul z)).trans
        (RealProjectiveSpace.mk_neg n _))
  have hF : Continuous F := hf.quotient_lift _
  have hb : Function.Bijective F := by
    constructor
    · intro a b hab
      obtain ⟨z, rfl⟩ := Quotient.exists_rep a
      obtain ⟨w, rfl⟩ := Quotient.exists_rep b
      rcases (RealProjectiveSpace.mk_eq_mk_iff n _ _).1 hab with h | h
      · exact congrArg _ (e.injective h)
      · exact Quotient.sound ⟨Multiplicative.ofAdd (1 : ZMod 2),
          e.injective ((realizationHomeomorphSphere_smul w).trans h.symm)⟩
    · intro p
      obtain ⟨x, rfl⟩ := RealProjectiveSpace.mk_surjective n p
      obtain ⟨z, rfl⟩ := e.surjective x
      exact ⟨Quotient.mk _ z, rfl⟩
  have : CompactSpace (orbitRel.Quotient (Cyc 2) (joinSphereCx 2 (n + 1) n).Realization) :=
    Quotient.compactSpace
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb)⟩

/-- **The space of the quotient of the boundary of the cross-polytope is `ℝPⁿ`.** -/
def crosspolytopeQuotientHomeomorph (n : ℕ) :
    (crosspolytopeQuotient n).Space ≃ₜ ℙ ℝ (Fin (n + 1) → ℝ) :=
  (quotientComplexHomeomorph _ _ (conditionA_joinSphereCx_two _ _)).symm.trans
    ((nonempty_orbitSpace_homeomorph_realProjectiveSpace n).some.trans
      (RealProjectiveSpace.homeomorphProjectivization n))

/-- The quotient of the boundary of the cross-polytope has at most `2ⁿ` cells of dimension `n`:
each orbit of facets has a representative that contains a fixed vertex. -/
theorem card_cells_crosspolytopeQuotient_le (n : ℕ) :
    ENat.card {σ : (crosspolytopeQuotient n).Cell //
      ((crosspolytopeQuotient n).vert σ).card = n + 1} ≤ 2 ^ n := by
  let σ (t : Fin (n + 1) → ZMod 2) : Face (joinSphereCx 2 (n + 1) n) :=
    ⟨facet t, facet_mem_joinSphereCx t (by simp)⟩
  have hsurj : ∀ τ : {σ : (crosspolytopeQuotient n).Cell //
      ((crosspolytopeQuotient n).vert σ).card = n + 1},
      ∃ t : Fin n → ZMod 2, simplexOrbitMk (Cyc 2) (σ (Fin.cons 0 t)) = τ.1 := by
    classical
    rintro ⟨α, hα⟩
    obtain ⟨τ, rfl⟩ := SimplexOrbit.mk_surjective α
    have h1 : n + 1 ≤ τ.1.card := hα.symm.le.trans
      ((congrArg Finset.card (SimplexOrbit.vert_mk τ)).le.trans Finset.card_image_le)
    obtain ⟨t, ht⟩ := eq_facet_of_card (mem_joinSphereCx.1 τ.2).2.1 (by simpa using h1)
    refine ⟨fun i ↦ -t 0 + t i.succ, SimplexOrbit.mk_eq_mk_iff.2
      ⟨Multiplicative.ofAdd (-t 0), Subtype.ext ?_⟩⟩
    change τ.1.map _ = facet _
    rw [ht, smul_facet]
    refine congrArg facet (funext fun i ↦ ?_)
    cases i using Fin.cases with
    | zero => exact neg_add_cancel _
    | succ i => rfl
  choose f hf using hsurj
  have hinj : Function.Injective f := fun a b h ↦
    Subtype.ext ((hf a).symm.trans ((congrArg (fun t ↦ simplexOrbitMk (Cyc 2)
      (σ (Fin.cons 0 t))) h).trans (hf b)))
  refine (ENat.card_le_card_of_injective hinj).trans_eq ?_
  simp [ENat.card_eq_coe_fintype_card, ZMod.card]

/-- **The quotient of the boundary of the cross-polytope has exactly `2ⁿ` cells of dimension
`n`.** -/
theorem card_cells_crosspolytopeQuotient (n : ℕ) :
    ENat.card {σ : (crosspolytopeQuotient n).Cell //
      ((crosspolytopeQuotient n).vert σ).card = n + 1} = 2 ^ n :=
  (card_cells_crosspolytopeQuotient_le n).antisymm
    (two_pow_le_card_cells_realProjectiveSpace _ (crosspolytopeQuotientHomeomorph n))

/-- The quotient of the boundary of the `(n + 1)`-dimensional cross-polytope has `n + 1`
vertices. -/
theorem card_vertices_crosspolytopeQuotient (n : ℕ) :
    Nat.card (orbitRel.Quotient (Cyc 2) (Vert 2 (n + 1))) = n + 1 := by
  let f : orbitRel.Quotient (Cyc 2) (Vert 2 (n + 1)) → Fin (n + 1) :=
    Quotient.lift Sigma.fst (by rintro _ v ⟨g, rfl⟩; rfl)
  have hf : Function.Bijective f := by
    refine ⟨fun a b h ↦ ?_, fun i ↦ ⟨Quotient.mk _ ⟨i, 0⟩, rfl⟩⟩
    obtain ⟨⟨i, s⟩, rfl⟩ := Quotient.exists_rep a
    obtain ⟨⟨j, t⟩, rfl⟩ := Quotient.exists_rep b
    obtain rfl : i = j := h
    refine Quotient.sound ⟨Multiplicative.ofAdd (s - t), ?_⟩
    exact congrArg (Sigma.mk i) (sub_add_cancel s t)
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

/-- **The bound for `ℝPⁿ` is sharp**: there is a simplicial cell complex homeomorphic to `ℝPⁿ` with
`n + 1` vertices and exactly `2ⁿ` cells of dimension `n`. This is the example after Theorem 1.1 of
arXiv:2509.22333. -/
theorem exists_card_cells_realProjectiveSpace_eq (n : ℕ) :
    ∃ (V : Type) (K : GeneralizedComplex V), Nonempty (K.Space ≃ₜ ℙ ℝ (Fin (n + 1) → ℝ)) ∧
      Nat.card V = n + 1 ∧ ENat.card {σ : K.Cell // (K.vert σ).card = n + 1} = 2 ^ n :=
  ⟨_, crosspolytopeQuotient n, ⟨crosspolytopeQuotientHomeomorph n⟩,
    card_vertices_crosspolytopeQuotient n, card_cells_crosspolytopeQuotient n⟩

/-- A simplicial cell complex homeomorphic to `ℝPⁿ` has at least `n + 1` vertices. So the quotient of
the boundary of the cross-polytope has the least possible number of vertices, as stated after
Theorem 1.1 of arXiv:2509.22333. -/
theorem succ_le_card_vertices_realProjectiveSpace {n : ℕ} {V : Type} (K : GeneralizedComplex V)
    (e : K.Space ≃ₜ ℙ ℝ (Fin (n + 1) → ℝ)) : ((n + 1 : ℕ) : ℕ∞) ≤ ENat.card V := by
  have h := two_pow_le_card_cells_realProjectiveSpace K e
  obtain ⟨σ, hσ⟩ : Nonempty {σ : K.Cell // (K.vert σ).card = n + 1} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [ENat.card_eq_zero_iff_empty _ |>.2 hne] at h
    exact absurd h (by simp)
  rw [← hσ, ← Set.encard_coe_eq_coe_finsetCard]
  exact (Set.encard_le_encard (Set.subset_univ _)).trans_eq (Set.encard_univ V)

end TopComb
