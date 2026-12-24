module

public import TopComb.Cohomology.DoubleCover.Transfer

/-!
# The kernel of the pullback to a double cover

Let `p : E → B` be a principal double cover with path-connected total space. The kernel of the map
`p* : H¹(B; 𝔽₂) → H¹(E; 𝔽₂)` consists of `0` and the characteristic class `w₁`
(`TopComb.Height.DoubleCover.pull_eq_zero_iff`). In particular, if `E` is contractible, then `w₁`
is the only nonzero element of `H¹(B; 𝔽₂)`
(`TopComb.Height.DoubleCover.eq_w₁_iff_ne_zero_of_contractibleSpace`). This applies to the
infinite real projective space and to the classifying space of the group with two elements.
-/

@[expose] public section

noncomputable section

namespace TopComb.Height.DoubleCover

open CategoryTheory Topology TauCeti
open scoped Simplicial

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ)

/-- The kernel of the map `H¹(B; 𝔽₂) → H¹(E; 𝔽₂)` for a principal double cover `p : E → B` with
path-connected total space consists of `0` and the class `w₁`. -/
theorem pull_eq_zero_iff [PathConnectedSpace E] (x : H B 1) :
    TopCat.singularCohomologyMap (TopCat.ofHom p) 1 x = 0 ↔ x = 0 ∨ x = w₁ hp := by
  constructor
  swap
  · rintro (rfl | rfl)
    · exact map_zero _
    · exact pull_class_zero hp _
  intro hx
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (cl (Sing B))).1 inferInstance x
  -- a primitive on the total space
  obtain ⟨b, hb⟩ := (cob _ _).1 ((map_cl (singMap p) z).symm.trans hx)
  let c (e : E) : F := b (TopCat.toSSetObj₀Equiv.symm e)
  have hc (t : E₁ E) : edge z ((singMap p).app _ t) = c (lst t) - c (fst t) := by
    rw [← edge_map, hb]
    unfold c lst fst
    rw [← TauCeti.TopCat.toSSetObj₀Equiv_δ_zero, ← TauCeti.TopCat.toSSetObj₀Equiv_δ_one]
    simp
  -- its change under the involution is constant
  have hd (a a' : E) : c ((-1 : ℤˣ) • a') - c a' = c ((-1 : ℤˣ) • a) - c a := by
    let γ := PathConnectedSpace.somePath a a'
    let t : E₁ E := TauCeti.TopCat.simplex₁ (X := TopCat.of E) γ.toContinuousMap
    have h₀ : fst t = a :=
      (TauCeti.TopCat.source₁_simplex₁ (X := TopCat.of E) γ.toContinuousMap).trans γ.source
    have h₁ : lst t = a' :=
      (TauCeti.TopCat.target₁_simplex₁ (X := TopCat.of E) γ.toContinuousMap).trans γ.target
    have h := (hc ((singMap (deck hp (-1))).app _ t)).symm.trans
      ((congrArg (edge z) (project_deck hp (-1) 1 t)).trans (hc t))
    rw [target_map, source_map, h₀, h₁, deck_apply, deck_apply] at h
    linear_combination h
  let a₀ : E := Classical.arbitrary E
  rcases bit (c ((-1 : ℤˣ) • a₀) - c a₀) with h0 | h1
  · -- the primitive descends
    left
    have hinv (e : E) (g : ℤˣ) : c (g • e) = c e := by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [one_smul]
      · exact sub_eq_zero.1 ((hd a₀ e).trans h0)
    let β (y : B) : F := c (hp.surjective y).choose
    have hβ (e : E) : β (p e) = c e := by
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (hp.surjective (p e)).choose_spec
      exact (congrArg c hg.symm).trans (hinv e g)
    refine (cob _ _).2 ⟨fun v ↦ β (TopCat.toSSetObj₀Equiv v), fun s ↦ ?_⟩
    obtain ⟨t, rfl⟩ := simplex_surj hp 1 s
    rw [hc]
    dsimp only
    rw [TauCeti.TopCat.toSSetObj₀Equiv_δ_zero ((singMap p).app _ t),
      TauCeti.TopCat.toSSetObj₀Equiv_δ_one ((singMap p).app _ t)]
    change _ = β (lst ((singMap p).app _ t)) - β (fst ((singMap p).app _ t))
    rw [target_map, source_map, hβ, hβ]
  · -- the primitive is a labelling of the sheets
    right
    let l : Label E := ⟨c, fun e ↦ by linear_combination (hd a₀ e).trans h1⟩
    rw [← class_eq_w₁ hp l]
    apply congrArg (cl _)
    apply HomologicalComplex.moduleCat_iCycles_injective
    apply (valC _ 1).injective
    funext s
    change edge z s = edge (cocycle hp l) s
    obtain ⟨t, rfl⟩ := simplex_surj hp 1 s
    rw [edge_cocycle, parity_lift, hc]

/-- If the total space of a principal double cover `p : E → B` is path-connected and
`H¹(E; 𝔽₂) = 0`, then an element of `H¹(B; 𝔽₂)` is the class `w₁` if and only if it is not zero. -/
theorem eq_w₁_iff_ne_zero [PathConnectedSpace E] [Subsingleton (H E 1)] (x : H B 1) :
    x = w₁ hp ↔ x ≠ 0 := by
  refine ⟨?_, fun h ↦ ((pull_eq_zero_iff hp x).1 (Subsingleton.elim _ _)).resolve_left h⟩
  rintro rfl
  exact w₁_ne_zero_of_joined hp (PathConnectedSpace.joined (Classical.arbitrary E) _)

/-- If the total space of a principal double cover `p : E → B` is contractible, for example if `B` is
the classifying space of the group with two elements, then `w₁` is the only nonzero element of
`H¹(B; 𝔽₂)`. -/
theorem eq_w₁_iff_ne_zero_of_contractibleSpace [ContractibleSpace E] (x : H B 1) :
    x = w₁ hp ↔ x ≠ 0 :=
  have : Subsingleton (H E 1) := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_contractibleSpace R F R (TopCat.of E) one_ne_zero)
  eq_w₁_iff_ne_zero hp x

end TopComb.Height.DoubleCover
