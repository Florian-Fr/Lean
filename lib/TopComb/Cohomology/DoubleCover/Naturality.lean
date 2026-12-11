module

public import TopComb.Cohomology.DoubleCover.Class
public import TopComb.Cohomology.ModTwo.Basic

@[expose] public section

/-!
# The characteristic class `w₁` of a double cover

The class of the sheet cocycle does not depend on the labels; it is the characteristic class
`Height.DoubleCover.w₁`, and equivariant maps of double covers pull it back
(`Height.DoubleCover.w₁_natural`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CoverClassNaturality.lean`.
-/

noncomputable section

namespace TopComb.Height.DoubleCover

open CategoryTheory TauCeti Topology
open scoped Simplicial
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E,B)} (hp : IsQuotientCoveringMap p ℤˣ)

include hp in
private theorem invariant_descends {A : Type} (f : E → A) (h : ∀ e, f ((-1 : ℤˣ) • e) = f e) :
    ∃ b : B → A, ∀ e, b (p e) = f e := by
  refine ⟨fun y => f (hp.surjective y).choose, fun e => ?_⟩
  obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hp.surjective (p e)).choose_spec
  refine (congrArg f hg.symm).trans ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact congrArg f (one_smul ℤˣ e)
  · exact h e

theorem source_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (s : E₁ X) :
    fst ((singMap f).app _ s) = f (fst s) :=
  DFunLike.congr_fun (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app (TopCat.ofHom f) s) _

theorem target_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (s : E₁ X) :
    lst ((singMap f).app _ s) = f (lst s) :=
  DFunLike.congr_fun (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app (TopCat.ofHom f) s) _

/-- Changing the labels on any collection of fibers adds a coboundary. -/
theorem class_independent (l k : Label E) : classOf hp l = classOf hp k := by
  obtain ⟨b,hb⟩ := invariant_descends hp (fun e => l.value e - k.value e) (by
    intro e
    rw [l.flip,k.flip]
    abel)
  apply sub_eq_zero.mp
  change cl _ (cocycle hp l) - cl _ (cocycle hp k) = 0
  rw [← map_sub, cob]
  refine ⟨fun v => b (TopCat.toSSetObj₀Equiv v),fun s => ?_⟩
  obtain ⟨t,rfl⟩ := simplex_surj hp 1 s
  have he : edge (cocycle hp l - cocycle hp k) = edge (cocycle hp l) - edge (cocycle hp k) := by
    unfold edge
    rw [map_sub]
    exact (valC (Sing B) 1).map_sub _ _
  rw [he,Pi.sub_apply,edge_cocycle,edge_cocycle,parity_lift,parity_lift]
  dsimp only
  rw [TauCeti.TopCat.toSSetObj₀Equiv_δ_zero ((singMap p).app _ t),
    TauCeti.TopCat.toSSetObj₀Equiv_δ_one ((singMap p).app _ t)]
  change _ = b (lst ((singMap p).app _ t)) - b (fst ((singMap p).app _ t))
  rw [target_map,source_map,hb,hb]
  abel

/-- The characteristic class of a principal double cover. Its representing sheet cocycle
evaluates on a lifted edge as the difference of its two endpoint labels. -/
def w₁ : H B 1 := classOf hp (chosenLabel hp)

theorem class_eq_w₁ (l : Label E) : classOf hp l = w₁ hp :=
  class_independent hp l _

variable {E' B' : Type} [TopologicalSpace E'] [TopologicalSpace B'] [MulAction ℤˣ E']
variable {p' : C(E',B')} (hq : IsQuotientCoveringMap p' ℤˣ)

/-- Equivariant maps between double covers pull back the characteristic class. -/
theorem w₁_natural (f : C(E,E')) (g : C(B,B')) (h : ∀ e, p' (f e) = g (p e))
    (he : ∀ e, f ((-1 : ℤˣ) • e) = (-1 : ℤˣ) • f e) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 1 (w₁ hq) = w₁ hp := by
  let k := chosenLabel hq
  let l : Label E := ⟨fun e => k.value (f e), fun e => (congrArg k.value (he e)).trans (k.flip (f e))⟩
  rw [← class_eq_w₁ hp l]
  change HomologicalComplex.homologyMap (mapC (singMap g)) 1 (cl _ (cocycle hq k)) = cl _ (cocycle hp l)
  rw [map_cl]
  apply congrArg (cl _)
  apply HomologicalComplex.moduleCat_iCycles_injective
  apply (valC _ 1).injective
  funext s
  change edge (mapZ (singMap g) (cocycle hq k)) s = edge (cocycle hp l) s
  obtain ⟨t,rfl⟩ := simplex_surj hp 1 s
  have eq : (singMap g).app _ ((singMap p).app _ t) = (singMap p').app _ ((singMap f).app _ t) := by
    apply ((TopCat.of B').toSSetObjEquiv _).injective
    ext v
    exact (h _).symm
  rw [edge_map,edge_cocycle,edge_cocycle,eq,parity_lift,parity_lift,source_map,target_map]

end TopComb.Height.DoubleCover
