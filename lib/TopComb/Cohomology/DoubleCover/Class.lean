module

public import TopComb.Cohomology.ModTwo.CupPowers
public import TauCeti.AlgebraicTopology.Singular.Coinvariants
public import TopComb.Cohomology.ModTwo.Basic

@[expose] public section

/-!
# The sheet cocycle of a principal double cover

For a principal double cover `p : E → B` (a free `ℤˣ`-action), a choice of mod-2 labels of the two
sheets (`Height.DoubleCover.Label`) gives a singular 1-cocycle on `B` that counts sheet changes
along edges (`parityCochain`, `parity_closed`), and its class.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/DoubleCoverClass.lean`.
-/

noncomputable section

namespace TopComb.Height.DoubleCover

open CategoryTheory Topology TauCeti
open scoped Simplicial
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E,B)} (hp : IsQuotientCoveringMap p ℤˣ)

abbrev singMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :=
  TopCat.toSSet.map (TopCat.ofHom f)

include hp in
theorem simplex_surj (n : ℕ) : Function.Surjective ((singMap p).app (Opposite.op ⦋n⦌)) :=
  IsQuotientCoveringMap.toSSet_map_app_surjective (p := TopCat.ofHom p) hp _

/-- The two points over each base point receive opposite mod-two labels. -/
structure Label (E : Type) [MulAction ℤˣ E] where
  value : E → F
  flip : ∀ e, value ((-1 : ℤˣ) • e) = value e + 1

/-- Choose the sheet above each point which has label zero. -/
def chosenLabel : Label E := by
  classical
  let a (b : B) := (hp.surjective b).choose
  have ha (b : B) : p (a b) = b := (hp.surjective b).choose_spec
  have free (e : E) : (-1 : ℤˣ) • e ≠ e := by
    let := hp.isCancelSMul
    intro he
    exact (by decide : (-1 : ℤˣ) ≠ 1) (IsCancelSMul.right_cancel _ _ e (he.trans (one_smul _ e).symm))
  refine ⟨fun e => if e = a (p e) then 0 else 1, fun e => ?_⟩
  rw [hp.map_smul]
  by_cases h : e = a (p e)
  · have hn : (-1 : ℤˣ) • e ≠ a (p e) := fun he => free e (he.trans h.symm)
    simp only [ite_eq_right hn, ite_eq_left h, zero_add]
  · obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp (ha (p e))
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact (h ((one_smul _ e).symm.trans hg)).elim
    · rw [ite_eq_left hg, ite_eq_right h]
      decide

def pointCochain {X : Type} [TopologicalSpace X] (l : X → F) : (Cx (Sing X)).X 0 :=
  (valC _ 0).symm (fun v => l (TopCat.toSSetObj₀Equiv v))

theorem point_differential {X : Type} [TopologicalSpace X] (l : X → F) (s : E₁ X) :
    valC _ 1 ((Cx (Sing X)).d 0 1 (pointCochain l)) s = l (lst s) - l (fst s) := by
  rw [ChainComplex.linearYonedaObj_d_apply, cochainValuesEquiv_d_one_zero F R (Sing X) (pointCochain l) s]
  change (valC _ 0 (pointCochain l)) _ - (valC _ 0 (pointCochain l)) _ = _
  simp only [pointCochain, LinearEquiv.apply_symm_apply]
  rw [TauCeti.TopCat.toSSetObj₀Equiv_δ_zero s,TauCeti.TopCat.toSSetObj₀Equiv_δ_one s]

private theorem pull_value {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    (n : ℕ) (u : (Cx (Sing Y)).X n) (s : (Sing X) _⦋n⦌) :
    valC _ n ((mapC (singMap f)).f n u) s = valC _ n u ((singMap f).app _ s) := by
  rw [SSet.cochainComplexMap_f_apply]
  exact cochainValuesEquiv_chainComplexMap F R _ _ _ _ _

include hp in
private theorem pull_injective (n : ℕ) : Function.Injective ((mapC (singMap p)).f n) := by
  intro u v h
  apply (valC (Sing B) n).injective
  funext s
  obtain ⟨t,rfl⟩ := simplex_surj hp n s
  rw [← pull_value, ← pull_value, h]

variable (l : Label E)

/-- The parity of the sheet change along a base edge is computed on any lift. -/
def parity (s : E₁ B) : F :=
  let t := (simplex_surj hp 1 s).choose
  l.value (lst t) - l.value (fst t)

theorem parity_lift (t : E₁ E) :
    parity hp l ((singMap p).app _ t) = l.value (lst t) - l.value (fst t) := by
  let := hp.toContinuousConstSMul
  let t' := (simplex_surj hp 1 ((singMap p).app _ t)).choose
  have he : (singMap p).app _ t' = (singMap p).app _ t := (simplex_surj hp 1 _).choose_spec
  obtain ⟨g,hg⟩ := (IsQuotientCoveringMap.toSSet_map_app_eq_iff (p := TopCat.ofHom p) hp t' t).mp he
  change l.value (lst t') - l.value (fst t') = _
  rw [← hg]
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · change l.value ((-1 : ℤˣ) • lst t) - l.value ((-1 : ℤˣ) • fst t) = _
    rw [l.flip,l.flip]
    abel

def parityCochain : (Cx (Sing B)).X 1 := (valC _ 1).symm (parity hp l)

theorem pull_parity : (mapC (singMap p)).f 1 (parityCochain hp l) =
    (Cx (Sing E)).d 0 1 (pointCochain l.value) := by
  apply (valC _ 1).injective
  funext t
  rw [pull_value,point_differential]
  exact (congrFun ((valC _ 1).apply_symm_apply _) _).trans (parity_lift hp l t)

theorem parity_closed : (Cx (Sing B)).d 1 2 (parityCochain hp l) = 0 := by
  apply pull_injective hp 2
  rw [map_zero, ← ModuleCat.comp_apply, ← (mapC (singMap p)).comm, ModuleCat.comp_apply,
    pull_parity, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
  rfl

def cocycle : Z (Sing B) :=
  (Cx (Sing B)).moduleCatCyclesMk (parityCochain hp l) 2 (by simp) (parity_closed hp l)

theorem edge_cocycle (s : E₁ B) : edge (cocycle hp l) s = parity hp l s := by
  rw [edge,cocycle,HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact congrFun ((valC _ 1).apply_symm_apply _) s

/-- The mod-two characteristic class of the cover, computed with a specified sheet labeling. -/
def classOf : H B 1 := cl _ (cocycle hp l)

/-- The class pulls back to zero on the total space, with the labeling as a primitive. -/
theorem pull_class_zero : TopCat.singularCohomologyMap (TopCat.ofHom p) 1 (classOf hp l) = 0 := by
  rw [classOf]
  change HomologicalComplex.homologyMap (mapC (singMap p)) 1 _ = 0
  rw [map_cl, cob]
  refine ⟨fun v => l.value (TopCat.toSSetObj₀Equiv v), fun s => ?_⟩
  rw [edge_map, edge_cocycle, parity_lift]
  exact congrArg₂ (fun x y => l.value x - l.value y)
    (TauCeti.TopCat.toSSetObj₀Equiv_δ_zero s).symm (TauCeti.TopCat.toSSetObj₀Equiv_δ_one s).symm

end TopComb.Height.DoubleCover
