module

public import TopComb.Cohomology.DoubleCover.NormCochains
public import TopComb.Cohomology.ModTwo.CochainFamilies

@[expose] public section

/-!
# The norm of a double cover

For a principal double cover `p : E → B` with the deck transformation `τ` the **norm** is the
natural operation `Height.DoubleCover.norm : Hʲ(E; 𝔽₂) → H²ʲ(B; 𝔽₂)` with

* `pull_norm`: `p^* N(a) = a ⌣ τ^* a`;
* `norm_natural`: `N(f^* a) = g^* N(a)` for an equivariant map `f : E → E'` of double covers over
  `g : B → B'`;
* `norm_add`: `N(a + b) = N(a) + N(b) + tr(a ⌣ τ^* b)`, with the transfer `tr`.

The values on the classes that come from `B` are in `Cohomology/DoubleCover/NormSquares.lean`.

The norm of the class of a cocycle `z` is represented by the cochain of
`Cohomology/DoubleCover/NormCochains.lean`, that is by `∑ᵢ wⁱ ∪ (z ∪ᵢ τ^* z)`, evaluated on the lift
of a simplex whose first vertex has a fixed label; here `w` is the sheet cocycle (`norm_famClass`).

Source: L. Evens, *A generalization of the transfer map in the cohomology of groups* (1963), for
subgroups of finite index in the cohomology of groups.
-/

noncomputable section

namespace TopComb.Height.DoubleCover

open CategoryTheory Topology TauCeti
open Steenrod (Cochains cobd pullC ndiag LabelledInvolution)
open TopComb.Postnikov (pull pull_comp)
open scoped Simplicial

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ)

/-! ### Invariant cochains -/

/-- The deck transformation is an involution. -/
theorem deck_comp_deck : (deck hp (-1)).comp (deck hp (-1)) = .id E :=
  ContinuousMap.ext fun e => by
    change (-1 : ℤˣ) • (-1 : ℤˣ) • e = e
    rw [smul_smul]
    exact one_smul _ e

/-- The deck transformation of the singular simplices of `E`, with the labels of the vertices. -/
def involution (l : Label E) : LabelledInvolution (Sing E) where
  map := singMap (deck hp (-1))
  map_map := by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp, deck_comp_deck]
    exact CategoryTheory.Functor.map_id _ _
  label v := l.value (vertexAt v 0)
  label_map v := by rw [vertexAt_singMap, deck_apply, l.flip]

theorem involution_swap (l : Label E) (c : Cochains (Sing E)) :
    (involution hp l).swap c = pullC (singMap (deck hp (-1))) c := rfl

include hp in
/-- The pullback of families of cochains to the total space is injective. -/
theorem pullC_injective {c c' : Cochains (Sing B)}
    (h : pullC (singMap p) c = pullC (singMap p) c') : c = c' := by
  funext n s
  obtain ⟨t, rfl⟩ := simplex_surj hp n s
  exact congrFun (congrFun h n) t

/-- The family on the base with the values of an invariant family on the total space. -/
def descendFam (c : Cochains (Sing E)) : Cochains (Sing B) :=
  fun n s => c n (simplex_surj hp n s).choose

theorem pullC_descendFam {c : Cochains (Sing E)} (h : pullC (singMap (deck hp (-1))) c = c) :
    pullC (singMap p) (descendFam hp c) = c := by
  funext n s
  let := hp.toContinuousConstSMul
  let t := (simplex_surj hp n ((singMap p).app _ s)).choose
  have he : (singMap p).app _ t = (singMap p).app _ s := (simplex_surj hp n _).choose_spec
  obtain ⟨g, hg⟩ :=
    (IsQuotientCoveringMap.toSSet_map_app_eq_iff (p := TopCat.ofHom p) hp t s).mp he
  change c n t = _
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [← hg, one_smul]
  · rw [← hg]
    exact congrFun (congrFun h n) s

theorem descendFam_eq {c : Cochains (Sing E)} {c' : Cochains (Sing B)}
    (h : pullC (singMap p) c' = c) : descendFam hp c = c' := by
  refine pullC_injective hp ((pullC_descendFam hp ?_).trans h.symm)
  subst h
  funext n s
  exact congrArg (c' n) (project_deck hp (-1) n s)

theorem cobd_descendFam {c : Cochains (Sing E)} (h : pullC (singMap (deck hp (-1))) c = c) :
    cobd (descendFam hp c) = descendFam hp (cobd c) := by
  refine (descendFam_eq hp ?_).symm
  rw [← Steenrod.cobd_pullC, pullC_descendFam hp h]

theorem cobd_descendFam_eq_zero {c : Cochains (Sing E)}
    (h : pullC (singMap (deck hp (-1))) c = c) (h' : cobd c = 0) :
    cobd (descendFam hp c) = 0 := by
  rw [cobd_descendFam hp h, h']
  rfl

/-- If the pullback of `c'` is `c + τ^* c`, then the class of `c'` is the transfer of the class of
`c`. -/
theorem transfer_famClass (n : ℕ) {c : Cochains (Sing E)} {c' : Cochains (Sing B)}
    (h : cobd c = 0) (h' : cobd c' = 0)
    (e : pullC (singMap p) c' = c + pullC (singMap (deck hp (-1))) c) :
    transfer hp n (famClass n c h) = famClass n c' h' := by
  refine (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (transferCochain hp) n) (famCycle n c h)).trans ?_
  refine congrArg ((Cx (Sing B)).homologyπ n)
    (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  have hi := HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n (transferCochain hp)
    (famCycle n c h)
  rw [iCycles_famCycle] at hi
  refine hi.trans ?_
  rw [iCycles_famCycle]
  apply cochain_ext
  intro s
  obtain ⟨t, rfl⟩ := simplex_surj hp n s
  refine (valC_transferCochain hp n _ t).trans ?_
  rw [valC_famCochain, valC_famCochain]
  exact (congrFun (congrFun e n) t).symm

/-! ### The norm -/

/-- The norm of a family of cochains of the total space, as a family on the base. -/
def normFam (l : Label E) (z : Cochains (Sing E)) : Cochains (Sing B) :=
  descendFam hp ((involution hp l).norm ndiag z)

theorem pullC_normFam (l : Label E) (z : Cochains (Sing E)) :
    pullC (singMap p) (normFam hp l z) = (involution hp l).norm ndiag z :=
  pullC_descendFam hp ((involution hp l).swap_norm z)

theorem cobd_normFam (l : Label E) {z : Cochains (Sing E)} (hz : cobd z = 0) :
    cobd (normFam hp l z) = 0 :=
  cobd_descendFam_eq_zero hp ((involution hp l).swap_norm z)
    ((involution hp l).cobd_norm ndiag_rel hz)

/-- Two families of the base are cohomologous if their pullbacks differ by the coboundary of an
invariant family. -/
theorem famClass_eq_of_pullC (n : ℕ) {c c' : Cochains (Sing B)} (h : cobd c = 0) (h' : cobd c' = 0)
    {v : Cochains (Sing E)} (hv : pullC (singMap (deck hp (-1))) v = v)
    (e : pullC (singMap p) c = pullC (singMap p) c' + cobd v) :
    famClass n c h = famClass n c' h' := by
  refine famClass_eq n (v := descendFam hp v) (pullC_injective hp ?_) h h'
  rw [Steenrod.pullC_add, ← Steenrod.cobd_pullC, pullC_descendFam hp hv, e]

theorem famClass_normFam_add_cobd (l : Label E) (n : ℕ) {z v : Cochains (Sing E)}
    (hz : cobd z = 0) (hz' : cobd (z + cobd v) = 0) :
    famClass n (normFam hp l (z + cobd v)) (cobd_normFam hp l hz') =
      famClass n (normFam hp l z) (cobd_normFam hp l hz) := by
  obtain ⟨u, hu, e⟩ := (involution hp l).exists_norm_add_cobd ndiag_rel hz v
  exact famClass_eq_of_pullC hp n _ _ hu (by rw [pullC_normFam, pullC_normFam, e])

theorem famClass_normFam_label (l l' : Label E) (n : ℕ) {z : Cochains (Sing E)}
    (hz : cobd z = 0) :
    famClass n (normFam hp l z) (cobd_normFam hp l hz) =
      famClass n (normFam hp l' z) (cobd_normFam hp l' hz) := by
  obtain ⟨u, hu, e⟩ := (involution hp l').exists_norm_label ndiag_rel (involution hp l) rfl hz
  exact famClass_eq_of_pullC hp n _ _ hu (by rw [pullC_normFam, pullC_normFam, e])

/-- **The norm** `Hʲ(E; 𝔽₂) → H²ʲ(B; 𝔽₂)` of a principal double cover `E → B`. -/
def norm (j : ℕ) (a : H E j) : H B (2 * j) :=
  famClass (2 * j) (normFam hp (chosenLabel hp) (exists_famClass_eq a).choose)
    (cobd_normFam hp _ (exists_famClass_eq a).choose_spec.choose_spec.choose)

/-- **The norm of the class of a cocycle** `z` of degree `j`, computed with any labels of the
sheets. -/
theorem norm_famClass (l : Label E) {j : ℕ} {z : Cochains (Sing E)} (hj : ∀ m ≠ j, z m = 0)
    (hz : cobd z = 0) :
    norm hp j (famClass j z hz) = famClass (2 * j) (normFam hp l z) (cobd_normFam hp l hz) := by
  have hs := (exists_famClass_eq (famClass j z hz)).choose_spec
  obtain ⟨v, hv⟩ := exists_cobd_of_famClass_eq hs.choose hj hs.choose_spec.choose_spec
  rw [norm]
  generalize_proofs h1 h2
  revert h2
  rw [hv]
  intro h2
  have hz' : cobd (z + cobd v) = 0 := by rw [← hv]; exact hs.choose_spec.choose
  exact (famClass_normFam_add_cobd hp _ _ hz hz').trans (famClass_normFam_label hp _ l _ hz)

/-- **The pullback of the norm** is `p^* N(a) = a ⌣ τ^* a`. -/
theorem pull_norm (j : ℕ) (a : H E j) :
    pull p R (2 * j) (norm hp j a) = cup (two_mul j).symm a (pull (deck hp (-1)) R j a) := by
  let I := involution hp (chosenLabel hp)
  obtain ⟨z, hj, hz, rfl⟩ := exists_famClass_eq a
  obtain ⟨v, hv⟩ := I.exists_cup_swap_eq ndiag_rel hz
  have hsz : cobd (I.swap z) = 0 := by rw [I.cobd_swap, hz, map_zero]
  have h0 := cupWith_ndiag_zero z (I.swap z)
  have hd : pull (deck hp (-1)) R j (famClass j z hz) = famClass j (I.swap z) hsz :=
    pull_famClass (deck hp (-1)) j hz hsz
  have hc : cobd (Steenrod.cup 0 z (I.swap z)) = 0 := cobd_cup_zero hz hsz
  have hN : cobd (pullC (singMap p) (normFam hp (chosenLabel hp) z)) = 0 := by
    rw [pullC_normFam]
    exact I.cobd_norm ndiag_rel hz
  rw [norm_famClass hp (chosenLabel hp) hj hz, pull_famClass p _ _ hN,
    hd, cup_famClass (two_mul j).symm hj hz hsz hc]
  refine famClass_eq (2 * j) (v := v) ?_ hN hc
  rw [pullC_normFam, ← h0]
  exact hv

variable {E' B' : Type} [TopologicalSpace E'] [TopologicalSpace B'] [MulAction ℤˣ E']
variable {p' : C(E', B')} (hq : IsQuotientCoveringMap p' ℤˣ)

/-- **Naturality of the norm** for an equivariant map `f : E → E'` of double covers over
`g : B → B'`. -/
theorem norm_natural (f : C(E, E')) (g : C(B, B')) (h : ∀ e, p' (f e) = g (p e))
    (he : ∀ e, f ((-1 : ℤˣ) • e) = (-1 : ℤˣ) • f e) (j : ℕ) (a : H E' j) :
    norm hp j (pull f R j a) = pull g R (2 * j) (norm hq j a) := by
  let k := chosenLabel hq
  let l : Label E :=
    ⟨fun e => k.value (f e), fun e => (congrArg k.value (he e)).trans (k.flip (f e))⟩
  obtain ⟨z, hj, hz, rfl⟩ := exists_famClass_eq a
  have hz' : cobd (pullC (singMap f) z) = 0 := by
    rw [Steenrod.cobd_pullC, hz]
    rfl
  have hj' : ∀ m ≠ j, pullC (singMap f) z m = 0 := fun m hm => by
    funext s
    exact congrFun (hj m hm) _
  have hg : (involution hp l).map ≫ singMap f = singMap f ≫ (involution hq k).map := by
    change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun u => TopCat.toSSet.map (TopCat.ofHom u))
      (ContinuousMap.ext he : f.comp (deck hp (-1)) = (deck hq (-1)).comp f)
  have e : pullC (singMap g) (normFam hq k z) = normFam hp l (pullC (singMap f) z) := by
    refine pullC_injective hp ?_
    rw [pullC_normFam, ← LabelledInvolution.pullC_norm (involution hp l) (involution hq k)
      (singMap f) hg (fun v => congrArg k.value (vertexAt_singMap f v 0).symm), ← pullC_normFam]
    have h1 : singMap p ≫ singMap g = singMap f ≫ singMap p' := by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun u => TopCat.toSSet.map (TopCat.ofHom u))
        (ContinuousMap.ext fun e => (h e).symm : g.comp p = p'.comp f)
    funext n s
    exact congrArg (normFam hq k z n) (ConcreteCategory.congr_hom
      (NatTrans.congr_app h1 (Opposite.op ⦋n⦌)) s)
  have hN : cobd (pullC (singMap g) (normFam hq k z)) = 0 := by
    rw [e]
    exact cobd_normFam hp l hz'
  rw [pull_famClass f j hz hz', norm_famClass hp l hj' hz', norm_famClass hq k hj hz,
    pull_famClass g _ _ hN]
  exact famClass_congr _ (congrFun e.symm _) _ _

/-- **The norm of a sum**: `N(a + b) = N(a) + N(b) + tr(a ⌣ τ^* b)`. -/
theorem norm_add (j : ℕ) (a b : H E j) : norm hp j (a + b) = norm hp j a + norm hp j b +
    transfer hp (2 * j) (cup (two_mul j).symm a (pull (deck hp (-1)) R j b)) := by
  let l := chosenLabel hp
  let I := involution hp l
  obtain ⟨z, hj, hz, rfl⟩ := exists_famClass_eq a
  obtain ⟨y, hj', hy, rfl⟩ := exists_famClass_eq b
  obtain ⟨v, hv, e⟩ := I.exists_norm_add ndiag_rel hz hy
  have hzy : cobd (z + y) = 0 := by rw [map_add, hz, hy, add_zero]
  have hjj : ∀ m ≠ j, (z + y) m = 0 := fun m hm => by
    rw [Pi.add_apply, hj m hm, hj' m hm, add_zero]
  have hsy : cobd (I.swap y) = 0 := by rw [I.cobd_swap, hy, map_zero]
  have h0 := cupWith_ndiag_zero z (I.swap y)
  have hd : pull (deck hp (-1)) R j (famClass j y hy) = famClass j (I.swap y) hsy :=
    pull_famClass (deck hp (-1)) j hy hsy
  have hc : cobd (Steenrod.cup 0 z (I.swap y)) = 0 := cobd_cup_zero hz hsy
  let t := descendFam hp (I.sym (Steenrod.cup 0 z (I.swap y)))
  have ht : pullC (singMap p) t = I.sym (Steenrod.cup 0 z (I.swap y)) :=
    pullC_descendFam hp (I.swap_sym _)
  have hct : cobd t = 0 := cobd_descendFam_eq_zero hp (I.swap_sym _) (by
    rw [I.cobd_sym, hc, map_zero])
  have h1 := cobd_normFam hp l hz
  have h2 := cobd_normFam hp l hy
  have h12 : cobd (normFam hp l z + normFam hp l y) = 0 := by rw [map_add, h1, h2, add_zero]
  have h3 : cobd (normFam hp l z + normFam hp l y + t) = 0 := by rw [map_add, h12, hct, add_zero]
  rw [← famClass_add j hz hy hzy, norm_famClass hp l hjj hzy, norm_famClass hp l hj hz,
    norm_famClass hp l hj' hy, hd,
    cup_famClass (two_mul j).symm hj hz hsy hc, transfer_famClass hp _ hc hct ht,
    ← famClass_add _ h1 h2 h12, ← famClass_add _ h12 hct h3]
  refine famClass_eq_of_pullC hp _ _ _ hv ?_
  rw [pullC_normFam, Steenrod.pullC_add, Steenrod.pullC_add, pullC_normFam, pullC_normFam, ht,
    ← h0]
  exact e

/-- The norm of zero is zero. -/
@[simp] theorem norm_zero (j : ℕ) : norm hp j 0 = 0 := by
  have h := norm_add hp j 0 0
  rw [add_zero, map_zero, LinearMap.zero_apply, map_zero, add_zero] at h
  exact left_eq_add.mp h

end TopComb.Height.DoubleCover
