module

public import TopComb.Cohomology.DoubleCover.Naturality
public import TopComb.Cohomology.DoubleCover.SheetCup
public import TopComb.Cohomology.Powers
public import TauCeti.AlgebraicTopology.Singular.Transfer.Basic
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

@[expose] public section

/-!
# The mod-2 transfer of a double cover

For a principal double cover `p : E → B` the transfer `Height.DoubleCover.transfer` sends a mod-2
class of `E` to the class of `B` that adds up the values of a cocycle on the two lifts of each
simplex. It comes from the transfer of singular chains of a finite cover
(`IsCoveringMap.singularTransfer`).

* `transfer_pull`: the transfer of a class pulled back from `B` is zero.
* `transfer_natural`: the transfer commutes with the maps induced by an equivariant map.
* `exists_transfer_eq`: a class `x` of `B` with `w₁ ⌣ x = 0` is a transfer.
* `power_w₁_eq_zero_of_homotopic_factor`: if an equivariant map `f : E → E'` of double covers is
  homotopic to a map that factors through `p`, then `w₁(E')^{n+2} = 0` implies `w₁(E)^{n+1} = 0`:
  the height of `E` is smaller than the height of `E'`.
* `w₁_ne_zero_of_joined`: `w₁ ≠ 0` as soon as some point can be joined to its other lift; the
  theorem `exists_label_of_w₁_eq_zero` treats the case `w₁ = 0`.

The transfer sequence is classical (A. Hatcher, *Algebraic Topology*, Section 3.G). In
D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 19.3.1, the transfer appears as the
symmetrizer operator.
-/

noncomputable section

namespace TopComb.Height.DoubleCover

open CategoryTheory Topology TauCeti MonoidalCategory
open scoped Simplicial

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ)

/-! ### Values of cochains -/

/-- The mod-2 coboundary is the sum of the values on the faces. -/
theorem valC_d {X : Type} [TopologicalSpace X] (n : ℕ) (u : (Cx (Sing X)).X n)
    (s : (Sing X) _⦋n + 1⦌) :
    valC _ (n + 1) ((Cx (Sing X)).d n (n + 1) u) s = ∑ i, valC _ n u ((Sing X).δ i s) := by
  rw [cochainValuesEquiv_linearYonedaObj_d]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul]
  push_cast
  rw [CharTwo.neg_eq, one_pow, one_mul]

/-- The zero cochain has the value zero on every simplex. -/
theorem valC_zero {X : Type} [TopologicalSpace X] (n : ℕ) (s : (Sing X) _⦋n⦌) :
    valC (Sing X) n (0 : (Cx (Sing X)).X n) s = 0 :=
  congrFun (map_zero (valC (Sing X) n)) s

/-- The values of a sum of cochains. -/
theorem valC_add {X : Type} [TopologicalSpace X] (n : ℕ) (u v : (Cx (Sing X)).X n)
    (s : (Sing X) _⦋n⦌) : valC (Sing X) n (u + v) s = valC _ n u s + valC _ n v s :=
  congrFun ((valC (Sing X) n).map_add u v) s

/-- The value of a pulled-back cochain. -/
theorem valC_mapC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (u : (Cx (Sing Y)).X n) (s : (Sing X) _⦋n⦌) :
    valC _ n ((mapC (singMap f)).f n u) s = valC _ n u ((singMap f).app _ s) := by
  rw [SSet.cochainComplexMap_f_apply]
  exact cochainValuesEquiv_chainComplexMap F R _ _ _ _ _

/-- The action of an element of `ℤ/2` on the total space, as a continuous map. -/
def deck (g : ℤˣ) : C(E, E) := ⟨fun e => g • e, hp.continuous_const_smul g⟩

/-- The map `deck g` is the action of `g`. -/
@[simp] theorem deck_apply (g : ℤˣ) (e : E) : deck hp g e = g • e := rfl

/-- The simplicial maps induced by continuous maps compose. -/
theorem singMap_comp_app {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (s : (Sing X) _⦋n⦌) :
    (singMap g).app _ ((singMap f).app _ s) = (singMap (g.comp f)).app _ s := rfl

/-- The vertices of the image of a singular simplex are the images of its vertices. -/
theorem vertexAt_singMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {n : ℕ} (s : (Sing X) _⦋n⦌) (i : Fin (n + 1)) :
    vertexAt ((singMap f).app _ s) i = f (vertexAt s i) :=
  DFunLike.congr_fun (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app (TopCat.ofHom f) s) _

/-- A simplex of the total space and its translate lie over the same simplex. -/
theorem project_deck (g : ℤˣ) (n : ℕ) (s : (Sing E) _⦋n⦌) :
    (singMap p).app _ ((singMap (deck hp g)).app _ s) = (singMap p).app _ s := by
  rw [singMap_comp_app]
  have h : p.comp (deck hp g) = p := ContinuousMap.ext fun e => hp.map_smul g
  rw [h]

/-! ### The transfer -/

/-- The transfer on mod-2 singular cochains: precomposition with the transfer of singular
chains. -/
def transferCochain : Cx (Sing E) ⟶ Cx (Sing B) :=
  (TauCeti.ChainComplex.linearYonedaFunctor F R).map
    (IsCoveringMap.singularTransfer (p := TopCat.ofHom p) hp.isCoveringMap hp.finite_fiber R).op

/-- On the simplex below `s` the transferred cochain is the sum of the values on the two lifts `s`
and `-s`. -/
theorem valC_transferCochain (n : ℕ) (u : (Cx (Sing E)).X n) (s : (Sing E) _⦋n⦌) :
    valC _ n ((transferCochain hp).f n u) ((singMap p).app _ s) =
      valC _ n u s + valC _ n u ((singMap (deck hp (-1))).app _ s) := by
  rw [← valC_mapC p n _ s, ← valC_mapC (deck hp (-1)) n u s]
  have h := IsQuotientCoveringMap.chainComplexMap_comp_singularTransfer
    (p := TopCat.ofHom p) hp R
  have hn : (SSet.chainComplexMap (singMap p) R).f n ≫
      (IsCoveringMap.singularTransfer (p := TopCat.ofHom p) hp.isCoveringMap hp.finite_fiber R).f n
      = (SSet.chainComplexMap (singMap (deck hp 1)) R).f n +
        (SSet.chainComplexMap (singMap (deck hp (-1))) R).f n := by
    have := congrArg (fun c => HomologicalComplex.Hom.f c n) h
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)] at this
    exact this
  have h1 : deck hp 1 = ContinuousMap.id E := ContinuousMap.ext fun e => one_smul _ e
  let u' : ((Sing E).chainComplex R).X n ⟶ R := u
  have key : (mapC (singMap p)).f n ((transferCochain hp).f n u) =
      (mapC (singMap (deck hp 1))).f n u + (mapC (singMap (deck hp (-1)))).f n u := by
    change (SSet.chainComplexMap (singMap p) R).f n ≫
      ((IsCoveringMap.singularTransfer (p := TopCat.ofHom p) hp.isCoveringMap hp.finite_fiber
        R).f n ≫ u') = (SSet.chainComplexMap (singMap (deck hp 1)) R).f n ≫ u' +
          (SSet.chainComplexMap (singMap (deck hp (-1))) R).f n ≫ u'
    rw [← Category.assoc, hn, Preadditive.add_comp]
  rw [key]
  refine (valC_add n _ _ s).trans (congrArg (· + _) ?_)
  rw [valC_mapC, h1]
  rfl

/-- The transfer `Hⁿ(E; 𝔽₂) → Hⁿ(B; 𝔽₂)` of a principal double cover `E → B`. -/
def transfer (n : ℕ) : H E n ⟶ H B n := HomologicalComplex.homologyMap (transferCochain hp) n

/-- Two mod-2 cochains with the same values are equal. -/
theorem cochain_ext {X : Type} [TopologicalSpace X] {n : ℕ} {u v : (Cx (Sing X)).X n}
    (h : ∀ s, valC _ n u s = valC _ n v s) : u = v :=
  (valC (Sing X) n).injective (funext h)

/-- **The transfer of a pulled-back class is zero.** -/
theorem transfer_pull (n : ℕ) (x : H B n) :
    transfer hp n (TopCat.singularCohomologyMap (TopCat.ofHom p) n x) = 0 := by
  have h : mapC (singMap p) ≫ transferCochain hp = 0 := by
    ext n u
    apply cochain_ext
    intro s
    obtain ⟨t, rfl⟩ := simplex_surj hp n s
    change valC _ n ((transferCochain hp).f n ((mapC (singMap p)).f n u)) _ =
      valC _ n 0 _
    refine Eq.trans ?_ (valC_zero n _).symm
    rw [valC_transferCochain, valC_mapC, valC_mapC, project_deck, CharTwo.add_self_eq_zero]
  change (HomologicalComplex.homologyMap (mapC (singMap p)) n ≫
    HomologicalComplex.homologyMap (transferCochain hp) n) x = 0
  rw [← HomologicalComplex.homologyMap_comp, h, HomologicalComplex.homologyMap_zero]
  rfl

variable {E' B' : Type} [TopologicalSpace E'] [TopologicalSpace B'] [MulAction ℤˣ E']
variable {p' : C(E', B')} (hq : IsQuotientCoveringMap p' ℤˣ)

/-- **Naturality of the transfer** for an equivariant map `f : E → E'` of double covers over
`g : B → B'`. -/
theorem transfer_natural (f : C(E, E')) (g : C(B, B')) (h : ∀ e, p' (f e) = g (p e))
    (he : ∀ e, f ((-1 : ℤˣ) • e) = (-1 : ℤˣ) • f e) (n : ℕ) (y : H E' n) :
    transfer hp n (TopCat.singularCohomologyMap (TopCat.ofHom f) n y) =
      TopCat.singularCohomologyMap (TopCat.ofHom g) n (transfer hq n y) := by
  have h : mapC (singMap f) ≫ transferCochain hp = transferCochain hq ≫ mapC (singMap g) := by
    ext n u
    apply cochain_ext
    intro s
    obtain ⟨t, rfl⟩ := simplex_surj hp n s
    change valC _ n ((transferCochain hp).f n ((mapC (singMap f)).f n u)) _ =
      valC _ n ((mapC (singMap g)).f n ((transferCochain hq).f n u)) _
    have h1 : g.comp p = p'.comp f := ContinuousMap.ext fun e => (h e).symm
    have h2 : f.comp (deck hp (-1)) = (deck hq (-1)).comp f := ContinuousMap.ext he
    rw [valC_transferCochain, valC_mapC, valC_mapC, valC_mapC, singMap_comp_app, singMap_comp_app,
      h1, h2, ← singMap_comp_app p' f, valC_transferCochain, singMap_comp_app]
  change (HomologicalComplex.homologyMap (mapC (singMap f)) n ≫
    HomologicalComplex.homologyMap (transferCochain hp) n) y =
    (HomologicalComplex.homologyMap (transferCochain hq) n ≫
    HomologicalComplex.homologyMap (mapC (singMap g)) n) y
  rw [← HomologicalComplex.homologyMap_comp, h, HomologicalComplex.homologyMap_comp]

/-! ### Classes killed by `w₁` -/

/-- The product of the sheet cocycle with a cocycle of `B`, on the simplex below `s`: the sheet
change along the first edge of `s` times the value on the face opposite to the first vertex. -/
theorem valC_cocycle_cup (l : Label E) {n : ℕ} (z : (Cx (Sing B)).cycles n)
    (s : (Sing E) _⦋n + 1⦌) :
    cycleValue (TauCeti.ChainComplex.cupCycles F
        ((TopCat.of B).alexanderWhitneyDiagonal (λ_ R).inv) (λ_ R).hom 1 n (n + 1) (by omega)
        (cocycle hp l) z) ((singMap p).app _ s) =
      (l.value (vertexAt s 1) - l.value (vertexAt s 0)) *
        cycleValue z ((singMap p).app _ ((Sing E).δ 0 s)) := by
  let front := SimplexCategory.subinterval (n := n + 1) 0 1 (by omega)
  let back := SimplexCategory.subinterval (n := n + 1) 1 n (by omega)
  have hback : back = SimplexCategory.δ (0 : Fin (n + 2)) := by
    ext i
    change i.val + 1 = ((0 : Fin (n + 2)).succAbove i).val
    simp
  have hm {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n + 1⦌) : (Sing B).map θ.op ((singMap p).app _ s) =
      (singMap p).app _ ((Sing E).map θ.op s) :=
    (ConcreteCategory.congr_hom ((singMap p).naturality θ.op) s).symm
  rw [cycleValue, TauCeti.ChainComplex.iCycles_cupCycles]
  refine (TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal (TopCat.of B) F
    1 n (n + 1) (by omega) ((Cx (Sing B)).iCycles 1 (cocycle hp l))
    ((Cx (Sing B)).iCycles n z) ((singMap p).app _ s)).trans ?_
  change edge (cocycle hp l) ((Sing B).map front.op ((singMap p).app _ s)) *
    cycleValue z ((Sing B).map back.op ((singMap p).app _ s)) = _
  rw [hm, hm, edge_cocycle, parity_lift]
  have h0 : fst ((Sing E).map front.op s) = vertexAt s 0 := vertexAt_face s front 0
  have h1 : lst ((Sing E).map front.op s) = vertexAt s 1 := vertexAt_face s front 1
  rw [h0, h1, hback]
  rfl

/-- **A class `x` of the base with `w₁ ⌣ x = 0` is a transfer.** If the product of the sheet cocycle
with a cocycle `z` is the coboundary of `b`, then `s ↦ l(s₀) z(p s) + b(p s)`, with `l(s₀)` the
label of the first vertex, is a cocycle of `E` with transfer `z`. -/
theorem exists_transfer_eq (n : ℕ) (x : H B n)
    (hx : (TopCat.of B).singularCup F (λ_ R).inv (λ_ R).hom 1 n (n + 1) (by omega) (w₁ hp) x = 0) :
    ∃ y : H E n, transfer hp n y = x := by
  let l := chosenLabel hp
  obtain ⟨z, rfl⟩ := (Cx (Sing B)).moduleCat_homologyπ_surjective n x
  have hx' := ((TopCat.of B).singularCup_homologyπ F (λ_ R).inv (λ_ R).hom 1 n (n + 1) (by omega)
    (cocycle hp l) z).symm.trans hx
  obtain ⟨b, hb⟩ := ((Cx (Sing B)).moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) _).mp hx'
  have hb' (s : (Sing B) _⦋n + 1⦌) :
      cycleValue (TauCeti.ChainComplex.cupCycles F
        ((TopCat.of B).alexanderWhitneyDiagonal (λ_ R).inv) (λ_ R).hom 1 n (n + 1) (by omega)
        (cocycle hp l) z) s = ∑ i, valC _ n b ((Sing B).δ i s) := by
    rw [← hb, cycleValue, HomologicalComplex.moduleCat_iCycles_toCycles_apply, valC_d]
  have hz (s : (Sing B) _⦋n + 1⦌) : ∑ i, cycleValue z ((Sing B).δ i s) = 0 := by
    rw [← valC_d, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    change valC _ (n + 1) 0 s = 0
    rw [map_zero, Pi.zero_apply]
  have hface (s : (Sing E) _⦋n + 1⦌) (i : Fin (n + 2)) :
      (singMap p).app _ ((Sing E).δ i s) = (Sing B).δ i ((singMap p).app _ s) :=
    ConcreteCategory.congr_hom ((singMap p).naturality (SimplexCategory.δ i).op) s
  let a (s : (Sing E) _⦋n⦌) : F :=
    l.value (vertexAt s 0) * cycleValue z ((singMap p).app _ s) +
      valC _ n b ((singMap p).app _ s)
  let u : (Cx (Sing E)).X n := (valC _ n).symm a
  have ha : valC _ n u = a := (valC _ n).apply_symm_apply a
  have hu : (Cx (Sing E)).d n (n + 1) u = 0 := by
    apply cochain_ext
    intro s
    refine Eq.trans ?_ (valC_zero (n + 1) s).symm
    rw [valC_d, ha]
    have hs := hz ((singMap p).app _ s)
    have hc := hb' ((singMap p).app _ s)
    rw [valC_cocycle_cup] at hc
    simp only [a, Finset.sum_add_distrib, hface, ← hc]
    rw [Fin.sum_univ_succ] at hs ⊢
    have hv0 : vertexAt ((Sing E).δ 0 s) 0 = vertexAt s 1 := vertexAt_face s (SimplexCategory.δ 0) 0
    have hv (i : Fin (n + 1)) : vertexAt ((Sing E).δ i.succ s) 0 = vertexAt s 0 :=
      vertexAt_face s (SimplexCategory.δ i.succ) 0
    simp only [hv0, hv, ← Finset.mul_sum]
    have h2 : ∑ i : Fin (n + 1), cycleValue z ((Sing B).δ i.succ ((singMap p).app _ s)) =
        cycleValue z ((Sing B).δ 0 ((singMap p).app _ s)) := by
      rw [← CharTwo.sub_eq_add, sub_eq_zero] at hs
      exact hs.symm
    rw [h2, sub_eq_add_neg, CharTwo.neg_eq]
    generalize l.value (vertexAt s 1) = c
    generalize l.value (vertexAt s 0) = d
    generalize cycleValue z ((Sing B).δ 0 ((singMap p).app _ s)) = e
    revert c d e
    decide
  refine ⟨(Cx (Sing E)).homologyπ n ((Cx (Sing E)).moduleCatCyclesMk u (n + 1) (by simp) hu), ?_⟩
  refine (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (transferCochain hp) n) _).trans ?_
  refine congrArg ((Cx (Sing B)).homologyπ n) ?_
  apply HomologicalComplex.moduleCat_iCycles_injective
  apply cochain_ext
  intro s
  obtain ⟨t, rfl⟩ := simplex_surj hp n s
  have hi := HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n (transferCochain hp)
    ((Cx (Sing E)).moduleCatCyclesMk u (n + 1) (by simp) hu)
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk] at hi
  refine (congrArg (fun v => valC (Sing B) n v ((singMap p).app _ t)) hi).trans ?_
  refine (valC_transferCochain hp n u t).trans ?_
  rw [ha]
  simp only [a, project_deck, vertexAt_singMap, deck_apply, l.flip]
  change _ = cycleValue z ((singMap p).app _ t)
  generalize l.value (vertexAt t 0) = c
  generalize cycleValue z ((singMap p).app _ t) = d
  generalize valC _ n b ((singMap p).app _ t) = e
  revert c d e
  decide

/-- **Height drop.** Let `f : E → E'` be an equivariant map of principal double covers over
`g : B → B'`, homotopic (not equivariantly) to a map that factors through the projection `E → B`.
If `w₁(E')^{n+2} = 0`, then `w₁(E)^{n+1} = 0`: with `w₁(E')^{n+1} = tr y`, the class
`w₁(E)^{n+1} = tr (f^* y)` is the transfer of a class pulled back from `B`. -/
theorem power_w₁_eq_zero_of_homotopic_factor (f : C(E, E')) (g : C(B, B'))
    (h : ∀ e, p' (f e) = g (p e)) (he : ∀ e, f ((-1 : ℤˣ) • e) = (-1 : ℤˣ) • f e)
    (k : C(B, E')) (hk : f.Homotopic (k.comp p)) {n : ℕ} (hw : power (w₁ hq) (n + 1) = 0) :
    power (w₁ hp) n = 0 := by
  obtain ⟨y, hy⟩ := exists_transfer_eq hq (n + 1) (power (w₁ hq) n) hw
  have pull := w₁_natural hp hq f g h he
  change Postnikov.pull g Height.R 1 (w₁ hq) = w₁ hp at pull
  rw [← pull, ← Geometry.height_map, ← hy]
  change TopCat.singularCohomologyMap (TopCat.ofHom g) (n + 1) (transfer hq (n + 1) y) = 0
  rw [← transfer_natural hp hq f g h he]
  obtain ⟨K⟩ := hk
  have hfk : TopCat.singularCohomologyMap (R := R) (k := F) (M := R) (TopCat.ofHom f) (n + 1) =
      TopCat.singularCohomologyMap (TopCat.ofHom (k.comp p)) (n + 1) :=
    TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom f)
      (g := TopCat.ofHom (k.comp p)) K R F R (n + 1)
  rw [hfk, TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
    transfer_pull]

/-! ### Covers with `w₁ = 0` -/

/-- If `w₁ = 0`, there is a labelling of the two sheets that is constant along paths: the cover is
trivial over every path component of the base. -/
theorem exists_label_of_w₁_eq_zero (h : w₁ hp = 0) :
    ∃ l : Label E, ∀ x y : E, Joined x y → l.value x = l.value y := by
  let l := chosenLabel hp
  obtain ⟨b, hb⟩ := (cob _ (cocycle hp l)).mp h
  let c (x : B) : F := b (TopCat.toSSetObj₀Equiv.symm x)
  refine ⟨⟨fun e => l.value e + c (p e), fun e => ?_⟩, fun x y hxy => ?_⟩
  · rw [l.flip, hp.map_smul]
    ring
  · obtain ⟨γ⟩ := hxy
    let t : E₁ E := TauCeti.TopCat.simplex₁ (X := TopCat.of E) γ.toContinuousMap
    have h₀ : fst t = x :=
      (TauCeti.TopCat.source₁_simplex₁ (X := TopCat.of E) γ.toContinuousMap).trans γ.source
    have h₁ : lst t = y :=
      (TauCeti.TopCat.target₁_simplex₁ (X := TopCat.of E) γ.toContinuousMap).trans γ.target
    have eq := hb ((singMap p).app _ t)
    rw [edge_cocycle, parity_lift, h₀, h₁] at eq
    have e0 : (Sing B).δ 0 ((singMap p).app _ t) = TopCat.toSSetObj₀Equiv.symm (p y) := by
      rw [Equiv.eq_symm_apply, TauCeti.TopCat.toSSetObj₀Equiv_δ_zero]
      exact (target_map p t).trans (congrArg p h₁)
    have e1 : (Sing B).δ 1 ((singMap p).app _ t) = TopCat.toSSetObj₀Equiv.symm (p x) := by
      rw [Equiv.eq_symm_apply, TauCeti.TopCat.toSSetObj₀Equiv_δ_one]
      exact (source_map p t).trans (congrArg p h₀)
    rw [e0, e1] at eq
    change l.value x + c (p x) = l.value y + c (p y)
    change l.value y - l.value x = c (p y) - c (p x) at eq
    generalize l.value x = a₁ at eq ⊢
    generalize l.value y = a₂ at eq ⊢
    generalize c (p x) = a₃ at eq ⊢
    generalize c (p y) = a₄ at eq ⊢
    revert a₁ a₂ a₃ a₄
    decide

/-- If some point of the total space can be joined to its other lift by a path, then `w₁ ≠ 0`. -/
theorem w₁_ne_zero_of_joined {e : E} (h : Joined e ((-1 : ℤˣ) • e)) : w₁ hp ≠ 0 := by
  intro hw
  obtain ⟨l, hl⟩ := exists_label_of_w₁_eq_zero hp hw
  have := hl _ _ h
  rw [l.flip] at this
  exact one_ne_zero (left_eq_add.mp this)

end TopComb.Height.DoubleCover
