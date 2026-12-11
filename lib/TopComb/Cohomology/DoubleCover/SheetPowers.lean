module

public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.DoubleCover.SheetCup
public import TopComb.Cohomology.DoubleCover.Class
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.ModTwo.Basic

public section

/-!
# Powers of the characteristic class of a double cover

The sheet cocycle with integral singular chains and mod-2 coefficients (the coefficients of
`Postnikov.H`), the transfer, and the nonvanishing of powers of the characteristic class.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/DoubleCoverPowers.lean`.
-/

noncomputable section

namespace TopComb.Geometry.ModTwoCover

open CategoryTheory MonoidalCategory TauCeti Postnikov
open Height (Sing)
open Height.DoubleCover (singMap vertexAt vertexAt_face Label)
open scoped Simplicial
attribute [local instance 1500] ModuleCat.instLinear

abbrev Bit := ZMod 2
abbrev Complex (X : Type) [TopologicalSpace X] :=
  ((Sing X).chainComplex integers).linearYonedaObj ℤ (co Bit)
abbrev Simplex (X : Type) [TopologicalSpace X] (n : ℕ) := (Sing X) _⦋n⦌
abbrev Values (X : Type) [TopologicalSpace X] (n : ℕ) := Simplex X n → Bit
abbrev values (X : Type) [TopologicalSpace X] (n : ℕ) := cochainValuesEquiv ℤ (co Bit) (Sing X) n

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- In characteristic two the alternating coboundary is the sum of the face values. -/
@[expose] def delta (a : Values X n) (s : Simplex X (n+1)) : Bit := ∑ i, a ((Sing X).δ i s)

private theorem sign_smul (i : ℕ) (x : Bit) : (-1 : ℤ)^i • x = x := by
  rw [zsmul_eq_mul]
  push_cast
  simp [CharTwo.neg_eq]

private theorem differential_value (a : (Complex X).X n) (s : Simplex X (n+1)) :
    values X _ ((Complex X).d n (n+1) a) s = delta (values X n a) s := by
  rw [TauCeti.ChainComplex.linearYonedaObj_d_apply]
  simpa only [sign_smul, delta] using cochainValuesEquiv_d ℤ (co Bit) (Sing X) n a s

abbrev cycleValue (z : (Complex X).cycles n) : Values X n :=
  values X n ((Complex X).iCycles n z)

private theorem cycle_closed (z : (Complex X).cycles n) (s : Simplex X (n+1)) :
    delta (cycleValue z) s = 0 := by
  rw [← differential_value, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
  change values X _ (0 : ((Sing X).chainComplex integers).X _ ⟶ co Bit) s = 0
  rw [map_zero]; rfl

private def cycleOf (a : Values X n) (ha : ∀ s, delta a s = 0) : (Complex X).cycles n :=
  (Complex X).moduleCatCyclesMk ((values X n).symm a) (n+1) (by simp) (by
    apply (values X _).injective
    funext s
    rw [differential_value ((values X n).symm a) s, LinearEquiv.apply_symm_apply]
    change delta a s = values X _ (0 : ((Sing X).chainComplex integers).X _ ⟶ co Bit) s
    rw [map_zero]
    exact ha s)

private theorem cycleValue_cycleOf (a : Values X n) (ha : ∀ s, delta a s = 0) :
    cycleValue (cycleOf a ha) = a := by
  unfold cycleValue cycleOf
  refine (congrArg (values X n) ((Complex X).iCycles_moduleCatCyclesMk n _ _ _ _)).trans
    ((values X n).apply_symm_apply a)

theorem exact_iff (z : (Complex X).cycles (n+1)) :
    (Complex X).homologyπ _ z = 0 ↔ ∃ b : Values X n, delta b = cycleValue z := by
  rw [(Complex X).moduleCat_homologyπ_eq_zero_iff (m := n) (by simp)]
  have he (b : (Complex X).X n) : cycleValue ((Complex X).toCycles n (n+1) b) =
      delta (values X n b) := by
    funext s
    rw [cycleValue, HomologicalComplex.moduleCat_iCycles_toCycles_apply, differential_value]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_, (he b).symm⟩
  · rintro ⟨b,hb⟩
    refine ⟨(values X n).symm b, (ModuleCat.mono_iff_injective ((Complex X).iCycles _)).mp
      inferInstance ((values X _).injective ?_)⟩
    exact (he _).trans (by rwa [LinearEquiv.apply_symm_apply])

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E,B)} (hp : IsQuotientCoveringMap p ℤˣ) (l : Label E)

/-- The sheet-change cocycle, using integral singular chains with mod-two coefficients. -/
def sheetCycle : (Complex B).cycles 1 :=
  cycleOf (Height.DoubleCover.parity hp l) (fun s ↦ by
    have h := congrArg (fun a ↦ Height.valC (Sing B) 2 a s) (Height.DoubleCover.parity_closed hp l)
    rw [TauCeti.ChainComplex.linearYonedaObj_d_apply,
      cochainValuesEquiv_d Bit Height.R (Sing B) 1 (Height.DoubleCover.parityCochain hp l) s] at h
    change _ = Height.valC (Sing B) 2 (0 : ((Sing B).chainComplex Height.R).X 2 ⟶ Height.R) s at h
    simpa only [Height.valC, Height.DoubleCover.parityCochain, LinearEquiv.apply_symm_apply, sign_smul,
      map_zero, Pi.zero_apply, delta] using h)

/-- The characteristic class of a double cover in the coefficients used by the vertex estimates. -/
@[expose] def sheetClass : Class B Bit 1 := (Complex B).homologyπ 1 (sheetCycle hp l)

theorem sheetCycle_value : cycleValue (sheetCycle hp l) = Height.DoubleCover.parity hp l :=
  cycleValue_cycleOf _ _

private theorem sheetValue (s : Simplex E 1) :
    cycleValue (sheetCycle hp l) ((singMap p).app _ s) =
      l.value (vertexAt s 1) - l.value (vertexAt s 0) := by
  rw [sheetCycle, cycleValue_cycleOf]
  exact Height.DoubleCover.parity_lift hp l s

private def flip (s : Simplex E n) : Simplex E n :=
  haveI := hp.toContinuousConstSMul
  (-1 : ℤˣ) • s

private theorem flip_flip (s : Simplex E n) : flip hp (flip hp s) = s := by
  let := hp.toContinuousConstSMul
  simp [flip, smul_smul]

private theorem project_flip (s : Simplex E n) : (singMap p).app _ (flip hp s) =
    (singMap p).app _ s :=
  (IsQuotientCoveringMap.toSSet_map_app_eq_iff (p := TopCat.ofHom p) hp _ _).2 ⟨-1, rfl⟩

omit [MulAction ℤˣ E] in
private theorem project_face (s : Simplex E (n+1)) (i : Fin (n+2)) :
    (singMap p).app _ ((Sing E).δ i s) = (Sing B).δ i ((singMap p).app _ s) :=
  ConcreteCategory.congr_hom ((singMap p).naturality (SimplexCategory.δ i).op) s

private theorem flip_face (s : Simplex E (n+1)) (i : Fin (n+2)) :
    flip hp ((Sing E).δ i s) = (Sing E).δ i (flip hp s) := by
  let := hp.toContinuousConstSMul
  let f : C(E,E) := ⟨fun x ↦ (-1 : ℤˣ) • x, continuous_const_smul _⟩
  exact ConcreteCategory.congr_hom ((singMap f).naturality (SimplexCategory.δ i).op) s

/-- The transfer sums a cochain over the two lifts of each simplex. -/
private def transfer (v : Values E n) (s : Simplex B n) : Bit :=
  let t := (Height.DoubleCover.simplex_surj hp n s).choose
  v t + v (flip hp t)

private theorem transfer_lift (v : Values E n) (s : Simplex E n) :
    transfer hp v ((singMap p).app _ s) = v s + v (flip hp s) := by
  let := hp.toContinuousConstSMul
  let t := (Height.DoubleCover.simplex_surj hp n ((singMap p).app _ s)).choose
  have ht : (singMap p).app _ t = (singMap p).app _ s := (Height.DoubleCover.simplex_surj hp n _).choose_spec
  obtain ⟨g,hg⟩ := (IsQuotientCoveringMap.toSSet_map_app_eq_iff (p := TopCat.ofHom p) hp t s).1 ht
  change v t + v (flip hp t) = _
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [← hg, one_smul]
  · change flip hp s = t at hg
    rw [← hg, flip_flip, add_comm]

private theorem transfer_delta (v : Values E n) : delta (transfer hp v) = transfer hp (delta v) := by
  funext s
  obtain ⟨t,rfl⟩ := Height.DoubleCover.simplex_surj hp (n+1) s
  rw [transfer_lift]
  simp only [delta, ← project_face, transfer_lift, flip_face, Finset.sum_add_distrib]

@[expose] def productCycle (z : (Complex B).cycles n) : (Complex B).cycles (n+1) :=
  TauCeti.ChainComplex.cupCycles ℤ ((TopCat.of B).alexanderWhitneyDiagonal (λ_ integers).inv)
    (multiplication Bit) n 1 (n+1) rfl z (sheetCycle hp l)

theorem productClass (z : (Complex B).cycles n) :
    (Complex B).homologyπ _ (productCycle hp l z) =
      cup (multiplication Bit) rfl ((Complex B).homologyπ _ z) (sheetClass hp l) :=
  ((TopCat.of B).singularCup_homologyπ ℤ (λ_ integers).inv (multiplication Bit) n 1 _ rfl _ _).symm

theorem cup_value (φ : ((Sing X).chainComplex integers).X n ⟶ co Bit)
    (ψ : ((Sing X).chainComplex integers).X 1 ⟶ co Bit) (s : Simplex X (n+1)) :
    values X _ (TauCeti.ChainComplex.cupCochain ℤ
      ((TopCat.of X).alexanderWhitneyDiagonal (λ_ integers).inv) (multiplication Bit)
      n 1 (n+1) rfl φ ψ) s =
      values X n φ ((Sing X).map (SimplexCategory.subinterval 0 n (by omega)).op s) *
      values X 1 ψ ((Sing X).map (SimplexCategory.subinterval n 1 (by omega)).op s) := by
  simp only [values, cochainValuesEquiv_apply]
  rw [← ModuleCat.comp_apply, TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal
    (k := ℤ) (TopCat.of X) (λ_ integers).inv (multiplication Bit) n 1 (n+1) rfl φ ψ s,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  rfl

private theorem productValue (z : (Complex B).cycles n) (s : Simplex E (n+1)) :
    cycleValue (productCycle hp l z) ((singMap p).app _ s) =
      cycleValue z ((singMap p).app _ ((Sing E).δ (Fin.last _) s)) *
      (l.value (vertexAt s (Fin.last _)) - l.value (vertexAt s (Fin.last n).castSucc)) := by
  let front := SimplexCategory.subinterval (n := n+1) 0 n (by omega)
  let back := SimplexCategory.subinterval (n := n+1) n 1 (by omega)
  have hfront : front = SimplexCategory.δ (Fin.last (n+1)) := by
    ext i
    change i.val + 0 = ((Fin.last (n+1)).succAbove i).val
    simp
  have hback : (Sing B).map back.op ((singMap p).app _ s) =
      (singMap p).app _ ((Sing E).map back.op s) :=
    (ConcreteCategory.congr_hom ((singMap p).naturality back.op) s).symm
  rw [cycleValue, productCycle, TauCeti.ChainComplex.iCycles_cupCycles]
  refine (cup_value ((Complex B).iCycles n z) ((Complex B).iCycles 1 (sheetCycle hp l))
    ((singMap p).app _ s)).trans ?_
  change cycleValue z ((Sing B).map front.op ((singMap p).app _ s)) *
    cycleValue (sheetCycle hp l) ((Sing B).map back.op ((singMap p).app _ s)) = _
  rw [hfront, ← SimplicialObject.δ_def, ← project_face, hback, sheetValue, vertexAt_face, vertexAt_face]
  have last : back (1 : Fin 2) = Fin.last (n+1) := Fin.ext (show 1+n = n+1 by omega)
  have prev : back (0 : Fin 2) = (Fin.last n).castSucc := Fin.ext (show 0+n = n by omega)
  rw [last, prev]

private def weighted (a : Values B n) (s : Simplex E n) : Bit :=
  a ((singMap p).app _ s) * l.value (vertexAt s (Fin.last n))

private theorem weighted_delta (z : (Complex B).cycles n) (s : Simplex E (n+1)) :
    delta (weighted (p := p) l (cycleValue z)) s =
      cycleValue (productCycle hp l z) ((singMap p).app _ s) := by
  let a (i : Fin (n+2)) := cycleValue z ((singMap p).app _ ((Sing E).δ i s))
  have hc := cycle_closed z ((singMap p).app _ s)
  simp only [delta, ← project_face] at hc
  change ∑ i, a i = 0 at hc
  rw [Fin.sum_univ_castSucc] at hc
  have hsum : ∑ i : Fin (n+1), a i.castSucc = a (Fin.last _) := by
    simpa only [add_sub_cancel_right, zero_sub, CharTwo.neg_eq] using
      congrArg (· - a (Fin.last _)) hc
  have hv (i : Fin (n+2)) : vertexAt ((Sing E).δ i s) (Fin.last n) =
      vertexAt s (i.succAbove (Fin.last n)) :=
    vertexAt_face s (SimplexCategory.δ i) _
  rw [productValue, delta, Fin.sum_univ_castSucc]
  simp only [weighted, hv, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _),
    Fin.succAbove_last_apply]
  change (∑ i : Fin (n+1), a i.castSucc * _) + a (Fin.last _) * _ = a (Fin.last _) * _
  rw [← Finset.sum_mul, hsum, sub_eq_add_neg, CharTwo.neg_eq, mul_add]

private theorem delta_add (a b : Values X n) : delta (a+b) = delta a + delta b := by
  funext s
  simp [delta, Finset.sum_add_distrib]

/-- If positive-degree cohomology upstairs vanishes, right multiplication by the
sheet class has trivial kernel in that degree. The primitive upstairs is the
pulled-back cocycle weighted by the label at the last vertex. -/
theorem eq_zero_of_cup_sheet_eq_zero (van : Subsingleton (Class E Bit (n+1)))
    (x : Class B Bit (n+1))
    (hx : cup (multiplication Bit) rfl x (sheetClass hp l) = 0) : x = 0 := by
  obtain ⟨z,rfl⟩ := (Complex B).moduleCat_homologyπ_surjective (n+1) x
  obtain ⟨b,hb⟩ := (exact_iff (productCycle hp l z)).1 ((productClass hp l z).trans hx)
  let b' : Values E (n+1) := fun s ↦ b ((singMap p).app _ s)
  let u := weighted (p := p) l (cycleValue z) + b'
  have hu (s : Simplex E (n+2)) : delta u s = 0 := by
    have h : delta b' s = delta b ((singMap p).app _ s) := by
      simp only [delta, b', project_face]
    change delta (weighted (p := p) l (cycleValue z) + b') s = 0
    rw [delta_add, Pi.add_apply, weighted_delta hp l, h, hb, CharTwo.add_self_eq_zero]
  have hz : (Complex E).homologyπ _ (cycleOf u hu) = 0 := van.elim _ _
  obtain ⟨v,hv⟩ := (exact_iff (cycleOf u hu)).1 hz
  rw [cycleValue_cycleOf] at hv
  apply (exact_iff z).2
  refine ⟨transfer hp v, ?_⟩
  rw [transfer_delta, hv]
  funext s
  obtain ⟨t,rfl⟩ := Height.DoubleCover.simplex_surj hp (n+1) s
  rw [transfer_lift]
  have hflip : vertexAt (flip hp t) (Fin.last _) = (-1 : ℤˣ) • vertexAt t (Fin.last _) := rfl
  simp only [u, Pi.add_apply, weighted, b', project_flip, hflip, l.flip, mul_add, mul_one]
  rw [show ∀ a b c : Bit, a + b + (a + c + b) = c by decide]

/-- On a path-connected total space, a path from a point to its other lift
projects to a loop on which the sheet class evaluates to one. -/
theorem sheetClass_ne_zero [PathConnectedSpace E] : sheetClass hp l ≠ 0 := by
  intro h
  obtain ⟨b,hb⟩ := (exact_iff (sheetCycle hp l)).1 h
  let x : E := Classical.arbitrary E
  let γ := PathConnectedSpace.somePath x ((-1 : ℤˣ) • x)
  let t : Simplex E 1 := TauCeti.TopCat.simplex₁ (X := TopCat.of E) γ.toContinuousMap
  have eq := congrFun hb ((singMap p).app _ t)
  rw [sheetValue] at eq
  have h₀ : vertexAt t 0 = x :=
    (TauCeti.TopCat.source₁_simplex₁ (X := TopCat.of E) γ.toContinuousMap).trans γ.source
  have h₁ : vertexAt t 1 = (-1 : ℤˣ) • x :=
    (TauCeti.TopCat.target₁_simplex₁ (X := TopCat.of E) γ.toContinuousMap).trans γ.target
  have he : (Sing B).δ 0 ((singMap p).app _ t) = (Sing B).δ 1 ((singMap p).app _ t) := by
    apply (TopCat.toSSetObj₀Equiv (X := TopCat.of B)).injective
    rw [TauCeti.TopCat.toSSetObj₀Equiv_δ_zero, TauCeti.TopCat.toSSetObj₀Equiv_δ_one]
    change p (vertexAt t 1) = p (vertexAt t 0)
    rw [h₁, h₀, hp.map_smul]
  change (∑ i : Fin 2, b ((Sing B).δ i ((singMap p).app _ t))) = _ at eq
  rw [Fin.sum_univ_two, he, CharTwo.add_self_eq_zero, h₁, h₀, l.flip, add_sub_cancel_left] at eq
  exact zero_ne_one eq

/-- All powers through degree `d` survive when the total space is path connected
and its positive-degree mod-two cohomology vanishes below `d`. -/
theorem sheet_powers [PathConnectedSpace E] {d : ℕ}
    (van : ∀ i, 0 < i → i < d → Subsingleton (Class E Bit i)) (j : ℕ) (hj : j < d) :
    posPower (sheetClass hp l) j ≠ 0 := by
  induction j with
  | zero => simpa [posPower] using sheetClass_ne_zero hp l
  | succ j ih =>
    intro h
    have step {i m : ℕ} (hi : 0 < i) (hd : i < d) (e : i+1=m) (x : Class B Bit i)
        (hx : cup (multiplication Bit) e x (sheetClass hp l) = 0) : x = 0 := by
      cases i with
      | zero => omega
      | succ i =>
        subst m
        exact eq_zero_of_cup_sheet_eq_zero hp l (van _ hi hd) x hx
    apply ih (by omega)
    exact step (by simp) (by simpa using hj) _ _ h

end TopComb.Geometry.ModTwoCover
