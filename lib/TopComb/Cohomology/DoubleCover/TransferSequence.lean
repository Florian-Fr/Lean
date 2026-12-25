module

public import TopComb.Cohomology.DoubleCover.Transfer
public import TopComb.Cohomology.ModTwo.CupProducts

@[expose] public section

/-!
# The transfer sequence of a double cover and the cohomology of the base

For a principal double cover `p : E → B` with deck transformation `τ` and characteristic class
`w₁ ∈ H¹(B; 𝔽₂)` the sequence

`Hⁿ(B) --p*--> Hⁿ(E) --tr--> Hⁿ(B) --w₁ ⌣--> Hⁿ⁺¹(B)`

is exact at `Hⁿ(E)` (`exists_pull_eq`, `transfer_eq_zero_iff`) and at the second `Hⁿ(B)`
(`w₁_cup_eq_zero_iff`), and `p* (tr y) = y + τ* y` (`pull_transfer`). It is the transfer sequence of
A. Hatcher, *Algebraic Topology*, Section 3.G, with coefficients in `𝔽₂`.

If `w₁` is nilpotent, properties of the cohomology of `E` pass to `B`:

* `subsingleton_base`: if `Hⁱ(E) = 0` for `i > N`, then `Hⁱ(B) = 0` for `i > N`;
* `finite_base`: if every `Hⁱ(E)` is finite dimensional, then so is every `Hⁱ(B)`.

Without a condition on `w₁`, `Hⁿ(E) ≠ 0` implies `Hⁿ(B) ≠ 0` (`nontrivial_base`), and the transfer
is surjective in degree `n` if `Hⁿ⁺¹(B) = 0` (`transfer_surjective`).
-/

noncomputable section

namespace TopComb.Height.DoubleCover

open CategoryTheory Topology TauCeti MonoidalCategory
open TopComb.Postnikov (pull)
open scoped Simplicial

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ)

/-! ### Exactness -/

/-- **The pullback of a transfer**: `p* (tr y) = y + τ* y`, with the deck transformation `τ`. -/
theorem pull_transfer (n : ℕ) (y : H E n) :
    pull p R n (transfer hp n y) = y + pull (deck hp (-1)) R n y := by
  have h : transferCochain hp ≫ mapC (singMap p) = 𝟙 _ + mapC (singMap (deck hp (-1))) := by
    ext n u
    apply cochain_ext
    intro s
    change valC _ n ((mapC (singMap p)).f n ((transferCochain hp).f n u)) s =
      valC _ n (u + (mapC (singMap (deck hp (-1)))).f n u) s
    rw [valC_mapC, valC_transferCochain, valC_add, valC_mapC]
  change (HomologicalComplex.homologyMap (transferCochain hp) n ≫
    HomologicalComplex.homologyMap (mapC (singMap p)) n) y = _
  rw [← HomologicalComplex.homologyMap_comp, h, HomologicalComplex.homologyMap_add,
    HomologicalComplex.homologyMap_id]
  rfl

/-- Every cochain of the base is the transfer of a cochain. -/
theorem transferCochain_surjective (n : ℕ) (c : (Cx (Sing B)).X n) :
    ∃ v, (transferCochain hp).f n v = c := by
  let l := chosenLabel hp
  let a (s : (Sing E) _⦋n⦌) : F := l.value (vertexAt s 0) * valC _ n c ((singMap p).app _ s)
  let u : (Cx (Sing E)).X n := (valC _ n).symm a
  have ha : valC _ n u = a := (valC _ n).apply_symm_apply a
  refine ⟨u, cochain_ext fun s ↦ ?_⟩
  obtain ⟨t, rfl⟩ := simplex_surj hp n s
  refine (valC_transferCochain hp n u t).trans ?_
  rw [ha]
  simp only [a, project_deck, vertexAt_singMap, deck_apply, l.flip]
  generalize l.value (vertexAt t 0) = d
  generalize valC _ n c ((singMap p).app _ t) = b
  revert d b
  decide

/-- A cochain with transfer zero is the pullback of a cochain. -/
theorem exists_mapC_eq {n : ℕ} {w : (Cx (Sing E)).X n} (hw : (transferCochain hp).f n w = 0) :
    ∃ x, (mapC (singMap p)).f n x = w := by
  have hinv (s : (Sing E) _⦋n⦌) : valC _ n w ((singMap (deck hp (-1))).app _ s) = valC _ n w s := by
    have h := valC_transferCochain hp n w s
    rw [hw, valC_zero] at h
    rw [← sub_eq_zero, CharTwo.sub_eq_add, add_comm]
    exact h.symm
  let a (s : (Sing B) _⦋n⦌) : F := valC _ n w (simplex_surj hp n s).choose
  let x : (Cx (Sing B)).X n := (valC _ n).symm a
  have ha : valC _ n x = a := (valC _ n).apply_symm_apply a
  refine ⟨x, cochain_ext fun s ↦ (valC_mapC p n x s).trans ?_⟩
  rw [ha]
  let := hp.toContinuousConstSMul
  let t := (simplex_surj hp n ((singMap p).app _ s)).choose
  have he : (singMap p).app _ t = (singMap p).app _ s := (simplex_surj hp n _).choose_spec
  obtain ⟨g, hg⟩ :=
    (IsQuotientCoveringMap.toSSet_map_app_eq_iff (p := TopCat.ofHom p) hp t s).mp he
  change valC _ n w t = _
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [← hg, one_smul]
  · rw [← hg]
    exact hinv s

include hp in
/-- Pullback of cochains to the total space is injective. -/
theorem mapC_injective (n : ℕ) : Function.Injective ((mapC (singMap p)).f n) := by
  intro u v h
  apply cochain_ext
  intro s
  obtain ⟨t, rfl⟩ := simplex_surj hp n s
  rw [← valC_mapC, ← valC_mapC, h]

/-- **Exactness at the total space**: a class with transfer zero is pulled back from the base. -/
theorem exists_pull_eq (n : ℕ) (y : H E n) (hy : transfer hp n y = 0) :
    ∃ x, pull p R n x = y := by
  obtain ⟨z, rfl⟩ := (Cx (Sing E)).moduleCat_homologyπ_surjective n y
  have h1 := (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (transferCochain hp) n) z).symm.trans hy
  obtain ⟨c, hc⟩ := ((Cx (Sing B)).moduleCat_homologyπ_eq_zero_iff
    (m := (ComplexShape.up ℕ).prev n) rfl _).mp h1
  obtain ⟨v, rfl⟩ := transferCochain_surjective hp _ c
  let z' := z - (Cx (Sing E)).toCycles _ n v
  have h2 : (transferCochain hp).f n ((Cx (Sing E)).iCycles n z') = 0 := by
    have h3 := congrArg ((Cx (Sing B)).iCycles n) hc
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at h3
    have h4 := HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n (transferCochain hp) z
    rw [map_sub, HomologicalComplex.moduleCat_iCycles_toCycles_apply, map_sub, sub_eq_zero]
    refine h4.symm.trans (h3.symm.trans ?_)
    exact (ConcreteCategory.congr_hom ((transferCochain hp).comm _ n) v)
  obtain ⟨x, hx⟩ := exists_mapC_eq hp h2
  have hd : (Cx (Sing B)).d n (n + 1) x = 0 := by
    apply mapC_injective hp (n + 1)
    rw [map_zero, ← ModuleCat.comp_apply, ← (mapC (singMap p)).comm, ModuleCat.comp_apply]
    refine (congrArg _ hx).trans ?_
    rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  refine ⟨(Cx (Sing B)).homologyπ n ((Cx (Sing B)).moduleCatCyclesMk x (n + 1) (by simp) hd), ?_⟩
  refine (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (mapC (singMap p)) n) _).trans ?_
  have h5 : HomologicalComplex.cyclesMap (mapC (singMap p)) n
      ((Cx (Sing B)).moduleCatCyclesMk x (n + 1) (by simp) hd) = z' := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    refine (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n (mapC (singMap p)) _).trans ?_
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact hx
  refine (congrArg ((Cx (Sing E)).homologyπ n) h5).trans ?_
  rw [map_sub, sub_eq_self]
  exact ((Cx (Sing E)).moduleCat_homologyπ_eq_zero_iff
    (m := (ComplexShape.up ℕ).prev n) rfl _).mpr ⟨v, rfl⟩

/-- The transfer of a class is zero if and only if the class is pulled back from the base. -/
theorem transfer_eq_zero_iff (n : ℕ) (y : H E n) :
    transfer hp n y = 0 ↔ ∃ x, pull p R n x = y := by
  refine ⟨exists_pull_eq hp n y, ?_⟩
  rintro ⟨x, rfl⟩
  exact transfer_pull hp n x

/-- The product of `w₁` with a transfer is zero: if `u` is a cocycle of `E` and `l` a labelling of
the sheets, the transfer of the cochain `s ↦ l(s₀) u(s)` has the coboundary `w₁ ⌣ tr u`. -/
theorem w₁_cup_transfer {n m : ℕ} (h : 1 + n = m) (y : H E n) :
    cup h (w₁ hp) (transfer hp n y) = 0 := by
  obtain rfl : m = n + 1 := by omega
  let l := chosenLabel hp
  obtain ⟨z, rfl⟩ := (Cx (Sing E)).moduleCat_homologyπ_surjective n y
  let z' : (Cx (Sing B)).cycles n := HomologicalComplex.cyclesMap (transferCochain hp) n z
  have h1 : transfer hp n ((Cx (Sing E)).homologyπ n z) = (Cx (Sing B)).homologyπ n z' :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (transferCochain hp) n) z
  rw [h1]
  refine ((TopCat.of B).singularCup_homologyπ F (λ_ R).inv (λ_ R).hom 1 n (n + 1) (by omega)
    (cocycle hp l) z').trans ?_
  let c (s : (Sing E) _⦋n⦌) : F := cycleValue z s
  have hz' (s : (Sing E) _⦋n⦌) : cycleValue z' ((singMap p).app _ s) =
      c s + c ((singMap (deck hp (-1))).app _ s) := by
    refine Eq.trans ?_ (valC_transferCochain hp n ((Cx (Sing E)).iCycles n z) s)
    exact congrArg (fun v ↦ valC (Sing B) n v ((singMap p).app _ s))
      (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n (transferCochain hp) z)
  have hc (s : (Sing E) _⦋n + 1⦌) : ∑ i, c ((Sing E).δ i s) = 0 := by
    change ∑ i, cycleValue z ((Sing E).δ i s) = 0
    rw [← valC_d, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    exact valC_zero _ _
  let a (s : (Sing E) _⦋n⦌) : F := l.value (vertexAt s 0) * c s
  let v : (Cx (Sing E)).X n := (valC _ n).symm a
  have ha : valC _ n v = a := (valC _ n).apply_symm_apply a
  refine ((Cx (Sing B)).moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) _).mpr
    ⟨(transferCochain hp).f n v, ?_⟩
  apply HomologicalComplex.moduleCat_iCycles_injective
  apply cochain_ext
  intro s
  obtain ⟨t, rfl⟩ := simplex_surj hp (n + 1) s
  refine Eq.trans ?_ (valC_cocycle_cup hp l z' t).symm
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, valC_d]
  have hface {k : ℕ} (f : C(E, E)) (s : (Sing E) _⦋k + 1⦌) (i : Fin (k + 2)) :
      (singMap f).app _ ((Sing E).δ i s) = (Sing E).δ i ((singMap f).app _ s) :=
    ConcreteCategory.congr_hom ((singMap f).naturality (SimplexCategory.δ i).op) s
  have hterm (i : Fin (n + 2)) :
      valC _ n ((transferCochain hp).f n v) ((Sing B).δ i ((singMap p).app _ t)) =
        l.value (vertexAt ((Sing E).δ i t) 0) *
          (c ((Sing E).δ i t) + c ((Sing E).δ i ((singMap (deck hp (-1))).app _ t))) +
          c ((Sing E).δ i ((singMap (deck hp (-1))).app _ t)) := by
    have hi : (Sing B).δ i ((singMap p).app _ t) = (singMap p).app _ ((Sing E).δ i t) :=
      (ConcreteCategory.congr_hom ((singMap p).naturality (SimplexCategory.δ i).op) t).symm
    rw [hi, valC_transferCochain, ha]
    simp only [a, vertexAt_singMap, deck_apply, l.flip]
    rw [hface]
    ring
  simp only [hterm, Finset.sum_add_distrib, hc, add_zero]
  have h0 := hc t
  have h1 := hc ((singMap (deck hp (-1))).app _ t)
  rw [Fin.sum_univ_succ] at h0 h1 ⊢
  have hv0 : vertexAt ((Sing E).δ 0 t) 0 = vertexAt t 1 := vertexAt_face t (SimplexCategory.δ 0) 0
  have hv (i : Fin (n + 1)) : vertexAt ((Sing E).δ i.succ t) 0 = vertexAt t 0 :=
    vertexAt_face t (SimplexCategory.δ i.succ) 0
  simp only [hv0, hv, ← Finset.mul_sum, Finset.sum_add_distrib, hz', hface]
  generalize ∑ i : Fin (n + 1), c ((Sing E).δ i.succ t) = d₁ at h0 ⊢
  generalize ∑ i : Fin (n + 1), c ((Sing E).δ i.succ ((singMap (deck hp (-1))).app _ t)) = d₂
    at h1 ⊢
  generalize c ((Sing E).δ 0 t) = e₁ at h0 ⊢
  generalize c ((Sing E).δ 0 ((singMap (deck hp (-1))).app _ t)) = e₂ at h1 ⊢
  generalize l.value (vertexAt t 0) = l₀
  generalize l.value (vertexAt t 1) = l₁
  revert d₁ d₂ e₁ e₂ l₀ l₁
  decide

/-- **Exactness at the base**: `w₁ ⌣ x = 0` if and only if `x` is a transfer. -/
theorem w₁_cup_eq_zero_iff {n m : ℕ} (h : 1 + n = m) (x : H B n) :
    cup h (w₁ hp) x = 0 ↔ ∃ y, transfer hp n y = x := by
  constructor
  · intro hx
    obtain rfl : m = n + 1 := by omega
    exact exists_transfer_eq hp n x hx
  · rintro ⟨y, rfl⟩
    exact w₁_cup_transfer hp h y

/-! ### Consequences for the base -/

include hp

/-- Multiplication by `w₁` is injective on `Hⁿ(B)` if `Hⁿ(E) = 0`. -/
theorem eq_zero_of_w₁_cup_eq_zero {n m : ℕ} [Subsingleton (H E n)] (h : 1 + n = m) (x : H B n)
    (hx : cup h (w₁ hp) x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := (w₁_cup_eq_zero_iff hp h x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

/-- **Vanishing passes to the base.** If `Hⁱ(E) = 0` for `i > N` and a power of `w₁` is zero, then
`Hⁱ(B) = 0` for `i > N`: multiplication by `w₁` is injective in these degrees. -/
theorem subsingleton_base {N m : ℕ} (hE : ∀ i, N < i → Subsingleton (H E i))
    (hw : mono (w₁ hp) m = 0) {i : ℕ} (hi : N < i) : Subsingleton (H B i) := by
  have key (j n : ℕ) (hn : j + i = n) (x : H B i) (hx : cup hn (mono (w₁ hp) j) x = 0) :
      x = 0 := by
    induction j generalizing n with
    | zero =>
      obtain rfl : i = n := by omega
      exact (cup_one_left hn x).symm.trans hx
    | succ j ih =>
      apply ih _ rfl
      have := hE (j + i) (by omega)
      have h1 : 1 + (j + i) = n := by omega
      apply eq_zero_of_w₁_cup_eq_zero hp h1
      rw [mono_succ] at hx
      exact ((TopCat.of B).singularCup_assoc_unit F (show 1 + j = j + 1 by omega) hn rfl h1
        (w₁ hp) (mono (w₁ hp) j) x).symm.trans hx
  refine ⟨fun a b ↦ sub_eq_zero.mp (key m _ rfl _ ?_)⟩
  rw [hw, map_zero, LinearMap.zero_apply]

/-- **Finiteness passes to the base.** If every `Hⁱ(E)` is finite dimensional and a power of `w₁`
is zero, then every `Hⁱ(B)` is finite dimensional. -/
theorem finite_base {m : ℕ} (hE : ∀ i, Module.Finite F (H E i)) (hw : mono (w₁ hp) m = 0)
    (i : ℕ) : Module.Finite F (H B i) := by
  have key (j n : ℕ) (hn : j + i = n) : (LinearMap.ker (cup hn (mono (w₁ hp) j))).FG := by
    induction j generalizing n with
    | zero =>
      obtain rfl : i = n := by omega
      have : LinearMap.ker (cup hn (mono (w₁ hp) 0)) = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        exact fun x hx ↦ (cup_one_left hn x).symm.trans hx
      rw [this]
      exact Submodule.fg_bot
    | succ j ih =>
      refine Submodule.fg_of_fg_map_of_fg_inf_ker (cup rfl (mono (w₁ hp) j)) ?_ ?_
      · have h1 : 1 + (j + i) = n := by omega
        have h2 : (LinearMap.range (transfer hp (j + i)).hom).FG := by
          have := hE (j + i)
          exact Module.Finite.iff_fg.mp (Module.Finite.range _)
        refine h2.of_le ?_
        rintro _ ⟨x, hx, rfl⟩
        apply (w₁_cup_eq_zero_iff hp h1 _).mp
        have hx' : cup hn (mono (w₁ hp) (j + 1)) x = 0 := hx
        rw [mono_succ] at hx'
        exact ((TopCat.of B).singularCup_assoc_unit F (show 1 + j = j + 1 by omega) hn rfl h1
          (w₁ hp) (mono (w₁ hp) j) x).symm.trans hx'
      · exact (ih _ rfl).of_le inf_le_right
  rw [Module.finite_def]
  convert key m _ rfl
  rw [hw, map_zero, LinearMap.ker_zero]

/-- If `Hⁿ(E) ≠ 0`, then `Hⁿ(B) ≠ 0`: otherwise every class of `Hⁿ(E)` has transfer zero, hence is
pulled back from `Hⁿ(B) = 0`. -/
theorem nontrivial_base {n : ℕ} [Nontrivial (H E n)] : Nontrivial (H B n) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  obtain ⟨y, hy⟩ := exists_ne (0 : H E n)
  obtain ⟨x, rfl⟩ := exists_pull_eq hp n y (Subsingleton.elim _ _)
  exact hy (by rw [Subsingleton.elim x 0, map_zero])

/-- The transfer `Hⁿ(E) → Hⁿ(B)` is surjective if `Hⁿ⁺¹(B) = 0`. -/
theorem transfer_surjective {n : ℕ} [Subsingleton (H B (n + 1))] :
    Function.Surjective (transfer hp n) :=
  fun x ↦ (w₁_cup_eq_zero_iff hp (show 1 + n = n + 1 by omega) x).mp (Subsingleton.elim _ _)

end TopComb.Height.DoubleCover
