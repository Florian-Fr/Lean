module

public import TopComb.Cohomology.AnnihilatorLocalization.SimplexCochains
public import TopComb.LocalizationFamilies.CoefficientFamily
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Annihilators of the cohomology of a space and of the spaces over it

Let `k` be a commutative ring, `M` a `k`-module and `c ∈ Hᵖ(Z; k)` a class with `c ⌣ H*(Z; M) = 0`.
In general `c` does not vanish, not even in the cohomology with coefficients in the endomorphisms of
`M`, and `f^*c` need not annihilate `H*(Y; M)` for a map `f : Y → Z`. But its square does
(`TopComb.singularCup_square_eq_zero`).

The proof uses a presentation `0 → K → F → M → 0` of the abelian group `M` by free abelian groups.
The product of `c` with the constant classes `m ∈ H⁰(Z; M)` vanishes, hence the cocycle
`σ ↦ (x ↦ c(σ) π(x))` with values in `Hom(F, M)` is a coboundary `δB`. The restriction of `B` to `K`
is a cocycle, and `c ⌣ B|K` is a coboundary by assumption. A cocycle `y` of `Y` with values in `M`
is lifted to `F`; then `c ⌣ y` is, up to a coboundary, the product of `B|K` with a cocycle in `K`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial TauCeti

namespace TopComb

namespace SimplexCochains

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
variable {X Y Z : TopCat.{0}} {p q r n : ℕ}

theorem coboundary_coboundary (φ : Sing X n → A) : coboundary (coboundary φ) = 0 := by
  let E (j : ℕ) := cochainValuesEquiv ℤ (ModuleCat.of ℤ A) (TopCat.toSSet.obj X) j
  obtain ⟨ψ, rfl⟩ := (E n).surjective φ
  have h1 := values_d (M := ModuleCat.of ℤ A) ψ
  have h2 := values_d (M := ModuleCat.of ℤ A)
    (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n ≫ ψ)
  rw [h1, HomologicalComplex.d_comp_d_assoc, Limits.zero_comp] at h2
  exact h2.symm.trans (map_zero _)

theorem prod_add (μ : A →+ B →+ C) (h : p + q = n) (a : Sing X p → A) (b b' : Sing X q → B) :
    prod μ h a (b + b') = prod μ h a b + prod μ h a b' := by
  ext σ
  simp [prod]

theorem prod_zsmul (μ : A →+ B →+ C) (h : p + q = n) (a : Sing X p → A) (m : ℤ)
    (b : Sing X q → B) : prod μ h a (m • b) = m • prod μ h a b := by
  ext σ
  simp [prod]

theorem prod_zero (μ : A →+ B →+ C) (h : p + q = n) (a : Sing X p → A) :
    prod μ h a (0 : Sing X q → B) = 0 := by
  ext σ
  simp [prod]

theorem zero_prod (μ : A →+ B →+ C) (h : p + q = n) (b : Sing X q → B) :
    prod μ h (0 : Sing X p → A) b = 0 := by
  ext σ
  simp [prod]

theorem isCocycle_const (a : A) : IsCocycle fun _ : Sing X 0 ↦ a := fun σ ↦ by
  simp [coboundary, Fin.sum_univ_two]

theorem isCoboundary_zero : IsCoboundary (0 : Sing X n → A) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, funext fun σ ↦ by simp [coboundary]⟩

/-- The associative law. -/
theorem prod_assoc {E G : Type} [AddCommGroup E] [AddCommGroup G] {μ : A →+ E →+ D}
    {ν : B →+ C →+ E} {μ' : G →+ C →+ D} {ν' : A →+ B →+ G}
    (hμ : ∀ a b c, μ a (ν b c) = μ' (ν' a b) c) {m m' : ℕ} (h : q + r = m) (h' : p + m = n)
    (h₁ : p + q = m') (h₁' : m' + r = n) (a : Sing X p → A) (b : Sing X q → B) (c : Sing X r → C) :
    prod μ h' a (prod ν h b c) = prod μ' h₁' (prod ν' h₁ a b) c := by
  ext σ
  subst h h' h₁
  unfold prod
  rw [face_face _ _ _ p _ _ rfl, face_face _ _ _ (p + q) _ _ rfl, face_face _ _ _ 0 _ _ rfl,
    face_face _ _ _ p _ _ (zero_add p), hμ]

/-- A cochain with values in the additive maps out of a free abelian group is a coboundary if its
values on a basis are coboundaries. -/
theorem isCoboundary_of_basis {ι F : Type} [AddCommGroup F] (e : Module.Basis ι ℤ F)
    {g : Sing X n → F →+ A} (h : ∀ i, IsCoboundary fun σ ↦ g σ (e i)) : IsCoboundary g := by
  have hext {u v : F →+ A} (huv : ∀ i, u (e i) = v (e i)) : u = v :=
    AddMonoidHom.toIntLinearMap_injective (e.ext huv)
  cases n with
  | zero => exact funext fun σ ↦ hext fun i ↦ congrFun (show _ = _ from h i) σ
  | succ n =>
    choose θ hθ using h
    refine ⟨fun σ ↦ (e.constr ℤ fun i ↦ θ i σ).toAddMonoidHom, funext fun σ ↦ hext fun i ↦ ?_⟩
    have h1 := coboundary_map (AddMonoidHom.eval (e i))
      (fun σ : Sing X n ↦ (e.constr ℤ fun i ↦ θ i σ).toAddMonoidHom) σ
    refine h1.symm.trans (Eq.trans ?_ (congrFun (hθ i) σ))
    refine congrArg (fun φ ↦ coboundary φ σ) (funext fun τ ↦ ?_)
    exact e.constr_basis ℤ _ i

section Square

variable {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]

/-- **The square of an annihilator annihilates over the base**, for cochains. -/
theorem isCoboundary_square (f : Y ⟶ Z) {c : Sing Z p → k} (hc : IsCocycle c)
    (H : ∀ (q n : ℕ) (h : p + q = n) (y : Sing Z q → M), IsCocycle y →
      IsCoboundary (prod (smulAddHom k M) h c y)) {m : ℕ} (h : p + q = m) (h' : p + m = n)
    {y : Sing Y q → M} (hy : IsCocycle y) :
    IsCoboundary (prod (smulAddHom k M) h' (fun σ ↦ c (push f σ))
      (prod (smulAddHom k M) h (fun σ ↦ c (push f σ)) y)) := by
  set c' : Sing Y p → k := fun σ ↦ c (push f σ)
  have hc' : coboundary c' = 0 := funext fun σ ↦ (coboundary_push f c σ).trans (hc _)
  let F := M →₀ ℤ
  let π : F →+ M := Finsupp.liftAddHom fun m ↦ zmultiplesHom M m
  have hπ (m : M) : π (Finsupp.single m 1) = m :=
    (Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul m)
  let e : Module.Basis M ℤ F := Finsupp.basisSingleOne
  have he (m : M) : e m = Finsupp.single m 1 := congrFun Finsupp.coe_basisSingleOne m
  let K : Submodule ℤ F := LinearMap.ker π.toIntLinearMap
  have hK : Module.Free ℤ K := by
    have : Module.Free ℤ F := Module.Free.of_basis e
    exact K.free_of_isPrincipalIdealRing
  let sm {U : Type} [AddCommGroup U] : k →+ (U →+ M) →+ (U →+ M) :=
    AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (fun u ↦ ((smulAddHom k M) a).comp u)
      fun u v ↦ by ext; simp) fun a b ↦ by ext; simp
  -- the product with the constant classes
  have h1 : IsCoboundary fun σ : Sing Z p ↦ sm (c σ) π := by
    refine isCoboundary_of_basis e fun m ↦ ?_
    have h2 := H 0 p (add_zero p) (fun _ ↦ m) (isCocycle_const m)
    convert h2 using 2 with σ
    change c σ • π (e m) = c (face 0 p _ σ) • m
    rw [face_self, he, hπ]
  cases p with
  | zero =>
    have h2 (σ : Sing Z 0) (m : M) : c σ • m = 0 := by
      have := DFunLike.congr_fun (congrFun (show _ = 0 from h1) σ) (Finsupp.single m 1)
      exact (congrArg (c σ • ·) (hπ m)).symm.trans this
    have h3 : prod (smulAddHom k M) h c' y = 0 := funext fun σ ↦ h2 _ _
    rw [h3, prod_zero]
    exact isCoboundary_zero
  | succ p' =>
    obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨p' + m, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨p' + q, by omega⟩
    obtain ⟨B, hB⟩ := h1
    let ev {U : Type} [AddCommGroup U] : (U →+ M) →+ U →+ M := AddMonoidHom.id _
    -- the lift of `y`
    let y' : Sing Y q → F := fun σ ↦ Finsupp.single (y σ) 1
    have hy' (σ) : coboundary y' σ ∈ K := by
      change π (coboundary y' σ) = 0
      rw [← coboundary_map]
      exact (congrArg (fun φ ↦ coboundary φ σ) (funext fun τ ↦ hπ (y τ))).trans (hy σ)
    let w : Sing Y (q + 1) → K := fun σ ↦ ⟨coboundary y' σ, hy' σ⟩
    have hw : coboundary w = 0 := funext fun σ ↦ Subtype.ext
      ((coboundary_map K.subtype.toAddMonoidHom w σ).symm.trans
        (congrFun (coboundary_coboundary y') σ))
    -- the restriction of `B` to the relations
    let R : Sing Z p' → K →+ M := fun σ ↦ (B σ).comp K.subtype.toAddMonoidHom
    have hR (x : K) : IsCocycle fun σ ↦ R σ x := fun σ ↦ by
      refine (coboundary_map (AddMonoidHom.eval (x : F)) B σ).trans ?_
      rw [hB]
      change c σ • π x = 0
      rw [show π x = 0 from x.2, smul_zero]
    obtain ⟨G, hG⟩ : IsCoboundary (n := p' + p' + 1) (prod sm (by omega) c R) :=
      isCoboundary_of_basis (F := K) (@Module.Free.chooseBasis ℤ K _ _ _ hK) fun i ↦
        H p' _ (by omega) _ (hR _)
    -- the first product
    have h2 : prod (smulAddHom k M) h c' y =
        prod (ev (U := F)) h (coboundary fun σ ↦ B (push f σ)) y' := by
      ext σ
      have h3 : coboundary (fun σ ↦ B (push f σ)) (face 0 (p' + 1) (by omega) σ) =
          sm (c' (face 0 (p' + 1) (by omega) σ)) π :=
        (coboundary_push f B _).trans (congrFun hB _)
      change _ = coboundary (fun σ ↦ B (push f σ)) (face 0 (p' + 1) _ σ) _
      rw [h3]
      exact congrArg (c' (face 0 (p' + 1) _ σ) • ·) (hπ (y (face (p' + 1) q _ σ))).symm
    have h3 := coboundary_prod (ev (U := F)) (show p' + q = m by omega)
      (fun σ ↦ B (push f σ)) y'
    have h4 : prod (ev (U := F)) (show p' + (q + 1) = m + 1 by omega) (fun σ ↦ B (push f σ))
        (coboundary y') = prod (ev (U := K)) (by omega) (fun σ ↦ R (push f σ)) w := rfl
    rw [h4] at h3
    rw [h2, ← sub_eq_iff_eq_add.2 h3, sub_eq_add_neg, ← neg_smul, prod_add, prod_zsmul]
    refine IsCoboundary.add ?_ (IsCoboundary.zsmul _ ?_)
    · refine ⟨(-1 : ℤ) ^ (p' + 1) • prod (smulAddHom k M) (show p' + 1 + m = n by omega) c'
        (prod (ev (U := F)) (by omega) (fun σ ↦ B (push f σ)) y'), ?_⟩
      rw [coboundary_zsmul, coboundary_prod, hc', zero_prod, zero_add, smul_smul, ← mul_pow]
      simp
    · refine ⟨prod (ev (U := K)) (by omega) (fun σ ↦ G (push f σ)) w, ?_⟩
      rw [coboundary_prod, hw, prod_zero, smul_zero, add_zero,
        prod_assoc (μ' := ev (U := K)) (ν' := sm) (fun _ _ _ ↦ rfl) (by omega) h'
          (show p' + 1 + p' = p' + p' + 1 by omega) (by omega)]
      refine congrArg (fun g ↦ prod _ _ g w) (funext fun σ ↦ ?_)
      refine (coboundary_push f G σ).trans ((congrFun hG _).trans ?_)
      change sm _ _ = sm _ _
      rw [← push_face, ← push_face]

end Square

/-! ### Cohomology classes -/

section Classes

variable {k : Type} [CommRing k] {M : ModuleCat.{0} k}

local notation "𝕜" => ModuleCat.of k k

/-- The cochain `φ` is a cocycle of the class `x`. -/
def Represents (φ : Sing X n → M) (x : X.singularCohomology 𝕜 k M n) : Prop :=
  ∃ z, (X.singularCochainComplex 𝕜 k M).homologyπ n z = x ∧
    cochainValuesEquiv k M (TopCat.toSSet.obj X) n
      ((X.singularCochainComplex 𝕜 k M).iCycles n z) = φ

theorem Represents.isCocycle {φ : Sing X n → M} {x : X.singularCohomology 𝕜 k M n}
    (h : Represents φ x) : IsCocycle φ := by
  obtain ⟨z, -, rfl⟩ := h
  refine congrFun ((values_d _).symm.trans ?_)
  refine (congrArg _ (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) z)).trans ?_
  exact map_zero (cochainValuesEquiv k M (TopCat.toSSet.obj X) (n + 1))

theorem exists_represents (x : X.singularCohomology 𝕜 k M n) : ∃ φ, Represents φ x := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    (X.singularCochainComplex 𝕜 k M) n x
  exact ⟨_, z, rfl, rfl⟩

theorem IsCocycle.exists_represents {φ : Sing X n → M} (h : IsCocycle φ) :
    ∃ x : X.singularCohomology 𝕜 k M n, Represents φ x := by
  obtain ⟨ψ, rfl⟩ := (cochainValuesEquiv k M (TopCat.toSSet.obj X) n).surjective φ
  have h0 : (X.singularCochainComplex 𝕜 k M).d n (n + 1) ψ = 0 := by
    refine (cochainValuesEquiv k M (TopCat.toSSet.obj X) (n + 1)).injective ?_
    exact ((values_d ψ).trans (funext h)).trans (map_zero _).symm
  refine ⟨_, (X.singularCochainComplex 𝕜 k M).moduleCatCyclesMk ψ (n + 1) (by simp) h0, rfl, ?_⟩
  exact congrArg _ (HomologicalComplex.iCycles_moduleCatCyclesMk
    (X.singularCochainComplex 𝕜 k M) n ψ (n + 1) (by simp) h0)

theorem Represents.eq_zero_iff {φ : Sing X n → M} {x : X.singularCohomology 𝕜 k M n}
    (h : Represents φ x) : x = 0 ↔ IsCoboundary φ := by
  obtain ⟨z, rfl, rfl⟩ := h
  let L := X.singularCochainComplex 𝕜 k M
  let E (j : ℕ) := cochainValuesEquiv k M (TopCat.toSSet.obj X) j
  cases n with
  | zero =>
    refine (L.moduleCat_homologyπ_eq_zero_iff (m := 0) (by simp) z).trans ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      refine Eq.trans (congrArg (E 0) ?_) (map_zero (E 0))
      rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, L.shape _ _ (by simp)]
      rfl
    · refine ⟨0, (L.moduleCat_iCycles_injective 0) ?_⟩
      rw [map_zero, map_zero]
      have h' : E 0 (L.iCycles 0 z) = 0 := h
      exact ((E 0).injective (h'.trans (map_zero (E 0)).symm)).symm
  | succ n =>
    refine (L.moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) z).trans ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      refine ⟨E n y, ?_⟩
      rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
      exact (values_d y).symm
    · rintro ⟨θ, hθ⟩
      refine ⟨(E n).symm θ, (L.moduleCat_iCycles_injective _) ?_⟩
      refine (L.moduleCat_iCycles_toCycles_apply (n + 1) n ((E n).symm θ)).trans ?_
      refine (E (n + 1)).injective (((values_d _).trans ?_).trans hθ)
      rw [LinearEquiv.apply_symm_apply]

theorem Represents.push {φ : Sing Y n → M} {x : Y.singularCohomology 𝕜 k M n}
    (h : Represents φ x) (f : X ⟶ Y) :
    Represents (fun σ ↦ φ (push f σ)) (TopCat.singularCohomologyMap f n x) := by
  obtain ⟨z, rfl, rfl⟩ := h
  refine ⟨_, (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply _ n z).symm,
    funext fun σ ↦ ?_⟩
  rw [TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply]
  exact cochainValuesEquiv_chainComplexMap k M _ (TopCat.toSSet.map f) n _ σ

theorem Represents.cup {φ : Sing X p → k} {ψ : Sing X q → M}
    {c : X.singularCohomology 𝕜 k 𝕜 p} {x : X.singularCohomology 𝕜 k M q}
    (hφ : Represents (M := 𝕜) φ c) (hψ : Represents ψ x) (h : p + q = n) :
    Represents (prod (smulAddHom k M) h φ ψ)
      (X.singularCup k (λ_ 𝕜).inv (λ_ M).hom p q n h c x) := by
  obtain ⟨y, rfl, rfl⟩ := hφ
  obtain ⟨z, rfl, rfl⟩ := hψ
  refine ⟨_, (TopCat.singularCup_homologyπ X k (λ_ 𝕜).inv (λ_ M).hom p q n h y z).symm,
    funext fun σ ↦ ?_⟩
  rw [TauCeti.ChainComplex.iCycles_cupCycles]
  exact values_cupCochain (λ_ M).hom h _ _ σ

theorem Represents.coefficient {φ : Sing X n → M} {x : X.singularCohomology 𝕜 k M n}
    (h : Represents φ x) {N : ModuleCat.{0} k} (g : M ⟶ N) :
    Represents (fun σ ↦ g (φ σ)) (coefficientMap X g n x) := by
  obtain ⟨z, rfl, rfl⟩ := h
  refine ⟨_, (_root_.ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply k
    ((TopCat.toSSet.obj X).chainComplex 𝕜) g n z).symm, funext fun σ ↦ ?_⟩
  erw [_root_.ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply]
  exact cochainValuesEquiv_comp k M _ n _ g σ

end Classes

end SimplexCochains

variable {k : Type} [CommRing k] {M : ModuleCat.{0} k} {Y Z : TopCat.{0}} {p : ℕ}

/-- **The square of an annihilator annihilates over the base.** If `c ∈ Hᵖ(Z; k)` annihilates
`H*(Z; M)`, then `(f^*c)²` annihilates `H*(Y; M)` for every map `f : Y → Z`. -/
theorem singularCup_square_eq_zero (f : Y ⟶ Z)
    (c : Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (H : ∀ (q n : ℕ) (h : p + q = n) (y : Z.singularCohomology (ModuleCat.of k k) k M q),
      Z.singularCup k (λ_ (ModuleCat.of k k)).inv (λ_ M).hom p q n h c y = 0)
    {q m n : ℕ} (h : p + q = m) (h' : p + m = n)
    (y : Y.singularCohomology (ModuleCat.of k k) k M q) :
    Y.singularCup k (λ_ (ModuleCat.of k k)).inv (λ_ M).hom p m n h'
      (TopCat.singularCohomologyMap f p c)
      (Y.singularCup k (λ_ (ModuleCat.of k k)).inv (λ_ M).hom p q m h
        (TopCat.singularCohomologyMap f p c) y) = 0 := by
  obtain ⟨γ, hγ⟩ := SimplexCochains.exists_represents c
  obtain ⟨φ, hφ⟩ := SimplexCochains.exists_represents y
  refine ((hγ.push f).cup ((hγ.push f).cup hφ h) h').eq_zero_iff.2 ?_
  refine SimplexCochains.isCoboundary_square f hγ.isCocycle (fun q n h ψ hψ ↦ ?_) h h' hφ.isCocycle
  obtain ⟨x, hx⟩ := hψ.exists_represents
  exact (hγ.cup hx h).eq_zero_iff.1 (H q n h x)

end TopComb
