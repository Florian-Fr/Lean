module

public import TopComb.WreathSquareSpectral.AssociatedPages
public import TopComb.WreathSquareSpectral.VectorSpaceCochains
public import TopComb.Cohomology.DoubleCover.Norm

/-!
# The second page by equivariant cochains

Let `π : W → B` be the bundle with fibre `F` associated with a principal double cover `p : E → B`.
The second page of the Serre spectral sequence of `π` with coefficients in `𝔽₂` is computed by the
equivariant cochains of `E` with values in `H^s(F; 𝔽₂)`: the functions `c` on the singular simplices
of `E` with `c(-e) = t c(e)`, where `t` is the operation of `-1` on `H^s(F; 𝔽₂)`
(`TopComb.WreathSquareSpectral.IsAssociatedBundle.equivariantClass`). The element represented by a
cochain `x` of `W` corresponds to the function of the classes of `x` for the charts
(`TopComb.WreathSquareSpectral.IsAssociatedBundle.pageEquiv_filteredPageClass`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity Topology TauCeti.LocalCoefficientSystem

namespace TopComb.WreathSquareSpectral

open Steenrod (LabelledInvolution firstVertex)

local notation "𝔽" => ZMod 2

variable {E B F W : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace W] [MulAction ℤˣ E] [MulAction ℤˣ F] [ContinuousConstSMul ℤˣ F]

variable (F) in
/-- The vector space `H^s(F; 𝔽₂)`. -/
abbrev FibreCohomology (s : ℕ) : Type :=
  (TopCat.of F).singularCohomology (ModuleCat.of 𝔽 𝔽) 𝔽 (ModuleCat.of 𝔽 𝔽) s

variable (F) in
/-- The involution of `H^s(F; 𝔽₂)` of the operation of `-1`. -/
def fibreInvolution (s : ℕ) : FibreCohomology F s →ₗ[𝔽] FibreCohomology F s :=
  fibreRepresentation 𝔽 ℤˣ F s (-1)

theorem fibreInvolution_apply (s : ℕ) (u : FibreCohomology F s) : fibreInvolution F s u =
    TopCat.singularCohomologyMap (TopCat.ofHom
      (⟨fun y ↦ (-1 : ℤˣ) • y, continuous_const_smul (-1 : ℤˣ)⟩ : C(F, F))) s u :=
  congrArg (fun g : ℤˣ ↦ TopCat.singularCohomologyMap (TopCat.ofHom
    (⟨fun y ↦ g • y, continuous_const_smul g⟩ : C(F, F))) s u) (by decide : (-1 : ℤˣ)⁻¹ = -1)

theorem fibreInvolution_involutive (s : ℕ) (u : FibreCohomology F s) :
    fibreInvolution F s (fibreInvolution F s u) = u :=
  (LinearMap.congr_fun (map_mul (fibreRepresentation 𝔽 ℤˣ F s) (-1) (-1)) u).symm.trans (by
    rw [show (-1 : ℤˣ) * -1 = 1 from rfl, map_one]
    rfl)

/-- The equivariant cocycles of degree `n` with values in `M`. -/
def equivariantCocycles {K : SSet.{0}} (I : LabelledInvolution K) {M : Type} [AddCommGroup M]
    [Module 𝔽 M] (t : M →ₗ[𝔽] M) (n : ℕ) : Submodule 𝔽 (K _⦋n⦌ → M) :=
  LinearMap.eqLocus (twist I t n) LinearMap.id ⊓ LinearMap.ker (valueCobd K M n)

theorem mem_equivariantCocycles {K : SSet.{0}} {I : LabelledInvolution K} {M : Type}
    [AddCommGroup M] [Module 𝔽 M] {t : M →ₗ[𝔽] M} {n : ℕ} {c : K _⦋n⦌ → M} :
    c ∈ equivariantCocycles I t n ↔ twist I t n c = c ∧ valueCobd K M n c = 0 := Iff.rfl

namespace IsAssociatedBundle

variable {p : C(E, B)} {q : C(E × F, W)} {π : C(W, B)} (h : IsAssociatedBundle ℤˣ p q π)

/-- The involution of the singular simplices of `E`. -/
def sheetInvolution : LabelledInvolution (TopCat.toSSet.obj (TopCat.of E)) :=
  Height.DoubleCover.involution h.cover (Height.DoubleCover.chosenLabel h.cover)

omit [ContinuousConstSMul ℤˣ F] in
theorem sheetInvolution_apply {n : ℕ} (e : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌)
    (t : TopSimplex n) : singularSimplex (h.sheetInvolution.map.app _ e) t =
      (-1 : ℤˣ) • singularSimplex e t := rfl

omit [ContinuousConstSMul ℤˣ F] in
theorem proj_sheetInvolution {n : ℕ} (e : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    (TopCat.toSSet.map (TopCat.ofHom p)).app _ (h.sheetInvolution.map.app _ e) =
      (TopCat.toSSet.map (TopCat.ofHom p)).app _ e :=
  singularSimplex.injective (ContinuousMap.ext fun _ ↦ h.cover.map_smul (-1))

omit [ContinuousConstSMul ℤˣ F] in
theorem eq_or_eq_of_proj_eq {n : ℕ} {e e' : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌}
    (he : (TopCat.toSSet.map (TopCat.ofHom p)).app _ e' =
      (TopCat.toSSet.map (TopCat.ofHom p)).app _ e) :
    e' = e ∨ e' = h.sheetInvolution.map.app _ e := by
  obtain ⟨g, hg⟩ := (h.cover.toSSet_map_app_eq_iff (p := TopCat.ofHom p) e' e).1 he
  have hg' (t : TopSimplex n) : g • singularSimplex e t = singularSimplex e' t :=
    DFunLike.congr_fun (congrArg singularSimplex hg) t
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact Or.inl (singularSimplex.injective (ContinuousMap.ext fun t ↦
      (hg' t).symm.trans (one_smul _ _)))
  · exact Or.inr (singularSimplex.injective (ContinuousMap.ext fun t ↦ (hg' t).symm))

variable {s : ℕ}

/-- The values of a cochain of `B` with values in the system of local coefficients `ℋ^s(F; 𝔽₂)` in
the coordinates of the sheets. -/
def sheetValues (n : ℕ) : (cochainComplex (h.fibreSystem 𝔽 s)).X n →ₗ[𝔽]
    ((TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ → FibreCohomology F s) :=
  LinearMap.pi fun e ↦ (h.sheetEquiv 𝔽 s (initialVertex e).as
    (x := initialVertex ((TopCat.toSSet.map (TopCat.ofHom p)).app _ e)) rfl).toLinearMap ∘ₗ
    cochainComplexEval (h.fibreSystem 𝔽 s) n ((TopCat.toSSet.map (TopCat.ofHom p)).app _ e)

theorem sheetValues_apply {n : ℕ} (c : (cochainComplex (h.fibreSystem 𝔽 s)).X n)
    (e : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) : h.sheetValues n c e =
      h.sheetEquiv 𝔽 s (initialVertex e).as
        (x := initialVertex ((TopCat.toSSet.map (TopCat.ofHom p)).app _ e)) rfl
          (cochainComplexEval (h.fibreSystem 𝔽 s) n
            ((TopCat.toSSet.map (TopCat.ofHom p)).app _ e) c) := rfl

theorem sheetValues_injective (n : ℕ) : Function.Injective (h.sheetValues (s := s) n) := by
  intro c d hcd
  refine cochainComplex_ext _ fun σ ↦ ?_
  obtain ⟨e, rfl⟩ := h.cover.toSSet_map_app_surjective (p := TopCat.ofHom p) (op ⦋n⦌) σ
  exact (h.sheetEquiv 𝔽 s (initialVertex e).as
    (x := initialVertex ((TopCat.toSSet.map (TopCat.ofHom p)).app _ e)) rfl).injective
      (congrFun hcd e)

/-- The coordinate in a sheet that is the translate of another sheet. -/
theorem sheetEquiv_eval_smul {n : ℕ} (c : (cochainComplex (h.fibreSystem 𝔽 s)).X n)
    {σ σ' : (TopCat.toSSet.obj (TopCat.of B)) _⦋n⦌} (hσ : σ' = σ) {e e' : E} (g : ℤˣ)
    (he : e' = g • e) (hx : p e = (initialVertex σ).as) (hx' : p e' = (initialVertex σ').as) :
    h.sheetEquiv 𝔽 s e' hx' (cochainComplexEval (h.fibreSystem 𝔽 s) n σ' c) =
      fibreRepresentation 𝔽 ℤˣ F s g
        (h.sheetEquiv 𝔽 s e hx (cochainComplexEval (h.fibreSystem 𝔽 s) n σ c)) := by
  subst hσ
  exact h.sheetEquiv_smul s e e' g he hx hx' _

omit [ContinuousConstSMul ℤˣ F] in
theorem initialVertex_sheetInvolution {n : ℕ} (e : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    (initialVertex (X := TopCat.of E) (h.sheetInvolution.map.app _ e)).as =
      (-1 : ℤˣ) • (show E from (initialVertex e).as) := by
  refine (congrArg FundamentalGroupoid.as (initialVertex_eq _)).trans ?_
  exact congrArg ((-1 : ℤˣ) • ·) (congrArg FundamentalGroupoid.as (initialVertex_eq e)).symm

theorem twist_sheetValues {n : ℕ} (c : (cochainComplex (h.fibreSystem 𝔽 s)).X n) :
    twist h.sheetInvolution (fibreInvolution F s) n (h.sheetValues n c) = h.sheetValues n c := by
  have key (e : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
      h.sheetValues n c (h.sheetInvolution.map.app _ e) =
        fibreInvolution F s (h.sheetValues n c e) :=
    h.sheetEquiv_eval_smul c (h.proj_sheetInvolution e) (-1) (h.initialVertex_sheetInvolution e) _ _
  refine funext fun e ↦ ?_
  rw [twist_apply, key, fibreInvolution_involutive]

theorem exists_sheetValues_eq {n : ℕ}
    {c : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ → FibreCohomology F s}
    (hc : twist h.sheetInvolution (fibreInvolution F s) n c = c) :
    ∃ d, h.sheetValues (s := s) n d = c := by
  let l (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋n⦌) : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ :=
    (h.cover.toSSet_map_app_surjective (p := TopCat.ofHom p) (op ⦋n⦌) σ).choose
  have hl (σ) : (TopCat.toSSet.map (TopCat.ofHom p)).app _ (l σ) = σ :=
    (h.cover.toSSet_map_app_surjective (p := TopCat.ofHom p) (op ⦋n⦌) σ).choose_spec
  have hx (σ) : p (initialVertex (l σ)).as = (initialVertex σ).as :=
    congrArg (fun σ ↦ (initialVertex σ).as) (hl σ)
  let d : (cochainComplex (h.fibreSystem 𝔽 s)).X n :=
    (cochainComplexXIso (h.fibreSystem 𝔽 s) n).inv fun σ ↦
      (h.sheetEquiv 𝔽 s (initialVertex (l σ)).as (hx σ)).symm (c (l σ))
  have hd (σ) : h.sheetEquiv 𝔽 s (initialVertex (l σ)).as (hx σ)
      (cochainComplexEval (h.fibreSystem 𝔽 s) n σ d) = c (l σ) :=
    (congrArg _ (cochainComplexXIso_inv_eval (h.fibreSystem 𝔽 s) n _ σ)).trans
      (LinearEquiv.apply_symm_apply _ _)
  refine ⟨d, funext fun e ↦ ?_⟩
  let σ := (TopCat.toSSet.map (TopCat.ofHom p)).app (op ⦋n⦌) e
  rcases h.eq_or_eq_of_proj_eq (hl σ).symm with he | he
  · refine (h.sheetEquiv_eval_smul d (rfl : σ = σ) 1 ?_ (hx σ) rfl).trans ?_
    · rw [one_smul]
      exact congrArg (fun e ↦ (initialVertex e).as) he
    · rw [hd, map_one]
      exact congrArg c he.symm
  · refine (h.sheetEquiv_eval_smul d (rfl : σ = σ) (-1) ?_ (hx σ) rfl).trans ?_
    · exact (congrArg (fun e ↦ (initialVertex e).as) he).trans
        (h.initialVertex_sheetInvolution (l σ))
    · rw [hd]
      have h₁ := congrFun hc (h.sheetInvolution.map.app _ (l σ))
      rw [twist_apply, h.sheetInvolution.map_map_app] at h₁
      exact h₁.trans (congrArg c he.symm)

variable [PathConnectedSpace E]

theorem sheetValues_d {n : ℕ} (c : (cochainComplex (h.fibreSystem 𝔽 s)).X n) :
    h.sheetValues (n + 1) ((cochainComplex (h.fibreSystem 𝔽 s)).d n (n + 1) c) =
      valueCobd _ _ n (h.sheetValues n c) := by
  refine funext fun e ↦ ?_
  rw [sheetValues_apply, cochainComplex_d_eval, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, neg_one_pow_smul]
  have h₁ := (h.fibreValues 𝔽 s).equiv_map (SimplexCategory.δ j) _ e rfl
    (SSet.δ_naturality_apply _ _ _) (cochainComplexEval (h.fibreSystem 𝔽 s) n
      ((TopCat.toSSet.obj (TopCat.of B)).δ j ((TopCat.toSSet.map (TopCat.ofHom p)).app _ e)) c)
  exact (absoluteEquiv 𝔽 F s).symm.injective h₁

/-! ### Classes -/

/-- The cocycles of `B` with values in `ℋ^s(F; 𝔽₂)` are the equivariant cocycles of `E`. -/
def sheetCocycles (s n : ℕ) : LinearMap.ker ((cochainComplex (h.fibreSystem 𝔽 s)).d n (n + 1)).hom
    ≃ₗ[𝔽] equivariantCocycles h.sheetInvolution (fibreInvolution F s) n :=
  LinearEquiv.ofBijective ((h.sheetValues n ∘ₗ Submodule.subtype _).codRestrict
      (equivariantCocycles h.sheetInvolution (fibreInvolution F s) n) fun d ↦
    ⟨h.twist_sheetValues d.1, (h.sheetValues_d d.1).symm.trans
      ((congrArg _ d.2).trans (map_zero _))⟩) <| by
    constructor
    · exact fun c d hcd ↦ Subtype.ext (h.sheetValues_injective n (congrArg Subtype.val hcd))
    · rintro ⟨c, hc, hc'⟩
      obtain ⟨d, rfl⟩ := h.exists_sheetValues_eq hc
      refine ⟨⟨d, h.sheetValues_injective (n + 1) ?_⟩, rfl⟩
      exact (h.sheetValues_d d).trans (Eq.trans hc' (map_zero _).symm)

/-- The class of an equivariant cocycle in `H^n(B; ℋ^s(F; 𝔽₂))`. -/
def equivariantClass (s n : ℕ) :
    equivariantCocycles h.sheetInvolution (fibreInvolution F s) n →ₗ[𝔽]
      (h.fibreSystem 𝔽 s).cohomology n :=
  (cochainComplex (h.fibreSystem 𝔽 s)).moduleCatKerHomologyClass (CochainComplex.next ℕ n) ∘ₗ
    (h.sheetCocycles s n).symm.toLinearMap

theorem equivariantClass_sheetValues {n : ℕ} {d : (cochainComplex (h.fibreSystem 𝔽 s)).X n}
    (hd : (cochainComplex (h.fibreSystem 𝔽 s)).d n (n + 1) d = 0)
    (c : equivariantCocycles h.sheetInvolution (fibreInvolution F s) n)
    (hc : c.1 = h.sheetValues n d) : h.equivariantClass s n c = kerClass d hd := by
  have h₁ : (h.sheetCocycles s n).symm c = ⟨d, hd⟩ :=
    (LinearEquiv.symm_apply_eq _).2 (Subtype.ext hc)
  exact (congrArg _ h₁).trans (moduleCatKerHomologyClass_eq _)

theorem surjective_equivariantClass (s n : ℕ) : Function.Surjective (h.equivariantClass s n) :=
  ((cochainComplex (h.fibreSystem 𝔽 s)).moduleCatKerHomologyClass_surjective
    (CochainComplex.next ℕ n)).comp (h.sheetCocycles s n).symm.surjective

/-- The class of an equivariant cocycle is zero if and only if it is the coboundary of an
equivariant cochain. -/
theorem equivariantClass_eq_zero_iff {n : ℕ}
    (c : equivariantCocycles h.sheetInvolution (fibreInvolution F s) n) :
    h.equivariantClass s n c = 0 ↔
      IsEquivariantCobd h.sheetInvolution (fibreInvolution F s) c.1 := by
  obtain ⟨⟨d, hd⟩, rfl⟩ := (h.sheetCocycles s n).surjective c
  rw [h.equivariantClass_sheetValues hd _ rfl]
  refine (kerClass_eq_zero_iff d hd).trans ?_
  change _ ↔ IsEquivariantCobd _ _ (h.sheetValues n d)
  cases n with
  | zero =>
    constructor
    · rintro ⟨w, rfl⟩
      rw [(cochainComplex (h.fibreSystem 𝔽 s)).shape _ _ (by simp)]
      exact map_zero (h.sheetValues 0)
    · intro h'
      exact ⟨0, (map_zero _).trans (h.sheetValues_injective 0
        (Eq.trans h' (map_zero _).symm)).symm⟩
  | succ n =>
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨h.sheetValues n w, h.twist_sheetValues w, (h.sheetValues_d w).symm⟩
    · rintro ⟨w, hw, hw'⟩
      obtain ⟨w, rfl⟩ := h.exists_sheetValues_eq hw
      exact ⟨w, h.sheetValues_injective (n + 1) ((h.sheetValues_d w).trans hw')⟩

/-! ### The elements of the second page -/

/-- The classes of a cochain of `W` for the charts of the simplices of `E`. -/
def chartValues {n m : ℕ} (hn : n + s = m) :
    filteredCochains 𝔽 (singularProj π) 1 n m →ₗ[𝔽]
      ((TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ → FibreCohomology F s) :=
  LinearMap.pi fun e ↦ (absoluteEquiv 𝔽 F s).toLinearMap ∘ₗ (h.chart e).valueClass hn

theorem sheetValues_valueCochain {n m : ℕ} (hn : n + s = m)
    (x : filteredCochains 𝔽 (singularProj π) 1 n m) :
    h.sheetValues n ((h.fibreValues 𝔽 s).valueCochain hn x) = h.chartValues hn x :=
  funext fun e ↦ (LinearEquiv.symm_apply_eq _).1
    ((h.fibreValues 𝔽 s).equiv_valueCochain hn x _ e rfl)

theorem chartValues_mem {n m : ℕ} (hn : n + s = m)
    (x : filteredCochains 𝔽 (singularProj π) 2 n m) : h.chartValues hn (toOne one_le_two x) ∈
      equivariantCocycles h.sheetInvolution (fibreInvolution F s) n := by
  rw [← sheetValues_valueCochain]
  exact ⟨h.twist_sheetValues _, (h.sheetValues_d _).symm.trans
    ((congrArg _ ((h.fibreValues 𝔽 s).valueCocycle hn x).2.2).trans (map_zero _))⟩

/-- **The second page by equivariant cochains.** The element represented by a cochain `x` of `W`
corresponds to the class of the function of the classes of `x` for the charts. -/
theorem pageEquiv_filteredPageClass {n m : ℕ} (hn : n + s = m)
    (x : filteredCochains 𝔽 (singularProj π) 2 n m) :
    h.pageEquiv 𝔽 n s (filteredPageClass 𝔽 (singularProj π) 2 one_le_two n s m hn x) =
      h.equivariantClass s n ⟨_, h.chartValues_mem hn x⟩ :=
  ((h.fibreValues 𝔽 s).secondPageEquiv_filteredPageClass n hn x).trans
    (h.equivariantClass_sheetValues ((h.fibreValues 𝔽 s).valueCocycle hn x).2.2 _
      (h.sheetValues_valueCochain hn _).symm).symm

/-- The kernel of the map to the second page in terms of the classes for the charts. -/
theorem exists_isRelCobd_iff {n m : ℕ} (hn : n + s = m)
    (x : filteredCochains 𝔽 (singularProj π) 2 n m) :
    (∃ y, VanishesOn (stageSub (singularProj π) (n + 1)) y ∧
      IsRelCobd (stageSub (singularProj π) (n + 1 - 2)) (x.1 - y)) ↔
        IsEquivariantCobd h.sheetInvolution (fibreInvolution F s)
          (h.chartValues hn (toOne one_le_two x)) := by
  refine ((h.fibreValues 𝔽 s).exists_isRelCobd_iff_localClass_eq_zero hn x).trans ?_
  refine Iff.trans ?_ (h.equivariantClass_eq_zero_iff ⟨_, h.chartValues_mem hn x⟩)
  rw [h.equivariantClass_sheetValues ((h.fibreValues 𝔽 s).valueCocycle hn x).2.2 _
    (h.sheetValues_valueCochain hn _).symm]
  rfl

end IsAssociatedBundle

end TopComb.WreathSquareSpectral
