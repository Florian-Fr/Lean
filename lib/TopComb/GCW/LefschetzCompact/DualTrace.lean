module

public import TopComb.Smith.Cochains
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# Traces on homology and on cohomology over a field

Let `k` be a field, `C` a chain complex of `k`-vector spaces and `A` a one-dimensional vector space.
Evaluation of cocycles on cycles is an isomorphism `Hⁿ(Hom(C, A)) ≅ Hom(Hₙ(C), A)`
(`evalHomology`, `bijective_evalHomology`), natural in `C` (`evalHomology_cohomologyMap`). Hence a
chain map `φ : C → C` has the same trace on `Hⁿ(Hom(C, A))` as on `Hₙ(C)`
(`trace_cohomologyMap_eq`).
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace TopComb

variable {k : Type u} [Field k]

variable (C : ChainComplex (ModuleCat.{u} k) ℕ) (A : ModuleCat.{u} k) (n : ℕ)

/-- The linear form `C_n → A` underlying a cocycle of `Hom(C, A)`. -/
def cocycleHom : (C.linearYonedaObj k A).cycles n →ₗ[k] (C.X n ⟶ A) :=
  ((C.linearYonedaObj k A).iCycles n).hom

/-- A cocycle `u : C_n → A` vanishes on boundaries. -/
theorem d_comp_iCycles_eq_zero (c : (C.linearYonedaObj k A).cycles n) :
    C.d ((ComplexShape.down ℕ).prev n) n ≫
      cocycleHom C A n c = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((C.linearYonedaObj k A).iCycles_d n
    ((ComplexShape.down ℕ).prev n))) c

/-- The linear form on `Hₙ(C)` given by a cocycle. -/
def cocycleEval : (C.linearYonedaObj k A).cycles n →ₗ[k] (C.homology n ⟶ A) where
  toFun c := C.homologyι n ≫ C.descOpcycles
    (cocycleHom C A n c) _ rfl
      (d_comp_iCycles_eq_zero C A n c)
  map_add' c c' := by
    rw [← cancel_epi (C.homologyπ n), Preadditive.comp_add]
    simp only [HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles, map_add,
      Preadditive.comp_add]
  map_smul' a c := by
    rw [← cancel_epi (C.homologyπ n), RingHom.id_apply, Linear.comp_smul]
    simp only [HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles, map_smul,
      Linear.comp_smul]

/-- The value of the linear form of a cocycle on the class of a cycle. -/
theorem homologyπ_cocycleEval (c : (C.linearYonedaObj k A).cycles n) :
    C.homologyπ n ≫ cocycleEval C A n c =
      C.iCycles n ≫ cocycleHom C A n c := by
  change C.homologyπ n ≫ C.homologyι n ≫ C.descOpcycles _ _ _ _ = _
  rw [HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles]

/-- A cycle whose homology class vanishes is a boundary. -/
theorem exists_toCycles_eq_of_homologyπ_eq_zero {ι : Type*} {c : ComplexShape ι}
    (D : HomologicalComplex (ModuleCat.{u} k) c) (i j : ι) (hij : c.prev j = i) (z : D.cycles j)
    (hz : (D.homologyπ j).hom z = 0) : ∃ w : D.X i, (D.toCycles i j).hom w = z :=
  (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (D.toCycles_comp_homologyπ i j)) (D.homologyIsCokernel i j hij)) z hz

/-- A linear map that vanishes on the kernel of `d` factors through `d`. -/
theorem exists_comp_eq_of_ker_le {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (d : U →ₗ[k] V) (f : U →ₗ[k] W)
    (h : LinearMap.ker d ≤ LinearMap.ker f) : ∃ g : V →ₗ[k] W, g ∘ₗ d = f := by
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    ((LinearMap.ker d).liftQ d le_rfl) (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  refine ⟨(LinearMap.ker d).liftQ f h ∘ₗ l, LinearMap.ext fun x => ?_⟩
  have hx : l (d x) = (LinearMap.ker d).mkQ x :=
    LinearMap.congr_fun hl ((LinearMap.ker d).mkQ x)
  change (LinearMap.ker d).liftQ f h (l (d x)) = f x
  rw [hx]
  rfl

/-- The linear form of a coboundary vanishes. -/
theorem toCycles_cocycleEval (w : (C.linearYonedaObj k A).X ((ComplexShape.up ℕ).prev n)) :
    cocycleEval C A n (((C.linearYonedaObj k A).toCycles ((ComplexShape.up ℕ).prev n) n).hom w) =
      0 := by
  rw [← cancel_epi (C.homologyπ n), homologyπ_cocycleEval, comp_zero]
  let w' : C.X ((ComplexShape.up ℕ).prev n) ⟶ A := w
  have h1 : cocycleHom C A n
      (((C.linearYonedaObj k A).toCycles ((ComplexShape.up ℕ).prev n) n).hom w) =
      C.d n ((ComplexShape.up ℕ).prev n) ≫ w' :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((C.linearYonedaObj k A).toCycles_i ((ComplexShape.up ℕ).prev n) n)) w
  rw [h1, C.iCycles_d_assoc, zero_comp]

/-- **Evaluation of cocycles on cycles**: `Hⁿ(Hom(C, A)) → Hom(Hₙ(C), A)`. -/
def evalHomology : (C.linearYonedaObj k A).homology n →ₗ[k] (C.homology n ⟶ A) :=
  (((C.linearYonedaObj k A).homologyIsCokernel ((ComplexShape.up ℕ).prev n) n rfl).desc
    (CokernelCofork.ofπ (Z := ModuleCat.of k (C.homology n ⟶ A))
      (ModuleCat.ofHom (cocycleEval C A n)) (ModuleCat.hom_ext (LinearMap.ext fun w =>
        toCycles_cocycleEval C A n w)))).hom

/-- The value of `evalHomology` on the class of a cocycle. -/
theorem evalHomology_homologyπ (c : (C.linearYonedaObj k A).cycles n) :
    evalHomology C A n (((C.linearYonedaObj k A).homologyπ n).hom c) = cocycleEval C A n c :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((C.linearYonedaObj k A).homologyIsCokernel ((ComplexShape.up ℕ).prev n) n rfl).fac
      (CokernelCofork.ofπ (Z := ModuleCat.of k (C.homology n ⟶ A))
        (ModuleCat.ofHom (cocycleEval C A n)) (ModuleCat.hom_ext (LinearMap.ext fun w =>
          toCycles_cocycleEval C A n w))) WalkingParallelPair.one)) c

/-- **Universal coefficients over a field**: evaluation of cocycles on cycles is bijective. -/
theorem bijective_evalHomology : Function.Bijective (evalHomology C A n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((C.linearYonedaObj k A).homologyπ n)).1
      inferInstance x
    rw [evalHomology_homologyπ] at hx
    let v : C.X n ⟶ A := cocycleHom C A n c
    have hv : C.iCycles n ≫ v = 0 := by
      rw [← homologyπ_cocycleEval, hx, comp_zero]
    have hker : LinearMap.ker (C.d n ((ComplexShape.down ℕ).next n)).hom ≤ LinearMap.ker v.hom := by
      intro z hz
      have h2 : (C.iCycles n).hom (C.cyclesMk z _ rfl hz) = z := C.i_cyclesMk z _ rfl hz
      rw [LinearMap.mem_ker, ← h2]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hv) _
    obtain ⟨g, hg⟩ := exists_comp_eq_of_ker_le _ _ hker
    have hc : ((C.linearYonedaObj k A).toCycles ((ComplexShape.down ℕ).next n) n).hom
        (ModuleCat.ofHom g : C.X ((ComplexShape.down ℕ).next n) ⟶ A) = c := by
      refine (ModuleCat.mono_iff_injective ((C.linearYonedaObj k A).iCycles n)).1 inferInstance ?_
      refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((C.linearYonedaObj k A).toCycles_i ((ComplexShape.down ℕ).next n) n))
          (ModuleCat.ofHom g : C.X ((ComplexShape.down ℕ).next n) ⟶ A)).trans ?_
      exact ModuleCat.hom_ext hg
    rw [← hc]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((C.linearYonedaObj k A).toCycles_comp_homologyπ ((ComplexShape.down ℕ).next n) n)) _
  · intro f
    obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (C.iCycles n).hom
      (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective (C.iCycles n)).1 inferInstance))
    let v : C.X n ⟶ A := ModuleCat.ofHom l ≫ C.homologyπ n ≫ f
    have hiv : C.iCycles n ≫ v = C.homologyπ n ≫ f := by
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      change (C.homologyπ n ≫ f).hom (l ((C.iCycles n).hom z)) = _
      rw [show l ((C.iCycles n).hom z) = z from LinearMap.congr_fun hl z]
    have hdv : ((C.linearYonedaObj k A).d n ((ComplexShape.up ℕ).next n)).hom
        (v : (C.linearYonedaObj k A).X n) = 0 := by
      change C.d ((ComplexShape.up ℕ).next n) n ≫ v = 0
      rw [← C.toCycles_i, Category.assoc, hiv, C.toCycles_comp_homologyπ_assoc, zero_comp]
    refine ⟨((C.linearYonedaObj k A).homologyπ n).hom
      ((C.linearYonedaObj k A).cyclesMk (v : (C.linearYonedaObj k A).X n) _ rfl hdv), ?_⟩
    rw [evalHomology_homologyπ, ← cancel_epi (C.homologyπ n), homologyπ_cocycleEval, ← hiv]
    exact congrArg (C.iCycles n ≫ ·) ((C.linearYonedaObj k A).i_cyclesMk
      (v : (C.linearYonedaObj k A).X n) _ rfl hdv)

variable {C}

/-- **Evaluation is natural**: the linear form of `φ^* x` is the linear form of `x` composed with
`φ_*`. -/
theorem evalHomology_cohomologyMap {C' : ChainComplex (ModuleCat.{u} k) ℕ} (φ : C ⟶ C')
    (x : (C'.linearYonedaObj k A).homology n) :
    evalHomology C A n ((Smith.cohomologyMap φ A n).hom x) =
      HomologicalComplex.homologyMap φ n ≫ evalHomology C' A n x := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((C'.linearYonedaObj k A).homologyπ n)).1
    inferInstance x
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.homologyπ_naturality (Smith.cochainMap φ A) n)) c
  have h2 : cocycleHom C A n
      ((HomologicalComplex.cyclesMap (Smith.cochainMap φ A) n).hom c) =
      φ.f n ≫ cocycleHom C' A n c :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i (Smith.cochainMap φ A) n)) c
  refine (congrArg (evalHomology C A n) h1).trans ?_
  refine (evalHomology_homologyπ C A n
    ((HomologicalComplex.cyclesMap (Smith.cochainMap φ A) n).hom c)).trans ?_
  rw [evalHomology_homologyπ, ← cancel_epi (C.homologyπ n), homologyπ_cocycleEval,
    HomologicalComplex.homologyπ_naturality_assoc, homologyπ_cocycleEval,
    HomologicalComplex.cyclesMap_i_assoc, h2]

/-- **The trace on cohomology is the trace on homology**: for a chain map `φ : C → C` over a field
and a one-dimensional vector space `A`, `Tr(φ^*; Hⁿ(Hom(C, A))) = Tr(φ_*; Hₙ(C))`. -/
theorem trace_cohomologyMap_eq (φ : C ⟶ C) (e : A ≃ₗ[k] k) [Module.Finite k (C.homology n)] :
    LinearMap.trace k _ (Smith.cohomologyMap φ A n).hom =
      LinearMap.trace k _ (HomologicalComplex.homologyMap φ n).hom := by
  let E : (C.linearYonedaObj k A).homology n ≃ₗ[k] Module.Dual k (C.homology n) :=
    (LinearEquiv.ofBijective _ (bijective_evalHomology C A n)).trans
      (ModuleCat.homLinearEquiv.trans (LinearEquiv.congrRight e))
  rw [← LinearMap.trace_transpose' (HomologicalComplex.homologyMap φ n).hom,
    ← LinearMap.trace_conj' _ E]
  congr 1
  refine LinearMap.ext fun f => ?_
  obtain ⟨x, rfl⟩ := E.surjective f
  rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
  refine LinearMap.ext fun z => ?_
  change e ((evalHomology C A n ((Smith.cohomologyMap φ A n).hom x)).hom z) = _
  rw [evalHomology_cohomologyMap]
  rfl

end TopComb
