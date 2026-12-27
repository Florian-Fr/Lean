module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence
public import TauCeti.Algebra.Homology.PrincipalIdealRing
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor

/-!
# Homology with coefficients in a module

Let `R` be a principal ideal domain, `M` an `R`-module and `C` a chain complex of `R`-modules.

* `TopComb.coeffHomology M C j`: the homology `H_j(M ⊗ C)`, where `M` is placed in degree zero.
* `TopComb.nonempty_coeffHomology_equiv`: the **universal coefficient theorem**. If the modules
  `C_j` are free, then `H_j(M ⊗ C)` is the direct sum of `M ⊗ H_j(C)` and `Tor₁(M, H_{j-1}(C))`. It
  is deduced from the Künneth sequence.
* `TopComb.nonempty_coeffHomology_pi_equiv`: if the homology of a free complex `C` is the direct sum
  of the homology of finitely many free complexes, with shifts of the degrees, then the same holds
  for the homology with coefficients in `M`.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 3.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe u

namespace TopComb

/-! ### Sums over pairs with a zero factor -/

section Graded

variable {R : Type u} [Ring R]

/-- If `F(X_p, Y_q)` vanishes for `p ≠ 0`, then the sum of the `F(X_p, Y_q)` with `p + q = m` is
`F(X_0, Y_m)`. -/
theorem nonempty_mapBifunctorMapObj_iso (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R ⥤ ModuleCat.{u} R)
    (X Y : GradedObject ℕ (ModuleCat.{u} R))
    (hX : ∀ p q, p ≠ 0 → IsZero ((F.obj (X p)).obj (Y q))) (m : ℕ)
    [(((GradedObject.mapBifunctor F ℕ ℕ).obj X).obj Y).HasMap fun x : ℕ × ℕ => x.1 + x.2] :
    Nonempty (GradedObject.mapBifunctorMapObj F (fun x : ℕ × ℕ => x.1 + x.2) X Y m ≅
      (F.obj (X 0)).obj (Y m)) := by
  classical
  refine ⟨⟨GradedObject.mapBifunctorMapObjDesc fun p q h =>
      if h' : p = 0 ∧ q = m then eqToHom (by rw [h'.1, h'.2]) else 0,
    GradedObject.ιMapBifunctorMapObj F _ X Y 0 m m (zero_add m), ?_, ?_⟩⟩
  · refine GradedObject.mapBifunctorMapObj_ext _ _ fun p q h => ?_
    by_cases hp : p = 0
    · subst hp
      obtain rfl : q = m := (zero_add q).symm.trans h
      simp
    · exact (hX p q hp).eq_of_src _ _
  · simp

end Graded

/-! ### The universal coefficient theorem -/

section UniversalCoefficients

variable {R : Type u} [CommRing R]

/-- **Homology with coefficients**: the homology `H_j(M ⊗ C)` of a chain complex `C` with
coefficients in the module `M`, where `M` is regarded as a complex in degree zero. -/
abbrev coeffHomology (M : ModuleCat.{u} R) (C : ChainComplex (ModuleCat.{u} R) ℕ) (j : ℕ) :
    ModuleCat.{u} R :=
  (HomologicalComplex.tensorObj ((ChainComplex.single₀ (ModuleCat.{u} R)).obj M) C).homology j

/-- The family of modules `0, H 0, H 1, …`, with a shift by one of the degrees. -/
def degreeShift (H : ℕ → ModuleCat.{u} R) : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R PUnit
  | j + 1 => H j

/-- The value of `Tor₁(M, -)`. -/
abbrev torOne (M X : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ((Tor (ModuleCat.{u} R) 1).obj M).obj X

/-- The left derived functors of an additive functor are additive. -/
theorem leftDerived_additive (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] (n : ℕ) :
    (F.leftDerived n).Additive where
  map_add {X Y f g} := by
    let P := projectiveResolution X
    let Q := projectiveResolution Y
    have h (f : X ⟶ Y) := F.leftDerived_map_eq n f (P := P) (Q := Q)
      (ProjectiveResolution.lift f P Q) (ProjectiveResolution.lift_commutes f P Q)
    rw [F.leftDerived_map_eq n (f + g) (P := P) (Q := Q)
      (ProjectiveResolution.lift f P Q + ProjectiveResolution.lift g P Q) (by
        rw [Preadditive.add_comp, ProjectiveResolution.lift_commutes,
          ProjectiveResolution.lift_commutes, Functor.map_add, Preadditive.comp_add]),
      h f, h g, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

instance (M : ModuleCat.{u} R) : ((Tor (ModuleCat.{u} R) 1).obj M).Additive :=
  leftDerived_additive _ 1

theorem isZero_torOne_left {M : ModuleCat.{u} R} (hM : IsZero M) (X : ModuleCat.{u} R) :
    IsZero (torOne M X) := by
  rw [IsZero.iff_id_eq_zero]
  have h : (1 : ℕ) • 𝟙 M = 0 := by rw [one_smul]; exact hM.eq_of_src _ _
  simpa using nsmul_id_Tor_eq_zero h X 1

theorem isZero_single₀_homology (M : ModuleCat.{u} R) {p : ℕ} (hp : p ≠ 0) :
    IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj M).homology p) :=
  isZero_single_obj_homology _ 0 M p hp

/-- The homology in degree zero of a module, regarded as a complex. -/
def single₀HomologyIso (M : ModuleCat.{u} R) :
    ((ChainComplex.single₀ (ModuleCat.{u} R)).obj M).homology 0 ≅ M :=
  singleObjHomologySelfIso _ 0 M

/-- In degree zero the Künneth map is an epimorphism. -/
theorem epi_homologyKunneth_zero (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    Epi (homologyKunneth K L 0) := by
  have hK : IsIso (K.iCycles 0) := K.isIso_iCycles 0 _ rfl (K.shape _ _ (by simp))
  have hL : IsIso (L.iCycles 0) := L.isIso_iCycles 0 _ rfl (L.shape _ _ (by simp))
  have hKL : IsIso ((HomologicalComplex.tensorObj K L).iCycles 0) :=
    (HomologicalComplex.tensorObj K L).isIso_iCycles 0 _ rfl
      ((HomologicalComplex.tensorObj K L).shape _ _ (by simp))
  have hι : Epi (ιTensorObj K L 0 0 0 rfl) := by
    refine ⟨fun g h hgh => ?_⟩
    refine mapBifunctor.hom_ext fun p q hpq => ?_
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by
      have : p + q = 0 := hpq
      omega
    exact hgh
  have h₁ : cyclesCross K L 0 0 0 rfl ≫ (HomologicalComplex.tensorObj K L).iCycles 0 =
      (K.iCycles 0 ⊗ₘ L.iCycles 0) ≫ ιTensorObj K L 0 0 0 rfl := by simp
  have h₂ : Epi (cyclesCross K L 0 0 0 rfl) := by
    have : Epi (cyclesCross K L 0 0 0 rfl ≫ (HomologicalComplex.tensorObj K L).iCycles 0) := by
      rw [h₁]
      infer_instance
    rw [← Category.comp_id (cyclesCross K L 0 0 0 rfl),
      ← IsIso.hom_inv_id ((HomologicalComplex.tensorObj K L).iCycles 0), ← Category.assoc]
    infer_instance
  have h₃ : (K.homologyπ 0 ⊗ₘ L.homologyπ 0) ≫ homologyCross K L 0 0 0 rfl =
      cyclesCross K L 0 0 0 rfl ≫ (HomologicalComplex.tensorObj K L).homologyπ 0 := by simp
  have h₄ : Epi ((K.homologyπ 0 ⊗ₘ L.homologyπ 0) ≫
      GradedObject.Monoidal.ιTensorObj (fun p ↦ K.homology p) (fun q ↦ L.homology q) 0 0 0 rfl ≫
        homologyKunneth K L 0) := by
    rw [ι_homologyKunneth, h₃]
    infer_instance
  have h₅ := epi_of_epi (K.homologyπ 0 ⊗ₘ L.homologyπ 0)
    (GradedObject.Monoidal.ιTensorObj (fun p ↦ K.homology p) (fun q ↦ L.homology q) 0 0 0 rfl ≫
      homologyKunneth K L 0)
  exact epi_of_epi (GradedObject.Monoidal.ιTensorObj (fun p ↦ K.homology p)
    (fun q ↦ L.homology q) 0 0 0 rfl) (homologyKunneth K L 0)

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **The universal coefficient theorem**: for a complex `C` of free modules over a principal ideal
domain, `H_j(M ⊗ C)` is the direct sum of `M ⊗ H_j(C)` and `Tor₁(M, H_{j-1}(C))`. -/
theorem nonempty_coeffHomology_equiv (M : ModuleCat.{u} R) (C : ChainComplex (ModuleCat.{u} R) ℕ)
    [hC : ∀ q, Module.Free R (C.X q)] (j : ℕ) :
    Nonempty (coeffHomology M C j ≃ₗ[R] (M ⊗ C.homology j : ModuleCat.{u} R) ×
      degreeShift (fun i => torOne M (C.homology i)) j) := by
  set K := (ChainComplex.single₀ (ModuleCat.{u} R)).obj M with hK
  have hP (q : ℕ) : Module.Projective R (C.X q) := Module.Projective.of_free
  have (q : ℕ) : Projective (C.cycles q) :=
    have hf := @free_cycles_of_isPrincipalIdealRing R _ _ _ _ _ C q (hP q)
    have : Module.Projective R (C.cycles q) := Module.Projective.of_free
    ModuleCat.projective_of_categoryTheory_projective (C.cycles q)
  have (q : ℕ) : Projective (cokernel (C.iCycles q)) :=
    have hf := @free_cokernel_iCycles_of_isPrincipalIdealRing R _ _ _ _ _ C q (hP _)
    have : Module.Projective R (cokernel (C.iCycles q) : ModuleCat.{u} R) :=
      Module.Projective.of_free
    ModuleCat.projective_of_categoryTheory_projective _
  have (q : ℕ) : IsSplitMono (C.iCycles q) :=
    @isSplitMono_iCycles_of_isPrincipalIdealRing R _ _ _ _ _ C q (hP _)
  have (p : ℕ) : IsSplitMono (K.iCycles p) := by
    have : IsIso (K.iCycles p) := K.isIso_iCycles p _ rfl (by
      rcases p with - | p
      · exact K.shape _ _ (by simp)
      · exact (isZero_single_obj_X _ 0 M (p + 1) (by simp)).eq_of_src _ _)
    exact IsSplitMono.of_iso _
  have hzero {p : ℕ} (hp : p ≠ 0) : IsZero (K.homology p) := isZero_single₀_homology M hp
  obtain ⟨a⟩ := nonempty_mapBifunctorMapObj_iso (curriedTensor (ModuleCat.{u} R))
    (fun p => K.homology p) (fun q => C.homology q)
    (fun p q hp => Functor.map_isZero (tensorRight (C.homology q)) (hzero hp)) j
  have a' := (a ≪≫ whiskerRightIso (single₀HomologyIso M) (C.homology j)).toLinearEquiv
  rcases j with - | m
  · have h₁ := epi_homologyKunneth_zero K C
    have h₂ := isSplitMono_homologyKunneth K C 0
    have h₃ : IsIso (homologyKunneth K C 0) := isIso_of_mono_of_epi _
    have h₄ : Subsingleton (degreeShift (fun i => torOne M (C.homology i)) 0) :=
      inferInstanceAs (Subsingleton PUnit)
    exact ⟨((asIso (homologyKunneth K C 0)).symm.toLinearEquiv.trans a').trans
      (LinearEquiv.prodUnique (M₂ := PUnit)).symm⟩
  · obtain ⟨b⟩ := nonempty_mapBifunctorMapObj_iso (Tor (ModuleCat.{u} R) 1)
      (fun p => K.homology p) (fun q => C.homology q)
      (fun p q hp => isZero_torOne_left (hzero hp) _) m
    have b' := (b ≪≫ ((Tor (ModuleCat.{u} R) 1).mapIso (single₀HomologyIso M)).app
      (C.homology m)).toLinearEquiv
    have s := (homologyKunnethShortComplexSplitting K C m).isoBinaryBiproduct ≪≫
      ModuleCat.biprodIsoProd _ _
    exact ⟨s.toLinearEquiv.trans (a'.prodCongr b')⟩

end UniversalCoefficients

/-! ### Shifts and sums -/

section Shifts

variable {R : Type u} [CommRing R]

/-- The family of modules `H` with a shift by `n` of the degrees. -/
def iterDegreeShift (H : ℕ → ModuleCat.{u} R) : ℕ → ℕ → ModuleCat.{u} R
  | 0 => H
  | n + 1 => degreeShift (iterDegreeShift H n)

theorem nonempty_iterDegreeShift_equiv {H H' : ℕ → ModuleCat.{u} R}
    (e : ∀ j, Nonempty (H j ≃ₗ[R] H' j)) (n : ℕ) :
    ∀ j, Nonempty (iterDegreeShift H n j ≃ₗ[R] iterDegreeShift H' n j) := by
  induction n with
  | zero => exact e
  | succ n ih => exact fun | 0 => ⟨LinearEquiv.refl _ _⟩ | j + 1 => ih j

/-- An additive functor commutes with finite products of modules. -/
theorem nonempty_obj_pi_equiv {I : Type} [Finite I] (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R)
    [F.Additive] (X : I → ModuleCat.{u} R) :
    Nonempty (F.obj (ModuleCat.of R (∀ i, X i)) ≃ₗ[R] ∀ i, F.obj (X i)) :=
  ⟨(F.mapIso (ModuleCat.biproductIsoPi X).symm ≪≫ F.mapBiproduct X ≪≫
    ModuleCat.biproductIsoPi _).toLinearEquiv⟩

theorem subsingleton_obj_of_subsingleton (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive]
    (X : ModuleCat.{u} R) [Subsingleton X] : Subsingleton (F.obj X) :=
  ModuleCat.subsingleton_of_isZero (F.map_isZero (ModuleCat.isZero_of_subsingleton X))

/-- The formula of the universal coefficient theorem is compatible with shifts. -/
theorem nonempty_iterDegreeShift_prod_equiv (F T : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive]
    [T.Additive] (H : ℕ → ModuleCat.{u} R) (n : ℕ) :
    ∀ j, Nonempty (iterDegreeShift (fun j => ModuleCat.of R
      (F.obj (H j) × degreeShift (fun i => T.obj (H i)) j)) n j ≃ₗ[R]
        F.obj (iterDegreeShift H n j) ×
          degreeShift (fun i => T.obj (iterDegreeShift H n i)) j) := by
  induction n with
  | zero => exact fun j => ⟨LinearEquiv.refl _ _⟩
  | succ n ih =>
    have h₀ : Subsingleton (iterDegreeShift H (n + 1) 0) := inferInstanceAs (Subsingleton PUnit)
    have hF := subsingleton_obj_of_subsingleton F (iterDegreeShift H (n + 1) 0)
    have hT := subsingleton_obj_of_subsingleton T (iterDegreeShift H (n + 1) 0)
    rintro (- | j)
    · have h₁ : Subsingleton (degreeShift (fun i => T.obj (iterDegreeShift H (n + 1) i)) 0) :=
        inferInstanceAs (Subsingleton PUnit)
      have h₂ : Subsingleton (iterDegreeShift (fun j => ModuleCat.of R
        (F.obj (H j) × degreeShift (fun i => T.obj (H i)) j)) (n + 1) 0) :=
          inferInstanceAs (Subsingleton PUnit)
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
    · obtain ⟨e⟩ := ih j
      refine ⟨e.trans ((LinearEquiv.refl R _).prodCongr (Classical.choice ?_))⟩
      rcases j with - | j
      · have h₁ : Subsingleton (degreeShift (fun i => T.obj (iterDegreeShift H n i)) 0) :=
          inferInstanceAs (Subsingleton PUnit)
        exact ⟨@LinearEquiv.ofSubsingleton _ _ _ _ _ _ _ _ h₁ hT⟩
      · exact ⟨LinearEquiv.refl _ _⟩

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **Direct sums and coefficients.** Let `C` and `D i` be complexes of free modules over a
principal ideal domain, where `i` runs through a finite set. If the homology of `C` is the direct
sum of the homology of the `D i`, where the degrees of `D i` are shifted by `n i`, then the same
holds for the homology with coefficients in a module `M`. -/
theorem nonempty_coeffHomology_pi_equiv {I : Type} [Finite I] (M : ModuleCat.{u} R)
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (D : I → ChainComplex (ModuleCat.{u} R) ℕ) (n : I → ℕ)
    [hC : ∀ q, Module.Free R (C.X q)] [hD : ∀ i q, Module.Free R ((D i).X q)]
    (e : ∀ j, Nonempty (C.homology j ≃ₗ[R]
      ∀ i, iterDegreeShift (fun j => (D i).homology j) (n i) j)) (j : ℕ) :
    Nonempty (coeffHomology M C j ≃ₗ[R]
      ∀ i, iterDegreeShift (coeffHomology M (D i)) (n i) j) := by
  let F := tensorLeft M
  let T := (Tor (ModuleCat.{u} R) 1).obj M
  have key (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] (j : ℕ) :
      Nonempty (F.obj (C.homology j) ≃ₗ[R]
        ∀ i, F.obj (iterDegreeShift (fun j => (D i).homology j) (n i) j)) := by
    obtain ⟨e₁⟩ := e j
    obtain ⟨e₂⟩ := nonempty_obj_pi_equiv F
      fun i => iterDegreeShift (fun j => (D i).homology j) (n i) j
    exact ⟨(F.mapIso (LinearEquiv.toModuleIso e₁)).toLinearEquiv.trans e₂⟩
  have hT : Nonempty (degreeShift (fun i => T.obj (C.homology i)) j ≃ₗ[R]
      ∀ i, degreeShift
        (fun j => T.obj (iterDegreeShift (fun j => (D i).homology j) (n i) j)) j) := by
    rcases j with - | j
    · have h₁ : Subsingleton (degreeShift (fun i => T.obj (C.homology i)) 0) :=
        inferInstanceAs (Subsingleton PUnit)
      have h₂ (i : I) : Subsingleton (degreeShift
          (fun j => T.obj (iterDegreeShift (fun j => (D i).homology j) (n i) j)) 0) :=
        inferInstanceAs (Subsingleton PUnit)
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
    · exact key T j
  obtain ⟨e₁⟩ := nonempty_coeffHomology_equiv M C j
  obtain ⟨e₂⟩ := key F j
  obtain ⟨e₃⟩ := hT
  have e₄ (i : I) := (nonempty_iterDegreeShift_prod_equiv F T (fun j => (D i).homology j) (n i)
    j).some
  have e₅ (i : I) := (nonempty_iterDegreeShift_equiv
    (H' := fun j => ModuleCat.of R (F.obj ((D i).homology j) ×
      degreeShift (fun k => T.obj ((D i).homology k)) j))
    (fun j => nonempty_coeffHomology_equiv M (D i) j) (n i) j).some
  let s : ((∀ i, F.obj (iterDegreeShift (fun j => (D i).homology j) (n i) j)) × ∀ i, degreeShift
        (fun j => T.obj (iterDegreeShift (fun j => (D i).homology j) (n i) j)) j) ≃ₗ[R]
      ∀ i, F.obj (iterDegreeShift (fun j => (D i).homology j) (n i) j) × degreeShift
        (fun j => T.obj (iterDegreeShift (fun j => (D i).homology j) (n i) j)) j :=
    { toFun := fun x i => (x.1 i, x.2 i)
      invFun := fun x => (fun i => (x i).1, fun i => (x i).2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨((e₁.trans (e₂.prodCongr e₃)).trans s).trans
    (LinearEquiv.piCongrRight fun i => (e₄ i).symm.trans (e₅ i).symm)⟩

end Shifts

end TopComb
