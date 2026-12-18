module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.TateCohomology.Projective.Basic
import TauCeti.RepresentationTheory.NormSplit.PGroup
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

public section

/-!
# Equivariant chains in codimension two

The singular chains of the covering group give a chain complex of representations. Vanishing
above the local dimension in intermediate quotients controls the top truncation via Sylow
subgroups. Tate cohomology of the top truncation then controls homology of the quotient.
-/

noncomputable section

open CategoryTheory Limits TauCeti

namespace MetricReconstruction

private theorem mono_map_fromOpcycles_iff_exact
    {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesColimits F] :
    Mono (F.map S.fromOpcycles) ↔ (S.map F).Exact := by
  have hc := CokernelCofork.mapIsColimit _ S.opcyclesIsCokernel F
  let e := (S.map F).isoOpcyclesOfIsColimit hc
  have hπ := ShortComplex.π_isoOpcyclesOfIsColimit_hom (S.map F) hc
  have he : e.hom ≫ (S.map F).fromOpcycles = F.map S.fromOpcycles := by
    apply Cofork.IsColimit.hom_ext hc
    change _ ≫ (e.hom ≫ _) = _
    rw [← Category.assoc, show _ ≫ e.hom = (S.map F).pOpcycles from hπ,
      ShortComplex.p_fromOpcycles, CokernelCofork.map_π, ← F.map_comp]
    change F.map S.g = F.map (S.pOpcycles ≫ S.fromOpcycles)
    rw [ShortComplex.p_fromOpcycles]
  rw [← he, mono_comp_iff_of_isIso, ShortComplex.exact_iff_mono_fromOpcycles]

section Norm

variable {k G : Type} [CommRing k] [Group G] [Fintype G]

/-- Vanishing degree-minus-one Tate cohomology puts the norm kernel in the coinvariant kernel. -/
theorem ker_norm_le_of_isZero_tateNegOne (A : Rep.{0} k G)
    (h : IsZero (_root_.tateCohomology A (-1))) :
    LinearMap.ker A.ρ.norm ≤ Representation.Coinvariants.ker A.ρ := by
  intro x hx
  let : Subsingleton (_root_.tateCohomology A (-1)) := ModuleCat.subsingleton_of_isZero h
  exact (TauCeti.TateCohomology.HNegOneπ_eq_zero_iff ⟨x, hx⟩).mp (Subsingleton.elim _ _)

private theorem isZero_tateNegOne_of_ker_norm_le (A : Rep.{0} k G)
    (h : LinearMap.ker A.ρ.norm ≤ Representation.Coinvariants.ker A.ρ) :
    IsZero (_root_.tateCohomology A (-1)) := by
  let π := TauCeti.TateCohomology.HNegOneπ A
  refine ModuleCat.isZero_iff_subsingleton.mpr ((subsingleton_iff_forall_eq 0).2 fun y => ?_)
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance y
  exact (TauCeti.TateCohomology.HNegOneπ_eq_zero_iff x).mpr (h x.property)

/-- A morphism of representations commutes with the group norm. -/
theorem norm_hom_apply {A B : Rep.{0} k G} (f : A ⟶ B) (x : A.V) :
    B.ρ.norm (f.hom x) = f.hom (A.ρ.norm x) := by
  simp only [Representation.norm, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun g _ =>
    (congrFun (congrArg DFunLike.coe (f.hom.isIntertwining' g)) x).symm

private theorem ker_norm_le_of_mono_coinvariants {A B : Rep.{0} k G} (f : A ⟶ B)
    [Mono ((Rep.coinvariantsFunctor k G).map f)]
    (h : LinearMap.ker B.ρ.norm ≤ Representation.Coinvariants.ker B.ρ) :
    LinearMap.ker A.ρ.norm ≤ Representation.Coinvariants.ker A.ρ := by
  intro x hx
  have hf : f.hom x ∈ Representation.Coinvariants.ker B.ρ :=
    h ((norm_hom_apply f x).trans (by rw [LinearMap.mem_ker.mp hx, map_zero]))
  have hinj := (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono ((Rep.coinvariantsFunctor k G).map f))
  apply (Representation.Coinvariants.mk_eq_zero A.ρ).mp
  apply hinj
  rw [map_zero]
  exact (Representation.Coinvariants.mk_eq_zero B.ρ).mpr hf

private theorem mono_coinvariants_of_ker_norm_le {A B : Rep.{0} k G} (f : A ⟶ B) [Mono f]
    (h : LinearMap.ker A.ρ.norm ≤ Representation.Coinvariants.ker A.ρ) :
    Mono ((Rep.coinvariantsFunctor k G).map f) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective A.ρ y
  have hf : f.hom x ∈ Representation.Coinvariants.ker B.ρ :=
    (Representation.Coinvariants.mk_eq_zero B.ρ).mp (LinearMap.mem_ker.mp hy)
  have hker : Representation.Coinvariants.ker B.ρ ≤ LinearMap.ker B.ρ.norm :=
    Submodule.span_le.mpr fun _ ⟨⟨g, v⟩, hv⟩ => by
      rw [← hv]
      change B.ρ.norm (B.ρ g v - v) = 0
      rw [map_sub, Representation.norm_self_apply, sub_self]
  have hinj := (Rep.mono_iff_injective f).mp inferInstance
  apply (Representation.Coinvariants.mk_eq_zero A.ρ).mpr
  apply h
  apply hinj
  rw [← norm_hom_apply, map_zero]
  exact hker hf

end Norm

section FieldNorm

variable {k G : Type} [Field k] [Group G] [Fintype G]

/-- A map into a projective representation that is injective on Sylow coinvariants has a
projective domain over the group algebra in characteristic `p`. -/
theorem moduleProjective_of_mono_sylow_coinvariants {p : ℕ} [Fact p.Prime] [CharP k p]
    {A B : Rep.{0} k G} (f : A ⟶ B) [Module.Projective (MonoidAlgebra k G) B.ρ.asModule]
    (P : Sylow p G) [Fintype P]
    (hmono : Mono (((Rep.resFunctor (k := k) (P : Subgroup G).subtype) ⋙
      Rep.coinvariantsFunctor k P).map f)) :
    Module.Projective (MonoidAlgebra k G) A.ρ.asModule := by
  let : Mono ((Rep.coinvariantsFunctor k P).map ((Rep.resFunctor (P : Subgroup G).subtype).map f)) :=
    hmono
  have hnorm := ker_norm_le_of_mono_coinvariants ((Rep.resFunctor (P : Subgroup G).subtype).map f)
    (ker_norm_le_of_isZero_tateNegOne _ (Rep.isZero_res_of_projective B (P : Subgroup G) (-1)))
  have hP := Representation.id_mem_range_norm_linHom_of_ker_norm_le p P.isPGroup _ hnorm
  obtain ⟨φ, hφ⟩ := Representation.index_nsmul_id_mem_range_norm_linHom A.ρ (P : Subgroup G) hP
  have hindex : ((P : Subgroup G).index : k) ≠ 0 := fun h =>
    P.not_dvd_index ((CharP.cast_eq_zero_iff k p _).mp h)
  apply Rep.moduleProjective_of_id_mem_range_norm_linHom A
  refine ⟨((P : Subgroup G).index : k)⁻¹ • φ, ?_⟩
  rw [map_smul, hφ, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hindex, one_smul]

end FieldNorm

section ProjectiveNorm

variable {k G : Type} [CommRing k] [Group G] [Fintype G]

/-- A projective representation has zero Tate cohomology. -/
theorem isZero_tate_of_projective (A : Rep.{0} k G)
    [Module.Projective (MonoidAlgebra k G) A.ρ.asModule] (i : ℤ) :
    IsZero (_root_.tateCohomology A i) := by
  have : Projective A := by
    rwa [← Rep.equivalenceModuleMonoidAlgebra.map_projective_iff, ← IsProjective.iff_projective]
  have h := (Retract.mk _ _ (Projective.factorThru_comp (𝟙 A) (Rep.indBotCounit A))).map
    (_root_.tateCohomologyFunctor i)
  have hz := TauCeti.TateCohomology.isZero_indBot (k := k) (G := G) A.V i
  exact (IsZero.iff_id_eq_zero _).mpr (h.retract.symm.trans (by rw [hz.eq_zero_of_tgt h.i, zero_comp]))

end ProjectiveNorm

section Chains

variable {k G : Type} [CommRing k] [Group G]

private theorem fromOpcycles_eq_sc (C : ChainComplex (Rep.{0} k G) ℕ) (i : ℕ) :
    C.fromOpcycles i ((ComplexShape.down ℕ).next i) = (C.sc i).fromOpcycles :=
  (cancel_epi (C.pOpcycles i)).mp ((C.p_fromOpcycles _ _).trans (C.sc i).p_fromOpcycles.symm)

/-- Exactness of the mapped chain complex makes the map from the opcycles injective after
applying a colimit-preserving functor. -/
theorem mono_coinvariant_map_fromOpcycles
    (C : ChainComplex (Rep.{0} k G) ℕ) (i r : ℕ) (hr : (ComplexShape.down ℕ).next i = r)
    (F : Rep.{0} k G ⥤ ModuleCat.{0} k) [F.PreservesZeroMorphisms] [PreservesColimits F]
    (h : ((F.mapHomologicalComplex _).obj C).ExactAt i) : Mono (F.map (C.fromOpcycles i r)) := by
  subst r
  rw [fromOpcycles_eq_sc]
  exact (mono_map_fromOpcycles_iff_exact (C.sc i) F).mpr h

/-- If the complex is exact one degree higher, the opcycles in that degree embed as the
boundaries in the given degree. -/
theorem shortExact_topCycles (C : ChainComplex (Rep.{0} k G) ℕ) (j : ℕ)
    (h : C.ExactAt (j + 1)) :
    ∃ f : C.opcycles (j + 1) ⟶ C.cycles j,
      ∃ hf : f ≫ C.homologyπ j = 0, (ShortComplex.mk f (C.homologyπ j) hf).ShortExact := by
  have hnext := (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)
  have hmono : Mono (C.fromOpcycles (j + 1) j) := by
    have aux (r : ℕ) (hr : (ComplexShape.down ℕ).next (j + 1) = r) :
        Mono (C.fromOpcycles (j + 1) r) := by
      subst r
      rw [fromOpcycles_eq_sc]
      exact (show (C.sc (j + 1)).Exact from h).mono_fromOpcycles
    exact aux j hnext
  have hkill : C.d (j + 2) (j + 1) ≫ C.toCycles (j + 1) j = 0 := by
    rw [← cancel_mono (C.iCycles j), Category.assoc, C.toCycles_i, C.d_comp_d, zero_comp]
  let f := C.descOpcycles' (C.toCycles (j + 1) j) (j + 2) rfl hkill
  have hfac : C.pOpcycles (j + 1) ≫ f = C.toCycles (j + 1) j := C.p_descOpcycles _ _ _ _
  have hsub : f ≫ C.iCycles j = C.fromOpcycles (j + 1) j := by
    rw [← cancel_epi (C.pOpcycles (j + 1)), ← Category.assoc, hfac, C.toCycles_i,
      C.p_fromOpcycles]
  have : Mono f := mono_of_mono_fac hsub
  have hf : f ≫ C.homologyπ j = 0 := by
    rw [← cancel_epi (C.pOpcycles (j + 1)), ← Category.assoc, hfac,
      C.toCycles_comp_homologyπ, comp_zero]
  refine ⟨f, hf, ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance⟩
  let S := ShortComplex.mk f (C.homologyπ j) hf
  have hS : IsColimit (CokernelCofork.ofπ S.g S.zero) := by
    have hprev := (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)
    have hC := C.homologyIsCokernel (j + 1) j hprev
    refine Cofork.IsColimit.mk _ (fun w => hC.desc
      (CokernelCofork.ofπ w.π (by rw [← hfac, Category.assoc, w.condition, zero_comp, comp_zero]))) ?_ ?_
    · intro w
      exact Cofork.IsColimit.π_desc hC
    · intro w m hm
      apply (cancel_epi (C.homologyπ j)).mp
      rw [show C.homologyπ j ≫ hC.desc _ = w.π from Cofork.IsColimit.π_desc hC]
      exact hm
  exact S.exact_of_g_is_cokernel hS

end Chains

section FieldChains

variable {k G : Type} [Field k] [Group G]

/-- Homology in degree `j + 1` of the coinvariant complex vanishes if the degree `j + 2`
homology of the original complex has zero degree-one Tate cohomology. The complex has projective
terms and is exact immediately above and in the two degrees below `j + 2`. Exactness above `j + 2`
is also required after taking coinvariants under a Sylow `p`-subgroup. -/
theorem isZero_topPred_coinvariantHomology [Fintype G] {p : ℕ} [Fact p.Prime] [CharP k p]
    (C : ChainComplex (Rep.{0} k G) ℕ) (j : ℕ)
    (hproj : ∀ i, Module.Projective (MonoidAlgebra k G) (C.X i).ρ.asModule)
    (hupper : C.ExactAt (j + 3)) (hmiddle : C.ExactAt (j + 1)) (hlower : C.ExactAt j)
    (P : Sylow p G) [Fintype P]
    (hP : (((Rep.resFunctor (k := k) (P : Subgroup G).subtype) ⋙
      Rep.coinvariantsFunctor k P).mapHomologicalComplex _ |>.obj C).ExactAt (j + 3))
    (htop : IsZero (_root_.tateCohomology (C.homology (j + 2)) 1)) :
    IsZero (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _ |>.obj C).homology (j + 1)) := by
  let F := Rep.coinvariantsFunctor k G
  let FP := Rep.resFunctor (k := k) (P : Subgroup G).subtype ⋙ Rep.coinvariantsFunctor k P
  have hmonoP : Mono (FP.map (C.fromOpcycles (j + 3) (j + 2))) := by
    have hnext := (ComplexShape.down ℕ).next_eq'
      (show (ComplexShape.down ℕ).Rel (j + 3) (j + 2) from rfl)
    exact mono_coinvariant_map_fromOpcycles C (j + 3) (j + 2) hnext FP hP
  let : Module.Projective (MonoidAlgebra k G) (C.X (j + 2)).ρ.asModule := hproj _
  let : Module.Projective (MonoidAlgebra k G) (C.opcycles (j + 3)).ρ.asModule :=
    moduleProjective_of_mono_sylow_coinvariants (C.fromOpcycles (j + 3) (j + 2)) P hmonoP
  obtain ⟨f, hf, hS⟩ := shortExact_topCycles C (j + 2) hupper
  have hzTop : IsZero (_root_.tateCohomology (C.cycles (j + 2)) 1) :=
    TauCeti.TateCohomology.isZero_X₂_of_isZero_X₁_of_isZero_X₃ hS 1
      (isZero_tate_of_projective _ _) htop
  let : Module.Projective (MonoidAlgebra k G) (C.X (j + 1)).ρ.asModule := hproj _
  have hS₁ := C.shortExact_mk_iCycles_toCycles (j + 2) (j + 1) rfl hmiddle
  have hS₂ := C.shortExact_mk_iCycles_toCycles (j + 1) j rfl hlower
  have hzMiddle : IsZero (_root_.tateCohomology (C.cycles (j + 1)) 0) :=
    TauCeti.TateCohomology.isZero_X₃_of_isZero_X₂_of_isZero_X₁ hS₁ 0 1 (by decide)
      (isZero_tate_of_projective _ _) hzTop
  have hzLower : IsZero (_root_.tateCohomology (C.cycles j) (-1)) :=
    TauCeti.TateCohomology.isZero_X₃_of_isZero_X₂_of_isZero_X₁ hS₂ (-1) 0 (by decide)
      (isZero_tate_of_projective _ _) hzMiddle
  have hmono : Mono (F.map (C.iCycles j)) :=
    mono_coinvariants_of_ker_norm_le _ (ker_norm_le_of_isZero_tateNegOne _ hzLower)
  have hex := hS₂.exact.map_of_epi_of_preservesCokernel F hS₂.epi_g inferInstance
  let W := ShortComplex.mk (C.d (j + 2) (j + 1)) (C.toCycles (j + 1) j) (by
    rw [← cancel_mono (C.iCycles j), Category.assoc, C.toCycles_i, C.d_comp_d, zero_comp])
  let φ : W ⟶ ShortComplex.mk (C.iCycles (j + 1)) (C.toCycles (j + 1) j)
      (C.iCycles_toCycles (j + 1) j) :=
    ⟨C.toCycles (j + 2) (j + 1), 𝟙 _, 𝟙 _, by simp [W], by simp [W]⟩
  let D := C.sc' (j + 2) (j + 1) j
  let ψ : W ⟶ D :=
    ⟨𝟙 _, 𝟙 _, C.iCycles j, by rfl, by simp [W, D]⟩
  have : Epi φ.τ₁ := hS₁.epi_g
  have : Epi ((F.mapShortComplex.map φ).τ₁) := inferInstanceAs (Epi (F.map φ.τ₁))
  have : IsIso ((F.mapShortComplex.map φ).τ₂) := inferInstanceAs (IsIso (F.map (𝟙 _)))
  have : Mono ((F.mapShortComplex.map φ).τ₃) := inferInstanceAs (Mono (F.map (𝟙 _)))
  have hw : (W.map F).Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (F.mapShortComplex.map φ)).mpr hex
  have : Epi ((F.mapShortComplex.map ψ).τ₁) := inferInstanceAs (Epi (F.map (𝟙 _)))
  have : IsIso ((F.mapShortComplex.map ψ).τ₂) := inferInstanceAs (IsIso (F.map (𝟙 _)))
  have : Mono ((F.mapShortComplex.map ψ).τ₃) := hmono
  have hd := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (F.mapShortComplex.map ψ)).mp hw
  let CF := (F.mapHomologicalComplex _).obj C
  have hprev := (ComplexShape.down ℕ).prev_eq'
    (show (ComplexShape.down ℕ).Rel (j + 2) (j + 1) from rfl)
  have hnext := (ComplexShape.down ℕ).next_eq'
    (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)
  exact (CF.exactAt_iff_isZero_homology (j + 1)).mp
    (ShortComplex.exact_of_iso (CF.isoSc' (j + 2) (j + 1) j hprev hnext).symm hd)

end FieldChains

end MetricReconstruction
