module

public import MetricReconstruction.RotationQuotientEquivariantHomology
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Projective.Basic
import TauCeti.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Ideal.Int

public section

/-!
# Integral Tate cohomology of the equivariant singular chains

The norm detects projectivity of an integral representation inside a projective
representation when the quotient has torsion-free Sylow coinvariants.
-/

noncomputable section

open CategoryTheory Limits TauCeti
open TauCeti.TateCohomology (H0π H0π_eq_zero_iff HNegOneπ HNegOneπ_eq_zero_iff)

namespace MetricReconstruction

variable {G : Type} [Group G] [Fintype G]

/-- The group norm kills the relations defining the integral coinvariants. -/
theorem coinvariantKer_le_normKer_int (A : Rep.{0} ℤ G) :
    Representation.Coinvariants.ker A.ρ ≤ LinearMap.ker A.ρ.norm :=
  Submodule.span_le.mpr fun _ ⟨⟨g, v⟩, hv⟩ => by
    rw [← hv]
    change A.ρ.norm (A.ρ g v - v) = 0
    rw [map_sub, Representation.norm_self_apply, sub_self]

/-- In a short exact sequence of integral representations whose middle term is Tate-acyclic
in degrees zero and minus one, the subrepresentation is acyclic in those degrees if the
sequence remains exact after taking coinvariants and the quotient coinvariants are torsion-free. -/
theorem isZero_tate_zero_and_negOne_of_mono_coinvariants
    {S : ShortComplex (Rep.{0} ℤ G)} (hS : S.ShortExact)
    (hmono : Mono ((Rep.coinvariantsFunctor ℤ G).map S.f))
    (hregular : Function.Injective fun x : (Rep.coinvariantsFunctor ℤ G).obj S.X₃ =>
      Fintype.card G • x)
    (hz₀ : IsZero (tateCohomology S.X₂ 0)) (hz₁ : IsZero (tateCohomology S.X₂ (-1))) :
    IsZero (tateCohomology S.X₁ 0) ∧ IsZero (tateCohomology S.X₁ (-1)) := by
  let F := Rep.coinvariantsFunctor.{0, 0, 0} ℤ G
  have hinj := (Rep.mono_iff_injective S.f).mp hS.mono_f
  have hcoinv := (ModuleCat.mono_iff_injective _).mp hmono
  have hzero (x : S.X₁.V) (hx : S.X₁.ρ.norm x = 0) :
      Representation.Coinvariants.mk S.X₁.ρ x = 0 := by
    apply hcoinv
    rw [map_zero]
    exact (Representation.Coinvariants.mk_eq_zero S.X₂.ρ).mpr
      (ker_norm_le_of_isZero_tateNegOne _ hz₁ (by
        rw [LinearMap.mem_ker]
        exact (norm_hom_apply S.f x).trans (by rw [hx, map_zero])))
  constructor
  · let := ModuleCat.subsingleton_of_isZero hz₀
    refine ModuleCat.isZero_iff_subsingleton.mpr ((subsingleton_iff_forall_eq 0).mpr fun c => ?_)
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (H0π S.X₁)).mp inferInstance c
    let z' : S.X₂.ρ.invariants := ⟨S.f.hom z, fun g => by
      have hg := congrFun (congrArg DFunLike.coe (S.f.hom.isIntertwining' g)) z.val
      exact hg.symm.trans (congrArg S.f.hom (z.property g))⟩
    obtain ⟨y, hy⟩ := (H0π_eq_zero_iff z').mp (Subsingleton.elim _ _)
    change S.X₂.ρ.norm y = S.f.hom z at hy
    have hnorm : S.X₃.ρ.norm (S.g.hom y) = 0 := by
      rw [norm_hom_apply, hy]
      exact congrFun (congrArg (fun f : S.X₁ ⟶ S.X₃ => DFunLike.coe f.hom) S.zero) z.val
    let mk₃ := Representation.Coinvariants.mk S.X₃.ρ
    have hu : mk₃ (S.g.hom y) = 0 := by
      apply hregular
      change Fintype.card G • mk₃ (S.g.hom y) = Fintype.card G • 0
      rw [nsmul_zero]
      calc
        Fintype.card G • mk₃ (S.g.hom y) = mk₃ (S.X₃.ρ.norm (S.g.hom y)) := by
          simp [mk₃, Representation.norm, LinearMap.sum_apply, map_sum,
            Representation.Coinvariants.mk_self_apply]
        _ = 0 := by rw [hnorm, map_zero]
    have hExact := hS.exact.map_of_epi_of_preservesCokernel F hS.epi_g inferInstance
    have hfg := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hExact
    obtain ⟨w, hw⟩ := (hfg (Representation.Coinvariants.mk S.X₂.ρ y)).mp hu
    obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective S.X₁.ρ w
    change Representation.Coinvariants.mk S.X₂.ρ (S.f.hom x) =
      Representation.Coinvariants.mk S.X₂.ρ y at hw
    have hx := coinvariantKer_le_normKer_int S.X₂
      ((Representation.Coinvariants.mk_eq_iff S.X₂.ρ).mp hw)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, norm_hom_apply, hy] at hx
    exact (H0π_eq_zero_iff z).mpr ⟨x, hinj hx⟩
  · refine ModuleCat.isZero_iff_subsingleton.mpr ((subsingleton_iff_forall_eq 0).mpr fun c => ?_)
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (HNegOneπ S.X₁)).mp inferInstance c
    exact (HNegOneπ_eq_zero_iff x).mpr
      ((Representation.Coinvariants.mk_eq_zero S.X₁.ρ).mp (hzero x x.property))

/-- A subrepresentation of an integral projective representation is projective if every
Sylow subgroup preserves its injection on coinvariants and has torsion-free quotient
coinvariants. -/
theorem moduleProjective_of_mono_sylow_coinvariants_int
    {S : ShortComplex (Rep.{0} ℤ G)} (hS : S.ShortExact)
    [Module.Projective ℤ S.X₂.V]
    [Module.Projective (MonoidAlgebra ℤ G) S.X₂.ρ.asModule]
    (hP : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G) [Fintype P],
      let F := Rep.resFunctor (k := ℤ) (P : Subgroup G).subtype ⋙ Rep.coinvariantsFunctor ℤ P
      Mono (F.map S.f) ∧ Function.Injective fun x : F.obj S.X₃ => Fintype.card P • x) :
    Module.Projective (MonoidAlgebra ℤ G) S.X₁.ρ.asModule := by
  classical
  have : Module.Free ℤ S.X₁.V := Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
    S.f.hom.toLinearMap ((Rep.mono_iff_injective _).mp hS.mono_f)
  apply Rep.projective_of_isZero_res_sylow
  intro p hp _
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.choice (inferInstance : Nonempty (Sylow p G))
  let : Fintype P := Fintype.ofFinite P
  obtain ⟨hm, hreg⟩ := hP p P
  obtain ⟨h₀, h₁⟩ := isZero_tate_zero_and_negOne_of_mono_coinvariants
    ((Rep.shortExact_res (P : Subgroup G).subtype).mpr hS) hm hreg
    (Rep.isZero_res_of_projective S.X₂ (P : Subgroup G) 0)
    (Rep.isZero_res_of_projective S.X₂ (P : Subgroup G) (-1))
  refine ⟨P, inferInstance, Or.inr ⟨?_, ?_, h₀, h₁⟩⟩
  · infer_instance
  · intro v hv
    exact (smul_eq_zero.mp hv).resolve_left (by exact_mod_cast hp.ne_zero)

omit [Fintype G] in
/-- Exactness above degree `d` identifies the boundaries in degree `d` with the
opcycles in degree `d + 1`. -/
theorem shortExact_fromOpcycles_pOpcycles
    {R : Type} [CommRing R] (C : ChainComplex (Rep.{0} R G) ℕ) (d : ℕ)
    (h : C.ExactAt (d + 1)) :
    ∃ hz : C.fromOpcycles (d + 1) d ≫ C.pOpcycles d = 0,
      (ShortComplex.mk _ _ hz).ShortExact := by
  have hz : C.fromOpcycles (d + 1) d ≫ C.pOpcycles d = 0 := by
    rw [← cancel_epi (C.pOpcycles (d + 1)), ← Category.assoc, C.p_fromOpcycles, C.d_pOpcycles,
      comp_zero]
  have hmono : Mono (C.fromOpcycles (d + 1) d) := by
    have aux (r : ℕ) (hr : (ComplexShape.down ℕ).next (d + 1) = r) :
        Mono (C.fromOpcycles (d + 1) r) := by
      subst r
      have e : C.fromOpcycles (d + 1) ((ComplexShape.down ℕ).next (d + 1)) =
          (C.sc (d + 1)).fromOpcycles :=
        (cancel_epi (C.pOpcycles (d + 1))).mp ((C.p_fromOpcycles _ _).trans
          (C.sc (d + 1)).p_fromOpcycles.symm)
      rw [e]
      exact (show (C.sc (d + 1)).Exact from h).mono_fromOpcycles
    exact aux d ((ComplexShape.down ℕ).next_eq' rfl)
  refine ⟨hz, ShortComplex.ShortExact.mk' ?_ hmono inferInstance⟩
  apply ShortComplex.exact_of_g_is_cokernel
  have hc := C.opcyclesIsCokernel (i := d + 1) (j := d) ((ComplexShape.down ℕ).prev_eq' rfl)
  refine Cofork.IsColimit.mk _ (fun w => hc.desc (CokernelCofork.ofπ w.π ?_)) ?_ ?_
  · rw [← C.p_fromOpcycles, Category.assoc, CokernelCofork.condition w, comp_zero]
  · intro w
    exact Cofork.IsColimit.π_desc hc
  · intro w m hm
    apply (cancel_epi (C.pOpcycles d)).mp
    rw [show C.pOpcycles d ≫ hc.desc _ = w.π from Cofork.IsColimit.π_desc hc]
    exact hm

/-- The opcycles of an integral chain complex are torsion-free when its homology
and the adjacent chain group below it are torsion-free. -/
theorem injective_nsmul_opcycles_of_injective_nsmul_homology
    (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (d m : ℕ)
    (hH : Function.Injective fun x : C.homology d => m • x)
    (hX : Function.Injective fun x : C.X ((ComplexShape.down ℕ).next d) => m • x) :
    Function.Injective fun x : C.opcycles d => m • x := by
  let S := C.sc d
  let T := ShortComplex.mk S.homologyι S.fromOpcycles S.homologyι_comp_fromOpcycles
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp
    (T.exact_of_f_is_kernel S.homologyIsKernel)
  suffices h : ∀ x : S.opcycles, m • x = 0 → x = 0 by
    intro x y hxy
    exact sub_eq_zero.mp (h (x - y) (by rwa [nsmul_sub, sub_eq_zero]))
  intro x hx
  have hfx : S.fromOpcycles x = 0 := by
    apply hX
    change m • S.fromOpcycles x = m • 0
    rw [← map_nsmul, hx, map_zero, nsmul_zero]
  obtain ⟨z, rfl⟩ := (hex x).mp hfx
  have hz : z = 0 := hH (by
    change m • z = m • 0
    rw [nsmul_zero]
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    exact (map_nsmul T.f.hom m z).trans (hx.trans (map_zero _).symm))
  rw [hz, map_zero]

end MetricReconstruction
