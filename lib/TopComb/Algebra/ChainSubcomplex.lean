module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Subcomplexes and quotient complexes of complexes of modules

Let `B` be a homological complex of modules, and let `A i` be submodules of the modules `B.X i`
such that the differentials map `A i` into `A j`. The submodules form a complex, the subcomplex
`TopComb.chainSubcomplex`, and the quotients form a complex, `TopComb.chainQuotient`. The inclusion
and the projection give a short exact sequence of complexes, and the connecting homomorphism of its
long exact homology sequence sends the class of `b + A i` to the class of the differential of `b`.

## Main declarations

* `TopComb.chainSubcomplex`, `TopComb.chainQuotient`;
* `TopComb.chainSubcomplexShortComplex` and `TopComb.chainSubcomplexShortComplex_shortExact`;
* `TopComb.chainSubcomplexShortComplexMap`: the map induced by a chain map that is compatible with
  the submodules;
* `TopComb.chainQuotientIso`: the third term of a short exact sequence as a quotient complex;
* `TopComb.chainSubcomplex_δ`: the connecting homomorphism on classes.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

noncomputable section Subcomplex

universe v u

namespace TopComb

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (B : HomologicalComplex (ModuleCat.{v} R) c) (A : ∀ i, Submodule R (B.X i))
  (hA : ∀ i j, A i ≤ (A j).comap (B.d i j).hom)

/-- The subcomplex of a complex of modules given by submodules that are compatible with the
differentials. -/
def chainSubcomplex : HomologicalComplex (ModuleCat.{v} R) c where
  X i := ModuleCat.of R (A i)
  d i j := ModuleCat.ofHom ((B.d i j).hom.restrict (hA i j))
  shape i j h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x : A i => Subtype.ext ?_)
    exact congrArg (fun g => g.hom x.1) (B.shape i j h)
  d_comp_d' i j k _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x : A i => Subtype.ext ?_)
    exact B.d_comp_d_apply i j k x.1

/-- The quotient complex of a complex of modules by submodules that are compatible with the
differentials. -/
def chainQuotient : HomologicalComplex (ModuleCat.{v} R) c where
  X i := ModuleCat.of R (B.X i ⧸ A i)
  d i j := ModuleCat.ofHom ((A i).mapQ (A j) (B.d i j).hom (hA i j))
  shape i j h := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    exact congrArg (Submodule.Quotient.mk (p := A j)) (congrArg (fun g => g.hom x) (B.shape i j h))
  d_comp_d' i j k _ _ := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    exact congrArg (Submodule.Quotient.mk (p := A k)) (B.d_comp_d_apply i j k x)

/-- The inclusion of a subcomplex. -/
def chainSubcomplexι : chainSubcomplex B A hA ⟶ B where
  f i := ModuleCat.ofHom (A i).subtype
  comm' _ _ _ := rfl

/-- The projection to the quotient complex. -/
def chainQuotientπ : B ⟶ chainQuotient B A hA where
  f i := ModuleCat.ofHom (A i).mkQ
  comm' _ _ _ := rfl

/-- The short complex of a subcomplex, the complex and the quotient complex. -/
def chainSubcomplexShortComplex : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c) where
  X₁ := chainSubcomplex B A hA
  X₂ := B
  X₃ := chainQuotient B A hA
  f := chainSubcomplexι B A hA
  g := chainQuotientπ B A hA
  zero := by
    ext i x
    exact (Submodule.Quotient.mk_eq_zero _).2 x.2

/-- A subcomplex, the complex and the quotient complex form a short exact sequence. -/
theorem chainSubcomplexShortComplex_shortExact :
    (chainSubcomplexShortComplex B A hA).ShortExact := by
  refine (shortExact_iff_degreewise_shortExact _).2 fun i => ?_
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero (A i)).1 hx⟩, rfl⟩
  · exact (ModuleCat.mono_iff_injective _).2 (A i).injective_subtype
  · exact (ModuleCat.epi_iff_surjective _).2 (A i).mkQ_surjective

variable {B A hA} {B' : HomologicalComplex (ModuleCat.{v} R) c} {A' : ∀ i, Submodule R (B'.X i)}
  {hA' : ∀ i j, A' i ≤ (A' j).comap (B'.d i j).hom}

/-- A chain map that sends a subcomplex into a subcomplex induces maps of the subcomplexes and of
the quotient complexes. -/
def chainSubcomplexShortComplexMap (φ : B ⟶ B') (hφ : ∀ i, A i ≤ (A' i).comap (φ.f i).hom) :
    chainSubcomplexShortComplex B A hA ⟶ chainSubcomplexShortComplex B' A' hA' where
  τ₁ :=
    { f i := ModuleCat.ofHom ((φ.f i).hom.restrict (hφ i))
      comm' i j _ := by
        refine ModuleCat.hom_ext (LinearMap.ext fun x : A i => Subtype.ext ?_)
        exact congrArg (fun g => g.hom x.1) (φ.comm i j) }
  τ₂ := φ
  τ₃ :=
    { f i := ModuleCat.ofHom ((A i).mapQ (A' i) (φ.f i).hom (hφ i))
      comm' i j _ := by
        refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
        exact congrArg (Submodule.Quotient.mk (p := A' j))
          (congrArg (fun g => g.hom x) (φ.comm i j)) }
  comm₁₂ := rfl
  comm₂₃ := rfl

/-- The images of the first map of a short complex of complexes of modules are compatible with the
differentials. -/
theorem range_le_comap_d (S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)) (i j : ι) :
    LinearMap.range (S.f.f i).hom ≤ (LinearMap.range (S.f.f j).hom).comap (S.X₂.d i j).hom := by
  rintro _ ⟨x, rfl⟩
  exact ⟨S.X₁.d i j x, (Hom.comm_apply S.f i j x).symm⟩

/-- In a short exact sequence of complexes of modules the third complex is isomorphic to the
quotient of the second one by the image of the first one. -/
def chainQuotientIso {S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)}
    (hS : S.ShortExact) :
    chainQuotient S.X₂ (fun i => LinearMap.range (S.f.f i).hom) (range_le_comap_d S) ≅ S.X₃ :=
  have h := (shortExact_iff_degreewise_shortExact S).1 hS
  have h₁ i : LinearMap.range (S.f.f i).hom = LinearMap.ker (S.g.f i).hom :=
    (h i).exact.moduleCat_range_eq_ker
  have h₂ i : Function.Surjective (S.g.f i).hom := (h i).moduleCat_surjective_g
  Hom.isoOfComponents
    (fun i => ((Submodule.quotEquivOfEq _ _ (h₁ i)).trans
      ((S.g.f i).hom.quotKerEquivOfSurjective (h₂ i))).toModuleIso)
    (fun i j _ => ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
      Hom.comm_apply S.g i j x)))

/-- The isomorphism of `chainQuotientIso` is compatible with the projections from the second
complex. -/
theorem chainQuotientπ_comp_chainQuotientIso_hom
    {S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)} (hS : S.ShortExact) :
    chainQuotientπ S.X₂ _ (range_le_comap_d S) ≫ (chainQuotientIso hS).hom = S.g :=
  rfl

/-- The class of `b + A i` is a cycle of the quotient complex if the differential of `b` is in the
subcomplex. -/
theorem chainQuotient_d_mk_eq_zero {i j : ι} (b : B.X i) (hb : B.d i j b ∈ A j) :
    (chainQuotient B A hA).d i j ((chainQuotientπ B A hA).f i b) = 0 :=
  (Submodule.Quotient.mk_eq_zero (A j)).2 hb

/-- The differential of an element of `B` is a cycle of the subcomplex if it is in the
subcomplex. -/
theorem chainSubcomplex_d_mk_eq_zero {i j k : ι} (b : B.X i) (hb : B.d i j b ∈ A j) :
    (chainSubcomplex B A hA).d j k (⟨B.d i j b, hb⟩ : A j) = 0 :=
  Subtype.ext (B.d_comp_d_apply i j k b)

/-- The class of an element of the kernel of the differential is the class of the corresponding
cycle. -/
theorem moduleCatKerHomologyClass_apply (K : HomologicalComplex (ModuleCat.{v} R) c) {n m : ι}
    (hm : c.next n = m) (z : LinearMap.ker (K.d n m).hom) :
    K.moduleCatKerHomologyClass hm z = K.homologyπ n (K.moduleCatCyclesMk z.1 m hm z.2) := by
  rw [moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
  exact moduleCatHomologyClass_apply _ _ _ _ _

/-- The connecting homomorphism of the long exact homology sequence of a subcomplex sends the class
of `b + A i`, where the differential of `b` lies in the subcomplex, to the class of the differential
of `b`. -/
theorem chainSubcomplex_δ {i j k : ι} (hij : c.Rel i j) (hk : c.next j = k) (b : B.X i)
    (hb : B.d i j b ∈ A j) :
    (chainSubcomplexShortComplex_shortExact B A hA).δ i j hij
      ((chainQuotient B A hA).moduleCatKerHomologyClass (c.next_eq' hij)
        ⟨(chainQuotientπ B A hA).f i b, chainQuotient_d_mk_eq_zero b hb⟩) =
      (chainSubcomplex B A hA).moduleCatKerHomologyClass hk
        ⟨(⟨B.d i j b, hb⟩ : A j), chainSubcomplex_d_mk_eq_zero b hb⟩ := by
  rw [moduleCatKerHomologyClass_apply, moduleCatKerHomologyClass_apply]
  refine (chainSubcomplexShortComplex_shortExact B A hA).moduleCat_δ_homologyπ i j hij _ b ?_ _ ?_
  · exact ((chainQuotient B A hA).iCycles_moduleCatCyclesMk _ _ _ _ _).symm
  · exact congrArg Subtype.val ((chainSubcomplex B A hA).iCycles_moduleCatCyclesMk _ _ _ _ _)

end TopComb

end Subcomplex
