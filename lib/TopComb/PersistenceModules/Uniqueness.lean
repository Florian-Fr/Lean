module

public import TopComb.PersistenceModules.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Uniqueness of interval decompositions

Let `V` be a persistence module over a field, indexed by a linear order `P`, let `S` be an interval
of `P` and `t ∈ S`. The images of the maps into `V_t` and the kernels of the maps out of `V_t`
define four subspaces of `V_t` (W. Crawley-Boevey, *Decomposition of pointwise finite-dimensional
persistence modules*, arXiv:1210.0819):

* `imPlus V S t`: the vectors that come from all indices `s ∈ S` with `s ≤ t`;
* `imMinus V S t`: the span of the vectors that come from some index `s ≤ t` before `S`;
* `kerPlus V S t`: the vectors that die at all indices `r ≥ t` after `S`;
* `kerMinus V S t`: the span of the vectors that die at some index `r ∈ S` with `t ≤ r`.

The subspace `barPlus V S t = imPlus ⊓ kerPlus` contains
`barMinus V S t = imMinus ⊓ kerPlus ⊔ imPlus ⊓ kerMinus`, and the quotient counts the bars equal to
`S`: for every interval decomposition of `V` its dimension is the number of bars `a` with `I a = S`
(`IntervalDecomposition.barQuotientEquiv`). The quotient does not depend on the decomposition, so
two interval decompositions of the same module, or of isomorphic modules, have the same nonempty
bars with the same multiplicities (`IntervalDecomposition.exists_equiv`). There is no finiteness
assumption on the module, on the index set or on the number of bars.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set
open scoped Classical

universe u v w

namespace TopComb.PersistenceModules

variable {k : Type u} [Field k] {P : Type*} [LinearOrder P] (V : P ⥤ ModuleCat.{v} k) (S : Set P)
  (t : P)

/-- The vectors of `V_t` that come from all indices `s ∈ S` with `s ≤ t`. -/
def imPlus : Submodule k (V.obj t) :=
  ⨅ (s : P) (h : s ≤ t) (_ : s ∈ S), LinearMap.range (structureMap V h)

/-- The span of the vectors of `V_t` that come from some index `s ≤ t` outside of `S`. -/
def imMinus : Submodule k (V.obj t) :=
  ⨆ (s : P) (h : s ≤ t) (_ : s ∉ S), LinearMap.range (structureMap V h)

/-- The vectors of `V_t` that die at all indices `r ≥ t` outside of `S`. -/
def kerPlus : Submodule k (V.obj t) :=
  ⨅ (r : P) (h : t ≤ r) (_ : r ∉ S), LinearMap.ker (structureMap V h)

/-- The span of the vectors of `V_t` that die at some index `r ∈ S` with `t ≤ r`. -/
def kerMinus : Submodule k (V.obj t) :=
  ⨆ (r : P) (h : t ≤ r) (_ : r ∈ S), LinearMap.ker (structureMap V h)

/-- The subspace of `V_t` spanned by the bars that contain `S ∩ (-∞, t]` and end in `S`. -/
def barPlus : Submodule k (V.obj t) := imPlus V S t ⊓ kerPlus V S t

/-- The part of `barPlus V S t` that belongs to bars different from `S`. -/
def barMinus : Submodule k (V.obj t) :=
  imMinus V S t ⊓ kerPlus V S t ⊔ imPlus V S t ⊓ kerMinus V S t

/-- The quotient of `barPlus V S t` by `barMinus V S t`. Its dimension is the multiplicity of the
bar `S`. -/
abbrev BarQuotient : Type _ := barPlus V S t ⧸ (barMinus V S t).comap (barPlus V S t).subtype

variable {V S t}

theorem mem_imPlus {x : V.obj t} :
    x ∈ imPlus V S t ↔ ∀ s (h : s ≤ t), s ∈ S → x ∈ LinearMap.range (structureMap V h) := by
  simp only [imPlus, Submodule.mem_iInf]

theorem mem_kerPlus {x : V.obj t} :
    x ∈ kerPlus V S t ↔ ∀ r (h : t ≤ r), r ∉ S → structureMap V h x = 0 := by
  simp only [kerPlus, Submodule.mem_iInf, LinearMap.mem_ker]

theorem range_le_imMinus {s : P} (h : s ≤ t) (hs : s ∉ S) :
    LinearMap.range (structureMap V h) ≤ imMinus V S t :=
  le_iSup_of_le s (le_iSup_of_le h (le_iSup_of_le hs le_rfl))

theorem ker_le_kerMinus {r : P} (h : t ≤ r) (hr : r ∈ S) :
    LinearMap.ker (structureMap V h) ≤ kerMinus V S t :=
  le_iSup_of_le r (le_iSup_of_le h (le_iSup_of_le hr le_rfl))

namespace IntervalDecomposition

variable {A : Type*} {I : A → Set P} (D : IntervalDecomposition V I)

theorem mem_imPlus_iff {x : V.obj t} :
    x ∈ imPlus V S t ↔ ∀ a, D.coord t a x ≠ 0 → ∀ s ≤ t, s ∈ S → s ∈ I a := by
  simp only [mem_imPlus, D.mem_range_structureMap_iff]
  exact ⟨fun h a ha s hs hS ↦ h s hs hS a ha, fun h s hs hS a ha ↦ h a ha s hs hS⟩

theorem mem_kerPlus_iff {x : V.obj t} :
    x ∈ kerPlus V S t ↔ ∀ a, D.coord t a x ≠ 0 → ∀ r ≥ t, r ∉ S → r ∉ I a := by
  simp only [mem_kerPlus, ← LinearMap.mem_ker, D.mem_ker_structureMap_iff]
  exact ⟨fun h a ha r hr hS ↦ h r hr hS a ha, fun h r hr hS a ha ↦ h a ha r hr hS⟩

/-- The subspace of the vectors supported on the bars with a property. -/
def supportedOn (t : P) (p : A → Prop) : Submodule k (V.obj t) :=
  ⨅ (a : A) (_ : ¬ p a), LinearMap.ker (D.coord t a)

theorem mem_supportedOn {p : A → Prop} {x : V.obj t} :
    x ∈ D.supportedOn t p ↔ ∀ a, D.coord t a x ≠ 0 → p a := by
  simp only [supportedOn, Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall_congr' fun a ↦ not_imp_comm

theorem mem_imMinus_iff {x : V.obj t} :
    x ∈ imMinus V S t ↔ ∀ a, D.coord t a x ≠ 0 → ∃ s ≤ t, s ∉ S ∧ s ∈ I a := by
  constructor
  · rw [← D.mem_supportedOn]
    refine fun hx ↦ (iSup_le fun s ↦ iSup_le fun h ↦ iSup_le fun hs ↦ ?_ :
      imMinus V S t ≤ _) hx
    exact fun y hy ↦ D.mem_supportedOn.2 fun a ha ↦
      ⟨s, h, hs, (D.mem_range_structureMap_iff h).1 hy a ha⟩
  · refine fun hx ↦ D.mem_of_gen_mem fun a ha ↦ ?_
    obtain ⟨s, h, hs, hsa⟩ := hx a ha
    exact range_le_imMinus h hs ⟨_, D.structureMap_gen h hsa⟩

theorem mem_kerMinus_iff {x : V.obj t} :
    x ∈ kerMinus V S t ↔ ∀ a, D.coord t a x ≠ 0 → ∃ r ≥ t, r ∈ S ∧ r ∉ I a := by
  constructor
  · rw [← D.mem_supportedOn]
    refine fun hx ↦ (iSup_le fun r ↦ iSup_le fun h ↦ iSup_le fun hr ↦ ?_ :
      kerMinus V S t ≤ _) hx
    exact fun y hy ↦ D.mem_supportedOn.2 fun a ha ↦
      ⟨r, h, hr, (D.mem_ker_structureMap_iff h).1 hy a ha⟩
  · refine fun hx ↦ D.mem_of_gen_mem fun a ha ↦ ?_
    obtain ⟨r, h, hr, hra⟩ := hx a ha
    refine ker_le_kerMinus h hr ?_
    rw [LinearMap.mem_ker, D.structureMap_gen h (D.mem_of_coord_ne_zero ha), D.gen_of_notMem hra]

/-- A vector of `barPlus` lies in `barMinus` if and only if its coordinates at the bars equal to `S`
vanish. -/
theorem mem_barMinus_iff (ht : t ∈ S) {x : V.obj t} (hx : x ∈ barPlus V S t) :
    x ∈ barMinus V S t ↔ ∀ a, I a = S → D.coord t a x = 0 := by
  have h1 := D.mem_imPlus_iff.1 hx.1
  have h2 := D.mem_kerPlus_iff.1 hx.2
  constructor
  · rintro hx' a rfl
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
    have hy0 : D.coord t a y = 0 := by
      by_contra h
      obtain ⟨s, -, hs, hs'⟩ := D.mem_imMinus_iff.1 hy.1 a h
      exact hs hs'
    have hz0 : D.coord t a z = 0 := by
      by_contra h
      obtain ⟨s, -, hs, hs'⟩ := D.mem_kerMinus_iff.1 hz.2 a h
      exact hs' hs
    rw [map_add, hy0, hz0, add_zero]
  · refine fun h ↦ D.mem_of_gen_mem fun a ha ↦ ?_
    have hgen {b : A} (hb : D.coord t b (D.gen t a) ≠ 0) : b = a := by
      by_contra hba
      exact hb (D.coord_gen_of_ne t (Ne.symm hba))
    have hp : D.gen t a ∈ barPlus V S t :=
      ⟨D.mem_imPlus_iff.2 fun b hb ↦ hgen hb ▸ h1 a ha,
        D.mem_kerPlus_iff.2 fun b hb ↦ hgen hb ▸ h2 a ha⟩
    by_cases hl : ∃ s ≤ t, s ∉ S ∧ s ∈ I a
    · exact Submodule.mem_sup_left ⟨D.mem_imMinus_iff.2 fun b hb ↦ hgen hb ▸ hl, hp.2⟩
    by_cases hr : ∃ r ≥ t, r ∈ S ∧ r ∉ I a
    · exact Submodule.mem_sup_right ⟨hp.1, D.mem_kerMinus_iff.2 fun b hb ↦ hgen hb ▸ hr⟩
    refine absurd (h a ?_) ha
    push Not at hl hr
    ext s
    rcases le_total s t with hs | hs
    · exact ⟨fun hsa ↦ by_contra fun hsS ↦ hl s hs hsS hsa, fun hsS ↦ h1 a ha s hs hsS⟩
    · exact ⟨fun hsa ↦ by_contra fun hsS ↦ h2 a ha s hs hsS hsa, fun hsS ↦ hr s hs hsS⟩

/-- The coordinates of a vector at the bars equal to `S`. -/
def coordsAt (ht : t ∈ S) : V.obj t →ₗ[k] ({a // I a = S} →₀ k) :=
  Finsupp.lcomapDomain (fun a : {a // I a = S} ↦ (⟨a.1, a.2.symm ▸ ht⟩ : {a // t ∈ I a}))
    (fun a b hab ↦ Subtype.ext (by simpa using hab)) ∘ₗ (D.basis t).repr.toLinearMap

theorem coordsAt_apply (ht : t ∈ S) (x : V.obj t) (a : {a // I a = S}) :
    D.coordsAt ht x a = D.coord t a.1 x := by
  rw [D.coord_of_mem (a.2.symm ▸ ht)]
  rfl

theorem gen_mem_barPlus {a : A} (h : I a = S) : D.gen t a ∈ barPlus V S t := by
  have hgen {b : A} (hb : D.coord t b (D.gen t a) ≠ 0) : I b = S := by
    by_contra hba
    exact hb (D.coord_gen_of_ne t fun h' ↦ hba (h' ▸ h))
  exact ⟨D.mem_imPlus_iff.2 fun b hb s _ hs ↦ (hgen hb).symm ▸ hs,
    D.mem_kerPlus_iff.2 fun b hb s _ hs ↦ (hgen hb).symm ▸ hs⟩

theorem coordsAt_surjective (ht : t ∈ S) :
    Function.Surjective (D.coordsAt ht ∘ₗ (barPlus V S t).subtype) := by
  let L : ({a // I a = S} →₀ k) →ₗ[k] barPlus V S t :=
    Finsupp.linearCombination k fun a : {a // I a = S} ↦ ⟨D.gen t a.1, D.gen_mem_barPlus a.2⟩
  have h : (D.coordsAt ht ∘ₗ (barPlus V S t).subtype) ∘ₗ L = LinearMap.id := by
    refine Finsupp.basisSingleOne.ext fun a ↦ Finsupp.ext fun b ↦ ?_
    have h1 : L (Finsupp.single a 1) = ⟨D.gen t a.1, D.gen_mem_barPlus a.2⟩ := by simp [L]
    rw [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, h1, LinearMap.comp_apply,
      coordsAt_apply, Submodule.subtype_apply, coord_gen, LinearMap.id_apply, Finsupp.single_apply]
    simp [a.2.symm ▸ ht, Subtype.ext_iff]
  exact fun c ↦ ⟨L c, LinearMap.congr_fun h c⟩

/-- **The bars equal to `S`**: the quotient `barPlus V S t ⧸ barMinus V S t` has a basis indexed by
the bars equal to `S`, for every interval decomposition of `V` and every `t ∈ S`. -/
def barQuotientEquiv (ht : t ∈ S) : BarQuotient V S t ≃ₗ[k] ({a // I a = S} →₀ k) :=
  (Submodule.quotEquivOfEq _ _ (by
    ext x
    rw [Submodule.mem_comap, Submodule.subtype_apply, D.mem_barMinus_iff ht x.2, LinearMap.mem_ker,
      LinearMap.comp_apply, Finsupp.ext_iff]
    simp only [coordsAt_apply, Subtype.forall]
    rfl)).trans
    ((D.coordsAt ht ∘ₗ (barPlus V S t).subtype).quotKerEquivOfSurjective
      (D.coordsAt_surjective ht))

include D in
/-- The number of the bars equal to `S` in an interval decomposition is the dimension of
`BarQuotient V S t`. -/
theorem finrank_barQuotient (ht : t ∈ S) :
    finrank k (BarQuotient V S t) = {a | I a = S}.ncard := by
  rw [(D.barQuotientEquiv ht).finrank_eq,
    finrank_eq_nat_card_basis (Finsupp.basisSingleOne (R := k) (ι := {a // I a = S})),
    ← Nat.card_coe_set_eq]
  rfl

/-- **Uniqueness of the barcode**: two interval decompositions of the same persistence module over a
linear order, with barcodes `I` and `J`, have the same nonempty bars with the same multiplicities.
This is the theorem of Krull, Remak, Schmidt and Azumaya for interval modules. -/
theorem exists_equiv {B : Type*} {J : B → Set P} (D : IntervalDecomposition V I)
    (E : IntervalDecomposition V J) :
    ∃ e : {a // (I a).Nonempty} ≃ {b // (J b).Nonempty}, ∀ a, J (e a) = I a := by
  have h (S : {S : Set P // S.Nonempty}) : Nonempty ({a // I a = S} ≃ {b // J b = S}) := by
    obtain ⟨t, ht⟩ := S.2
    exact ⟨(((Finsupp.basisSingleOne (R := k)).map (D.barQuotientEquiv ht).symm).indexEquiv
      ((Finsupp.basisSingleOne (R := k)).map (E.barQuotientEquiv ht).symm))⟩
  let e (S : {S : Set P // S.Nonempty}) := (h S).some
  exact ⟨{
    toFun a := ⟨(e ⟨I a, a.2⟩ ⟨a, rfl⟩).1, (e ⟨I a, a.2⟩ ⟨a, rfl⟩).2.symm ▸ a.2⟩
    invFun b := ⟨((e ⟨J b, b.2⟩).symm ⟨b, rfl⟩).1, ((e ⟨J b, b.2⟩).symm ⟨b, rfl⟩).2.symm ▸ b.2⟩
    left_inv a := by
      have h1 {S T : {S : Set P // S.Nonempty}} (hST : S = T) (x : {b // J b = S})
          (y : {b // J b = T}) (hxy : x.1 = y.1) : ((e S).symm x).1 = ((e T).symm y).1 := by
        subst hST; rw [Subtype.ext hxy]
      refine Subtype.ext ((h1 (S := ⟨J (e ⟨I a, a.2⟩ ⟨a, rfl⟩).1, _⟩)
        (Subtype.ext (e ⟨I a, a.2⟩ ⟨a, rfl⟩).2) ⟨_, rfl⟩
        (e ⟨I a, a.2⟩ ⟨a, rfl⟩) rfl).trans ?_)
      rw [Equiv.symm_apply_apply]
    right_inv b := by
      have h1 {S T : {S : Set P // S.Nonempty}} (hST : S = T) (x : {a // I a = S})
          (y : {a // I a = T}) (hxy : x.1 = y.1) : (e S x).1 = (e T y).1 := by
        subst hST; rw [Subtype.ext hxy]
      refine Subtype.ext ((h1 (S := ⟨I ((e ⟨J b, b.2⟩).symm ⟨b, rfl⟩).1, _⟩)
        (Subtype.ext ((e ⟨J b, b.2⟩).symm ⟨b, rfl⟩).2) ⟨_, rfl⟩
        ((e ⟨J b, b.2⟩).symm ⟨b, rfl⟩) rfl).trans ?_)
      rw [Equiv.apply_symm_apply] }, fun a ↦ (e ⟨I a, a.2⟩ ⟨a, rfl⟩).2⟩

/-- Isomorphic persistence modules have the same nonempty bars with the same multiplicities. -/
theorem exists_equiv_of_iso {W : P ⥤ ModuleCat.{v} k} {B : Type*} {J : B → Set P}
    (D : IntervalDecomposition V I) (E : IntervalDecomposition W J) (e : V ≅ W) :
    ∃ e : {a // (I a).Nonempty} ≃ {b // (J b).Nonempty}, ∀ a, J (e a) = I a :=
  (D.ofIso e).exists_equiv E

end IntervalDecomposition

end TopComb.PersistenceModules
