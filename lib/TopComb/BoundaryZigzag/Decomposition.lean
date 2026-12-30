module

public import TopComb.BoundaryZigzag.Path

/-!
# Interval decompositions on finite alternating paths

A line summand splits off by restricting each space to the kernel of its coordinate.
Insert the generator into the resulting bases and induct on the sum of the dimensions.
The resulting bars are supported on connected subpaths. This supplies the existence of
the barcode used in Section 3 of arXiv:2111.15058.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module
open TopComb.PersistenceModules

universe u

namespace TopComb.BoundaryZigzag

variable {P : Type} [PartialOrder P] {k : Type u} [Field k]
  {M : P ⥤ ModuleCat.{u} k} {D : Choice M}

namespace Compatible

variable (h : Compatible Set.univ D)

include h in
theorem map_ker {p q : P} (hpq : p ≤ q) :
    ∀ v ∈ LinearMap.ker (D p).coord,
      structureMap M hpq v ∈ LinearMap.ker (D q).coord := by
  intro v hv
  rw [LinearMap.mem_ker]
  by_cases hq : (D q).live
  · rw [(h.along (Set.mem_univ _) (Set.mem_univ _) hpq).2 hq]
    exact hv
  · rw [(D q).coord_zero hq, LinearMap.zero_apply]

/-- The complementary representation, given by kernels of the coordinates. -/
def complement : P ⥤ ModuleCat.{u} k where
  obj p := ModuleCat.of k (LinearMap.ker (D p).coord)
  map f := ModuleCat.ofHom ((structureMap M (leOfHom f)).restrict (h.map_ker (leOfHom f)))
  map_id p := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact Subtype.ext (structureMap_refl M p v.val)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact Subtype.ext (structureMap_structureMap M (leOfHom f) (leOfHom g) v.val).symm

/-- Projection away from the split bar. -/
def project (p : P) : M.obj p →ₗ[k] h.complement.obj p :=
  LinearMap.codRestrict (LinearMap.ker (D p).coord)
    (LinearMap.id - (D p).coord.smulRight (D p).vec) fun v ↦ by
      change (D p).coord (v - (D p).coord v • (D p).vec) = 0
      by_cases hp : (D p).live
      · rw [map_sub, map_smul, (D p).pair hp, smul_eq_mul, mul_one, sub_self]
      · rw [(D p).coord_zero hp, LinearMap.zero_apply]

theorem project_vec {p : P} (hp : (D p).live) : h.project p (D p).vec = 0 := by
  apply Subtype.ext
  change (D p).vec - (D p).coord (D p).vec • (D p).vec = 0
  rw [(D p).pair hp, one_smul, sub_self]

theorem project_kernel (p : P) (v : h.complement.obj p) : h.project p v.val = v := by
  apply Subtype.ext
  change v.val - (D p).coord v.val • (D p).vec = v.val
  rw [show (D p).coord v.val = 0 from v.property, zero_smul, sub_zero]

variable {A : Type} {J : A → Set P} (E : IntervalDecomposition h.complement J)

/-- Adjoin the split bar to the family indexed by `A`. -/
def bars (D : Choice M) (J : A → Set P) : Option A → Set P
  | none => support D
  | some a => J a

/-- Generators of the enlarged family, including the split line. -/
def generator (p : P) : Option A → M.obj p
  | none => (D p).vec
  | some a => (E.gen p a).val

/-- Coordinates of the enlarged family. -/
def functional (p : P) : Option A → Module.Dual k (M.obj p)
  | none => (D p).coord
  | some a => (E.coord p a).comp (h.project p)

theorem independent (p : P) :
    LinearIndependent k (fun i : {a // p ∈ bars D J a} ↦ h.generator E p i.val) := by
  apply LinearIndependent.of_pairwise_dual_eq_zero_one _ (fun i ↦ h.functional E p i.val)
  · rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ hne
    · exact (hne rfl).elim
    · exact (E.gen p b).property
    · change E.coord p a (h.project p (D p).vec) = 0
      rw [h.project_vec hb, map_zero]
    · change E.coord p a (h.project p (E.gen p b).val) = 0
      rw [h.project_kernel]
      exact E.coord_gen_of_ne p (fun e ↦ hne (Subtype.ext (congrArg some e.symm)))
  · rintro ⟨_ | a, ha⟩
    · exact (D p).pair ha
    · change E.coord p a (h.project p (E.gen p a).val) = 1
      rw [h.project_kernel]
      exact E.coord_gen_self ha

theorem spans (p : P) :
    ⊤ ≤ Submodule.span k (Set.range
      (fun i : {a // p ∈ bars D J a} ↦ h.generator E p i.val)) := by
  intro x _
  let U := Submodule.span k (Set.range
    (fun i : {a // p ∈ bars D J a} ↦ h.generator E p i.val))
  have hx : h.project p x ∈ U.comap (LinearMap.ker (D p).coord).subtype := by
    apply E.mem_of_gen_mem
    intro a ha
    exact Submodule.subset_span ⟨⟨some a, E.mem_of_coord_ne_zero ha⟩, rfl⟩
  change x - (D p).coord x • (D p).vec ∈ U at hx
  have hv : (D p).vec ∈ U := by
    by_cases hp : (D p).live
    · exact Submodule.subset_span ⟨⟨none, hp⟩, rfl⟩
    · rw [(D p).vec_zero hp]
      exact U.zero_mem
  simpa using U.add_mem hx (U.smul_mem ((D p).coord x) hv)

/-- A decomposition of the kernel extends to a decomposition of the given module. -/
def insert : IntervalDecomposition M (bars D J) where
  basis p := Basis.mk (h.independent E p) (h.spans E p)
  map_basis_of_mem {p q} hpq a hp hq := by
    rw [Basis.mk_apply, Basis.mk_apply]
    cases a with
    | none => exact (h.along (Set.mem_univ _) (Set.mem_univ _) hpq).1 hp
    | some a =>
      exact congrArg Subtype.val (E.structureMap_gen hpq (a := a) hp)
  map_basis_of_notMem {p q} hpq a hp hq := by
    rw [Basis.mk_apply]
    cases a with
    | none =>
      exact ((h.along (Set.mem_univ _) (Set.mem_univ _) hpq).1 hp).trans ((D q).vec_zero hq)
    | some a =>
      exact congrArg Subtype.val
        ((E.structureMap_gen hpq (a := a) hp).trans (E.gen_of_notMem hq))

theorem complement_finite [IsPointwiseFinite M] : IsPointwiseFinite h.complement := by
  intro p
  change Module.Finite k (LinearMap.ker (D p).coord)
  infer_instance

theorem complement_smaller [Fintype P] [IsPointwiseFinite M] {p : P} (hp : p ∈ support D) :
    ∑ q, finrank k (h.complement.obj q) < ∑ q, finrank k (M.obj q) := by
  apply Finset.sum_lt_sum
  · exact fun q _ ↦ (LinearMap.ker (D q).coord).finrank_le
  · refine ⟨p, Finset.mem_univ _, ?_⟩
    apply Submodule.finrank_lt (s := LinearMap.ker (D p).coord)
    intro he
    have h0 : (D p).vec ∈ LinearMap.ker (D p).coord := by rw [he]; exact Submodule.mem_top
    exact one_ne_zero (((D p).pair hp).symm.trans (LinearMap.mem_ker.mp h0))

end Compatible

/-- On a finite alternating path every pointwise finite-dimensional persistence
module has an interval decomposition. The supports are connected subpaths.
This gives the barcode used in Theorem 3.12 of arXiv:2111.15058. -/
theorem Path.exists_decomposition [Finite P] {a : P} (path : Path Set.univ a)
    (M : P ⥤ ModuleCat.{u} k) [IsPointwiseFinite M] :
    ∃ (A : Type) (_ : Finite A) (J : A → Set P),
      (∀ i, ∃ b, Path (J i) b) ∧ Nonempty (IntervalDecomposition M J) := by
  let _ := Fintype.ofFinite P
  generalize hn : ∑ p, finrank k (M.obj p) = n
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases he : ∃ p ∈ (Set.univ : Set P), Nontrivial (M.obj p)
    · obtain ⟨D, hd, b, hb⟩ := path.exists_summand he
      have := hd.complement_finite
      have hl := hd.complement_smaller hb.mem
      rw [hn] at hl
      obtain ⟨A, hA, J, hJ, ⟨E⟩⟩ := ih _ hl hd.complement rfl
      refine ⟨Option A, inferInstance, Compatible.bars D J, ?_, ⟨hd.insert E⟩⟩
      rintro (_ | i)
      · exact ⟨b, hb⟩
      · exact hJ i
    · have hz (p : P) : Subsingleton (M.obj p) :=
        not_nontrivial_iff_subsingleton.mp fun h ↦ he ⟨p, Set.mem_univ _, h⟩
      refine ⟨Empty, inferInstance, Empty.elim, fun i ↦ i.elim, ⟨?_⟩⟩
      exact
        { basis := fun p ↦ Basis.empty _
          map_basis_of_mem := fun _ i ↦ i.elim
          map_basis_of_notMem := fun _ i ↦ i.elim }

end TopComb.BoundaryZigzag
