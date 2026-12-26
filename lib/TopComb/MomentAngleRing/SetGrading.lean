module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# The decomposition of a module by commuting idempotents

Let `e i`, `i ∈ ι`, be finitely many commuting idempotent endomorphisms of an `R`-module `M`. For a
set `J` of indices let `M_J` be the submodule of the elements `x` with `e i x = 0` for `i ∈ J` and
`e i x = x` for `i ∉ J`. Then `M` is the direct sum of the submodules `M_J`.

## Main definitions and statements

* `TopComb.MomentAngleRing.setPart e J`: the submodule `M_J`.
* `TopComb.MomentAngleRing.isInternal_setPart`: `M = ⨁_J M_J`.
-/

@[expose] public section

namespace TopComb.MomentAngleRing

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The elements that are mapped to zero by `e i` for `i ∈ J` and fixed by `e i` for `i ∉ J`. -/
def setPart (e : ι → Module.End R M) (J : Finset ι) : Submodule R M where
  carrier := {x | (∀ i ∈ J, e i x = 0) ∧ ∀ i ∉ J, e i x = x}
  add_mem' := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ => ⟨fun i hi => by rw [map_add, h₁ i hi, h₃ i hi, add_zero],
    fun i hi => by rw [map_add, h₂ i hi, h₄ i hi]⟩
  zero_mem' := ⟨fun _ _ => map_zero _, fun _ _ => map_zero _⟩
  smul_mem' := fun c x ⟨h₁, h₂⟩ => ⟨fun i hi => by rw [map_smul, h₁ i hi, smul_zero],
    fun i hi => by rw [map_smul, h₂ i hi]⟩

variable {e : ι → Module.End R M} {J : Finset ι} {x : M}

theorem mem_setPart : x ∈ setPart e J ↔ (∀ i ∈ J, e i x = 0) ∧ ∀ i ∉ J, e i x = x := Iff.rfl

/-- A linear map that commutes with the idempotents respects the decomposition. -/
theorem map_mem_setPart {N : Type*} [AddCommGroup N] [Module R N] {e' : ι → Module.End R N}
    (f : M →ₗ[R] N) (hf : ∀ i x, f (e i x) = e' i (f x)) (hx : x ∈ setPart e J) :
    f x ∈ setPart e' J :=
  ⟨fun i hi => by rw [← hf, hx.1 i hi, map_zero], fun i hi => by rw [← hf, hx.2 i hi]⟩

section Decomposition

variable [Fintype ι] [DecidableEq ι]

/-- **The projections.** For commuting idempotents there are endomorphisms `p J` with the sum `1`
that map `M` to `setPart e J`, are the identity on this submodule and vanish on the others. -/
theorem exists_projection (hidem : ∀ i, e i * e i = e i) (hcomm : ∀ i j, Commute (e i) (e j)) :
    ∃ p : Finset ι → Module.End R M, ∑ J, p J = 1 ∧ (∀ J x, p J x ∈ setPart e J) ∧
      (∀ J, ∀ x ∈ setPart e J, p J x = x) ∧
      ∀ J J', J ≠ J' → ∀ x ∈ setPart e J', p J x = 0 := by
  let S := Algebra.adjoin R (Set.range e)
  have hS : IsMulCommutative S := Algebra.isMulCommutative_adjoin R (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact hcomm i j)
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := hS.is_comm.comm }
  let f (i : ι) : S := ⟨e i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hf (i : ι) : f i * f i = f i := Subtype.ext (hidem i)
  let q (J : Finset ι) : S := (∏ i ∈ J, (1 - f i)) * ∏ i ∈ Finset.univ \ J, f i
  have hq₁ (J : Finset ι) (i : ι) (hi : i ∈ J) : f i * q J = 0 := by
    have : q J = (1 - f i) * ((∏ i ∈ J.erase i, (1 - f i)) * ∏ i ∈ Finset.univ \ J, f i) := by
      rw [← mul_assoc, Finset.mul_prod_erase J (fun i => 1 - f i) hi]
    rw [this, ← mul_assoc, mul_sub, mul_one, hf, sub_self, zero_mul]
  have hq₂ (J : Finset ι) (i : ι) (hi : i ∉ J) : f i * q J = q J := by
    have hi' : i ∈ Finset.univ \ J := by simpa using hi
    have : q J = f i * ((∏ i ∈ J, (1 - f i)) * ∏ i ∈ (Finset.univ \ J).erase i, f i) := by
      rw [mul_left_comm, Finset.mul_prod_erase _ f hi']
    rw [this, ← mul_assoc, hf]
  have hsum : ∑ J, q J = 1 := by
    have h := Finset.prod_add (fun i => 1 - f i) f Finset.univ
    rw [Finset.powerset_univ] at h
    rw [← h]
    exact Finset.prod_eq_one fun i _ => sub_add_cancel 1 (f i)
  have hmul (s t : S) (x : M) : (s * t).1 x = s.1 (t.1 x) := rfl
  refine ⟨fun J => (q J).1, ?_, fun J x => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun J x hx => ?_,
    fun J J' hJ x hx => ?_⟩
  · exact (map_sum S.val q Finset.univ).symm.trans (congrArg S.val hsum)
  · exact (hmul (f i) (q J) x).symm.trans (by rw [hq₁ J i hi]; rfl)
  · exact (hmul (f i) (q J) x).symm.trans (by rw [hq₂ J i hi])
  · have h₁ (T : Finset ι) (hT : ∀ i ∈ T, i ∉ J) : (∏ i ∈ T, f i).1 x = x := by
      induction T using Finset.induction_on with
      | empty => rfl
      | insert i T hi ih =>
        rw [Finset.prod_insert hi, hmul, ih fun j hj => hT j (Finset.mem_insert_of_mem hj)]
        exact hx.2 i (hT i (Finset.mem_insert_self i T))
    have h₂ (T : Finset ι) (hT : T ⊆ J) : (∏ i ∈ T, (1 - f i)).1 x = x := by
      induction T using Finset.induction_on with
      | empty => rfl
      | insert i T hi ih =>
        rw [Finset.prod_insert hi, hmul, ih fun j hj => hT (Finset.mem_insert_of_mem hj)]
        exact (congrArg (x - ·) (hx.1 i (hT (Finset.mem_insert_self i T)))).trans (sub_zero x)
    rw [hmul, h₁ _ fun i hi => (Finset.mem_sdiff.mp hi).2, h₂ _ subset_rfl]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ J ↔ i ∈ J') := by
      by_contra! h
      exact hJ (Finset.ext h)
    have hc (s t : S) (x : M) : s.1 (t.1 x) = t.1 (s.1 x) := by rw [← hmul, mul_comm, hmul]
    have hx' (s : S) (h : s.1 x = 0) (hs : s * q J = q J) : (q J).1 x = 0 := by
      rw [← hs, hmul, hc, h, map_zero]
    by_cases h : i ∈ J
    · refine hx' (1 - f i) ?_ (by rw [sub_mul, one_mul, hq₁ J i h, sub_zero])
      exact (congrArg (x - ·) (hx.2 i fun h' => hi (iff_of_true h h'))).trans (sub_self x)
    · refine hx' (f i) (hx.1 i ?_) (hq₂ J i h)
      by_contra h'
      exact hi (iff_of_false h h')

/-- **The decomposition of a module by commuting idempotents** `e i`: it is the direct sum of the
submodules `setPart e J` for all sets `J` of indices. -/
theorem isInternal_setPart (hidem : ∀ i, e i * e i = e i)
    (hcomm : ∀ i j, Commute (e i) (e j)) : DirectSum.IsInternal (setPart e) := by
  obtain ⟨p, h₁, h₂, h₃, h₄⟩ := exists_projection hidem hcomm
  refine ⟨(injective_iff_map_eq_zero _).mpr fun a ha => ?_, fun x => ?_⟩
  · refine DFinsupp.ext fun J => Subtype.ext ?_
    have h : p J (DirectSum.coeAddMonoidHom (setPart e) a) = a J := by
      have h' : DirectSum.coeAddMonoidHom (setPart e) a = ∑ J', (a J' : M) := by
        conv_lhs => rw [← DirectSum.sum_univ_of a]
        rw [map_sum]
        exact Finset.sum_congr rfl fun J' _ => DirectSum.coeAddMonoidHom_of _ _ _
      rw [h', map_sum, Finset.sum_eq_single J (fun J' _ h => h₄ J J' h.symm _ (a J').2)
          fun h => absurd (Finset.mem_univ J) h, h₃ J _ (a J).2]
    rw [← h, ha, map_zero]
    rfl
  · refine ⟨∑ J, DirectSum.of (fun J => setPart e J) J ⟨p J x, h₂ J x⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact (LinearMap.sum_apply Finset.univ p x).symm.trans (by rw [h₁]; rfl)

end Decomposition

end TopComb.MomentAngleRing
