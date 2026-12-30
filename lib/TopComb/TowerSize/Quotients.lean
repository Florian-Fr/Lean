module

public import TopComb.TowerSize.Columns
public import TopComb.TowerBases.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting independent relations at a grade

When a map from a projective has kernel in the radical, its fresh
columns measure its image modulo contributions from smaller grades.
For the second differential those columns inject into a sum of first
images at immediate predecessors.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerSize

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

open TopComb.TowerBases

section Linear

variable {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

theorem range_quotient [Module.Finite k U] (f : U →ₗ[k] V) (D : Submodule k U)
    (h : LinearMap.ker f ≤ D) :
    finrank k (U ⧸ D) = finrank k (LinearMap.range ((D.map f).mkQ ∘ₗ f)) := by
  have he : LinearMap.ker ((D.map f).mkQ ∘ₗ f) = D := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y,hy,he⟩
      have hxy : x - y ∈ D := h (by rw [LinearMap.mem_ker, map_sub, he, sub_self])
      exact (sub_add_cancel x y) ▸ D.add_mem hxy hy
    · exact fun hx => ⟨x,hx,rfl⟩
  have h₁ := LinearMap.finrank_range_add_finrank_ker ((D.map f).mkQ ∘ₗ f)
  rw [he] at h₁
  exact Nat.add_right_cancel (D.finrank_quotient_add_finrank.trans h₁.symm)

theorem range_compare [Module.Finite k U] [Module.Finite k V]
    (f : U →ₗ[k] V) (g : U →ₗ[k] W) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    finrank k (LinearMap.range g) ≤ finrank k V := by
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono h
  have h₄ := (LinearMap.range f).finrank_le
  omega

theorem sum_rank [Module.Finite k U] {ι : Type*} [Fintype ι] (D : ι → Submodule k U) :
    finrank k ↥(⨆ i, D i) ≤ ∑ i, finrank k (D i) := by
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h]
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (D i) (s.sup D)
    exact (Nat.le.intro hh).trans (Nat.add_le_add_left ih _)

end Linear

theorem radical_predecessors [Finite P] (X : Diagram P k) (s : P) :
    rad X s = ⨆ t : {t // t ⋖ s}, LinearMap.range (structureMap X t.property.le) := by
  refine le_antisymm (rad_le.mpr ?_) (iSup_le ?_)
  · intro u hu x
    obtain ⟨t,hut,ht⟩ := exists_le_covBy_of_lt hu
    apply (le_iSup (fun t : {t // t ⋖ s} =>
      LinearMap.range (structureMap X t.property.le)) ⟨t,ht⟩)
    exact ⟨structureMap X hut x, structureMap_structureMap _ _ _ _⟩
  · rintro ⟨t,ht⟩ _ ⟨x,rfl⟩
    exact from_below ht.lt x

/-- Every minimal first differential contributes at most one column per
generator at each grade. -/
theorem first_bound (R : Resolution X) (h : Minimal R) (s : P) :
    finrank k (R.R.obj s ⧸ rad R.R s) ≤ Nat.card R.graded.Labels := by
  have := R.rel.pointwise s
  have := R.graded.pointwise s
  rw [range_quotient _ _ (h.2.1 s)]
  exact (range_compare (R.p.app s).hom _ (by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero])).trans
    (available R.graded s)

/-- Theorem 25, the second differential. Only the independent first
relations on each incoming Hasse edge can contribute to a fresh column. -/
theorem second_bound [Finite P] (R : Resolution X) (h : Minimal R) (s : P) :
    finrank k (R.RR.obj s ⧸ rad R.RR s) ≤ incoming s * Nat.card R.graded.Labels := by
  have := R.rel.pointwise s
  have := R.syz.pointwise s
  let Q := ((rad R.RR s).map (R.q.app s).hom).mkQ
  let I := {t // t ⋖ s}
  let _ := Fintype.ofFinite I
  let D (t : I) := LinearMap.range (Q ∘ₗ structureMap R.R t.property.le)
  have hi (t : I) : finrank k (D t) ≤ Nat.card R.graded.Labels := by
    have := R.rel.pointwise t.val
    have := R.graded.pointwise t.val
    apply le_trans _ (available R.graded t.val)
    apply range_compare (R.p.app t.val).hom
    intro x hx
    obtain ⟨y,rfl⟩ := R.second.preimage (LinearMap.mem_ker.mp hx)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← app_structureMap, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨_, from_below t.property.lt y, rfl⟩
  rw [range_quotient _ _ (h.2.2 s), LinearMap.range_comp, R.second s]
  refine le_trans (Submodule.finrank_mono (Submodule.map_mono (h.2.1 s))) ?_
  change finrank k ↥((rad R.R s).map Q) ≤ _
  rw [radical_predecessors R.R s, Submodule.map_iSup]
  have he : (⨆ t : I, Submodule.map Q (LinearMap.range
      (structureMap R.R t.property.le))) = ⨆ t, D t :=
    iSup_congr fun t => (LinearMap.range_comp _ _).symm
  rw [he]
  refine (sum_rank D).trans ((Finset.sum_le_sum fun i _ => hi i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact le_rfl

end TopComb.TowerSize
