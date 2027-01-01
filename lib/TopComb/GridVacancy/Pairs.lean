module

public import TopComb.GridVacancy.Motion

/-!
# Two distinct points and disjoint supports

The deformation commutes with the transposition of the two labels.
It fixes every pair already having disjoint supports.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

variable {V : Type} {K : AbstractSimplicialComplex V} {α : Type} {n m : ℕ}

open unitInterval

/-- Two distinct labeled points in the realization. -/
abbrev Two (K : AbstractSimplicialComplex V) :=
  {f : Fin 2 → K.Realization // Function.Injective f}

/-- The other label. -/
def swap (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem swap_ne (i : Fin 2) : i ≠ swap i := by revert i; decide

theorem swap_eq {i j : Fin 2} (h : i ≠ j) : swap i = j := by
  unfold swap
  split <;> omega

theorem swap_perm (perm : Equiv.Perm (Fin 2)) (i : Fin 2) :
    swap (perm i) = perm (swap i) := swap_eq (perm.injective.ne (swap_ne i))

theorem distinct (x : Layout K (Fin 2)) : Function.Injective x.val := by
  intro i j hij
  obtain ⟨v,hv⟩ := active (x.val i)
  exact unique x (i:=i) (j:=j) hv (by rw [← hij]; exact hv)

/-- The inclusion of the deleted product. -/
def includePair (K : AbstractSimplicialComplex V) : C(Layout K (Fin 2),Two K) :=
  ⟨fun x => ⟨x.val,distinct x⟩,continuous_subtype_val.subtype_mk distinct⟩

variable [Fintype V]

/-- Interpolate one particle against the other. -/
def step (x : Two K) (t : I) (i : Fin 2) : K.Realization :=
  (realize_blend t (x.property.ne (swap_ne i))).choose

theorem step_apply (x : Two K) (t : I) (i : Fin 2) (v : V) :
    (step x t i).val v = blend t (x.val i) (x.val (swap i)) v :=
  (realize_blend t (x.property.ne (swap_ne i))).choose_spec v

theorem step_inj (x : Two K) (t : I) : Function.Injective (step x t) := by
  intro i j he
  by_contra hij
  obtain ⟨v,hv⟩ := larger (x.property.ne hij)
  have hf := congrArg (fun z : K.Realization => z.val v) he
  rw [step_apply,step_apply,swap_eq hij,swap_eq (Ne.symm hij)] at hf
  exact (ordered t hv).ne hf.symm

theorem step_continuous (i : Fin 2) :
    Continuous fun u : I × Two K => step u.2 u.1 i := by
  apply (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro v
  have hc (j : Fin 2) : Continuous fun u : I × Two K => u.2.val j :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  exact (blend_continuous (hc i) (hc (swap i)) continuous_fst
    (fun u => u.2.property.ne (swap_ne i)) v).congr (fun u => (step_apply _ _ _ _).symm)

theorem fixed (x : Layout K (Fin 2)) (t : I) (i : Fin 2) :
    step (includePair K x) t i = x.val i := by
  refine Subtype.ext (Finsupp.ext fun v => ?_)
  rw [step_apply]
  change blend t (x.val i) (x.val (swap i)) v = _
  rw [blend,retained (x.property _ _ (swap_ne i))]
  ring

end TopComb.GridVacancy
