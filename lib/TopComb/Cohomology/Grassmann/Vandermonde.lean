module

public import TopComb.Cohomology.Flags.OrthogonalCuts
public import TopComb.Cohomology.Projective.ProductClasses
public import Mathlib.Algebra.Ring.Subring.Basic
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Singular

public section

/-!
# Restriction to mutually orthogonal lines

Restriction to the space of mutually orthogonal lines. A class in the
kernel of restriction is annihilated by the Vandermonde product of the
projective coordinate classes. The proof imposes one orthogonality at a time.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannVandermonde.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineConfigurations

open CategoryTheory MonoidalCategory ContinuousMap Postnikov IntegralCup
open scoped DirectSum IsMulCommutative
attribute [local instance 1500] ModuleCat.instLinear

variable {X : Type} [TopologicalSpace X] {M : Coeff}

/-- The homogeneous integral cup operators whose defining class vanishes
after the given change of coefficients. -/
def VanishesAfter (g : integers ⟶ M) (T : operators X) : Prop :=
  ∃ d, ∃ a : IH X d, act a = T ∧ changeCoeff g d a = 0

theorem vanishesAfter_act (g : integers ⟶ M) {d : ℕ} (a : IH X d) :
    VanishesAfter g (act a) ↔ changeCoeff g d a = 0 := by
  refine ⟨?_, fun h => ⟨d,a,rfl,h⟩⟩
  rintro ⟨k,b,h,hb⟩
  by_cases e : k=d
  · subst k
    rwa [←act_injective _ h]
  let u := (_root_.TopCat.of X).singularCohomologyZeroOne (k := ℤ)
  have he := DFunLike.congr_fun h (DirectSum.of (IH X) 0 u)
  have hu {p : ℕ} (y : IH X p) : prod (Nat.add_zero p) y u = y :=
    (_root_.TopCat.of X).singularCup_singularCohomologyZeroOne_right _ y
  rw [act_of (Nat.add_zero k),act_of (Nat.add_zero d),hu,hu] at he
  have hd := DFunLike.congr_fun he d
  rw [DirectSum.of_eq_of_ne k d b (Ne.symm e),DirectSum.of_eq_same] at hd
  have ha : a = 0 := hd.symm
  rw [ha,map_zero]

/-- A commutative ring containing the cup operators of a family of
degree-two classes. Its inclusion into all additive endomorphisms is faithful. -/
abbrev axisRing {m : ℕ} (a : Fin m → IH X 2) := Subring.closure (Set.range (act ∘ a))

instance {m : ℕ} (a : Fin m → IH X 2) : IsMulCommutative (axisRing a) :=
  Subring.isMulCommutative_closure (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _; exact commute_two _ _)

def axis {m : ℕ} (a : Fin m → IH X 2) (i : Fin m) : axisRing a :=
  ⟨_,Subring.subset_closure (Set.mem_range_self i)⟩

private def edge {m : ℕ} (k t : ℕ) (u v : Fin m) : Prop :=
  u < v ∧ (u.val < k ∨ u.val = k ∧ v.val < t)

variable {N m : ℕ}
private abbrev P (N m : ℕ) := Fin m → ComplexLines N

private noncomputable def edges (m k t : ℕ) : Finset (Fin m × Fin m) := by
  classical exact Finset.univ.filter fun e => edge k t e.1 e.2

private theorem edges_step {k t : ℕ} (hkt : k<t) (ht : t<m) :
    edges m k (t+1) = insert (⟨k,by omega⟩,⟨t,ht⟩) (edges m k t) := by
  classical
  ext ⟨u,v⟩
  simp only [edges,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,
    Prod.mk.injEq,Fin.ext_iff,edge,Fin.lt_def]
  omega

abbrev productAxis (x : IH (ComplexLines N) 2) (i : Fin m) : IH (Fin m → ComplexLines N) 2 :=
  pull (coord i) integers 2 x

private def delta (a : Fin m → IH X 2) (s : Finset (Fin m × Fin m)) : axisRing a :=
  ∏ e ∈ s, (axis a e.2 - axis a e.1)

private def stage (x : IH (ComplexLines N) 2) (g : integers ⟶ M) (k t : ℕ) : Prop :=
  ∀ {d} (z : IH (P N m) d),
    pull (forget N m (edge k t)) M d (changeCoeff g d z) = 0 →
    VanishesAfter g ((delta (productAxis x) (edges m k t) : operators (P N m)) * act z)

private theorem start (x : IH (ComplexLines N) 2) (g : integers ⟶ M) : stage (m := m) x g 0 1 := by
  intro d z hz
  let f : C(P N m, Config N m (edge 0 1)) :=
    ⟨fun v => ⟨v,fun i j h => False.elim (by unfold edge at h; change i.val < j.val ∧ _ at h; omega)⟩,
     continuous_id.subtype_mk _⟩
  have hempty : edges m 0 1 = ∅ := by
    ext ⟨u,v⟩
    simp only [edges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false,
      edge,Fin.lt_def]
    omega
  simp only [hempty,delta,Finset.prod_empty,OneMemClass.coe_one,one_mul,vanishesAfter_act]
  have h := congrArg (pull f M d) hz
  rw [←pull_comp,map_zero] at h
  change _root_.TopCat.singularCohomologyMap (𝟙 (_root_.TopCat.of (P N m))) d _ = 0 at h
  rwa [_root_.TopCat.singularCohomologyMap_id] at h

private theorem next [Nonempty (ComplexLines N)] {k t : ℕ} (hkt : k<t) (ht : t<m)
    (x : IH (ComplexLines N) 2) (g : integers ⟶ M) (hs : stage (m := m) x g k t) :
    stage (m := m) x g k (t+1) := by
  classical
  let i : Fin m := ⟨k,by omega⟩
  let j : Fin m := ⟨t,ht⟩
  have hij : i ≠ j := fun he => by have := congrArg Fin.val he; change k=t at this; omega
  intro d z hz
  let a := productAxis (m := m) x
  let y := prod rfl (a j - a i) z
  have hcut := cut_difference (R := edge k t) (S := edge k (t+1)) i j x (changeCoeff g d z) hij
    (fun v hv => by change t<v.val ∧ (t<k ∨ t=k ∧ v.val<t) at hv; omega)
    (fun u hu => by change u.val<t ∧ (u.val<k ∨ u.val=k ∧ t<t) at hu
                    change u.val<k ∧ (u.val<k ∨ u.val=k ∧ k<t); omega)
    (fun u v he => by
      change u.val<v.val ∧ (u.val<k ∨ u.val=k ∧ v.val<t+1) at he
      by_cases h : u.val=k ∧ v.val=t
      · exact Or.inr ⟨Fin.ext h.1,Fin.ext h.2⟩
      · left; unfold edge; change u.val<v.val ∧ _; omega) hz
  have hy : pull (forget N m (edge k t)) M _ (changeCoeff g _ y) = 0 := by
    rw [show y = prod rfl (a j-a i) z from rfl,change_prod_right,natural_cup,map_sub]
    have haxis (l : Fin m) : pull (forget N m (edge k t)) integers 2 (a l) = cls (edge k t) x l := by
      change pull _ integers 2 (pull (coord l) integers 2 x) = _
      rw [←pull_comp]; rfl
    rw [←haxis j,←haxis i] at hcut
    exact hcut
  have h := hs y hy
  have hn : (i,j) ∉ edges m k t := by
    intro h; have he := (Finset.mem_filter.mp h).2; change k<t ∧ (k<k ∨ k=k ∧ t<t) at he; omega
  rw [edges_step hkt ht]
  change VanishesAfter g ((delta a (insert (i,j) (edges m k t)) : operators (P N m)) * _)
  have he : delta a (insert (i,j) (edges m k t)) =
      delta a (edges m k t) * (axis a j - axis a i) := by
    rw [delta,Finset.prod_insert hn,mul_comm]; rfl
  rw [he, Subring.coe_mul, mul_assoc]
  change VanishesAfter g (_ * ((act (a j) - act (a i)) * act z))
  rw [←act_sub,←act_prod rfl]
  exact h

private theorem rows [Nonempty (ComplexLines N)] (x : IH (ComplexLines N) 2) (g : integers ⟶ M) :
    ∀ k, k ≤ m → stage (m := m) x g k (k+1) := by
  intro k
  induction k with
  | zero => exact fun _ => start x g
  | succ k ih =>
    intro hk
    have row : ∀ t, k+1 ≤ t → t ≤ m → stage (m := m) x g k t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => ih (by omega)
      | succ t hkt ih => exact fun htm => next (by omega) (by omega) x g (ih (by omega))
    have he : @edge m k m = @edge m (k+1) (k+2) := by
      funext u v; apply propext; unfold edge; have := v.isLt; omega
    have hs : stage (m := m) x g k m := row m hk le_rfl
    unfold stage edges at hs ⊢
    rwa [he] at hs

/-- If an ambient class restricts to zero on ordered orthogonal lines, its
product with all pairwise differences vanishes after the same coefficient change. -/
theorem vandermonde_annihilates [Nonempty (ComplexLines N)] (x : IH (ComplexLines N) 2)
    (g : integers ⟶ M) {d : ℕ} (z : IH (Fin m → ComplexLines N) d)
    (hz : pull (forget N m (· < ·)) M d (changeCoeff g d z) = 0) :
    VanishesAfter g (((∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
      (axis (productAxis x) j - axis (productAxis x) i) : axisRing (productAxis x)) : operators (Fin m → ComplexLines N)) * act z) := by
  classical
  have he : @edge m m (m+1) = (· < ·) := by
    funext u v; apply propext; simp [edge,u.isLt]
  have hs : stage (m := m) x g m (m+1) := rows (m := m) x g m le_rfl
  unfold stage edges at hs
  rw [he] at hs
  have h := hs z hz
  unfold delta at h
  convert h using 3
  rw [Finset.prod_filter, Finset.univ_product_univ.symm,Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  have hI : Finset.Ioi i = Finset.univ.filter (fun j => i<j) := by ext j; simp
  rw [hI,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i<j <;> simp [hij]

end TopComb.Geometry.LineConfigurations
