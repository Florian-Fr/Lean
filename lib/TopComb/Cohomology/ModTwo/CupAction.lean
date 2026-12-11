module

public import TopComb.Cohomology.ModTwo.CupPowers
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.CategoryTheory.Monoidal.Mon
public import TopComb.Cohomology.ModTwo.Basic

public section

/-!
# Cup multiplication on the mod-2 cohomology ring

Left cup multiplication on the direct sum of mod-two cohomology groups.
This puts homogeneous classes of different degrees in a common endomorphism
ring, where the ordinary binomial theorem applies.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ModTwoCupAction.lean`.
-/

noncomputable section
namespace TopComb.Height
open CategoryTheory MonoidalCategory TauCeti
open scoped DirectSum

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev cup {p q n : ℕ} (h : p+q=n) :=
  (TopCat.of X).singularCup F (λ_ R).inv (λ_ R).hom p q n h

abbrev graded (X : Type) [TopologicalSpace X] (q : ℕ) := ↥(H X q)
abbrev Total (X : Type) [TopologicalSpace X] := ⨁ q, graded X q

/-- A homogeneous class acts on total cohomology by left cup multiplication. -/
def cupAction {p : ℕ} (a : H X p) : AddMonoid.End (Total X) :=
  DirectSum.toAddMonoid fun q => (DirectSum.of (graded X) (p+q)).comp (cup rfl a (q := q)).toAddMonoidHom

theorem cupAction_of {p q n : ℕ} (h : p+q=n) (a : H X p) (b : H X q) :
    cupAction a (DirectSum.of (graded X) q b) = DirectSum.of (graded X) n (cup h a b) := by
  subst n
  exact DirectSum.toAddMonoid_of (β := graded X) _ q b

theorem cupAction_product {p q n : ℕ} (h : p+q=n) (a : H X p) (b : H X q) :
    cupAction (cup h a b) = cupAction a * cupAction b := by
  apply DirectSum.addHom_ext
  intro r c
  change cupAction (cup h a b) (DirectSum.of (graded X) r c) = cupAction a (cupAction b (DirectSum.of (graded X) r c))
  rw [cupAction_of (X := X) rfl (cup h a b) c, cupAction_of (X := X) rfl b c,
    cupAction_of (X := X) (show p+(q+r)=n+r by omega) a (cup rfl b c)]
  exact congrArg _ ((TopCat.of X).singularCup_assoc_unit F h rfl rfl (by omega) a b c)

theorem cupAction_add {p : ℕ} (a b : H X p) : cupAction (a+b) = cupAction a + cupAction b := by
  apply DirectSum.addHom_ext
  intro q c
  change cupAction (a+b) (DirectSum.of (graded X) q c) = cupAction a (DirectSum.of (graded X) q c) + cupAction b (DirectSum.of (graded X) q c)
  rw [cupAction_of rfl (a+b) c, cupAction_of rfl a c, cupAction_of rfl b c, map_add, LinearMap.add_apply, map_add]

@[simp] theorem cupAction_zero (p : ℕ) : cupAction (0 : H X p) = 0 := by
  apply DirectSum.addHom_ext
  intro q c
  change cupAction (0 : H X p) (DirectSum.of (graded X) q c) = 0
  rw [cupAction_of rfl (0 : H X p) c, map_zero, LinearMap.zero_apply, map_zero]

theorem cupAction_injective (p : ℕ) : Function.Injective (cupAction (X := X) (p := p)) := by
  let u : H X 0 := (Cx (Sing X)).homologyπ 0 ((TopCat.of X).constSingularCocycle F (𝟙 R))
  have unit (a : H X p) : cup (Nat.add_zero p) a u = a :=
    (TopCat.of X).singularCup_constSingularCocycle_right F (η := 𝟙 R) (by monoidal) (by monoidal) _ a
  intro a b h
  have eq := DFunLike.congr_fun h (DirectSum.of (graded X) 0 u)
  rw [cupAction_of (Nat.add_zero p), cupAction_of (Nat.add_zero p), unit, unit] at eq
  exact DirectSum.of_injective (β := graded X) p eq

theorem cupAction_commute {p q : ℕ} (a : H X p) (b : H X q) : Commute (cupAction a) (cupAction b) := by
  change cupAction a * cupAction b = cupAction b * cupAction a
  rw [← cupAction_product rfl, ← cupAction_product (show q+p=p+q by omega)]
  congr 1
  have h := (TopCat.of X).singularCup_gradedComm_tensorUnit F (μ := (λ_ R).hom) (IsCommMonObj.mul_comm _) rfl a b
  change cup (show q+p=p+q by omega) b a = ((-1 : ℤ)^(p*q)) • cup rfl a b at h
  rcases neg_one_pow_eq_or ℤ (p*q) with he | he <;> rw [he] at h
  · simpa only [one_zsmul] using h.symm
  · have neg_eq (v : H X (p+q)) : -v = v := by
      calc -v = (-1 : F) • v := (neg_one_smul F v).symm
           _ = v := by rw [CharTwo.neg_eq, one_smul]
    simpa only [neg_one_zsmul, neg_eq] using h.symm

theorem cupAction_power (a : H X 1) (j : ℕ) :
    cupAction (power a j) = cupAction a ^ (j+1) := by
  induction j with
  | zero => simp [power]
  | succ j ih =>
    rw [power, cupAction_product, ih, ← pow_succ']

end TopComb.Height
