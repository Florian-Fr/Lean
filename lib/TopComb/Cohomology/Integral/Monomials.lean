module

public import TopComb.Cohomology.Integral.Operators
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import Mathlib.Data.List.FinRange
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Singular

public section

/-!
# Cup monomials

Homogeneous products of prescribed powers, including exponent zero.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CupMonomials.lean`.
-/

noncomputable section
namespace TopComb.Geometry.IntegralCup

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

@[expose] def indices {m : ℕ} (d : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap (fun i => List.replicate (d i) i)

theorem indices_length {m : ℕ} (d : Fin m → ℕ) : (indices d).length = ∑ i, d i := by
  induction m with
  | zero => simp [indices]
  | succ m ih =>
    simp [indices, List.finRange_succ, List.flatMap_map, Fin.sum_univ_succ,
      ← ih (fun i => d i.succ), List.length_flatMap]

@[expose] def monomial {m : ℕ} (a : Fin m → IH X 2) (d : Fin m → ℕ) := word a (indices d)

theorem monomial_map {m : ℕ} (f : C(X,Y)) (a : Fin m → IH Y 2) (d : Fin m → ℕ) :
    pull f integers _ (monomial a d) = monomial (fun i => pull f integers 2 (a i)) d := word_map _ _ _

def monomialOp {m : ℕ} (a : Fin m → IH X 2) (d : Fin m → ℕ) :=
  (List.ofFn fun i => (act (a i))^(d i)).prod

theorem act_monomial {m : ℕ} (a : Fin m → IH X 2) (d : Fin m → ℕ) :
    act (monomial a d) = monomialOp a d := by
  rw [monomial, act_word, indices, monomialOp, List.ofFn_eq_map]
  generalize List.finRange m = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons, List.map_append, List.map_replicate, List.prod_append,
      List.prod_replicate, List.map_cons, List.prod_cons, ih, Function.comp_apply]

theorem op_cons {m : ℕ} (a : Fin (m+1) → IH X 2) (d : Fin (m+1) → ℕ) :
    monomialOp a d = (act (a 0))^(d 0) * monomialOp (fun i => a i.succ) (fun i => d i.succ) := by
  simp [monomialOp, List.ofFn_succ]

/-- Inserting a single factor increases its exponent by one. -/
theorem op_increment {m : ℕ} (a : Fin m → IH X 2) (d e : Fin m → ℕ) (i : Fin m)
    (hi : e i = d i+1) (ho : ∀ j, j ≠ i → e j = d j) :
    monomialOp a e = act (a i) * monomialOp a d := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [op_cons a e, op_cons a d]
    induction i using Fin.cases with
    | zero =>
      have h : (fun j : Fin m => e j.succ) = (fun j => d j.succ) := funext fun j => ho _ j.succ_ne_zero
      rw [hi,h,pow_succ',mul_assoc]
    | succ i =>
      have h₀ := ho 0 (Ne.symm i.succ_ne_zero)
      rw [h₀, ih _ _ _ i hi (fun j hj => ho j.succ (fun he => hj (Fin.succ_injective _ he)))]
      rw [← mul_assoc, ← mul_assoc, ((commute_two (a 0) (a i.succ)).pow_left (d 0)).eq]

theorem op_zero_of_factor {m : ℕ} (a : Fin m → IH X 2) (d : Fin m → ℕ) (i : Fin m)
    (h : (act (a i))^(d i) = 0) : monomialOp a d = 0 := by
  unfold monomialOp
  have hm : (0 : operators X) ∈ List.ofFn (fun j => (act (a j))^(d j)) := List.mem_ofFn.mpr ⟨i,h⟩
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hm
  rw [e, List.prod_append, List.prod_cons, zero_mul, mul_zero]

/-- A top-dimensional monomial on a Cartesian power of a space is detected
by the product of cycles detecting the top power on each factor. -/
@[expose] def pairsNonzero {p : ℕ} (a : IH X p) : Prop :=
  ∃ c, (_root_.TopCat.of X).singularKronecker ℤ p a c ≠ 0

theorem pairsNonzero_of_pull {p : ℕ} (f : C(X,Y)) (a : IH Y p)
    (h : pairsNonzero (pull f integers p a)) : pairsNonzero a := by
  obtain ⟨c,hc⟩ := h
  refine ⟨((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj integers |>.map (_root_.TopCat.ofHom f)) c, ?_⟩
  change (_root_.TopCat.of X).singularKronecker ℤ p (_root_.TopCat.singularCohomologyMap (_root_.TopCat.ofHom f) p a) c ≠ 0 at hc
  rwa [_root_.TopCat.singularKronecker_naturality] at hc

theorem pairsNonzero_external {p q d : ℕ} (h : p+q=d) (a : IH X p) (b : IH Y q)
    (ha : pairsNonzero a) (hb : pairsNonzero b) :
    pairsNonzero (prod h (pull (ContinuousMap.fst : C(X×Y,X)) integers p a)
      (pull (ContinuousMap.snd : C(X×Y,Y)) integers q b)) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨c,hc⟩ := _root_.TopCat.exists_singularKronecker_singularCup_fst_snd_eq_mul (k := ℤ)
    (_root_.TopCat.of X) (_root_.TopCat.of Y) h a b u v
  exact ⟨c, fun hz => (mul_ne_zero hu hv) (hc ▸ hz)⟩

end TopComb.Geometry.IntegralCup
