import RandomThresholds.PruningCosetExpansion
import Mathlib.Tactic.Group

/-! The free-product factor edges used for non-tree incidence edges are
unambiguous. Infinite cyclic factors carry their genuine integer line
tree, with left multiplication by the canonical generator as one step. -/
namespace RandomThresholds.Pruning

open SimpleGraph Monoid.CoprodI

/-- The two-sided integer line. -/
def integerLine : SimpleGraph ℤ where
  Adj x y := x+1 = y ∨ y+1 = x
  symm := ⟨fun {_ _} h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

def integerParent : RootedParent ℤ where
  root := 0
  parent x := if x > 0 then x-1 else if x < 0 then x+1 else 0
  depth := Int.natAbs
  root_depth := rfl
  root_parent := rfl
  depth_zero := by intro x h; omega
  decreases := by
    intro x hx
    by_cases hp : 0 < x
    · simp [hp]
      omega
    · have hn : x < 0 := by omega
      simp [not_lt.mpr (Int.le_of_not_gt hp),hn]
      omega

theorem integerLine_eq_parent : integerLine = integerParent.graph := by
  ext x y
  change x+1 = y ∨ y+1 = x ↔
    ((if x > 0 then x-1 else if x < 0 then x+1 else 0) = y ∧ 0 < x.natAbs) ∨
    ((if y > 0 then y-1 else if y < 0 then y+1 else 0) = x ∧ 0 < y.natAbs)
  by_cases hx : 0 < x <;> by_cases hxn : x < 0 <;>
    by_cases hy : 0 < y <;> by_cases hyn : y < 0 <;> simp [hx,hxn,hy,hyn] <;> omega

theorem integerLine_isTree : integerLine.IsTree := by
  rw [integerLine_eq_parent]
  exact integerParent.graph_isTree

/-- The line graph on the actual infinite cyclic (multiplicative integer)
group, preserving the ordinary integer coordinate. -/
def cyclicLine : SimpleGraph (Multiplicative ℤ) where
  Adj x y := x.toAdd+1 = y.toAdd ∨ y.toAdd+1 = x.toAdd
  symm := ⟨fun {_ _} h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

def cyclicLineIso : cyclicLine ≃g integerLine where
  toEquiv := Multiplicative.toAdd
  map_rel_iff' := Iff.rfl

theorem cyclicLine_isTree : cyclicLine.IsTree :=
  cyclicLineIso.isTree_iff.mpr integerLine_isTree

theorem cyclicLine_adj_iff_mul (x y : Multiplicative ℤ) :
    cyclicLine.Adj x y ↔ Multiplicative.ofAdd (1:ℤ)*x = y ∨
      Multiplicative.ofAdd (1:ℤ)* y = x := by
  change x.toAdd+1 = y.toAdd ∨ y.toAdd+1 = x.toAdd ↔
    1+x.toAdd = y.toAdd ∨ 1+y.toAdd = x.toAdd
  omega

section Factors

variable {ι : Type*} (M : ι → Type*) [∀ i, Group (M i)]
  [DecidableEq ι] [∀ i, DecidableEq (M i)]

/-- Distinct factors of an actual free product intersect only in their
identity elements, proved by the unique reduced one-letter words. -/
theorem distinct_factors_intersect_one {i j : ι} (hne : i ≠ j) (m : M i) (n : M j)
    (h : (of (M := M) m) = of n) : m = 1 ∧ n = 1 := by
  by_cases hm : m = 1
  · refine ⟨hm,?_⟩
    apply of_injective j
    simpa [hm] using h.symm
  · have hn : n ≠ 1 := by
      intro hn
      apply hm
      apply of_injective i
      simpa [hn] using h
    have h1i : (Word.empty : Word M).fstIdx ≠ some i := by simp [Word.fstIdx,Word.empty]
    have h1j : (Word.empty : Word M).fstIdx ≠ some j := by simp [Word.fstIdx,Word.empty]
    let wm : Word M := Word.cons m Word.empty h1i hm
    let wn : Word M := Word.cons n Word.empty h1j hn
    have hpm : wm.prod = of (M := M) m :=
      (Word.prod_cons i m Word.empty hm h1i).trans (by rw [Word.prod_empty,mul_one])
    have hpn : wn.prod = of (M := M) n :=
      (Word.prod_cons j n Word.empty hn h1j).trans (by rw [Word.prod_empty,mul_one])
    have hp : wm.prod = wn.prod := hpm.trans (h.trans hpn.symm)
    have he : wm = wn := (Word.equiv (M := M)).symm.injective hp
    have him : wm.fstIdx = some i := Word.fstIdx_cons m Word.empty h1i hm
    have hjn : wn.fstIdx = some j := Word.fstIdx_cons n Word.empty h1j hn
    exact False.elim (hne (Option.some.inj (him.symm.trans ((congrArg Word.fstIdx he).trans hjn))))

/-- If two reduced words have the same canonical tail in factor i,
their actual group quotient lies in i, with the quotient of their
factor head elements. -/
theorem equal_tail_group_diff (i : ι) (a b : Word M)
    (h : (Word.equivPair i a).tail = (Word.equivPair i b).tail) :
    a.prod * b.prod⁻¹ =
      of (M := M) ((Word.equivPair i a).head * (Word.equivPair i b).head⁻¹) := by
  let pa := Word.equivPair i a
  let pb := Word.equivPair i b
  have ha : a.prod = of pa.head * pa.tail.prod := by
    conv_lhs => rw [← (Word.equivPair i).symm_apply_apply a]
    exact Word.prod_rcons pa
  have hb : b.prod = of pb.head * pb.tail.prod := by
    conv_lhs => rw [← (Word.equivPair i).symm_apply_apply b]
    exact Word.prod_rcons pb
  change a.prod * b.prod⁻¹ = of (pa.head * pb.head⁻¹)
  change pa.tail = pb.tail at h
  rw [ha,hb,h,map_mul,map_inv]
  group

/-- Two distinct group words cannot share canonical coset tails in two
different factors. This makes expanded-factor adjacency labels unique. -/
theorem equal_tail_factor_unique {i j : ι} (a b : Word M) (hne : a ≠ b)
    (hi : (Word.equivPair i a).tail = (Word.equivPair i b).tail)
    (hj : (Word.equivPair j a).tail = (Word.equivPair j b).tail) : i = j := by
  by_contra h
  have hi' := equal_tail_group_diff M i a b hi
  have hj' := equal_tail_group_diff M j a b hj
  have he := distinct_factors_intersect_one M h _ _ (hi'.symm.trans hj')
  rw [he.1,map_one] at hi'
  have hp : a.prod = b.prod := eq_of_mul_inv_eq_one hi'
  exact hne ((Word.equiv (M := M)).symm.injective hp)

/-- A specified factor multiplication is exactly one directed canonical
word change; no other factor can give the same nontrivial change. -/
theorem same_tail_after_factor_mul (i : ι) (m : M i) (a : Word M) :
    ∃ b : Word M, b.prod = of (M := M) m * a.prod ∧
      (Word.equivPair i b).tail = (Word.equivPair i a).tail ∧
      (Word.equivPair i b).head = m*(Word.equivPair i a).head := by
  let p := Word.equivPair i a
  let q : Word.Pair M i := ⟨m*p.head,p.tail,p.fstIdx_ne⟩
  let b := Word.rcons q
  have hp : a.prod = of p.head * p.tail.prod := by
    conv_lhs => rw [← (Word.equivPair i).symm_apply_apply a]
    exact Word.prod_rcons p
  have hq : Word.equivPair i b = q := (Word.equivPair i).apply_symm_apply q
  refine ⟨b,?_,?_,?_⟩
  · change (Word.rcons q).prod = _
    rw [Word.prod_rcons,hp]
    simp [q,map_mul,mul_assoc]
  · rw [hq]
  · rw [hq]

end Factors

#print axioms integerLine_isTree
#print axioms cyclicLine_isTree
#print axioms distinct_factors_intersect_one
#print axioms equal_tail_factor_unique
#print axioms same_tail_after_factor_mul

end RandomThresholds.Pruning
