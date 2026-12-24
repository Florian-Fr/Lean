module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Sign
public import TopComb.AcyclicCat.QuotientConditions

/-!
# Group actions on posets with levels

For a map `lev : α → L` to a linearly ordered set let `x < y` in `α` if and only if `lev x < lev y`.
This partially ordered set is `TopComb.AcyclicCat.LevelPoset lev`; it is the ordinal sum of the
antichains `lev ⁻¹ {i}`. For `α = Fin n × Bool` it is the ordinal sum of `n` antichains with two
elements (`TopComb.AcyclicCat.TwoPointLevels n`).

## Main statements

* `TopComb.AcyclicCat.levelSwapEquiv`: the automorphism group of `TwoPointLevels n` is the product
  of `n` groups with two elements;
* `TopComb.AcyclicCat.conditionC1At_evenAction_iff`: let `n ≥ 3`. For the action of the subgroup of
  index two of the automorphisms that interchange the elements in an even number of levels,
  Condition (C1) holds for chains of `t` arrows if and only if `t ≤ n - 2`. The canonical map from
  the quotient of the nerve to the nerve of the quotient is injective on the simplices of dimension
  `t` if and only if `t ≤ n - 2` (`quotientNerveMap_evenAction_injective_iff`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Example 14.15.
-/

@[expose] public section

open CategoryTheory Opposite

open scoped Simplicial

universe w u v

namespace TopComb.AcyclicCat

variable {G : Type w} [Group G]

/-! ### Posets with levels -/

section LevelPoset

variable {α : Type u} {L : Type v} [LinearOrder L]

/-- The set `α` with the partial order in which `x < y` if and only if the level of `x` is smaller
than the level of `y`. -/
@[ext]
structure LevelPoset (lev : α → L) where
  /-- An element of `α` as an element of the partially ordered set. -/
  of ::
  /-- The underlying element of `α`. -/
  val : α

variable {lev : α → L}

namespace LevelPoset

/-- The level of an element. -/
def level (x : LevelPoset lev) : L := lev x.val

omit [LinearOrder L] in
/-- The level of an element. -/
@[simp]
theorem level_of (a : α) : (of a : LevelPoset lev).level = lev a := rfl

instance : PartialOrder (LevelPoset lev) where
  le x y := x = y ∨ x.level < y.level
  le_refl _ := .inl rfl
  le_trans := by
    rintro x y z (rfl | h) (rfl | h')
    · exact .inl rfl
    · exact .inr h'
    · exact .inr h
    · exact .inr (h.trans h')
  le_antisymm := by
    rintro x y (rfl | h) (h' | h')
    · rfl
    · rfl
    · exact h'.symm
    · exact (lt_asymm h h').elim

/-- The definition of the partial order. -/
theorem le_iff {x y : LevelPoset lev} : x ≤ y ↔ x = y ∨ x.level < y.level := Iff.rfl

/-- An element is smaller than another one if and only if its level is smaller. -/
theorem lt_iff {x y : LevelPoset lev} : x < y ↔ x.level < y.level := by
  rw [lt_iff_le_and_ne, le_iff]
  constructor
  · rintro ⟨rfl | h, h'⟩
    · exact (h' rfl).elim
    · exact h
  · exact fun h => ⟨.inr h, fun h' => h.ne (congrArg level h')⟩

/-- The level is a strictly monotone map. -/
theorem level_strictMono : StrictMono (level (lev := lev)) := fun _ _ h => lt_iff.1 h

/-- Comparable elements of the same level are equal. -/
theorem eq_of_le_of_level_eq {x y : LevelPoset lev} (h : x ≤ y) (h' : x.level = y.level) : x = y :=
  h.resolve_right fun h => h.ne h'

end LevelPoset

/-- The action on a poset with levels that is given by an action by permutations which preserve the
levels. -/
def levelAction (φ : G →* Equiv.Perm α) (h : ∀ g a, lev (φ g a) = lev a) :
    G →* (LevelPoset lev ≃o LevelPoset lev) where
  toFun g :=
    { toFun := fun x => .of (φ g x.val)
      invFun := fun x => .of ((φ g).symm x.val)
      left_inv := fun x => LevelPoset.ext ((φ g).symm_apply_apply x.val)
      right_inv := fun x => LevelPoset.ext ((φ g).apply_symm_apply x.val)
      map_rel_iff' := by
        intro x y
        change LevelPoset.of _ = LevelPoset.of _ ∨ lev (φ g x.val) < lev (φ g y.val) ↔ _
        rw [h, h, LevelPoset.of.injEq, (φ g).injective.eq_iff, ← LevelPoset.ext_iff]
        rfl }
  map_one' := by
    ext x
    exact congrArg (fun f : Equiv.Perm α => f x.val) (map_one φ)
  map_mul' g g' := by
    ext x
    exact congrArg (fun f : Equiv.Perm α => f x.val) (map_mul φ g g')

/-- The image of an element under a group element. -/
@[simp]
theorem levelAction_apply (φ : G →* Equiv.Perm α) (h : ∀ g a, lev (φ g a) = lev a) (g : G)
    (x : LevelPoset lev) : levelAction φ h g x = .of (φ g x.val) := rfl

/-- The action preserves the levels. -/
theorem level_levelAction (φ : G →* Equiv.Perm α) (h : ∀ g a, lev (φ g a) = lev a) (g : G)
    (x : LevelPoset lev) : (levelAction φ h g x).level = x.level := h g x.val

end LevelPoset

/-! ### Two elements in every level -/

section TwoPoint

/-- The ordinal sum of `n` copies of the antichain with two elements. -/
abbrev TwoPointLevels (n : ℕ) := LevelPoset (Prod.fst : Fin n × Bool → Fin n)

/-- The permutation of `Fin n × Bool` that applies the permutation `v i` to the elements of
the level `i`. -/
def levelPerm (n : ℕ) : (Fin n → Equiv.Perm Bool) →* Equiv.Perm (Fin n × Bool) where
  toFun v :=
    { toFun := fun x => (x.1, v x.1 x.2)
      invFun := fun x => (x.1, (v x.1).symm x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The automorphism of the poset with two elements in every level that applies the permutation
`v i` to the elements of the level `i`. -/
def levelSwap (n : ℕ) : (Fin n → Equiv.Perm Bool) →* (TwoPointLevels n ≃o TwoPointLevels n) :=
  levelAction (levelPerm n) fun _ _ => rfl

/-- The image of an element under the automorphism given by a family of permutations. -/
theorem levelSwap_apply {n : ℕ} (v : Fin n → Equiv.Perm Bool) (i : Fin n) (b : Bool) :
    levelSwap n v (.of (i, b)) = .of (i, v i b) := rfl

/-- An element is fixed if and only if the permutation of its level is the identity. -/
theorem levelSwap_eq_self_iff {n : ℕ} {v : Fin n → Equiv.Perm Bool} {x : TwoPointLevels n} :
    levelSwap n v x = x ↔ v x.level = 1 := by
  obtain ⟨i, b⟩ := x
  rw [levelSwap_apply, LevelPoset.of.injEq, Prod.mk.injEq]
  have key : ∀ (f : Equiv.Perm Bool) (b : Bool), f b = b ↔ f = 1 := by decide
  simpa using key (v i) b

/-- Every automorphism of the poset with two elements in every level preserves the levels. -/
theorem level_orderIso_apply {n : ℕ} (e : TwoPointLevels n ≃o TwoPointLevels n)
    (x : TwoPointLevels n) : (e x).level = x.level := by
  have key (e : TwoPointLevels n ≃o TwoPointLevels n) (x : TwoPointLevels n) :
      x.level ≤ (e x).level := by
    obtain ⟨i, b⟩ := x
    have h : StrictMono fun i : Fin n => (e (.of (i, b))).level := fun i j hij =>
      LevelPoset.level_strictMono (e.strictMono (LevelPoset.lt_iff.2 hij))
    exact h.le_apply
  refine le_antisymm ?_ (key e x)
  simpa using key e.symm (e x)

/-- Every automorphism is given by a unique family of permutations. -/
theorem levelSwap_bijective (n : ℕ) : Function.Bijective (levelSwap n) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro v hv
    funext i
    exact levelSwap_eq_self_iff.1
      (congrArg (fun e : TwoPointLevels n ≃o TwoPointLevels n => e (.of (i, false))) hv)
  · intro e
    have h₁ (i : Fin n) (b : Bool) : e (.of (i, b)) = .of (i, (e (.of (i, b))).val.2) :=
      LevelPoset.ext (Prod.ext (level_orderIso_apply e (.of (i, b))) rfl)
    have h₂ (i : Fin n) : Function.Injective fun b => (e (.of (i, b))).val.2 := by
      intro b c hbc
      have h := (h₁ i b).trans
        (Eq.trans (congrArg (fun b => LevelPoset.of (i, b)) hbc) (h₁ i c).symm)
      exact congrArg (fun x : TwoPointLevels n => x.val.2) (e.injective h)
    refine ⟨fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (h₂ i)), ?_⟩
    exact DFunLike.ext _ _ fun ⟨i, b⟩ => (h₁ i b).symm

/-- **The automorphism group of the ordinal sum of `n` antichains with two elements is the product
of `n` groups with two elements.** -/
noncomputable def levelSwapEquiv (n : ℕ) :
    (Fin n → Equiv.Perm Bool) ≃* (TwoPointLevels n ≃o TwoPointLevels n) :=
  MulEquiv.ofBijective (levelSwap n) (levelSwap_bijective n)

/-- The product of the signs: it is `1` if and only if an even number of the components are not the
identity. -/
def parity (n : ℕ) : (Fin n → Equiv.Perm Bool) →* ℤˣ where
  toFun v := ∏ i, Equiv.Perm.sign (v i)
  map_one' := by simp
  map_mul' v w := by simp [Finset.prod_mul_distrib]

/-- The subgroup of the elements with an even number of components that are not the identity. -/
def evenSwaps (n : ℕ) : Subgroup (Fin n → Equiv.Perm Bool) := (parity n).ker

/-- The product of the signs in terms of the number of components that are not the identity. -/
theorem parity_eq_neg_one_pow {n : ℕ} (v : Fin n → Equiv.Perm Bool) :
    parity n v = (-1) ^ (Finset.univ.filter fun i => v i ≠ 1).card := by
  have key : ∀ f : Equiv.Perm Bool, Equiv.Perm.sign f = if f ≠ 1 then -1 else 1 := by decide
  change ∏ i, Equiv.Perm.sign (v i) = _
  simp only [key]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The elements of the subgroup are the families with an even number of components that are not the
identity. -/
theorem mem_evenSwaps_iff {n : ℕ} {v : Fin n → Equiv.Perm Bool} :
    v ∈ evenSwaps n ↔ Even (Finset.univ.filter fun i => v i ≠ 1).card := by
  rw [evenSwaps, MonoidHom.mem_ker, parity_eq_neg_one_pow]
  constructor
  · intro h
    by_contra h'
    rw [Nat.not_even_iff_odd] at h'
    rw [h'.neg_one_pow] at h
    exact absurd h (by decide)
  · exact fun h => h.neg_one_pow

/-- The subgroup of the elements with an even number of nontrivial components has index two. -/
theorem index_evenSwaps {n : ℕ} (hn : 0 < n) : (evenSwaps n).index = 2 := by
  have h : Function.Surjective (parity n) := by
    intro ε
    obtain rfl | rfl := Int.units_eq_one_or ε
    · exact ⟨1, map_one _⟩
    · refine ⟨Pi.mulSingle ⟨0, hn⟩ (Equiv.swap false true), ?_⟩
      have h' (v : Fin n → Equiv.Perm Bool) : parity n v = ∏ i, Equiv.Perm.sign (v i) := rfl
      rw [h', Finset.prod_eq_single ⟨0, hn⟩]
      · simp
      · intro i _ hi
        simp [Pi.mulSingle_eq_of_ne hi]
      · simp
  rw [evenSwaps, Subgroup.index_ker, MonoidHom.range_eq_top.2 h, Subgroup.card_top,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The action of the subgroup of index two on the ordinal sum of `n` antichains. -/
abbrev evenAction (n : ℕ) : evenSwaps n →* End (Cat.of (TwoPointLevels n)) :=
  orderAction ((levelSwap n).comp (evenSwaps n).subtype)

/-- Two elements of a level can be interchanged by an element of the subgroup, together with those
of any other level. -/
theorem exists_evenSwaps {n : ℕ} {i j : Fin n} (hij : i ≠ j) (b c : Bool) :
    ∃ g : evenSwaps n, g.1 i b = c ∧ ∀ k, k ≠ i → k ≠ j → g.1 k = 1 := by
  by_cases hbc : b = c
  · exact ⟨1, hbc, fun _ _ _ => rfl⟩
  · refine ⟨⟨fun k => if k = i ∨ k = j then Equiv.swap false true else 1, ?_⟩, ?_, ?_⟩
    · rw [mem_evenSwaps_iff]
      have : (Finset.univ.filter fun k => (if k = i ∨ k = j then Equiv.swap false true else 1) ≠
          (1 : Equiv.Perm Bool)) = {i, j} := by
        have h : Equiv.swap false true ≠ 1 := by decide
        ext k
        by_cases hk : k = i ∨ k = j
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk, ite_true, ne_eq, h,
            not_false_eq_true, Finset.mem_insert, Finset.mem_singleton]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk, ite_false, ne_eq,
            not_true_eq_false, Finset.mem_insert, Finset.mem_singleton]
      rw [this, Finset.card_pair hij]
      exact even_two
    · revert hbc
      simp only [true_or, ite_true]
      revert b c
      decide
    · intro k hk hk'
      simp [hk, hk']

/-- Arrows of a partially ordered set are equal if their endpoints are equal. -/
theorem poset_arrow_ext {P : Type u} [PartialOrder P] {x y : Arrow P} (h : x.left = y.left)
    (h' : x.right = y.right) : x = y := Arrow.ext h h' (Subsingleton.elim _ _)

/-- The image of an element under an element of the subgroup. -/
theorem act_evenAction_obj {n : ℕ} (g : evenSwaps n) (x : TwoPointLevels n) :
    (act (evenAction n) g).obj x = .of (x.level, g.1 x.level x.val.2) := rfl

/-- An element is fixed if the permutation of its level is the identity. -/
theorem act_evenAction_obj_eq {n : ℕ} {g : evenSwaps n} {x : TwoPointLevels n}
    (h : g.1 x.level = 1) : (act (evenAction n) g).obj x = x := by
  rw [act_evenAction_obj, h]
  rfl

/-- Elements of the same orbit have the same level. -/
theorem level_eq_of_sameObjOrbit {n : ℕ} {x y : TwoPointLevels n}
    (h : SameObjOrbit (evenAction n) x y) : x.level = y.level := by
  obtain ⟨g, rfl⟩ := h
  rfl

/-- For at least three levels, the action of the subgroup of index two satisfies Condition (SR). -/
theorem conditionSR_evenAction {n : ℕ} (hn : 3 ≤ n) : ConditionSR (evenAction n) := by
  intro a b c x y hbc
  by_cases h : b = c
  · subst h
    exact ⟨1, (actArrow_one _ _).trans (poset_arrow_ext rfl rfl)⟩
  have hl := level_eq_of_sameObjOrbit hbc
  -- The elements `b` and `c` are different and have the same level, so `a` lies below this level.
  have ha : a.level ≠ b.level := fun hab => h <| by
    rw [← LevelPoset.eq_of_le_of_level_eq (leOfHom x) hab,
      ← LevelPoset.eq_of_le_of_level_eq (leOfHom y) (hab.trans hl)]
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ ({a.level, b.level} : Finset (Fin n)) := by
    by_contra! hall
    have h₁ := Finset.card_le_card (fun j _ => hall j : Finset.univ ⊆ _)
    have h₂ := h₁.trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at h₂
    lia
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨g, hg, hg'⟩ := exists_evenSwaps (Ne.symm hj.2) b.val.2 c.val.2
  refine ⟨g, poset_arrow_ext (act_evenAction_obj_eq (hg' _ ha (Ne.symm hj.1))) ?_⟩
  change (act (evenAction n) g).obj b = c
  rw [act_evenAction_obj, hg]
  exact LevelPoset.ext (Prod.ext hl rfl)

/-- For chains of at most `n - 2` arrows, Condition (C1) holds. -/
theorem conditionC1At_evenAction {n k : ℕ} (hk : k + 3 ≤ n) :
    ConditionC1At (evenAction n) k := by
  obtain _ | k := k
  · exact conditionC1At_zero _
  intro s s' hs ⟨g₀, hg₀⟩
  have hsrc : s.obj (Fin.last (k + 1)).castSucc = s'.obj (Fin.last (k + 1)).castSucc :=
    congrArg (fun a : Arrow (TwoPointLevels n) => a.right) (hs (Fin.last k))
  have hl : (s.obj (Fin.last (k + 2))).level = (s'.obj (Fin.last (k + 2))).level :=
    level_eq_of_sameObjOrbit ⟨g₀, congrArg (fun a : Arrow (TwoPointLevels n) => a.right) hg₀⟩
  by_cases hne : s.obj (Fin.last (k + 2)) = s'.obj (Fin.last (k + 2))
  · exact ⟨1, fun i => actArrow_one _ _,
      (actArrow_one _ _).trans (poset_arrow_ext hsrc hne)⟩
  -- The last object of `s` has a larger level than all other objects.
  have hlt (i : Fin (k + 2)) :
      (s.obj i.castSucc).level < (s.obj (Fin.last (k + 2))).level := by
    have h₁ : (s.obj i.castSucc).level ≤ (s.obj (Fin.last (k + 1)).castSucc).level :=
      LevelPoset.level_strictMono.monotone
        (s.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)))
    refine h₁.trans_lt (lt_of_le_of_ne (LevelPoset.level_strictMono.monotone
      (s.monotone (Fin.le_last _))) fun h => hne ?_)
    rw [← LevelPoset.eq_of_le_of_level_eq (s.monotone (Fin.le_last _)) h, hsrc]
    refine LevelPoset.eq_of_le_of_level_eq (s'.monotone (Fin.le_last _)) ?_
    rw [← hsrc, h, hl]
  -- There is a level without objects of `s`.
  obtain ⟨j, hj⟩ : ∃ j : Fin n, ∀ i, (s.obj i).level ≠ j := by
    by_contra! hall
    have := Fintype.card_le_of_surjective (fun i => (s.obj i).level) hall
    rw [Fintype.card_fin, Fintype.card_fin] at this
    lia
  obtain ⟨g, hg, hg'⟩ := exists_evenSwaps (hj (Fin.last (k + 2)))
    (s.obj (Fin.last (k + 2))).val.2 (s'.obj (Fin.last (k + 2))).val.2
  have hfix (i : Fin (k + 2)) : (act (evenAction n) g).obj (s.obj i.castSucc) = s.obj i.castSucc :=
    act_evenAction_obj_eq (hg' _ (hlt i).ne (hj _))
  refine ⟨g, fun i => poset_arrow_ext (hfix i.castSucc) (hfix i.succ),
    poset_arrow_ext ((hfix _).trans hsrc) ?_⟩
  change (act (evenAction n) g).obj (s.obj (Fin.last (k + 2))) = s'.obj (Fin.last (k + 2))
  rw [act_evenAction_obj, hg]
  exact LevelPoset.ext (Prod.ext hl rfl)

/-- A chain of `k + 1` arrows through all `n` levels, if `n ≤ k + 2`. Its last object is the element
`b` of the last level, and all other objects are the elements `false` of their levels. -/
def fullChain {n k : ℕ} (hn : 2 ≤ n) (h : n ≤ k + 2) (b : Bool) :
    ComposableArrows (TwoPointLevels n) (k + 1) :=
  Monotone.functor (f := fun i : Fin (k + 2) => (LevelPoset.of
    ((⟨i - (k + 2 - n), by lia⟩ : Fin n), decide (i = Fin.last _) && b) : TwoPointLevels n)) <| by
    intro i j hij
    obtain rfl | hij := hij.eq_or_lt
    · exact le_rfl
    have hi : i ≠ Fin.last _ := (hij.trans_le (Fin.le_last j)).ne
    have hij' : i.1 < j.1 := hij
    by_cases h' : j.1 ≤ k + 2 - n
    · refine .inl (LevelPoset.ext (Prod.ext (Fin.ext ?_) ?_))
      · change i.1 - _ = j.1 - _
        lia
      · have hj : j ≠ Fin.last _ := fun h => by
          have := congrArg Fin.val h
          simp only [Fin.val_last] at this
          lia
        simp [hi, hj]
    · refine .inr (Fin.lt_def.2 ?_)
      change i.1 - _ < j.1 - _
      lia

/-- For chains of more than `n - 2` arrows, Condition (C1) does not hold. -/
theorem not_conditionC1At_evenAction {n k : ℕ} (hn : 3 ≤ n) (hk : n ≤ k + 2) :
    ¬ ConditionC1At (evenAction n) k := by
  intro h
  have hn' : 2 ≤ n := by lia
  have hobj (b : Bool) (i : Fin (k + 1)) : (fullChain hn' hk b).obj i.castSucc =
      .of ((⟨i - (k + 2 - n), by lia⟩ : Fin n), false) := by
    refine LevelPoset.ext (Prod.ext rfl ?_)
    change (decide (i.castSucc = Fin.last _) && b) = false
    simp [i.castSucc_lt_last.ne]
  have hlast (b : Bool) : (fullChain hn' hk b).obj (Fin.last _) =
      .of ((⟨n - 1, by lia⟩ : Fin n), b) := by
    refine LevelPoset.ext (Prod.ext (Fin.ext ?_) ?_)
    · change k + 1 - (k + 2 - n) = n - 1
      lia
    · change (decide (Fin.last (k + 1) = Fin.last _) && b) = b
      simp
  obtain ⟨g₀, hg₀, hg₀'⟩ := exists_evenSwaps (n := n) (i := ⟨n - 1, by lia⟩) (j := ⟨0, by lia⟩)
    (fun h => by have := congrArg Fin.val h; simp only at this; lia) false true
  obtain ⟨g, hg⟩ := conditionC1At_iff.1 h (fullChain hn' hk false) (fullChain hn' hk true)
    (fun i => poset_arrow_ext ((hobj _ i.castSucc).trans (hobj _ i.castSucc).symm)
      ((hobj _ i.succ).trans (hobj _ i.succ).symm)) (by
      refine ⟨g₀, poset_arrow_ext ?_ ?_⟩
      · change (act (evenAction n) g₀).obj ((fullChain hn' hk false).obj (Fin.last k).castSucc) =
          (fullChain hn' hk true).obj (Fin.last k).castSucc
        rw [hobj, hobj]
        refine act_evenAction_obj_eq (hg₀' _ ?_ ?_)
        · intro h
          have : k - (k + 2 - n) = n - 1 := congrArg Fin.val h
          lia
        · intro h
          have : k - (k + 2 - n) = 0 := congrArg Fin.val h
          lia
      · change (act (evenAction n) g₀).obj ((fullChain hn' hk false).obj (Fin.last _)) =
          (fullChain hn' hk true).obj (Fin.last _)
        rw [hlast, hlast, act_evenAction_obj]
        exact LevelPoset.ext (Prod.ext rfl hg₀))
  -- The element `g` is the identity on all levels except the last one, and it is not the identity
  -- on the last level.
  have h₁ (i : Fin n) (hi : i.1 ≠ n - 1) : g.1 i = 1 := by
    have h₂ := congrArg (fun F : ComposableArrows (TwoPointLevels n) (k + 1) =>
      F.obj (⟨i + (k + 2 - n), by lia⟩ : Fin (k + 1)).castSucc) hg
    change (act (evenAction n) g).obj ((fullChain hn' hk false).obj _) =
      (fullChain hn' hk true).obj _ at h₂
    rw [hobj, hobj] at h₂
    have h₃ : (⟨i + (k + 2 - n) - (k + 2 - n), by lia⟩ : Fin n) = i := Fin.ext (by simp)
    simp only [h₃] at h₂
    exact levelSwap_eq_self_iff.1 h₂
  have h₄ : g.1 ⟨n - 1, by lia⟩ ≠ 1 := by
    have h₂ := congrArg (fun F : ComposableArrows (TwoPointLevels n) (k + 1) =>
      F.obj (Fin.last _)) hg
    change (act (evenAction n) g).obj ((fullChain hn' hk false).obj _) =
      (fullChain hn' hk true).obj _ at h₂
    rw [hlast, hlast, act_evenAction_obj] at h₂
    intro h₅
    have h₆ : (g.1 ⟨n - 1, by lia⟩) false = true :=
      congrArg (fun x : TwoPointLevels n => x.val.2) h₂
    rw [h₅] at h₆
    exact absurd h₆ (by decide)
  have h₇ : (Finset.univ.filter fun i => g.1 i ≠ 1) = {⟨n - 1, by lia⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hne
      exact hi (h₁ i fun h => hne (Fin.ext h))
    · rintro rfl
      exact h₄
  have h₈ := mem_evenSwaps_iff.1 g.2
  rw [h₇, Finset.card_singleton] at h₈
  exact absurd h₈ (by decide)

/-- **Condition (C1) up to a certain length.** For `n ≥ 3` levels, the action of the subgroup of
index two satisfies Condition (C1) for chains of `t = k + 1` arrows if and only if `t ≤ n - 2`. -/
theorem conditionC1At_evenAction_iff {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    ConditionC1At (evenAction n) k ↔ k + 3 ≤ n :=
  ⟨fun h => by
    by_contra h'
    exact not_conditionC1At_evenAction hn (by lia) h, conditionC1At_evenAction⟩

/-- The canonical map from the quotient of the nerve to the nerve of the quotient is injective on
simplices of dimension `t` if and only if `t ≤ n - 2`. -/
theorem quotientNerveMap_evenAction_injective_iff {n : ℕ} (hn : 3 ≤ n) (t : ℕ) :
    Function.Injective ((quotientNerveMap (evenAction n)).app (op ⦋t⦌)) ↔ t + 2 ≤ n := by
  obtain _ | k := t
  · exact ⟨fun _ => by lia, fun _ => (quotientNerveMap_bijective_zero _).1⟩
  · constructor
    · exact fun h => (conditionC1At_evenAction_iff hn k).1 (conditionC1At_of_injective h)
    · exact fun h => quotientNerveMap_injective_of_conditionC1At
        (conditionSR_evenAction hn).conditionR fun j hj => conditionC1At_evenAction (by lia)

end TwoPoint

end TopComb.AcyclicCat
