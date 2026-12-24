module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import TopComb.AcyclicCat.QuotientLevels

/-!
# Quotients of two small posets with an involution

The group with two elements is `Equiv.Perm Bool`.

* `TopComb.AcyclicCat.diagonalAction n`: the action on the ordinal sum of `n` antichains with two
  elements that interchanges the elements of every level at the same time. The canonical map
  `Δ(P)/G ⟶ Δ(P/G)` is an isomorphism (`conditionC2_diagonalAction`). The category `P/G` has one
  object for every level and two arrows between any two different levels
  (`natCard_hom_diagonalAction`), whereas the quotient of `P` in the category of partially ordered
  sets is the chain of the levels (`existsUnique_levelHom_diagonalAction`).
* `TopComb.AcyclicCat.hourglassAction`: the action on the poset with the elements `low b`, `mid`,
  `up b` for `b : Bool` that fixes `mid`. Its quotient is a chain with three elements
  (`isIso_hourglassDesc`), the quotient of its nerve has two nondegenerate simplices of dimension
  two (`nonDegenerate_two_hourglass`), and these have the same image under the canonical map
  (`quotientNerveMap_hourglass`).

* `TopComb.AcyclicCat.not_isAcyclicCat_quotientCat_translationAction`: the quotient of the integers
  by the translations is not acyclic.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Examples 14.9 and 14.10.
-/

@[expose] public section

open CategoryTheory Opposite

namespace TopComb.AcyclicCat

/-- For every two elements of `Bool` there is a unique permutation that maps the first one to the
second one. -/
theorem existsUnique_perm_bool : ∀ b c : Bool, ∃! g : Equiv.Perm Bool, g b = c := by
  simp only [ExistsUnique]
  decide

/-- A permutation of `Bool` with a fixed element is the identity. -/
theorem perm_bool_eq_one : ∀ (g : Equiv.Perm Bool) (b : Bool), g b = b → g = 1 := by decide

/-- Functors to a partially ordered set are equal if they agree on objects. -/
theorem functor_poset_ext {K P : Type*} [Category K] [PartialOrder P] {F F' : K ⥤ P}
    (h : ∀ x, F.obj x = F'.obj x) : F = F' :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-! ### The diagonal action on levels with two elements -/

section Diagonal

open scoped Simplicial

variable {n : ℕ}

/-- The involution that interchanges the two elements in every level, as an action of the group with
two elements. -/
abbrev diagonalAction (n : ℕ) : Equiv.Perm Bool →* End (Cat.of (TwoPointLevels n)) :=
  orderAction ((levelSwap n).comp (MonoidHom.pi fun _ => MonoidHom.id _))

/-- The image of an element under the diagonal action. -/
theorem act_diagonalAction_obj (g : Equiv.Perm Bool) (i : Fin n) (b : Bool) :
    (act (diagonalAction n) g).obj (.of (i, b)) = .of (i, g b) := rfl

/-- The orbits of the diagonal action are the levels. -/
theorem sameObjOrbit_diagonalAction_iff {x y : TwoPointLevels n} :
    SameObjOrbit (diagonalAction n) x y ↔ x.level = y.level := by
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · obtain ⟨i, b⟩ := x
    obtain ⟨j, c⟩ := y
    intro h
    obtain rfl : i = j := h
    obtain ⟨g, hg, -⟩ := existsUnique_perm_bool b c
    exact ⟨g, by rw [act_diagonalAction_obj, hg]⟩

/-- The diagonal action satisfies the strong Condition (St). -/
theorem strongConditionSt_diagonalAction : StrongConditionSt (diagonalAction n) := by
  rw [strongConditionSt_iff]
  intro m g hg
  have h : g = 1 := perm_bool_eq_one g m.right.val.2
    (congrArg (fun x : TwoPointLevels n => x.val.2) (mem_arrowStabilizer_id_iff.1 hg))
  subst h
  exact (arrowStabilizer (diagonalAction n) m).one_mem

/-- For the diagonal action the canonical map `Δ(P)/G ⟶ Δ(P/G)` is an isomorphism. -/
theorem conditionC2_diagonalAction : ConditionC2 (diagonalAction n) :=
  strongConditionSt_diagonalAction.conditionSt.conditionC2

/-- The diagonal action satisfies Condition (R). -/
theorem conditionR_diagonalAction : ConditionR (diagonalAction n) :=
  strongConditionSt_diagonalAction.conditionSt.conditionC1.conditionR

/-- The objects of the quotient by the diagonal action are the levels. -/
noncomputable def quotientDiagonalEquiv (n : ℕ) : QuotientCat (diagonalAction n) ≃ Fin n :=
  Equiv.ofBijective (Quotient.lift (s := objSetoid (diagonalAction n)) (fun x => x.level)
      fun _ _ h => sameObjOrbit_diagonalAction_iff.1 h) <| by
    constructor
    · intro x y h
      obtain ⟨x, rfl⟩ := quotientπ_obj_surjective x
      obtain ⟨y, rfl⟩ := quotientπ_obj_surjective y
      exact quotientπ_obj_eq_iff.2 (sameObjOrbit_diagonalAction_iff.2 h)
    · exact fun i => ⟨QuotientCat.mk _ (.of (i, false)), rfl⟩

/-- The class of an element corresponds to the level of the element. -/
@[simp]
theorem quotientDiagonalEquiv_mk (x : TwoPointLevels n) :
    quotientDiagonalEquiv n ((quotientπ (diagonalAction n)).obj x) = x.level := rfl

/-- **There are exactly two arrows** in the quotient by the diagonal action from a level to a higher
level: the classes of the arrows from an element of the first level to the two elements of the
second one. -/
theorem natCard_hom_diagonalAction {i j : Fin n} (hij : i < j) (b c : Bool) :
    Nat.card ((quotientπ (diagonalAction n)).obj (.of (i, b)) ⟶
      (quotientπ (diagonalAction n)).obj (.of (j, c))) = 2 := by
  -- The arrow in `P` to the element `c'` of the level `j`, and the end of its class.
  let f (c' : Bool) : (LevelPoset.of (i, b) : TwoPointLevels n) ⟶ .of (j, c') :=
    homOfLE (.inr hij)
  have h (c' : Bool) : (quotientπ (diagonalAction n)).obj (.of (j, c')) =
      (quotientπ (diagonalAction n)).obj (.of (j, c)) :=
    quotientπ_obj_eq_iff.2 (sameObjOrbit_diagonalAction_iff.2 rfl)
  rw [Nat.card_eq_two_iff]
  refine ⟨(quotientπ _).map (f c), (quotientπ _).map (f !c) ≫ eqToHom (h !c), fun heq => ?_, ?_⟩
  · have h₁ : Arrow.mk ((quotientπ (diagonalAction n)).map (f c)) =
        Arrow.mk ((quotientπ (diagonalAction n)).map (f !c)) := by
      rw [heq, Arrow.arrow_mk_comp_eqToHom]
    obtain ⟨g, hg⟩ := conditionR_diagonalAction.sameArrowOrbit
      (quotientπ_map_eq_iff.1 h₁)
    have h₂ : g b = b := congrArg (fun a : Arrow (TwoPointLevels n) => a.left.val.2) hg
    have h₃ : g c = !c := congrArg (fun a : Arrow (TwoPointLevels n) => a.right.val.2) hg
    rw [perm_bool_eq_one g b h₂] at h₃
    exact (Bool.eq_not_self c).1 h₃
  · refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨⟨j', c'⟩, k, hk⟩ := exists_quotientπ_map_of_left (x := (.of (i, b) : TwoPointLevels n))
      (Arrow.mk q) rfl
    obtain rfl : j = j' := sameObjOrbit_diagonalAction_iff.1
      (quotientπ_obj_eq_iff.1 (congrArg (fun a : Arrow (QuotientCat _) => a.right) hk))
    obtain rfl : k = f c' := Subsingleton.elim _ _
    rcases Bool.eq_or_eq_not c' c with rfl | rfl
    · exact .inl (Arrow.mk_injective _ _ hk)
    · refine .inr (Arrow.mk_injective _ _ (hk.trans ?_))
      exact (Arrow.arrow_mk_comp_eqToHom _ _).symm

/-- **The quotient in the category of partially ordered sets** is the chain of the levels: every
order-preserving map to a partially ordered set that is invariant under the diagonal action factors
uniquely through the level. -/
theorem existsUnique_levelHom_diagonalAction {Q : Type*} [PartialOrder Q]
    (f : TwoPointLevels n →o Q)
    (hf : ∀ g x, f ((act (diagonalAction n) g).obj x) = f x) :
    ∃! f' : Fin n →o Q, ∀ x : TwoPointLevels n, f' x.level = f x := by
  have h {x y : TwoPointLevels n} (hxy : x.level = y.level) : f x = f y := by
    obtain ⟨g, rfl⟩ := sameObjOrbit_diagonalAction_iff.2 hxy
    exact (hf g x).symm
  refine ⟨⟨fun i => f (.of (i, false)), fun i j hij => ?_⟩, fun x => h rfl, fun f' hf' => ?_⟩
  · obtain rfl | hij := hij.eq_or_lt
    · exact le_rfl
    · exact f.monotone (.inr hij)
  · ext i
    exact hf' (.of (i, false))

/-- The functor given by the levels. -/
def levelFunctor (n : ℕ) : TwoPointLevels n ⥤ Fin n :=
  LevelPoset.level_strictMono.monotone.functor

/-- The map from the quotient of the nerve of `P` to the nerve of the chain of the levels, the
quotient of `P` in the category of partially ordered sets. -/
def levelNerveMap (n : ℕ) : orbitSSet (nerveAction (diagonalAction n)) ⟶ nerve (Fin n) :=
  orbitsDesc _ (nerveMap (levelFunctor n)) fun _ => rfl

/-- For at least two levels the map to the nerve of the quotient in the category of partially
ordered sets is not injective on edges. -/
theorem levelNerveMap_not_injective (hn : 2 ≤ n) :
    ¬ Function.Injective ((levelNerveMap n).app (op ⦋1⦌)) := by
  intro h
  let f (c : Bool) : (LevelPoset.of (⟨0, by lia⟩, false) : TwoPointLevels n) ⟶
      .of (⟨1, by lia⟩, c) := homOfLE (.inr (Fin.lt_def.2 Nat.zero_lt_one))
  have h₁ : chainOrbit (diagonalAction n) (ComposableArrows.mk₁ (f false)) =
      chainOrbit (diagonalAction n) (ComposableArrows.mk₁ (f true)) := by
    refine h ?_
    refine functor_poset_ext (K := Fin 2) (P := Fin n)
      (F := ComposableArrows.mk₁ (f false) ⋙ levelFunctor n)
      (F' := ComposableArrows.mk₁ (f true) ⋙ levelFunctor n) fun x => ?_
    fin_cases x <;> rfl
  obtain ⟨g, hg⟩ := chainOrbit_eq_iff.1 h₁
  have h₂ : g false = false :=
    congrArg (fun F : ComposableArrows (TwoPointLevels n) 1 => (F.obj 0).val.2) hg
  have h₃ : g false = true :=
    congrArg (fun F : ComposableArrows (TwoPointLevels n) 1 => (F.obj 1).val.2) hg
  rw [h₂] at h₃
  exact absurd h₃ (by decide)

end Diagonal

/-! ### A poset with five elements -/

section Hourglass

/-- The five elements of the poset: two minimal elements, one element in the middle, and two maximal
elements. -/
inductive HourglassPoint
  /-- The minimal elements. -/
  | low (b : Bool)
  /-- The element in the middle. -/
  | mid
  /-- The maximal elements. -/
  | up (b : Bool)

/-- The level of an element. -/
def HourglassPoint.level : HourglassPoint → Fin 3
  | low _ => 0
  | mid => 1
  | up _ => 2

/-- The map that applies a permutation of `Bool` to the minimal and to the maximal elements and
fixes the element in the middle. -/
def HourglassPoint.map (g : Equiv.Perm Bool) : HourglassPoint → HourglassPoint
  | low b => low (g b)
  | mid => mid
  | up b => up (g b)

/-- The permutation that is given by a permutation of `Bool`, applied to the minimal and to the
maximal elements; the element in the middle is fixed. -/
def hourglassPerm : Equiv.Perm Bool →* Equiv.Perm HourglassPoint where
  toFun g :=
    { toFun := HourglassPoint.map g
      invFun := HourglassPoint.map g.symm
      left_inv := by rintro (b | _ | b) <;> simp [HourglassPoint.map]
      right_inv := by rintro (b | _ | b) <;> simp [HourglassPoint.map] }
  map_one' := by ext (b | _ | b) <;> rfl
  map_mul' g h := by ext (b | _ | b) <;> rfl

/-- The poset with two minimal elements, two maximal elements and one element between them. -/
abbrev Hourglass := LevelPoset HourglassPoint.level

namespace Hourglass

/-- The minimal elements. -/
abbrev low (b : Bool) : Hourglass := .of (.low b)

/-- The element in the middle. -/
abbrev mid : Hourglass := .of .mid

/-- The maximal elements. -/
abbrev up (b : Bool) : Hourglass := .of (.up b)

/-- The arrow from a minimal element to the element in the middle. -/
def lowMid (b : Bool) : low b ⟶ mid := homOfLE (.inr (show (0 : Fin 3) < 1 by decide))

/-- The arrow from the element in the middle to a maximal element. -/
def midUp (b : Bool) : mid ⟶ up b := homOfLE (.inr (show (1 : Fin 3) < 2 by decide))

/-- The maximal chain with the minimal element `b` and the maximal element `c`. -/
def chain (b c : Bool) : ComposableArrows Hourglass 2 := ComposableArrows.mk₂ (lowMid b) (midUp c)

end Hourglass

open Hourglass

/-- **The involution** that interchanges the two minimal and the two maximal elements and fixes the
element in the middle. -/
abbrev hourglassAction : Equiv.Perm Bool →* End (Cat.of Hourglass) :=
  orderAction (levelAction hourglassPerm fun g a => by cases a <;> rfl)

/-- The action on the minimal elements. -/
theorem act_hourglassAction_low (g : Equiv.Perm Bool) (b : Bool) :
    (act hourglassAction g).obj (low b) = low (g b) := rfl

/-- The element in the middle is fixed. -/
theorem act_hourglassAction_mid (g : Equiv.Perm Bool) :
    (act hourglassAction g).obj mid = mid := rfl

/-- The action on the maximal elements. -/
theorem act_hourglassAction_up (g : Equiv.Perm Bool) (b : Bool) :
    (act hourglassAction g).obj (up b) = up (g b) := rfl

/-- The orbits of the objects are the levels. -/
theorem sameObjOrbit_hourglassAction_iff {x y : Hourglass} :
    SameObjOrbit hourglassAction x y ↔ x.level = y.level := by
  constructor
  · rintro ⟨g, rfl⟩
    exact (level_levelAction _ _ g x).symm
  · have h₀₁ : (0 : Fin 3) ≠ 1 := by decide
    have h₀₂ : (0 : Fin 3) ≠ 2 := by decide
    have h₁₂ : (1 : Fin 3) ≠ 2 := by decide
    obtain ⟨b | _ | b⟩ := x <;> obtain ⟨c | _ | c⟩ := y <;> intro h
    · obtain ⟨g, hg, -⟩ := existsUnique_perm_bool b c
      exact ⟨g, by rw [act_hourglassAction_low, hg]⟩
    · exact absurd h h₀₁
    · exact absurd h h₀₂
    · exact absurd h h₀₁.symm
    · exact .refl _
    · exact absurd h h₁₂
    · exact absurd h h₀₂.symm
    · exact absurd h h₁₂.symm
    · obtain ⟨g, hg, -⟩ := existsUnique_perm_bool b c
      exact ⟨g, by rw [act_hourglassAction_up, hg]⟩

/-- The action is not regular: the arrows from the element in the middle to the two maximal elements
lie in the same orbit, and their compositions with an arrow from a minimal element do not. -/
theorem not_conditionR_hourglassAction : ¬ ConditionR hourglassAction := by
  intro h
  obtain ⟨g, hg⟩ := h (lowMid false) (midUp false) (midUp true)
    ⟨Equiv.swap false true, poset_arrow_ext rfl rfl⟩
  have h₁ : low (g false) = low false := congrArg (fun a : Arrow Hourglass => a.left) hg
  have h₂ : up (g false) = up true := congrArg (fun a : Arrow Hourglass => a.right) hg
  simp only [LevelPoset.of.injEq, HourglassPoint.low.injEq, HourglassPoint.up.injEq] at h₁ h₂
  rw [h₁] at h₂
  exact absurd h₂ (by decide)

/-- Arrows with the same source and with targets of the same level have the same class in
the quotient. -/
theorem orbitHomRel_hourglassAction {a b b' : Hourglass} (f : a ⟶ b) (f' : a ⟶ b')
    (h : b.level = b'.level) : OrbitHomRel hourglassAction f f' := by
  by_cases hbb : b = b'
  · subst hbb
    exact Subsingleton.elim f f' ▸ .refl f
  -- The arrows are not identities, so the common source is not a maximal element.
  have hlt : a.level < b.level := by
    refine lt_of_le_of_ne (LevelPoset.level_strictMono.monotone (leOfHom f)) fun hab => hbb ?_
    rw [← LevelPoset.eq_of_le_of_level_eq (leOfHom f) hab,
      ← LevelPoset.eq_of_le_of_level_eq (leOfHom f') (hab.trans h)]
  obtain ⟨g, rfl⟩ := sameObjOrbit_hourglassAction_iff.2 h
  obtain ⟨b | _ | b⟩ := b
  · exact absurd hlt (Fin.not_lt_zero _)
  · exact absurd rfl hbb
  · have ham : a ≤ mid := by
      obtain ⟨c | _ | c⟩ := a
      · exact .inr (show (0 : Fin 3) < 1 by decide)
      · exact le_rfl
      · exact absurd hlt (lt_irrefl _)
    have h₁ : OrbitHomRel hourglassAction (homOfLE ham ≫ midUp b) (homOfLE ham ≫ midUp (g b)) :=
      (OrbitHomRel.refl _).comp (SameArrowOrbit.homRel ⟨g, poset_arrow_ext rfl rfl⟩)
    exact (OrbitHomRel.of_eq (poset_arrow_ext rfl rfl)).trans
      (h₁.trans (.of_eq (poset_arrow_ext rfl rfl)))

/-- The functor given by the levels. -/
def hourglassLevel : Hourglass ⥤ Fin 3 := LevelPoset.level_strictMono.monotone.functor

/-- The functor from the quotient to the chain with three elements. -/
def hourglassDesc : QuotientCat hourglassAction ⥤ Fin 3 :=
  quotientDesc hourglassLevel fun g => functor_poset_ext fun x => level_levelAction _ _ g x

/-- The functor to the chain maps the class of an element to its level. -/
theorem hourglassDesc_obj (x : Hourglass) :
    hourglassDesc.obj ((quotientπ hourglassAction).obj x) = x.level := rfl

/-- **The quotient is a chain with three elements.** -/
instance isIso_hourglassDesc : hourglassDesc.IsIso where
  faithful := ⟨fun {X Y} p q _ => by
    obtain ⟨x, rfl⟩ := quotientπ_obj_surjective X
    obtain ⟨y, f, hf⟩ := exists_quotientπ_map_of_left (x := x) (Arrow.mk p) rfl
    obtain ⟨y', f', hf'⟩ := exists_quotientπ_map_of_left (x := x) (Arrow.mk q) rfl
    refine Arrow.mk_injective _ _ ?_
    rw [hf, hf']
    refine quotientπ_map_eq_iff.2 (orbitHomRel_hourglassAction f f' ?_)
    exact sameObjOrbit_hourglassAction_iff.1 (quotientπ_obj_eq_iff.1
      ((congrArg (fun a : Arrow (QuotientCat _) => a.right) hf).symm.trans
        (congrArg (fun a : Arrow (QuotientCat _) => a.right) hf')))⟩
  full := ⟨fun {X Y} p => by
    obtain ⟨x, rfl⟩ := quotientπ_obj_surjective X
    obtain ⟨y, rfl⟩ := quotientπ_obj_surjective Y
    refine ⟨?_, Subsingleton.elim _ _⟩
    by_cases h : x.level = y.level
    · exact eqToHom (quotientπ_obj_eq_iff.2 (sameObjOrbit_hourglassAction_iff.2 h))
    · exact (quotientπ _).map (homOfLE (.inr (lt_of_le_of_ne (leOfHom p) h)))⟩
  bijective_obj := by
    constructor
    · intro X Y h
      obtain ⟨x, rfl⟩ := quotientπ_obj_surjective X
      obtain ⟨y, rfl⟩ := quotientπ_obj_surjective Y
      exact quotientπ_obj_eq_iff.2 (sameObjOrbit_hourglassAction_iff.2 h)
    · intro i
      fin_cases i
      · exact ⟨QuotientCat.mk _ (low false), rfl⟩
      · exact ⟨QuotientCat.mk _ mid, rfl⟩
      · exact ⟨QuotientCat.mk _ (up false), rfl⟩

open scoped Simplicial

/-- Two maximal chains lie in the same orbit if and only if both or none of them consist of elements
with the same index. -/
theorem chainOrbit_hourglassChain_eq_iff {b c b' c' : Bool} :
    chainOrbit hourglassAction (Hourglass.chain b c) =
      chainOrbit hourglassAction (Hourglass.chain b' c') ↔ (b = c ↔ b' = c') := by
  have key : ∀ b c b' c' : Bool,
      (∃ g : Equiv.Perm Bool, g b = b' ∧ g c = c') ↔ (b = c ↔ b' = c') := by decide
  rw [chainOrbit_eq_iff, ← key]
  refine exists_congr fun g => ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
  · have h₁ : low (g b) = low b' :=
      congrArg (fun F : ComposableArrows Hourglass 2 => F.obj 0) h
    have h₂ : up (g c) = up c' :=
      congrArg (fun F : ComposableArrows Hourglass 2 => F.obj 2) h
    simp only [LevelPoset.of.injEq, HourglassPoint.low.injEq, HourglassPoint.up.injEq] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · subst h h'
    refine functor_poset_ext (K := Fin 3) (P := Hourglass)
      (F := Hourglass.chain b c ⋙ act hourglassAction g)
      (F' := Hourglass.chain (g b) (g c)) fun x => ?_
    fin_cases x <;> rfl

/-- The nondegenerate simplices of dimension two of the nerve are the chains
`low b < mid < up c`. -/
theorem mem_nonDegenerate_hourglass_iff {s : (nerve Hourglass) _⦋2⦌} :
    s ∈ (nerve Hourglass).nonDegenerate 2 ↔ ∃ b c, s = Hourglass.chain b c := by
  rw [mem_nonDegenerate_iff_injective]
  constructor
  · intro h
    have h₀₁ : (s.obj 0).level < (s.obj 1).level := LevelPoset.lt_iff.1
      (lt_of_le_of_ne (s.monotone (by decide)) (h.ne (by decide)))
    have h₁₂ : (s.obj 1).level < (s.obj 2).level := LevelPoset.lt_iff.1
      (lt_of_le_of_ne (s.monotone (by decide)) (h.ne (by decide)))
    have h₂ := (s.obj 2).level.isLt
    rw [Fin.lt_def] at h₀₁ h₁₂
    have e₀ : (s.obj 0).level = (0 : Fin 3) := Fin.ext (by simp only [Fin.val_zero]; lia)
    have e₁ : (s.obj 1).level = (1 : Fin 3) := Fin.ext (by simp only [Fin.val_one]; lia)
    have e₂ : (s.obj 2).level = (2 : Fin 3) := Fin.ext (by simp only [Fin.val_two]; lia)
    obtain ⟨b, hb⟩ : ∃ b, s.obj 0 = low b := by
      revert e₀
      generalize s.obj 0 = x
      obtain ⟨b | _ | b⟩ := x
      · exact fun _ => ⟨b, rfl⟩
      · exact fun h => absurd (show (1 : Fin 3) = 0 from h) (by decide)
      · exact fun h => absurd (show (2 : Fin 3) = 0 from h) (by decide)
    have hm : s.obj 1 = mid := by
      revert e₁
      generalize s.obj 1 = x
      obtain ⟨b | _ | b⟩ := x
      · exact fun h => absurd (show (0 : Fin 3) = 1 from h) (by decide)
      · exact fun _ => rfl
      · exact fun h => absurd (show (2 : Fin 3) = 1 from h) (by decide)
    obtain ⟨c, hc⟩ : ∃ c, s.obj 2 = up c := by
      revert e₂
      generalize s.obj 2 = x
      obtain ⟨b | _ | b⟩ := x
      · exact fun h => absurd (show (0 : Fin 3) = 2 from h) (by decide)
      · exact fun h => absurd (show (1 : Fin 3) = 2 from h) (by decide)
      · exact fun _ => ⟨b, rfl⟩
    refine ⟨b, c, functor_poset_ext (K := Fin 3) (P := Hourglass) fun x => ?_⟩
    fin_cases x
    · exact hb
    · exact hm
    · exact hc
  · rintro ⟨b, c, rfl⟩
    refine Function.Injective.of_comp (f := LevelPoset.level) ?_
    have : LevelPoset.level ∘ (Hourglass.chain b c).obj = (id : Fin 3 → Fin 3) := by
      funext x
      fin_cases x <;> rfl
    rw [this]
    exact Function.injective_id

/-- **The quotient of the nerve has two nondegenerate simplices of dimension two**, the orbits of
the chains `low false < mid < up false` and `low false < mid < up true`. -/
theorem nonDegenerate_two_hourglass : (orbitSSet (nerveAction hourglassAction)).nonDegenerate 2 =
      {chainOrbit hourglassAction (Hourglass.chain false false),
        chainOrbit hourglassAction (Hourglass.chain false true)} ∧
    chainOrbit hourglassAction (Hourglass.chain false false) ≠
      chainOrbit hourglassAction (Hourglass.chain false true) := by
  refine ⟨Set.ext fun x => ?_, fun h => absurd (chainOrbit_hourglassChain_eq_iff.1 h) (by decide)⟩
  obtain ⟨s, rfl⟩ := chainOrbit_surjective hourglassAction x
  have h₁ : chainOrbit hourglassAction s ∈
      (orbitSSet (nerveAction hourglassAction)).nonDegenerate 2 ↔
        s ∈ (nerve Hourglass).nonDegenerate 2 :=
    orbitsπ_mem_nonDegenerate_iff (X := nerve Hourglass) (nerveAction hourglassAction) (n := 2) s
  refine h₁.trans (mem_nonDegenerate_hourglass_iff.trans ?_)
  have key : ∀ b c : Bool, (b = c ↔ false = false) ∨ (b = c ↔ false = true) := by decide
  constructor
  · rintro ⟨b, c, rfl⟩
    exact (key b c).imp chainOrbit_hourglassChain_eq_iff.2 chainOrbit_hourglassChain_eq_iff.2
  · refine fun h => mem_nonDegenerate_hourglass_iff.1 (h₁.1 ?_)
    rcases h with h | h <;> rw [h] <;>
      exact (orbitsπ_mem_nonDegenerate_iff (X := nerve Hourglass) (nerveAction hourglassAction)
        (n := 2) _).2 (mem_nonDegenerate_hourglass_iff.2 ⟨_, _, rfl⟩)

/-- **All maximal chains have the same image** in the nerve of the quotient. In particular the two
nondegenerate simplices of dimension two have the same image. -/
theorem quotientNerveMap_hourglass (b c b' c' : Bool) :
    (quotientNerveMap hourglassAction).app (op ⦋2⦌)
        (chainOrbit hourglassAction (Hourglass.chain b c)) =
      (quotientNerveMap hourglassAction).app (op ⦋2⦌)
        (chainOrbit hourglassAction (Hourglass.chain b' c')) := by
  refine chain_ext (C := QuotientCat hourglassAction) fun i => ?_
  rw [chainArrow_quotientNerveMap, chainArrow_quotientNerveMap]
  refine quotientπ_map_eq_iff.2 (SameArrowOrbit.homRel ?_)
  fin_cases i
  · obtain ⟨g, hg, -⟩ := existsUnique_perm_bool b b'
    exact ⟨g, poset_arrow_ext (congrArg low hg) rfl⟩
  · obtain ⟨g, hg, -⟩ := existsUnique_perm_bool c c'
    exact ⟨g, poset_arrow_ext rfl (congrArg up hg)⟩

/-- The canonical map `Δ(P)/G ⟶ Δ(P/G)` is not an isomorphism. -/
theorem not_isIso_quotientNerveMap_hourglass : ¬ IsIso (quotientNerveMap hourglassAction) := by
  rw [isIso_quotientNerveMap_iff]
  exact fun h => not_conditionR_hourglassAction ((conditionC1_iff_conditionC2 _).2 h).conditionR

end Hourglass

/-! ### The translations of the integers -/

/-- The action of the integers on themselves by translations. -/
abbrev translationAction : Multiplicative ℤ →* End (Cat.of ℤ) :=
  orderAction
    { toFun := fun g => OrderIso.addLeft g.toAdd
      map_one' := by
        ext x
        exact zero_add x
      map_mul' := fun g h => by
        ext x
        exact add_assoc _ _ _ }

/-- **The quotient of an acyclic category by an infinite group need not be acyclic**: the quotient of
the partially ordered set of the integers by the group of the translations is not acyclic. -/
theorem not_isAcyclicCat_quotientCat_translationAction :
    ¬ IsAcyclicCat (QuotientCat translationAction) := by
  rw [isAcyclicCat_quotientCat_iff]
  intro h
  have h₁ := h (g := Multiplicative.ofAdd 1) (x := (0 : ℤ)) (homOfLE (show (0 : ℤ) ≤ 1 + 0 by simp))
  exact absurd (show (1 : ℤ) + 0 = 0 from h₁) (by simp)

end TopComb.AcyclicCat
