module

public import Mathlib.Algebra.Order.Group.End
public import TopComb.AcyclicCat.QuotientDefs
public import TopComb.Trisp.Quotient

/-!
# The nerve of a quotient category and the quotient of the nerve

Let `ρ` be an action of a group `G` on a category `C`. It induces an action on the nerve `Δ(C)`
(`TopComb.AcyclicCat.nerveAction`). The nerve of the projection `C ⥤ C/G` induces the canonical map
`λ : Δ(C)/G ⟶ Δ(C/G)` (`TopComb.AcyclicCat.quotientNerveMap`), which sends the orbit of a chain
`(m₁, …, mₜ)` to the chain `([m₁], …, [mₜ])` of the classes.

## Main statements

* `TopComb.AcyclicCat.quotientNerveMap_surjective`: `λ` is surjective on simplices;
* `TopComb.AcyclicCat.conditionR_iff_injective`: Condition (R) holds if and only if `λ` is injective
  on simplices of dimension at most one;
* `TopComb.AcyclicCat.conditionC1_iff_conditionC2`: Condition (C1) holds if and only if `λ` is
  injective, and then `λ` is an isomorphism (`quotientNerveIso`), and the orbit space of the
  realization of `Δ(C)` is the realization of `Δ(C/G)` (`quotientNerveHomeomorph`);
* `TopComb.AcyclicCat.ConditionSt.conditionC1`: Condition (St) implies Condition (C1);
* `TopComb.AcyclicCat.conditionSR_iff`: Condition (SR) holds if and only if Condition (R) holds and
  there is at most one arrow between two objects of `C/G`.

No finiteness of `C` or `G` is needed for these statements.

**Direction.** In the conditions, `m : x ⟶ y` is an arrow with source `x` and target `y`, and a
chain `(m₁, …, mₜ)` is composable if the target of `mᵢ` is the source of `mᵢ₊₁`. A partially ordered
set `P` is a category with an arrow `x ⟶ y` for `x ≤ y`; in the book the arrows of a poset go in the
other direction.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 14.3.
-/

@[expose] public section

open CategoryTheory Opposite

open scoped Simplicial

universe w v u v' u'

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {G : Type w} [Group G]

/-! ### The arrows of a chain -/

section Chains

/-- The arrow with the number `i` of a chain of arrows. -/
def chainArrow {n : ℕ} (s : ComposableArrows C n) (i : Fin n) : Arrow C :=
  Arrow.mk (s.map (homOfLE i.castSucc_le_succ))

/-- The source of the `i`-th arrow of a chain. -/
@[simp]
theorem chainArrow_left {n : ℕ} (s : ComposableArrows C n) (i : Fin n) :
    (chainArrow s i).left = s.obj i.castSucc := rfl

/-- The target of the `i`-th arrow of a chain. -/
@[simp]
theorem chainArrow_right {n : ℕ} (s : ComposableArrows C n) (i : Fin n) :
    (chainArrow s i).right = s.obj i.succ := rfl

/-- The arrows of the image of a chain under a functor. -/
theorem chainArrow_comp {n : ℕ} (s : ComposableArrows C n) (F : C ⥤ D) (i : Fin n) :
    chainArrow (s ⋙ F) i = F.mapArrow.obj (chainArrow s i) := rfl

/-- The arrows of the image of a chain under a group element. -/
theorem chainArrow_act {n : ℕ} (ρ : G →* End (Cat.of C)) (g : G) (s : ComposableArrows C n)
    (i : Fin n) : chainArrow (s ⋙ act ρ g) i = actArrow ρ g (chainArrow s i) := rfl

/-- Two chains with at least one arrow are equal if their arrows are equal. -/
theorem chain_ext {n : ℕ} {s s' : ComposableArrows C (n + 1)}
    (h : ∀ i, chainArrow s i = chainArrow s' i) : s = s' := by
  refine ComposableArrows.ext (fun i => ?_) fun i hi => ?_
  · induction i using Fin.lastCases with
    | last => exact congrArg (fun a : Arrow C => a.right) (h (Fin.last n))
    | cast i => exact congrArg (fun a : Arrow C => a.left) (h i)
  · obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (h ⟨i, hi⟩)
    exact h

/-- The first arrows of a chain. -/
abbrev chainInit {n : ℕ} (s : ComposableArrows C (n + 1)) : ComposableArrows C n :=
  Fin.castSuccFunctor (n + 1) ⋙ s

/-- The arrows of a chain without its last arrow. -/
theorem chainArrow_chainInit {n : ℕ} (s : ComposableArrows C (n + 1)) (i : Fin n) :
    chainArrow (chainInit s) i = chainArrow s i.castSucc := rfl

/-- The first arrow of a chain that is obtained by adding an arrow at the beginning. -/
@[simp]
theorem chainArrow_precomp_zero {n : ℕ} (s : ComposableArrows C n) {x : C} (f : x ⟶ s.left) :
    chainArrow (s.precomp f) 0 = Arrow.mk f := rfl

/-- The later arrows of a chain that is obtained by adding an arrow at the beginning. -/
@[simp]
theorem chainArrow_precomp_succ {n : ℕ} (s : ComposableArrows C n) {x : C} (f : x ⟶ s.left)
    (i : Fin n) : chainArrow (s.precomp f) i.succ = chainArrow s i := rfl

/-- The projection of a chain with one arrow is determined by the arrow. -/
theorem chain_one_ext {s s' : ComposableArrows C 1} (h : chainArrow s 0 = chainArrow s' 0) :
    s = s' := chain_ext fun i => by
  obtain rfl := Fin.fin_one_eq_zero i
  exact h

end Chains

/-! ### The canonical map -/

section Nerve

variable (ρ : G →* End (Cat.of C))

/-- The action on the nerve `Δ(C)` induced by an action on the category `C`. -/
abbrev nerveAction : G →* End (nerve C) := (nerveFunctor.mapEnd (Cat.of C)).comp ρ

/-- A group element maps the chain `s` to its image under the functor by which it acts. -/
theorem nerveAction_app (g : G) {n : ℕ} (s : ComposableArrows C n) :
    (nerveAction ρ g).asHom.app (op ⦋n⦌) s = s ⋙ act ρ g := rfl

/-- The map of nerves `Δ(C) ⟶ Δ(C/G)` given by the projection. -/
noncomputable def nerveQuotientπ : nerve C ⟶ nerve (QuotientCat ρ) where
  app n := ↾fun s : (nerve C).obj n => (s ⋙ quotientπ ρ : _ ⥤ QuotientCat ρ)
  naturality _ _ _ := rfl

/-- The image of a chain in the nerve of the quotient. -/
theorem nerveQuotientπ_app {n : ℕ} (s : ComposableArrows C n) :
    (nerveQuotientπ ρ).app (op ⦋n⦌) s = s ⋙ quotientπ ρ := rfl

/-- The map of nerves that is given by the projection is invariant. -/
theorem nerveAction_comp_quotientπ (g : G) :
    (nerveAction ρ g).asHom ≫ nerveQuotientπ ρ = nerveQuotientπ ρ := by
  ext n s
  exact congrArg (fun F : C ⥤ QuotientCat ρ => (show _ ⥤ C from s) ⋙ F) (act_comp_quotientπ ρ g)

/-- **The canonical map** `λ : Δ(C)/G ⟶ Δ(C/G)` from the quotient of the nerve to the nerve of the
quotient. It is given by the universal property of the quotient of the nerve. -/
noncomputable def quotientNerveMap : orbitSSet (nerveAction ρ) ⟶ nerve (QuotientCat ρ) :=
  orbitsDesc (nerveAction ρ) (nerveQuotientπ ρ) (nerveAction_comp_quotientπ ρ)

/-- The orbit of a chain `(m₁, …, mₙ)`, as a simplex of `Δ(C)/G`. -/
def chainOrbit {n : ℕ} (s : ComposableArrows C n) : (orbitSSet (nerveAction ρ)) _⦋n⦌ :=
  (orbitsπ (nerveAction ρ)).app (op ⦋n⦌) s

/-- Every simplex of the quotient of the nerve is the orbit of a chain. -/
theorem chainOrbit_surjective {n : ℕ} : Function.Surjective (chainOrbit ρ (n := n)) :=
  orbitsπ_surjective (nerveAction ρ) (op ⦋n⦌)

variable {ρ}

/-- Two chains have the same orbit if and only if a group element maps one to the other. -/
theorem chainOrbit_eq_iff {n : ℕ} {s s' : ComposableArrows C n} :
    chainOrbit ρ s = chainOrbit ρ s' ↔ ∃ g : G, s ⋙ act ρ g = s' := by
  rw [eq_comm]
  exact orbitsπ_eq_iff (nerveAction ρ) (c := op ⦋n⦌)

/-- The canonical map sends the orbit of a chain to the image of the chain. -/
theorem quotientNerveMap_chainOrbit {n : ℕ} (s : ComposableArrows C n) :
    (quotientNerveMap ρ).app (op ⦋n⦌) (chainOrbit ρ s) = s ⋙ quotientπ ρ := rfl

/-- **The formula** `λ(G(n₁, …, nₜ)) = ([n₁], …, [nₜ])`. -/
theorem chainArrow_quotientNerveMap {n : ℕ} (s : ComposableArrows C n) (i : Fin n) :
    chainArrow (C := QuotientCat ρ) ((quotientNerveMap ρ).app (op ⦋n⦌) (chainOrbit ρ s)) i =
      Arrow.mk ((quotientπ ρ).map (chainArrow s i).hom) := rfl

variable (ρ) in
/-- Every chain of `C/G` is the image of a chain of `C`. -/
theorem exists_comp_quotientπ_eq {n : ℕ} (t : ComposableArrows (QuotientCat ρ) n) :
    ∃ s : ComposableArrows C n, s ⋙ quotientπ ρ = t := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := quotientπ_obj_surjective t.left
    exact ⟨ComposableArrows.mk₀ x, ComposableArrows.ext₀ hx⟩
  | succ n ih =>
    obtain ⟨t, x, f, rfl⟩ := t.precomp_surjective
    obtain ⟨s, rfl⟩ := ih t
    obtain ⟨y, k, hk⟩ := exists_quotientπ_map_of_right (y := s.left) (Arrow.mk f) rfl
    refine ⟨s.precomp k, chain_ext fun i => ?_⟩
    induction i using Fin.cases with
    | zero => exact hk.symm
    | succ i => rfl

variable (ρ) in
/-- **The canonical map `λ` is surjective** on the simplices of every dimension. -/
theorem quotientNerveMap_surjective (n : ℕ) :
    Function.Surjective ((quotientNerveMap ρ).app (op ⦋n⦌)) := fun t => by
  obtain ⟨s, hs⟩ := exists_comp_quotientπ_eq ρ (n := n) t
  exact ⟨chainOrbit ρ s, hs⟩

/-- `λ` is injective on the `n`-simplices if and only if two chains of `n` arrows that have the same
image in `C/G` lie in the same orbit. -/
theorem quotientNerveMap_injective_iff {n : ℕ} :
    Function.Injective ((quotientNerveMap ρ).app (op ⦋n⦌)) ↔
      ∀ s s' : ComposableArrows C n, s ⋙ quotientπ ρ = s' ⋙ quotientπ ρ →
        ∃ g : G, s ⋙ act ρ g = s' := by
  constructor
  · intro h s s' hs
    exact chainOrbit_eq_iff.1 (h hs)
  · intro h a b hab
    obtain ⟨s, rfl⟩ := chainOrbit_surjective ρ a
    obtain ⟨s', rfl⟩ := chainOrbit_surjective ρ b
    exact chainOrbit_eq_iff.2 (h s s' hab)

variable (ρ) in
/-- **On vertices the map `λ` is bijective.** -/
theorem quotientNerveMap_bijective_zero :
    Function.Bijective ((quotientNerveMap ρ).app (op ⦋0⦌)) := by
  refine ⟨quotientNerveMap_injective_iff.2 fun s s' h => ?_, quotientNerveMap_surjective ρ 0⟩
  obtain ⟨g, hg⟩ := quotientπ_obj_eq_iff.1
    (congrArg (fun F : ComposableArrows (QuotientCat ρ) 0 => F.obj 0) h)
  exact ⟨g, ComposableArrows.ext₀ hg⟩

/-- `λ` is injective on edges if and only if the morphisms of `C/G` are the orbits of the morphisms
of `C`. -/
theorem quotientNerveMap_injective_one_iff :
    Function.Injective ((quotientNerveMap ρ).app (op ⦋1⦌)) ↔
      ∀ ⦃a b a' b' : C⦄ (f : a ⟶ b) (f' : a' ⟶ b'), OrbitHomRel ρ f f' →
        SameArrowOrbit ρ (Arrow.mk f) (Arrow.mk f') := by
  rw [quotientNerveMap_injective_iff]
  constructor
  · intro h a b a' b' f f' hf
    obtain ⟨g, hg⟩ := h (ComposableArrows.mk₁ f) (ComposableArrows.mk₁ f')
      (chain_one_ext (quotientπ_map_eq_iff.2 hf))
    exact ⟨g, congrArg (fun s : ComposableArrows C 1 => chainArrow s 0) hg⟩
  · intro h s s' hs
    obtain ⟨g, hg⟩ := h (chainArrow s 0).hom (chainArrow s' 0).hom (quotientπ_map_eq_iff.1
      (congrArg (fun F : ComposableArrows (QuotientCat ρ) 1 => chainArrow F 0) hs))
    exact ⟨g, chain_one_ext hg⟩

end Nerve

/-! ### Regular actions -/

section Regular

variable (ρ : G →* End (Cat.of C))

/-- **Condition (R)**: if `x` can be composed with `yₐ` and `y_b`, and `yₐ`, `y_b` lie in the same
orbit, then the compositions lie in the same orbit. An action with this condition is called
*regular*. -/
def ConditionR : Prop :=
  ∀ ⦃a b c d : C⦄ (x : a ⟶ b) (ya : b ⟶ c) (yb : b ⟶ d),
    SameArrowOrbit ρ (Arrow.mk ya) (Arrow.mk yb) →
      SameArrowOrbit ρ (Arrow.mk (x ≫ ya)) (Arrow.mk (x ≫ yb))

variable {ρ}

/-- For a regular action the classes of the congruence are the orbits: `[m] = G(m)`. -/
theorem ConditionR.sameArrowOrbit (h : ConditionR ρ) {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
    (hf : OrbitHomRel ρ f f') : SameArrowOrbit ρ (Arrow.mk f) (Arrow.mk f') := by
  induction hf with
  | smul g f => exact ⟨g, rfl⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | @comp a b c a' b' c' f k f' k' _ _ ih ih' =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨hx, hy, hg⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
    -- The first factors are moved to `f'`, and then the condition is applied to the second ones.
    have h₁ : SameArrowOrbit ρ (Arrow.mk (f ≫ k))
        (Arrow.mk (f' ≫ eqToHom hy.symm ≫ (act ρ g).map k)) := by
      refine ⟨g, (Arrow.mk_eq_mk_iff _ _).2 ⟨hx, rfl, ?_⟩⟩
      change (act ρ g).map f = _ at hg
      simp [hg]
    refine h₁.trans (h f' _ k' (SameArrowOrbit.trans ?_ ih'))
    exact SameArrowOrbit.symm ⟨g, (Arrow.arrow_mk_eqToHom_comp _ _).symm⟩

variable (ρ) in
/-- **Condition (R) holds if and only if the canonical map `λ` is injective on edges.** -/
theorem conditionR_iff_injective :
    ConditionR ρ ↔ Function.Injective ((quotientNerveMap ρ).app (op ⦋1⦌)) := by
  rw [quotientNerveMap_injective_one_iff]
  constructor
  · exact fun h _ _ _ _ _ _ hf => h.sameArrowOrbit hf
  · exact fun h _ _ _ _ x _ _ hy => h _ _ ((OrbitHomRel.refl x).comp hy.homRel)

/-- Condition (R) in terms of the 1-skeleton: `λ` is injective on the simplices of dimension at most
one. -/
theorem conditionR_iff_injective_of_le_one :
    ConditionR ρ ↔ ∀ n ≤ 1, Function.Injective ((quotientNerveMap ρ).app (op ⦋n⦌)) := by
  rw [conditionR_iff_injective]
  constructor
  · intro h n hn
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hn
    · exact (quotientNerveMap_bijective_zero ρ).1
    · exact h
  · exact fun h => h 1 le_rfl

end Regular

/-! ### Condition (C) -/

section ConditionC

variable (ρ : G →* End (Cat.of C))

/-- **Condition (C1) for chains of `k + 1` arrows**: if `(m₁, …, mₖ, mₐ)` and `(m₁, …, mₖ, m_b)` are
composable chains and `mₐ`, `m_b` lie in the same orbit, then some group element fixes `m₁, …, mₖ`
and maps `mₐ` to `m_b`. For `k = 0` this is always true. -/
def ConditionC1At (k : ℕ) : Prop :=
  ∀ s s' : ComposableArrows C (k + 1),
    (∀ i : Fin k, chainArrow s i.castSucc = chainArrow s' i.castSucc) →
      SameArrowOrbit ρ (chainArrow s (Fin.last k)) (chainArrow s' (Fin.last k)) →
        ∃ g : G, (∀ i : Fin k, actArrow ρ g (chainArrow s i.castSucc) = chainArrow s i.castSucc) ∧
          actArrow ρ g (chainArrow s (Fin.last k)) = chainArrow s' (Fin.last k)

/-- **Condition (C1)**, for chains of all lengths `t = k + 1 ≥ 2`. -/
def ConditionC1 : Prop := ∀ k, 1 ≤ k → ConditionC1At ρ k

/-- **Condition (C2)**: the canonical map `λ` is injective on simplices. -/
def ConditionC2 : Prop := ∀ n, Function.Injective ((quotientNerveMap ρ).app (op ⦋n⦌))

variable {ρ}

/-- Condition (C1) for chains of `k + 1` arrows, in terms of pairs of chains. -/
theorem conditionC1At_iff {k : ℕ} : ConditionC1At ρ k ↔ ∀ s s' : ComposableArrows C (k + 1),
    (∀ i : Fin k, chainArrow s i.castSucc = chainArrow s' i.castSucc) →
      SameArrowOrbit ρ (chainArrow s (Fin.last k)) (chainArrow s' (Fin.last k)) →
        ∃ g : G, s ⋙ act ρ g = s' := by
  refine forall₂_congr fun s s' => forall₂_congr fun h _ => exists_congr fun g => ?_
  constructor
  · rintro ⟨h₁, h₂⟩
    refine chain_ext fun i => ?_
    induction i using Fin.lastCases with
    | last => exact h₂
    | cast i => exact (h₁ i).trans (h i)
  · rintro rfl
    exact ⟨fun i => (h i).symm, rfl⟩

variable (ρ) in
/-- Condition (C1) holds for chains of one arrow. -/
theorem conditionC1At_zero : ConditionC1At ρ 0 := fun _ _ _ ⟨g, hg⟩ => ⟨g, fun i => i.elim0, hg⟩

/-- Condition (C1) for chains of two arrows implies Condition (R). -/
theorem ConditionC1At.conditionR (h : ConditionC1At ρ 1) : ConditionR ρ := by
  intro a b c d x ya yb hy
  obtain ⟨g, hg⟩ := conditionC1At_iff.1 h (ComposableArrows.mk₂ x ya) (ComposableArrows.mk₂ x yb)
    (fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl) hy
  exact ⟨g, congrArg (fun s : ComposableArrows C 2 =>
    Arrow.mk (s.map (homOfLE (Fin.zero_le 2) : (0 : Fin 3) ⟶ 2))) hg⟩

/-- If the action is regular and Condition (C1) holds for all shorter chains, then the canonical map
is injective on chains of `n + 1` arrows. -/
theorem quotientNerveMap_injective_of_conditionC1At (hR : ConditionR ρ) {n : ℕ}
    (h : ∀ k ≤ n, ConditionC1At ρ k) :
    Function.Injective ((quotientNerveMap ρ).app (op ⦋n + 1⦌)) := by
  rw [quotientNerveMap_injective_iff]
  induction n with
  | zero => exact quotientNerveMap_injective_iff.1 ((conditionR_iff_injective ρ).1 hR)
  | succ n ih =>
    intro s s' hs
    -- A group element for the chains without their last arrows.
    obtain ⟨g, hg⟩ := ih (fun k hk => h k (hk.trans n.le_succ)) (chainInit s) (chainInit s')
      (congrArg (fun F : ComposableArrows (QuotientCat ρ) (n + 2) => chainInit F) hs)
    have hl : SameArrowOrbit ρ (chainArrow s (Fin.last _)) (chainArrow s' (Fin.last _)) :=
      hR.sameArrowOrbit (quotientπ_map_eq_iff.1
        (congrArg (fun F : ComposableArrows (QuotientCat ρ) (n + 2) =>
          chainArrow F (Fin.last _)) hs))
    obtain ⟨k, hk⟩ := conditionC1At_iff.1 (h (n + 1) le_rfl) (s ⋙ act ρ g) s'
      (fun i => congrArg (fun F : ComposableArrows C (n + 1) => chainArrow F i) hg)
      (SameArrowOrbit.trans (SameArrowOrbit.symm ⟨g, rfl⟩) hl)
    refine ⟨k * g, ?_⟩
    rw [act_mul]
    exact hk

/-- If the canonical map is injective on chains of `k + 1` arrows, then Condition (C1) holds for
these chains. -/
theorem conditionC1At_of_injective {k : ℕ}
    (h : Function.Injective ((quotientNerveMap ρ).app (op ⦋k + 1⦌))) : ConditionC1At ρ k := by
  rw [conditionC1At_iff]
  intro s s' hs hl
  refine quotientNerveMap_injective_iff.1 h s s' (chain_ext fun i => ?_)
  induction i using Fin.lastCases with
  | last => exact quotientπ_map_eq_iff.2 hl.homRel
  | cast i => exact congrArg (fun a : Arrow C => Arrow.mk ((quotientπ ρ).map a.hom)) (hs i)

/-- Condition (C1) implies Condition (R). -/
theorem ConditionC1.conditionR (h : ConditionC1 ρ) : ConditionR ρ := (h 1 le_rfl).conditionR

variable (ρ) in
/-- **Condition (C1) holds if and only if the canonical map `λ` is injective.** -/
theorem conditionC1_iff_conditionC2 : ConditionC1 ρ ↔ ConditionC2 ρ := by
  constructor
  · intro h n
    cases n with
    | zero => exact (quotientNerveMap_bijective_zero ρ).1
    | succ n =>
      refine quotientNerveMap_injective_of_conditionC1At h.conditionR fun k _ => ?_
      cases k with
      | zero => exact conditionC1At_zero ρ
      | succ k => exact h _ (Nat.le_add_left 1 k)
  · exact fun h k _ => conditionC1At_of_injective (h _)

/-- **The canonical isomorphism** `Δ(C)/G ≅ Δ(C/G)` of simplicial sets for an action with
Condition (C). -/
noncomputable def quotientNerveIso (h : ConditionC2 ρ) :
    orbitSSet (nerveAction ρ) ≅ nerve (QuotientCat ρ) :=
  have : IsIso (quotientNerveMap ρ) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    exact (isIso_iff_bijective _).2 ⟨h n.unop.len, quotientNerveMap_surjective ρ n.unop.len⟩
  asIso (quotientNerveMap ρ)

/-- The isomorphism is the canonical map. -/
@[simp]
theorem quotientNerveIso_hom (h : ConditionC2 ρ) :
    (quotientNerveIso h).hom = quotientNerveMap ρ := rfl

/-- The canonical map is an isomorphism if and only if it is injective. -/
theorem isIso_quotientNerveMap_iff : IsIso (quotientNerveMap ρ) ↔ ConditionC2 ρ := by
  constructor
  · intro _ n
    exact ((isIso_iff_bijective ((quotientNerveMap ρ).app (op ⦋n⦌))).1 inferInstance).1
  · exact fun h => (quotientNerveIso h).isIso_hom

/-- **The topological and the categorical quotient agree** for an action with Condition (C): the
orbit space of the realization of `Δ(C)` is homeomorphic to the realization of `Δ(C/G)`. -/
noncomputable def quotientNerveHomeomorph (h : ConditionC2 ρ) :
    RealizationOrbits (nerveAction ρ) ≃ₜ |nerve (QuotientCat ρ)| :=
  (orbitsRealizationHomeomorph (nerveAction ρ)).trans
    (TopCat.homeoOfIso (SSet.toTop.mapIso (quotientNerveIso h)))

/-- The homeomorphism sends the orbit of a point to its image under the map given by the projection
to `C/G`. -/
theorem quotientNerveHomeomorph_mk (h : ConditionC2 ρ) (x : |nerve C|) :
    quotientNerveHomeomorph h (Quotient.mk _ x) = SSet.toTop.map (nerveQuotientπ ρ) x := by
  have h' : orbitsπ (nerveAction ρ) ≫ quotientNerveMap ρ = nerveQuotientπ ρ :=
    orbitsπ_desc _ _ _
  rw [← h', SSet.toTop.map_comp]
  rfl

end ConditionC

/-! ### Condition (St) -/

section ConditionSt

variable (ρ : G →* End (Cat.of C))

/-- The stabilizer of an arrow. -/
def arrowStabilizer (a : Arrow C) : Subgroup G :=
  letI := arrowMulAction ρ
  MulAction.stabilizer G a

variable {ρ}

/-- A group element lies in the stabilizer of an arrow if it fixes the arrow. -/
theorem mem_arrowStabilizer_iff {a : Arrow C} {g : G} :
    g ∈ arrowStabilizer ρ a ↔ actArrow ρ g a = a := Iff.rfl

/-- A group element maps the identity of `x` to the identity of `y` if and only if it maps `x` to
`y`. -/
theorem actArrow_id_eq_iff {x y : C} {g : G} :
    actArrow ρ g (Arrow.mk (𝟙 x)) = Arrow.mk (𝟙 y) ↔ (act ρ g).obj x = y := by
  refine ⟨fun h => congrArg (fun a : Arrow C => a.left) h, ?_⟩
  rintro rfl
  exact actArrow_id ρ g x

/-- The stabilizer of an object, seen as an identity. -/
theorem mem_arrowStabilizer_id_iff {x : C} {g : G} :
    g ∈ arrowStabilizer ρ (Arrow.mk (𝟙 x)) ↔ (act ρ g).obj x = x :=
  mem_arrowStabilizer_iff.trans actArrow_id_eq_iff

/-- The stabilizer of an arrow fixes its source. -/
theorem arrowStabilizer_le_left (a : Arrow C) :
    arrowStabilizer ρ a ≤ arrowStabilizer ρ (Arrow.mk (𝟙 a.left)) := fun _ h =>
  mem_arrowStabilizer_id_iff.2 (congrArg (fun b : Arrow C => b.left) (mem_arrowStabilizer_iff.1 h))

/-- The stabilizer of an arrow fixes its target. -/
theorem arrowStabilizer_le_right (a : Arrow C) :
    arrowStabilizer ρ a ≤ arrowStabilizer ρ (Arrow.mk (𝟙 a.right)) := fun _ h =>
  mem_arrowStabilizer_id_iff.2 (congrArg (fun b : Arrow C => b.right) (mem_arrowStabilizer_iff.1 h))

variable (ρ) in
/-- **The three properties in Condition (St)** for a family of subsets `S m` of `G`, where `m` runs
through the arrows of `C`; the objects are included as identities. -/
structure IsStFamily (S : Arrow C → Set G) : Prop where
  /-- Property (1): the elements of `S m` fix `m`. -/
  subset_stabilizer (m : Arrow C) : S m ⊆ arrowStabilizer ρ m
  /-- Property (2), first inclusion: `S m` is contained in the set of the source of `m`. -/
  subset_left (m : Arrow C) : S m ⊆ S (Arrow.mk (𝟙 m.left))
  /-- Property (2), second inclusion: the set of the source of `m` is contained in `S m'` for every
  arrow `m'` with this object as target. -/
  left_subset (m m' : Arrow C) (h : m'.right = m.left) : S (Arrow.mk (𝟙 m.left)) ⊆ S m'
  /-- Property (3): every image of `m` under an element that fixes the source `x` of `m` is also the
  image of `m` under an element of the set of `x`. -/
  exists_eq (m : Arrow C) (g : G) (hg : (act ρ g).obj m.left = m.left) :
    ∃ s ∈ S (Arrow.mk (𝟙 m.left)), actArrow ρ s m = actArrow ρ g m

variable (ρ) in
/-- **Condition (St)**: there is a family of subsets of `G` with the three properties. -/
def ConditionSt : Prop := ∃ S : Arrow C → Set G, IsStFamily ρ S

/-- Property (3) says that the set `S x` of the source `x` of `m` acts transitively on the
images `g m`, where `g` runs through the stabilizer of `x`: any two of them are related by an
element of the set. -/
theorem IsStFamily.exists_eq_of_mem {S : Arrow C → Set G} (h : IsStFamily ρ S) (m : Arrow C)
    {g g' : G} (hg : (act ρ g).obj m.left = m.left) (hg' : (act ρ g').obj m.left = m.left) :
    ∃ s ∈ S (Arrow.mk (𝟙 m.left)), actArrow ρ s (actArrow ρ g m) = actArrow ρ g' m := by
  have hx : (actArrow ρ g m).left = m.left := hg
  have h₁ : (act ρ (g' * g⁻¹)).obj m.left = m.left := by
    rw [act_mul_obj]
    nth_rw 1 [← hg]
    rw [act_inv_act_obj, hg']
  obtain ⟨s, hs, h₂⟩ := h.exists_eq (actArrow ρ g m) (g' * g⁻¹) (by rw [hx]; exact h₁)
  rw [hx] at hs
  refine ⟨s, hs, h₂.trans ?_⟩
  rw [actArrow_mul, actArrow_inv_actArrow]

/-- The elements of the set of the last object of a chain fix all arrows of the chain. -/
theorem IsStFamily.act_chain {S : Arrow C → Set G} (h : IsStFamily ρ S) {n : ℕ}
    (s : ComposableArrows C n) {g : G} (hg : g ∈ S (Arrow.mk (𝟙 (s.obj (Fin.last n)))))
    (i : Fin n) : actArrow ρ g (chainArrow s i) = chainArrow s i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hl : g ∈ S (chainArrow s (Fin.last n)) := h.left_subset
      (Arrow.mk (𝟙 (s.obj (Fin.last (n + 1))))) (chainArrow s (Fin.last n)) rfl hg
    induction i using Fin.lastCases with
    | last => exact h.subset_stabilizer _ hl
    | cast i => exact ih (chainInit s) (h.subset_left _ hl) i

/-- **Condition (St) implies Condition (C1).** -/
theorem ConditionSt.conditionC1 (h : ConditionSt ρ) : ConditionC1 ρ := by
  obtain ⟨S, h⟩ := h
  intro k _ s s' hs ⟨g, hg⟩
  -- The element `g` fixes the common source of the last arrows.
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
  have h₁ : (chainArrow s (Fin.last (k + 1))).left = (chainArrow s' (Fin.last (k + 1))).left :=
    congrArg (fun a : Arrow C => a.right) (hs (Fin.last k))
  obtain ⟨t, ht, h₂⟩ := h.exists_eq (chainArrow s (Fin.last (k + 1))) g
    ((congrArg (fun a : Arrow C => a.left) hg).trans h₁.symm)
  exact ⟨t, h.act_chain (chainInit s) ht, h₂.trans hg⟩

/-- Condition (St) implies that the canonical map `λ` is injective. -/
theorem ConditionSt.conditionC2 (h : ConditionSt ρ) : ConditionC2 ρ :=
  (conditionC1_iff_conditionC2 ρ).1 h.conditionC1

variable (ρ) in
/-- **The strong Condition (St)**: the stabilizers of the arrows have the three properties. -/
def StrongConditionSt : Prop := IsStFamily ρ fun m => (arrowStabilizer ρ m : Set G)

/-- The strong Condition (St) says that the stabilizer of the target of an arrow is contained in the
stabilizer of the arrow. -/
theorem strongConditionSt_iff : StrongConditionSt ρ ↔
    ∀ m : Arrow C, arrowStabilizer ρ (Arrow.mk (𝟙 m.right)) ≤ arrowStabilizer ρ m := by
  constructor
  · exact fun h m => h.left_subset (Arrow.mk (𝟙 m.right)) m rfl
  · refine fun h => ⟨fun m => subset_rfl, arrowStabilizer_le_left, fun m m' hm => ?_, fun m g hg =>
      ⟨g, mem_arrowStabilizer_id_iff.2 hg, rfl⟩⟩
    rw [← hm]
    exact h m'

/-- The strong Condition (St) implies Condition (St). -/
theorem StrongConditionSt.conditionSt (h : StrongConditionSt ρ) : ConditionSt ρ := ⟨_, h⟩

end ConditionSt

/-! ### Quotients that are partially ordered sets -/

section ConditionSR

variable (ρ : G →* End (Cat.of C))

/-- **Condition (SR)**: two arrows with the same source lie in the same orbit if their targets
do. -/
def ConditionSR : Prop :=
  ∀ ⦃a b c : C⦄ (x : a ⟶ b) (y : a ⟶ c), SameObjOrbit ρ b c →
    SameArrowOrbit ρ (Arrow.mk x) (Arrow.mk y)

/-- Condition (SR) for the opposite category: two arrows with the same target lie in the same orbit
if their sources do. -/
def ConditionSROp : Prop :=
  ∀ ⦃a b c : C⦄ (x : b ⟶ a) (y : c ⟶ a), SameObjOrbit ρ b c →
    SameArrowOrbit ρ (Arrow.mk x) (Arrow.mk y)

variable {ρ}

/-- With Condition (SR), two arrows lie in the same orbit if their sources and their targets do. -/
theorem conditionSR_iff_forall_arrow : ConditionSR ρ ↔ ∀ x y : Arrow C,
    SameObjOrbit ρ x.left y.left → SameObjOrbit ρ x.right y.right → SameArrowOrbit ρ x y := by
  constructor
  · rintro h ⟨a, b, x⟩ ⟨a', c, y⟩ ⟨g, hg⟩ hr
    obtain rfl : (act ρ g).obj a = a' := hg
    exact SameArrowOrbit.trans ⟨g, rfl⟩ (h ((act ρ g).map x) y (SameObjOrbit.trans
      (SameObjOrbit.symm ⟨g, rfl⟩) hr))
  · exact fun h a b c x y hb => h _ _ (.refl a) hb

/-- Condition (SR) for the opposite category is equivalent to Condition (SR). -/
theorem conditionSROp_iff_conditionSR : ConditionSROp ρ ↔ ConditionSR ρ := by
  rw [conditionSR_iff_forall_arrow]
  constructor
  · rintro h ⟨a, b, x⟩ ⟨c, b', y⟩ hl ⟨g, hg⟩
    obtain rfl : (act ρ g).obj b = b' := hg
    exact SameArrowOrbit.trans ⟨g, rfl⟩ (h ((act ρ g).map x) y (SameObjOrbit.trans
      (SameObjOrbit.symm ⟨g, rfl⟩) hl))
  · exact fun h a b c x y hb => h _ _ hb (.refl a)

/-- Condition (SR) implies Condition (R). -/
theorem ConditionSR.conditionR (h : ConditionSR ρ) : ConditionR ρ :=
  fun _ _ _ _ _ _ _ hy => h _ _ hy.right

variable (ρ) in
/-- **Condition (SR) holds if and only if the action is regular and `C/G` has at most one arrow
between any two objects.** If `C/G` is acyclic, the latter means that `C/G` is a partially ordered
set, see `TopComb.AcyclicCat.isIso_toObjects_iff`. -/
theorem conditionSR_iff : ConditionSR ρ ↔ ConditionR ρ ∧ Quiver.IsThin (QuotientCat ρ) := by
  constructor
  · refine fun h => ⟨h.conditionR, fun X Y => ⟨fun p q => ?_⟩⟩
    obtain ⟨a, b, f, hf⟩ := exists_quotientπ_map (Arrow.mk p)
    obtain ⟨c, d, k, hk⟩ := exists_quotientπ_map (Arrow.mk q)
    refine Arrow.mk_injective _ _ ?_
    rw [hf, hk]
    have hl := congrArg (fun a : Arrow (QuotientCat ρ) => a.left) (hf.symm)
    have hl' := congrArg (fun a : Arrow (QuotientCat ρ) => a.left) hk
    have hr := congrArg (fun a : Arrow (QuotientCat ρ) => a.right) (hf.symm)
    have hr' := congrArg (fun a : Arrow (QuotientCat ρ) => a.right) hk
    exact quotientπ_map_eq_iff.2 (conditionSR_iff_forall_arrow.1 h (Arrow.mk f) (Arrow.mk k)
      (quotientπ_obj_eq_iff.1 (hl.trans hl')) (quotientπ_obj_eq_iff.1 (hr.trans hr'))).homRel
  · rintro ⟨hR, hT⟩ a b c x y hbc
    have h : (quotientπ ρ).map x ≫ eqToHom (quotientπ_obj_eq_iff.2 hbc) = (quotientπ ρ).map y :=
      Subsingleton.elim _ _
    refine hR.sameArrowOrbit (quotientπ_map_eq_iff.1 ?_)
    rw [← h, Arrow.arrow_mk_comp_eqToHom]

end ConditionSR

/-! ### Actions on partially ordered sets -/

section Poset

variable {P : Type u} [PartialOrder P]

/-- An action of a group on a partially ordered set by order automorphisms, as an action on the
category given by the partially ordered set. -/
def orderAction (φ : G →* (P ≃o P)) : G →* End (Cat.of P) where
  toFun g := .of (φ g).monotone.functor.toCatHom
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

/-- The action on the objects of the category given by a partially ordered set. -/
@[simp]
theorem act_orderAction_obj (φ : G →* (P ≃o P)) (g : G) (x : P) :
    (act (orderAction φ) g).obj x = φ g x := rfl

/-- The orbits of the objects are the orbits of the elements. -/
theorem sameObjOrbit_orderAction_iff {φ : G →* (P ≃o P)} {x y : P} :
    SameObjOrbit (orderAction φ) x y ↔ ∃ g, φ g x = y := Iff.rfl

/-- Every group action on the category given by a partially ordered set is an action by order
automorphisms. -/
theorem exists_orderAction_eq (ρ : G →* End (Cat.of P)) :
    ∃ φ : G →* (P ≃o P), orderAction φ = ρ := by
  refine ⟨{ toFun := fun g => ⟨⟨(act ρ g).obj, (act ρ g⁻¹).obj, act_inv_act_obj ρ g,
      act_act_inv_obj ρ g⟩, fun {x y} => ⟨fun h => ?_, fun h => (act ρ g).monotone h⟩⟩
            map_one' := ?_, map_mul' := fun g h => ?_ }, ?_⟩
  · have := (act ρ g⁻¹).monotone h
    simpa using this
  · ext x
    exact act_one_obj ρ x
  · ext x
    exact act_mul_obj ρ g h x
  · refine MonoidHom.ext fun g => End.ext (Cat.Hom.ext ?_)
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun x y _ =>
      Subsingleton.elim (α := (act ρ g).obj x ⟶ (act ρ g).obj y) _ _

/-- Arrows of a partially ordered set lie in the same orbit if one group element maps the endpoints
of the first arrow to those of the second one. -/
theorem sameArrowOrbit_poset_iff {ρ : G →* End (Cat.of P)} {x y : Arrow P} :
    SameArrowOrbit ρ x y ↔
      ∃ g, (act ρ g).obj x.left = y.left ∧ (act ρ g).obj x.right = y.right := by
  refine exists_congr fun g => ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · exact Arrow.ext h.1 h.2 (Subsingleton.elim _ _)

/-- **Condition (SRP)** for a group action on a partially ordered set: if `b ≤ a` and `c ≤ a` and
some group element maps `b` to `c`, then some group element fixes `a` and maps `b` to `c`. -/
def ConditionSRP (φ : G →* (P ≃o P)) : Prop :=
  ∀ ⦃a b c : P⦄, b ≤ a → c ≤ a → (∃ g, φ g b = c) → ∃ g, φ g a = a ∧ φ g b = c

/-- Condition (SRP) in terms of stabilizers: for `b ≤ a` the stabilizer of `a` acts transitively on
the elements of the orbit of `b` that lie below `a`. -/
theorem conditionSRP_iff_transitive {φ : G →* (P ≃o P)} : ConditionSRP φ ↔
    ∀ ⦃a b : P⦄, b ≤ a → ∀ g g', φ g b ≤ a → φ g' b ≤ a →
      ∃ h, φ h a = a ∧ φ h (φ g b) = φ g' b := by
  constructor
  · intro h a b _ g g' hg hg'
    refine h hg hg' ⟨g' * g⁻¹, ?_⟩
    rw [map_mul, map_inv]
    exact congrArg (φ g') ((φ g).symm_apply_apply b)
  · rintro h a b c hb hc ⟨g, rfl⟩
    obtain ⟨k, h₁, h₂⟩ := h hb 1 g (by simpa using hb) hc
    exact ⟨k, h₁, by simpa using h₂⟩

/-- **For a partially ordered set, Condition (SR) is Condition (SRP).** -/
theorem conditionSR_orderAction_iff {φ : G →* (P ≃o P)} :
    ConditionSR (orderAction φ) ↔ ConditionSRP φ := by
  rw [← conditionSROp_iff_conditionSR]
  constructor
  · intro h a b c hb hc hbc
    obtain ⟨g, h₁, h₂⟩ := sameArrowOrbit_poset_iff.1 (h (homOfLE hb) (homOfLE hc) hbc)
    exact ⟨g, h₂, h₁⟩
  · intro h a b c x y hbc
    obtain ⟨g, h₁, h₂⟩ := h (leOfHom x) (leOfHom y) hbc
    exact sameArrowOrbit_poset_iff.2 ⟨g, h₂, h₁⟩

end Poset

end TopComb.AcyclicCat
