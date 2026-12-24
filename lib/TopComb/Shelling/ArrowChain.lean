module

public import TopComb.AcyclicCat.Defs
public import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card

/-!
# Chains of arrows in an acyclic category

An `ArrowChain x z` is a composable sequence `x ⟶ y₁ ⟶ ⋯ ⟶ z` of arrows between different objects.
It is *saturated* if all arrows are indecomposable; for a poset these are the maximal chains of the
interval `[x, z]`. The arrow `c.comp : x ⟶ z` is the composition. A chain `c` *refines* a chain `p`
with the same ends if `p` arises from `c` by composing blocks of successive arrows.

These chains are used for lexicographic shellability, in
`TopComb.Shelling.Labeling` and `TopComb.Shelling.Lexicographic`.

## Main results

* `ArrowChain.exists_isSaturated`: in a finite acyclic category every arrow between different
  objects is the composition of a saturated chain; `ArrowChain.exists_refines` for chains.
* `ArrowChain.Refines.eq_of_objs`: coarsenings of one chain with the same objects are equal.
* `ArrowChain.Refines.exchange`: two successive arrows of `c` may be replaced by any chain with the
  same composition, if their common object is not an object of `p`.
* `ArrowChain.exists_first_difference`: two different refinements of `p` first differ between two
  successive objects of `p`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.2.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C]

/-- A composable sequence of arrows from `x` to `z`, each of them between different objects. In an
acyclic category this means that none of the arrows is an identity. -/
inductive ArrowChain : C → C → Type (max u v)
  /-- The empty sequence. -/
  | nil (x : C) : ArrowChain x x
  /-- An arrow followed by a sequence. -/
  | cons {x y z : C} (f : x ⟶ y) (hf : x ≠ y) (c : ArrowChain y z) : ArrowChain x z

namespace ArrowChain

variable {x y z w : C}

/-- The composition of the arrows of a chain. -/
def comp : {x z : C} → ArrowChain x z → (x ⟶ z)
  | _, _, nil x => 𝟙 x
  | _, _, cons f _ c => f ≫ c.comp

/-- The number of arrows of a chain. -/
def length : {x z : C} → ArrowChain x z → ℕ
  | _, _, nil _ => 0
  | _, _, cons _ _ c => c.length + 1

/-- The targets of the arrows of a chain, in the given order. The first object of the chain is not
included. -/
def objs : {x z : C} → ArrowChain x z → List C
  | _, _, nil _ => []
  | _, _, cons (y := y) _ _ c => y :: c.objs

/-- The concatenation of two chains. -/
def append : {x y z : C} → ArrowChain x y → ArrowChain y z → ArrowChain x z
  | _, _, _, nil _, d => d
  | _, _, _, cons f hf c, d => cons f hf (c.append d)

instance : HAppend (ArrowChain x y) (ArrowChain y z) (ArrowChain x z) := ⟨append⟩

/-- The chain that consists of one arrow. -/
def single (f : x ⟶ y) (hf : x ≠ y) : ArrowChain x y := cons f hf (nil y)

/-- A chain is **saturated** if its arrows are indecomposable. In a poset this means that each
element is covered by the next one. -/
def IsSaturated : {x z : C} → ArrowChain x z → Prop
  | _, _, nil _ => True
  | _, _, cons f _ c => Indecomposable f ∧ c.IsSaturated

@[simp] theorem comp_nil : (nil x).comp = 𝟙 x := rfl
@[simp] theorem comp_cons (f : x ⟶ y) (hf : x ≠ y) (c : ArrowChain y z) :
    (cons f hf c).comp = f ≫ c.comp := rfl
@[simp] theorem length_nil : (nil x).length = 0 := rfl
@[simp] theorem length_cons (f : x ⟶ y) (hf : x ≠ y) (c : ArrowChain y z) :
    (cons f hf c).length = c.length + 1 := rfl
@[simp] theorem objs_nil : (nil x).objs = [] := rfl
@[simp] theorem objs_cons (f : x ⟶ y) (hf : x ≠ y) (c : ArrowChain y z) :
    (cons f hf c).objs = y :: c.objs := rfl
@[simp] theorem nil_append (d : ArrowChain x y) : nil x ++ d = d := rfl
@[simp] theorem cons_append (f : x ⟶ y) (hf : x ≠ y) (c : ArrowChain y z) (d : ArrowChain z w) :
    cons f hf c ++ d = cons f hf (c ++ d) := rfl
@[simp] theorem isSaturated_nil : (nil x).IsSaturated := trivial
@[simp] theorem isSaturated_cons {f : x ⟶ y} {hf : x ≠ y} {c : ArrowChain y z} :
    (cons f hf c).IsSaturated ↔ Indecomposable f ∧ c.IsSaturated := Iff.rfl

@[simp]
theorem append_nil (c : ArrowChain x y) : c ++ nil y = c := by
  induction c with
  | nil => rfl
  | cons f hf c ih => rw [cons_append, ih]

theorem append_assoc (c : ArrowChain x y) (d : ArrowChain y z) (e : ArrowChain z w) :
    c ++ d ++ e = c ++ (d ++ e) := by
  induction c with
  | nil => rfl
  | cons f hf c ih => rw [cons_append, cons_append, cons_append, ih]

@[simp]
theorem comp_append (c : ArrowChain x y) (d : ArrowChain y z) :
    (c ++ d).comp = c.comp ≫ d.comp := by
  induction c with
  | nil => rw [nil_append, comp_nil, Category.id_comp]
  | cons f hf c ih => rw [cons_append, comp_cons, comp_cons, ih, Category.assoc]

@[simp]
theorem length_append (c : ArrowChain x y) (d : ArrowChain y z) :
    (c ++ d).length = c.length + d.length := by
  induction c with
  | nil => rw [nil_append, length_nil, zero_add]
  | cons f hf c ih => rw [cons_append, length_cons, length_cons, ih, add_right_comm]

@[simp]
theorem objs_append (c : ArrowChain x y) (d : ArrowChain y z) :
    (c ++ d).objs = c.objs ++ d.objs := by
  induction c with
  | nil => rfl
  | cons f hf c ih => rw [cons_append, objs_cons, objs_cons, ih, List.cons_append]

@[simp]
theorem isSaturated_append {c : ArrowChain x y} {d : ArrowChain y z} :
    (c ++ d).IsSaturated ↔ c.IsSaturated ∧ d.IsSaturated := by
  induction c with
  | nil => exact (iff_of_eq (true_and _)).symm
  | cons f hf c ih => rw [cons_append, isSaturated_cons, isSaturated_cons, ih, and_assoc]

theorem length_objs (c : ArrowChain x y) : c.objs.length = c.length := by
  induction c with
  | nil => rfl
  | cons f hf c ih => rw [objs_cons, List.length_cons, ih, length_cons]

theorem length_eq_zero (h : x ≠ y) (c : ArrowChain x y) : c.length ≠ 0 := by
  cases c with
  | nil => exact (h rfl).elim
  | cons f hf c => exact Nat.succ_ne_zero _

/-- The last object of a nonempty chain is one of its objects. -/
theorem mem_objs_of_ne (h : x ≠ y) (c : ArrowChain x y) : y ∈ c.objs := by
  induction c with
  | nil => exact (h rfl).elim
  | @cons x y' y f hf c ih =>
    by_cases h' : y' = y
    · exact List.mem_cons.mpr (Or.inl h'.symm)
    · exact List.mem_cons.mpr (Or.inr (ih h'))

/-- Decomposition of a chain at one of its objects. -/
theorem exists_eq_append {c : ArrowChain x z} (hy : y ∈ c.objs) :
    ∃ (a : ArrowChain x y) (b : ArrowChain y z), c = a ++ b := by
  induction c with
  | nil => exact (List.not_mem_nil hy).elim
  | @cons x y' z f hf c ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨single f hf, c, rfl⟩
    · obtain ⟨a, b, rfl⟩ := ih hy
      exact ⟨cons f hf a, b, rfl⟩

/-- **Two decompositions of a chain.** One of the first parts is a beginning of the other one. -/
theorem append_eq_append {y' : C} {a : ArrowChain x y} {b : ArrowChain y z} {a' : ArrowChain x y'}
    {b' : ArrowChain y' z} (h : a ++ b = a' ++ b') :
    (∃ e : ArrowChain y y', a' = a ++ e ∧ b = e ++ b') ∨
      ∃ e : ArrowChain y' y, a = a' ++ e ∧ b' = e ++ b := by
  induction a with
  | nil => exact Or.inl ⟨a', rfl, h⟩
  | @cons x x₁ y f hf a ih =>
    cases a' with
    | nil => exact Or.inr ⟨cons f hf a, rfl, h.symm⟩
    | @cons _ x₂ _ f' hf' a' =>
      rw [cons_append, cons_append] at h
      obtain ⟨rfl, hf, h'⟩ := cons.inj h
      obtain rfl := eq_of_heq hf
      rcases ih (eq_of_heq h') with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact Or.inl ⟨e, rfl, rfl⟩
      · exact Or.inr ⟨e, rfl, rfl⟩

section Acyclic

variable [IsAcyclicCat C]

/-- A chain with equal ends is empty. -/
theorem eq_nil (c : ArrowChain x x) : c = nil x := by
  cases c with
  | nil => rfl
  | cons f hf c => exact (hf (IsAcyclicCat.obj_eq f c.comp)).elim

/-- The first object of a chain does not occur again. -/
theorem notMem_objs (c : ArrowChain x y) : x ∉ c.objs := fun h => by
  cases c with
  | nil => exact List.not_mem_nil h
  | cons f hf c =>
    rcases List.mem_cons.mp h with h | h
    · exact hf h
    · obtain ⟨a, -, -⟩ := exists_eq_append h
      exact hf (IsAcyclicCat.obj_eq f a.comp)

theorem ne_of_mem_objs {c : ArrowChain x y} (h : z ∈ c.objs) : z ≠ x := by
  rintro rfl
  exact c.notMem_objs h

/-- The last object of a chain does not occur before the end. -/
theorem ne_of_mem_objs_append {a : ArrowChain x y} {b : ArrowChain y z} (hb : y ≠ z)
    (h : w ∈ a.objs) : w ≠ z := by
  rintro rfl
  obtain ⟨-, e, -⟩ := exists_eq_append h
  exact hb (IsAcyclicCat.obj_eq b.comp e.comp)

/-- Decompositions of a chain at the same object are equal. -/
theorem append_inj {a a' : ArrowChain x y} {b b' : ArrowChain y z} (h : a ++ b = a' ++ b') :
    a = a' ∧ b = b' := by
  rcases append_eq_append h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
    rw [e.eq_nil, append_nil, nil_append] <;> exact ⟨rfl, rfl⟩

/-- The only chain with an indecomposable composition `f` is the one that consists of `f`. -/
theorem eq_single_of_indecomposable {f : x ⟶ y} (hf : Indecomposable f) (h : x ≠ y)
    {c : ArrowChain x y} (hc : c.comp = f) : c = single f h := by
  cases c with
  | nil => exact (h rfl).elim
  | @cons _ y' _ g hg c =>
    rcases hf.2 g c.comp hc with h' | h'
    · exact (hg ((identities_iff _).mp h')).elim
    · obtain rfl := (identities_iff _).mp h'
      obtain rfl := c.eq_nil
      obtain rfl : g = f := (Category.comp_id g).symm.trans hc
      rfl

theorem _root_.TopComb.AcyclicCat.Indecomposable.ne {f : x ⟶ y} (hf : Indecomposable f) : x ≠ y :=
  fun h => hf.1 ((identities_iff _).mpr h)

/-- The objects of a chain are pairwise different. -/
theorem nodup_objs (c : ArrowChain x y) : c.objs.Nodup := by
  induction c with
  | nil => exact List.nodup_nil
  | cons f hf c ih => exact List.nodup_cons.mpr ⟨c.notMem_objs, ih⟩

omit [IsAcyclicCat C] in
theorem finite_length_eq [Finite C] [∀ x y : C, Finite (x ⟶ y)] (n : ℕ) (x z : C) :
    Finite {c : ArrowChain x z // c.length = n} := by
  induction n generalizing x with
  | zero =>
    refine @Finite.of_subsingleton _ ⟨fun ⟨c, hc⟩ ⟨d, hd⟩ => Subtype.ext ?_⟩
    cases c with
    | cons f hf c => exact absurd hc (Nat.succ_ne_zero _)
    | nil =>
      cases d with
      | nil => rfl
      | cons f hf d => exact absurd hd (Nat.succ_ne_zero _)
  | succ n ih =>
    have := ih
    refine .of_surjective (α := Σ y : C, {_f : x ⟶ y // x ≠ y} ×
      {c : ArrowChain y z // c.length = n})
      (fun p => ⟨cons p.2.1.1 p.2.1.2 p.2.2.1, congrArg (· + 1) p.2.2.2⟩) ?_
    rintro ⟨c, hc⟩
    cases c with
    | nil => exact absurd hc (Nat.succ_ne_zero _).symm
    | cons f hf c => exact ⟨⟨_, ⟨f, hf⟩, ⟨c, Nat.succ_injective hc⟩⟩, rfl⟩

/-- A finite acyclic category has only finitely many chains between two objects. -/
instance [Finite C] [∀ x y : C, Finite (x ⟶ y)] (x z : C) : Finite (ArrowChain x z) := by
  have := Fintype.ofFinite C
  have := fun n => finite_length_eq (C := C) n x z
  refine .of_surjective (α := Σ n : Fin (Fintype.card C + 1), {c : ArrowChain x z // c.length = n})
    (fun p => p.2.1) fun c => ⟨⟨⟨c.length, ?_⟩, c, rfl⟩, rfl⟩
  rw [← length_objs, Nat.lt_succ_iff]
  exact c.nodup_objs.length_le_card

/-- In a finite acyclic category every arrow is the composition of a saturated chain. -/
theorem exists_isSaturated [Finite C] (f : x ⟶ y) :
    ∃ c : ArrowChain x y, c.IsSaturated ∧ c.comp = f := by
  classical
  -- induction on the number of objects between `x` and `y`
  let S (x y : C) : Set C := {z | Nonempty (x ⟶ z) ∧ Nonempty (z ⟶ y)}
  suffices H : ∀ (n : ℕ) (x y : C) (f : x ⟶ y), (S x y).ncard = n →
      ∃ c : ArrowChain x y, c.IsSaturated ∧ c.comp = f from H _ x y f rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y f hn
    by_cases hxy : x = y
    · subst hxy
      exact ⟨nil x, trivial, (IsAcyclicCat.end_eq_id f).symm⟩
    by_cases hf : Indecomposable f
    · exact ⟨single f hxy, ⟨hf, trivial⟩, Category.comp_id f⟩
    simp only [Indecomposable, identities_iff, not_and, not_forall, not_or] at hf
    obtain ⟨z, g, h, rfl, hxz, hzy⟩ := hf hxy
    have h₁ : S x z ⊂ S x y := by
      refine ⟨fun w hw => ⟨hw.1, hw.2.map (· ≫ h)⟩, fun hsub => ?_⟩
      obtain ⟨-, ⟨k⟩⟩ := hsub ⟨⟨g ≫ h⟩, ⟨𝟙 y⟩⟩
      exact hzy (IsAcyclicCat.obj_eq h k)
    have h₂ : S z y ⊂ S x y := by
      refine ⟨fun w hw => ⟨hw.1.map (g ≫ ·), hw.2⟩, fun hsub => ?_⟩
      obtain ⟨⟨k⟩, -⟩ := hsub ⟨⟨𝟙 x⟩, ⟨g ≫ h⟩⟩
      exact hxz (IsAcyclicCat.obj_eq g k)
    obtain ⟨c, hc, rfl⟩ := ih _ (hn ▸ Set.ncard_lt_ncard h₁) x z g rfl
    obtain ⟨d, hd, rfl⟩ := ih _ (hn ▸ Set.ncard_lt_ncard h₂) z y h rfl
    exact ⟨c ++ d, isSaturated_append.mpr ⟨hc, hd⟩, comp_append c d⟩

end Acyclic

/-! ### Refinements -/

/-- The relation `Refines` with the arguments in the opposite order: `p` is a coarsening of `c`. -/
def IsCoarsening : {x z : C} → ArrowChain x z → ArrowChain x z → Prop
  | _, _, nil x, c => c = nil x
  | x, z, cons (y := y) f _ p, c => ∃ (a : ArrowChain x y) (b : ArrowChain y z),
      c = a ++ b ∧ a.comp = f ∧ p.IsCoarsening b

/-- The chain `c` **refines** the chain `p`: it is the concatenation of chains whose compositions
are the arrows of `p`. -/
def Refines (c p : ArrowChain x z) : Prop := p.IsCoarsening c

@[simp]
theorem refines_nil {c : ArrowChain x x} : c.Refines (nil x) ↔ c = nil x := Iff.rfl

theorem refines_cons {c : ArrowChain x z} {f : x ⟶ y} {hf : x ≠ y} {p : ArrowChain y z} :
    c.Refines (cons f hf p) ↔ ∃ (a : ArrowChain x y) (b : ArrowChain y z),
      c = a ++ b ∧ a.comp = f ∧ b.Refines p := Iff.rfl

theorem refines_single {c : ArrowChain x y} {f : x ⟶ y} {hf : x ≠ y} :
    c.Refines (single f hf) ↔ c.comp = f := by
  rw [single, refines_cons]
  constructor
  · rintro ⟨a, b, rfl, rfl, h⟩
    rw [refines_nil.mp h, append_nil]
  · intro h
    exact ⟨c, nil y, (append_nil c).symm, h, refines_nil.mpr rfl⟩

theorem Refines.append {c p : ArrowChain x y} {d q : ArrowChain y z} (h : c.Refines p)
    (h' : d.Refines q) : (c ++ d).Refines (p ++ q) := by
  induction p with
  | nil => rwa [refines_nil.mp h, nil_append, nil_append]
  | cons f hf p ih =>
    obtain ⟨a, b, rfl, hf', hb⟩ := refines_cons.mp h
    exact refines_cons.mpr ⟨a, b ++ d, append_assoc _ _ _, hf', ih hb h'⟩

theorem refines_append {c : ArrowChain x z} {p : ArrowChain x y} {q : ArrowChain y z} :
    c.Refines (p ++ q) ↔ ∃ (a : ArrowChain x y) (b : ArrowChain y z),
      c = a ++ b ∧ a.Refines p ∧ b.Refines q := by
  constructor
  · intro h
    induction p with
    | nil => exact ⟨nil _, c, rfl, refines_nil.mpr rfl, h⟩
    | cons f hf p ih =>
      obtain ⟨a, b, rfl, hf', hb⟩ := refines_cons.mp h
      obtain ⟨a', b', rfl, ha', hb'⟩ := ih hb
      exact ⟨a ++ a', b', (append_assoc _ _ _).symm, refines_cons.mpr ⟨a, a', rfl, hf', ha'⟩, hb'⟩
  · rintro ⟨a, b, rfl, ha, hb⟩
    exact ha.append hb

theorem Refines.refl (c : ArrowChain x y) : c.Refines c := by
  induction c with
  | nil => exact refines_nil.mpr rfl
  | cons f hf c ih => exact refines_cons.mpr ⟨single f hf, c, rfl, Category.comp_id f, ih⟩

theorem Refines.comp_eq {c p : ArrowChain x y} (h : c.Refines p) : c.comp = p.comp := by
  induction p with
  | nil => rw [refines_nil.mp h]
  | cons f hf p ih =>
    obtain ⟨a, b, rfl, rfl, hb⟩ := refines_cons.mp h
    rw [comp_append, comp_cons, ih hb]

/-- The objects of a coarsening are objects of the chain. -/
theorem Refines.objs_subset {c p : ArrowChain x y} (h : c.Refines p) : p.objs ⊆ c.objs := by
  induction p with
  | nil => exact List.nil_subset _
  | cons f hf p ih =>
    obtain ⟨a, b, rfl, -, hb⟩ := refines_cons.mp h
    rw [objs_cons, objs_append]
    exact List.cons_subset.mpr ⟨List.mem_append_left _ (a.mem_objs_of_ne hf),
      fun _ hy => List.mem_append_right _ (ih hb hy)⟩

section Acyclic

variable [IsAcyclicCat C]

/-- Coarsenings of a chain with the same objects are equal. -/
theorem Refines.eq_of_objs {c p q : ArrowChain x z} (hp : c.Refines p) (hq : c.Refines q)
    (h : ∀ y, y ∈ p.objs ↔ y ∈ q.objs) : p = q := by
  induction p with
  | nil => exact q.eq_nil.symm
  | @cons x y z f hf p ih =>
    cases q with
    | nil => exact ((List.not_mem_nil ((h _).mp List.mem_cons_self))).elim
    | @cons _ y' _ g hg q =>
      obtain rfl : y = y' := by
        have h₁ := (h y).mp List.mem_cons_self
        have h₂ := (h y').mpr List.mem_cons_self
        rcases List.mem_cons.mp h₁ with h₁ | h₁
        · exact h₁
        rcases List.mem_cons.mp h₂ with h₂ | h₂
        · exact h₂.symm
        obtain ⟨a, -, -⟩ := exists_eq_append h₁
        obtain ⟨b, -, -⟩ := exists_eq_append h₂
        exact IsAcyclicCat.obj_eq b.comp a.comp
      obtain ⟨a, b, rfl, rfl, hb⟩ := refines_cons.mp hp
      obtain ⟨a', b', hab, rfl, hb'⟩ := refines_cons.mp hq
      obtain ⟨rfl, rfl⟩ := append_inj hab
      rw [ih hb hb' fun w => ?_]
      constructor
      · intro hw
        exact (List.mem_cons.mp ((h w).mp (List.mem_cons_of_mem _ hw))).resolve_left
          (ne_of_mem_objs hw)
      · intro hw
        exact (List.mem_cons.mp ((h w).mpr (List.mem_cons_of_mem _ hw))).resolve_left
          (ne_of_mem_objs hw)

/-- A saturated chain has no refinements other than itself. -/
theorem Refines.eq_of_isSaturated {c p : ArrowChain x y} (h : c.Refines p) (hp : p.IsSaturated) :
    c = p := by
  induction p with
  | nil => exact refines_nil.mp h
  | cons f hf p ih =>
    obtain ⟨a, b, rfl, ha, hb⟩ := refines_cons.mp h
    rw [eq_single_of_indecomposable hp.1 hf ha, ih hb hp.2]
    rfl

/-- In a finite acyclic category every chain is refined by a saturated chain. -/
theorem exists_refines [Finite C] (p : ArrowChain x y) :
    ∃ c : ArrowChain x y, c.IsSaturated ∧ c.Refines p := by
  induction p with
  | nil => exact ⟨nil _, trivial, refines_nil.mpr rfl⟩
  | cons f hf p ih =>
    obtain ⟨a, ha, rfl⟩ := exists_isSaturated f
    obtain ⟨b, hb, hb'⟩ := ih
    exact ⟨a ++ b, isSaturated_append.mpr ⟨ha, hb⟩, refines_cons.mpr ⟨a, b, rfl, rfl, hb'⟩⟩

omit [IsAcyclicCat C] in
/-- **Exchange of two successive arrows.** Let the chain `a, f, g, b` refine `p`, and let the common
object `y` of `f` and `g` be no object of `p`. If `f` and `g` are replaced by a chain with the same
composition, the result refines `p` as well. -/
theorem Refines.exchange {u v : C} {a : ArrowChain x u} {f : u ⟶ y} {hf : u ≠ y} {g : y ⟶ v}
    {hg : y ≠ v} {b : ArrowChain v z} {p : ArrowChain x z}
    (h : (a ++ cons f hf (cons g hg b)).Refines p) (hy : y ∉ p.objs) {c : ArrowChain u v}
    (hc : c.comp = f ≫ g) : (a ++ (c ++ b)).Refines p := by
  induction p with
  | nil =>
    refine absurd (congrArg length (refines_nil.mp h)) ?_
    rw [length_append, length_cons]
    exact Nat.succ_ne_zero _
  | @cons x w z k hk p ih =>
    rw [objs_cons, List.mem_cons, not_or] at hy
    obtain ⟨a', b', hab, rfl, hb'⟩ := refines_cons.mp h
    rcases append_eq_append hab with ⟨e, rfl, he⟩ | ⟨e, rfl, rfl⟩
    · -- the first object of `p` is `u`, or it comes after `u`
      cases e with
      | nil =>
        subst he
        exact refines_cons.mpr ⟨a, _, rfl, by rw [append_nil],
          ih (a := nil _) hb' hy.2⟩
      | cons f' hf' e =>
        obtain ⟨rfl, h⟩ := cons.inj he
        obtain rfl := eq_of_heq h.1
        have h := eq_of_heq h.2
        cases e with
        | nil => exact (hy.1 rfl).elim
        | cons g' hg' e =>
          obtain ⟨rfl, h⟩ := cons.inj h
          obtain rfl := eq_of_heq h.1
          obtain rfl := eq_of_heq h.2
          refine refines_cons.mpr ⟨a ++ (c ++ e), b', ?_, ?_, hb'⟩
          · rw [append_assoc, append_assoc]
            rfl
          · rw [comp_append, comp_append, comp_append, hc, comp_cons, comp_cons, Category.assoc]
    · exact refines_cons.mpr ⟨a', e ++ (c ++ b), append_assoc _ _ _, rfl, ih hb' hy.2⟩

/-- **The first difference.** Let `c ≠ d` be refinements of `p`. Then `c = a, α, r` and
`d = a, β, r'` such that `α ≠ β` have the same composition, and such that no object of `β` except
the last one is an object of `p`. -/
theorem exists_first_difference {c d p : ArrowChain x z} (hc : c.Refines p) (hd : d.Refines p)
    (h : c ≠ d) : ∃ (u v : C) (a : ArrowChain x u) (α β : ArrowChain u v) (r r' : ArrowChain v z),
      c = a ++ (α ++ r) ∧ d = a ++ (β ++ r') ∧ α.comp = β.comp ∧ α ≠ β ∧
      ∀ y ∈ β.objs, y ≠ v → y ∉ p.objs := by
  induction p with
  | nil => exact (h ((refines_nil.mp hc).trans (refines_nil.mp hd).symm)).elim
  | @cons x w z k hk p ih =>
    obtain ⟨a, b, rfl, rfl, hb⟩ := refines_cons.mp hc
    obtain ⟨a', b', rfl, hk', hb'⟩ := refines_cons.mp hd
    by_cases haa : a = a'
    · subst haa
      obtain ⟨u, v, e, α, β, r, r', rfl, rfl, h₁, h₂, h₃⟩ := ih hb hb' fun e => h (e ▸ rfl)
      refine ⟨u, v, a ++ e, α, β, r, r', (append_assoc _ _ _).symm, (append_assoc _ _ _).symm, h₁,
        h₂, fun y hy hyv hy' => ?_⟩
      rcases List.mem_cons.mp hy' with rfl | hy'
      · obtain ⟨β', -, -⟩ := exists_eq_append hy
        exact ne_of_mem_objs hy (IsAcyclicCat.obj_eq e.comp β'.comp)
      · exact h₃ y hy hyv hy'
    · refine ⟨x, w, nil x, a, a', b, b', rfl, rfl, hk'.symm, haa, fun y hy hyw hy' => ?_⟩
      rcases List.mem_cons.mp hy' with rfl | hy'
      · exact hyw rfl
      · obtain ⟨-, e, -⟩ := exists_eq_append hy
        obtain ⟨e', -, -⟩ := exists_eq_append hy'
        exact hyw (IsAcyclicCat.obj_eq e.comp e'.comp)

omit [IsAcyclicCat C] in
/-- An inner object of a chain is the common object of two successive arrows. -/
theorem exists_eq_append_cons_cons {c : ArrowChain x z} (hy : y ∈ c.objs) (hyz : y ≠ z) :
    ∃ (u v : C) (a : ArrowChain x u) (f : u ⟶ y) (hf : u ≠ y) (g : y ⟶ v) (hg : y ≠ v)
      (b : ArrowChain v z), c = a ++ cons f hf (cons g hg b) := by
  induction c with
  | nil => exact (List.not_mem_nil hy).elim
  | @cons x y' z f hf c ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · cases c with
      | nil => exact (hyz rfl).elim
      | cons g hg b => exact ⟨_, _, nil _, f, hf, g, hg, b, rfl⟩
    · obtain ⟨u, v, a, f', hf', g, hg, b, rfl⟩ := ih hy hyz
      exact ⟨u, v, cons f hf a, f', hf', g, hg, b, rfl⟩

end Acyclic

end ArrowChain

end TopComb.AcyclicCat
