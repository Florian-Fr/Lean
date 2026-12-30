module

public import TopComb.InitialScaffold.Connected
public import TopComb.InitialScaffold.Image
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Card

/-!
# Minimal initial functors into posets

An image arrow determines its target and, for a strict relation, a component below the
target. These labels distinguish all arrows of a scaffold and occur for every initial
functor. They give the cardinality bounds and characterize the case of equality when
a finite scaffold exists, as in Theorem 3.5(ii) and (iii) of arXiv:2601.00209.
-/

@[expose] public section

open CategoryTheory Function

namespace TopComb.InitialScaffold

/-- Definition 3.1 of arXiv:2601.00209. Cardinal inequalities are expressed by injections.
The first two universe parameters give the object and morphism universes of competitors.
The objects of `Arrow C` are all morphisms of `C`, including identities. -/
structure IsMinimalInitial.{s,t,v,w,z,z'} {C : Type v} [Category.{w} C]
    {D : Type z} [Category.{z'} D] (F : C ⥤ D) : Prop where
  initial : F.Initial
  min : ∀ {B : Type s} [Category.{t} B] (G : B ⥤ D), G.Initial →
    Nonempty (C ↪ B) ∧ Nonempty (Arrow C ↪ Arrow B)

universe u v w

variable {C : Type v} [Category.{w} C]
variable {Q : Type u} [PartialOrder Q] {P : Subposet Q}

/-- The target and the component containing the source. An identity has no component. -/
noncomputable def label (p q : Q) : Σ r : Q, Option (Components r) := by
  classical
  exact ⟨q, if h : p < q then some (component ⟨p, h⟩) else none⟩

theorem label_lt {p q : Q} (h : p < q) :
    label p q = ⟨q, some (component ⟨p, h⟩)⟩ := by
  simp [label, h]

theorem label_self (q : Q) : label q q = ⟨q, none⟩ := by
  simp [label]

/-- Label a morphism by its image relation under a functor to a poset. -/
noncomputable def arrowLabel (F : C ⥤ Q) (f : Arrow C) : Σ r : Q, Option (Components r) :=
  label (F.obj f.left) (F.obj f.right)

namespace IsScaffold

theorem eq_of_label_eq (h : IsScaffold P) {p r q : Q} (hp : P.hom p q) (hr : P.hom r q)
    (he : label p q = label r q) : p = r := by
  rcases (P.le hp).eq_or_lt with ep | lp <;> rcases (P.le hr).eq_or_lt with er | lr
  · exact ep.trans er.symm
  · rw [ep, label_self, label_lt lr] at he
    cases eq_of_heq (Sigma.mk.inj he).2
  · rw [er, label_self, label_lt lp] at he
    cases eq_of_heq (Sigma.mk.inj he).2
  · rw [label_lt lp, label_lt lr] at he
    have e := Option.some.inj (eq_of_heq (Sigma.mk.inj he).2)
    have e' := (h.relations q (P.target hr) (component ⟨r, lr⟩)).unique
      (y₁ := ⟨p, lp⟩) (y₂ := ⟨r, lr⟩) ⟨e, hp⟩ ⟨rfl, hr⟩
    exact congrArg Subtype.val e'

theorem arrowLabel_injective (h : IsScaffold P) : Injective (arrowLabel P.inclusion) := by
  intro f g he
  change label f.left.val f.right.val = label g.left.val g.right.val at he
  have hr : f.right.val = g.right.val := congrArg Sigma.fst he
  refine Arrow.ext (Subposet.Obj.ext ?_) (Subposet.Obj.ext hr) (Subsingleton.elim _ _)
  have hf : P.hom f.left.val f.right.val := f.hom.le
  rw [hr] at hf he
  exact h.eq_of_label_eq hf g.hom.le he

variable (h : IsScaffold P) (F : C ⥤ Q) [F.Initial]

include h

theorem range_obj_subset : Set.range P.inclusion.obj ⊆ Set.range F.obj := by
  rintro _ ⟨p, rfl⟩
  exact mem_range_of_disconnected F ((h.objects _).mp p.mem)

theorem range_arrowLabel_subset :
    Set.range (arrowLabel P.inclusion) ⊆ Set.range (arrowLabel F) := by
  rintro _ ⟨f, rfl⟩
  have hq : f.right.val ∈ Set.range F.obj := h.range_obj_subset F ⟨f.right, rfl⟩
  rcases (P.le f.hom.le).eq_or_lt with e | lt
  · obtain ⟨x, hx⟩ := hq
    refine ⟨Arrow.mk (𝟙 x), ?_⟩
    change label (F.obj x) (F.obj x) = label f.left.val f.right.val
    rw [e, hx]
  · obtain ⟨g, hg, hg', ha⟩ := exists_arrow_from_component F hq (component ⟨_, lt⟩)
    refine ⟨g, ?_⟩
    change label (F.obj g.left) (F.obj g.right) = label f.left.val f.right.val
    rw [hg, label_lt hg', label_lt lt, ha]

end IsScaffold

section Cardinality

variable {X : Type v} {Y : Type w} {Z : Type u} {f : X → Z} {g : Y → Z}

/-- Choose a representative for each value of an injection in a larger range. -/
theorem embedding_of_range_subset (hf : Injective f) (hs : Set.range f ⊆ Set.range g) :
    ∃ e : X ↪ Y, ∀ x, g (e x) = f x := by
  choose e he using fun x : X => hs ⟨x, rfl⟩
  exact ⟨⟨e, fun x y h => hf ((he x).symm.trans ((congrArg g h).trans (he y)))⟩, he⟩

/-- If the second domain embeds back into the finite first domain, each chosen
representative is unique and the ranges coincide. -/
theorem injective_and_range_eq [Finite X] (hf : Injective f)
    (hs : Set.range f ⊆ Set.range g) (j : Y ↪ X) : Injective g ∧ Set.range g = Set.range f := by
  obtain ⟨i, hi⟩ := embedding_of_range_subset hf hs
  have surj : Surjective i := by
    intro y
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective (j.injective.comp i.injective) (j y)
    exact ⟨x, j.injective hx⟩
  constructor
  · intro y z he
    obtain ⟨a, rfl⟩ := surj y
    obtain ⟨b, rfl⟩ := surj z
    exact congrArg i (hf ((hi a).symm.trans (he.trans (hi b))))
  · refine Set.Subset.antisymm ?_ hs
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := surj y
    exact ⟨x, (hi x).symm⟩

end Cardinality

theorem Subposet.inclusion_injective (P : Subposet Q) : Injective P.inclusion.obj :=
  fun _ _ h => Subposet.Obj.ext h

theorem Subposet.finite_arrow (P : Subposet Q) [Finite P.Obj] : Finite (Arrow P.Obj) :=
  Finite.of_injective (fun f : Arrow P.Obj => (f.left, f.right)) fun _ _ he =>
    Arrow.ext (congrArg Prod.fst he) (congrArg Prod.snd he) (Subsingleton.elim _ _)

/-- Theorem 3.5(ii) of arXiv:2601.00209. The inclusion of every initial scaffold is
minimal among initial functors, for arbitrary object and morphism universes. -/
theorem IsScaffold.minimalInitial.{s,t} [WellFoundedLT Q] (h : IsScaffold P) :
    IsMinimalInitial.{s,t} P.inclusion := by
  refine ⟨h.initial, ?_⟩
  intro B _ G hG
  obtain ⟨i, _⟩ := embedding_of_range_subset P.inclusion_injective (h.range_obj_subset G)
  obtain ⟨j, _⟩ := embedding_of_range_subset h.arrowLabel_injective (h.range_arrowLabel_subset G)
  exact ⟨⟨i⟩, ⟨j⟩⟩

/-- Theorem 3.5(iii) of arXiv:2601.00209. If a finite initial scaffold exists, every
minimal initial functor is injective on objects and faithful, and its image is a scaffold. -/
theorem IsMinimalInitial.embedding_image [WellFoundedLT Q] {F : C ⥤ Q}
    (h : IsMinimalInitial.{u,u} F) (hfin : ∃ P : Subposet Q, IsScaffold P ∧ Finite P.Obj) :
    ∃ hi : Injective F.obj, F.Faithful ∧ IsScaffold (image F hi) := by
  have := h.initial
  obtain ⟨P, hP, hfin⟩ := hfin
  have := P.finite_arrow
  obtain ⟨⟨i⟩, ⟨j⟩⟩ := h.min P.inclusion hP.initial
  obtain ⟨hi, hr⟩ := injective_and_range_eq P.inclusion_injective (hP.range_obj_subset F) i
  obtain ⟨hj, _⟩ := injective_and_range_eq hP.arrowLabel_injective (hP.range_arrowLabel_subset F) j
  refine ⟨hi, ?_, ?_, ?_⟩
  · constructor
    intro x y f g _
    have he : Arrow.mk f = Arrow.mk g := hj rfl
    obtain ⟨_, _, hfg⟩ := (Arrow.mk_eq_mk_iff f g).mp he
    simpa using hfg
  · intro q
    change q ∈ Set.range F.obj ↔ _
    rw [hr, ← hP.objects]
    refine ⟨?_, fun hq => ⟨⟨q, hq⟩, rfl⟩⟩
    rintro ⟨x, rfl⟩
    exact x.mem
  · intro q hq A
    obtain ⟨f, hf, hl, ha⟩ := exists_arrow_from_component F hq A
    refine ⟨⟨_, hl⟩, ⟨ha, f, rfl, hf⟩, ?_⟩
    rintro p ⟨hp, g, hgp, hg⟩
    have he : g = f := by
      apply hj
      unfold arrowLabel
      rw [hgp, hg, hf, label_lt p.property, label_lt hl, hp, ha]
    exact Subtype.ext (hgp.symm.trans (congrArg (fun k : Arrow C => F.obj k.left) he))

end TopComb.InitialScaffold
