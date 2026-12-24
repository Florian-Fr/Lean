module

public import TopComb.Mackey.OrdinaryTheory.ExcisiveClass
public import TopComb.Mackey.BredonHomology.Theory
public import Mathlib.Algebra.FiveLemma

/-!
# Natural transformations of equivariant homology theories

Natural transformations of equivariant homology theories on pairs of `G`-spaces, in the sense of
T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.1), and the pairs on which they are
isomorphisms.

* `EquivariantHomologyTheory.Transformation E E'`: natural homomorphisms `h_q(X, A) → h'_q(X, A)`
  commuting with the connecting homomorphisms (the values of the two theories may lie in different
  universes);
* `EquivariantHomologyTheory.exact_triple_left`, `exact_triple_middle`, `exact_triple_right`: the
  exact sequence of a triple `A ⊆ B ⊆ X`;
* `EquivariantHomologyTheory.Transformation.excisiveClass`: the pairs on which a natural
  transformation is an isomorphism in all degrees form a class closed under homotopy equivalence,
  excision and exact sequences.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set

namespace TopComb

universe u w w'

variable {G : Type u} [Group G]

namespace GSpacePair

/-! ### The maps of a triple -/

variable (P : GSpacePair G) (B : Set P.carrier) (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B)

/-- The pair `(B, A)` of a triple `A ⊆ B ⊆ X`. -/
abbrev inner : GSpacePair G := ofSets B P.sub hB fun g _ hx => P.smul_mem g hx

/-- The map `(B, ∅) → (B, A)` of a triple, from the subspace of `(X, B)`. -/
def tripleSub : (absSub G).obj (P.replaceSub B hB) ⟶ P.inner B hB :=
  ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩

/-- The subspace `B` of `(X, B)` and the space `B` of `(B, A)` agree. -/
def tripleSpaceIso : (absSub G).obj (P.replaceSub B hB) ≅ (absSpace G).obj (P.inner B hB) where
  hom := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
  inv := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩

variable {B} in
/-- The subspaces `A` of `(B, A)` and of `(X, A)` agree. -/
def tripleSubIso (h : P.sub ⊆ B) : (absSub G).obj (P.inner B hB) ≅ (absSub G).obj P where
  hom := (absSub G).map (P.ofSetsIncl B hB)
  inv := ⟨⟨fun x => ⟨⟨x.1, h x.2⟩, x.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩,
    fun _ _ => rfl, fun h => h.elim⟩

/-- `(B, A) → (X, B)` factors through `(B, B)`. -/
def tripleTrivial : GSpacePair G := (P.inner B hB).replaceSub univ fun _ _ _ => trivial

end GSpacePair

open GSpacePair

namespace EquivariantHomologyTheory

variable (E : EquivariantHomologyTheory.{u, w} G)

/-- The homomorphism `f_* : h_q(P) → h_q(Q)`. -/
def push (q : ℤ) {P Q : GSpacePair G} (f : P ⟶ Q) : (E.h q).obj P →+ (E.h q).obj Q :=
  ((E.h q).map f).hom.toAddMonoidHom

/-- The connecting homomorphism as a homomorphism of groups. -/
def bd (q : ℤ) (P : GSpacePair G) : (E.h (q + 1)).obj P →+ (E.h q).obj ((absSub G).obj P) :=
  ((E.δ q).app P).hom.toAddMonoidHom

/-- The homomorphism `h_q(X, ∅) → h_q(X, A)`. -/
def toPair (q : ℤ) (P : GSpacePair G) : (E.h q).obj ((absSpace G).obj P) →+ (E.h q).obj P :=
  E.push q ((spaceToPair G).app P : (absSpace G).obj P ⟶ P)

variable (q : ℤ) {P Q R : GSpacePair G}

theorem push_push (f : P ⟶ Q) (h : Q ⟶ R) (x : (E.h q).obj P) :
    E.push q h (E.push q f x) = E.push q (f ≫ h) x :=
  (ConcreteCategory.congr_hom ((E.h q).map_comp f h) x).symm

theorem push_id (x : (E.h q).obj P) : E.push q (𝟙 P) x = x :=
  ConcreteCategory.congr_hom ((E.h q).map_id P) x

theorem bd_push (f : P ⟶ Q) (x : (E.h (q + 1)).obj P) :
    E.bd q Q (E.push (q + 1) f x) = E.push q ((absSub G).map f) (E.bd q P x) :=
  ConcreteCategory.congr_hom ((E.δ q).naturality f) x

theorem push_hom_inv (e : P ≅ Q) (x : (E.h q).obj Q) : E.push q e.hom (E.push q e.inv x) = x := by
  rw [push_push, e.inv_hom_id, push_id]

theorem push_inv_hom (e : P ≅ Q) (x : (E.h q).obj P) : E.push q e.inv (E.push q e.hom x) = x := by
  rw [push_push, e.hom_inv_id, push_id]

theorem ex_sub (P : GSpacePair G) :
    Function.Exact (E.bd q P) (E.push q ((subToSpace G).app P)) := E.exact_sub q P

theorem ex_space (P : GSpacePair G) :
    Function.Exact (E.push q ((subToSpace G).app P)) (E.toPair q P) :=
  E.exact_space q P

theorem ex_pair (P : GSpacePair G) :
    Function.Exact (E.toPair (q + 1) P) (E.bd q P) := E.exact_pair q P

/-- `G`-homotopy equivalences induce isomorphisms. -/
theorem bijective_push_of_homotopy (f : P ⟶ Q) (h : Q ⟶ P) (H : GHomotopic (f ≫ h) (𝟙 P))
    (H' : GHomotopic (h ≫ f) (𝟙 Q)) : Function.Bijective (E.push q f) := by
  have h1 : E.push q (f ≫ h) = E.push q (𝟙 P) := by rw [push, push, E.homotopy q H]
  have h2 : E.push q (h ≫ f) = E.push q (𝟙 Q) := by rw [push, push, E.homotopy q H']
  refine Function.bijective_iff_has_inverse.2 ⟨E.push q h, fun x => ?_, fun x => ?_⟩
  · rw [push_push, h1, push_id]
  · rw [push_push, h2, push_id]

/-- `h_q(X, X) = 0`. -/
theorem subsingleton_h_of_sub_eq_univ (h : P.sub = univ) : Subsingleton ((E.h q).obj P) := by
  let e : (absSub G).obj P ≅ (absSpace G).obj P :=
    { hom := (subToSpace G).app P
      inv := ⟨⟨fun x => ⟨x, h ▸ trivial⟩, continuous_id.subtype_mk _⟩, fun _ _ => rfl,
        fun h => h.elim⟩ }
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  refine ⟨fun x y => ?_⟩
  suffices ∀ z : (E.h (q + 1)).obj P, z = 0 from (this x).trans (this y).symm
  intro z
  have hz : E.bd q P z = 0 := by
    have h1 := (E.ex_sub q P (E.bd q P z)).2 ⟨z, rfl⟩
    have h2 := E.push_inv_hom q e (E.bd q P z)
    rw [show E.push q e.hom (E.bd q P z) = 0 from h1, map_zero] at h2
    exact h2.symm
  obtain ⟨x, rfl⟩ := (E.ex_pair q P z).1 hz
  exact (E.ex_space (q + 1) P x).2 ⟨E.push (q + 1) e.inv x, E.push_hom_inv (q + 1) e x⟩

section Triple

variable (P) (B : Set P.carrier) (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) (hAB : P.sub ⊆ B)

/-- The connecting homomorphism `h_{q+1}(X, B) → h_q(B, A)` of a triple. -/
def tripleBd : (E.h (q + 1)).obj (P.replaceSub B hB) →+ (E.h q).obj (P.inner B hB) :=
  (E.push q (P.tripleSub B hB)).comp (E.bd q (P.replaceSub B hB))

variable {B}

theorem push_inner_replaceSub (y : (E.h q).obj (P.inner B hB)) :
    E.push q (P.toReplaceSub B hB hAB) (E.push q (P.ofSetsIncl B hB) y) = 0 := by
  let f : P.inner B hB ⟶ P.tripleTrivial B hB := toReplaceSub _ _ _ (subset_univ _)
  let g : P.tripleTrivial B hB ⟶ P.replaceSub B hB :=
    ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl, fun {x} _ => x.2⟩
  have hs := E.subsingleton_h_of_sub_eq_univ q (P := P.tripleTrivial B hB) rfl
  rw [push_push, show P.ofSetsIncl B hB ≫ P.toReplaceSub B hB hAB = f ≫ g from rfl, ← push_push,
    Subsingleton.elim (E.push q f y) 0, map_zero]

theorem push_tripleSub_sub (a : (E.h q).obj ((absSub G).obj P)) :
    E.push q (P.tripleSub B hB) (E.push q ((absSub G).map (P.toReplaceSub B hB hAB)) a) = 0 := by
  have h := (E.ex_space q (P.inner B hB) _).2 ⟨E.push q (P.tripleSubIso hB hAB).inv a, rfl⟩
  rw [toPair, push_push, push_push] at h
  rw [push_push]
  exact h

/-- **Exactness of the sequence of a triple** at `h_q(X, A)`. -/
theorem exact_triple_middle :
    Function.Exact (E.push (q + 1) (P.ofSetsIncl B hB))
      (E.push (q + 1) (P.toReplaceSub B hB hAB)) := by
  intro z
  refine ⟨fun hz => ?_, ?_⟩
  · have h1 := E.bd_push q (P.toReplaceSub B hB hAB) z
    rw [hz, map_zero] at h1
    obtain ⟨y, hy⟩ := (E.ex_sub q (P.inner B hB)
      (E.push q (P.tripleSubIso hB hAB).inv (E.bd q P z))).1 (by
        have h2 : (P.tripleSubIso hB hAB).inv ≫ (subToSpace G).app (P.inner B hB) =
          (absSub G).map (P.toReplaceSub B hB hAB) ≫ (P.tripleSpaceIso B hB).hom := rfl
        rw [push_push, h2, ← push_push, ← h1, map_zero])
    have h3 : E.bd q P (E.push (q + 1) (P.ofSetsIncl B hB) y) = E.bd q P z := by
      rw [bd_push, hy]
      exact E.push_hom_inv q (P.tripleSubIso hB hAB) _
    obtain ⟨x, hx⟩ := (E.ex_pair q P (z - E.push (q + 1) (P.ofSetsIncl B hB) y)).1 (by
      rw [map_sub, h3, sub_self])
    obtain ⟨b, hb⟩ := (E.ex_space (q + 1) (P.replaceSub B hB) x).1 (by
      have h4 : E.toPair (q + 1) (P.replaceSub B hB) x =
          E.push (q + 1) (P.toReplaceSub B hB hAB) (E.toPair (q + 1) P x) :=
        (E.push_push (q + 1) ((spaceToPair G).app P) (P.toReplaceSub B hB hAB) x).symm
      rw [h4, hx, map_sub, hz, E.push_inner_replaceSub, sub_zero])
    refine ⟨y + E.push (q + 1) (P.tripleSub B hB) b, ?_⟩
    have h5 : E.push (q + 1) (P.ofSetsIncl B hB) (E.push (q + 1) (P.tripleSub B hB) b) =
        E.toPair (q + 1) P
          (E.push (q + 1) ((subToSpace G).app (P.replaceSub B hB)) b) :=
      (E.push_push ..).trans (E.push_push (q + 1) ((subToSpace G).app (P.replaceSub B hB))
        ((spaceToPair G).app P) b).symm
    rw [map_add, h5, hb, hx, add_sub_cancel]
  · rintro ⟨y, rfl⟩
    exact E.push_inner_replaceSub (q + 1) P hB hAB y

include hAB in
/-- **Exactness of the sequence of a triple** at `h_{q+1}(B, A)`. -/
theorem exact_triple_left :
    Function.Exact (E.tripleBd (q + 1) P B hB) (E.push (q + 1) (P.ofSetsIncl B hB)) := by
  have h5 (b) : E.push (q + 1) (P.ofSetsIncl B hB) (E.push (q + 1) (P.tripleSub B hB) b) =
      E.toPair (q + 1) P
        (E.push (q + 1) ((subToSpace G).app (P.replaceSub B hB)) b) :=
    (E.push_push ..).trans (E.push_push (q + 1) ((subToSpace G).app (P.replaceSub B hB))
      ((spaceToPair G).app P) b).symm
  intro y
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨b', hb'⟩ := (E.ex_pair q (P.inner B hB) y).1 (by
      have h1 := E.bd_push q (P.ofSetsIncl B hB) y
      rw [hy, map_zero] at h1
      have h2 := E.push_inv_hom q (P.tripleSubIso hB hAB) (E.bd q _ y)
      rw [show E.push q (P.tripleSubIso hB hAB).hom (E.bd q _ y) = 0 from h1.symm, map_zero] at h2
      exact h2.symm)
    let b := E.push (q + 1) (P.tripleSpaceIso B hB).inv b'
    have hb : E.push (q + 1) (P.tripleSub B hB) b = y := by
      rw [← hb', push_push]
      rfl
    obtain ⟨a, ha⟩ := (E.ex_space (q + 1) P
      (E.push (q + 1) ((subToSpace G).app (P.replaceSub B hB)) b)).1 (by rw [← h5, hb, hy])
    obtain ⟨w, hw⟩ := (E.ex_sub (q + 1) (P.replaceSub B hB)
      (b - E.push (q + 1) ((absSub G).map (P.toReplaceSub B hB hAB)) a)).1 (by
        rw [map_sub, ← ha, push_push]
        exact sub_self _)
    refine ⟨w, ?_⟩
    change E.push (q + 1) (P.tripleSub B hB) (E.bd (q + 1) (P.replaceSub B hB) w) = y
    rw [hw, map_sub, hb, E.push_tripleSub_sub, sub_zero]
  · rintro ⟨w, rfl⟩
    change E.push (q + 1) (P.ofSetsIncl B hB) (E.push (q + 1) (P.tripleSub B hB)
      (E.bd (q + 1) (P.replaceSub B hB) w)) = 0
    rw [h5, (E.ex_sub (q + 1) (P.replaceSub B hB) _).2 ⟨w, rfl⟩]
    exact map_zero _

/-- **Exactness of the sequence of a triple** at `h_{q+1}(X, B)`. -/
theorem exact_triple_right :
    Function.Exact (E.push (q + 1) (P.toReplaceSub B hB hAB)) (E.tripleBd q P B hB) := by
  intro w
  refine ⟨fun hw => ?_, ?_⟩
  · change E.push q (P.tripleSub B hB) (E.bd q (P.replaceSub B hB) w) = 0 at hw
    obtain ⟨a', ha'⟩ := (E.ex_space q (P.inner B hB)
      (E.push q (P.tripleSpaceIso B hB).hom (E.bd q (P.replaceSub B hB) w))).1 (by
        rw [toPair, push_push]
        exact hw)
    let a := E.push q (P.tripleSubIso hB hAB).hom a'
    have ha : E.push q ((absSub G).map (P.toReplaceSub B hB hAB)) a =
        E.bd q (P.replaceSub B hB) w := by
      rw [← E.push_inv_hom q (P.tripleSpaceIso B hB) (E.bd q (P.replaceSub B hB) w), ← ha',
        push_push, push_push]
      rfl
    obtain ⟨z, hz⟩ := (E.ex_sub q P a).1 (by
      have h1 := (E.ex_sub q (P.replaceSub B hB) _).2 ⟨w, rfl⟩
      rw [← ha, push_push] at h1
      exact h1)
    obtain ⟨x, hx⟩ := (E.ex_pair q (P.replaceSub B hB)
      (w - E.push (q + 1) (P.toReplaceSub B hB hAB) z)).1 (by
        rw [map_sub, bd_push, hz, ha, sub_self])
    refine ⟨z + E.toPair (q + 1) P x, ?_⟩
    have h4 : E.push (q + 1) (P.toReplaceSub B hB hAB) (E.toPair (q + 1) P x) =
        E.toPair (q + 1) (P.replaceSub B hB) x := E.push_push ..
    rw [map_add, h4, hx, add_sub_cancel]
  · rintro ⟨z, rfl⟩
    change E.push q (P.tripleSub B hB) (E.bd q (P.replaceSub B hB) _) = 0
    rw [bd_push, E.push_tripleSub_sub]

end Triple

variable {E} {E' : EquivariantHomologyTheory.{u, w'} G}

variable (E E') in
/-- **A natural transformation of equivariant homology theories**: natural homomorphisms
`h_q(X, A) → h'_q(X, A)` commuting with the connecting homomorphisms. -/
structure Transformation where
  /-- The homomorphisms `h_q(X, A) → h'_q(X, A)`. -/
  app : ∀ (q : ℤ) (P : GSpacePair G), (E.h q).obj P →+ (E'.h q).obj P
  naturality : ∀ (q : ℤ) {P Q : GSpacePair G} (f : P ⟶ Q) (x : (E.h q).obj P),
    app q Q ((E.h q).map f x) = (E'.h q).map f (app q P x)
  app_δ : ∀ (q : ℤ) (P : GSpacePair G) (x : (E.h (q + 1)).obj P),
    app q ((absSub G).obj P) ((E.δ q).app P x) = (E'.δ q).app P (app (q + 1) P x)

namespace Transformation

variable (φ : Transformation E E')

theorem app_push (q : ℤ) {P Q : GSpacePair G} (f : P ⟶ Q) :
    (φ.app q Q).comp (E.push q f) = (E'.push q f).comp (φ.app q P) :=
  AddMonoidHom.ext (φ.naturality q f)

theorem app_bd (q : ℤ) (P : GSpacePair G) :
    (φ.app q ((absSub G).obj P)).comp (E.bd q P) = (E'.bd q P).comp (φ.app (q + 1) P) :=
  AddMonoidHom.ext (φ.app_δ q P)

theorem app_tripleBd (q : ℤ) (P : GSpacePair G) (B : Set P.carrier)
    (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) :
    (φ.app q (P.inner B hB)).comp (E.tripleBd q P B hB) =
      (E'.tripleBd q P B hB).comp (φ.app (q + 1) (P.replaceSub B hB)) := by
  rw [tripleBd, tripleBd, ← AddMonoidHom.comp_assoc, app_push, AddMonoidHom.comp_assoc, app_bd,
    AddMonoidHom.comp_assoc]

/-- Bijectivity along maps which induce isomorphisms in both theories. -/
theorem bijective_iff_of_push (q : ℤ) {P Q : GSpacePair G} (f : P ⟶ Q)
    (h : Function.Bijective (E.push q f)) (h' : Function.Bijective (E'.push q f)) :
    Function.Bijective (φ.app q P) ↔ Function.Bijective (φ.app q Q) := by
  have e : φ.app q Q ∘ E.push q f = E'.push q f ∘ φ.app q P := funext (φ.naturality q f)
  rw [← Function.Bijective.of_comp_iff' h', ← e, Function.Bijective.of_comp_iff _ h]

theorem forall_of_succ {p : ℤ → Prop} (h : ∀ q, p (q + 1)) (q : ℤ) : p q := by
  simpa using h (q - 1)

/-- **The pairs on which a natural transformation is an isomorphism** form a class closed under
homotopy equivalence, excision and exact sequences. -/
theorem excisiveClass : ExcisiveClass fun P => ∀ q, Function.Bijective (φ.app q P) where
  refl P h q := by
    have := E.subsingleton_h_of_sub_eq_univ q h
    have := E'.subsingleton_h_of_sub_eq_univ q h
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  homotopy f h H H' hP q := (φ.bijective_iff_of_push q f (E.bijective_push_of_homotopy q f h H H')
    (E'.bijective_push_of_homotopy q f h H H')).1 (hP q)
  excision P A hA h := forall_congr' fun q => φ.bijective_iff_of_push q (P.exciseIncl A hA)
    (E.excision q P A hA h) (E'.excision q P A hA h)
  pair P h1 h2 := forall_of_succ fun q =>
    AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (E.push (q + 1) ((subToSpace G).app P)) (E.toPair (q + 1) P) (E.bd q P)
      (E.push q ((subToSpace G).app P)) (E'.push (q + 1) ((subToSpace G).app P))
      (E'.toPair (q + 1) P) (E'.bd q P) (E'.push q ((subToSpace G).app P))
      (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _)
      (φ.app_push _ _).symm (φ.app_push _ _).symm (φ.app_bd _ _).symm (φ.app_push _ _).symm
      (E.ex_space _ P) (E.ex_pair _ P) (E.ex_sub _ P) (E'.ex_space _ P) (E'.ex_pair _ P)
      (E'.ex_sub _ P) (h1 _).2 (h2 _) (h1 _) (h2 _).1
  space P h1 h2 := forall_of_succ fun q =>
    AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (E.bd (q + 1) P) (E.push (q + 1) ((subToSpace G).app P))
      (E.toPair (q + 1) P) (E.bd q P)
      (E'.bd (q + 1) P) (E'.push (q + 1) ((subToSpace G).app P))
      (E'.toPair (q + 1) P) (E'.bd q P)
      (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _)
      (φ.app_bd _ _).symm (φ.app_push _ _).symm (φ.app_push _ _).symm (φ.app_bd _ _).symm
      (E.ex_sub _ P) (E.ex_space _ P) (E.ex_pair _ P) (E'.ex_sub _ P) (E'.ex_space _ P)
      (E'.ex_pair _ P) (h2 _).2 (h1 _) (h2 _) (h1 _).1
  triple P B hB hAB h1 h2 := forall_of_succ fun q =>
    AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (E.tripleBd (q + 1) P B hB) (E.push (q + 1) (P.ofSetsIncl B hB))
      (E.push (q + 1) (P.toReplaceSub B hB hAB)) (E.tripleBd q P B hB)
      (E'.tripleBd (q + 1) P B hB) (E'.push (q + 1) (P.ofSetsIncl B hB))
      (E'.push (q + 1) (P.toReplaceSub B hB hAB)) (E'.tripleBd q P B hB)
      (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _)
      (φ.app_tripleBd _ _ _ _).symm (φ.app_push _ _).symm (φ.app_push _ _).symm
      (φ.app_tripleBd _ _ _ _).symm
      (E.exact_triple_left _ P hB hAB) (E.exact_triple_middle _ P hB hAB)
      (E.exact_triple_right _ P hB hAB) (E'.exact_triple_left _ P hB hAB)
      (E'.exact_triple_middle _ P hB hAB) (E'.exact_triple_right _ P hB hAB)
      (h2 _).2 (h1 _) (h2 _) (h1 _).1

end Transformation

end EquivariantHomologyTheory

end TopComb
