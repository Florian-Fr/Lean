module

public import TopComb.Mackey.OrdinaryTheory.HomologyMaps

/-!
# Natural transformations of equivariant cohomology theories

Natural transformations of equivariant cohomology theories on pairs of `G`-spaces, in the sense of
T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.1), and the pairs on which they are
isomorphisms, dual to `TopComb.Mackey.OrdinaryTheory.HomologyMaps`:
`EquivariantCohomologyTheory.Transformation`, the exact sequence of a triple
(`EquivariantCohomologyTheory.exact_triple_left`, `exact_triple_middle`, `exact_triple_right`) and
`EquivariantCohomologyTheory.Transformation.excisiveClass`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Opposite

namespace TopComb

universe u w w'

variable {G : Type u} [Group G]

open GSpacePair

namespace EquivariantCohomologyTheory

variable (E : EquivariantCohomologyTheory.{u, w} G)

/-- The homomorphism `f^* : h^q(Q) → h^q(P)`. -/
def pull (q : ℤ) {P Q : GSpacePair G} (f : P ⟶ Q) : (E.h q).obj (op Q) →+ (E.h q).obj (op P) :=
  ((E.h q).map f.op).hom.toAddMonoidHom

/-- The connecting homomorphism as a homomorphism of groups. -/
def cobd (q : ℤ) (P : GSpacePair G) :
    (E.h q).obj (op ((absSub G).obj P)) →+ (E.h (q + 1)).obj (op P) :=
  ((E.δ q).app (op P)).hom.toAddMonoidHom

/-- The homomorphism `h^q(X, A) → h^q(X, ∅)`. -/
def fromPair (q : ℤ) (P : GSpacePair G) :
    (E.h q).obj (op P) →+ (E.h q).obj (op ((absSpace G).obj P)) :=
  E.pull q ((spaceToPair G).app P : (absSpace G).obj P ⟶ P)

variable (q : ℤ) {P Q R : GSpacePair G}

theorem pull_pull (f : P ⟶ Q) (h : Q ⟶ R) (x : (E.h q).obj (op R)) :
    E.pull q f (E.pull q h x) = E.pull q (f ≫ h) x :=
  (ConcreteCategory.congr_hom ((E.h q).map_comp h.op f.op) x).symm

theorem pull_id (x : (E.h q).obj (op P)) : E.pull q (𝟙 P) x = x :=
  ConcreteCategory.congr_hom ((E.h q).map_id (op P)) x

theorem cobd_pull (f : P ⟶ Q) (x : (E.h q).obj (op ((absSub G).obj Q))) :
    E.cobd q P (E.pull q ((absSub G).map f) x) = E.pull (q + 1) f (E.cobd q Q x) :=
  ConcreteCategory.congr_hom ((E.δ q).naturality f.op) x

theorem pull_hom_inv (e : P ≅ Q) (x : (E.h q).obj (op P)) :
    E.pull q e.hom (E.pull q e.inv x) = x := by
  rw [pull_pull, e.hom_inv_id, pull_id]

theorem pull_inv_hom (e : P ≅ Q) (x : (E.h q).obj (op Q)) :
    E.pull q e.inv (E.pull q e.hom x) = x := by
  rw [pull_pull, e.inv_hom_id, pull_id]

theorem ex_pair (P : GSpacePair G) : Function.Exact (E.cobd q P) (E.fromPair (q + 1) P) :=
  E.exact_pair q P

theorem ex_space (P : GSpacePair G) :
    Function.Exact (E.fromPair q P) (E.pull q ((subToSpace G).app P)) :=
  E.exact_space q P

theorem ex_sub (P : GSpacePair G) :
    Function.Exact (E.pull q ((subToSpace G).app P)) (E.cobd q P) := E.exact_sub q P

/-- `G`-homotopy equivalences induce isomorphisms. -/
theorem bijective_pull_of_homotopy (f : P ⟶ Q) (h : Q ⟶ P) (H : GHomotopic (f ≫ h) (𝟙 P))
    (H' : GHomotopic (h ≫ f) (𝟙 Q)) : Function.Bijective (E.pull q f) := by
  have h1 : E.pull q (f ≫ h) = E.pull q (𝟙 P) := by rw [pull, pull, E.homotopy q H]
  have h2 : E.pull q (h ≫ f) = E.pull q (𝟙 Q) := by rw [pull, pull, E.homotopy q H']
  refine Function.bijective_iff_has_inverse.2 ⟨E.pull q h, fun x => ?_, fun x => ?_⟩
  · rw [pull_pull, h2, pull_id]
  · rw [pull_pull, h1, pull_id]

/-- `h^q(X, X) = 0`. -/
theorem subsingleton_of_sub_eq_univ (h : P.sub = univ) : Subsingleton ((E.h q).obj (op P)) := by
  let e : (absSub G).obj P ≅ (absSpace G).obj P :=
    { hom := (subToSpace G).app P
      inv := ⟨⟨fun x => ⟨x, h ▸ trivial⟩, continuous_id.subtype_mk _⟩, fun _ _ => rfl,
        fun h => h.elim⟩ }
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  refine ⟨fun x y => ?_⟩
  suffices ∀ z : (E.h (q + 1)).obj (op P), z = 0 from (this x).trans (this y).symm
  intro z
  have hz : E.fromPair (q + 1) P z = 0 := by
    have h1 := (E.ex_space (q + 1) P (E.fromPair (q + 1) P z)).2 ⟨z, rfl⟩
    have h2 := E.pull_inv_hom (q + 1) e (E.fromPair (q + 1) P z)
    rw [show E.pull (q + 1) e.hom (E.fromPair (q + 1) P z) = 0 from h1, map_zero] at h2
    exact h2.symm
  obtain ⟨x, rfl⟩ := (E.ex_pair q P z).1 hz
  exact (E.ex_sub q P x).2 ⟨E.pull q e.inv x, E.pull_hom_inv q e x⟩

section Triple

variable (P) (B : Set P.carrier) (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) (hAB : P.sub ⊆ B)

/-- The connecting homomorphism `h^q(B, A) → h^{q+1}(X, B)` of a triple. -/
def tripleCobd : (E.h q).obj (op (P.inner B hB)) →+ (E.h (q + 1)).obj (op (P.replaceSub B hB)) :=
  (E.cobd q (P.replaceSub B hB)).comp (E.pull q (P.tripleSub B hB))

variable {B}

theorem pull_inner_replaceSub (y : (E.h q).obj (op (P.replaceSub B hB))) :
    E.pull q (P.ofSetsIncl B hB) (E.pull q (P.toReplaceSub B hB hAB) y) = 0 := by
  let f : P.inner B hB ⟶ P.tripleTrivial B hB := toReplaceSub _ _ _ (subset_univ _)
  let g : P.tripleTrivial B hB ⟶ P.replaceSub B hB :=
    ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl, fun {x} _ => x.2⟩
  have hs := E.subsingleton_of_sub_eq_univ q (P := P.tripleTrivial B hB) rfl
  rw [pull_pull, show P.ofSetsIncl B hB ≫ P.toReplaceSub B hB hAB = f ≫ g from rfl, ← pull_pull,
    Subsingleton.elim (E.pull q g y) 0, map_zero]

theorem pull_sub_tripleSub (y : (E.h q).obj (op (P.inner B hB))) :
    E.pull q ((absSub G).map (P.toReplaceSub B hB hAB)) (E.pull q (P.tripleSub B hB) y) = 0 := by
  have h := congrArg (E.pull q (P.tripleSubIso hB hAB).inv)
    ((E.ex_space q (P.inner B hB) _).2 ⟨y, rfl⟩)
  rw [fromPair, pull_pull, pull_pull, map_zero] at h
  rw [pull_pull]
  exact h

theorem pull_tripleSub_incl (w : (E.h q).obj (op P)) :
    E.pull q (P.tripleSub B hB) (E.pull q (P.ofSetsIncl B hB) w) =
      E.pull q ((subToSpace G).app (P.replaceSub B hB)) (E.fromPair q P w) :=
  (E.pull_pull ..).trans (E.pull_pull q ((subToSpace G).app (P.replaceSub B hB))
    ((spaceToPair G).app P) w).symm

theorem fromPair_replaceSub (y : (E.h q).obj (op (P.replaceSub B hB))) :
    E.fromPair q (P.replaceSub B hB) y = E.fromPair q P (E.pull q (P.toReplaceSub B hB hAB) y) :=
  (E.pull_pull q ((spaceToPair G).app P) (P.toReplaceSub B hB hAB) y).symm

theorem pull_subToSpace_sub (x : (E.h q).obj (op ((absSpace G).obj P))) :
    E.pull q ((absSub G).map (P.toReplaceSub B hB hAB))
      (E.pull q ((subToSpace G).app (P.replaceSub B hB)) x) = E.pull q ((subToSpace G).app P) x :=
  E.pull_pull ..

/-- An element of `h^q(B)` which vanishes on `A` comes from `h^q(B, A)`. -/
theorem exists_pull_tripleSub (b : (E.h q).obj (op ((absSub G).obj (P.replaceSub B hB))))
    (hb : E.pull q ((absSub G).map (P.toReplaceSub B hB hAB)) b = 0) :
    ∃ y, E.pull q (P.tripleSub B hB) y = b := by
  obtain ⟨y, hy⟩ := (E.ex_space q (P.inner B hB) (E.pull q (P.tripleSpaceIso B hB).inv b)).1 (by
    have h := congrArg (E.pull q (P.tripleSubIso hB hAB).hom) hb
    rw [pull_pull, map_zero] at h
    rw [pull_pull]
    exact h)
  refine ⟨y, ?_⟩
  rw [← E.pull_hom_inv q (P.tripleSpaceIso B hB) b, ← hy, fromPair, pull_pull]
  rfl

/-- An element of `h^q(A)` which vanishes in `h^{q+1}(B, A)` comes from `h^q(B)`. -/
theorem exists_pull_sub (a : (E.h q).obj (op ((absSub G).obj P)))
    (ha : E.pull (q + 1) (P.ofSetsIncl B hB) (E.cobd q P a) = 0) :
    ∃ b, E.pull q ((absSub G).map (P.toReplaceSub B hB hAB)) b = a := by
  rw [← cobd_pull] at ha
  obtain ⟨c, hc⟩ := (E.ex_sub q (P.inner B hB) _).1 ha
  refine ⟨E.pull q (P.tripleSpaceIso B hB).hom c, ?_⟩
  have h1 := E.pull_inv_hom q (P.tripleSubIso hB hAB) a
  rw [← h1, show E.pull q (P.tripleSubIso hB hAB).hom a =
    E.pull q ((absSub G).map (P.ofSetsIncl B hB)) a from rfl, ← hc, pull_pull, pull_pull]
  rfl

/-- **Exactness of the sequence of a triple** at `h^{q+1}(X, B)`. -/
theorem exact_triple_left :
    Function.Exact (E.tripleCobd q P B hB) (E.pull (q + 1) (P.toReplaceSub B hB hAB)) := by
  intro z
  refine ⟨fun hz => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (E.ex_pair q (P.replaceSub B hB) z).1 (by
      rw [E.fromPair_replaceSub (q + 1) P hB hAB, hz]
      exact map_zero _)
    obtain ⟨x, hx⟩ := (E.ex_sub q P
      (E.pull q ((absSub G).map (P.toReplaceSub B hB hAB)) b)).1 (by rw [cobd_pull, hb, hz])
    obtain ⟨y, hy⟩ := E.exists_pull_tripleSub q P hB hAB
      (b - E.pull q ((subToSpace G).app (P.replaceSub B hB)) x) (by
        rw [map_sub, E.pull_subToSpace_sub, hx, sub_self])
    refine ⟨y, ?_⟩
    change E.cobd q (P.replaceSub B hB) (E.pull q (P.tripleSub B hB) y) = z
    rw [hy, map_sub, hb, (E.ex_sub q (P.replaceSub B hB) _).2 ⟨x, rfl⟩, sub_zero]
  · rintro ⟨y, rfl⟩
    change E.pull (q + 1) _ (E.cobd q (P.replaceSub B hB) (E.pull q (P.tripleSub B hB) y)) = 0
    rw [← cobd_pull, E.pull_sub_tripleSub, map_zero]

/-- **Exactness of the sequence of a triple** at `h^{q+1}(X, A)`. -/
theorem exact_triple_middle :
    Function.Exact (E.pull (q + 1) (P.toReplaceSub B hB hAB))
      (E.pull (q + 1) (P.ofSetsIncl B hB)) := by
  intro w
  refine ⟨fun hw => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (E.ex_space (q + 1) (P.replaceSub B hB) (E.fromPair (q + 1) P w)).1 (by
      rw [← E.pull_tripleSub_incl, hw, map_zero])
    obtain ⟨a, ha⟩ := (E.ex_pair q P (w - E.pull (q + 1) (P.toReplaceSub B hB hAB) v)).1 (by
      rw [map_sub, ← E.fromPair_replaceSub, hv]
      exact sub_self _)
    obtain ⟨b, hb⟩ := E.exists_pull_sub q P hB hAB a (by
      rw [ha, map_sub, hw, E.pull_inner_replaceSub, sub_zero])
    refine ⟨v + E.cobd q (P.replaceSub B hB) b, ?_⟩
    rw [map_add, ← cobd_pull, hb, ha, add_sub_cancel]
  · rintro ⟨v, rfl⟩
    exact E.pull_inner_replaceSub (q + 1) P hB hAB v

/-- **Exactness of the sequence of a triple** at `h^{q+1}(B, A)`. -/
theorem exact_triple_right (hAB : P.sub ⊆ B) :
    Function.Exact (E.pull (q + 1) (P.ofSetsIncl B hB)) (E.tripleCobd (q + 1) P B hB) := by
  intro y
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (E.ex_sub (q + 1) (P.replaceSub B hB) (E.pull (q + 1) (P.tripleSub B hB) y)).1
      hy
    obtain ⟨w, hw⟩ := (E.ex_space (q + 1) P x).1 (by
      have h := E.pull_subToSpace_sub (q + 1) P hB hAB x
      rw [hx, E.pull_sub_tripleSub] at h
      exact h.symm)
    obtain ⟨a, ha⟩ := (E.ex_pair q (P.inner B hB)
      (E.pull (q + 1) (P.ofSetsIncl B hB) w - y)).1 (by
        have h : E.pull (q + 1) (P.tripleSub B hB)
            (E.pull (q + 1) (P.ofSetsIncl B hB) w - y) = 0 := by
          rw [map_sub, E.pull_tripleSub_incl, hw, ← hx]
          exact sub_self _
        have h1 := congrArg (E.pull (q + 1) (P.tripleSpaceIso B hB).inv) h
        rw [pull_pull, map_zero] at h1
        exact h1)
    refine ⟨w - E.cobd q P (E.pull q (P.tripleSubIso hB hAB).inv a), ?_⟩
    have h2 : E.pull (q + 1) (P.ofSetsIncl B hB)
        (E.cobd q P (E.pull q (P.tripleSubIso hB hAB).inv a)) = E.cobd q (P.inner B hB) a := by
      rw [← cobd_pull]
      exact congrArg _ (E.pull_hom_inv q (P.tripleSubIso hB hAB) a)
    rw [map_sub, h2, ha, sub_sub_cancel]
  · rintro ⟨w, rfl⟩
    change E.cobd (q + 1) (P.replaceSub B hB) (E.pull (q + 1) (P.tripleSub B hB) _) = 0
    rw [E.pull_tripleSub_incl]
    exact (E.ex_sub (q + 1) (P.replaceSub B hB) _).2 ⟨_, rfl⟩

end Triple

variable {E} {E' : EquivariantCohomologyTheory.{u, w'} G}

variable (E E') in
/-- **A natural transformation of equivariant cohomology theories**: natural homomorphisms
`h^q(X, A) → h'^q(X, A)` commuting with the connecting homomorphisms. -/
structure Transformation where
  /-- The homomorphisms `h^q(X, A) → h'^q(X, A)`. -/
  app : ∀ (q : ℤ) (P : GSpacePair G), (E.h q).obj (op P) →+ (E'.h q).obj (op P)
  naturality : ∀ (q : ℤ) {P Q : GSpacePair G} (f : P ⟶ Q) (x : (E.h q).obj (op Q)),
    app q P ((E.h q).map f.op x) = (E'.h q).map f.op (app q Q x)
  app_δ : ∀ (q : ℤ) (P : GSpacePair G) (x : (E.h q).obj (op ((absSub G).obj P))),
    app (q + 1) P ((E.δ q).app (op P) x) = (E'.δ q).app (op P) (app q ((absSub G).obj P) x)

namespace Transformation

variable (φ : Transformation E E')

theorem app_pull (q : ℤ) {P Q : GSpacePair G} (f : P ⟶ Q) :
    (φ.app q P).comp (E.pull q f) = (E'.pull q f).comp (φ.app q Q) :=
  AddMonoidHom.ext (φ.naturality q f)

theorem app_cobd (q : ℤ) (P : GSpacePair G) :
    (φ.app (q + 1) P).comp (E.cobd q P) = (E'.cobd q P).comp (φ.app q ((absSub G).obj P)) :=
  AddMonoidHom.ext (φ.app_δ q P)

theorem app_tripleCobd (q : ℤ) (P : GSpacePair G) (B : Set P.carrier)
    (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) :
    (φ.app (q + 1) (P.replaceSub B hB)).comp (E.tripleCobd q P B hB) =
      (E'.tripleCobd q P B hB).comp (φ.app q (P.inner B hB)) := by
  rw [tripleCobd, tripleCobd, ← AddMonoidHom.comp_assoc, app_cobd, AddMonoidHom.comp_assoc,
    app_pull, AddMonoidHom.comp_assoc]

/-- Bijectivity along maps which induce isomorphisms in both theories. -/
theorem bijective_iff_of_pull (q : ℤ) {P Q : GSpacePair G} (f : P ⟶ Q)
    (h : Function.Bijective (E.pull q f)) (h' : Function.Bijective (E'.pull q f)) :
    Function.Bijective (φ.app q P) ↔ Function.Bijective (φ.app q Q) := by
  have e : φ.app q P ∘ E.pull q f = E'.pull q f ∘ φ.app q Q := funext (φ.naturality q f)
  rw [← Function.Bijective.of_comp_iff _ h, e, Function.Bijective.of_comp_iff' h']

/-- **The pairs on which a natural transformation is an isomorphism** form a class closed under
homotopy equivalence, excision and exact sequences. -/
theorem excisiveClass : ExcisiveClass fun P => ∀ q, Function.Bijective (φ.app q P) where
  refl P h q := by
    have := E.subsingleton_of_sub_eq_univ q h
    have := E'.subsingleton_of_sub_eq_univ q h
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  homotopy f h H H' hP q := (φ.bijective_iff_of_pull q f (E.bijective_pull_of_homotopy q f h H H')
    (E'.bijective_pull_of_homotopy q f h H H')).1 (hP q)
  excision P A hA h := forall_congr' fun q => φ.bijective_iff_of_pull q (P.exciseIncl A hA)
    (E.excision q P A hA h) (E'.excision q P A hA h)
  pair P h1 h2 := EquivariantHomologyTheory.Transformation.forall_of_succ fun q =>
    AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (E.pull q ((subToSpace G).app P)) (E.cobd q P) (E.fromPair (q + 1) P)
      (E.pull (q + 1) ((subToSpace G).app P))
      (E'.pull q ((subToSpace G).app P)) (E'.cobd q P) (E'.fromPair (q + 1) P)
      (E'.pull (q + 1) ((subToSpace G).app P))
      (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _)
      (φ.app_pull _ _).symm (φ.app_cobd _ _).symm (φ.app_pull _ _).symm (φ.app_pull _ _).symm
      (E.ex_sub _ P) (E.ex_pair _ P) (E.ex_space _ P) (E'.ex_sub _ P) (E'.ex_pair _ P)
      (E'.ex_space _ P) (h2 _).2 (h1 _) (h2 _) (h1 _).1
  space P h1 h2 := EquivariantHomologyTheory.Transformation.forall_of_succ fun q =>
    AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (E.cobd q P) (E.fromPair (q + 1) P) (E.pull (q + 1) ((subToSpace G).app P))
      (E.cobd (q + 1) P)
      (E'.cobd q P) (E'.fromPair (q + 1) P) (E'.pull (q + 1) ((subToSpace G).app P))
      (E'.cobd (q + 1) P)
      (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _)
      (φ.app_cobd _ _).symm (φ.app_pull _ _).symm (φ.app_pull _ _).symm (φ.app_cobd _ _).symm
      (E.ex_pair _ P) (E.ex_space _ P) (E.ex_sub _ P) (E'.ex_pair _ P) (E'.ex_space _ P)
      (E'.ex_sub _ P) (h1 _).2 (h2 _) (h1 _) (h2 _).1
  triple P B hB hAB h1 h2 := EquivariantHomologyTheory.Transformation.forall_of_succ fun q =>
    AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (E.tripleCobd q P B hB) (E.pull (q + 1) (P.toReplaceSub B hB hAB))
      (E.pull (q + 1) (P.ofSetsIncl B hB)) (E.tripleCobd (q + 1) P B hB)
      (E'.tripleCobd q P B hB) (E'.pull (q + 1) (P.toReplaceSub B hB hAB))
      (E'.pull (q + 1) (P.ofSetsIncl B hB)) (E'.tripleCobd (q + 1) P B hB)
      (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _) (φ.app _ _)
      (φ.app_tripleCobd _ _ _ _).symm (φ.app_pull _ _).symm (φ.app_pull _ _).symm
      (φ.app_tripleCobd _ _ _ _).symm
      (E.exact_triple_left _ P hB hAB) (E.exact_triple_middle _ P hB hAB)
      (E.exact_triple_right _ P hB hAB) (E'.exact_triple_left _ P hB hAB)
      (E'.exact_triple_middle _ P hB hAB) (E'.exact_triple_right _ P hB hAB)
      (h1 _).2 (h2 _) (h1 _) (h2 _).1

end Transformation

end EquivariantCohomologyTheory

end TopComb
