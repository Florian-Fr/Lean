module

public import TopComb.Mackey.BredonHomology.Theory

/-!
# The condition on the subspaces in the excision axiom

The excision axiom of an equivariant homology theory `h_*` (T. tom Dieck, *Transformation Groups*,
de Gruyter 1987, II (9.1)) concerns the inclusions `(X ∖ A, U ∖ A) → (X, U)` for `A ⊆ U ⊆ X`. If
the maps `h_q(X ∖ A, U ∖ A) → h_q(X, U)` are injective whenever the closure of `A` lies in `U`,
then `h_q` vanishes on a point (`EquivariantHomologyTheory.subsingleton_point_of_excision`): take
`X = [0, 1]` and `A = U = {0}`. The axiom in `EquivariantHomologyTheory` therefore asks that the
closure of `A` lies in the interior of `U`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u w

variable {G : Type u} [Group G]

open GSpacePair

namespace EquivariantHomologyTheory

variable (E : EquivariantHomologyTheory.{u, w} G)

/-- `h_q(X, X) = 0`. -/
theorem subsingleton_of_sub_eq_univ (P : GSpacePair G) (hP : P.sub = Set.univ) (q : ℤ) :
    Subsingleton ((E.h q).obj P) := by
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by ring⟩
  have e : ∀ x, x ∈ P.sub := fun x => hP ▸ Set.mem_univ x
  let inv : (absSpace G).obj P ⟶ (absSub G).obj P :=
    ⟨⟨fun x => ⟨x, e x⟩, continuous_id.subtype_mk _⟩, fun _ _ => rfl, fun h => h.elim⟩
  have h1 : inv ≫ (subToSpace G).app P = 𝟙 _ := rfl
  have h2 : (subToSpace G).app P ≫ inv = 𝟙 _ := rfl
  have hsurj : ∀ (r : ℤ) x, ∃ y, (E.h r).map ((subToSpace G).app P) y = x := fun r x =>
    ⟨(E.h r).map inv x, by
      have := congrArg (E.h r).map h1
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at this
      exact ConcreteCategory.congr_hom this x⟩
  have hinj : ∀ (r : ℤ) y, (E.h r).map ((subToSpace G).app P) y = 0 → y = 0 := fun r y hy => by
    have := congrArg (E.h r).map h2
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at this
    have h := ConcreteCategory.congr_hom this y
    exact h.symm.trans ((congrArg ((E.h r).map inv) hy).trans (map_zero _))
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : (E.h (q + 1)).obj P, z = 0 := fun z => by
    have hz : (E.δ q).app P z = 0 := hinj q _ ((E.exact_sub q P _).2 ⟨z, rfl⟩)
    obtain ⟨w, rfl⟩ := (E.exact_pair q P z).1 hz
    exact (E.exact_space (q + 1) P w).2 (hsurj (q + 1) w)
  rw [key x, key y]

variable (G) in
/-- The point as a `G`-space. -/
abbrev excisionPoint : GSpacePair G :=
  discrete PUnit.{u + 1}

variable (G) in
/-- The pair `([0, 1], {0})` with the trivial action. -/
def intervalPair : GSpacePair G where
  carrier := (excisionPoint G).cylinder.carrier
  topology := (excisionPoint G).cylinder.topology
  action := (excisionPoint G).cylinder.action
  continuousAction := (excisionPoint G).cylinder.continuousAction
  sub := {x | x.2 = 0}
  smul_mem _ _ hx := hx

variable (G) in
/-- The point `1` of `(0, 1] = [0, 1] ∖ {0}`. -/
def pointToExcised : excisionPoint G ⟶ (intervalPair G).excise (intervalPair G).sub
    fun g _ hx => (intervalPair G).smul_mem g hx where
  toMap := @ContinuousMap.mk _ _ ⊥ _ (fun _ => ⟨(PUnit.unit, 1), fun h => one_ne_zero h⟩)
    continuous_bot
  map_smul _ _ := rfl
  mapsTo h := h.elim

variable (G) in
/-- The projection of `(0, 1]` to the point. -/
def excisedToPoint : (intervalPair G).excise (intervalPair G).sub
    (fun g _ hx => (intervalPair G).smul_mem g hx) ⟶ excisionPoint G where
  toMap := ⟨fun _ => PUnit.unit, continuous_const⟩
  map_smul _ _ := rfl
  mapsTo := fun {x} h => (x.2 h).elim

/-- **Excision for all `A` with closure in `U`, instead of the interior of `U`, implies that
`h_q` vanishes on a point.** -/
theorem subsingleton_point_of_excision (q : ℤ)
    (h : ∀ (P : GSpacePair G) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A),
      closure A ⊆ P.sub → Function.Injective ((E.h q).map (P.exciseIncl A hA))) :
    Subsingleton ((E.h q).obj (discrete PUnit.{u + 1})) := by
  let X := intervalPair G
  let A : Set X.carrier := X.sub
  have hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A := fun g _ hx => X.smul_mem g hx
  have hcl : IsClosed A := isClosed_eq continuous_snd continuous_const
  have hinj := h X A hA hcl.closure_eq.subset
  -- the composite `P → (0, 1] → ([0, 1], {0})` is `G`-homotopic to a map into `{0}`
  let F : (excisionPoint G).cylinder ⟶ X := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
  have hF : (excisionPoint G).cylinderIncl 1 ≫ F = pointToExcised G ≫ X.exciseIncl A hA := rfl
  have hhom := E.homotopy q ⟨F, rfl, rfl⟩ (f₀ := (excisionPoint G).cylinderIncl 0 ≫ F)
    (f₁ := (excisionPoint G).cylinderIncl 1 ≫ F)
  -- the pair of the point and the point
  let D : GSpacePair G := { excisionPoint G with sub := Set.univ, smul_mem := fun _ _ h => h }
  let a : excisionPoint G ⟶ D := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
  let b : D ⟶ X := ⟨((excisionPoint G).cylinderIncl 0).toMap, fun _ _ => rfl, fun _ => rfl⟩
  have hab : (excisionPoint G).cylinderIncl 0 ≫ F = a ≫ b := rfl
  have hD := E.subsingleton_of_sub_eq_univ D rfl q
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : (E.h q).obj (excisionPoint G), z = 0 := fun z => by
    have h0 : (E.h q).map (pointToExcised G ≫ X.exciseIncl A hA) z = 0 := by
      rw [← hF, ← hhom, hab, CategoryTheory.Functor.map_comp]
      exact (congrArg ((E.h q).map b) (Subsingleton.elim ((E.h q).map a z) 0)).trans (map_zero _)
    rw [CategoryTheory.Functor.map_comp] at h0
    have h1 : (E.h q).map (pointToExcised G) z = 0 := hinj (h0.trans (map_zero _).symm)
    have h2 : pointToExcised G ≫ excisedToPoint G = 𝟙 _ := rfl
    have h3 := congrArg (E.h q).map h2
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h3
    exact (ConcreteCategory.congr_hom h3 z).symm.trans
      ((congrArg ((E.h q).map (excisedToPoint G)) h1).trans (map_zero _))
  exact (key x).trans (key y).symm

end EquivariantHomologyTheory

end TopComb
