module

public import TopComb.Mackey.CoefficientSystems.OrdinaryTransformation
public import Mathlib.Algebra.Module.CharacterModule

/-!
# The character dual of an equivariant cohomology theory

The groups `Hom(h^q(X, A), ℚ/ℤ)` of an equivariant cohomology theory `h^*` form an equivariant
homology theory (`EquivariantCohomologyTheory.characterDual`). The characters separate the elements
and detect exactness and bijectivity, so identities in homology theories can be transferred to
cohomology theories. In this way the fundamental classes of simplices are obtained for cohomology:

* `EquivariantCohomologyTheory.exists_simplexClass`: `h^q(S) ≅ h^{q+n}(S × (Δⁿ, ∂Δⁿ))` for pairs `S`
  of discrete `G`-spaces, dual to the isomorphism in homology;
* `EquivariantCohomologyTheory.cellClass`: `h^q(W_n, V_n) ≅ h^{q+n}(F_{n+1}, F_n)` for the
  filtration of the realization of a family of singular simplices;
* `EquivariantCohomologyTheory.simplexSetCobd`: the coboundary, the alternating sum of the faces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology Opposite
open Convexity (StdSimplex)

namespace TopComb

universe u w w'

section Characters

variable {A : Type*} {B : Type*} {C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The homomorphism of character groups induced by a homomorphism. -/
abbrev characterMap (f : A →+ B) : CharacterModule B →+ CharacterModule A where
  toFun χ := χ.comp f
  map_zero' := rfl
  map_add' _ _ := rfl

theorem bijective_characterMap_iff (f : A →+ B) :
    Function.Bijective (characterMap f) ↔ Function.Bijective f :=
  CharacterModule.dual_bijective_iff_bijective (R := ℤ) (f := f.toIntLinearMap)

theorem surjective_of_injective_characterMap (f : A →+ B)
    (h : Function.Injective (characterMap f)) : Function.Surjective f :=
  CharacterModule.surjective_of_dual_injective (R := ℤ) f.toIntLinearMap h

/-- A subgroup which contains an element whenever every character of the subgroup does. -/
theorem mem_of_forall_character (H : AddSubgroup B) (b : B)
    (h : ∀ χ : CharacterModule B, (∀ x ∈ H, χ x = 0) → χ b = 0) : b ∈ H := by
  refine (QuotientAddGroup.eq_zero_iff b).1 (CharacterModule.eq_zero_of_character_apply fun χ => ?_)
  exact h (AddMonoidHom.comp (M := B) χ (QuotientAddGroup.mk' H)) fun x hx =>
    (congrArg χ ((QuotientAddGroup.eq_zero_iff x).2 hx)).trans (map_zero χ)

theorem exact_of_characterMap (f : A →+ B) (g : B →+ C)
    (h : Function.Exact (characterMap g) (characterMap f)) : Function.Exact f g := by
  intro b
  constructor
  · intro hb
    refine mem_of_forall_character f.range b fun χ hχ => ?_
    obtain ⟨ξ, rfl⟩ := (h χ).1 (AddMonoidHom.ext fun a => hχ _ ⟨a, rfl⟩)
    exact (congrArg ξ hb).trans (map_zero ξ)
  · rintro ⟨a, rfl⟩
    refine CharacterModule.eq_zero_of_character_apply fun ξ => ?_
    exact DFunLike.congr_fun ((h (characterMap g ξ)).2 ⟨ξ, rfl⟩) a

theorem exact_characterMap (f : A →+ B) (g : B →+ C) (h : Function.Exact f g) :
    Function.Exact (characterMap g) (characterMap f) := by
  intro χ
  constructor
  · intro hχ
    have h1 : g.ker ≤ χ.ker := fun b hb => by
      obtain ⟨a, rfl⟩ := (h b).1 hb
      exact DFunLike.congr_fun hχ a
    have h2 : Function.Injective (QuotientAddGroup.kerLift g) :=
      QuotientAddGroup.kerLift_injective g
    obtain ⟨ξ, hξ⟩ := CharacterModule.dual_surjective_of_injective (R := ℤ)
      (QuotientAddGroup.kerLift g).toIntLinearMap h2 (QuotientAddGroup.lift g.ker χ h1)
    exact ⟨ξ, AddMonoidHom.ext fun b => DFunLike.congr_fun hξ (QuotientAddGroup.mk b)⟩
  · rintro ⟨ξ, rfl⟩
    exact AddMonoidHom.ext fun a => (congrArg ξ ((h _).2 ⟨a, rfl⟩)).trans (map_zero ξ)

end Characters

variable {G : Type u} [Group G]

open GSpacePair

namespace EquivariantCohomologyTheory

variable (E : EquivariantCohomologyTheory.{u, w} G)

/-- The homomorphism of `ℤ`-modules induced on characters. -/
abbrev characterHom {A B : ModuleCat.{w} ℤ} (f : A ⟶ B) :
    ModuleCat.of ℤ (CharacterModule B) ⟶ ModuleCat.of ℤ (CharacterModule A) :=
  ModuleCat.ofHom (CharacterModule.dual f.hom)

/-- **The character dual** `Hom(h^q(X, A), ℚ/ℤ)` of an equivariant cohomology theory is an
equivariant homology theory. -/
def characterDual : EquivariantHomologyTheory.{u, w} G where
  h q :=
    { obj := fun P => ModuleCat.of ℤ (CharacterModule ((E.h q).obj (op P)))
      map := fun f => characterHom ((E.h q).map f.op)
      map_id := fun P => by
        rw [op_id, (E.h q).map_id]
        rfl
      map_comp := fun f g => by
        rw [op_comp, (E.h q).map_comp]
        rfl }
  δ q :=
    { app := fun P => characterHom ((E.δ q).app (op P))
      naturality := fun P Q f => ModuleCat.hom_ext (LinearMap.ext fun χ =>
        AddMonoidHom.ext fun x => congrArg χ
          (ConcreteCategory.congr_hom ((E.δ q).naturality f.op) x).symm) }
  exact_sub q P := exact_characterMap _ _ (E.ex_sub q P)
  exact_space q P := exact_characterMap _ _ (E.ex_space q P)
  exact_pair q P := exact_characterMap _ _ (E.ex_pair q P)
  homotopy q _ _ _ _ H := congrArg characterHom (E.homotopy q H)
  excision q P A hA h := (bijective_characterMap_iff
    (E.pull q (P.exciseIncl A hA))).2 (E.excision q P A hA h)

variable (q : ℤ) {P Q : GSpacePair G}

/-- **The evaluation** of a character of `h^q(X, A)` at an element. -/
def ev : (E.h q).obj (op P) →+ (E.characterDual.h q).obj P →+ AddCircle (1 : ℚ) where
  toFun x :=
    { toFun := fun χ : CharacterModule ((E.h q).obj (op P)) => χ x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_zero' := AddMonoidHom.ext fun χ : CharacterModule ((E.h q).obj (op P)) => map_zero χ
  map_add' x y := AddMonoidHom.ext fun χ : CharacterModule ((E.h q).obj (op P)) => map_add χ x y

theorem ev_push (f : P ⟶ Q) (χ : (E.characterDual.h q).obj P) (x : (E.h q).obj (op Q)) :
    E.ev q x (E.characterDual.push q f χ) = E.ev q (E.pull q f x) χ := rfl

theorem ev_bd (χ : (E.characterDual.h (q + 1)).obj P) (x : (E.h q).obj (op ((absSub G).obj P))) :
    E.ev q x (E.characterDual.bd q P χ) = E.ev (q + 1) (E.cobd q P x) χ := rfl

theorem ev_ext {x y : (E.h q).obj (op P)} (h : ∀ χ, E.ev q x χ = E.ev q y χ) : x = y := by
  refine sub_eq_zero.1 (CharacterModule.eq_zero_of_character_apply fun χ => ?_)
  exact (map_sub χ x y).trans (sub_eq_zero.2 (h χ))

/-- A subgroup which contains an element whenever every character of the subgroup does. -/
theorem mem_of_forall_ev (H : AddSubgroup ((E.h q).obj (op P))) (x : (E.h q).obj (op P))
    (h : ∀ χ, (∀ y ∈ H, E.ev q y χ = 0) → E.ev q x χ = 0) : x ∈ H :=
  mem_of_forall_character H x h

theorem dual_ext {χ ξ : (E.characterDual.h q).obj P} (h : ∀ x, E.ev q x χ = E.ev q x ξ) : χ = ξ :=
  AddMonoidHom.ext (M := (E.h q).obj (op P)) h

theorem subsingleton_of_characterDual (h : Subsingleton ((E.characterDual.h q).obj P)) :
    Subsingleton ((E.h q).obj (op P)) :=
  subsingleton_of_forall_eq 0 fun x => E.ev_ext q fun χ => by
    rw [Subsingleton.elim χ 0, map_zero, map_zero]

theorem subsingleton_characterDual (h : Subsingleton ((E.h q).obj (op P))) :
    Subsingleton ((E.characterDual.h q).obj P) :=
  subsingleton_of_forall_eq 0 fun χ => E.dual_ext q fun x => by
    rw [Subsingleton.elim x 0, map_zero]
    rfl

section Simplex

variable (S : GSpacePair G) [DiscreteTopology S.carrier]

/-- **The fundamental classes of the simplices in cohomology**: there is an isomorphism
`h^q(S) ≅ h^{q+n}(S × (Δⁿ, ∂Δⁿ))` which is dual to the isomorphism for the character dual. -/
theorem exists_simplexClass (n : ℕ) : ∃ e : (E.h q).obj (op S) ≃+
    (E.h (simplexDegree q n)).obj (op (simplexPair S (simplexBoundary n))),
    ∀ χ c, E.ev _ (e c) (E.characterDual.simplexClass q S n χ) = E.ev q c χ := by
  induction n with
  | zero =>
    let i := simplexZeroIso S
    refine ⟨{ E.pull q i.inv with
      invFun := E.pull q i.hom
      left_inv := E.pull_hom_inv q i
      right_inv := E.pull_inv_hom q i }, fun χ c => ?_⟩
    exact congrArg (E.ev q · χ) (E.pull_hom_inv q i c)
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    let r := simplexDegree q n
    let D := E.characterDual
    let p := E.pull r (facePairMap S {0}ᶜ univ (0 : Fin (n + 2)) trivial)
    let b := E.tripleCobd r (simplexPair S (simplexFaces {0}ᶜ))
      (simplexPair S (simplexBoundary (n + 1))).sub (simplexPair_smul_mem S _)
    have hp : Function.Bijective p := (bijective_characterMap_iff p).1
      (D.bijective_facePairMap r S (s := {0}ᶜ) (t := univ) (j := 0)
        (fun h => h rfl) (by ext j; simp [em]))
    have hb : Function.Bijective b := (bijective_characterMap_iff b).1
      (D.bijective_simplexBd_horn r S)
    refine ⟨e.trans ((AddEquiv.ofBijective p hp).symm.trans (AddEquiv.ofBijective b hb)),
      fun χ c => ?_⟩
    obtain ⟨y, hy⟩ := hp.2 (e c)
    have h1 : (AddEquiv.ofBijective p hp).symm (e c) = y := (AddEquiv.symm_apply_eq _).2 hy.symm
    have h2 := D.simplexBd_horn_susp r S (D.simplexClass q S n χ)
    refine Eq.trans (congrArg (fun z => E.ev (r + 1) (b z) (D.simplexClass q S (n + 1) χ)) h1) ?_
    refine (congrArg (E.ev r y) h2).trans (Eq.trans ?_ (he χ c))
    exact congrArg (E.ev r · (D.simplexClass q S n χ)) hy

/-- The isomorphism `h^q(S) ≅ h^{q+n}(S × (Δⁿ, ∂Δⁿ))`. -/
def simplexClass (n : ℕ) : (E.h q).obj (op S) ≃+
    (E.h (simplexDegree q n)).obj (op (simplexPair S (simplexBoundary n))) :=
  (E.exists_simplexClass q S n).choose

end Simplex

section Cells

open SimplexFamily

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (W V : SimplexFamily G X)

/-- **The isomorphisms** `h^q(W_n, V_n) ≅ h^{q+n}(F_{n+1}, F_n)` for the filtration of the
realization. -/
def cellClass (n : ℕ) : (E.h q).obj (op (W.simplexSet V n)) ≃+
    (E.h (simplexDegree q n)).obj (op (subPair (W.level V (n + 1)) (W.level V n))) :=
  (E.simplexClass q (W.simplexSet V n) n).trans
    (AddEquiv.ofBijective _ (E.excisiveMaps.characteristicMap W V n (simplexDegree q n))).symm

theorem ev_cellClass (n : ℕ) (χ : (E.characterDual.h q).obj (W.simplexSet V n))
    (c : (E.h q).obj (op (W.simplexSet V n))) :
    E.ev _ (E.cellClass q W V n c) (E.characterDual.cellClass q W V n χ) = E.ev q c χ := by
  let p := AddEquiv.ofBijective _ (E.excisiveMaps.characteristicMap W V n (simplexDegree q n))
  refine Eq.trans ?_ ((E.exists_simplexClass q (W.simplexSet V n) n).choose_spec χ c)
  exact congrArg
    (E.ev (simplexDegree q n) · (E.characterDual.simplexClass q (W.simplexSet V n) n χ))
    (p.apply_symm_apply _)

/-- The coboundary `h^q(W_n, V_n) → h^q(W_{n+1}, V_{n+1})`, the alternating sum of the faces. -/
def simplexSetCobd (n : ℕ) : (E.h q).obj (op (W.simplexSet V n)) →+
    (E.h q).obj (op (W.simplexSet V (n + 1))) :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • E.pull q (W.simplexSetFace V n j)

theorem simplexSetCobd_apply (n : ℕ) (c : (E.h q).obj (op (W.simplexSet V n))) :
    E.simplexSetCobd q W V n c =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • E.pull q (W.simplexSetFace V n j) c := by
  rw [simplexSetCobd, AddMonoidHom.finsetSum_apply]
  rfl

theorem ev_simplexSetBd (n : ℕ) (χ : (E.characterDual.h q).obj (W.simplexSet V (n + 1)))
    (c : (E.h q).obj (op (W.simplexSet V n))) :
    E.ev q c (E.characterDual.simplexSetBd q W V n χ) = E.ev q (E.simplexSetCobd q W V n c) χ := by
  rw [simplexSetCobd_apply, EquivariantHomologyTheory.simplexSetBd_apply, map_sum, map_sum,
    AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul]
  rfl

end Cells

end EquivariantCohomologyTheory

end TopComb
