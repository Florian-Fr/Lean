module

public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import TopComb.Mackey.OrdinaryTheoryLie.FixedPointClasses

/-!
# Equivariant cohomology theories for topological groups

* `GCohomologyTheory G`: cohomology theories on the pairs of `G`-spaces for a topological group `G`,
  with the axioms dual to those of `GHomologyTheory G`;
* `GCohomologyTheory.IsOrdinary`: the dimension axiom `h^q(G/H) = 0` for `q ≠ 0` and closed `H`;
* `GCohomologyTheory.dual E I`: for an injective abelian group `I` the groups
  `Hom(E^q(X, A), I)` form a homology theory; it is ordinary if `E` is ordinary
  (`GCohomologyTheory.isOrdinary_dual`);
* `exists_factor_of_ker_le`, `exists_hom_of_dual`: a family of homomorphisms
  `Hom(B, I) → Hom(A, I)`, natural in the injective abelian group `I`, is given by a homomorphism
  `A → B`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Function

namespace TopComb

universe u v

/-! ### Injective abelian groups -/

section Injective

variable {A B : Type v} [AddCommGroup A] [AddCommGroup B] (I : AddCommGrpCat.{v}) [Injective I]

/-- A homomorphism `u : A → I` to an injective abelian group which vanishes on the kernel of
`g : A → B` factors through `g`. -/
theorem exists_factor_of_ker_le (g : A →+ B) (u : A →+ I) (h : ∀ x, g x = 0 → u x = 0) :
    ∃ w : B →+ I, w.comp g = u := by
  let k : A ⧸ g.ker →+ B := QuotientAddGroup.kerLift g
  have : Mono (AddCommGrpCat.ofHom k) :=
    (AddCommGrpCat.mono_iff_injective _).2 (QuotientAddGroup.kerLift_injective g)
  let l : A ⧸ g.ker →+ I := QuotientAddGroup.lift g.ker u h
  let w := Injective.factorThru (AddCommGrpCat.ofHom l) (AddCommGrpCat.ofHom k)
  refine ⟨w.hom, AddMonoidHom.ext fun x => ?_⟩
  exact ConcreteCategory.congr_hom (Injective.comp_factorThru (AddCommGrpCat.ofHom l)
    (AddCommGrpCat.ofHom k)) (x : A ⧸ g.ker)

/-- `Hom(-, I)` is exact for an injective abelian group `I`. -/
theorem exact_compHom_of_injective {A B D : Type v} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] {f : A →+ B} {g : B →+ D} (hfg : Function.Exact f g) :
    Function.Exact (fun w : D →+ I => w.comp g) (fun u : B →+ I => u.comp f) := by
  intro x
  constructor
  · intro hx
    exact exists_factor_of_ker_le I g x fun y hy => by
      obtain ⟨z, rfl⟩ := (hfg y).1 hy
      exact DFunLike.congr_fun hx z
  · rintro ⟨w, rfl⟩
    exact AddMonoidHom.ext fun z => (congrArg w ((hfg _).2 ⟨z, rfl⟩)).trans (map_zero w)

end Injective

/-- Homomorphisms to injective abelian groups separate the elements of an abelian group. -/
theorem eq_of_forall_injective {B : Type v} [AddCommGroup B] {x y : B}
    (h : ∀ (I : AddCommGrpCat.{v}) [Injective I] (f : B →+ I), f x = f y) : x = y :=
  (AddCommGrpCat.mono_iff_injective _).1 (Injective.ι_mono (X := AddCommGrpCat.of B))
    (h (Injective.under (AddCommGrpCat.of B)) (Injective.ι (AddCommGrpCat.of B)).hom)

/-- **Homomorphisms from their duals.** A family of homomorphisms `t_I : Hom(B, I) → Hom(A, I)`, for
the injective abelian groups `I`, which is natural in `I` is given by a unique homomorphism
`T : A → B`, that is, `t_I(f) = f ∘ T`. -/
theorem exists_hom_of_dual {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    (t : ∀ (I : AddCommGrpCat.{v}) [Injective I], (B →+ I) → (A →+ I))
    (ht : ∀ (I J : AddCommGrpCat.{v}) [Injective I] [Injective J] (α : I →+ J) (f : B →+ I),
      t J (α.comp f) = α.comp (t I f))
    (ht0 : ∀ (I : AddCommGrpCat.{v}) [Injective I], t I 0 = 0) :
    ∃ T : A →+ B, ∀ (I : AddCommGrpCat.{v}) [Injective I] (f : B →+ I), t I f = f.comp T := by
  let I₀ := Injective.under (AddCommGrpCat.of B)
  let i : B →+ I₀ := (Injective.ι (AddCommGrpCat.of B)).hom
  have hi : Injective i := (AddCommGrpCat.mono_iff_injective _).1
    (Injective.ι_mono (X := AddCommGrpCat.of B))
  let Q := AddCommGrpCat.of (I₀ ⧸ i.range)
  let I₁ := Injective.under Q
  let j : I₀ →+ I₁ := (Injective.ι Q).hom.comp (QuotientAddGroup.mk' i.range)
  have hj : ∀ x, j x = 0 → x ∈ i.range := fun x hx => by
    refine (QuotientAddGroup.eq_zero_iff x).1 ?_
    exact (AddCommGrpCat.mono_iff_injective _).1 (Injective.ι_mono (X := Q))
      (hx.trans (map_zero _).symm)
  have hji : j.comp i = 0 := AddMonoidHom.ext fun x => by
    refine (congrArg (Injective.ι Q).hom ?_).trans (map_zero _)
    exact (QuotientAddGroup.eq_zero_iff (i x)).2 ⟨x, rfl⟩
  have h1 : ∀ a, t I₀ i a ∈ i.range := fun a => hj _ (by
    have h2 := ht I₀ I₁ j i
    rw [hji, ht0] at h2
    exact (DFunLike.congr_fun h2 a).symm)
  let e := AddMonoidHom.ofInjective hi
  let T : A →+ B := e.symm.toAddMonoidHom.comp ((t I₀ i).codRestrict i.range h1)
  have hT : i.comp T = t I₀ i := AddMonoidHom.ext fun a =>
    congrArg Subtype.val (e.apply_symm_apply ⟨t I₀ i a, h1 a⟩)
  refine ⟨T, fun I _ f => ?_⟩
  obtain ⟨g, rfl⟩ := exists_factor_of_ker_le I i f fun x hx => by
    rw [hi (hx.trans (map_zero i).symm), map_zero]
  rw [ht I₀ I g i, ← hT]
  rfl

/-! ### Cohomology theories -/

/-- An **equivariant cohomology theory** for the topological group `G`: contravariant functors
`h^q`, `q ∈ ℤ`, from pairs of `G`-spaces to abelian groups and natural connecting homomorphisms
`h^q(A) → h^{q+1}(X, A)` such that the long sequence of every pair is exact, `G`-homotopic maps of
pairs induce equal homomorphisms, and excision holds: if `S`, `B` are `G`-subspaces of `X` and the
closure of `X ∖ S` lies in the interior of `B`, then `h^q(X, B) → h^q(S, S ∩ B)` is an
isomorphism. -/
structure GCohomologyTheory (G : Type u) [Group G] [TopologicalSpace G] where
  /-- The functors `h^q`. -/
  h : ℤ → (GTopPair G)ᵒᵖ ⥤ AddCommGrpCat.{v}
  /-- The connecting homomorphisms `h^q(A) → h^{q+1}(X, A)`. -/
  δ : ∀ q, (GTopPair.absSub G).op ⋙ h q ⟶ h (q + 1)
  /-- Exactness at `h^{q+1}(X, A)`. -/
  exact_pair : ∀ q P, Function.Exact ((δ q).app (op P))
    ((h (q + 1)).map ((GTopPair.spaceToPair G).app P).op)
  /-- Exactness at `h^q(X)`. -/
  exact_space : ∀ q P, Function.Exact ((h q).map ((GTopPair.spaceToPair G).app P).op)
    ((h q).map ((GTopPair.subToSpace G).app P).op)
  /-- Exactness at `h^q(A)`. -/
  exact_sub : ∀ q P, Function.Exact ((h q).map ((GTopPair.subToSpace G).app P).op)
    ((δ q).app (op P))
  /-- `G`-homotopic maps of pairs induce equal homomorphisms. -/
  homotopy : ∀ q {P Q : GTopPair G} {f₀ f₁ : P ⟶ Q}, GTopPair.GHomotopic f₀ f₁ →
    (h q).map f₀.op = (h q).map f₁.op
  /-- Excision. -/
  excision : ∀ q (P : GTopPair G) (S : SubMulAction G P.carrier),
    closure (S : Set P.carrier)ᶜ ⊆ interior P.sub →
      Function.Bijective ((h q).map (GTopPair.withinToPair S P.sub).op)

namespace GCohomologyTheory

variable {G : Type u} [Group G] [TopologicalSpace G] (E : GCohomologyTheory.{u, v} G)

open GTopPair

/-- The homomorphism `h^q(f) : h^q(Q) → h^q(P)` of a map of pairs `f : P → Q`. -/
def map (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) : (E.h q).obj (op Q) →+ (E.h q).obj (op P) :=
  ((E.h q).map f.op).hom

/-- The connecting homomorphism `h^q(A) → h^{q+1}(X, A)`. -/
def d (q : ℤ) (P : GTopPair G) : (E.h q).obj (op (ofSpace P.sub)) →+ (E.h (q + 1)).obj (op P) :=
  ((E.δ q).app (op P)).hom

theorem map_id (q : ℤ) (P : GTopPair G) (x : (E.h q).obj (op P)) : E.map q (𝟙 P) x = x :=
  ConcreteCategory.congr_hom ((E.h q).map_id (op P)) x

theorem map_map (q : ℤ) {P Q R : GTopPair G} (f : P ⟶ Q) (f' : Q ⟶ R) (x : (E.h q).obj (op R)) :
    E.map q f (E.map q f' x) = E.map q (f ≫ f') x :=
  (ConcreteCategory.congr_hom ((E.h q).map_comp f'.op f.op) x).symm

theorem d_map (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) (x : (E.h q).obj (op (ofSpace Q.sub))) :
    E.d q P (E.map q (ofMap (subMap f)) x) = E.map (q + 1) f (E.d q Q x) :=
  ConcreteCategory.congr_hom ((E.δ q).naturality f.op) x

/-- **The dimension axiom** for a cohomology theory: `h^q(G/H) = 0` for all closed subgroups `H`
and `q ≠ 0`. A theory with this property is called ordinary. -/
def IsOrdinary [IsTopologicalGroup G] : Prop :=
  ∀ (q : ℤ) (H : Subgroup G), IsClosed (H : Set G) → q ≠ 0 →
    Subsingleton ((E.h q).obj (op (ofSpace (G ⧸ H))))

/-! ### The dual homology theories -/

section Dual

variable (I : AddCommGrpCat.{v}) [Injective I]

/-- **The dual homology theory** `(X, A) ↦ Hom(E^q(X, A), I)` of a cohomology theory `E`, for an
injective abelian group `I`. -/
def dual : GHomologyTheory.{v} G where
  h q :=
    { obj := fun P => AddCommGrpCat.of ((E.h q).obj (op P) →+ I)
      map := fun f => AddCommGrpCat.ofHom (AddMonoidHom.compHom' (E.map q f))
      map_id := fun P => by
        ext x y
        exact congrArg x (E.map_id q P y)
      map_comp := fun f f' => by
        ext x y
        exact congrArg x (E.map_map q f f' y).symm }
  δ q :=
    { app := fun P => AddCommGrpCat.ofHom (AddMonoidHom.compHom' (E.d q P))
      naturality := fun P Q f => by
        ext x
        exact AddMonoidHom.ext fun y => congrArg x (E.d_map q f y).symm }
  exact_sub q P := exact_compHom_of_injective I (E.exact_sub q P)
  exact_space q P := exact_compHom_of_injective I (E.exact_space q P)
  exact_pair q P := exact_compHom_of_injective I (E.exact_pair q P)
  homotopy q P Q f₀ f₁ H := by
    have h1 : E.map q f₀ = E.map q f₁ := congrArg AddCommGrpCat.Hom.hom (E.homotopy q H)
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x : (E.h q).obj (op P) →+ I =>
      AddMonoidHom.ext fun y => congrArg x (DFunLike.congr_fun h1 y))
  excision q P S hS := by
    have hb : Bijective (E.map q (withinToPair S P.sub : within S P.sub ⟶ P)) := E.excision q P S hS
    let e := AddEquiv.ofBijective _ hb
    change Bijective fun x : (E.h q).obj (op (within S P.sub)) →+ I =>
      x.comp (E.map q (withinToPair S P.sub))
    exact bijective_iff_has_inverse.2 ⟨fun x => x.comp e.symm.toAddMonoidHom,
      fun x => AddMonoidHom.ext fun y => congrArg x (e.apply_symm_apply y),
      fun x => AddMonoidHom.ext fun y => congrArg x (e.symm_apply_apply y)⟩

/-- An element of the dual theory as a homomorphism. -/
abbrev dualHom {q : ℤ} {P : GTopPair G} (x : ((E.dual I).h q).obj P) : (E.h q).obj (op P) →+ I := x

theorem dual_map (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) (x : (E.h q).obj (op P) →+ I) :
    (E.dual I).map q f x = x.comp (E.map q f) := rfl

theorem dual_d (q : ℤ) (P : GTopPair G) (x : (E.h (q + 1)).obj (op P) →+ I) :
    (E.dual I).d q P x = x.comp (E.d q P) := rfl

variable {E}

theorem isOrdinary_dual [IsTopologicalGroup G] (hE : E.IsOrdinary) : (E.dual I).IsOrdinary :=
  fun q H hH hq => by
    have := hE q H hH hq
    exact inferInstanceAs (Subsingleton ((E.h q).obj (op (ofSpace (G ⧸ H))) →+ I))

end Dual

end GCohomologyTheory

end TopComb
