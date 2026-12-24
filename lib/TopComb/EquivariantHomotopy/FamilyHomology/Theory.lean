module

public import TopComb.EquivariantHomotopy.FamilyHomology.Pairs
public import TopComb.EquivariantHomotopy.FamilyHomology.LongExact
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Group.Action.Sigma

/-!
# Equivariant homology theories for a topological group

An (unstable) equivariant homology theory in the sense of T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987), Sections II.6 and II.7, in the form for pairs of `G`-spaces.

* `GHomologyTheory G`: functors `h_q`, `q ∈ ℤ`, from pairs of `G`-spaces to abelian groups with a
  connecting homomorphism, the long exact sequence, homotopy invariance and excision;
* `GHomologyTheory.IsAdditive`: `h_q` takes disjoint unions of `G`-spaces to direct sums;
* `GHomologyTheory.Hom h k`: natural transformations of homology theories, that is, natural
  transformations `h_q → k_q` commuting with the connecting homomorphisms;
* `GHomologyTheory.Hom.IsIsoOn t P`: `t` is an isomorphism on the pair `P` in all degrees, with the
  two-out-of-three rule for `(A, ∅)`, `(X, ∅)`, `(X, A)` (`isIsoOn_pair`, `isIsoOn_space`,
  `isIsoOn_sub`), retracts (`IsIsoOn.of_retract`), excision (`isIsoOn_within_iff`), open unions
  (`isIsoOn_of_isOpen_union`) and disjoint unions (`isIsoOn_sigma`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set unitInterval

namespace TopComb

universe v u

/-- The action of `G` on a disjoint union of `G`-spaces is continuous. -/
instance continuousSMul_sigma_of_forall {G : Type*} [Group G] [TopologicalSpace G] {J : Type*}
    {X : J → Type*} [∀ j, TopologicalSpace (X j)] [∀ j, MulAction G (X j)]
    [∀ j, ContinuousSMul G (X j)] : ContinuousSMul G (Σ j, X j) where
  continuous_smul := by
    have h : Continuous fun p : Σ j, G × X j => (⟨p.1, p.2.1 • p.2.2⟩ : Σ j, X j) :=
      continuous_sigma fun j => continuous_sigmaMk.comp continuous_smul
    refine continuous_iff_continuousAt.2 fun ⟨g, ⟨j, x⟩⟩ => ?_
    have he : Topology.IsOpenEmbedding (Prod.map id (Sigma.mk j) : G × X j → G × Σ j, X j) :=
      Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.sigmaMk
    refine (he.continuousAt_iff (x := (g, x))).1 ?_
    exact (continuous_sigmaMk.comp continuous_smul).continuousAt

/-- An **equivariant homology theory** for the topological group `G`: functors `h_q`, `q ∈ ℤ`, from
pairs of `G`-spaces to abelian groups and natural connecting homomorphisms
`h_{q+1}(X, A) → h_q(A)` such that the long sequence of every pair is exact, `G`-homotopic maps of
pairs induce equal homomorphisms, and excision holds: if `S`, `B` are `G`-subspaces of `X` and the
closure of `X ∖ S` lies in the interior of `B`, then `h_q(S, S ∩ B) → h_q(X, B)` is an
isomorphism. -/
structure GHomologyTheory (G : Type u) [Group G] [TopologicalSpace G] where
  /-- The functors `h_q`. -/
  h : ℤ → GTopPair G ⥤ AddCommGrpCat.{v}
  /-- The connecting homomorphisms `h_{q+1}(X, A) → h_q(A)`. -/
  δ : ∀ q, h (q + 1) ⟶ GTopPair.absSub G ⋙ h q
  /-- Exactness at `h_q(A)`. -/
  exact_sub : ∀ q P, Function.Exact ((δ q).app P) ((h q).map ((GTopPair.subToSpace G).app P))
  /-- Exactness at `h_q(X)`. -/
  exact_space : ∀ q P, Function.Exact ((h q).map ((GTopPair.subToSpace G).app P))
    ((h q).map ((GTopPair.spaceToPair G).app P))
  /-- Exactness at `h_q(X, A)`. -/
  exact_pair : ∀ q P, Function.Exact ((h (q + 1)).map ((GTopPair.spaceToPair G).app P))
    ((δ q).app P)
  /-- `G`-homotopic maps of pairs induce equal homomorphisms. -/
  homotopy : ∀ q {P Q : GTopPair G} {f₀ f₁ : P ⟶ Q}, GTopPair.GHomotopic f₀ f₁ →
    (h q).map f₀ = (h q).map f₁
  /-- Excision. -/
  excision : ∀ q (P : GTopPair G) (S : SubMulAction G P.carrier),
    closure (S : Set P.carrier)ᶜ ⊆ interior P.sub →
      Function.Bijective ((h q).map (GTopPair.withinToPair S P.sub))

namespace GHomologyTheory

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### The homomorphisms of a homology theory -/

section Maps

variable (h : GHomologyTheory.{v} G)

/-- The homomorphism `h_q(f) : h_q(P) → h_q(Q)` of a map of pairs `f`. -/
def map (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) : (h.h q).obj P →+ (h.h q).obj Q :=
  ((h.h q).map f).hom

/-- The connecting homomorphism `h_{q+1}(X, A) → h_q(A)`. -/
def d (q : ℤ) (P : GTopPair G) : (h.h (q + 1)).obj P →+ (h.h q).obj (GTopPair.ofSpace P.sub) :=
  ((h.δ q).app P).hom

theorem map_id (q : ℤ) (P : GTopPair G) (z : (h.h q).obj P) : h.map q (𝟙 P) z = z := by
  change (h.h q).map (𝟙 P) z = z
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem map_map (q : ℤ) {P Q R : GTopPair G} (f : P ⟶ Q) (f' : Q ⟶ R) (z : (h.h q).obj P) :
    h.map q f' (h.map q f z) = h.map q (f ≫ f') z := by
  change _ = (h.h q).map (f ≫ f') z
  rw [Functor.map_comp]
  rfl

theorem d_map (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) (z : (h.h (q + 1)).obj P) :
    h.d q Q (h.map (q + 1) f z) = h.map q (GTopPair.ofMap (GTopPair.subMap f)) (h.d q P z) :=
  ConcreteCategory.congr_hom ((h.δ q).naturality f) z

theorem map_eq_of_gHomotopic (q : ℤ) {P Q : GTopPair G} {f₀ f₁ : P ⟶ Q}
    (H : GTopPair.GHomotopic f₀ f₁) : h.map q f₀ = h.map q f₁ :=
  congrArg AddCommGrpCat.Hom.hom (h.homotopy q H)

theorem exact_d_map (q : ℤ) (P : GTopPair G) :
    Function.Exact (h.d q P) (h.map q (GTopPair.fromSub P)) :=
  h.exact_sub q P

theorem exact_map_map (q : ℤ) (P : GTopPair G) :
    Function.Exact (h.map q (GTopPair.fromSub P)) (h.map q (GTopPair.toPair P)) :=
  h.exact_space q P

theorem exact_map_d (q : ℤ) (P : GTopPair G) :
    Function.Exact (h.map (q + 1) (GTopPair.toPair P)) (h.d q P) :=
  h.exact_pair q P

/-- If a composite of maps of pairs is homotopic to the identity, the induced homomorphisms compose
to the identity. -/
theorem map_map_of_gHomotopic (q : ℤ) {P Q : GTopPair G} {f : P ⟶ Q} {f' : Q ⟶ P}
    (H : GTopPair.GHomotopic (f ≫ f') (𝟙 P)) (z : (h.h q).obj P) :
    h.map q f' (h.map q f z) = z := by
  rw [map_map, h.map_eq_of_gHomotopic q H, map_id]

/-- A `G`-homotopy equivalence of pairs induces isomorphisms. -/
theorem bijective_map_of_gHomotopic (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) (f' : Q ⟶ P)
    (h₁ : GTopPair.GHomotopic (f ≫ f') (𝟙 P)) (h₂ : GTopPair.GHomotopic (f' ≫ f) (𝟙 Q)) :
    Function.Bijective (h.map q f) :=
  Function.bijective_iff_has_inverse.2 ⟨h.map q f', h.map_map_of_gHomotopic q h₁,
    h.map_map_of_gHomotopic q h₂⟩

/-- An isomorphism of pairs induces isomorphisms. -/
theorem bijective_map_of_inverse (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) (f' : Q ⟶ P)
    (h₁ : ∀ x, f'.toMap (f.toMap x) = x) (h₂ : ∀ x, f.toMap (f'.toMap x) = x) :
    Function.Bijective (h.map q f) := by
  refine h.bijective_map_of_gHomotopic q f f' ?_ ?_
  · rw [show f ≫ f' = 𝟙 P from GTopPair.hom_ext h₁]
    exact .refl _
  · rw [show f' ≫ f = 𝟙 Q from GTopPair.hom_ext h₂]
    exact .refl _

end Maps

/-- The disjoint union of a family of `G`-spaces, as a pair with empty subspace. -/
abbrev sigmaSpace {J : Type u} (X : J → Type u) [∀ j, TopologicalSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, ContinuousSMul G (X j)] : GTopPair G :=
  GTopPair.ofSpace (Σ j, X j)

/-- The inclusion of a summand of a disjoint union of `G`-spaces. -/
abbrev sigmaIncl {J : Type u} (X : J → Type u) [∀ j, TopologicalSpace (X j)]
    [∀ j, MulAction G (X j)] [∀ j, ContinuousSMul G (X j)] (j : J) :
    (GTopPair.ofSpace (X j) : GTopPair G) ⟶ sigmaSpace X where
  toMap := ⟨⟨Sigma.mk j, continuous_sigmaMk⟩, fun _ _ => rfl⟩
  mapsTo _ h := h.elim

open scoped Classical in
/-- A homology theory is **additive** if for every family `(X_j)` of `G`-spaces the inclusions of
the summands induce an isomorphism `⨁_j h_q(X_j) ≅ h_q(⨿_j X_j)`. -/
def IsAdditive (h : GHomologyTheory.{v} G) : Prop :=
  ∀ (q : ℤ) (J : Type u) (X : J → Type u) [∀ j, TopologicalSpace (X j)] [∀ j, MulAction G (X j)]
    [∀ j, ContinuousSMul G (X j)],
    Function.Bijective (DirectSum.toAddMonoid (β := fun j => (h.h q).obj (GTopPair.ofSpace (X j)))
      fun j => ((h.h q).map (sigmaIncl X j)).hom)

/-- The long exact sequence of the pair `P`. -/
def longExactSeq (h : GHomologyTheory.{v} G) (P : GTopPair G) : LongExactSeq.{v} where
  A q := (h.h q).obj ((GTopPair.absSub G).obj P)
  X q := (h.h q).obj ((GTopPair.absSpace G).obj P)
  P q := (h.h q).obj P
  i q := ((h.h q).map ((GTopPair.subToSpace G).app P)).hom
  j q := ((h.h q).map ((GTopPair.spaceToPair G).app P)).hom
  d q := ((h.δ q).app P).hom
  exact_A q := h.exact_sub q P
  exact_X q := h.exact_space q P
  exact_P q := h.exact_pair q P

/-- A **natural transformation of homology theories** `h → k`: natural transformations `h_q → k_q`
which commute with the connecting homomorphisms. -/
structure Hom (h k : GHomologyTheory.{v} G) where
  /-- The natural transformations `h_q → k_q`. -/
  app : ∀ q, h.h q ⟶ k.h q
  comm : ∀ q P, (app (q + 1)).app P ≫ (k.δ q).app P =
    (h.δ q).app P ≫ (app q).app ((GTopPair.absSub G).obj P)

namespace Hom

variable {h k : GHomologyTheory.{v} G}

/-- The identity transformation. -/
def id (h : GHomologyTheory.{v} G) : Hom h h where
  app q := 𝟙 _
  comm q P := by simp

/-- The composite of two natural transformations of homology theories. -/
def comp {l : GHomologyTheory.{v} G} (t : Hom h k) (s : Hom k l) : Hom h l where
  app q := t.app q ≫ s.app q
  comm q P := by
    rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, s.comm, ← Category.assoc, t.comm,
      Category.assoc]

variable (t : Hom h k)

theorem naturality_apply (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) (z : (h.h q).obj P) :
    (t.app q).app Q ((h.h q).map f z) = (k.h q).map f ((t.app q).app P z) :=
  ConcreteCategory.congr_hom ((t.app q).naturality f) z

/-- The transformation `t` is an isomorphism on the pair `P`, in all degrees. -/
def IsIsoOn (P : GTopPair G) : Prop :=
  ∀ q, Function.Bijective ((t.app q).app P)

/-- The map of long exact sequences of a pair induced by `t`. -/
def longExactHom (P : GTopPair G) : LongExactSeq.Hom (h.longExactSeq P) (k.longExactSeq P) where
  a q := ((t.app q).app ((GTopPair.absSub G).obj P)).hom
  x q := ((t.app q).app ((GTopPair.absSpace G).obj P)).hom
  p q := ((t.app q).app P).hom
  comm_i q z := t.naturality_apply q _ z
  comm_j q z := t.naturality_apply q _ z
  comm_d q z := (ConcreteCategory.congr_hom (t.comm q P) z).symm

/-- If `t` is an isomorphism on `(A, ∅)` and on `(X, ∅)`, then on `(X, A)`. -/
theorem isIsoOn_pair {P : GTopPair G} (hA : t.IsIsoOn (GTopPair.ofSpace P.sub))
    (hX : t.IsIsoOn (GTopPair.ofSpace P.carrier)) : t.IsIsoOn P :=
  (t.longExactHom P).bijective_P hA hX

/-- If `t` is an isomorphism on `(A, ∅)` and on `(X, A)`, then on `(X, ∅)`. -/
theorem isIsoOn_space {P : GTopPair G} (hA : t.IsIsoOn (GTopPair.ofSpace P.sub))
    (hP : t.IsIsoOn P) : t.IsIsoOn (GTopPair.ofSpace P.carrier) :=
  (t.longExactHom P).bijective_X hA hP

/-- If `t` is an isomorphism on `(X, ∅)` and on `(X, A)`, then on `(A, ∅)`. -/
theorem isIsoOn_sub {P : GTopPair G} (hX : t.IsIsoOn (GTopPair.ofSpace P.carrier))
    (hP : t.IsIsoOn P) : t.IsIsoOn (GTopPair.ofSpace P.sub) :=
  (t.longExactHom P).bijective_A hX hP

variable {t}

/-- If `t` is an isomorphism on `Q` and `P` is a retract of `Q` up to `G`-homotopy, then `t` is an
isomorphism on `P`. -/
theorem IsIsoOn.of_retract {P Q : GTopPair G} (hQ : t.IsIsoOn Q) (i : P ⟶ Q) (r : Q ⟶ P)
    (hr : GTopPair.GHomotopic (i ≫ r) (𝟙 P)) : t.IsIsoOn P := by
  intro q
  have key : ∀ (l : GHomologyTheory.{v} G) (z : (l.h q).obj P),
      (l.h q).map r ((l.h q).map i z) = z := fun l z => by
    have := ConcreteCategory.congr_hom (l.homotopy q hr) z
    rwa [Functor.map_comp, CategoryTheory.Functor.map_id] at this
  exact bijective_of_retract (key h) (key k) (fun a => t.naturality_apply q i a)
    (fun a => t.naturality_apply q r a) (hQ q)

/-- Excision: if the closure of `X ∖ S` lies in the interior of `B`, then `t` is an isomorphism on
`(S, S ∩ B)` if and only if it is one on `(X, B)`. -/
theorem isIsoOn_within_iff {P : GTopPair G} {S : SubMulAction G P.carrier}
    (hS : closure (S : Set P.carrier)ᶜ ⊆ interior P.sub) :
    t.IsIsoOn (GTopPair.within S P.sub) ↔ t.IsIsoOn P := by
  refine forall_congr' fun q => ?_
  have h1 := h.excision q P S hS
  have h2 := k.excision q P S hS
  have key : (t.app q).app P ∘ (h.h q).map (GTopPair.withinToPair S P.sub) =
      (k.h q).map (GTopPair.withinToPair S P.sub) ∘ (t.app q).app (GTopPair.within S P.sub) :=
    funext fun z => t.naturality_apply q _ z
  rw [← Function.Bijective.of_comp_iff _ h1, key, Function.Bijective.of_comp_iff' h2]

/-- Let `X` be the union of two open `G`-subspaces `U` and `V`. If `t` is an isomorphism on `U`, `V`
and `U ∩ V`, then on `X`. -/
theorem isIsoOn_of_isOpen_union {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {U V : SubMulAction G X} (hU : IsOpen (U : Set X))
    (hV : IsOpen (V : Set X)) (hUV : ∀ x, x ∈ U ∨ x ∈ V) (h₁ : t.IsIsoOn (GTopPair.ofSpace U))
    (h₂ : t.IsIsoOn (GTopPair.ofSpace V))
    (h₃ : t.IsIsoOn (GTopPair.ofSpace (GTopPair.within U V).sub)) :
    t.IsIsoOn (GTopPair.ofSpace X) := by
  have hc : closure (U : Set X)ᶜ ⊆ interior V := by
    rw [hU.isClosed_compl.closure_eq, hV.interior_eq]
    exact fun x hx => (hUV x).resolve_left hx
  exact t.isIsoOn_space (P := ⟨X, V⟩) h₂
    ((isIsoOn_within_iff (P := ⟨X, V⟩) hc).1 (t.isIsoOn_pair h₃ h₁))

/-- If `h` and `k` are additive and `t` is an isomorphism on every `X_j`, then on `⨿_j X_j`. -/
theorem isIsoOn_sigma (hh : h.IsAdditive) (hk : k.IsAdditive) {J : Type u} (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] [∀ j, MulAction G (X j)] [∀ j, ContinuousSMul G (X j)]
    (ht : ∀ j, t.IsIsoOn (GTopPair.ofSpace (X j))) : t.IsIsoOn (sigmaSpace X) := by
  classical
  intro q
  have h1 := hh q J X
  have h2 := hk q J X
  let φ := DirectSum.map fun j => ((t.app q).app (GTopPair.ofSpace (X j))).hom
  have hφ : Function.Bijective φ :=
    ⟨(DirectSum.map_injective _).2 fun j => (ht j q).1,
      (DirectSum.map_surjective _).2 fun j => (ht j q).2⟩
  rw [← Function.Bijective.of_comp_iff _ h1]
  convert h2.comp hφ using 1
  have key : ((t.app q).app (sigmaSpace X)).hom.comp (DirectSum.toAddMonoid
        fun j => ((h.h q).map (sigmaIncl X j)).hom) =
      (DirectSum.toAddMonoid fun j => ((k.h q).map (sigmaIncl X j)).hom).comp φ := by
    refine DirectSum.addHom_ext fun j z => ?_
    simp only [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, φ, DirectSum.map_of]
    exact t.naturality_apply q (sigmaIncl X j) z
  exact funext fun z => DFunLike.congr_fun key z

end Hom

end GHomologyTheory

end TopComb
