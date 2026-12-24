module

public import TopComb.AcyclicCat.Defs
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.Preorder.Chain

/-!
# The nerve of an acyclic category

The nerve of an acyclic category is a nonsingular simplicial set: every nondegenerate simplex is
embedded. These are the regular trisps of D. Kozlov, *Combinatorial Algebraic Topology*,
Sections 10.2 and 10.3.5.

## Main definitions and results

* `TopComb.AcyclicCat.mem_nonDegenerate_iff`: in the nerve of any category, a simplex is
  nondegenerate if and only if none of its arrows is an identity. For acyclic categories this
  means that its vertices are distinct (`mem_nonDegenerate_iff_injective`).
* `TopComb.AcyclicCat.nonsingular_nerve_iff`: the nerve is nonsingular if and only if the category
  is acyclic.
* `TopComb.AcyclicCat.Chain` and `nonDegenerateEquivChain`: the nondegenerate `k`-simplices are the
  chains of `k` composable arrows that are not identities.
* `TopComb.AcyclicCat.isThin_iff_range_injective`: the category is a poset if and only if the
  nondegenerate simplices of its nerve are determined by their vertices.
* `TopComb.AcyclicCat.AC`: the category of acyclic categories, `AC.nerveFunctor` the nerve as a
  functor to nonsingular simplicial sets, `AC.ofPartOrd` the full subcategory of posets.
* `TopComb.AcyclicCat.Bd`: the barycentric subdivision, the poset of nondegenerate simplices of the
  nerve; `N_covBy_iff` describes its covering relations by faces, `N_isMin_iff` its minimal
  elements.
* `TopComb.AcyclicCat.nerveNOrderIsoChains`: for a poset `P`, the barycentric subdivision is the
  poset of nonempty finite chains.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial SSet

universe v u v' u'

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

section NonDegenerate

/-- In the nerve of an arbitrary category, a simplex is nondegenerate if and only if none of its
arrows is an identity. -/
theorem mem_nonDegenerate_iff {n : ℕ} (s : (nerve C) _⦋n⦌) :
    s ∈ (nerve C).nonDegenerate n ↔ ∀ i : Fin n,
      ¬ MorphismProperty.identities C (s.map (homOfLE i.castSucc_le_succ)) := by
  obtain _ | n := n
  · exact ⟨fun _ i => i.elim0, fun _ => by simp⟩
  · rw [mem_nonDegenerate_iff_notMem_degenerate, degenerate_eq_iUnion_range_σ, Set.mem_iUnion,
      not_exists]
    refine forall_congr' fun i => not_congr ?_
    constructor
    · intro h
      obtain ⟨x, hx⟩ := (nerve.mem_range_σ_iff s i).1 h
      replace hx := hx.trans
        (ComposableArrows.totalArrow_def (C := C) (n := n + 1) s _ _ i.castSucc_le_succ)
      obtain ⟨h₁, h₂, h₃⟩ := Quiver.Total.ext_iff.1 hx
      dsimp only at h₁ h₂ h₃
      generalize s.map (homOfLE i.castSucc_le_succ) = f at h₃
      generalize s.obj i.castSucc = a at h₁ f h₃
      generalize s.obj i.succ = b at h₂ f h₃
      subst h₁ h₂
      rw [← eq_of_heq h₃]
      exact ⟨x⟩
    · intro h
      obtain ⟨e, he⟩ := (identities_iff_eqToHom _).1 h
      exact ⟨_, nerve.σ_δ_castSucc_eq_self s he⟩

/-- In the nerve of an acyclic category, a simplex is nondegenerate if and only if consecutive
vertices are distinct. -/
theorem mem_nonDegenerate_iff_ne [IsAcyclicCat C] {n : ℕ} (s : (nerve C) _⦋n⦌) :
    s ∈ (nerve C).nonDegenerate n ↔ ∀ i : Fin n, s.obj i.castSucc ≠ s.obj i.succ := by
  simp only [mem_nonDegenerate_iff, identities_iff, ne_eq]

/-- In the nerve of an acyclic category, a simplex is nondegenerate if and only if its vertices are
strictly increasing for the order of the objects. -/
theorem mem_nonDegenerate_iff_strictMono [IsAcyclicCat C] {n : ℕ} (s : (nerve C) _⦋n⦌) :
    s ∈ (nerve C).nonDegenerate n ↔ StrictMono fun i => Objects.of (s.obj i) := by
  rw [mem_nonDegenerate_iff_ne, Fin.strictMono_iff_lt_succ]
  refine forall_congr' fun i => ?_
  rw [Objects.of_lt_of]
  exact ⟨fun h => ⟨⟨s.map (homOfLE i.castSucc_le_succ)⟩, h⟩, fun h => h.2⟩

/-- In the nerve of an acyclic category, a simplex is nondegenerate if and only if its vertices are
distinct. -/
theorem mem_nonDegenerate_iff_injective [IsAcyclicCat C] {n : ℕ} (s : (nerve C) _⦋n⦌) :
    s ∈ (nerve C).nonDegenerate n ↔ Function.Injective s.obj := by
  constructor
  · intro h i j hij
    exact ((mem_nonDegenerate_iff_strictMono s).1 h).injective (congrArg Objects.of hij)
  · exact fun h => (mem_nonDegenerate_iff_ne s).2 fun i hi => i.castSucc_lt_succ.ne (h hi)

/-- **The nerve of an acyclic category is nonsingular**: the characteristic map of every
nondegenerate simplex is injective. -/
instance instNonsingularNerve [IsAcyclicCat C] : (nerve C).Nonsingular where
  mono := by
    intro n ⟨x, hx⟩
    replace hx := (mem_nonDegenerate_iff_injective x).1 hx
    simp only [NatTrans.mono_iff_mono_app, mono_iff_injective]
    intro ⟨⟨k⟩⟩ i j hij
    ext l : 1
    exact hx (Functor.congr_obj hij l)

/-- A category with nonsingular nerve is acyclic. -/
theorem isAcyclicCat_of_nonsingular [(nerve C).Nonsingular] : IsAcyclicCat C where
  end_eq_id {x} f := by
    by_contra hf
    have h : ComposableArrows.mk₁ f ∈ (nerve C).nonDegenerate 1 := by
      refine (mem_nonDegenerate_iff _).2 fun i hi => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨_, he⟩ := (identities_iff_eqToHom _).1 hi
      exact hf he
    exact absurd (Nonsingular.δ_injective (X := nerve C) _ h 0 1 (ComposableArrows.ext₀ rfl))
      (by decide)
  obj_eq {x y} f g := by
    by_contra hxy
    have h : ComposableArrows.mk₂ f g ∈ (nerve C).nonDegenerate 2 := by
      refine (mem_nonDegenerate_iff _).2 fun i hi => ?_
      obtain ⟨e, -⟩ := (identities_iff_eqToHom _).1 hi
      fin_cases i
      · exact hxy e
      · exact hxy e.symm
    have := Nonsingular.injective_map (X := nerve C) _ h
      (f := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (g := SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
      (ComposableArrows.ext₀ rfl)
    exact absurd (congrArg (fun φ => φ.toOrderHom 0) this) (by decide)

/-- The nerve of a category is nonsingular if and only if the category is acyclic. -/
theorem nonsingular_nerve_iff : (nerve C).Nonsingular ↔ IsAcyclicCat C :=
  ⟨fun _ => isAcyclicCat_of_nonsingular, fun _ => inferInstance⟩

end NonDegenerate

section Chains

/-- A **composable chain** of `k` arrows of `C`, none of which is an identity. For `k = 0` it is an
object. -/
structure Chain (C : Type u) [Category.{v} C] (k : ℕ) where
  /-- The objects of the chain. -/
  obj : Fin (k + 1) → C
  /-- The arrows of the chain. -/
  map (i : Fin k) : obj i.castSucc ⟶ obj i.succ
  /-- No arrow is an identity. -/
  not_identities (i : Fin k) : ¬ MorphismProperty.identities C (map i)

/-- The nondegenerate `k`-simplices of the nerve are the chains of `k` composable arrows that are
not identities. -/
noncomputable def nonDegenerateEquivChain (C : Type u) [Category.{v} C] (k : ℕ) :
    (nerve C).nonDegenerate k ≃ Chain C k where
  toFun s :=
    { obj := s.1.obj
      map := fun i => s.1.map (homOfLE i.castSucc_le_succ)
      not_identities := (mem_nonDegenerate_iff s.1).1 s.2 }
  invFun c := ⟨ComposableArrows.mkOfObjOfMapSucc c.obj c.map, (mem_nonDegenerate_iff
      (C := C) (n := k) _).2 fun i => by
    have := ComposableArrows.mkOfObjOfMapSucc_map_succ c.obj c.map i.1 i.2
    exact fun h => c.not_identities i (this ▸ h)⟩
  left_inv s := by
    refine Subtype.ext (ComposableArrows.ext (C := C) (n := k) (fun _ => rfl) fun i hi => ?_)
    refine (ComposableArrows.mkOfObjOfMapSucc_map_succ (C := C) (n := k) s.1.obj
      (fun i => s.1.map (homOfLE i.castSucc_le_succ)) i hi).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  right_inv c := by
    obtain ⟨obj, map, h⟩ := c
    have h' (i : Fin k) := ComposableArrows.mkOfObjOfMapSucc_map_succ (C := C) obj map i.1 i.2
    exact (Chain.mk.injEq ..).mpr ⟨rfl, heq_of_eq (funext h')⟩

/-- The face of a simplex opposite to its first vertex: the first object and the first arrow are
removed. -/
theorem δ_zero_map {k : ℕ} (s : (nerve C) _⦋k + 1⦌) (i j : Fin (k + 1)) (h : i ≤ j) :
    ((nerve C).δ 0 s).map (homOfLE h) =
      s.map (homOfLE (Fin.succ_le_succ_iff.2 h)) := rfl

/-- The face of a simplex opposite to its last vertex: the last object and the last arrow are
removed. -/
theorem δ_last_map {k : ℕ} (s : (nerve C) _⦋k + 1⦌) (i j : Fin (k + 1)) (h : i ≤ j) :
    HEq (((nerve C).δ (Fin.last (k + 1)) s).map (homOfLE h))
      (s.map (homOfLE (Fin.castSucc_le_castSucc_iff.2 h))) := by
  have key (a b a' b' : Fin (k + 2)) (h : a ≤ b) (h' : a' ≤ b') (ha : a = a') (hb : b = b') :
      HEq (s.map (homOfLE h)) (s.map (homOfLE h')) := by
    subst ha hb
    rfl
  exact key _ _ _ _ _ _ (Fin.succAbove_last_apply i) (Fin.succAbove_last_apply j)

/-- The face of a simplex opposite to an inner vertex `t + 1`: the object at the place `t + 1` is
removed, and the arrow that passes it is the composition of the two adjacent arrows. -/
theorem δ_succ_map_castSucc_succ {k : ℕ} (s : (nerve C) _⦋k + 2⦌) (t : Fin (k + 1)) :
    HEq (((nerve C).δ t.succ.castSucc s).map (homOfLE t.castSucc_le_succ))
      (s.map (homOfLE t.castSucc.castSucc_le_succ) ≫
        s.map (homOfLE (show t.castSucc.succ ≤ t.succ.succ from
          Fin.succ_le_succ_iff.2 t.castSucc_le_succ))) := by
  refine HEq.trans ?_ (heq_of_eq (Functor.map_comp (C := Fin (k + 3)) (D := C) s _ _))
  have key (a b a' b' : Fin (k + 3)) (h : a ≤ b) (h' : a' ≤ b') (ha : a = a') (hb : b = b') :
      HEq (s.map (homOfLE h)) (s.map (homOfLE h')) := by
    subst ha hb
    rfl
  refine key _ _ _ _ _ _ ?_ ?_
  · exact Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 t.castSucc_lt_succ)
  · exact Fin.succAbove_of_le_castSucc _ _ le_rfl

end Chains

section Thin

/-- An acyclic category is a poset if and only if every nondegenerate simplex of its nerve is
determined by its set of vertices, as in a simplicial complex. -/
theorem isThin_iff_range_injective [IsAcyclicCat C] :
    Quiver.IsThin C ↔ ∀ (n : ℕ) (s t : (nerve C) _⦋n⦌), s ∈ (nerve C).nonDegenerate n →
      t ∈ (nerve C).nonDegenerate n → Set.range s.obj = Set.range t.obj → s = t := by
  constructor
  · intro _ n s t hs ht h
    refine nerve.ext_of_isThin (C := C) (n := op ⦋n⦌) ?_
    have h' := (StrictMono.range_inj_of_wellFoundedLT ((mem_nonDegenerate_iff_strictMono s).1 hs)
      ((mem_nonDegenerate_iff_strictMono t).1 ht)).1 (by
        have := congrArg (Set.image Objects.of) h
        rwa [← Set.range_comp, ← Set.range_comp] at this)
    exact funext fun i => congrArg Objects.obj (congrFun h' i)
  · intro h x y
    refine ⟨fun f g => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      exact Subsingleton.elim _ _
    · have hf (f : x ⟶ y) : ComposableArrows.mk₁ f ∈ (nerve C).nonDegenerate 1 := by
        refine (mem_nonDegenerate_iff_ne _).2 fun i hi => ?_
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact hxy hi
      have := h 1 (ComposableArrows.mk₁ f) (ComposableArrows.mk₁ g) (hf f) (hf g) rfl
      exact (Arrow.mk_inj _ _).1 (ComposableArrows.arrowEquiv.symm.injective this)

end Thin

section Categories

set_option linter.checkUnivs false in
/-- The category `AC` of acyclic categories and all functors between them, a full subcategory of the
category of categories. -/
abbrev AC : Type (max (u + 1) (v + 1)) :=
  ObjectProperty.FullSubcategory fun C : Cat.{v, u} => IsAcyclicCat C

namespace AC

instance (X : AC.{v, u}) : IsAcyclicCat X.obj := X.property

/-- An acyclic category as an object of `AC`. -/
abbrev of (C : Type u) [Category.{v} C] [h : IsAcyclicCat C] : AC.{v, u} := ⟨Cat.of C, h⟩

/-- Posets as acyclic categories. -/
def ofPartOrd : PartOrd.{u} ⥤ AC.{u, u} :=
  ObjectProperty.lift _ (forget₂ PartOrd Preord ⋙ preordToCat) fun P =>
    instOfPartialOrder (P := P)

/-- The functor from posets to acyclic categories is fully faithful: posets with all functors
between them form a full subcategory. -/
instance : ofPartOrd.{u}.Faithful where
  map_injective {P Q f g} h := by
    ext x
    exact Functor.congr_obj (congrArg (fun φ => φ.hom.toFunctor) h) x

instance : ofPartOrd.{u}.Full where
  map_surjective {P Q} f := ⟨PartOrd.ofHom
    ⟨f.hom.toFunctor.obj, @CategoryTheory.Functor.monotone P Q _ _ f.hom.toFunctor⟩, rfl⟩

/-- **The nerve as a functor** from acyclic categories to nonsingular simplicial sets. -/
def nerveFunctor : AC.{v, u} ⥤ ObjectProperty.FullSubcategory fun X : SSet.{max u v} =>
    X.Nonsingular :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CategoryTheory.nerveFunctor) fun X =>
    instNonsingularNerve (C := X.obj)

theorem nerveFunctor_obj (X : AC.{v, u}) : (nerveFunctor.obj X).obj = nerve X.obj := rfl

theorem nerveFunctor_map {X Y : AC.{v, u}} (F : X ⟶ Y) :
    (nerveFunctor.map F).hom = nerveMap F.hom.toFunctor := rfl

end AC

end Categories

section Subdivision

/-- A face of a nondegenerate simplex of a nonsingular simplicial set, as an element of the poset of
nondegenerate simplices. -/
abbrev facet {X : SSet.{u}} [X.Nonsingular] {n : ℕ} (σ : X _⦋n + 1⦌)
    (hσ : σ ∈ X.nonDegenerate (n + 1)) (i : Fin (n + 2)) : X.N :=
  N.mk (X.δ i σ) (nonDegenerate_δ hσ i)

/-- Below a nondegenerate simplex `y` of a nonsingular simplicial set, every smaller nondegenerate
simplex lies in a face of codimension one. -/
theorem exists_le_facet_of_lt {X : SSet.{u}} [X.Nonsingular] {x y : X.N} (h : x < y) :
    ∃ (n : ℕ) (σ : X _⦋n + 1⦌) (hσ : σ ∈ X.nonDegenerate (n + 1)) (i : Fin (n + 2)),
      y = N.mk σ hσ ∧ x ≤ facet σ hσ i := by
  obtain ⟨m, ⟨τ, hτ⟩, rfl⟩ := x.mk_surjective
  obtain ⟨n, ⟨σ, hσ⟩, rfl⟩ := y.mk_surjective
  have hdim : m < n := N.dim_lt_of_lt h
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
  obtain ⟨f, _, hf⟩ : ∃ (f : ⦋m⦌ ⟶ ⦋n + 1⦌) (_ : Mono f), X.map f.op σ = τ :=
    N.le_iff_exists_mono.1 h.le
  obtain ⟨i, g, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f fun hs => by
    have := Fintype.card_le_of_surjective _ hs
    have h' : n + 1 + 1 ≤ m + 1 := by simpa using this
    lia
  refine ⟨n, σ, hσ, i, rfl, ?_⟩
  have : Mono g := by
    have h' : Mono (g ≫ SimplexCategory.δ i) := by assumption
    exact mono_of_mono _ (SimplexCategory.δ i)
  refine N.le_iff_exists_mono.2 ⟨g, this, ?_⟩
  exact (ConcreteCategory.congr_hom (X.map_comp (SimplexCategory.δ i).op g.op) σ).symm.trans hf

/-- In the poset of nondegenerate simplices of a nonsingular simplicial set, the covering relations
are given by the faces of codimension one. -/
theorem N_covBy_iff {X : SSet.{u}} [X.Nonsingular] {x y : X.N} :
    x ⋖ y ↔ ∃ (n : ℕ) (σ : X _⦋n + 1⦌) (hσ : σ ∈ X.nonDegenerate (n + 1)) (i : Fin (n + 2)),
      y = N.mk σ hσ ∧ x = facet σ hσ i := by
  have hlt {n : ℕ} (σ : X _⦋n + 1⦌) (hσ : σ ∈ X.nonDegenerate (n + 1)) (i : Fin (n + 2)) :
      facet σ hσ i < N.mk σ hσ := by
    refine lt_of_le_of_ne (N.le_iff_exists_mono.2 ⟨SimplexCategory.δ i,
      (inferInstance : Mono (SimplexCategory.δ (n := n) i)), rfl⟩) ?_
    intro h
    have := congrArg (fun z : X.N => z.dim) h
    change n = n + 1 at this
    lia
  constructor
  · intro h
    obtain ⟨n, σ, hσ, i, rfl, hx⟩ := exists_le_facet_of_lt h.lt
    exact ⟨n, σ, hσ, i, rfl, hx.eq_of_not_lt fun h' => h.2 h' (hlt σ hσ i)⟩
  · rintro ⟨n, σ, hσ, i, rfl, rfl⟩
    refine ⟨hlt σ hσ i, fun z h₁ h₂ => ?_⟩
    have h₃ := N.dim_lt_of_lt h₁
    have h₄ := N.dim_lt_of_lt h₂
    change n < z.dim at h₃
    change z.dim < n + 1 at h₄
    lia

/-- The order of the nondegenerate simplices of a nonsingular simplicial set is generated by passing
to faces of codimension one. -/
theorem N_le_iff_reflTransGen {X : SSet.{u}} [X.Nonsingular] {x y : X.N} :
    x ≤ y ↔ Relation.ReflTransGen (· ⋖ ·) x y := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ : ∃ d, y.dim = d := ⟨_, rfl⟩
    induction d using Nat.strong_induction_on generalizing y with
    | _ d ih =>
      rcases h.eq_or_lt with rfl | h
      · exact .refl
      · obtain ⟨n, σ, hσ, i, rfl, hx⟩ := exists_le_facet_of_lt h
        have hcov := N_covBy_iff.2 ⟨n, σ, hσ, i, rfl, rfl⟩
        exact (ih _ (hd ▸ N.dim_lt_of_lt hcov.lt) hx rfl).tail hcov
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans h.le

/-- The minimal nondegenerate simplices of a nonsingular simplicial set are its vertices. -/
theorem N_isMin_iff {X : SSet.{u}} [X.Nonsingular] {x : X.N} : IsMin x ↔ x.dim = 0 := by
  constructor
  · intro h
    by_contra h0
    obtain ⟨n, ⟨σ, hσ⟩, rfl⟩ := x.mk_surjective
    change n ≠ 0 at h0
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact h.not_lt (N_covBy_iff.2 ⟨n, σ, hσ, 0, rfl, rfl⟩).lt
  · intro h y hy
    rcases hy.eq_or_lt with rfl | hy
    · exact le_rfl
    · have := N.dim_lt_of_lt hy
      lia

/-- **The barycentric subdivision** `Bd C` of an acyclic category: the poset of the chains of
composable arrows that are not identities, including the objects, that is, of the nondegenerate
simplices of the nerve, ordered by passing to faces. -/
abbrev Bd (C : Type u) [Category.{v} C] : Type (max u v) := (nerve C).N

/-- The elements of the barycentric subdivision are the composable chains of all lengths. -/
noncomputable def bdEquiv (C : Type u) [Category.{v} C] : Bd C ≃ Σ k, Chain C k where
  toFun x := ⟨x.dim, nonDegenerateEquivChain C _ ⟨x.simplex, x.nonDegenerate⟩⟩
  invFun c := N.mk ((nonDegenerateEquivChain C _).symm c.2).1
    ((nonDegenerateEquivChain C _).symm c.2).2
  left_inv x := by
    obtain ⟨n, σ, rfl⟩ := x.mk_surjective
    simp only [Equiv.symm_apply_apply]
    rfl
  right_inv c := Sigma.ext rfl (heq_of_eq ((nonDegenerateEquivChain C c.1).apply_symm_apply c.2))

/-- The objects of `C`, as the minimal elements of the barycentric subdivision. -/
def bdOfObj (x : C) : Bd C :=
  N.mk (X := nerve C) (n := 0) (ComposableArrows.mk₀ x)
    ((nerve C).nonDegenerate_zero.symm ▸ Set.mem_univ _)

theorem bdOfObj_injective : Function.Injective (bdOfObj (C := C)) := by
  intro x y h
  have h' := congrArg (fun z : Bd C => z.toS) h
  have h'' : ComposableArrows.mk₀ x = ComposableArrows.mk₀ y :=
    eq_of_heq (S.mk.inj h').2
  exact nerveEquiv.symm.injective h''

/-- The minimal elements of the barycentric subdivision are the objects of the category. -/
theorem bd_isMin_iff [IsAcyclicCat C] {x : Bd C} : IsMin x ↔ ∃ c : C, x = bdOfObj c := by
  rw [N_isMin_iff]
  constructor
  · obtain ⟨n, ⟨σ, hσ⟩, rfl⟩ := x.mk_surjective
    intro h
    obtain rfl : n = 0 := h
    exact ⟨nerveEquiv σ, by
      congr 1
      exact (nerveEquiv.symm_apply_apply σ).symm⟩
  · rintro ⟨c, rfl⟩
    rfl

/-- For a poset `P`, the barycentric subdivision is the poset of nonempty finite chains of `P`,
the face poset of the order complex. -/
noncomputable def nerveNOrderIsoChains (P : Type*) [PartialOrder P] :
    Bd P ≃o {s : Set P // s.Nonempty ∧ s.Finite ∧ IsChain (· ≤ ·) s} :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun x : Bd P => ⟨Set.range x.simplex.obj, Set.range_nonempty _,
      Set.finite_range (ι := Fin (x.dim + 1)) _, by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
      exact (le_total i j).imp (fun h => x.simplex.monotone h) fun h => x.simplex.monotone h⟩)
    fun x y => (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff x.simplex y.simplex).symm) (by
      classical
      rintro ⟨s, ⟨p, hp⟩, hfin, hs⟩
      let _ : LinearOrder s := (hs.lt_of_le).linearOrder
      have : Fintype s := hfin.fintype
      have : Nonempty s := ⟨⟨p, hp⟩⟩
      obtain ⟨n, hn⟩ : ∃ n, Fintype.card s = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
      let e : Fin (n + 1) ≃o s := Fintype.orderIsoFinOfCardEq s hn
      have he : StrictMono fun i => (e i : P) := fun i j h => e.strictMono h
      refine ⟨N.mk (X := nerve P) (n := n) he.monotone.functor
        ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono (X := P) (n := n) _).2 he),
        Subtype.ext ?_⟩
      change Set.range (fun i => (e i : P)) = s
      ext q
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).2
      · exact fun hq => ⟨e.symm ⟨q, hq⟩, by simp⟩)

end Subdivision

end TopComb.AcyclicCat
