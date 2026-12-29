module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TopComb.GraphAsymptotics.LetterModule
public import TopComb.GraphAsymptotics.NaturalCone

/-!
# The cone of a complex of letter modules at a vertex

Let `v` be a vertex of a graph, let `S` be the set of the ends of edges at `v`, and let `h₀ ∈ S`.
For a letter module `M` there is the map `M(1) ^ (S ∖ {h₀}) → M`, `(m_h) ↦ ∑_h (e_h - e_{h₀}) m_h`,
where `e_h` adds a letter at the end `h`. It is a morphism of letter modules if the letters at the
ends in `S` act as zero on both sides. The *cone at `v`* of a chain complex of letter modules is the
mapping cone of this map. A vertex of degree `d` contributes `d - 1` copies of `M(1)`.

## Main definitions

* `TopComb.GraphAsymptotics.ConeDatum`: a set `S` of ends, and finitely many pairs of ends in `S`.
* `TopComb.GraphAsymptotics.vertexMap`: the map `M(1) ^ K → M`,
  `(m_k) ↦ ∑_k (e_{a_k} - e_{b_k}) m_k`.
* `TopComb.GraphAsymptotics.vertexCone`: the functor that sends a chain complex to the mapping cone.
* `TopComb.GraphAsymptotics.iteratedCone`: the iterated cone for a list of vertices.

## Main results

* `TopComb.GraphAsymptotics.quasiIso_vertexCone_map`,
  `TopComb.GraphAsymptotics.shortExact_vertexCone`: the cone preserves quasi-isomorphisms and short
  exact sequences, and so do the iterated cones.
* `TopComb.GraphAsymptotics.iteratedCone_append`: the iterated cone for `l₁ ++ l₂` is the iterated
  cone for `l₁` of the iterated cone for `l₂`.
* `TopComb.GraphAsymptotics.finrank_homology_vertexCone_succ`: the dimensions of the homology of the
  cone in terms of the dimensions of the homology of the complex and of the ranks of the maps
  `TopComb.GraphAsymptotics.vertexMap`;
  `TopComb.GraphAsymptotics.finrank_homology_vertexCone_succ_le`: a bound without these ranks.

The long exact sequence of the cone is `TopComb.GraphAsymptotics.natCone_exact₁` and its companions
for the natural transformation `TopComb.GraphAsymptotics.vertexMap`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 3.2.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]

/-- **The data for a cone**: a set `ends` of ends whose letters act as zero on the cone, and
finitely many pairs of ends in this set. For a vertex `v` with a chosen end `h₀`, these are the ends
at `v` and the pairs `(h, h₀)` for `h ≠ h₀`. -/
structure ConeDatum (X : Type u) where
  /-- The ends at the vertex. -/
  ends : Set X
  /-- The index set of the pairs. -/
  index : Type u
  [fintype : Fintype index]
  /-- The first end of a pair. -/
  pos : index → X
  /-- The second end of a pair. -/
  neg : index → X
  pos_mem : ∀ k, pos k ∈ ends
  neg_mem : ∀ k, neg k ∈ ends

attribute [instance] ConeDatum.fintype

/-- The functor `M ↦ M(1) ^ K`, where the letters at the ends of `v` act as zero. -/
abbrev vertexSource (v : ConeDatum X) : LetterModule X I F ⥤ LetterModule X I F :=
  (letterShift ⋙ letterPow v.index) ⋙ killEnds v.ends

/-- **The vertex map** `M(1) ^ K → M`, `(m_k) ↦ ∑_k (e_{a_k} - e_{b_k}) m_k`, as a natural
transformation. -/
def vertexMap (v : ConeDatum X) :
    vertexSource v ⟶ killEnds (I := I) (F := F) v.ends :=
  ∑ k, (Functor.whiskerRight (Functor.whiskerLeft letterShift (letterPowProj k)) (killEnds v.ends) :
      vertexSource v ⟶ letterShift ⋙ killEnds v.ends) ≫
    (letterAction (v.pos_mem k) - letterAction (v.neg_mem k))

/-- The vertex map for the content `c` as a linear map. -/
def vertexLinear (v : ConeDatum X) (M : LetterModule X I F) (c : LetterContent X I) :
    (v.index → ShiftModule M c) →ₗ[F] M.obj c :=
  ∑ k, ((actionMap M (v.pos k) c).hom - (actionMap M (v.neg k) c).hom).comp (LinearMap.proj k)

theorem vertexLinear_apply (v : ConeDatum X) (M : LetterModule X I F) (c : LetterContent X I)
    (x : v.index → ShiftModule M c) : vertexLinear v M c x =
      ∑ k, (actionMap M (v.pos k) c (x k) - actionMap M (v.neg k) c (x k)) :=
  LinearMap.sum_apply _ _ _

theorem vertexMap_app_app (v : ConeDatum X) (M : LetterModule X I F) (c : LetterContent X I) :
    (((vertexMap v).app M).app c).hom = vertexLinear v M c := by
  have h : ((vertexMap v).app M).app c = ∑ k, ModuleCat.ofHom (((actionMap M (v.pos k) c).hom -
      (actionMap M (v.neg k) c).hom).comp (LinearMap.proj k)) := by
    rw [vertexMap, NatTrans.app_sum, NatTrans.app_sum]
    rfl
  exact (congrArg ModuleCat.Hom.hom h).trans (ModuleCat.hom_sum
    (M := .of F (v.index → ShiftModule M c)) (N := M.obj c) _ _)

/-! ### The cone -/

/-- **The cone at a vertex**: the functor that sends a chain complex `C` of letter modules to the
mapping cone of `C(1) ^ K ⟶ C`. -/
abbrev vertexCone (v : ConeDatum X) :
    ChainComplex (LetterModule X I F) ℕ ⥤ ChainComplex (LetterModule X I F) ℕ :=
  natCone (vertexMap v)

theorem quasiIso_vertexCone_map (v : ConeDatum X) {C D : ChainComplex (LetterModule X I F) ℕ}
    (f : C ⟶ D) (hf : QuasiIso f) : QuasiIso ((vertexCone v).map f) :=
  quasiIso_natCone_map _ f hf

theorem shortExact_vertexCone (v : ConeDatum X)
    {S : ShortComplex (ChainComplex (LetterModule X I F) ℕ)} (hS : S.ShortExact) :
    (S.map (vertexCone v)).ShortExact := shortExact_natCone _ hS

/-- **The iterated cone** for a list of vertices. The cone for the last vertex of the list is formed
first. -/
def iteratedCone : List (ConeDatum X) →
    (ChainComplex (LetterModule X I F) ℕ ⥤ ChainComplex (LetterModule X I F) ℕ)
  | [] => 𝟭 _
  | v :: l => iteratedCone l ⋙ vertexCone v

@[simp] theorem iteratedCone_nil :
    iteratedCone (X := X) (I := I) (F := F) [] = 𝟭 _ := rfl

@[simp] theorem iteratedCone_cons (v : ConeDatum X) (l : List (ConeDatum X)) :
    iteratedCone (I := I) (F := F) (v :: l) = iteratedCone l ⋙ vertexCone v := rfl

/-- **Splitting of the vertices**: the iterated cone for `l₁ ++ l₂` is formed by the iterated cone
for `l₂`, followed by the iterated cone for `l₁`. -/
theorem iteratedCone_append (l₁ l₂ : List (ConeDatum X)) :
    iteratedCone (I := I) (F := F) (l₁ ++ l₂) = iteratedCone l₂ ⋙ iteratedCone l₁ := by
  induction l₁ with
  | nil => rfl
  | cons v l ih => rw [List.cons_append, iteratedCone_cons, ih]; rfl

instance (l : List (ConeDatum X)) : (iteratedCone (I := I) (F := F) l).Additive := by
  induction l with
  | nil => exact inferInstanceAs (𝟭 _ : _ ⥤ _).Additive
  | cons v l ih => exact inferInstanceAs (iteratedCone l ⋙ vertexCone v).Additive

theorem quasiIso_iteratedCone_map (l : List (ConeDatum X))
    {C D : ChainComplex (LetterModule X I F) ℕ} (f : C ⟶ D) (hf : QuasiIso f) :
    QuasiIso ((iteratedCone l).map f) := by
  induction l with
  | nil => exact hf
  | cons v l ih => exact quasiIso_vertexCone_map v _ ih

theorem shortExact_iteratedCone (l : List (ConeDatum X))
    {S : ShortComplex (ChainComplex (LetterModule X I F) ℕ)} (hS : S.ShortExact) :
    (S.map (iteratedCone l)).ShortExact := by
  induction l with
  | nil => exact hS
  | cons v l ih => exact shortExact_vertexCone v (S := S.map (iteratedCone l)) ih

/-! ### Dimensions -/

section Dimension

variable [DecidableEq I] {M : LetterModule X I F} {c : LetterContent X I} (v : ConeDatum X)

/-- **The rank of the vertex map** `M(1) ^ K → M` for the content `c`. -/
def vertexRank (v : ConeDatum X) (M : LetterModule X I F) (c : LetterContent X I) : ℕ :=
  finrank F (LinearMap.range (vertexLinear v M c))

omit [DecidableEq I] in
instance [∀ c, FiniteDimensional F (M.obj c)] :
    FiniteDimensional F (((vertexSource v).obj M).obj c) :=
  inferInstanceAs (FiniteDimensional F (v.index → ShiftModule M c))

theorem finrank_vertexSource (M : LetterModule X I F) [∀ c, FiniteDimensional F (M.obj c)]
    (c : LetterContent X I) : finrank F (((vertexSource v).obj M).obj c) = Fintype.card v.index *
      ∑ l ∈ c.content.toFinset, finrank F (M.obj ⟨c.content.erase l⟩) :=
  (finrank_letterPow (M := letterShift.obj M)).trans (congrArg _ (finrank_letterShift M c))

omit [DecidableEq I] in
theorem vertexRank_le [∀ c, FiniteDimensional F (M.obj c)] :
    vertexRank v M c ≤ finrank F (M.obj c) := Submodule.finrank_le _

theorem vertexRank_le_source [∀ c, FiniteDimensional F (M.obj c)] :
    vertexRank v M c ≤ Fintype.card v.index *
      ∑ l ∈ c.content.toFinset, finrank F (M.obj ⟨c.content.erase l⟩) :=
  (LinearMap.finrank_range_le _).trans_eq (finrank_vertexSource v M c)

omit [DecidableEq I] in
/-- Exactness of a sequence of letter modules for one content. -/
theorem function_exact_app {S : ShortComplex (LetterModule X I F)} (hS : S.Exact)
    (c : LetterContent X I) : Function.Exact (S.f.app c) (S.g.app c) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((ShortComplex.exact_iff_evaluation S).1 hS c)

variable (C : ChainComplex (LetterModule X I F) ℕ)

/-- The dimensions in an exact sequence `A → B → D`. -/
theorem finrank_range_add_range {A B D : Type u} [AddCommGroup A] [Module F A] [AddCommGroup B]
    [Module F B] [AddCommGroup D] [Module F D] [FiniteDimensional F A] [FiniteDimensional F D]
    {f : A →ₗ[F] B} {g : B →ₗ[F] D} (h : Function.Exact f g) : FiniteDimensional F B ∧
      finrank F (LinearMap.range f) + finrank F (LinearMap.range g) = finrank F B := by
  have h1 : IsNoetherian F B := isNoetherian_of_range_eq_ker f g (LinearMap.exact_iff.1 h).symm
  exact ⟨inferInstance, by
    rw [← LinearMap.exact_iff.1 h, add_comm]
    exact LinearMap.finrank_range_add_finrank_ker g⟩

variable [∀ i c, FiniteDimensional F ((C.homology i).obj c)]

omit [DecidableEq I] in
instance finite_homology_vertexCone (i : ℕ) (c : LetterContent X I) :
    FiniteDimensional F ((((vertexCone v).obj C).homology i).obj c) := by
  cases i with
  | zero =>
    have h := epi_natConeι_zero (vertexMap v) C
    have h1 : Function.Surjective ((natConeι (vertexMap v) C 0).app c).hom :=
      (ModuleCat.epi_iff_surjective _).1
        (inferInstanceAs (Epi (((evaluation _ _).obj c).map (natConeι (vertexMap v) C 0))))
    exact Module.Finite.of_surjective _ h1
  | succ i =>
    exact (finrank_range_add_range (A := (((killEnds v.ends).obj (C.homology (i + 1))).obj c))
      (D := ((vertexSource v).obj (C.homology i)).obj c)
      (function_exact_app (natCone_exact₃ (vertexMap v) C i) c)).1

/-- **The dimensions of the homology of the cone** in positive degrees. -/
theorem finrank_homology_vertexCone_succ (i : ℕ) (c : LetterContent X I) :
    finrank F ((((vertexCone v).obj C).homology (i + 1)).obj c) +
        vertexRank v (C.homology (i + 1)) c + vertexRank v (C.homology i) c =
      finrank F ((C.homology (i + 1)).obj c) + Fintype.card v.index *
        ∑ l ∈ c.content.toFinset, finrank F ((C.homology i).obj ⟨c.content.erase l⟩) := by
  have h1 := (finrank_range_add_range
    (A := (((vertexCone v).obj C).homology (i + 1)).obj c)
    (D := ((killEnds v.ends).obj (C.homology i)).obj c)
    (function_exact_app (natCone_exact₁ (vertexMap v) C i) c)).2
  have h2 := (finrank_range_add_range (A := ((vertexSource v).obj (C.homology (i + 1))).obj c)
    (D := (((vertexCone v).obj C).homology (i + 1)).obj c)
    (function_exact_app (natCone_exact₂ (vertexMap v) C (i + 1)) c)).2
  have h3 := (finrank_range_add_range (A := ((killEnds v.ends).obj (C.homology (i + 1))).obj c)
    (D := ((vertexSource v).obj (C.homology i)).obj c)
    (function_exact_app (natCone_exact₃ (vertexMap v) C i) c)).2
  have h4 := finrank_vertexSource v (C.homology i) c
  have h5 (j : ℕ) : vertexRank v (C.homology j) c =
      finrank F (LinearMap.range (((vertexMap v).app (C.homology j)).app c).hom) :=
    congrArg (fun f => finrank F (LinearMap.range f)) (vertexMap_app_app v (C.homology j) c).symm
  have h6 : finrank F (((killEnds v.ends).obj (C.homology (i + 1))).obj c) =
      finrank F ((C.homology (i + 1)).obj c) := rfl
  rw [← h4, h5, h5, ← h6]
  have key : ∀ {a b t e d u h : ℕ}, a + b = t → e + d = u → d + a = h → h + e + b = u + t := by
    omega
  exact key h1 h2 h3

omit [DecidableEq I] in
/-- **The dimensions of the homology of the cone** in degree `0`. -/
theorem finrank_homology_vertexCone_zero (c : LetterContent X I) :
    finrank F ((((vertexCone v).obj C).homology 0).obj c) + vertexRank v (C.homology 0) c =
      finrank F ((C.homology 0).obj c) := by
  have h2 := (finrank_range_add_range (A := ((vertexSource v).obj (C.homology 0)).obj c)
    (D := (((vertexCone v).obj C).homology 0).obj c)
    (function_exact_app (natCone_exact₂ (vertexMap v) C 0) c)).2
  have h := epi_natConeι_zero (vertexMap v) C
  have h1 : Function.Surjective ((natConeι (vertexMap v) C 0).app c).hom :=
    (ModuleCat.epi_iff_surjective _).1
      (inferInstanceAs (Epi (((evaluation _ _).obj c).map (natConeι (vertexMap v) C 0))))
  have h3 : finrank F (LinearMap.range ((natConeι (vertexMap v) C 0).app c).hom) =
      finrank F ((((vertexCone v).obj C).homology 0).obj c) := by
    rw [LinearMap.range_eq_top.2 h1]
    exact finrank_top _ _
  have h5 : vertexRank v (C.homology 0) c =
      finrank F (LinearMap.range (((vertexMap v).app (C.homology 0)).app c).hom) :=
    congrArg (fun f => finrank F (LinearMap.range f)) (vertexMap_app_app v (C.homology 0) c).symm
  rw [← h3, h5, add_comm]
  exact h2

/-- **A bound for the homology of the cone** in positive degrees. -/
theorem finrank_homology_vertexCone_succ_le (i : ℕ) (c : LetterContent X I) :
    finrank F ((((vertexCone v).obj C).homology (i + 1)).obj c) ≤
      finrank F ((C.homology (i + 1)).obj c) + Fintype.card v.index *
        ∑ l ∈ c.content.toFinset, finrank F ((C.homology i).obj ⟨c.content.erase l⟩) := by
  have := finrank_homology_vertexCone_succ v C i c
  omega

omit [DecidableEq I] in
/-- **A bound for the homology of the cone** in degree `0`. -/
theorem finrank_homology_vertexCone_zero_le (c : LetterContent X I) :
    finrank F ((((vertexCone v).obj C).homology 0).obj c) ≤ finrank F ((C.homology 0).obj c) := by
  have := finrank_homology_vertexCone_zero v C c
  omega

end Dimension

end TopComb.GraphAsymptotics
