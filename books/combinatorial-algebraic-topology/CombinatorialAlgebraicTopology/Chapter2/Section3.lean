module

public import TopComb.Trisp.Augmented
public import TopComb.Trisp.GeneralizedSpace
public import TopComb.Trisp.Map
public import TopComb.Trisp.OfComplex

/-!
# Chapter 2, Section 3: Trisps

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 2.3, pp. 28–32.

The gluing data of a trisp is `GluingData`, a functor on `SemiSimplexCategoryᵒᵖ`. The ordered set
`⦋n⦌` has `n + 1` elements, so it is the set `[n + 1]` of the book. For gluing data `S`, the set
`S_n` is `S.Simplex n` and the map `B_f` is `GluingData.face f`, or `GluingData.faceEmb f` if `f` is
given as an order embedding. The trisp itself is described in two ways: as the glued space `S.Space`
and as the simplicial set `S.toSSet`. A simplicial set `X` comes from gluing data exactly when it
satisfies `IsTrisp X`.
-/

@[expose] public section

open CategoryTheory Opposite TopComb TopComb.GluingData Convexity TauCeti

open scoped Simplicial

namespace CombinatorialAlgebraicTopology

universe u

variable {S T U : GluingData.{u}}

/-! ### Gluing data -/

/-- **Definition 2.44** (p. 28), the properties (1) and (2): `B_{f ∘ g} = B_g ∘ B_f` and
`B_id = id`. -/
theorem definition_2_44 (S : GluingData.{u}) :
    (∀ {k m n : ℕ} (g : Fin (k + 1) ↪o Fin (m + 1)) (f : Fin (m + 1) ↪o Fin (n + 1))
      (s : S.Simplex n), faceEmb (g.trans f) s = faceEmb g (faceEmb f s)) ∧
    ∀ {n : ℕ} (s : S.Simplex n), faceEmb (.refl _) s = s := by
  refine ⟨fun g f s => ?_, fun {n} s => ?_⟩
  · rw [faceEmb_eq_face, faceEmb_eq_face, faceEmb_eq_face, ← face_comp]
    rfl
  · rw [faceEmb_eq_face]
    exact face_id s

/-- **Definition 2.44** (p. 28): a sequence of sets `F n` with maps `B f` that satisfy (1) and (2)
is the same as gluing data. -/
theorem definition_2_44_exists (F : ℕ → Type u)
    (B : ∀ {m n : ℕ}, (Fin (m + 1) ↪o Fin (n + 1)) → F n → F m)
    (h₁ : ∀ {k m n : ℕ} (g : Fin (k + 1) ↪o Fin (m + 1)) (f : Fin (m + 1) ↪o Fin (n + 1))
      (s : F n), B (g.trans f) s = B g (B f s)) (h₂ : ∀ {n : ℕ} (s : F n), B (.refl _) s = s) :
    ∃ (S : GluingData.{u}) (e : ∀ n, S.Simplex n ≃ F n),
      ∀ {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (s : S.Simplex n),
        e m (faceEmb f s) = B f (e n s) :=
  ⟨.ofFaces F B h₁ h₂, fun _ => .refl _, fun _ _ => rfl⟩

/-- The beginning of **Section 2.3** (p. 28): an ordered abstract simplicial complex `K` gives
gluing data whose `n`-simplices are the simplices of `K` with `n + 1` vertices, where `B_f` takes
the vertices with numbers in the image of `f`. The space of this trisp is homeomorphic to the
geometric realization of `K`. -/
theorem section_2_3_ordered {V : Type u} [PartialOrder V] {K : AbstractSimplicialComplex V}
    (hK : IsOrderedComplex K) :
    (∃ e : ∀ n, (orderedGluing K).Simplex n ≃ {s : Finset V // s ∈ K ∧ s.card = n + 1},
      ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (x : (orderedGluing K).Simplex n),
        StrictMono (orderedVertex x) ∧ ((e n x : Finset V) : Set V) = Set.range (orderedVertex x) ∧
        ((e m (face f x) : Finset V) : Set V) = orderedVertex x '' Set.range f.toOrderHom) ∧
    (orderedGluing K).IsRegular ∧ Nonempty ((orderedGluing K).Space ≃ₜ K.Realization) :=
  ⟨⟨orderedSimplexEquiv hK, fun f _ x =>
      ⟨strictMono_orderedVertex x, coe_orderedVertices x, orderedSimplexEquiv_face hK f x⟩⟩,
    orderedGluing_isRegular K, ⟨orderedSpaceHomeomorph hK⟩⟩

/-! ### Trisps -/

/-- **Definition 2.45** (p. 29): the space of a trisp is glued from the simplices. The points are
`point s t` for an `n`-simplex `s` and a point `t` of the standard simplex; the simplex `B_f s` is
glued to the face of `s` along `M_f`; and compatible continuous maps of the simplices define exactly
one continuous map of the space. -/
theorem definition_2_45 (S : GluingData.{u}) :
    (∀ z : S.Space, ∃ (n : ℕ) (s : S.Simplex n) (t : _), point s t = z) ∧
    (∀ {n : ℕ} (s : S.Simplex n), Continuous (point s)) ∧
    (∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) (t : StdSimplex ℝ (Fin (m + 1))),
      point (face f s) t = point s (t.map f.toOrderHom)) ∧
    ∀ (Z : TopCat.{u}) (g : ∀ n : ℕ, S.Simplex n → C(StdSimplex ℝ (Fin (n + 1)), Z)),
      (∀ (m n : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) (t : _),
        g m (face f s) t = g n s (t.map f.toOrderHom)) →
      ∃! h : S.Space ⟶ Z, ∀ (n : ℕ) (s : S.Simplex n) (t : _), h (point s t) = g n s t :=
  ⟨exists_point, continuous_point, fun f _ s t => point_face f s t, fun _ g hg =>
    ⟨spaceDesc g hg, fun _ s t => spaceDesc_point g hg s t, fun _ h' =>
      space_hom_ext fun n s t => (h' n s t).trans (spaceDesc_point g hg s t).symm⟩⟩

/-- **Definition 2.45** (p. 29), trisps as simplicial sets: a simplicial set comes from gluing data
exactly when all faces of its nondegenerate simplices are nondegenerate. -/
theorem definition_2_45_sSet (X : SSet.{u}) :
    IsTrisp X ↔ ∃ S : GluingData.{u}, Nonempty (S.toSSet ≅ X) :=
  isTrisp_iff_exists_gluingData X

/-- **Definition 2.45** (p. 29), the two descriptions agree: the glued space is homeomorphic to the
realization of the simplicial set, by a homeomorphism that respects the simplices. -/
theorem definition_2_45_realization (S : GluingData.{u}) :
    ∃ e : S.Space ≃ₜ |S.toSSet|, ∀ {n : ℕ} (s : S.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))),
      e (point s t) = SSet.toTopObjMk (ofSimplex s) t :=
  ⟨realizationHomeomorph S, realizationHomeomorph_point⟩

/-- The text before **Definition 2.45** (p. 29): the gluing is consistent, so every point of the
space of a trisp lies in the interior of exactly one simplex, at exactly one position. -/
theorem definition_2_45_open_simplices (S : GluingData.{u}) :
    Function.Bijective fun p : Σ n : ℕ, S.Simplex n ×
      {t : StdSimplex ℝ (Fin (n + 1)) // ∀ i, 0 < t.weights i} => point p.2.1 p.2.2.1 :=
  (cellEquiv S).bijective

/-- **Remark 2.46** (p. 29), first part. A trisp is void, that is, all its sets of simplices are
empty, exactly when its space is empty. -/
theorem remark_2_46 (S : GluingData.{u}) : (∀ n, IsEmpty (S.Simplex n)) ↔ IsEmpty S.Space := by
  constructor
  · intro h
    refine ⟨fun z => ?_⟩
    obtain ⟨n, s, -⟩ := exists_point z
    exact (h n).false s
  · intro h n
    exact ⟨fun s => h.false (point s (.single 0))⟩

/-- **Remark 2.46** (p. 29), second part: the set `S₋₁`. The ordered set `[0]` has exactly one
injection into every `[n + 1]`, so gluing data with a set `S₋₁` is a functor on
`WithTerminal SemiSimplexCategoryᵒᵖ`. If `S₋₁` is empty, then all sets of simplices are empty; and
every gluing data has an extension with exactly one element in `S₋₁`, unique up to an isomorphism
that is the identity on the gluing data. -/
theorem remark_2_46_emptySimplex :
    (∀ A : AugmentedGluingData.{u}, IsEmpty A.EmptySimplex →
      ∀ n, IsEmpty (A.toGluingData.Simplex n)) ∧
    ∀ S : GluingData.{u}, ∃ (A : AugmentedGluingData.{u}) (_ : Unique A.EmptySimplex)
      (e : A.toGluingData ≅ S), ∀ (A' : AugmentedGluingData.{u}) (_ : Unique A'.EmptySimplex)
        (e' : A'.toGluingData ≅ S), ∃ φ : A' ≅ A,
          Functor.whiskerLeft WithTerminal.incl φ.hom ≫ e.hom = e'.hom := by
  refine ⟨fun A _ n => A.isEmpty_simplex n, fun S => ⟨S.augment, inferInstance, S.augmentRestrict,
    fun A' _ e' => ⟨augmentUnique A' e', ?_⟩⟩⟩
  ext n s
  rfl

/-! ### Regular trisps -/

/-- **Definition 2.47** (p. 30): a trisp is regular if the vertices of each simplex `s`, that is the
values `B_{f_i} s` for the injections `f_i` of a point with value `i`, are distinct. -/
theorem definition_2_47 (S : GluingData.{u}) : S.IsRegular ↔ ∀ (k : ℕ) (s : S.Simplex k)
    (i j : Fin (k + 1)), face (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) s =
      face (SimplexCategory.const ⦋0⦌ ⦋k⦌ j) s → i = j := Iff.rfl

/-- **Definition 2.47** (p. 30): regular trisps are the nonsingular simplicial sets. -/
theorem definition_2_47_nonsingular (S : GluingData.{u}) :
    S.IsRegular ↔ S.toSSet.Nonsingular := nonsingular_toSSet_iff.symm

/-- The text after **Definition 2.47** (p. 30): in a regular trisp, different subsimplices of a
simplex are glued to different simplices, and every closed simplex is mapped injectively to the
space. The second property characterizes regular trisps. -/
theorem definition_2_47_faces (S : GluingData.{u}) :
    (S.IsRegular → ∀ {m n : ℕ} (s : S.Simplex n) (f g : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] [Mono g],
      face f s = face g s → f = g) ∧
    (S.IsRegular ↔ ∀ (n : ℕ) (s : S.Simplex n), Function.Injective (point s)) :=
  ⟨fun hS _ _ _ _ _ _ _ h => hS.face_injective h, isRegular_iff_injective_point⟩

/-- The text after **Definition 2.47** (p. 30): a linear order on the vertices of a generalized
simplicial complex `K` gives a regular trisp; the `n`-simplices are the cells with `n + 1` vertices,
the faces are the faces of `K`, and the space is homeomorphic to the space of `K`. -/
theorem definition_2_47_of_generalized {V : Type u} [LinearOrder V] (K : GeneralizedComplex V) :
    ∃ S : GluingData.{u}, S.IsRegular ∧ Nonempty (S.Space ≃ₜ K.Space) ∧
      ∃ e : ∀ n, S.Simplex n ≃ {σ : K.Cell // (K.vert σ).card = n + 1},
        ∀ {m n : ℕ} (s : S.Simplex m) (t : S.Simplex n),
          (e m s).1 ≤ (e n t).1 ↔ ∃ (f : ⦋m⦌ ⟶ ⦋n⦌) (_ : Mono f), face f t = s :=
  ⟨K.gluing, GeneralizedComplex.gluing_isRegular, ⟨GeneralizedComplex.spaceHomeomorph K⟩,
    fun _ => .refl _, GeneralizedComplex.le_iff_exists_face⟩

/-- The text after **Definition 2.47** (p. 30), conversely: a regular trisp gives a generalized
simplicial complex whose cells are the simplices, whose vertices are the `0`-simplices, and in which
the vertices of a cell are the vertices of the simplex. -/
theorem definition_2_47_forget (hS : S.IsRegular) :
    ∃ (K : GeneralizedComplex (S.Simplex 0)) (e : K.Cell ≃ Σ n : ℕ, S.Simplex n),
      (∀ σ, (K.vert σ : Set (S.Simplex 0)) = Set.range (vertex (e σ).2)) ∧
      ∀ σ τ, σ ≤ τ ↔ ∃ (f : ⦋(e σ).1⦌ ⟶ ⦋(e τ).1⦌) (_ : Mono f), face f (e τ).2 = (e σ).2 := by
  refine ⟨hS.forget, .refl _, fun σ => ?_, fun σ τ => Iff.rfl⟩
  refine (Finset.coe_map _ _).trans ?_
  rw [Finset.coe_univ, Set.image_univ]
  rfl

/-- The text after **Definition 2.47** (p. 30): if the vertices of a generalized simplicial complex
are ordered and the orders are forgotten in the resulting regular trisp, the result is isomorphic to
the original complex. -/
theorem definition_2_47_roundtrip {V : Type u} [LinearOrder V] (K : GeneralizedComplex V) :
    Nonempty (K.Iso (GeneralizedComplex.gluing_isRegular (K := K)).forget) := ⟨K.forgetGluingIso⟩

/-! ### Trisp maps -/

/-- **Definition 2.48** (p. 32). A trisp map assigns to every `n`-simplex `s` a number `n(s) ≤ n`, a
surjection `p(s)` and an `n(s)`-simplex `F(s)`, such that every injection `f` has an injection `g`
with (2.12) and (2.13). These data are the same as maps of the simplicial sets. -/
theorem definition_2_48 (S T : GluingData.{u}) :
    (∀ (F : TrispMap S T) {n : ℕ} (s : S.Simplex n), F.dim s ≤ n ∧ Epi (F.proj s)) ∧
    ∃ e : TrispMap S T ≃ (S.toSSet ⟶ T.toSSet), ∀ (F : TrispMap S T) {n : ℕ} (s : S.Simplex n),
      (e F).app (op ⦋n⦌) (ofSimplex s) =
        T.toSSet.map (F.proj s).op (ofSimplex (F.val s)) :=
  ⟨fun F _ s => ⟨F.dim_le s, F.epi_proj s⟩, TrispMap.equivHom S T, fun F _ s =>
    (F.toHom_ofSimplex s).trans (map_op_ofSimplex (F.proj s) (F.val s)).symm⟩

/-- **Displays (2.12) and (2.13)** (p. 32): `g ∘ p(B_f s) = p(s) ∘ f` and `B_g (F s) = F(B_f s)`.
The injection `g` is unique. In Lean the composition `g ∘ p` is written `p ≫ g`. -/
theorem display_2_12 (F : TrispMap S T) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) :
    (∃ (g : ⦋F.dim (face f s)⦌ ⟶ ⦋F.dim s⦌) (_ : Mono g),
      F.proj (face f s) ≫ g = f ≫ F.proj s ∧ face g (F.val s) = F.val (face f s)) ∧
    ∃! g : ⦋F.dim (face f s)⦌ ⟶ ⦋F.dim s⦌, F.proj (face f s) ≫ g = f ≫ F.proj s :=
  ⟨F.exists_face f s, F.existsUnique_face f s⟩

/-- The text after **Definition 2.48** (p. 32): the composition of trisp maps is a trisp map, the
composition is associative and has the identity maps as units, and it is the composition of the maps
of simplicial sets. -/
theorem definition_2_48_comp (F : TrispMap S T) (G : TrispMap T U) :
    (F.comp G).toHom = F.toHom ≫ G.toHom ∧ (TrispMap.id S).comp F = F ∧
    F.comp (TrispMap.id T) = F ∧
    ∀ {W : GluingData.{u}} (H : TrispMap U W), (F.comp G).comp H = F.comp (G.comp H) :=
  ⟨TrispMap.toHom_comp F G, TrispMap.id_comp F, TrispMap.comp_id F, TrispMap.comp_assoc F G⟩

/-- **Display (2.14)** (p. 32): an automorphism `F` of a trisp has `n(s) = n` and `p(s) = id`, and
it commutes with the gluing maps. That is, it is given by bijections `φ n` of the sets of
`n`-simplices with `B_f (φ s) = φ (B_f s)`. -/
theorem display_2_14 (F G : TrispMap S S) (h : F.comp G = .id S) (h' : G.comp F = .id S) :
    ∃ φ : S ≅ S, F = TrispMap.ofGluing φ.hom ∧
      (∀ {n : ℕ} (s : S.Simplex n), (TrispMap.ofGluing φ.hom).dim s = n ∧
        (TrispMap.ofGluing φ.hom).proj s = 𝟙 ⦋n⦌) ∧
      ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n),
        face f (φ.hom.app (op ⦋n⦌ₛ) s) = φ.hom.app (op ⦋m⦌ₛ) (face f s) := by
  obtain ⟨φ, h1, -⟩ := TrispMap.exists_iso_of_inverse h h'
  exact ⟨φ, h1, fun _ => ⟨rfl, rfl⟩, fun f _ s => (app_face φ.hom f s).symm⟩

end CombinatorialAlgebraicTopology
