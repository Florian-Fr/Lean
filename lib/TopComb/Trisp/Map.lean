module

public import TopComb.Trisp.Gluing

/-!
# Trisp maps

A *trisp map* `F` from `S` to `T`, in terms of gluing data, assigns to every `n`-simplex `s` of `S`
a number `n(s)`, an order-preserving surjection `p(s) : [n] → [n(s)]` and an `n(s)`-simplex `F(s)`
of `T`, such that for every order-preserving injection `f : [m] → [n]` there is an order-preserving
injection `g` with `g ∘ p(B_f s) = p(s) ∘ f` and `B_g (F(s)) = F(B_f s)`
(`TopComb.GluingData.TrispMap`). So a trisp map may collapse simplices. Trisp maps are the same as
maps of the simplicial sets of `S` and `T` (`TopComb.GluingData.TrispMap.equivHom`), compatibly with
composition; isomorphisms of trisps are isomorphisms of the gluing data
(`TopComb.GluingData.TrispMap.exists_iso_of_inverse`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Definition 2.48.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite

open scoped Simplicial

namespace TopComb

namespace GluingData

/-- A **trisp map** between trisps given by gluing data. -/
structure TrispMap (S T : GluingData.{u}) where
  /-- The dimension `n(s)` of the image of `s`. -/
  dim {n : ℕ} (s : S.Simplex n) : ℕ
  /-- The surjection `p(s)`. -/
  proj {n : ℕ} (s : S.Simplex n) : ⦋n⦌ ⟶ ⦋dim s⦌
  epi_proj {n : ℕ} (s : S.Simplex n) : Epi (proj s)
  /-- The simplex `F(s)`. -/
  val {n : ℕ} (s : S.Simplex n) : T.Simplex (dim s)
  exists_face {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) :
    ∃ (g : ⦋dim (face f s)⦌ ⟶ ⦋dim s⦌) (_ : Mono g),
      proj (face f s) ≫ g = f ≫ proj s ∧ face g (val s) = val (face f s)

variable {S T U : GluingData.{u}}

/-- Equality of simplices with degeneracies, in terms of the comparison of their dimensions. -/
theorem mk_eq_mk_iff_exists {n : SimplexCategory} {a b : ℕ} {p : n ⟶ ⦋a⦌} {q : n ⟶ ⦋b⦌} [Epi p]
    [Epi q] {t : T.Simplex a} {t' : T.Simplex b} : mk p t = mk q t' ↔
      ∃ (i : ⦋a⦌ ⟶ ⦋b⦌) (_ : Mono i), p ≫ i = q ∧ face i t' = t := by
  constructor
  · intro h
    obtain rfl : a = b := congrArg len h
    obtain ⟨rfl, rfl⟩ := mk_eq_mk_iff.mp h
    exact ⟨𝟙 _, inferInstance, Category.comp_id _, face_id _⟩
  · rintro ⟨i, _, h, rfl⟩
    exact Deg.mk_face_eq p q i h t'

namespace TrispMap

attribute [instance] epi_proj

/-- The dimension of the image is at most the dimension. -/
theorem dim_le (F : TrispMap S T) {n : ℕ} (s : S.Simplex n) : F.dim s ≤ n :=
  SimplexCategory.le_of_epi (F.proj s)

/-- The injection `g` in the axiom is unique. -/
theorem existsUnique_face (F : TrispMap S T) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f]
    (s : S.Simplex n) : ∃! g : ⦋F.dim (face f s)⦌ ⟶ ⦋F.dim s⦌,
      F.proj (face f s) ≫ g = f ≫ F.proj s := by
  obtain ⟨g, _, h, -⟩ := F.exists_face f s
  exact ⟨g, h, fun g' h' => (cancel_epi (F.proj (face f s))).mp (h'.trans h.symm)⟩

/-- The image of a simplex, as a possibly degenerate simplex. -/
def image (F : TrispMap S T) {n : ℕ} (s : S.Simplex n) : T.toSSet _⦋n⦌ :=
  GluingData.mk (F.proj s) (F.val s)

theorem image_face (F : TrispMap S T) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) :
    F.image (face f s) = T.toSSet.map f.op (F.image s) := by
  obtain ⟨g, _, h1, h2⟩ := F.exists_face f s
  rw [image, image, map_mk f h1, h2]

/-- A trisp map is determined by the images of the simplices. -/
theorem ext_image {F G : TrispMap S T} (h : ∀ (n : ℕ) (s : S.Simplex n), F.image s = G.image s) :
    F = G := by
  let D (F : TrispMap S T) (n : ℕ) (s : S.Simplex n) : T.Deg ⦋n⦌ := ⟨F.dim s, F.proj s, F.val s⟩
  have hD : D F = D G := funext fun n => funext fun s => h n s
  let R (D : ∀ n : ℕ, S.Simplex n → T.Deg ⦋n⦌) (hD : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f]
      (s : S.Simplex n), ∃ (g : ⦋(D _ (face f s)).len⦌ ⟶ ⦋(D _ s).len⦌) (_ : Mono g),
        (D _ (face f s)).p ≫ g = f ≫ (D _ s).p ∧ face g (D _ s).core = (D _ (face f s)).core) :
      TrispMap S T :=
    ⟨fun s => (D _ s).len, fun s => (D _ s).p, fun s => (D _ s).epi, fun s => (D _ s).core, hD⟩
  have hR : ∀ (D D' : ∀ n : ℕ, S.Simplex n → T.Deg ⦋n⦌) (hD) (hD'), D = D' →
      R D hD = R D' hD' := by rintro D _ _ _ rfl; rfl
  exact hR (D F) (D G) F.exists_face G.exists_face hD

/-- The map of simplicial sets given by a trisp map. -/
def toHom (F : TrispMap S T) : S.toSSet ⟶ T.toSSet :=
  desc
    { app := fun n => ↾fun s : S.Simplex n.unop.len => F.image s
      naturality := fun m n f => by
        ext s
        exact (congrArg F.image (map_op_eq_face f.unop s)).trans
          (F.image_face (operator f.unop) s) }

@[simp]
theorem toHom_ofSimplex (F : TrispMap S T) {n : ℕ} (s : S.Simplex n) :
    F.toHom.app (op ⦋n⦌) (ofSimplex s) = F.image s := desc_ofSimplex _ s

theorem toHom_mk (F : TrispMap S T) {n : SimplexCategory} {a : ℕ} (p : n ⟶ ⦋a⦌) [Epi p]
    (s : S.Simplex a) : F.toHom.app (op n) (GluingData.mk p s) =
      GluingData.mk (p ≫ F.proj s) (F.val s) := by
  rw [← map_op_ofSimplex, NatTrans.naturality_apply, toHom_ofSimplex, image,
    map_mk p (i := 𝟙 _) (Category.comp_id _), face_id]

/-- The trisp map given by a map of simplicial sets. -/
def ofHom (φ : S.toSSet ⟶ T.toSSet) : TrispMap S T where
  dim {n} s := len (φ.app (op ⦋n⦌) (ofSimplex s))
  proj {n} s := Deg.p (φ.app (op ⦋n⦌) (ofSimplex s))
  epi_proj {n} s := Deg.epi (φ.app (op ⦋n⦌) (ofSimplex s))
  val {n} s := Deg.core (φ.app (op ⦋n⦌) (ofSimplex s))
  exists_face {m n} f _ s := by
    obtain ⟨a, p, _, t, h⟩ := exists_mk (φ.app (op ⦋n⦌) (ofSimplex s))
    obtain ⟨b, q, _, t', h'⟩ := exists_mk (φ.app (op ⦋m⦌) (ofSimplex (face f s)))
    obtain ⟨c, e, i, _, _, hi⟩ := Deg.exists_fac (f ≫ p)
    have h1 : GluingData.mk q t' = GluingData.mk e (face i t) := by
      rw [h', ← toSSet_map_ofSimplex, NatTrans.naturality_apply, ← h, map_mk f hi]
    obtain ⟨j, _, h2, h3⟩ := mk_eq_mk_iff_exists.mp h1
    have : Mono (j ≫ i) := mono_comp j i
    rw [← h, ← h']
    refine ⟨j ≫ i, this, ?_, ?_⟩
    · change q ≫ j ≫ i = f ≫ p
      rw [← Category.assoc, h2, hi]
    · change face (j ≫ i) t = t'
      rw [face_comp, h3]

theorem ofHom_image (φ : S.toSSet ⟶ T.toSSet) {n : ℕ} (s : S.Simplex n) :
    (ofHom φ).image s = φ.app (op ⦋n⦌) (ofSimplex s) := rfl

/-- **Trisp maps are maps of simplicial sets.** -/
def equivHom (S T : GluingData.{u}) : TrispMap S T ≃ (S.toSSet ⟶ T.toSSet) where
  toFun := toHom
  invFun := ofHom
  left_inv F := ext_image fun _ s => (ofHom_image _ s).trans (toHom_ofSimplex F s)
  right_inv φ := toSSet_hom_ext fun _ s => (toHom_ofSimplex _ s).trans (ofHom_image φ s)

/-- The identity trisp map. -/
def id (S : GluingData.{u}) : TrispMap S S where
  dim {n} _ := n
  proj {n} _ := 𝟙 ⦋n⦌
  epi_proj _ := inferInstance
  val s := s
  exists_face f _ s := ⟨f, inferInstance, by simp, rfl⟩

/-- The composition of trisp maps: the surjections are composed. -/
def comp (F : TrispMap S T) (G : TrispMap T U) : TrispMap S U where
  dim s := G.dim (F.val s)
  proj s := F.proj s ≫ G.proj (F.val s)
  epi_proj s := epi_comp _ _
  val s := G.val (F.val s)
  exists_face f _ s := by
    obtain ⟨g, _, h1, h2⟩ := F.exists_face f s
    obtain ⟨g', _, h3, h4⟩ := G.exists_face g (F.val s)
    rw [← h2]
    refine ⟨g', inferInstance, ?_, h4⟩
    rw [Category.assoc, h3, ← Category.assoc, h1, Category.assoc]

@[simp]
theorem toHom_id : (id S).toHom = 𝟙 S.toSSet :=
  toSSet_hom_ext fun _ s => toHom_ofSimplex _ s

@[simp]
theorem toHom_comp (F : TrispMap S T) (G : TrispMap T U) :
    (F.comp G).toHom = F.toHom ≫ G.toHom := by
  refine toSSet_hom_ext fun n s => ?_
  rw [toHom_ofSimplex, NatTrans.comp_app, ConcreteCategory.comp_apply, toHom_ofSimplex, image,
    image, toHom_mk]
  rfl

theorem toHom_injective : Function.Injective (toHom : TrispMap S T → _) := (equivHom S T).injective

theorem id_comp (F : TrispMap S T) : (id S).comp F = F := toHom_injective (by simp)

theorem comp_id (F : TrispMap S T) : F.comp (id T) = F := toHom_injective (by simp)

theorem comp_assoc {W : GluingData.{u}} (F : TrispMap S T) (G : TrispMap T U) (H : TrispMap U W) :
    (F.comp G).comp H = F.comp (G.comp H) := toHom_injective (by simp)

/-- A map of gluing data, which commutes with the gluing maps, is a trisp map that does not
collapse any simplex. -/
def ofGluing (φ : S ⟶ T) : TrispMap S T where
  dim {n} _ := n
  proj {n} _ := 𝟙 ⦋n⦌
  epi_proj _ := inferInstance
  val s := φ.app _ s
  exists_face f _ s := ⟨f, inferInstance, by simp, (app_face φ f s).symm⟩

@[simp]
theorem toHom_ofGluing (φ : S ⟶ T) : (ofGluing φ).toHom = mapSSet φ :=
  toSSet_hom_ext fun _ s => toHom_ofSimplex _ s

/-- **Isomorphisms of trisps** do not collapse simplices: a trisp map with an inverse is given by an
isomorphism `φ` of the gluing data. So `n(s) = n`, `p(s) = id`, and `φ` commutes with the gluing
maps. -/
theorem exists_iso_of_inverse {F : TrispMap S T} {G : TrispMap T S} (h : F.comp G = id S)
    (h' : G.comp F = id T) : ∃ φ : S ≅ T, F = ofGluing φ.hom ∧ G = ofGluing φ.inv := by
  let e : S.toSSet ≅ T.toSSet :=
    ⟨F.toHom, G.toHom, by rw [← toHom_comp, h, toHom_id], by rw [← toHom_comp, h', toHom_id]⟩
  let φ : S ≅ T := gluingDataEquivalence.functor.preimageIso (X := S) (Y := T)
    (TrispCat.isoMk (X := ⟨S.toSSet⟩) (Y := ⟨T.toSSet⟩) e)
  have h1 : mapSSet φ.hom = F.toHom := congrArg TrispCat.Hom.hom
    (gluingDataEquivalence.functor.map_preimage (X := S) (Y := T)
      (TrispCat.isoMk (X := ⟨S.toSSet⟩) (Y := ⟨T.toSSet⟩) e).hom)
  have h2 : mapSSet φ.inv = G.toHom := congrArg TrispCat.Hom.hom
    (gluingDataEquivalence.functor.map_preimage (X := T) (Y := S)
      (TrispCat.isoMk (X := ⟨S.toSSet⟩) (Y := ⟨T.toSSet⟩) e).inv)
  exact ⟨φ, toHom_injective (by rw [toHom_ofGluing, h1]),
    toHom_injective (by rw [toHom_ofGluing, h2])⟩

end TrispMap

end GluingData

end TopComb
