module

public import TopComb.Trisp.Link

/-!
# Trisps that are the star of a vertex

Links and cones are functorial for isomorphisms (`TopComb.GluingData.linkIso`, `coneIso`). A trisp
is isomorphic to the star of its vertex `v`, that is, to the cone over the link of `v`, if `v`
occurs at most once in every simplex, a simplex with the vertex `v` is determined by the opposite
face and the position of `v`, and every simplex without the vertex `v` is a face opposite to `v`
(`TopComb.GluingData.IsStarOf`, `IsStarOf.isoStar`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 2.3.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite

open scoped Simplicial

namespace TopComb.GluingData

variable {S S' L L' : GluingData.{u}}

/-- The vertices of a face. -/
theorem vertex_faceEmb {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (s : S.Simplex n)
    (i : Fin (m + 1)) : vertex (faceEmb f s) i = vertex s (f i) := by
  rw [faceEmb_eq_face, vertex_face]
  rfl

/-- Maps of gluing data commute with the face maps. -/
theorem app_faceEmb (φ : S ⟶ S') {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (s : S.Simplex n) :
    φ.app _ (faceEmb f s) = faceEmb f (φ.app _ s) :=
  NatTrans.naturality_apply φ _ s

/-- A map of gluing data that is bijective on simplices is an isomorphism. -/
def isoOfBijective (φ : S ⟶ S') (h : ∀ n, Function.Bijective (φ.app (op ⦋n⦌ₛ))) : S ≅ S' :=
  have (n : SemiSimplexCategoryᵒᵖ) : IsIso (φ.app n) := (isIso_iff_bijective _).mpr (h n.unop.len)
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  asIso φ

/-- The isomorphism given by a bijective map is this map. -/
@[simp]
theorem isoOfBijective_hom (φ : S ⟶ S') (h : ∀ n, Function.Bijective (φ.app (op ⦋n⦌ₛ))) :
    (isoOfBijective φ h).hom = φ := rfl

/-- A map of gluing data with image in the image of an injective map `ι` factors through `ι`. -/
def liftHom (ι : L ⟶ S) (hι : ∀ n, Function.Injective (ι.app (op ⦋n⦌ₛ))) (φ : S' ⟶ S)
    (hφ : ∀ n (s : S'.Simplex n), ∃ l : L.Simplex n, ι.app _ l = φ.app _ s) : S' ⟶ L where
  app n := ↾fun s => (hφ n.unop.len s).choose
  naturality a b f := by
    ext s
    apply hι b.unop.len
    refine (hφ b.unop.len _).choose_spec.trans ?_
    refine (NatTrans.naturality_apply φ f s).trans ?_
    refine .trans ?_ (NatTrans.naturality_apply ι f _).symm
    exact congrArg (S.map f) (hφ a.unop.len s).choose_spec.symm

/-- The composition of `ι` and the map given by `liftHom` is `φ`. -/
theorem app_liftHom (ι : L ⟶ S) (hι : ∀ n, Function.Injective (ι.app (op ⦋n⦌ₛ))) (φ : S' ⟶ S)
    (hφ : ∀ n (s : S'.Simplex n), ∃ l : L.Simplex n, ι.app _ l = φ.app _ s) {n : ℕ}
    (s : S'.Simplex n) : ι.app (op ⦋n⦌ₛ) ((liftHom ι hι φ hφ).app (op ⦋n⦌ₛ) s) = φ.app _ s :=
  (hφ n s).choose_spec

/-- Two maps with the same image. -/
theorem exists_of_range_eq {ι : L ⟶ S} {φ : S' ⟶ S}
    (h : ∀ n, Set.range (φ.app (op ⦋n⦌ₛ)) = Set.range (ι.app (op ⦋n⦌ₛ))) (n : ℕ)
    (s : S'.Simplex n) : ∃ l : L.Simplex n, ι.app _ l = φ.app _ s :=
  (h n).subset (Set.mem_range_self s)

/-- Two injective maps of gluing data with the same image have isomorphic sources. -/
def isoOfRangeEq (ι : L ⟶ S) (hι : ∀ n, Function.Injective (ι.app (op ⦋n⦌ₛ))) (φ : S' ⟶ S)
    (hφ : ∀ n, Function.Injective (φ.app (op ⦋n⦌ₛ)))
    (h : ∀ n, Set.range (φ.app (op ⦋n⦌ₛ)) = Set.range (ι.app (op ⦋n⦌ₛ))) : S' ≅ L :=
  isoOfBijective (liftHom ι hι φ (exists_of_range_eq h)) fun n => by
    constructor
    · intro s t hst
      apply hφ n
      exact (app_liftHom ι hι φ (exists_of_range_eq h) s).symm.trans
        ((congrArg _ hst).trans (app_liftHom ι hι φ (exists_of_range_eq h) t))
    · intro l
      obtain ⟨s, hs⟩ := (h n).superset ⟨l, rfl⟩
      exact ⟨s, hι n ((app_liftHom ι hι φ _ s).trans hs)⟩

/-- The isomorphism of `isoOfRangeEq` is compatible with the two maps. -/
theorem app_isoOfRangeEq_hom (ι : L ⟶ S) (hι : ∀ n, Function.Injective (ι.app (op ⦋n⦌ₛ)))
    (φ : S' ⟶ S) (hφ : ∀ n, Function.Injective (φ.app (op ⦋n⦌ₛ)))
    (h : ∀ n, Set.range (φ.app (op ⦋n⦌ₛ)) = Set.range (ι.app (op ⦋n⦌ₛ))) {n : ℕ}
    (s : S'.Simplex n) :
    ι.app (op ⦋n⦌ₛ) ((isoOfRangeEq ι hι φ hφ h).hom.app (op ⦋n⦌ₛ) s) = φ.app _ s :=
  app_liftHom ι hι φ (exists_of_range_eq h) s

/-! ### Naturality of cones -/

/-- The image of a simplex on an ordered set. -/
def SimplexOn.map {T : Type} [LinearOrder T] (φ : L ⟶ L') (s : L.SimplexOn T) :
    L'.SimplexOn T where
  val m e := φ.app (op ⦋m⦌ₛ) (s.val m e)
  val_trans k m f e := (congrArg _ (s.val_trans k m f e)).trans (app_faceEmb φ f _)

/-- The image of an `n`-simplex, seen as a simplex on an ordered set. -/
theorem SimplexOn.map_ofSimplex (φ : L ⟶ L') {n : ℕ} (s : L.Simplex n) :
    (ofSimplex s).map φ = ofSimplex (φ.app (op ⦋n⦌ₛ) s) :=
  SimplexOn.ext (funext fun _ => funext fun e => app_faceEmb φ e s)

/-- The vertices of the image of a simplex. -/
theorem SimplexOn.map_vertex {T : Type} [LinearOrder T] (φ : L ⟶ L') (s : L.SimplexOn T) (i : T) :
    (s.map φ).vertex i = φ.app (op ⦋0⦌ₛ) (s.vertex i) := rfl

/-- The map of cones that is induced by a map of the bases, if the vertices after the apex are
mapped to vertices after the apex, and the ones before the apex to ones before the apex. -/
def coneHom (φ : L ⟶ L') {B : Set (L.Simplex 0)} {B' : Set (L'.Simplex 0)}
    (hB : ∀ v, φ.app (op ⦋0⦌ₛ) v ∈ B' ↔ v ∈ B) : L.cone B ⟶ L'.cone B' where
  app n := ↾fun c : ConeSimplex L B n.unop.len =>
    ({ apex := c.apex
       eq_of_apex := c.eq_of_apex
       rest := c.rest.map φ
       lt_iff := fun i hi j => (c.lt_iff i hi j).trans (hB _).symm } :
      ConeSimplex L' B' n.unop.len)
  naturality _ _ _ := rfl

/-- The map of cones extends the map of the bases. -/
theorem coneBase_coneHom (φ : L ⟶ L') {B : Set (L.Simplex 0)} {B' : Set (L'.Simplex 0)}
    (hB : ∀ v, φ.app (op ⦋0⦌ₛ) v ∈ B' ↔ v ∈ B) :
    coneBase L B ≫ coneHom φ hB = φ ≫ coneBase L' B' := by
  ext n s
  exact ConeSimplex.ext rfl (heq_of_eq (SimplexOn.ext (funext fun m => funext fun e =>
    app_faceEmb (n := n.unop.len) φ (e.trans (OrderEmbedding.subtype _)) s)))

/-- The map of cones sends the apex to the apex. -/
theorem coneHom_coneApex (φ : L ⟶ L') {B : Set (L.Simplex 0)} {B' : Set (L'.Simplex 0)}
    (hB : ∀ v, φ.app (op ⦋0⦌ₛ) v ∈ B' ↔ v ∈ B) :
    (coneHom φ hB).app (op ⦋0⦌ₛ) (coneApex L B) = coneApex L' B' :=
  ConeSimplex.eq_coneApex (p := 0) _ trivial

/-- **An isomorphism of the bases induces an isomorphism of the cones.** -/
def coneIso (e : L ≅ L') {B : Set (L.Simplex 0)} {B' : Set (L'.Simplex 0)}
    (hB : ∀ v, e.hom.app (op ⦋0⦌ₛ) v ∈ B' ↔ v ∈ B) : L.cone B ≅ L'.cone B' where
  hom := coneHom e.hom hB
  inv := coneHom e.inv fun v => by
    rw [← hB]
    exact Eq.to_iff (congrArg (· ∈ B') (e.inv_hom_id_app_apply _ v))
  hom_inv_id := by
    ext n c
    refine ConeSimplex.ext rfl (heq_of_eq (SimplexOn.ext (funext fun m => funext fun f => ?_)))
    exact e.hom_inv_id_app_apply _ _
  inv_hom_id := by
    ext n c
    refine ConeSimplex.ext rfl (heq_of_eq (SimplexOn.ext (funext fun m => funext fun f => ?_)))
    exact e.inv_hom_id_app_apply _ _

/-! ### The simplices of a cone -/

section ConeSimplices

variable {B : Set (L.Simplex 0)} (hB : L.IsCut B)

variable (B) in
/-- The base is contained in the cone. -/
theorem coneBase_app_injective (n : ℕ) :
    Function.Injective ((coneBase L B).app (op ⦋n⦌ₛ)) := fun s t h =>
  (ConeSimplex.toBase_coneBaseSimplex (B := B) s).symm.trans
    ((ConeSimplex.toBase_congr h fun _ => id).trans (ConeSimplex.toBase_coneBaseSimplex t))

include hB in
/-- Different simplices of the base span different simplices with the apex. -/
theorem coneInsert_injective {n : ℕ} :
    Function.Injective (coneInsert (L := L) hB (n := n)) := fun s t h => by
  have hp : cutPosition hB s = cutPosition hB t := by
    have h1 : (coneInsert hB s).apex (cutPosition hB s) := rfl
    rw [h] at h1
    exact h1
  apply coneBase_app_injective B n
  refine (ConeSimplex.restrict_succAbove_coneInsert hB s).symm.trans ?_
  rw [h, hp]
  exact ConeSimplex.restrict_succAbove_coneInsert hB t

/-- The simplex spanned by the apex and a simplex `s` of the base has the apex as a vertex, and the
face opposite to the apex is `s`. -/
theorem coneInsert_faces {n : ℕ} (s : L.Simplex n) :
    vertex (S := L.cone B) (n := n + 1) (coneInsert hB s) (cutPosition hB s) = coneApex L B ∧
      faceEmb (S := L.cone B) (Fin.succAboveOrderEmb (cutPosition hB s)) (coneInsert hB s) =
        (coneBase L B).app (op ⦋n⦌ₛ) s :=
  ⟨(faceEmb_eq_face (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => cutPosition hB s)
      fun a b h => by omega) (S := L.cone B) (coneInsert hB s)).symm.trans
      (ConeSimplex.eq_coneApex (p := 0) _ rfl),
    ConeSimplex.restrict_succAbove_coneInsert hB s⟩

include hB in
/-- A simplex of the cone of positive dimension is a simplex of the base or is spanned by the apex
and a simplex of the base. -/
theorem mem_range_coneBase_or_coneInsert {n : ℕ} (s : (L.cone B).Simplex (n + 1)) :
    s ∈ Set.range ((coneBase L B).app (op ⦋n + 1⦌ₛ)) ∨ s ∈ Set.range (coneInsert hB (n := n)) := by
  by_cases h : ∃ i, ConeSimplex.apex s i
  · obtain ⟨i, hi⟩ := h
    exact .inr (ConeSimplex.exists_eq_insert hB s hi)
  · exact .inl (ConeSimplex.exists_eq_base s (not_exists.mp h))

/-- A vertex of the cone is the apex or a vertex of the base. -/
theorem eq_coneApex_or_mem_range_coneBase (s : (L.cone B).Simplex 0) :
    s = coneApex L B ∨ s ∈ Set.range ((coneBase L B).app (op ⦋0⦌ₛ)) := by
  by_cases h : ∃ i, ConeSimplex.apex s i
  · obtain ⟨i, hi⟩ := h
    exact .inl (ConeSimplex.eq_coneApex s hi)
  · exact .inr (ConeSimplex.exists_eq_base s (not_exists.mp h))

/-- The apex is not a vertex of the base. -/
theorem coneApex_notMem_range_coneBase :
    coneApex L B ∉ Set.range ((coneBase L B).app (op ⦋0⦌ₛ)) := by
  rintro ⟨s, hs⟩
  have h : (coneApex L B).apex 0 := trivial
  rw [← hs] at h
  exact h

end ConeSimplices

/-! ### Naturality of links -/

/-- The image of a simplex of the link. -/
def LinkSimplex.map (φ : S ⟶ S') {m k : ℕ} {σ : S.Simplex m} (c : LinkSimplex σ k) :
    LinkSimplex (φ.app (op ⦋m⦌ₛ) σ) k where
  place := c.place
  monotone := c.monotone
  simplex := c.simplex.map φ
  restrict_inl := (congrArg (SimplexOn.map φ) c.restrict_inl).trans (SimplexOn.map_ofSimplex φ σ)

/-- The positions of the vertices of `σ` in the image of a simplex. -/
theorem LinkSimplex.pos_map (φ : S ⟶ S') {m k : ℕ} {σ : S.Simplex m} (c : LinkSimplex σ k) :
    (c.map φ).pos = c.pos := rfl

/-- The simplex spanned by all vertices of the image is the image of this simplex. -/
theorem LinkSimplex.total_map (φ : S ⟶ S') {m k : ℕ} {σ : S.Simplex m} (c : LinkSimplex σ k) :
    (c.map φ).total = φ.app (op ⦋k + m + 1⦌ₛ) c.total := rfl

/-- The map of links that is induced by a map of trisps. -/
def linkHom (φ : S ⟶ S') {m : ℕ} (σ : S.Simplex m) :
    link σ ⟶ link (φ.app (op ⦋m⦌ₛ) σ) where
  app n := ↾fun c : LinkSimplex σ n.unop.len => c.map φ
  naturality _ _ _ := rfl

/-- If for every simplex `τ'` with the face `φ σ` along `f` there is exactly one simplex `τ` with
the face `σ` along `f` that is mapped to `τ'`, then the links of `σ` and of `φ σ` are isomorphic. -/
def linkIso (φ : S ⟶ S') {m : ℕ} (σ : S.Simplex m)
    (h : ∀ (n : ℕ) (f : Fin (m + 1) ↪o Fin (n + 1)) (τ' : S'.Simplex n),
      faceEmb f τ' = φ.app (op ⦋m⦌ₛ) σ → ∃! τ : S.Simplex n, φ.app _ τ = τ' ∧ faceEmb f τ = σ) :
    link σ ≅ link (φ.app (op ⦋m⦌ₛ) σ) :=
  isoOfBijective (linkHom φ σ) fun k => by
    have hφ (c : LinkSimplex σ k) : faceEmb c.pos (φ.app (op ⦋k + m + 1⦌ₛ) c.total) =
        φ.app (op ⦋m⦌ₛ) σ := (app_faceEmb φ c.pos c.total).symm.trans
      (congrArg (φ.app (op ⦋m⦌ₛ)) c.faceEmb_pos_total)
    constructor
    · intro c d hcd
      change LinkSimplex σ k at c d
      change c.map φ = d.map φ at hcd
      have hp : (c.map φ).pos = (d.map φ).pos := congrArg LinkSimplex.pos hcd
      have ht : φ.app (op ⦋k + m + 1⦌ₛ) c.total = φ.app (op ⦋k + m + 1⦌ₛ) d.total :=
        (congrArg LinkSimplex.total hcd : (c.map φ).total = (d.map φ).total)
      exact LinkSimplex.ext_total hp ((h (k + m + 1) c.pos _ (hφ c)).unique
        ⟨rfl, c.faceEmb_pos_total⟩ ⟨ht.symm, hp ▸ d.faceEmb_pos_total⟩)
    · intro c
      change LinkSimplex (φ.app (op ⦋m⦌ₛ) σ) k at c
      obtain ⟨τ, ⟨h1, h2⟩, -⟩ := h (k + m + 1) c.pos c.total c.faceEmb_pos_total
      obtain ⟨d, hd, hd'⟩ := LinkSimplex.exists_total_eq c.pos τ h2
      exact ⟨d, LinkSimplex.ext_total hd ((congrArg (φ.app (op ⦋k + m + 1⦌ₛ)) hd').trans h1)⟩

/-- The map of links preserves and reflects the vertices that come after all vertices of `σ`. -/
theorem linkHom_mem_afterVertices (φ : S ⟶ S') {m : ℕ} (σ : S.Simplex m)
    (v : (link σ).Simplex 0) :
    (linkHom φ σ).app (op ⦋0⦌ₛ) v ∈ afterVertices (φ.app (op ⦋m⦌ₛ) σ) ↔ v ∈ afterVertices σ :=
  Iff.rfl

/-! ### Trisps that are the star of a vertex -/

/-- `IsStarOf v` states that the vertex `v` occurs at most once in every simplex, that a simplex
with the vertex `v` is determined by the opposite face and the position of `v`, and that every
simplex without the vertex `v` is a face opposite to `v`, in exactly one way. -/
structure IsStarOf (v : S.Simplex 0) : Prop where
  /-- The vertex `v` occurs at most once. -/
  eq_of_vertex : ∀ (n : ℕ) (s : S.Simplex n) (i j : Fin (n + 1)), vertex s i = v →
    vertex s j = v → i = j
  /-- The simplices of the link are determined by the opposite faces. -/
  injective : ∀ n, Function.Injective ((linkMap v).app (op ⦋n⦌ₛ))
  /-- The simplices without the vertex `v` are faces opposite to `v`. -/
  exists_eq : ∀ (n : ℕ) (s : S.Simplex n), (∀ i, vertex s i ≠ v) →
    ∃ c : (link v).Simplex n, (linkMap v).app _ c = s

/-- The order-preserving injection of one element. -/
def constEmb {n : ℕ} (i : Fin (n + 1)) :
    Fin (0 + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun _ => i) fun a b h => by omega

/-- The face along the injection with image `i` is the `i`-th vertex. -/
theorem faceEmb_constEmb {n : ℕ} (i : Fin (n + 1)) (s : S.Simplex n) :
    faceEmb (constEmb i) s = vertex s i := faceEmb_eq_face _ s

/-- The face along an injection of one element is a vertex. -/
theorem faceEmb_eq_vertex {n : ℕ} (f : Fin (0 + 1) ↪o Fin (n + 1))
    (s : S.Simplex n) : faceEmb f s = vertex s (f 0) := by
  rw [← faceEmb_constEmb]
  congr 1
  ext i : 1
  exact congrArg f (Subsingleton.elim (α := Fin 1) i 0)

namespace LinkSimplex

variable {v : S.Simplex 0} {k : ℕ}

/-- The simplex `c.total` has the vertex `v` at the position `c.pos 0`. -/
theorem vertex_total_pos (c : LinkSimplex v k) : vertex (n := k + 0 + 1) c.total (c.pos 0) = v := by
  have h := vertex_faceEmb (n := k + 0 + 1) c.pos c.total 0
  rw [c.faceEmb_pos_total] at h
  refine h.symm.trans ?_
  rw [← SimplexOn.vertex_ofSimplex]
  refine (congrArg (fun e : Fin 1 ↪o Fin 1 => faceEmb e v) ?_).trans (faceEmb_refl v)
  ext i : 1
  exact Subsingleton.elim (α := Fin 1) _ _

/-- For a simplex `τ` with the vertex `v` at the position `i` there is a simplex of the link. -/
theorem exists_of_vertex (i : Fin (k + 0 + 2)) (τ : S.Simplex (k + 0 + 1)) (h : vertex τ i = v) :
    ∃ c : LinkSimplex v k, c.pos 0 = i ∧ c.total = τ := by
  obtain ⟨c, hc, ht⟩ := exists_total_eq (σ := v) (constEmb (n := k + 0 + 1) i) τ
    ((faceEmb_constEmb (n := k + 0 + 1) i τ).trans h)
  exact ⟨c, by rw [hc]; rfl, ht⟩

/-- If `v` occurs at most once in every simplex, then it is not a vertex of the faces opposite to
it. -/
theorem rest_vertex_ne (h : ∀ (n : ℕ) (s : S.Simplex n) (i j : Fin (n + 1)), vertex s i = v →
    vertex s j = v → i = j) (c : LinkSimplex v k) (j : Fin (k + 1)) : vertex c.rest j ≠ v := by
  rw [rest_eq, vertex_faceEmb (n := k + 0 + 1)]
  intro h'
  exact complFace_ne c.pos 0 j (h _ _ _ _ h' c.vertex_total_pos)

end LinkSimplex

/-- A set with two elements has only two elements. -/
theorem eq_of_ne_of_ne {a b x : Fin 2} (hab : a ≠ b) (hx : x ≠ a) : x = b := by omega

/-- Two different vertices of a simplex span an edge. -/
theorem exists_edge {n : ℕ} {i j : Fin (n + 1)} (h : i ≠ j) :
    ∃ (g : Fin 2 ↪o Fin (n + 1)) (a b : Fin 2), a ≠ b ∧ g a = i ∧ g b = j := by
  rcases h.lt_or_gt with h | h
  · refine ⟨OrderEmbedding.ofStrictMono ![i, j] ?_, 0, 1, by decide, rfl, rfl⟩
    rw [Fin.strictMono_iff_lt_succ]
    intro a
    fin_cases a
    exact h
  · refine ⟨OrderEmbedding.ofStrictMono ![j, i] ?_, 1, 0, by decide, rfl, rfl⟩
    rw [Fin.strictMono_iff_lt_succ]
    intro a
    fin_cases a
    exact h

namespace IsStarOf

variable {v : S.Simplex 0}

/-- A face without the vertex `v`, as a simplex of the link. -/
def linkFace (h : IsStarOf v) {m n : ℕ} (s : S.Simplex n) (e : Fin (m + 1) ↪o Fin (n + 1))
    (he : ∀ i, vertex s (e i) ≠ v) : (link v).Simplex m :=
  (h.exists_eq m (faceEmb e s) fun i => by
    rw [vertex_faceEmb]
    exact he i).choose

/-- The simplex of the link given by a face is mapped to this face. -/
theorem linkMap_linkFace (h : IsStarOf v) {m n : ℕ} (s : S.Simplex n)
    (e : Fin (m + 1) ↪o Fin (n + 1)) (he : ∀ i, vertex s (e i) ≠ v) :
    (linkMap v).app (op ⦋m⦌ₛ) (h.linkFace s e he) = faceEmb e s :=
  (h.exists_eq m (faceEmb e s) fun i => by
    rw [vertex_faceEmb]
    exact he i).choose_spec

/-- A vertex `w` that spans an edge with `v` comes after the apex of the star exactly if it comes
after `v` in the edge. -/
theorem linkFace_mem_afterVertices_iff (h : IsStarOf v) {n : ℕ} (s : S.Simplex n)
    {i j : Fin (n + 1)} (hi : vertex s i = v) (e : Fin (0 + 1) ↪o Fin (n + 1)) (hj : e 0 = j)
    (he : ∀ i, vertex s (e i) ≠ v) : h.linkFace s e he ∈ afterVertices v ↔ i < j := by
  have hij : i ≠ j := by
    rintro rfl
    exact he 0 (hj ▸ hi)
  obtain ⟨g, a, b, hab, rfl, rfl⟩ := exists_edge hij
  obtain ⟨c, hc, ht⟩ := LinkSimplex.exists_of_vertex (k := 0) a (faceEmb g s)
    ((vertex_faceEmb g s a).trans hi)
  have hb : complFace c.pos 0 = b := by
    have h1 := complFace_ne c.pos 0 0
    rw [hc] at h1
    exact eq_of_ne_of_ne hab h1
  have hcl : h.linkFace s e he = c := by
    apply h.injective
    refine (h.linkMap_linkFace s e he).trans (.trans ?_ c.rest_eq.symm)
    rw [ht]
    refine .trans ?_ (faceEmb_trans _ g s)
    congr 1
    ext i : 1
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact hj.trans (congrArg g hb.symm)
  rw [hcl]
  refine Iff.trans ?_ (g.lt_iff_lt).symm
  rw [← hc, ← hb, LinkSimplex.pos_lt_complFace_pos_iff]
  change c.place 0 = Fin.last 1 ↔ _
  generalize c.place 0 = x
  revert x
  decide

/-- The simplex of the star that corresponds to a simplex. -/
def toStarSimplex (h : IsStarOf v) {n : ℕ} (s : S.Simplex n) :
    ConeSimplex (link v) (afterVertices v) n where
  apex i := vertex s i = v
  eq_of_apex := h.eq_of_vertex n s
  rest :=
    { val m e := h.linkFace s (e.trans (OrderEmbedding.subtype _)) fun i => (e i).2
      val_trans k m f e := by
        apply h.injective
        refine (h.linkMap_linkFace s _ _).trans (.trans ?_ (app_faceEmb _ f _).symm)
        exact (faceEmb_trans f (e.trans (OrderEmbedding.subtype _)) s).trans
          (congrArg (faceEmb f) (h.linkMap_linkFace s _ _).symm) }
  lt_iff i hi j := (h.linkFace_mem_afterVertices_iff s hi (constEmb j.1) rfl fun _ => j.2).symm

/-- The faces without the apex of the simplex of the star that corresponds to `s` are the faces of
`s` without the vertex `v`. -/
theorem linkMap_baseFace_toStarSimplex (h : IsStarOf v) {m n : ℕ} (s : S.Simplex n)
    (e : Fin (m + 1) ↪o Fin (n + 1)) (he : ∀ i, ¬ (h.toStarSimplex s).apex (e i)) :
    (linkMap v).app (op ⦋m⦌ₛ) ((h.toStarSimplex s).baseFace e he) = faceEmb e s :=
  h.linkMap_linkFace s e he

/-- The simplices of the star that correspond to the faces of `s`. -/
theorem toStarSimplex_faceEmb (h : IsStarOf v) {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1))
    (s : S.Simplex n) : h.toStarSimplex (faceEmb f s) = (h.toStarSimplex s).restrict f := by
  refine ConeSimplex.ext_baseFace (fun i => Eq.to_iff (congrArg (· = v) (vertex_faceEmb f s i)))
    fun k e hc hd => h.injective k ?_
  refine (h.linkMap_baseFace_toStarSimplex _ e hc).trans ?_
  exact (faceEmb_trans e f s).symm.trans
    (h.linkMap_baseFace_toStarSimplex s (e.trans f) hd).symm

/-- The map of a trisp to the star of a vertex, if the trisp has the form of a star. -/
def toStar (h : IsStarOf v) : S ⟶ star v where
  app n := ↾fun s : S.Simplex n.unop.len => h.toStarSimplex s
  naturality a b f := by
    ext s
    exact h.toStarSimplex_faceEmb (SemiSimplexCategory.homEquiv f.unop) s

/-- The apex of the simplex of the star that corresponds to `s` is the vertex `v` of `s`. -/
theorem toStarSimplex_apex (h : IsStarOf v) {n : ℕ} (s : S.Simplex n) (i : Fin (n + 1)) :
    (h.toStarSimplex s).apex i ↔ vertex s i = v := Iff.rfl

/-- The faces opposite to `v` correspond to the simplices of the base. -/
theorem toStarSimplex_linkMap (h : IsStarOf v) {n : ℕ} (c : (link v).Simplex n) :
    h.toStarSimplex ((linkMap v).app (op ⦋n⦌ₛ) c) = coneBaseSimplex (afterVertices v) c := by
  refine ConeSimplex.ext_baseFace (fun i =>
    iff_of_false (LinkSimplex.rest_vertex_ne h.eq_of_vertex c i) id)
    fun k e hc hd => h.injective k ?_
  exact (h.linkMap_baseFace_toStarSimplex _ e hc).trans (app_faceEmb _ e c).symm

/-- A simplex with the vertex `v` corresponds to the simplex spanned by the apex and the opposite
face. -/
theorem toStarSimplex_total (h : IsStarOf v) {n : ℕ} (c : LinkSimplex v n) :
    h.toStarSimplex (n := n + 1) c.total =
      coneInsert (L := link v) (isCut_afterVertices v) c := by
  obtain ⟨c', hc'⟩ := ConeSimplex.exists_eq_insert (isCut_afterVertices v)
    (h.toStarSimplex (n := n + 1) c.total) (p := c.pos 0) c.vertex_total_pos
  have hp : c.pos 0 = cutPosition (isCut_afterVertices v) c' := by
    have h1 : (h.toStarSimplex (n := n + 1) c.total).apex (c.pos 0) := c.vertex_total_pos
    rw [← hc'] at h1
    exact h1
  have hs : complFace c.pos = Fin.succAboveOrderEmb (cutPosition (isCut_afterVertices v) c') :=
    (eq_complFace fun i j => by
      rw [Subsingleton.elim (α := Fin 1) i 0, hp]
      exact Fin.succAbove_ne _ _).symm
  have h1 := ConeSimplex.restrict_succAbove_coneInsert (isCut_afterVertices v) c'
  rw [hc', ← hs, ← h.toStarSimplex_faceEmb] at h1
  have h2 : coneBaseSimplex (afterVertices v) c = coneBaseSimplex (afterVertices v) c' :=
    (h.toStarSimplex_linkMap c).symm.trans
      ((congrArg (h.toStarSimplex) c.rest_eq).trans h1)
  have h3 : c = c' :=
    (ConeSimplex.toBase_coneBaseSimplex (B := afterVertices v) (n := n) c).symm.trans
      ((ConeSimplex.toBase_congr h2 fun _ => id).trans
        (ConeSimplex.toBase_coneBaseSimplex (B := afterVertices v) c'))
  rw [← hc', h3]

/-- The vertex `v` corresponds to the apex. -/
theorem toStarSimplex_apexSimplex (h : IsStarOf v) :
    h.toStarSimplex v = coneApex (link v) (afterVertices v) :=
  ConeSimplex.eq_coneApex (p := 0) _ (by
    rw [toStarSimplex_apex, ← faceEmb_constEmb]
    refine (congrArg (fun e : Fin 1 ↪o Fin 1 => faceEmb e v) ?_).trans (faceEmb_refl v)
    ext i : 1
    exact Subsingleton.elim (α := Fin 1) _ _)

/-- The map of the simplices to the simplices of the star is bijective. -/
theorem bijective_toStarSimplex (h : IsStarOf v) (n : ℕ) :
    Function.Bijective (h.toStarSimplex (n := n)) := by
  constructor
  · intro s t hst
    have ha (i : Fin (n + 1)) : vertex s i = v ↔ vertex t i = v := by
      rw [← h.toStarSimplex_apex, hst, h.toStarSimplex_apex]
    have hf {m : ℕ} (e : Fin (m + 1) ↪o Fin (n + 1)) (he : ∀ i, vertex s (e i) ≠ v) :
        faceEmb e s = faceEmb e t := by
      rw [← h.linkMap_baseFace_toStarSimplex s e he,
        ← h.linkMap_baseFace_toStarSimplex t e fun i hi => he i ((ha _).mpr hi)]
      exact congrArg _ (ConeSimplex.baseFace_congr hst e _ _)
    by_cases hs : ∃ i, vertex s i = v
    · obtain ⟨i, hi⟩ := hs
      rcases n with - | n
      · have aux (s : S.Simplex 0) (i : Fin (0 + 1)) : vertex s i = s := by
          rw [← faceEmb_constEmb]
          refine (congrArg (fun e : Fin 1 ↪o Fin 1 => faceEmb e s) ?_).trans (faceEmb_refl s)
          ext i : 1
          exact Subsingleton.elim (α := Fin 1) _ _
        rw [← aux s i, ← aux t i, hi, (ha i).mp hi]
      · obtain ⟨c, hc, hc'⟩ := LinkSimplex.exists_of_vertex (k := n) i s hi
        obtain ⟨d, hd, hd'⟩ := LinkSimplex.exists_of_vertex (k := n) i t ((ha i).mp hi)
        have hp : c.pos = d.pos := by
          ext a : 1
          rw [Subsingleton.elim (α := Fin 1) a 0, hc, hd]
        have hcd : c = d := by
          apply h.injective n
          refine c.rest_eq.trans (.trans ?_ d.rest_eq.symm)
          rw [hc', hd', ← hp]
          refine hf (complFace c.pos) fun j hj => ?_
          exact complFace_ne c.pos 0 j (hc ▸ h.eq_of_vertex _ s _ _ hj hi)
        rw [← hc', ← hd', hcd]
    · have := hf (.refl _) (not_exists.mp hs)
      rwa [faceEmb_refl, faceEmb_refl] at this
  · intro c
    by_cases hc : ∃ i, c.apex i
    · obtain ⟨i, hi⟩ := hc
      rcases n with - | n
      · exact ⟨v, h.toStarSimplex_apexSimplex.trans (c.eq_coneApex hi).symm⟩
      · obtain ⟨s, rfl⟩ := c.exists_eq_insert (isCut_afterVertices v) hi
        exact ⟨LinkSimplex.total s, h.toStarSimplex_total s⟩
    · obtain ⟨s, rfl⟩ := c.exists_eq_base (not_exists.mp hc)
      exact ⟨_, h.toStarSimplex_linkMap s⟩

/-- **A trisp that has the form of a star is the star of `v`**, that is, the cone over the link of
`v`. -/
def isoStar (h : IsStarOf v) : S ≅ star v := isoOfBijective h.toStar h.bijective_toStarSimplex

/-- The vertex `v` corresponds to the apex of the star. -/
theorem isoStar_hom_vertex (h : IsStarOf v) : h.isoStar.hom.app (op ⦋0⦌ₛ) v = starApex v :=
  h.toStarSimplex_apexSimplex

/-- The isomorphism of `isoStar` on simplices. -/
theorem isoStar_hom_app (h : IsStarOf v) {n : ℕ} (s : S.Simplex n) :
    h.isoStar.hom.app (op ⦋n⦌ₛ) s = h.toStarSimplex s := rfl

/-- The inclusion of the link in the star corresponds to the map of the link to the trisp. -/
theorem linkMap_isoStar_hom (h : IsStarOf v) :
    linkMap v ≫ h.isoStar.hom = starBase v := by
  ext n c
  exact h.toStarSimplex_linkMap (n := n.unop.len) c

end IsStarOf

end TopComb.GluingData
