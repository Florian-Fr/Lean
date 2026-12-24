module

public import TopComb.AcyclicCat.NerveJoin
public import TopComb.Trisp.StarIso

/-!
# Links and stars of the objects in the nerve of an acyclic category

Let `C` be an acyclic category and `x` an object of `C`. The nerve `Δ(C)` is a trisp, and `x` is one
of its vertices. The link of `x` in `Δ(C)` is the nerve of `C_{< x} ⋆ C_{> x}`, hence the join of
the nerves of `C_{< x}` and `C_{> x}`, and the star of `x`, the cone over the link, is the nerve of
`C_{< x} ⋆ 1 ⋆ C_{> x}`.

## Main statements

* `TopComb.AcyclicCat.nerveLinkIso`, `linkSSetIso`, `linkJoinIso`: the link;
* `TopComb.AcyclicCat.nerveStarIso`, `starSSetIso`, `starJoinIso`: the star;
* `TopComb.AcyclicCat.starBase_nerveStarIso_hom`, `nerveStarIso_hom_starApex`: the isomorphisms are
  compatible with the inclusion of the link in the star, and the apex corresponds to the object of
  `1`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 10.3.
-/

@[expose] public noncomputable section

universe u v u' v'

open CategoryTheory Opposite SSet

open scoped Simplicial

namespace TopComb.AcyclicCat

open GluingData

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

section

variable [IsAcyclicCat C] [IsAcyclicCat D]

variable (C) in
/-- The gluing data of the trisp `Δ(C)`, the nerve of an acyclic category `C`. -/
abbrev nerveGluing : GluingData.{max u v} := gluingData (nerve C)

/-- The functor given by a simplex of `Δ(C)`. -/
def simplexFunctorOf {n : ℕ} (s : (nerveGluing C).Simplex n) : Fin (n + 1) ⥤ C := val s

/-- The objects of a simplex of `Δ(C)` are different. -/
theorem simplexFunctorOf_obj_injective {n : ℕ} (s : (nerveGluing C).Simplex n) :
    Function.Injective (simplexFunctorOf s).obj :=
  (mem_nonDegenerate_iff_injective (val s)).1 (val_mem_nonDegenerate s)

/-- A chain of objects of an acyclic category that are all different, as a simplex of `Δ(C)`. -/
def simplexOfFunctor {n : ℕ} (F : Fin (n + 1) ⥤ C) (hF : Function.Injective F.obj) :
    (nerveGluing C).Simplex n :=
  ofNonDegenerate (X := nerve C) F ((mem_nonDegenerate_iff_injective (C := C) (n := n) F).2 hF)

/-- The functor given by the simplex of a functor is this functor. -/
@[simp]
theorem simplexFunctorOf_simplexOfFunctor {n : ℕ} (F : Fin (n + 1) ⥤ C)
    (hF : Function.Injective F.obj) : simplexFunctorOf (simplexOfFunctor F hF) = F := rfl

/-- A simplex of `Δ(C)` is determined by its functor. -/
theorem simplexFunctorOf_injective {n : ℕ} :
    Function.Injective (simplexFunctorOf (C := C) (n := n)) := val_injective

/-- The faces of a simplex of `Δ(C)` are the restrictions of the functor. -/
theorem simplexFunctorOf_faceEmb {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1))
    (s : (nerveGluing C).Simplex n) :
    simplexFunctorOf (faceEmb f s) = f.monotone.functor ⋙ simplexFunctorOf s := by
  rw [faceEmb_eq_face]
  exact val_face _ s

/-- An object of `C`, as a vertex of `Δ(C)`. -/
def nerveVertex (c : C) : (nerveGluing C).Simplex 0 :=
  simplexOfFunctor ((Functor.const _).obj c) fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The vertices of a simplex of `Δ(C)` are the objects of the chain. -/
theorem vertex_eq_nerveVertex {n : ℕ} (s : (nerveGluing C).Simplex n) (i : Fin (n + 1)) :
    vertex s i = nerveVertex ((simplexFunctorOf s).obj i) := by
  apply val_injective
  refine (val_vertex s i).trans ?_
  refine CategoryTheory.Functor.ext (F := vertexAt (X := nerve C) (val s) i) (fun a => ?_)
    fun a b f => ?_
  · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) a 0
    rfl
  obtain rfl : a = b := Subsingleton.elim (α := Fin 1) a b
  exact Subsingleton.elim (α := (vertexAt (X := nerve C) (val s) i).obj a ⟶ _) _ _

/-- Different objects are different vertices. -/
theorem nerveVertex_injective : Function.Injective (nerveVertex (C := C)) := fun _ _ h =>
  congrArg (fun s : (nerveGluing C).Simplex 0 => (simplexFunctorOf s).obj 0) h

/-- A vertex of a simplex is `c` exactly if the object of the chain is `c`. -/
theorem vertex_eq_nerveVertex_iff {n : ℕ} (s : (nerveGluing C).Simplex n) (i : Fin (n + 1))
    (c : C) : vertex s i = nerveVertex c ↔ (simplexFunctorOf s).obj i = c := by
  rw [vertex_eq_nerveVertex]
  exact nerveVertex_injective.eq_iff

/-- The simplex of the barycentric subdivision given by a simplex of `Δ(C)`. -/
def toBd {n : ℕ} (s : (nerveGluing C).Simplex n) : Bd C := N.mk (val s) (val_mem_nonDegenerate s)

omit [IsAcyclicCat C] in
/-- A nondegenerate simplex is determined by the element of the set of all nondegenerate simplices.
-/
theorem N_mk_injective {X : SSet.{u}} {n : ℕ} {x y : X _⦋n⦌} (hx : x ∈ X.nonDegenerate n)
    (hy : y ∈ X.nonDegenerate n) (h : N.mk x hx = N.mk y hy) : x = y := by
  have h1 := congrArg N.toS h
  exact eq_of_heq (S.mk.inj h1).2

/-- Different simplices of `Δ(C)` give different simplices of the barycentric subdivision. -/
theorem toBd_injective {n : ℕ} : Function.Injective (toBd (C := C) (n := n)) := fun _ _ h =>
  val_injective (N_mk_injective _ _ h)

/-- Every element of the barycentric subdivision is given by a simplex of `Δ(C)`. -/
theorem exists_toBd_eq {n : ℕ} (t : Bd C) (h : t.dim = n) :
    ∃ s : (nerveGluing C).Simplex n, toBd s = t := by
  subst h
  exact ⟨ofNonDegenerate t.simplex t.nonDegenerate, rfl⟩

/-- The arrows of a face. -/
theorem arrows_toBd_faceEmb {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1))
    (s : (nerveGluing C).Simplex n) :
    arrows (toBd (faceEmb f s)) = {a | ∃ (i j : Fin (n + 1)) (h : i ≤ j),
      i ∈ Set.range f ∧ j ∈ Set.range f ∧
        a = Arrow.mk ((simplexFunctorOf s).map (homOfLE h))} := by
  have h : arrows (toBd (faceEmb f s)) = {a | ∃ (i j : Fin (m + 1)) (h : i ≤ j),
      a = Arrow.mk ((f.monotone.functor ⋙ simplexFunctorOf s).map (homOfLE h))} := by
    rw [← simplexFunctorOf_faceEmb]
    rfl
  rw [h]
  ext a
  constructor
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨f i, f j, f.monotone h, ⟨i, rfl⟩, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, _, h, ⟨i, rfl⟩, ⟨j, rfl⟩, rfl⟩
    exact ⟨i, j, f.le_iff_le.1 h, rfl⟩

/-- The vertices of a simplex of `Δ(C)`, seen in the barycentric subdivision. -/
theorem mem_vertices_toBd_iff {n : ℕ} (s : (nerveGluing C).Simplex n) (c : C) :
    c ∈ vertices (toBd s) ↔ ∃ i, vertex s i = nerveVertex c := by
  simp only [vertex_eq_nerveVertex_iff]
  rfl

/-- The map of the nerves of acyclic categories, as trisps, that is given by a functor which maps
different objects of a chain to different objects. -/
def nerveGluingMap (F : C ⥤ D)
    (hF : ∀ ⦃x y : C⦄ (f : x ⟶ y), F.obj x = F.obj y → MorphismProperty.identities C f)
    {n : ℕ} (s : (nerveGluing C).Simplex n) : (nerveGluing D).Simplex n :=
  ofNonDegenerate (X := nerve D) (simplexFunctorOf s ⋙ F) (bdMap F hF (toBd s)).nonDegenerate

/-- The map on the barycentric subdivisions. -/
theorem toBd_nerveGluingMap (F : C ⥤ D)
    (hF : ∀ ⦃x y : C⦄ (f : x ⟶ y), F.obj x = F.obj y → MorphismProperty.identities C f)
    {n : ℕ} (s : (nerveGluing C).Simplex n) :
    toBd (nerveGluingMap F hF s) = bdMap F hF (toBd s) := rfl

end

section Star

universe w

variable {C : Type u} [Category.{v} C] [IsAcyclicCat C] (x : C)

/-- The map of trisps `Δ(C_{< x} ⋆ 1 ⋆ C_{> x}) → Δ(C)`. -/
def starGluingHom : nerveGluing (StarCat x) ⟶ nerveGluing C where
  app n := ↾fun s : (nerveGluing (StarCat x)).Simplex n.unop.len =>
    nerveGluingMap (starFunctor x) starFunctor_reflects s
  naturality _ _ _ := rfl

/-- The map of trisps `Δ(C_{< x} ⋆ C_{> x}) → Δ(C_{< x} ⋆ 1 ⋆ C_{> x})`. -/
def linkInclusionGluingHom : nerveGluing (LinkCat x) ⟶ nerveGluing (StarCat x) where
  app n := ↾fun s : (nerveGluing (LinkCat x)).Simplex n.unop.len =>
    nerveGluingMap (linkInclusion x) linkInclusion_reflects s
  naturality _ _ _ := rfl

/-- The object `pt` is mapped to `x`. -/
theorem starGluingHom_nerveVertex :
    (starGluingHom x).app (op ⦋0⦌ₛ) (nerveVertex (StarCat.pt x)) = nerveVertex x := rfl

/-- A simplex with the vertex `pt`, seen in the barycentric subdivision. -/
theorem pt_mem_vertices_toBd {n : ℕ} {s : (nerveGluing (StarCat x)).Simplex n} {i : Fin (n + 1)}
    (h : vertex s i = nerveVertex (StarCat.pt x)) : StarCat.pt x ∈ vertices (toBd s) :=
  (mem_vertices_toBd_iff s _).2 ⟨i, h⟩

/-- The simplices of `Δ(C)` with the vertex `x` come from unique simplices of the star. -/
theorem existsUnique_starGluingHom {n : ℕ} (f : Fin (0 + 1) ↪o Fin (n + 1))
    (τ : (nerveGluing C).Simplex n) (h : faceEmb f τ = nerveVertex x) :
    ∃! s : (nerveGluing (StarCat x)).Simplex n, (starGluingHom x).app (op ⦋n⦌ₛ) s = τ ∧
      faceEmb f s = nerveVertex (StarCat.pt x) := by
  rw [faceEmb_eq_vertex] at h
  obtain ⟨s', hs'⟩ := exists_starMap_eq ((mem_vertices_toBd_iff τ x).2 ⟨_, h⟩)
  obtain ⟨s, rfl⟩ := exists_toBd_eq (n := n) s' (congrArg (fun t : Bd C => t.dim) hs')
  have hs : (starGluingHom x).app (op ⦋n⦌ₛ) s = τ := toBd_injective hs'
  have key (r : (nerveGluing (StarCat x)).Simplex n) (hr : (starGluingHom x).app (op ⦋n⦌ₛ) r = τ) :
      vertex r (f 0) = nerveVertex (StarCat.pt x) := by
    rw [vertex_eq_nerveVertex_iff, ← starFunctor_obj_eq_iff]
    rw [← hr, vertex_eq_nerveVertex_iff] at h
    exact h
  refine ⟨s, ⟨hs, (faceEmb_eq_vertex f s).trans (key s hs)⟩, fun r hr => toBd_injective ?_⟩
  have hr' := pt_mem_vertices_toBd x (key r hr.1)
  have hs₀ := pt_mem_vertices_toBd x (key s hs)
  have h1 : starMap x (toBd r) = starMap x (toBd s) := congrArg toBd (hr.1.trans hs.symm)
  exact le_antisymm ((starMap_le_iff hr' hs₀).1 h1.le) ((starMap_le_iff hs₀ hr').1 h1.ge)

/-- An object occurs at most once in a simplex of `Δ(C)`. -/
theorem vertex_unique {n : ℕ} (s : (nerveGluing C).Simplex n) (i j : Fin (n + 1))
    (hi : vertex s i = nerveVertex x) (hj : vertex s j = nerveVertex x) : i = j :=
  simplexFunctorOf_obj_injective s
    (((vertex_eq_nerveVertex_iff _ _ _).1 hi).trans ((vertex_eq_nerveVertex_iff _ _ _).1 hj).symm)

/-- The simplices of the star without the vertex `pt` are the simplices of
`Δ(C_{< x} ⋆ C_{> x})`. -/
theorem exists_linkInclusionGluingHom_eq {n : ℕ} (s : (nerveGluing (StarCat x)).Simplex n)
    (hs : ∀ i, vertex s i ≠ nerveVertex (StarCat.pt x)) :
    ∃ t : (nerveGluing (LinkCat x)).Simplex n, (linkInclusionGluingHom x).app (op ⦋n⦌ₛ) t = s := by
  obtain ⟨H, hH⟩ := exists_comp_eq_of_fullyFaithful (linkInclusionFullyFaithful x)
    (simplexFunctorOf s) fun k => exists_linkInclusion_obj_eq fun h =>
      hs k ((vertex_eq_nerveVertex_iff _ _ _).2 h)
  have hinj : Function.Injective H.obj := fun i j hij => by
    apply simplexFunctorOf_obj_injective s
    rw [← hH]
    exact congrArg (linkInclusion x).obj hij
  exact ⟨simplexOfFunctor H hinj, simplexFunctorOf_injective hH⟩

/-- The opposite face of `pt` consists of the arrows that neither start nor end at `pt`. -/
theorem arrows_toBd_rest {n : ℕ} (c : LinkSimplex (nerveVertex (StarCat.pt x)) n) :
    arrows (toBd c.rest) = {a | a ∈ arrows (toBd c.total) ∧ a.left ≠ StarCat.pt x ∧
      a.right ≠ StarCat.pt x} := by
  have hpos (i : Fin (n + 0 + 1 + 1)) : i ∈ Set.range (complFace c.pos) ↔
      (simplexFunctorOf (n := n + 0 + 1) c.total).obj i ≠ StarCat.pt x := by
    rw [range_complFace, ← not_iff_not, not_not, Set.notMem_compl_iff,
      ← vertex_eq_nerveVertex_iff (n := n + 0 + 1)]
    constructor
    · rintro ⟨j, rfl⟩
      rw [Subsingleton.elim (α := Fin 1) j 0]
      exact c.vertex_total_pos
    · exact fun h => ⟨0, vertex_unique _ (n := n + 0 + 1) _ _ _ c.vertex_total_pos h⟩
  rw [c.rest_eq, arrows_toBd_faceEmb (n := n + 0 + 1)]
  ext a
  constructor
  · rintro ⟨i, j, h, hi, hj, rfl⟩
    exact ⟨⟨i, j, h, rfl⟩, (hpos i).1 hi, (hpos j).1 hj⟩
  · rintro ⟨⟨i, j, h, rfl⟩, hi, hj⟩
    exact ⟨i, j, h, (hpos i).2 hi, (hpos j).2 hj, rfl⟩

/-- The nerve of `C_{< x} ⋆ 1 ⋆ C_{> x}` has the form of a star of the vertex `pt`. -/
theorem isStarOf_pt : IsStarOf (nerveVertex (StarCat.pt x)) where
  eq_of_vertex _ s := vertex_unique _ s
  injective n c d h := by
    change LinkSimplex (nerveVertex (StarCat.pt x)) n at c d
    change c.rest = d.rest at h
    obtain ⟨t, ht⟩ := exists_linkInclusionGluingHom_eq x c.rest
      (c.rest_vertex_ne fun _ s => vertex_unique _ s)
    have hc : IsPuncture (toBd c.total) (toBd t) :=
      (congrArg (fun s => arrows (toBd s)) ht).trans (arrows_toBd_rest x c)
    have hd : IsPuncture (toBd d.total) (toBd t) :=
      (congrArg (fun s => arrows (toBd s)) (ht.trans h)).trans (arrows_toBd_rest x d)
    have hcd : c.total = d.total := toBd_injective ((existsUnique_isPuncture (toBd t)).unique
      ⟨pt_mem_vertices_toBd (n := n + 0 + 1) x c.vertex_total_pos, hc⟩
      ⟨pt_mem_vertices_toBd (n := n + 0 + 1) x d.vertex_total_pos, hd⟩)
    refine LinkSimplex.ext_total ?_ hcd
    ext i : 1
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact vertex_unique _ (n := n + 0 + 1) _ _ _ c.vertex_total_pos (hcd ▸ d.vertex_total_pos)
  exists_eq n s hs := by
    obtain ⟨t, ht⟩ := exists_linkInclusionGluingHom_eq x s hs
    obtain ⟨σ, hσ⟩ := exists_toBd_eq (n := n + 0 + 1) (addPt (toBd t)) (dim_addPt (toBd t))
    obtain ⟨i, hi⟩ := (mem_vertices_toBd_iff σ _).1 (hσ ▸ pt_mem_addPt (toBd t))
    obtain ⟨c, -, hc⟩ := LinkSimplex.exists_of_vertex i σ hi
    refine ⟨c, toBd_injective (arrows_injective ((arrows_toBd_rest x c).trans ?_))⟩
    rw [hc, hσ, ← ht]
    exact (isPuncture_addPt (toBd t)).symm

/-- The map `Δ(C_{< x} ⋆ C_{> x}) → Δ(C_{< x} ⋆ 1 ⋆ C_{> x})` is injective. -/
theorem linkInclusionGluingHom_injective (n : ℕ) :
    Function.Injective ((linkInclusionGluingHom x).app (op ⦋n⦌ₛ)) := fun _ _ h =>
  toBd_injective (le_antisymm (linkIncl_le_iff.1 (congrArg toBd h).le)
    (linkIncl_le_iff.1 (congrArg toBd h).ge))

/-- The faces opposite to `pt` are the simplices of `Δ(C_{< x} ⋆ C_{> x})`. -/
theorem range_linkMap_pt (n : ℕ) :
    Set.range ((GluingData.linkMap (nerveVertex (StarCat.pt x))).app (op ⦋n⦌ₛ)) =
      Set.range ((linkInclusionGluingHom x).app (op ⦋n⦌ₛ)) := by
  ext s
  constructor
  · rintro ⟨c, rfl⟩
    exact exists_linkInclusionGluingHom_eq x _
      (LinkSimplex.rest_vertex_ne (fun _ s => vertex_unique _ s) c)
  · rintro ⟨t, rfl⟩
    refine (isStarOf_pt x).exists_eq n _ fun i h => ?_
    exact linkInclusion_obj_ne_pt _ ((vertex_eq_nerveVertex_iff _ _ _).1 h)

/-- The link of `x` in `Δ(C)` is the link of `pt` in `Δ(C_{< x} ⋆ 1 ⋆ C_{> x})`. -/
def linkPtIso : link (nerveVertex (StarCat.pt x)) ≅ link (nerveVertex x) :=
  linkIso (starGluingHom x) (nerveVertex (StarCat.pt x)) fun _ f τ h =>
    existsUnique_starGluingHom x f τ h

/-- The link of `pt` in `Δ(C_{< x} ⋆ 1 ⋆ C_{> x})` is `Δ(C_{< x} ⋆ C_{> x})`. -/
def linkPtIsoNerve : link (nerveVertex (StarCat.pt x)) ≅ nerveGluing (LinkCat x) :=
  isoOfRangeEq (linkInclusionGluingHom x) (linkInclusionGluingHom_injective x)
    (GluingData.linkMap (nerveVertex (StarCat.pt x)))
    (isStarOf_pt x).injective (range_linkMap_pt x)

/-- **The link of an object** (10.2). -/
def nerveLinkIso : link (nerveVertex x) ≅ nerveGluing (LinkCat x) :=
  (linkPtIso x).symm ≪≫ linkPtIsoNerve x

/-- The isomorphism of `nerveLinkIso` is compatible with the maps to `Δ(C)`: the face of a simplex
opposite to `x` is the image of the corresponding simplex of `Δ(C_{< x} ⋆ C_{> x})`. -/
theorem nerveLinkIso_hom_comp :
    (nerveLinkIso x).hom ≫ linkInclusionGluingHom x ≫ starGluingHom x =
      GluingData.linkMap (nerveVertex x) := by
  rw [nerveLinkIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_comp_eq]
  ext n c
  exact congrArg ((starGluingHom x).app n) (app_isoOfRangeEq_hom (linkInclusionGluingHom x)
    (linkInclusionGluingHom_injective x) (GluingData.linkMap (nerveVertex (StarCat.pt x)))
    (isStarOf_pt x).injective (range_linkMap_pt x) (n := n.unop.len) c)

/-- The star of `pt` in `Δ(C_{< x} ⋆ 1 ⋆ C_{> x})` is the star of `x` in `Δ(C)`. -/
def starPtIso : GluingData.star (nerveVertex (StarCat.pt x)) ≅ GluingData.star (nerveVertex x) :=
  coneIso (linkPtIso x) (linkHom_mem_afterVertices (starGluingHom x) _)

/-- The isomorphism of the stars extends the isomorphism of the links. -/
theorem starBase_starPtIso_hom : starBase (nerveVertex (StarCat.pt x)) ≫ (starPtIso x).hom =
    (linkPtIso x).hom ≫ starBase (nerveVertex x) :=
  coneBase_coneHom (linkPtIso x).hom
    (linkHom_mem_afterVertices (starGluingHom x) (nerveVertex (StarCat.pt x)))

/-- The isomorphism of the stars sends the apex to the apex. -/
theorem starPtIso_hom_starApex : (starPtIso x).hom.app (op ⦋0⦌ₛ)
    (starApex (nerveVertex (StarCat.pt x))) = starApex (nerveVertex x) :=
  coneHom_coneApex (linkPtIso x).hom
    (linkHom_mem_afterVertices (starGluingHom x) (nerveVertex (StarCat.pt x)))

/-- **The star of an object** (10.3). -/
def nerveStarIso : GluingData.star (nerveVertex x) ≅ nerveGluing (StarCat x) :=
  (starPtIso x).symm ≪≫ (isStarOf_pt x).isoStar.symm

/-- The isomorphism of `nerveStarIso` sends the apex to `pt`. -/
theorem nerveStarIso_hom_starApex : (nerveStarIso x).hom.app (op ⦋0⦌ₛ) (starApex (nerveVertex x)) =
    nerveVertex (StarCat.pt x) := by
  have h : (nerveStarIso x).inv.app (op ⦋0⦌ₛ) (nerveVertex (StarCat.pt x)) =
      starApex (nerveVertex x) :=
    (congrArg ((starPtIso x).hom.app (op ⦋0⦌ₛ)) (isStarOf_pt x).isoStar_hom_vertex).trans
      (starPtIso_hom_starApex x)
  rw [← h]
  exact (nerveStarIso x).inv_hom_id_app_apply _ _

/-- The inclusion of the link in the star corresponds to the inclusion of
`Δ(C_{< x} ⋆ C_{> x})` in `Δ(C_{< x} ⋆ 1 ⋆ C_{> x})`. -/
theorem starBase_nerveStarIso_hom : starBase (nerveVertex x) ≫ (nerveStarIso x).hom =
    (nerveLinkIso x).hom ≫ linkInclusionGluingHom x := by
  have h1 : (linkPtIsoNerve x).hom ≫ linkInclusionGluingHom x =
      GluingData.linkMap (nerveVertex (StarCat.pt x)) := by
    ext n c
    exact app_isoOfRangeEq_hom (linkInclusionGluingHom x)
      (linkInclusionGluingHom_injective x) (GluingData.linkMap (nerveVertex (StarCat.pt x)))
      (isStarOf_pt x).injective (range_linkMap_pt x) (n := n.unop.len) c
  simp only [nerveStarIso, nerveLinkIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, h1]
  rw [Iso.eq_inv_comp, ← Category.assoc, ← starBase_starPtIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.comp_inv_eq, (isStarOf_pt x).linkMap_isoStar_hom]

/-- **The simplicial set of the link of an object** is the nerve of `C_{< x} ⋆ C_{> x}`. -/
def linkSSetIso : (link (nerveVertex x)).toSSet ≅ nerve (LinkCat x) :=
  toSSetFunctor.mapIso (nerveLinkIso x) ≪≫ gluingDataIso _

/-- **The simplicial set of the star of an object** is the nerve of `C_{< x} ⋆ 1 ⋆ C_{> x}`. -/
def starSSetIso : (GluingData.star (nerveVertex x)).toSSet ≅ nerve (StarCat x) :=
  toSSetFunctor.mapIso (nerveStarIso x) ≪≫ gluingDataIso _

/-- **The link of an object is a join** (10.2): the simplicial set of the link of `x` is the join of
the nerves of `C_{< x}` and of `C_{> x}`. -/
def linkJoinIso : (link (nerveVertex x)).toSSet ≅ join (nerve (Below x)) (nerve (Above x)) :=
  linkSSetIso x ≪≫ nerveJoinIso (Below x) (Above x)

/-- **The star of an object is a join** (10.3): the simplicial set of the star of `x` is the join of
the nerve of `C_{< x}`, a point and the nerve of `C_{> x}`. -/
def starJoinIso {C : Type u} [SmallCategory C] [IsAcyclicCat C] (x : C) :
    (GluingData.star (nerveVertex x)).toSSet ≅
      join (nerve (Below x)) (join Δ[0] (nerve (Above x))) :=
  starSSetIso x ≪≫ nerveStarCatIso x

end Star

end TopComb.AcyclicCat
