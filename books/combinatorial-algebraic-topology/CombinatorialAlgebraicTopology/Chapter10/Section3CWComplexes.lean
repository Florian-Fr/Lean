module

public import TopComb.AcyclicCat.NerveJoin
public import TopComb.CW.FacePosetExamples
public import TopComb.Trisp.CWComplex
public import TopComb.Trisp.OfComplex

/-!
# Chapter 10, Section 3: Nerves as CW complexes, joins, and the barycentric subdivision

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.3, pp. 157–161: displays (10.1)–(10.7),
Definition 10.11 and Example 10.12. The other items of the section are in `Section3.lean`.

The regular trisp `Δ(C)` of an acyclic category `C` is the nerve of `C`, a simplicial set, and
`|nerve C|` is its realization. A regular CW complex is a Hausdorff space `X` with an instance
`CWComplex (univ : Set X)` such that every characteristic map is injective on the closed ball
(`TopComb.CW.IsRegularCW`). Its face poset `F(X)` is `TopComb.CW.FacePoset X`. The order complex
`Δ(P)` of a poset `P` is `orderComplex P`, with the geometric realization
`(orderComplex P).Realization`.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial SSet TopComb TopComb.AcyclicCat Set Metric Topology
open scoped CategoryTheory.Join
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)
open AbstractSimplicialComplex

universe v u

namespace CombinatorialAlgebraicTopology

section Joins

/-- **Display (10.1)** (p. 157). For categories `C` and `D` the nerve of the stack `C ⋆ D` is the
join of the nerves of `C` and `D`. The isomorphism is compatible with the inclusions of the two
factors. -/
theorem display_10_1 (C D : Type u) [Category.{v} C] [Category.{v} D] :
    ∃ e : nerve (C ⋆ D) ≅ join (nerve C) (nerve D),
      nerveMap (Join.inclLeft C D) ≫ e.hom = join.inl (nerve C) (nerve D) ∧
        nerveMap (Join.inclRight C D) ≫ e.hom = join.inr (nerve C) (nerve D) :=
  ⟨nerveJoinIso C D, nerveMap_inclLeft_nerveJoinIso, nerveMap_inclRight_nerveJoinIso⟩

open scoped Classical in
/-- The example after **display (10.1)** (p. 158). Let `O` be the poset with the elements `a i p`
for `n + 1` indices `i` and two values of `p`, where `a i p > a j q` if and only if `i < j`. The
order complex of `O` is homeomorphic to the sphere of dimension `n`. -/
theorem display_10_1_sphere {n : ℕ} {O : Type*} [PartialOrder O] (a : Fin (n + 1) × Bool ≃ O)
    (ha : ∀ p q, a q < a p ↔ p.1 < q.1) :
    Nonempty ((orderComplex O).Realization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨CW.orderComplexTwoPointLevelsHomeomorphSphere
    ((Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans a) fun p q => by
      rw [le_iff_lt_or_eq, Equiv.apply_eq_iff_eq]
      exact or_congr ((ha _ _).trans Fin.rev_lt_rev) Iff.rfl⟩

/-- **Display (10.2)** (p. 158), second equation. The nerve of the stack `C_{< x} ⋆ C_{> x}` is the
join of the nerves of `C_{< x}` and `C_{> x}`. For the first equation see
`display_10_2_simplices`. -/
theorem display_10_2 {C : Type u} [Category.{v} C] (x : C) :
    ∃ e : nerve (Below x ⋆ Above x) ≅ join (nerve (Below x)) (nerve (Above x)),
      nerveMap (Join.inclLeft (Below x) (Above x)) ≫ e.hom = join.inl _ _ ∧
        nerveMap (Join.inclRight (Below x) (Above x)) ≫ e.hom = join.inr _ _ :=
  display_10_1 (Below x) (Above x)

/-- **Display (10.3)** (p. 158), last equation. The nerve of the stack `C_{< x} ⋆ 1 ⋆ C_{> x}` is
the join of the nerve of `C_{< x}`, a point and the nerve of `C_{> x}`. For the simplices of the
star see `display_10_3_simplices`. -/
theorem display_10_3 {C : Type u} [SmallCategory C] (x : C) :
    Nonempty (nerve (Below x ⋆ (Discrete PUnit.{u + 1} ⋆ Above x)) ≅
      join (nerve (Below x)) (join Δ[0] (nerve (Above x)))) :=
  ⟨nerveStarCatIso x⟩

end Joins

section FacePosets

variable {X Y Z : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [CWComplex (univ : Set Y)] [TopologicalSpace Z] [CWComplex (univ : Set Z)]

/-- **Definition 10.11** (p. 160). The elements of the face poset are the closures of the cells, and
the order is inclusion. -/
theorem definition_10_11 :
    (∀ S : Set X, (∃ F : CW.FacePoset X, F.1 = S) ↔
      ∃ (n : ℕ) (i : RelCWComplex.cell (univ : Set X) n), RelCWComplex.closedCell n i = S) ∧
      ∀ F G : CW.FacePoset X, F ≤ G ↔ F.1 ⊆ G.1 :=
  ⟨fun _ => ⟨fun ⟨F, h⟩ => h ▸ F.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩, fun _ _ => Iff.rfl⟩

/-- **Definition 10.11** (p. 160). Different cells have different closures, so the elements of the
face poset correspond to the cells. -/
theorem definition_10_11_cells [T2Space X] :
    ∃ e : (Σ n, RelCWComplex.cell (univ : Set X) n) ≃ CW.FacePoset X,
      ∀ p, (e p).1 = RelCWComplex.closedCell p.1 p.2 :=
  ⟨CW.FacePoset.cellEquiv X, fun _ => rfl⟩

/-- The text after **Definition 10.11** (p. 160), functoriality. A map that sends every closed cell
onto a closed cell induces an order-preserving map of the face posets, `F ↦ f(F)`. -/
theorem definition_10_11_map (f : X → Y) (hf : ∀ S ∈ CW.closedCells X, f '' S ∈ CW.closedCells Y) :
    ∃ g : CW.FacePoset X →o CW.FacePoset Y, ∀ F, (g F).1 = f '' F.1 :=
  ⟨CW.FacePoset.map f hf, fun _ => rfl⟩

/-- The text after **Definition 10.11** (p. 160), functoriality. The induced maps of the face posets
are compatible with identities and compositions. -/
theorem definition_10_11_functor (f : X → Y) (g : Y → Z)
    (hf : ∀ S ∈ CW.closedCells X, f '' S ∈ CW.closedCells Y)
    (hg : ∀ S ∈ CW.closedCells Y, g '' S ∈ CW.closedCells Z) :
    ∃ (hid : ∀ S ∈ CW.closedCells X, id '' S ∈ CW.closedCells X)
      (hgf : ∀ S ∈ CW.closedCells X, (g ∘ f) '' S ∈ CW.closedCells Z),
      CW.FacePoset.map id hid = OrderHom.id ∧
        CW.FacePoset.map (g ∘ f) hgf = (CW.FacePoset.map g hg).comp (CW.FacePoset.map f hf) := by
  have hid : ∀ S ∈ CW.closedCells X, id '' S ∈ CW.closedCells X := fun S hS => by
    rwa [image_id]
  have hgf : ∀ S ∈ CW.closedCells X, (g ∘ f) '' S ∈ CW.closedCells Z := fun S hS => by
    rw [image_comp]
    exact hg _ (hf _ hS)
  exact ⟨hid, hgf, CW.FacePoset.map_id hid, CW.FacePoset.map_comp f g hf hg hgf⟩

variable [T2Space X] [CW.IsRegularCW (univ : Set X)]

omit [CW.IsRegularCW (univ : Set X)] in
/-- **Display (10.4)** (p. 160). For a regular CW complex choose the centre `b F` of every closed
cell `F`. The point `b F` is in the open cell of `F`, different closed cells have different centres,
and the simplices of `Δ(F(X))`, which index the simplices `{b F₁, …, b Fₜ}` of the barycentric
subdivision, are the finite nonempty sets of closed cells that include each other,
`F₁ ⊂ ⋯ ⊂ Fₜ`. -/
theorem display_10_4 : ∃ b : CW.FacePoset X → X, Function.Injective b ∧
    (∀ F, b F ∈ RelCWComplex.openCell F.dim F.cell) ∧
      ∀ s : Finset (CW.FacePoset X), s ∈ orderComplex (CW.FacePoset X) ↔
        s.Nonempty ∧ ∀ F ∈ s, ∀ G ∈ s, F ≠ G → F.1 ⊂ G.1 ∨ G.1 ⊂ F.1 := by
  have hb (F : CW.FacePoset X) : RelCWComplex.map F.dim F.cell 0 ∈
      RelCWComplex.openCell F.dim F.cell := RelCWComplex.map_zero_mem_openCell _ _
  refine ⟨fun F => RelCWComplex.map F.dim F.cell 0, fun F G h => ?_, hb, fun s => ?_⟩
  · rw [← CW.FacePoset.carrier_eq_of_mem (hb F), ← CW.FacePoset.carrier_eq_of_mem (hb G)]
    exact congrArg _ h
  · refine mem_orderComplex_iff.trans (and_congr_right fun _ => ⟨fun h F hF G hG hne => ?_,
      fun h F hF G hG hne => ?_⟩)
    · exact (h hF hG hne).imp (fun hle => (lt_of_le_of_ne hle hne : F < G))
        fun hle => (lt_of_le_of_ne hle hne.symm : G < F)
    · exact (h F hF G hG hne).imp (fun hlt => hlt.subset) fun hlt => hlt.subset

/-- **Display (10.5)** (p. 161). A regular CW complex is homeomorphic to the realization of the
order complex of its face poset. The homeomorphism sends the vertex `F` to the centre of the cell
`F`, and the simplices whose vertices are closed cells contained in `F` onto the closed cell `F`.
The complex need not be finite. -/
theorem display_10_5 : ∃ h : (orderComplex (CW.FacePoset X)).Realization ≃ₜ X,
    (∀ F, h (vertex _ F) = RelCWComplex.map F.dim F.cell 0) ∧
      ∀ x (F : CW.FacePoset X), h x ∈ F.1 ↔ ∀ G, x.1 G ≠ 0 → G ≤ F :=
  ⟨CW.FacePoset.realizationHomeomorph X, CW.FacePoset.realizationHomeomorph_vertex,
    CW.FacePoset.realizationHomeomorph_mem_iff⟩

omit [CWComplex (univ : Set X)] [T2Space X] [CW.IsRegularCW (univ : Set X)] in
/-- The corollary after **display (10.5)** (p. 161). Every regular CW complex is homeomorphic to the
order complex of a poset; the poset is finite if the complex is finite. -/
theorem display_10_5_poset {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [CW.IsRegularCW (univ : Set X)] :
    ∃ (P : Type u) (_ : PartialOrder P), Nonempty ((orderComplex P).Realization ≃ₜ X) ∧
      (RelCWComplex.Finite (univ : Set X) → Finite P) :=
  ⟨CW.FacePoset X, inferInstance, ⟨CW.FacePoset.realizationHomeomorph X⟩,
    CW.FacePoset.finite_iff.1⟩

end FacePosets

section Nerves

variable {C : Type u} [Category.{v} C]

/-- The realization of the nerve of an acyclic category is a regular CW complex: it is a Hausdorff
space, its cells of dimension `n` are the nondegenerate `n`-simplices, the closure of a cell is the
image of the simplex, and the characteristic maps are injective on the closed balls. This is used
in **display (10.6)** (p. 161). -/
theorem display_10_6_regular [IsAcyclicCat C] : T2Space |nerve C| ∧
    CW.IsRegularCW (univ : Set |nerve C|) ∧
      ∃ e : ∀ n, (nerve C).nonDegenerate n ≃ RelCWComplex.cell (univ : Set |nerve C|) n,
        ∀ n s, RelCWComplex.closedCell n (e n s) = range (SSet.toTopObjMk s.1) :=
  ⟨inferInstance, inferInstance, fun _ => Equiv.refl _, fun _ s => closedCell_realization s⟩

/-- **Definition 10.11** and **display (10.6)** (pp. 160–161), for functors. The map of the
realizations of the nerves induced by a functor sends closed cells onto closed cells, so it induces
an order-preserving map of the face posets. -/
theorem display_10_6_functor {D : Type u} [Category.{v} D] (F : C ⥤ D) :
    ∀ S ∈ CW.closedCells |nerve C|,
      SSet.toTop.map (nerveMap F) '' S ∈ CW.closedCells |nerve D| :=
  image_closedCells_realization (nerveMap F)

/-- **Display (10.6)** (p. 161). The barycentric subdivision of an acyclic category is the face
poset of the realization of its nerve: a nondegenerate simplex corresponds to the closed cell that
is its image. -/
theorem display_10_6 [IsAcyclicCat C] : ∃ e : Bd C ≃o CW.FacePoset |nerve C|,
    ∀ s, (e s).1 = range (SSet.toTopObjMk s.simplex) :=
  ⟨simplicesOrderIsoFacePoset (nerve C), fun _ => rfl⟩

open scoped Classical in
/-- **Display (10.7)** (p. 161). The isomorphism of display (10.6) identifies the simplices of the
order complex of `Bd C` with those of the order complex of the face poset of the nerve of `C`,
which is the barycentric subdivision of the nerve by display (10.4). -/
theorem display_10_7 [IsAcyclicCat C] : ∃ e : Bd C ≃o CW.FacePoset |nerve C|,
    (∀ s, (e s).1 = range (SSet.toTopObjMk s.simplex)) ∧
      ∀ t : Finset (Bd C), t ∈ orderComplex (Bd C) ↔
        t.image e ∈ orderComplex (CW.FacePoset |nerve C|) := by
  refine ⟨simplicesOrderIsoFacePoset (nerve C), fun _ => rfl, fun t => ?_⟩
  rw [mem_orderComplex_iff, mem_orderComplex_iff, Finset.image_nonempty, Finset.coe_image]
  exact and_congr_right fun _ =>
    (IsChain.image_embedding_iff
      (φ := (simplicesOrderIsoFacePoset (nerve C)).toOrderEmbedding)).symm

/-- **Display (10.7)** with display (10.5) (p. 161). The realizations of the nerve of `Bd C`, of the
order complex of `Bd C` and of the nerve of `C` are homeomorphic. -/
theorem display_10_7_realization [IsAcyclicCat C] :
    Nonempty (|nerve (Bd C)| ≃ₜ (orderComplex (Bd C)).Realization) ∧
      Nonempty ((orderComplex (Bd C)).Realization ≃ₜ |nerve C|) := by
  classical
  exact ⟨⟨posetNerveRealizationHomeomorph (Bd C)⟩,
    ⟨(Nerve.orderComplexHomeomorphOfOrderIso (simplicesOrderIsoFacePoset (nerve C))).trans
      (CW.FacePoset.realizationHomeomorph _)⟩⟩

end Nerves

section Boolean

variable (P : Type u) [LinearOrder P] [Fintype P]

/-- **Example 10.12** (p. 161). For a finite totally ordered set `P` the barycentric subdivision
`Bd P` is the Boolean algebra of the subsets of `P` without the empty set. -/
theorem example_10_12 : ∃ e : Bd P ≃o {s : Finset P // s.Nonempty},
    ∀ x, ((e x).1 : Set P) = range x.simplex.obj := by
  classical
  let f : {s : Set P // s.Nonempty ∧ s.Finite ∧ IsChain (· ≤ ·) s} ≃o
      {s : Finset P // s.Nonempty} :=
    { toFun s := ⟨s.1.toFinset, Set.toFinset_nonempty.mpr s.2.1⟩
      invFun s := ⟨s.1, s.2, s.1.finite_toSet, fun a _ b _ _ => le_total a b⟩
      left_inv s := Subtype.ext (Set.coe_toFinset s.1)
      right_inv s := Subtype.ext (by simp)
      map_rel_iff' := Set.toFinset_subset_toFinset }
  exact ⟨(nerveNOrderIsoChains P).trans f, fun x => Set.coe_toFinset _⟩

open scoped Classical in
/-- **Example 10.12** (p. 161), the simplex. For a finite nonempty totally ordered set `P` the order
complex of the poset of the nonempty subsets of `P` is homeomorphic to the nerve of `P`, which is
the simplex with the vertex set `P`. -/
theorem example_10_12_simplex [Nonempty P] :
    Nonempty ((orderComplex {s : Finset P // s.Nonempty}).Realization ≃ₜ |nerve P|) ∧
      Nonempty (|nerve P| ≃ₜ Convexity.StdSimplex ℝ P) := by
  obtain ⟨e, -⟩ := example_10_12 P
  obtain ⟨h⟩ := (display_10_7_realization (C := P)).2
  have htop : orderComplex P = ⊤ := by
    refine SetLike.ext fun s => ?_
    rw [mem_orderComplex_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff]
    exact and_iff_left fun a _ b _ _ => le_total a b
  refine ⟨⟨(Nerve.orderComplexHomeomorphOfOrderIso e.symm).trans h⟩, ⟨?_⟩⟩
  refine (posetNerveRealizationHomeomorph P).trans ?_
  rw [htop]
  exact realizationTopHomeomorphStdSimplex

/-- **Example 10.12** (p. 161), the boundary of the simplex. The poset of the proper nonempty
subsets of a set with `n + 2` elements is the face poset of the boundary of the simplex with `n + 2`
vertices. The cells of the boundary are its simplices, and the closure of the cell of a subset `s`
consists of the points whose barycentric coordinates outside `s` vanish. -/
theorem example_10_12_boundary (n : ℕ) :
    ∃ _ : CWComplex (univ : Set (standardSuccSimplexBoundary n).Realization),
      CW.IsRegularCW (univ : Set (standardSuccSimplexBoundary n).Realization) ∧
        ∃ e : {s : Finset (Fin (n + 2)) // s.Nonempty ∧ s ≠ Finset.univ} ≃o
          CW.FacePoset (standardSuccSimplexBoundary n).Realization,
          ∀ s, (e s).1 = {x | x.1.support ⊆ s.1} :=
  letI := realizationCWComplex (standardSuccSimplexBoundary n)
  ⟨realizationCWComplex _, CW.isRegularCW_simplicialRealization _,
    (CW.properSubsetsOrderIso n).trans (CW.realizationFaceOrderIso _),
    fun s => CW.coe_realizationFaceOrderIso _ (CW.properSubsetsOrderIso n s)⟩

omit [LinearOrder P] in
open scoped Classical in
/-- **Example 10.12** (p. 161), the sphere. For a set `P` with `n + 1` elements the order complex of
the poset of the proper nonempty subsets of `P` is homeomorphic to the unit sphere of `ℝⁿ`, which
has dimension `n - 1`; for `n = 0` both are empty. -/
theorem example_10_12_sphere {n : ℕ} (hn : Fintype.card P = n + 1) :
    Nonempty ((orderComplex {s : Finset P // s.Nonempty ∧ s ≠ Finset.univ}).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  cases n with
  | zero =>
    have hP : IsEmpty {s : Finset P // s.Nonempty ∧ s ≠ Finset.univ} := ⟨fun ⟨s, h, h'⟩ => by
      have h1 := Finset.card_pos.mpr h
      have h2 := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h')
      rw [Finset.card_univ] at h2
      omega⟩
    have h1 : IsEmpty (orderComplex {s : Finset P // s.Nonempty ∧ s ≠ Finset.univ}).Realization :=
      ⟨fun x => by
        obtain ⟨s, -⟩ := (mem_orderComplex_iff.mp (support_mem _ x)).1
        exact hP.false s⟩
    have h2 : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := ⟨fun x => by
      have := mem_sphere_zero_iff_norm.mp x.2
      rw [Subsingleton.elim x.1 0, norm_zero] at this
      exact zero_ne_one this⟩
    exact ⟨Homeomorph.empty⟩
  | succ m =>
    let f : P ≃ Fin (m + 2) := Fintype.equivFinOfCardEq hn
    let e : {s : Finset P // s.Nonempty ∧ s ≠ Finset.univ} ≃o
        {s : Finset (Fin (m + 2)) // s.Nonempty ∧ s ≠ Finset.univ} :=
      { toEquiv := f.finsetCongr.subtypeEquiv fun s =>
          and_congr Finset.map_nonempty.symm (not_congr
            ((f.finsetCongr.apply_eq_iff_eq (x := s) (y := Finset.univ)).symm.trans
              (by rw [Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, Finset.map_univ_equiv])))
        map_rel_iff' := Finset.map_subset_map }
    exact ⟨(Nerve.orderComplexHomeomorphOfOrderIso e).trans
      (CW.orderComplexProperSubsetsHomeomorphSphere m)⟩

end Boolean

end CombinatorialAlgebraicTopology
