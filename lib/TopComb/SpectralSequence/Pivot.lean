module

public import TopComb.SpectralSequence.CellLinks
public import TopComb.Trisp.NerveLink

/-!
# Pivot filtrations of the nerve of an acyclic category

Let `K` be an acyclic category. A pivot function gives every object `x` of `K` a weight `w x ∈ ℕ`,
such that there is no arrow between different objects with the same positive weight. For a set `J`
of objects and a function `f : J → {1, 2, …}` with different values at the ends of the arrows of
`J` the weight is `f` on `J` and `0` outside `J`. In a simplex of the nerve `Δ(K)` with an object in
`J` there is exactly one object of the greatest weight, the pivot. The nerves `Δᵢ` of the full
subcategories of the objects of weight at most `i` are a filtration of `Δ(K)`.

* `TopComb.PivotFunction`, `TopComb.PivotFunction.ofSubset`: the weights.
* `TopComb.PivotFunction.filtration`: the filtration of `Δ(K)`.
* `TopComb.PivotFunction.pivot`: the pivot of a simplex.
* `TopComb.PivotFunction.pageOneEquiv`: for `p ≥ 1` the entry `E₁^{p,q}` of the spectral sequence is
  the product of the groups `H̃^{p+q-1}(lk a)` over the objects `a` with weight `p`. Here `lk a` is
  the link of `a` in the nerve of the full subcategory of `a` and all objects of smaller weight.
* `TopComb.PivotFunction.pageOneZeroEquiv`: `E₁^{0,q} ≅ H^q(Δ(K ∖ J))`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.4.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

universe u v w

namespace TopComb

open GluingData AcyclicCat

/-- **Pivot functions**: every object `x` of a category has a weight `w x ∈ ℕ`, and different
objects with the same positive weight have no arrow between them. -/
structure PivotFunction (K : Type u) [Category.{v} K] where
  /-- The weight of an object. -/
  weight : K → ℕ
  /-- Objects of the same positive weight have no arrow between them. -/
  eq_of_hom : ∀ {x y : K}, (x ⟶ y) → weight x = weight y → weight x ≠ 0 → x = y

namespace PivotFunction

section Basic

variable {K : Type u} [Category.{v} K]

open Classical in
/-- The pivot function given by a set `J` of objects and a function `f` on `J` that takes different
values at the ends of every arrow between different objects of `J`. The weight of the objects
outside `J` is `0`; if all values of `f` are positive, then `J` is the set of the objects of
positive weight. -/
def ofSubset (J : Set K) (f : J → ℕ)
    (hf : ∀ a b : J, (a.1 ⟶ b.1) → a ≠ b → f a ≠ f b) : PivotFunction K where
  weight x := if h : x ∈ J then f ⟨x, h⟩ else 0
  eq_of_hom {x y} m h h₀ := by
    have hx : x ∈ J := by
      by_contra hx
      exact h₀ (dite_eq_right hx)
    have hy : y ∈ J := by
      by_contra hy
      rw [h] at h₀
      exact h₀ (dite_eq_right hy)
    rw [dite_eq_left hx, dite_eq_left hy] at h
    by_contra hxy
    exact hf ⟨x, hx⟩ ⟨y, hy⟩ m (fun e ↦ hxy (congrArg Subtype.val e)) h

theorem ofSubset_weight {J : Set K} {f : J → ℕ}
    {hf : ∀ a b : J, (a.1 ⟶ b.1) → a ≠ b → f a ≠ f b} (a : J) :
    (ofSubset J f hf).weight a = f a := dite_eq_left a.2

theorem ofSubset_weight_eq_zero_iff {J : Set K} {f : J → ℕ} (hpos : ∀ a, 0 < f a)
    {hf : ∀ a b : J, (a.1 ⟶ b.1) → a ≠ b → f a ≠ f b} (x : K) :
    (ofSubset J f hf).weight x = 0 ↔ x ∉ J := by
  refine ⟨fun h hx ↦ (hpos ⟨x, hx⟩).ne' ?_, fun hx ↦ dite_eq_right hx⟩
  rw [← h]
  exact (ofSubset_weight (hf := hf) ⟨x, hx⟩).symm

variable (w : PivotFunction K)

/-- The objects of positive weight. -/
def support : Set K := {x | w.weight x ≠ 0}

/-- **The filtration of the nerve by a pivot function**: `Δᵢ` consists of the simplices whose
objects have weight at most `i`. -/
def filtration : ℤ →o (nerve K).Subcomplex where
  toFun i := nerveDeletion K {x | i < w.weight x}
  monotone' i j hij n s hs := by
    induction n using Opposite.rec with | _ n
    induction n using SimplexCategory.rec with | _ n
    refine (mem_nerveDeletion_iff s).2 fun k hk ↦ (mem_nerveDeletion_iff s).1 hs k ?_
    exact lt_of_le_of_lt hij hk

theorem mem_filtration_iff {i : ℤ} {n : ℕ} (s : (nerve K) _⦋n⦌) :
    s ∈ (w.filtration i).obj (op ⦋n⦌) ↔ ∀ k : Fin (n + 1), (w.weight (s.obj k) : ℤ) ≤ i :=
  (mem_nerveDeletion_iff s).trans (forall_congr' fun k ↦
    (not_lt : ¬ i < (w.weight (s.obj k) : ℤ) ↔ _))

/-- `Δᵢ` is the nerve of the full subcategory of the objects of weight at most `i`. -/
def filtrationIso (i : ℤ) :
    nerve (Deletion K {x | i < w.weight x}) ≅ (w.filtration i : SSet) := nerveDeletionIso K _

theorem filtration_eq_bot {i : ℤ} (hi : i < 0) : w.filtration i = ⊥ := by
  refine eq_bot_iff.2 fun n s hs ↦ ?_
  induction n using Opposite.rec with | _ n
  induction n using SimplexCategory.rec with | _ n
  have := (w.mem_filtration_iff s).1 hs 0
  lia

theorem filtration_eq_top {t : ℕ} (ht : ∀ x, w.weight x ≤ t) : w.filtration t = ⊤ := by
  refine eq_top_iff.2 fun n s _ ↦ ?_
  induction n using Opposite.rec with | _ n
  induction n using SimplexCategory.rec with | _ n
  exact (w.mem_filtration_iff s).2 fun k ↦ Nat.cast_le.2 (ht _)

/-- **The pivot** is well defined: in a simplex with an object of positive weight there is exactly
one place where the weight is greatest. -/
theorem existsUnique_pivot [IsAcyclicCat K] {n : ℕ} (s : (nerve K).nonDegenerate n)
    (hs : ∃ k : Fin (n + 1), w.weight (s.1.obj k) ≠ 0) :
    ∃! k : Fin (n + 1), ∀ l : Fin (n + 1), w.weight (s.1.obj l) ≤ w.weight (s.1.obj k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
    (fun k ↦ w.weight (s.1.obj k)) Finset.univ_nonempty
  have hk₀ : w.weight (s.1.obj k) ≠ 0 := by
    obtain ⟨l, hl⟩ := hs
    exact fun h ↦ hl (Nat.le_zero.1 (h ▸ hk l (Finset.mem_univ _)))
  refine ⟨k, fun l ↦ hk l (Finset.mem_univ _), fun l hl ↦ ?_⟩
  have h : w.weight (s.1.obj l) = w.weight (s.1.obj k) := (hk l (Finset.mem_univ _)).antisymm (hl k)
  apply (mem_nonDegenerate_iff_injective s.1).1 s.2
  rcases le_total l k with hlk | hlk
  · exact w.eq_of_hom (s.1.map (homOfLE hlk)) h (h ▸ hk₀)
  · exact (w.eq_of_hom (s.1.map (homOfLE hlk)) h.symm hk₀).symm

/-- The category `S_a ∪ {a}`: the full subcategory of `a` and all objects of smaller weight than
`a`. -/
abbrev Stage (a : K) : Type u :=
  ObjectProperty.FullSubcategory fun b : K ↦ b = a ∨ w.weight b < w.weight a

/-- The object `a` of the category `S_a ∪ {a}`. -/
abbrev apex (a : K) : w.Stage a := ⟨a, Or.inl rfl⟩

end Basic

/-! ### The links -/

section Links

variable {K : Type u} [Category.{v} K] [IsAcyclicCat K] (w : PivotFunction K)

/-- The vertices of a simplex of `Δᵢ`. -/
theorem val_vertex_obj {i : ℤ} {n : ℕ} (s : (gluingData (w.filtration i : SSet)).Simplex n)
    (k : Fin (n + 1)) : ((val (GluingData.vertex s k)).1 : (nerve K) _⦋0⦌).obj 0 =
      ((val s).1 : (nerve K) _⦋n⦌).obj k := by
  rw [val_vertex]
  rfl

omit [IsAcyclicCat K] in
theorem mem_stage_iff {p : ℤ} {n : ℕ} (s : (w.filtration p : SSet.{max u v}) _⦋n⦌) :
    s ∈ (cellStage w.filtration p).obj (op ⦋n⦌) ↔
      ∀ k : Fin (n + 1), (w.weight ((s.1 : (nerve K) _⦋n⦌).obj k) : ℤ) ≤ p - 1 :=
  w.mem_filtration_iff _

/-- The object of a vertex of `Δ_p`. -/
def vertexObj {p : ℤ} (x : (gluingData (w.filtration p : SSet)).Simplex 0) : K :=
  ((val x).1 : (nerve K) _⦋0⦌).obj 0

theorem vertexObj_vertex {p : ℤ} {n : ℕ} (s : (gluingData (w.filtration p : SSet)).Simplex n)
    (k : Fin (n + 1)) :
    w.vertexObj (GluingData.vertex s k) = ((val s).1 : (nerve K) _⦋n⦌).obj k := w.val_vertex_obj s k

theorem vertexObj_injective {p : ℤ} : Function.Injective (w.vertexObj (p := p)) := fun x y h ↦ by
  refine val_injective (Subtype.ext ?_)
  exact ComposableArrows.ext₀ h

theorem weight_vertexObj_le {p : ℤ} (x : (gluingData (w.filtration p : SSet)).Simplex 0) :
    (w.weight (w.vertexObj x) : ℤ) ≤ p := (w.mem_filtration_iff _).1 (val x).2 0

theorem vertex_notMem_iff {p : ℤ} (x : (gluingData (w.filtration p : SSet)).Simplex 0) :
    val x ∉ (cellStage w.filtration p).obj (op ⦋0⦌) ↔ (w.weight (w.vertexObj x) : ℤ) = p := by
  have h := w.weight_vertexObj_le x
  rw [mem_stage_iff]
  constructor
  · intro hx
    by_contra hp
    refine hx fun k ↦ ?_
    obtain rfl := Subsingleton.elim (α := Fin 1) k 0
    change (w.weight (w.vertexObj x) : ℤ) ≤ p - 1
    lia
  · intro hx hk
    have : (w.weight (w.vertexObj x) : ℤ) ≤ p - 1 := hk 0
    lia

/-- For `p ≥ 1` the simplices of `Δ_p` that do not belong to `Δ_{p-1}` have exactly one vertex that
does not belong to `Δ_{p-1}`. -/
theorem hasIsolatedComplement {p : ℤ} (hp : 0 < p) :
    HasIsolatedComplement (cellStage w.filtration p) where
  mem_of_vertices n s h := (w.mem_stage_iff _).2 fun k ↦ by
    have := (w.mem_stage_iff _).1 (h k) 0
    rwa [val_vertex_obj] at this
  edge e := by
    by_contra! h
    have h₀ := (w.vertex_notMem_iff _).1 h.1
    have h₁ := (w.vertex_notMem_iff _).1 h.2
    rw [vertexObj_vertex] at h₀ h₁
    have hinj := (mem_nonDegenerate_iff_injective _).1
      ((Subcomplex.mem_nonDegenerate_iff _ _).1 (val_mem_nonDegenerate e))
    refine absurd (hinj (w.eq_of_hom (((val e).1 : (nerve K) _⦋1⦌).map (homOfLE (Fin.zero_le 1)))
      (by lia) (by lia))) (by decide)

/-- The vertices of `Δ_p` that do not belong to `Δ_{p-1}` are the objects of weight `p`. -/
def verticesOutsideEquiv (p : ℤ) :
    VerticesOutside (cellStage w.filtration p) ≃ {a : K // (w.weight a : ℤ) = p} where
  toFun x := ⟨w.vertexObj x.1, (w.vertex_notMem_iff _).1 x.2⟩
  invFun a := ⟨ofNonDegenerate ⟨ComposableArrows.mk₀ a.1, (w.mem_filtration_iff _).2 fun k ↦
      le_of_eq a.2⟩ (by simp), (w.vertex_notMem_iff _).2 a.2⟩
  left_inv x := Subtype.ext (w.vertexObj_injective rfl)
  right_inv _ := rfl

/-- The inclusion of the nerve of `S_a ∪ {a}` in `Δ_p`, where `p` is the weight of `a`. -/
def stageHom (a : K) :
    nerveGluing (w.Stage a) ⟶ gluingData (w.filtration (w.weight a) : SSet) where
  app n := ↾fun s : (nerveGluing (w.Stage a)).Simplex n.unop.len ↦
    ofNonDegenerate (X := (w.filtration (w.weight a) : SSet))
      ⟨simplexFunctorOf s ⋙ ObjectProperty.ι _, (w.mem_filtration_iff _).2 fun k ↦ by
        rcases ((simplexFunctorOf s).obj k).property with h | h
        · exact le_of_eq (congrArg (fun b ↦ (w.weight b : ℤ)) h)
        · exact Nat.cast_le.2 h.le⟩
      ((Subcomplex.mem_nonDegenerate_iff _ _).2 ((mem_nonDegenerate_iff_injective _).2
        fun k l h ↦ simplexFunctorOf_obj_injective s (ObjectProperty.FullSubcategory.ext h)))
  naturality _ _ _ := rfl

theorem val_stageHom (a : K) {n : ℕ} (s : (nerveGluing (w.Stage a)).Simplex n) :
    (val ((w.stageHom a).app (op ⦋n⦌ₛ) s)).1 = simplexFunctorOf s ⋙ ObjectProperty.ι _ := rfl

/-- The vertex `a` of `Δ_p`, where `p` is the weight of `a`. -/
abbrev apexVertex (a : K) : (gluingData (w.filtration (w.weight a) : SSet)).Simplex 0 :=
  (w.stageHom a).app (op ⦋0⦌ₛ) (nerveVertex (w.apex a))

theorem vertexObj_apexVertex (a : K) : w.vertexObj (w.apexVertex a) = a := rfl

/-- The simplices of `Δ_p` with the vertex `a` of weight `p ≥ 1` are the simplices of the nerve of
`S_a ∪ {a}` with this vertex. -/
theorem existsUnique_stageHom {a : K} (ha : w.weight a ≠ 0) {n : ℕ} (f : Fin (0 + 1) ↪o Fin (n + 1))
    (τ : (gluingData (w.filtration (w.weight a) : SSet)).Simplex n)
    (h : faceEmb f τ = w.apexVertex a) :
    ∃! s : (nerveGluing (w.Stage a)).Simplex n, (w.stageHom a).app _ s = τ ∧
      faceEmb f s = nerveVertex (w.apex a) := by
  let F : Fin (n + 1) ⥤ K := (val τ).1
  have hF : Function.Injective F.obj := (mem_nonDegenerate_iff_injective _).1
    ((Subcomplex.mem_nonDegenerate_iff _ _).1 (val_mem_nonDegenerate τ))
  have hfa : F.obj (f 0) = a := by
    rw [faceEmb_eq_vertex] at h
    exact (w.vertexObj_vertex τ (f 0)).symm.trans (congrArg w.vertexObj h)
  have hmem (k : Fin (n + 1)) : F.obj k = a ∨ w.weight (F.obj k) < w.weight a := by
    by_cases hk : w.weight (F.obj k) = w.weight a
    · left
      rcases le_total k (f 0) with hle | hle
      · exact (w.eq_of_hom (F.map (homOfLE hle)) (hfa ▸ hk) (hk ▸ ha)).trans hfa
      · exact (w.eq_of_hom (F.map (homOfLE hle)) (hfa ▸ hk.symm) (hfa ▸ ha)).symm.trans hfa
    · right
      have : (w.weight (F.obj k) : ℤ) ≤ w.weight a := (w.mem_filtration_iff _).1 (val τ).2 k
      lia
  let G : Fin (n + 1) ⥤ w.Stage a := ObjectProperty.lift _ F hmem
  have hG : Function.Injective G.obj := fun k l hkl ↦ hF (congrArg (fun b ↦ b.obj) hkl)
  refine ⟨simplexOfFunctor G hG, ⟨val_injective (Subtype.ext rfl), ?_⟩, fun s hs ↦ ?_⟩
  · rw [faceEmb_eq_vertex, vertex_eq_nerveVertex]
    exact congrArg nerveVertex (ObjectProperty.FullSubcategory.ext hfa)
  · refine simplexFunctorOf_injective ?_
    have h₁ : simplexFunctorOf s ⋙ ObjectProperty.ι _ = F :=
      congrArg (fun t : (gluingData (w.filtration (w.weight a) : SSet)).Simplex n ↦ (val t).1) hs.1
    have h₂ : G ⋙ ObjectProperty.ι _ = F := rfl
    exact comp_injective_of_faithful (fun _ _ ↦ ObjectProperty.FullSubcategory.ext)
      (h₁.trans h₂.symm)

/-- For an object `a` of weight `p ≥ 1` the link of `a` in `Δ_p` is the link of `a` in the nerve of
`S_a ∪ {a}`. -/
def linkStageIso {a : K} (ha : w.weight a ≠ 0) :
    link (nerveVertex (w.apex a)) ≅ link (w.apexVertex a) :=
  linkIso (w.stageHom a) _ fun _ f τ h ↦ w.existsUnique_stageHom ha f τ h

/-- **The link of the pivot**: for an object `a` of positive weight `p` the link of `a` in `Δ_p` is
the join of the nerves of the categories of the arrows to `a` and of the arrows from `a` in
`S_a ∪ {a}`. -/
def linkApexIso {a : K} (ha : w.weight a ≠ 0) :
    (link (w.apexVertex a)).toSSet ≅
      join (nerve (Below (w.apex a))) (nerve (Above (w.apex a))) :=
  (toSSetFunctor.mapIso (w.linkStageIso ha)).symm ≪≫ linkJoinIso (w.apex a)

end Links

/-! ### The first page -/

section Pages

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M]
  {K : Type u} [Category.{v} K] [IsAcyclicCat K] (w : PivotFunction K)

/-- The reduced cohomology of the link of a vertex of `Δ_p` outside `Δ_{p-1}`. -/
def reducedCohomologyLinkEquiv {p : ℤ} (hp : 0 < p) (d : ℤ)
    (a : {a : K // (w.weight a : ℤ) = p}) :
    augCellCohomology R M (link ((w.verticesOutsideEquiv p).symm a).1).toSSet d ≃ₗ[R]
      augCellCohomology R M (link (nerveVertex (w.apex a.1))).toSSet d := by
  obtain ⟨a, rfl⟩ := a
  exact augCellCohomologyEquivOfIso R M
    (toSSetFunctor.mapIso (w.linkStageIso (a := a) (by lia))) d

/-- **The first page of a pivot filtration.** For `p ≥ 1` the entry `E₁^{p,q}` is the product of
the groups `H̃^{p+q-1}(lk a; M)` over the objects `a` of weight `p`, where `lk a` is the link of `a`
in the nerve of `S_a ∪ {a}`. -/
def pageOneLinkEquiv {p q : ℤ} (hp : 0 < p) (n : ℕ) (hn : p + q = n) :
    ((cellFiltration R M w.filtration).spectralSequence.page 1).X (p, q) ≃ₗ[R]
      ∀ a : {a : K // (w.weight a : ℤ) = p},
        augCellCohomology R M (link (nerveVertex (w.apex a.1))).toSSet (n - 1) :=
  cellPageOneEquiv R M w.filtration p hn ≪≫ₗ
    relativeCohomologyLinkEquiv R M (w.hasIsolatedComplement hp) n ≪≫ₗ
      LinearEquiv.piCongrLeft' R _ (w.verticesOutsideEquiv p) ≪≫ₗ
        LinearEquiv.piCongrRight fun a ↦ w.reducedCohomologyLinkEquiv R M hp _ a

/-- The entries `E_r^{p,q}` with `p + q < 0` vanish. -/
theorem _root_.TopComb.subsingleton_cellPage_of_neg {X : SSet.{u}} (F : ℤ →o X.Subcomplex)
    (r : ℤ) (hr : 0 ≤ r) {i : ℤ × ℤ} (hi : i.1 + i.2 < 0) :
    Subsingleton (((cellFiltration R M F).spectralSequence.page r hr).X i) := by
  have := subsingleton_extend_X ComplexShape.embeddingUpNat (cellCochains R M X ⊥)
    (n := i.1 + i.2) fun j hj ↦ by
      change (j : ℤ) = _ at hj
      lia
  exact CochainFiltration.subsingleton_page_of_subsingleton _ r hr i this

/-- **The first page of a pivot filtration**, for all `q ∈ ℤ`: for `p ≥ 1` the entry `E₁^{p,q}` is
the product of the groups `H̃^{p+q-1}(lk a; M)` over the objects `a` of weight `p`, where `lk a` is
the link of `a` in the nerve of `S_a ∪ {a}`. -/
def pageOneEquiv {p : ℤ} (hp : 0 < p) (q : ℤ) :
    ((cellFiltration R M w.filtration).spectralSequence.page 1).X (p, q) ≃ₗ[R]
      ∀ a : {a : K // (w.weight a : ℤ) = p},
        augCellCohomology R M (link (nerveVertex (w.apex a.1))).toSSet (p + q - 1) :=
  if h : p + q < 0 then
    have := subsingleton_cellPage_of_neg R M w.filtration 1 zero_le_one (i := (p, q)) h
    have (a : {a : K // (w.weight a : ℤ) = p}) := subsingleton_augCellCohomology_of_lt R M
      (link (nerveVertex (w.apex a.1))).toSSet (d := p + q - 1) (by lia)
    { toFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_smul' := fun _ _ ↦ (smul_zero _).symm
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  else
    w.pageOneLinkEquiv R M hp (p + q).toNat (by lia) ≪≫ₗ LinearEquiv.piCongrRight fun a ↦
      augCellCohomologyCongr R M _ (by lia)

/-- `Δ₀` is the nerve of the category without the objects of positive weight. -/
def filtrationZeroIso : nerve (Deletion K w.support) ≅ (w.filtration 0 : SSet) :=
  nerveDeletionIso K _ ≪≫ Subcomplex.eqToIso (congrArg (nerveDeletion K) (by
    ext x
    change w.weight x ≠ 0 ↔ (0 : ℤ) < w.weight x
    lia))

/-- **The column `p = 0` of a pivot filtration**: `E₁^{0,q} ≅ H^q(Δ(K ∖ J); M)`, where `J` is the
set of the objects of positive weight. -/
def pageOneZeroEquiv {q : ℤ} (n : ℕ) (hn : q = n) :
    ((cellFiltration R M w.filtration).spectralSequence.page 1).X (0, q) ≃ₗ[R]
      (cellCochains R M (nerve (Deletion K w.support)) ⊥).homology n :=
  cellPageOneEquiv R M w.filtration 0 ((zero_add q).trans hn) ≪≫ₗ
    (homologyMapIso (cellCochainsIsoOfIso R M w.filtrationZeroIso
      (A := ⊥) (B := cellStage w.filtration 0) (by
        change (⊥ : (nerve _).Subcomplex) = ((w.filtration (0 - 1)).preimage _).preimage _
        rw [w.filtration_eq_bot (show (0 - 1 : ℤ) < 0 by norm_num)]
        rfl)) n).toLinearEquiv

end Pages

end PivotFunction

end TopComb
