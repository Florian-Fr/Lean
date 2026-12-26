module

public import TopComb.FiniteSpaces.WeakPoints
public import TopComb.Nerve.StrongCoreUnique
public import TopComb.Nerve.FiberLemma
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

/-!
# Strong homotopy types of complexes and homotopy types of finite spaces

For a finite poset `X`, considered as a finite `T₀` space, let `K(X)` be the order complex, and for
a finite simplicial complex `K` let `𝒳(K)` be the finite space of its faces, `SetLike.Face K`.

* `TopComb.FiniteSpaces.sameContiguityClass_orderComplexMap_of_homotopic`: homotopic maps of finite
  spaces induce simplicial maps in the same contiguity class.
* `TopComb.FiniteSpaces.homotopic_faceMap_of_sameContiguityClass`: simplicial maps in the same
  contiguity class induce homotopic maps of the spaces of faces.
* `TopComb.FiniteSpaces.IsVertexChoice F φ`: the simplicial map `φ` sends every vertex `v` to an
  element of the face `F {v}`, for an order-preserving map `F : 𝒳(K) → 𝒳(L)`. Every `F` has such a
  `φ` (`exists_isVertexChoice`), and for homotopic maps `F` all choices lie in one contiguity class
  (`sameContiguityClass_of_homotopic_faces`).
* `TopComb.FiniteSpaces.sameStrongHomotopyType_iff_homotopyEquiv_face`: **`K` and `L` have the same
  strong homotopy type if and only if `𝒳(K)` and `𝒳(L)` are homotopy equivalent.**
* `TopComb.FiniteSpaces.sameStrongHomotopyType_orderComplex`: homotopy equivalent finite spaces have
  order complexes of the same strong homotopy type.
* `TopComb.FiniteSpaces.isMinimal_orderComplex_iff`: `X` has no beat points if and only if `K(X)`
  has no dominated vertices.
* `TopComb.FiniteSpaces.contractibleSpace_iff_isStronglyCollapsible`: `X` is contractible if and
  only if `K(X)` is strongly collapsible.
* `TopComb.FiniteSpaces.isStronglyCollapsible_iff_contractibleSpace_face` and
  `TopComb.FiniteSpaces.isStronglyCollapsible_barycentricSubdivision_iff`: `K` is strongly
  collapsible if and only if `𝒳(K)` is contractible, if and only if the barycentric subdivision of
  `K` is strongly collapsible.
* `TopComb.FiniteSpaces.contractibleSpace_face_orderComplex_iff`: `X` is contractible if and only if
  its barycentric subdivision `𝒳(K(X))` is.
* `TopComb.FiniteSpaces.StrongCollapsesTo.strongCollapse`,
  `TopComb.FiniteSpaces.strongCollapsesTo_faces_of_strongCollapse`: strong collapses of finite
  spaces induce strong collapses of the order complexes, and strong collapses of complexes induce
  strong collapses of the spaces of faces.

The strong homotopy type of a complex, contiguity classes and strongly collapsible complexes are
those of `PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity`; dominated vertices and minimal
complexes are those of `TopComb.Nerve.FacetNerve` and `TopComb.Nerve.StrongCore`.

## References

* J. A. Barmak and E. G. Minian, *Strong homotopy types, nerves and collapses*, arXiv:0907.2954,
  Section 4.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
  TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex.SimplicialMap TopComb.Nerve
open scoped ContinuousMap

namespace TopComb.FiniteSpaces

/-! ### Complexes and their spaces of faces -/

section Faces

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
  {M : PreAbstractSimplicialComplex γ}

/-- The simplicial map `φ : K → L` is a *vertex choice* for the map `F` from the faces of `K` to the
faces of `L`, if `φ(σ) ⊆ F(σ)` for every face `σ`. If `F` is order-preserving, it suffices that
`φ(v)` is an element of `F({v})` for all vertices `v`. -/
def IsVertexChoice (F : Face K → Face L) (φ : SimplicialMap K L) : Prop :=
  ∀ σ : Face K, σ.1.image φ ⊆ (F σ).1

omit [DecidableEq α] in
/-- Every order-preserving map from the faces of a nonempty complex `K` to the faces of `L` has a
vertex choice. -/
theorem exists_isVertexChoice [Nonempty (Face K)] {F : Face K → Face L} (hF : Monotone F) :
    ∃ φ : SimplicialMap K L, IsVertexChoice F φ := by
  classical
  have hne : ∀ τ : Face L, ∃ w, w ∈ τ.1 := fun τ => (L.isRelLowerSet_faces τ.2).1
  let f : α → β := fun v => if hv : ({v} : Finset α) ∈ K then (hne (F ⟨{v}, hv⟩)).choose
    else (hne (F (Classical.arbitrary _))).choose
  have hf : ∀ σ : Face K, σ.1.image f ⊆ (F σ).1 := fun σ => by
    refine Finset.image_subset_iff.2 fun v hv => ?_
    have hvK : ({v} : Finset α) ∈ K := (K.isRelLowerSet_faces σ.2).2
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have hle : (F ⟨{v}, hvK⟩).1 ⊆ (F σ).1 :=
      hF (show (⟨{v}, hvK⟩ : Face K) ≤ σ from Finset.singleton_subset_iff.2 hv)
    simp only [f, hvK, dite_true]
    exact hle (hne (F ⟨{v}, hvK⟩)).choose_spec
  exact ⟨⟨f, fun σ hσ => (L.isRelLowerSet_faces (F ⟨σ, hσ⟩).2).2 (hf ⟨σ, hσ⟩)
    ((K.isRelLowerSet_faces hσ).1.image f)⟩, hf⟩

omit [DecidableEq α] in
theorem isVertexChoice_faceOrderHom (φ : SimplicialMap K L) :
    IsVertexChoice (faceOrderHom φ) φ := fun σ => (coe_faceOrderHom_apply φ σ).ge

theorem isVertexChoice_id : IsVertexChoice (id : Face K → Face K) (SimplicialMap.id K) :=
  fun σ => by simp

omit [DecidableEq α] in
/-- Vertex choices can be composed. -/
theorem IsVertexChoice.comp {F : Face K → Face L} {G : Face L → Face M} (hG : Monotone G)
    {φ : SimplicialMap K L} {ψ : SimplicialMap L M} (hφ : IsVertexChoice F φ)
    (hψ : IsVertexChoice G ψ) : IsVertexChoice (G ∘ F) (ψ.comp φ) := fun σ => by
  rw [SimplicialMap.coe_comp, Finset.image_comp]
  exact (hψ ⟨σ.1.image φ, φ.map_face σ.2⟩).trans (hG (hφ σ))

omit [DecidableEq α] in
/-- Vertex choices for comparable maps are contiguous. -/
theorem IsVertexChoice.areContiguous {F G : Face K → Face L} (h : ∀ σ, F σ ≤ G σ)
    {φ ψ : SimplicialMap K L} (hφ : IsVertexChoice F φ) (hψ : IsVertexChoice G ψ) :
    AreContiguous φ ψ := fun σ hσ =>
  (L.isRelLowerSet_faces (G ⟨σ, hσ⟩).2).2
    (Finset.union_subset ((hφ ⟨σ, hσ⟩).trans (h ⟨σ, hσ⟩)) (hψ ⟨σ, hσ⟩))
    ((K.isRelLowerSet_faces hσ).1.image φ).inl

variable [TopologicalSpace (Face K)] [Topology.IsLowerSet (Face K)]
  [TopologicalSpace (Face L)] [Topology.IsLowerSet (Face L)]

omit [DecidableEq α] in
/-- **Vertex choices for homotopic maps lie in the same contiguity class.** -/
theorem sameContiguityClass_of_homotopic_faces [Finite (Face K)] {F G : C(Face K, Face L)}
    (h : F.Homotopic G) {φ ψ : SimplicialMap K L} (hφ : IsVertexChoice F φ)
    (hψ : IsVertexChoice G ψ) : SameContiguityClass φ ψ := by
  rcases isEmpty_or_nonempty (Face K) with hK | hK
  · exact .of_areContiguous fun σ hσ => (hK.false ⟨σ, hσ⟩).elim
  have h' := homotopic_iff_fence.1 h
  clear h
  induction h' generalizing ψ with
  | refl => exact .of_areContiguous (hφ.areContiguous (fun _ => le_rfl) hψ)
  | @tail A B _ hstep ih =>
    obtain ⟨χ, hχ⟩ := exists_isVertexChoice (Topology.IsLowerSet.monotone_iff_continuous.2
      A.continuous)
    refine (ih hχ).trans (.of_areContiguous ?_)
    rcases hstep with hle | hle
    · exact hχ.areContiguous hle hψ
    · exact (hψ.areContiguous hle hχ).symm

/-- The continuous map of the spaces of faces induced by a simplicial map. -/
def faceMap (φ : SimplicialMap K L) : C(Face K, Face L) :=
  ⟨faceOrderHom φ, Topology.IsLowerSet.monotone_iff_continuous.1 (faceOrderHom φ).monotone⟩

omit [DecidableEq α] in
/-- **Simplicial maps in the same contiguity class induce homotopic maps of the spaces of faces**
(arXiv:0907.2954, Proposition 4.12). -/
theorem homotopic_faceMap_of_sameContiguityClass {φ ψ : SimplicialMap K L}
    (h : SameContiguityClass φ ψ) : (faceMap φ).Homotopic (faceMap ψ) := by
  induction h with
  | refl => exact .refl _
  | @tail χ ψ _ h ih =>
    refine ih.trans ?_
    let ω : C(Face K, Face L) := ⟨fun σ => ⟨σ.1.image χ ∪ σ.1.image ψ, h σ.2⟩,
      Topology.IsLowerSet.monotone_iff_continuous.1 fun σ τ hστ =>
        Finset.union_subset_union (Finset.image_subset_image hστ) (Finset.image_subset_image hστ)⟩
    refine (homotopic_of_le (g := ω) fun σ => ?_).trans
      (homotopic_of_le (f := faceMap ψ) (g := ω) fun σ => ?_).symm
    · change (faceOrderHom χ σ).1 ⊆ _
      rw [coe_faceOrderHom_apply]
      exact Finset.subset_union_left
    · change (faceOrderHom ψ σ).1 ⊆ _
      rw [coe_faceOrderHom_apply]
      exact Finset.subset_union_right

/-- **Complexes of the same strong homotopy type have homotopy equivalent spaces of faces**
(arXiv:0907.2954, Theorem 4.13 (b)). -/
theorem nonempty_homotopyEquiv_face_of_sameStrongHomotopyType (h : SameStrongHomotopyType K L) :
    Nonempty (Face K ≃ₕ Face L) := by
  obtain ⟨φ, ψ, h1, h2⟩ := h
  refine ⟨⟨faceMap φ, faceMap ψ, ?_, ?_⟩⟩
  · convert homotopic_faceMap_of_sameContiguityClass h1 using 1
    · exact ContinuousMap.ext fun σ => (DFunLike.congr_fun (faceOrderHom_comp ψ φ) σ).symm
    · exact ContinuousMap.ext fun σ => (DFunLike.congr_fun faceOrderHom_id σ).symm
  · convert homotopic_faceMap_of_sameContiguityClass h2 using 1
    · exact ContinuousMap.ext fun σ => (DFunLike.congr_fun (faceOrderHom_comp φ ψ) σ).symm
    · exact ContinuousMap.ext fun σ => (DFunLike.congr_fun faceOrderHom_id σ).symm

/-- **Two finite complexes have the same strong homotopy type if and only if their spaces of faces
are homotopy equivalent** (arXiv:0907.2954, Theorems 4.13 (b) and 4.19). The complex `K` is assumed
to be nonempty. -/
theorem sameStrongHomotopyType_iff_homotopyEquiv_face [Finite (Face K)] [Finite (Face L)]
    [Nonempty (Face K)] : SameStrongHomotopyType K L ↔ Nonempty (Face K ≃ₕ Face L) := by
  refine ⟨nonempty_homotopyEquiv_face_of_sameStrongHomotopyType, fun ⟨e⟩ => ?_⟩
  have : Nonempty (Face L) := ‹Nonempty (Face K)›.map e
  have h1 := Topology.IsLowerSet.monotone_iff_continuous.2 e.toFun.continuous
  have h2 := Topology.IsLowerSet.monotone_iff_continuous.2 e.invFun.continuous
  obtain ⟨φ, hφ⟩ := exists_isVertexChoice h1
  obtain ⟨ψ, hψ⟩ := exists_isVertexChoice h2
  exact ⟨φ, ψ, sameContiguityClass_of_homotopic_faces e.left_inv (hφ.comp h2 hψ) isVertexChoice_id,
    sameContiguityClass_of_homotopic_faces e.right_inv (hψ.comp h1 hφ) isVertexChoice_id⟩

omit [TopologicalSpace (Face L)] [Topology.IsLowerSet (Face L)] in
/-- **A finite complex is strongly collapsible if and only if its space of faces is
contractible.** -/
theorem isStronglyCollapsible_iff_contractibleSpace_face [Finite (Face K)] :
    K.IsStronglyCollapsible ↔ ContractibleSpace (Face K) := by
  rw [contractible_iff_id_nullhomotopic]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨⟨{v}, mem_vertices.1 hv⟩, ?_⟩
    convert homotopic_faceMap_of_sameContiguityClass h using 1
    · exact ContinuousMap.ext fun σ => (DFunLike.congr_fun faceOrderHom_id σ).symm
    · refine ContinuousMap.ext fun σ => Subtype.ext ?_
      change _ = (faceOrderHom _ σ).1
      rw [coe_faceOrderHom_apply]
      ext w
      have hne : ∃ x, x ∈ σ.1 := (K.isRelLowerSet_faces σ.2).1
      simp [hne, eq_comm]
  · rintro ⟨σ, h⟩
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces σ.2).1
    have hvK : v ∈ K.vertices := mem_vertices.2 ((K.isRelLowerSet_faces σ.2).2
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
    refine ⟨v, hvK, sameContiguityClass_of_homotopic_faces h isVertexChoice_id fun τ w hw => ?_⟩
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hw
    simpa using hv

end Faces

/-! ### Finite spaces and their order complexes -/

section OrderComplex

variable {X Y : Type*} [PartialOrder X] [PartialOrder Y]

/-- Comparable maps of finite posets induce simplicial maps in the same contiguity class: change the
map at one point after the other, from the top to the bottom. -/
theorem sameContiguityClass_orderComplexMap_of_le [Finite X] [DecidableEq Y] {f g : X →o Y}
    (h : ∀ x, f x ≤ g x) : SameContiguityClass (orderComplexMap f) (orderComplexMap g) := by
  classical
  have := Fintype.ofFinite X
  have key : ∀ A : Finset X, IsUpperSet (A : Set X) → ∀ k : X →o Y,
      (∀ x, k x = if x ∈ A then g x else f x) →
      SameContiguityClass (orderComplexMap f) (orderComplexMap k) := by
    intro A
    induction A using Finset.strongInduction with
    | H A ih =>
      intro hA k hk
      rcases A.eq_empty_or_nonempty with rfl | hne
      · rw [show k = f from OrderHom.ext _ _ (funext fun x => by simp [hk])]
        exact .refl _
      obtain ⟨m, hmA, hm⟩ := A.exists_minimal hne
      have hup : IsUpperSet ((A.erase m : Finset X) : Set X) := fun x y hxy hx => by
        obtain ⟨hxm, hxA⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
        refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hxm ?_, hA hxy hxA⟩)
        exact le_antisymm (e ▸ hxy) (hm hxA (e ▸ hxy))
      let k' : X →o Y := ⟨fun x => if x ∈ A.erase m then g x else f x, fun x y hxy => by
        by_cases hx : x ∈ A.erase m
        · simp only [hx, Finset.mem_coe.1 (hup hxy (Finset.mem_coe.2 hx)), ite_true]
          exact g.monotone hxy
        · simp only [hx, ite_false]
          split_ifs
          · exact (f.monotone hxy).trans (h y)
          · exact f.monotone hxy⟩
      have hk' : ∀ x, k' x = if x ∈ A.erase m then g x else f x := fun _ => rfl
      refine (ih _ (Finset.erase_ssubset hmA) hup k' hk').trans (.of_areContiguous ?_)
      have hne' : ∀ x, x ≠ m → k' x = k x := fun x hx => by
        rw [hk', hk]
        simp [hx]
      have hle : ∀ x, k' x ≤ k x := fun x => by
        by_cases hx : x = m
        · subst hx
          rw [hk', hk]
          simpa [hmA] using h x
        · exact (hne' x hx).le
      have hcomp : ∀ x y, x ≤ y ∨ y ≤ x → k' x ≤ k y ∨ k y ≤ k' x := by
        rintro x y (hxy | hxy)
        · exact Or.inl ((hle x).trans (k.monotone hxy))
        · rcases eq_or_ne x y with rfl | hne''
          · exact Or.inl (hle x)
          refine Or.inr ?_
          by_cases hx : x = m
          · have hy : y ≠ m := fun e => hne'' (hx.trans e.symm)
            exact (hne' y hy).symm.trans_le (k'.monotone hxy)
          · exact (k.monotone hxy).trans_eq (hne' x hx).symm
      intro σ hσ
      obtain ⟨hσne, hch⟩ := mem_orderComplex_iff'.1 hσ
      refine mem_orderComplex_iff'.2 ⟨(hσne.image _).inl, ?_⟩
      simp only [coe_orderComplexMap, Finset.mem_union, Finset.mem_image]
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact (hch x hx y hy).imp (k'.monotone ·) (k'.monotone ·)
      · exact hcomp x y (hch x hx y hy)
      · exact (hcomp y x (hch y hy x hx)).symm
      · exact (hch x hx y hy).imp (k.monotone ·) (k.monotone ·)
  exact key Finset.univ (by simpa using isUpperSet_univ) g fun x => by simp

variable [TopologicalSpace X] [Topology.IsLowerSet X] [TopologicalSpace Y] [Topology.IsLowerSet Y]

/-- A continuous map as an order-preserving map. -/
def orderHomOfContinuous (f : C(X, Y)) : X →o Y :=
  ⟨f, Topology.IsLowerSet.monotone_iff_continuous.2 f.continuous⟩

/-- **Homotopic maps of finite spaces induce simplicial maps in the same contiguity class**
(arXiv:0907.2954, Proposition 4.11). -/
theorem sameContiguityClass_orderComplexMap_of_homotopic [Finite X] [DecidableEq Y] {f g : C(X, Y)}
    (h : f.Homotopic g) : SameContiguityClass (orderComplexMap (orderHomOfContinuous f))
      (orderComplexMap (orderHomOfContinuous g)) := by
  have h' := homotopic_iff_fence.1 h
  clear h
  induction h' with
  | refl => exact .refl _
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with hle | hle
    · exact sameContiguityClass_orderComplexMap_of_le hle
    · exact (sameContiguityClass_orderComplexMap_of_le hle).symm

/-- **Homotopy equivalent finite `T₀` spaces have order complexes of the same strong homotopy type**
(arXiv:0907.2954, Theorem 4.13 (a)). -/
theorem sameStrongHomotopyType_orderComplex [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ₕ Y) : SameStrongHomotopyType (orderComplex X).toPreAbstractSimplicialComplex
      (orderComplex Y).toPreAbstractSimplicialComplex := by
  refine ⟨orderComplexMap (orderHomOfContinuous e.toFun),
    orderComplexMap (orderHomOfContinuous e.invFun), ?_, ?_⟩
  · rw [← orderComplexMap_comp, ← orderComplexMap_id]
    exact sameContiguityClass_orderComplexMap_of_homotopic e.left_inv
  · rw [← orderComplexMap_comp, ← orderComplexMap_id]
    exact sameContiguityClass_orderComplexMap_of_homotopic e.right_inv

omit [TopologicalSpace X] [Topology.IsLowerSet X] in
/-- **A finite `T₀` space has no beat points if and only if its order complex has no dominated
vertices** (arXiv:0907.2954, Lemma 4.16 and Proposition 4.17). -/
theorem isMinimal_orderComplex_iff [Finite X] :
    FacetNerve.IsMinimal (orderComplex X) ↔ ∀ x : X, ¬ IsBeatPoint univ x := by
  classical
  constructor
  · intro h x hx
    obtain ⟨a, hax, ha⟩ : ∃ a, a ≠ x ∧ ∀ y, y ≤ x ∨ x ≤ y → y ≤ a ∨ a ≤ y := by
      rcases hx with ⟨-, a, ⟨-, hax⟩, ha⟩ | ⟨-, a, ⟨-, hxa⟩, ha⟩
      · refine ⟨a, hax.ne, fun y hy => ?_⟩
        rcases hy with hy | hy
        · rcases hy.eq_or_lt with rfl | hy
          · exact Or.inr hax.le
          · exact Or.inl (ha ⟨mem_univ y, hy⟩)
        · exact Or.inr (hax.le.trans hy)
      · refine ⟨a, hxa.ne', fun y hy => ?_⟩
        rcases hy with hy | hy
        · exact Or.inl (hy.trans hxa.le)
        · rcases hy.eq_or_lt with rfl | hy
          · exact Or.inl hxa.le
          · exact Or.inr (ha ⟨mem_univ y, hy⟩)
    refine hax (h x a fun A hxA => ?_)
    obtain ⟨-, hch⟩ := mem_orderComplex_iff'.1 A.2.1
    have hins : insert a A.1 ∈ orderComplex X := by
      refine mem_orderComplex_iff'.2 ⟨Finset.insert_nonempty _ _, fun p hp q hq => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Or.inl le_rfl
      · exact (ha q (hch q ‹_› x hxA)).symm
      · exact ha p (hch p ‹_› x hxA)
      · exact hch p ‹_› q ‹_›
    exact A.2.2 hins (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
  · intro h v w hdom
    by_contra hne
    have hcomp : ∀ y, y ≤ v ∨ v ≤ y → y ≤ w ∨ w ≤ y := fun y hy => by
      have hvy : ({v, y} : Finset X) ∈ orderComplex X := by
        rw [mem_orderComplex_iff']
        refine ⟨by simp, fun p hp q hq => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        exacts [Or.inl le_rfl, hy.symm, hy, Or.inl le_rfl]
      obtain ⟨A, hA⟩ := FacetNerve.extend_to_facet _ hvy
      exact (mem_orderComplex_iff'.1 A.2.1).2 y (hA (by simp)) w (hdom A (hA (by simp)))
    -- a minimal element above `w`, or a maximal element below `w`, is a beat point
    rcases hcomp v (Or.inl le_rfl) with hvw | hwv
    · obtain ⟨m, ⟨hvm, hmw⟩, hmax⟩ := (toFinite {y | v ≤ y ∧ y < w}).exists_maximal
        ⟨v, le_rfl, lt_of_le_of_ne hvw (Ne.symm hne)⟩
      refine h m (Or.inr ⟨mem_univ m, w, ⟨mem_univ w, hmw⟩, fun y ⟨_, hy⟩ => ?_⟩)
      rcases hcomp y (Or.inr (hvm.trans hy.le)) with h' | h'
      · rcases h'.eq_or_lt with rfl | h'
        · exact le_rfl
        · exact (hy.not_ge (hmax ⟨hvm.trans hy.le, h'⟩ hy.le)).elim
      · exact h'
    · obtain ⟨m, ⟨hmv, hwm⟩, hmin⟩ := (toFinite {y | y ≤ v ∧ w < y}).exists_minimal
        ⟨v, le_rfl, lt_of_le_of_ne hwv hne⟩
      refine h m (Or.inl ⟨mem_univ m, w, ⟨mem_univ w, hwm⟩, fun y ⟨_, hy⟩ => ?_⟩)
      rcases hcomp y (Or.inl (hy.le.trans hmv)) with h' | h'
      · exact h'
      · rcases h'.eq_or_lt with rfl | h'
        · exact le_rfl
        · exact (hy.not_ge (hmin ⟨hy.le.trans hmv, h'⟩ hy.le)).elim

/-- **A finite `T₀` space is contractible if and only if its order complex is strongly
collapsible** (compare arXiv:0907.2954, Section 4). -/
theorem contractibleSpace_iff_isStronglyCollapsible [Finite X] [DecidableEq X] :
    ContractibleSpace X ↔
      (orderComplex X).toPreAbstractSimplicialComplex.IsStronglyCollapsible := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (contractible_iff_id_nullhomotopic X).1 h
    refine ⟨x, (orderComplex X).singleton_mem x, ?_⟩
    convert sameContiguityClass_orderComplexMap_of_homotopic hx using 1
    · exact (orderComplexMap_id (P := X)).symm
    · exact DFunLike.ext _ _ fun y => by simp [orderHomOfContinuous]
  · intro h
    obtain ⟨A, hA⟩ := exists_isCore (toFinite (univ : Set X))
    obtain ⟨e⟩ := hA.strongCollapsesTo.nonempty_homotopyEquiv
    have hmin : FacetNerve.IsMinimal (orderComplex A) := isMinimal_orderComplex_iff.2
      fun a ha => hA.not_isBeatPoint a (isBeatPoint_subtype.1 ha)
    let e' : X ≃ₕ A := (Homeomorph.Set.univ X).symm.toHomotopyEquiv.trans e
    have hcard : Nat.card A = 1 := by
      refine FacetNerve.card_one_of_minimal _ hmin ?_
      convert h.of_sameStrongHomotopyType (sameStrongHomotopyType_orderComplex e')
    obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.1 hcard
    have : ContractibleSpace A := contractibleSpace_of_comparable a fun y => Or.inl (ha y).le
    exact e'.contractibleSpace

end OrderComplex

/-! ### Barycentric subdivisions -/

section Subdivision

/-- **A finite complex is strongly collapsible if and only if its barycentric subdivision is**
(arXiv:0907.2954, Theorem 4.15). -/
theorem isStronglyCollapsible_barycentricSubdivision_iff {α : Type*} [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} (hK : K.faces.Finite) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsStronglyCollapsible ↔ K.IsStronglyCollapsible := by
  have := finite_face hK
  let _ : TopologicalSpace (Face K) := Topology.lowerSet (Face K)
  have : Topology.IsLowerSet (Face K) := ⟨rfl⟩
  exact (contractibleSpace_iff_isStronglyCollapsible (X := Face K)).symm.trans
    isStronglyCollapsible_iff_contractibleSpace_face.symm

/-- **A finite `T₀` space `X` is contractible if and only if its barycentric subdivision `𝒳(K(X))`
is contractible** (arXiv:0907.2954, Corollary 4.18). -/
theorem contractibleSpace_face_orderComplex_iff {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [Topology.IsLowerSet X] [Finite X]
    [TopologicalSpace (Face (orderComplex X).toPreAbstractSimplicialComplex)]
    [Topology.IsLowerSet (Face (orderComplex X).toPreAbstractSimplicialComplex)] :
    ContractibleSpace (Face (orderComplex X).toPreAbstractSimplicialComplex) ↔
      ContractibleSpace X := by
  classical
  have := finite_face (finite_faces_orderComplex (X := X))
  rw [← isStronglyCollapsible_iff_contractibleSpace_face,
    contractibleSpace_iff_isStronglyCollapsible]

end Subdivision

/-! ### Strong collapses -/

section StrongCollapses

/-- The removal of a beat point deletes a dominated vertex of the order complex. -/
theorem IsBeatPoint.deletes {X : Type*} [PartialOrder X] {S : Set X} {x : X}
    (h : IsBeatPoint S x) :
    FacetNerve.Deletes (fullSub (orderComplex X).toPreAbstractSimplicialComplex S)
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex (S \ {x})) := by
  classical
  obtain ⟨a, haS, hax, ha⟩ : ∃ a ∈ S, a ≠ x ∧ ∀ y ∈ S, y ≤ x ∨ x ≤ y → y ≤ a ∨ a ≤ y := by
    rcases h with ⟨-, a, ⟨haS, hax⟩, ha⟩ | ⟨-, a, ⟨haS, hxa⟩, ha⟩
    · refine ⟨a, haS, hax.ne, fun y hyS hy => ?_⟩
      rcases hy with hy | hy
      · rcases hy.eq_or_lt with rfl | hy
        · exact Or.inr hax.le
        · exact Or.inl (ha ⟨hyS, hy⟩)
      · exact Or.inr (hax.le.trans hy)
    · refine ⟨a, haS, hxa.ne', fun y hyS hy => ?_⟩
      rcases hy with hy | hy
      · exact Or.inl (hy.trans hxa.le)
      · rcases hy.eq_or_lt with rfl | hy
        · exact Or.inl hxa.le
        · exact Or.inr (ha ⟨hyS, hy⟩)
  refine ⟨x, a, mem_vertices.2 ⟨(orderComplex X).singleton_mem x, by simpa using h.mem⟩, hax,
    fun s hs hx => ?_, ?_⟩
  · obtain ⟨-, hch, hsS⟩ := mem_fullSub_orderComplex.1 hs
    refine mem_fullSub_orderComplex.2 ⟨Finset.insert_nonempty _ _, fun p hp q hq => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Or.inl le_rfl
      · exact (ha q (hsS q ‹_›) (hch q ‹_› x hx)).symm
      · exact ha p (hsS p ‹_›) (hch p ‹_› x hx)
      · exact hch p ‹_› q ‹_›
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      exacts [haS, hsS p hp]
  · rw [← deletion_fullSub]

/-- **A strong collapse `X ↘↘ Y` of finite spaces induces a strong collapse `K(X) ↘↘ K(Y)`**
(arXiv:0907.2954, Theorem 4.14 (a)). -/
theorem StrongCollapsesTo.strongCollapse {X : Type*} [PartialOrder X] {S T : Set X}
    (h : StrongCollapsesTo S T) :
    FacetNerve.StrongCollapse (fullSub (orderComplex X).toPreAbstractSimplicialComplex S)
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex T) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    exact ih.tail hx.deletes

/-- The deletion of a dominated vertex is a strong collapse of the spaces of faces. -/
theorem strongCollapsesTo_faces_of_deletes {α : Type*} {K L : PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) (h : FacetNerve.Deletes K L) : StrongCollapsesTo K.faces L.faces := by
  classical
  obtain ⟨v, w, -, hwv, hdom, rfl⟩ := h
  let _ : TopologicalSpace (Finset α) := Topology.lowerSet (Finset α)
  have : Topology.IsLowerSet (Finset α) := ⟨rfl⟩
  have hL : ∀ σ : Finset α, σ ∈ (K.deletion {v}).faces ↔ σ ∈ K.faces ∧ v ∉ σ := fun σ => by
    refine mem_deletion.trans ?_
    rw [Finset.singleton_subset_iff]
    rfl
  -- first add `w` to the faces that contain `v`, and then remove `v`
  let ψ : Finset α → Finset α := fun σ => if v ∈ σ then insert w σ else σ
  have hψ : ∀ σ ∈ K.faces, ψ σ ∈ K.faces := fun σ hσ => by
    by_cases hv : v ∈ σ
    · simp only [ψ, hv, ite_true]
      exact hdom σ hσ hv
    · simpa only [ψ, hv, ite_false] using hσ
  have hle : ∀ σ, σ ⊆ ψ σ := fun σ => by
    by_cases hv : v ∈ σ
    · simp only [ψ, hv, ite_true]
      exact Finset.subset_insert w σ
    · simp only [ψ, hv, ite_false]
      exact Finset.Subset.rfl
  have hmono : Monotone ψ := fun σ τ hστ => by
    by_cases hv : v ∈ σ
    · simp only [ψ, hv, hστ hv, ite_true]
      exact Finset.insert_subset_insert w hστ
    · simp only [ψ, hv, ite_false]
      exact hστ.trans (hle τ)
  have hne : ∀ σ ∈ K.faces, ((ψ σ).erase v).Nonempty := fun σ hσ => by
    by_cases hv : v ∈ σ
    · exact ⟨w, Finset.mem_erase.2 ⟨hwv, by simp [ψ, hv]⟩⟩
    · obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hσ).1
      exact ⟨x, Finset.mem_erase.2 ⟨fun e => hv (e ▸ hx), hle σ hx⟩⟩
  have hρ : ∀ σ ∈ K.faces, (ψ σ).erase v ∈ K.faces := fun σ hσ =>
    (K.isRelLowerSet_faces (hψ σ hσ)).2 (Finset.erase_subset _ _) (hne σ hσ)
  let g : C(K.faces, K.faces) := ⟨fun σ => ⟨ψ σ, hψ σ σ.2⟩,
    Topology.IsLowerSet.monotone_iff_continuous.1 fun σ τ hστ => hmono hστ⟩
  let r : C(K.faces, K.faces) := ⟨fun σ => ⟨(ψ σ).erase v, hρ σ σ.2⟩,
    Topology.IsLowerSet.monotone_iff_continuous.1 fun σ τ hστ =>
      Finset.erase_subset_erase v (hmono hστ)⟩
  have hfixψ : ∀ σ : Finset α, v ∉ σ → ψ σ = σ := fun σ hv => by simp only [ψ, hv, ite_false]
  refine (deformsOnto_iff_strongCollapsesTo hK).1
    (deformsOnto_of_homotopicRel (fun σ hσ => ((hL σ).1 hσ).1) r (fun σ => (hL _).2
      ⟨hρ σ σ.2, Finset.notMem_erase v _⟩) ?_)
  refine (homotopicRel_of_le (g := g) (fun σ => hle σ) fun σ hσ => Subtype.ext ?_).trans
    (homotopicRel_of_le (f := r) (g := g) (fun σ => Finset.erase_subset v _) fun σ hσ =>
      Subtype.ext ?_).symm
  · exact (hfixψ σ ((hL σ).1 hσ).2).symm
  · have hv := ((hL σ).1 hσ).2
    change (ψ σ).erase v = ψ σ
    rw [hfixψ σ hv, Finset.erase_eq_of_notMem hv]

/-- **A strong collapse `K ↘↘ L` of finite complexes induces a strong collapse `𝒳(K) ↘↘ 𝒳(L)`**
(arXiv:0907.2954, Theorem 4.14 (b)). -/
theorem strongCollapsesTo_faces_of_strongCollapse {α : Type*}
    {K L : PreAbstractSimplicialComplex α} (hK : K.faces.Finite)
    (h : FacetNerve.StrongCollapse K L) : StrongCollapsesTo K.faces L.faces := by
  suffices L.faces.Finite ∧ StrongCollapsesTo K.faces L.faces from this.2
  induction h with
  | refl => exact ⟨hK, .refl _⟩
  | tail _ hstep ih =>
    have h := strongCollapsesTo_faces_of_deletes ih.1 hstep
    exact ⟨ih.1.subset h.subset, ih.2.trans h⟩

end StrongCollapses

end TopComb.FiniteSpaces
