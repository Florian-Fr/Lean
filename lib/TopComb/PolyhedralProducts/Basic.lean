module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import TopComb.CohenMacaulay.Homology

/-!
# Polyhedral products

Let `K` be a simplicial complex on a set of vertices `ι` and let `(X i, A i)`, `i ∈ ι`, be a family
of pairs of spaces. The polyhedral product `(X, A)^K` is the subspace of the product of the `X i`
that consists of the points `x` such that the set of all `i` with `x i ∉ A i` is a face of `K` or
empty. It is the union of the products `∏_{i ∈ σ} X i × ∏_{i ∉ σ} A i` over the faces `σ` of `K` and
`σ = ∅`.

The complexes are Mathlib's `PreAbstractSimplicialComplex`: elements of `ι` that are not vertices of
`K` ("ghost vertices") are permitted, and the empty complex `⊥` corresponds to `{∅}`, with
`(X, A)^⊥ = ∏ A i`.

## Main definitions and statements

* `TopComb.PolyhedralProducts.polyhedralProduct K A`: the polyhedral product `(X, A)^K`.
* `polyhedralProduct_mono`, `map`, `map_comp`: it is a functor in `K` and in the pairs.
* `homotopic_map`, `homotopyEquivOfPairs`: homotopic maps of pairs induce homotopic maps, and
  homotopy equivalences of pairs induce homotopy equivalences.
* `joinHomeomorph`: `(X, A)^(K * L) ≅ (X, A)^K × (X, A)^L`.
* `restrictMap`, `extendMap`, `restrictMap_extendMap`: for a set `s` of vertices, the polyhedral
  product of the full subcomplex `K_s` is a retract of `(X, A)^K`, if the `A i` are nonempty.
* `polyhedralProduct_top`, `mem_polyhedralProduct_simplexBoundary`: the simplex and its boundary.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Section 4.2.
* A. Bahri, M. Bendersky, F. R. Cohen, S. Gitler, *The polyhedral product functor: a method of
  decomposition for moment-angle complexes, arrangements and related spaces*, arXiv:0711.4689.
-/

@[expose] public section

open Set Topology PreAbstractSimplicialComplex

namespace TopComb.PolyhedralProducts

variable {ι : Type*} {X Y Z : ι → Type*}

/-- **The polyhedral product** `(X, A)^K` of a family of pairs `(X i, A i)`: the points `x` of the
product of the `X i` for which there is a face `σ` of `K`, or `σ = ∅`, with `x i ∈ A i` for all
`i ∉ σ`. -/
def polyhedralProduct (K : PreAbstractSimplicialComplex ι) (A : ∀ i, Set (X i)) :
    Set (∀ i, X i) :=
  {x | ∃ σ ∈ augFaces K, ∀ i ∉ σ, x i ∈ A i}

variable {K L : PreAbstractSimplicialComplex ι} {A A' : ∀ i, Set (X i)} {B : ∀ i, Set (Y i)}
  {C : ∀ i, Set (Z i)}

theorem mem_polyhedralProduct {x : ∀ i, X i} :
    x ∈ polyhedralProduct K A ↔ ∃ σ ∈ augFaces K, ∀ i ∉ σ, x i ∈ A i := Iff.rfl

/-- A point lies in the polyhedral product if and only if the set of the coordinates outside `A` is
a face or empty. -/
theorem mem_polyhedralProduct_iff_exists_coe_eq {x : ∀ i, X i} :
    x ∈ polyhedralProduct K A ↔ ∃ σ ∈ augFaces K, (σ : Set ι) = {i | x i ∉ A i} := by
  classical
  constructor
  · rintro ⟨σ, hσ, h⟩
    refine ⟨{i ∈ σ | x i ∉ A i}, augFaces_down σ hσ _ (Finset.filter_subset _ _), ?_⟩
    ext i
    simp only [Finset.coe_filter, mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun hi => by_contra fun h' => hi (h i h')
  · rintro ⟨σ, hσ, h⟩
    refine ⟨σ, hσ, fun i hi => by_contra fun h' => hi ?_⟩
    rw [← Finset.mem_coe, h]
    exact h'

/-- For finitely many vertices, a point lies in the polyhedral product if and only if the set of the
coordinates outside `A` is a face or empty. -/
theorem mem_polyhedralProduct_iff_filter [Fintype ι] {x : ∀ i, X i}
    [DecidablePred fun i => x i ∉ A i] :
    x ∈ polyhedralProduct K A ↔ Finset.univ.filter (fun i => x i ∉ A i) ∈ augFaces K := by
  rw [mem_polyhedralProduct_iff_exists_coe_eq]
  constructor
  · rintro ⟨σ, hσ, h⟩
    convert hσ
    ext i
    rw [← Finset.mem_coe (s := σ), h]
    simp
  · exact fun h => ⟨_, h, by ext; simp⟩

/-- The polyhedral product is the union of the products `∏_{i ∈ σ} X i × ∏_{i ∉ σ} A i`. -/
theorem polyhedralProduct_eq_biUnion :
    polyhedralProduct K A = ⋃ σ ∈ augFaces K, {x | ∀ i ∉ σ, x i ∈ A i} := by
  ext x
  simp [polyhedralProduct]

/-! ### Functoriality -/

/-- The polyhedral product is monotone in the complex and in the subspaces. -/
theorem polyhedralProduct_mono (hK : K ≤ L) (hA : ∀ i, A i ⊆ A' i) :
    polyhedralProduct K A ⊆ polyhedralProduct L A' := by
  rintro x ⟨σ, hσ, h⟩
  exact ⟨σ, augFaces_mono hK hσ, fun i hi => hA i (h i hi)⟩

theorem mapsTo_polyhedralProduct {f : ∀ i, X i → Y i} (hf : ∀ i, MapsTo (f i) (A i) (B i)) :
    MapsTo (fun x i => f i (x i)) (polyhedralProduct K A) (polyhedralProduct K B) := by
  rintro x ⟨σ, hσ, h⟩
  exact ⟨σ, hσ, fun i hi => hf i (h i hi)⟩

/-- For maps with `(f i)⁻¹(B i) = A i`, the polyhedral product is a preimage. -/
theorem polyhedralProduct_preimage {f : ∀ i, X i → Y i} (hf : ∀ i x, f i x ∈ B i ↔ x ∈ A i) :
    (fun (x : ∀ i, X i) i => f i (x i)) ⁻¹' polyhedralProduct K B = polyhedralProduct K A := by
  ext x
  simp only [mem_preimage, mem_polyhedralProduct, hf]

section Topology

variable [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] [∀ i, TopologicalSpace (Z i)]

variable (K) in
/-- **The map of polyhedral products induced by maps of pairs** `f i : (X i, A i) → (Y i, B i)`. -/
def map (f : ∀ i, C(X i, Y i)) (hf : ∀ i, MapsTo (f i) (A i) (B i)) :
    C(polyhedralProduct K A, polyhedralProduct K B) :=
  ⟨fun x => ⟨fun i => f i (x.1 i), mapsTo_polyhedralProduct hf x.2⟩,
    (continuous_pi fun i => (f i).continuous.comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _⟩

@[simp]
theorem map_apply (f : ∀ i, C(X i, Y i)) (hf : ∀ i, MapsTo (f i) (A i) (B i))
    (x : polyhedralProduct K A) (i : ι) : (map K f hf x).1 i = f i (x.1 i) := rfl

@[simp]
theorem map_id : map K (fun i => .id (X i)) (fun i => mapsTo_id (A i)) = .id _ := rfl

theorem map_comp (f : ∀ i, C(X i, Y i)) (hf : ∀ i, MapsTo (f i) (A i) (B i))
    (g : ∀ i, C(Y i, Z i)) (hg : ∀ i, MapsTo (g i) (B i) (C i)) :
    (map K g hg).comp (map K f hf) =
      map K (fun i => (g i).comp (f i)) (fun i => (hg i).comp (hf i)) := rfl

/-- The maps induced by maps of pairs are compatible with the inclusions of complexes. -/
theorem map_comp_inclusion (hK : K ≤ L) (f : ∀ i, C(X i, Y i))
    (hf : ∀ i, MapsTo (f i) (A i) (B i)) :
    (map L f hf).comp (ContinuousMap.inclusion (polyhedralProduct_mono hK fun _ => subset_rfl)) =
      (ContinuousMap.inclusion (polyhedralProduct_mono hK fun _ => subset_rfl)).comp
        (map K f hf) := rfl

/-- **Homotopic maps of pairs induce homotopic maps of polyhedral products.** The homotopies are
homotopies of maps of pairs. -/
theorem homotopic_map {f g : ∀ i, C(X i, Y i)} (hf : ∀ i, MapsTo (f i) (A i) (B i))
    (hg : ∀ i, MapsTo (g i) (A i) (B i))
    (h : ∀ i, (f i).HomotopicWith (g i) fun u => MapsTo u (A i) (B i)) :
    (map K f hf).Homotopic (map K g hg) := by
  have H := fun i => (h i).some
  refine ⟨⟨⟨fun p => ⟨fun i => H i (p.1, p.2.1 i),
    mapsTo_polyhedralProduct (f := fun i x => H i (p.1, x))
      (fun i => (H i).prop p.1) p.2.2⟩, (continuous_pi fun i => (H i).continuous.comp
        (continuous_fst.prodMk ((continuous_apply i).comp
          (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩, fun x => ?_, fun x => ?_⟩⟩
  · exact Subtype.ext (funext fun i => (H i).apply_zero _)
  · exact Subtype.ext (funext fun i => (H i).apply_one _)

/-- **Homotopy equivalences of pairs induce homotopy equivalences of polyhedral products**: here
`f i : (X i, A i) → (Y i, B i)` and `g i : (Y i, B i) → (X i, A i)` are maps of pairs whose
compositions are homotopic to the identities through maps of pairs. -/
def homotopyEquivOfPairs {f : ∀ i, C(X i, Y i)} {g : ∀ i, C(Y i, X i)}
    (hf : ∀ i, MapsTo (f i) (A i) (B i)) (hg : ∀ i, MapsTo (g i) (B i) (A i))
    (h₁ : ∀ i, ((g i).comp (f i)).HomotopicWith (.id _) fun u => MapsTo u (A i) (A i))
    (h₂ : ∀ i, ((f i).comp (g i)).HomotopicWith (.id _) fun u => MapsTo u (B i) (B i)) :
    ContinuousMap.HomotopyEquiv (polyhedralProduct K A) (polyhedralProduct K B) where
  toFun := map K f hf
  invFun := map K g hg
  left_inv := homotopic_map (f := fun i => (g i).comp (f i)) (g := fun i => .id (X i))
    (fun i => (hg i).comp (hf i)) (fun _ => mapsTo_id _) h₁
  right_inv := homotopic_map (f := fun i => (f i).comp (g i)) (g := fun i => .id (Y i))
    (fun i => (hf i).comp (hg i)) (fun _ => mapsTo_id _) h₂

/-- Homeomorphisms of pairs induce a homeomorphism of polyhedral products. -/
def mapHomeomorph (K : PreAbstractSimplicialComplex ι) (e : ∀ i, X i ≃ₜ Y i)
    (he : ∀ i x, e i x ∈ B i ↔ x ∈ A i) :
    polyhedralProduct K A ≃ₜ polyhedralProduct K B :=
  (Homeomorph.piCongrRight e).subtype fun x => by
    rw [← polyhedralProduct_preimage (K := K) (f := fun i => e i) he]
    rfl

theorem isClosed_polyhedralProduct [Finite ι] (hA : ∀ i, IsClosed (A i)) :
    IsClosed (polyhedralProduct K A) := by
  rw [polyhedralProduct_eq_biUnion]
  refine (toFinite _).isClosed_biUnion fun σ _ => ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => (hA i).preimage (continuous_apply i)

theorem isOpen_polyhedralProduct [Finite ι] (hA : ∀ i, IsOpen (A i)) :
    IsOpen (polyhedralProduct K A) := by
  rw [polyhedralProduct_eq_biUnion]
  refine isOpen_biUnion fun σ _ => ?_
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    (hA i).preimage (continuous_apply i)

theorem compactSpace_polyhedralProduct [Finite ι] [∀ i, CompactSpace (X i)]
    (hA : ∀ i, IsClosed (A i)) : CompactSpace (polyhedralProduct K A) :=
  isCompact_iff_compactSpace.mp (isClosed_polyhedralProduct hA).isCompact

/-! ### Relabelling and joins -/

/-- A bijection of the vertices induces a homeomorphism of polyhedral products. -/
def relabelHomeomorph {κ : Type*} [DecidableEq κ] (K : PreAbstractSimplicialComplex ι) (e : ι ≃ κ)
    {X : κ → Type*} [∀ i, TopologicalSpace (X i)] (A : ∀ i, Set (X i)) :
    polyhedralProduct K (fun i => A (e i)) ≃ₜ polyhedralProduct (K.map e) A :=
  (Homeomorph.piCongrLeft (Y := X) e).subtype fun x => by
    have hx : ∀ i, Homeomorph.piCongrLeft (Y := X) e x (e i) = x i := fun i =>
      Equiv.piCongrLeft_apply_apply X e x i
    constructor
    · rintro ⟨σ, hσ, h⟩
      refine ⟨σ.image e, hσ.imp (fun h' => by rw [h', Finset.image_empty])
        fun h' => ⟨σ, h', rfl⟩, fun k hk => ?_⟩
      obtain ⟨i, rfl⟩ := e.surjective k
      rw [hx]
      exact h i fun hi => hk (Finset.mem_image_of_mem e hi)
    · rintro ⟨τ, hτ, h⟩
      obtain ⟨σ, hσ, rfl⟩ : ∃ σ ∈ augFaces K, σ.image e = τ := by
        rcases hτ with rfl | ⟨σ, hσ, rfl⟩
        exacts [⟨∅, .inl rfl, Finset.image_empty e⟩, ⟨σ, .inr hσ, rfl⟩]
      refine ⟨σ, hσ, fun i hi => ?_⟩
      rw [← hx i]
      exact h _ fun h' => hi (by simpa using h')

/-- A point of the product over the disjoint union of two vertex sets lies in the polyhedral product
of the join if and only if its two parts lie in the polyhedral products. -/
theorem mem_polyhedralProduct_join {α β : Type*} {X : α ⊕ β → Type*} {A : ∀ i, Set (X i)}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {x : ∀ i, X i} :
    x ∈ polyhedralProduct (PreAbstractSimplicialComplex.join K L) A ↔
      (fun i => x (.inl i)) ∈ polyhedralProduct K (fun i => A (.inl i)) ∧
        (fun i => x (.inr i)) ∈ polyhedralProduct L (fun i => A (.inr i)) := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    have h' : (σ.toLeft = ∅ ∨ σ.toLeft ∈ K) ∧ (σ.toRight = ∅ ∨ σ.toRight ∈ L) := by
      rcases hσ with rfl | hσ
      exacts [⟨.inl rfl, .inl rfl⟩, (mem_join_iff.mp hσ).2]
    exact ⟨⟨_, h'.1, fun i hi => h _ (by simpa using hi)⟩,
      ⟨_, h'.2, fun i hi => h _ (by simpa using hi)⟩⟩
  · rintro ⟨⟨s, hs, h₁⟩, t, ht, h₂⟩
    refine ⟨s.disjSum t, ?_, ?_⟩
    · rcases (s.disjSum t).eq_empty_or_nonempty with h | h
      · exact .inl h
      · refine .inr (mem_join_iff.mpr ⟨h, ?_, ?_⟩)
        · rwa [Finset.toLeft_disjSum]
        · rwa [Finset.toRight_disjSum]
    · rintro (i | i) hi
      · exact h₁ i (by simpa using hi)
      · exact h₂ i (by simpa using hi)

/-- **The polyhedral product of a join is the product of the polyhedral products**:
`(X, A)^(K * L) ≅ (X, A)^K × (X, A)^L`. -/
def joinHomeomorph {α β : Type*} {X : α ⊕ β → Type*} [∀ i, TopologicalSpace (X i)]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (A : ∀ i, Set (X i)) :
    polyhedralProduct (PreAbstractSimplicialComplex.join K L) A ≃ₜ
      polyhedralProduct K (fun i => A (.inl i)) × polyhedralProduct L (fun i => A (.inr i)) where
  toFun x := (⟨_, (mem_polyhedralProduct_join.mp x.2).1⟩,
    ⟨_, (mem_polyhedralProduct_join.mp x.2).2⟩)
  invFun p := ⟨fun i => Sum.rec p.1.1 p.2.1 i, mem_polyhedralProduct_join.mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv x := Subtype.ext (funext fun i => by cases i <;> rfl)
  right_inv p := rfl
  continuous_toFun :=
    ((continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    cases i
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)

/-! ### Full subcomplexes -/

omit [∀ i, TopologicalSpace (X i)] in
theorem restrict_mem_polyhedralProduct {x : ∀ i, X i} (hx : x ∈ polyhedralProduct K A)
    (s : Set ι) : (fun i : s => x i) ∈ polyhedralProduct (K.restrict s) (fun i : s => A i) := by
  classical
  obtain ⟨σ, hσ, h⟩ := hx
  refine ⟨σ.subtype (· ∈ s), ?_, fun i hi => h _ (by simpa using hi)⟩
  rcases (σ.subtype (· ∈ s)).eq_empty_or_nonempty with h' | h'
  · exact .inl h'
  · refine .inr ((mem_restrict_iff_map _ _ _).mpr ?_)
    refine (mem_augFaces_of_nonempty (h'.map)).mp (augFaces_down σ hσ _ ?_)
    rw [Finset.subtype_map]
    exact Finset.filter_subset _ _

/-- The projection of `(X, A)^K` to the polyhedral product of the full subcomplex `K_s`. -/
def restrictMap (K : PreAbstractSimplicialComplex ι) (A : ∀ i, Set (X i)) (s : Set ι) :
    C(polyhedralProduct K A, polyhedralProduct (K.restrict s) (fun i : s => A i)) :=
  ⟨fun x => ⟨fun i => x.1 i, restrict_mem_polyhedralProduct x.2 s⟩,
    (continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val).subtype_mk _⟩

omit [∀ i, TopologicalSpace (X i)] in
open Classical in
theorem extend_mem_polyhedralProduct {s : Set ι} {x : ∀ i : s, X i}
    (hx : x ∈ polyhedralProduct (K.restrict s) (fun i : s => A i)) {a : ∀ i, X i}
    (ha : ∀ i ∉ s, a i ∈ A i) :
    (fun i => if h : i ∈ s then x ⟨i, h⟩ else a i) ∈ polyhedralProduct K A := by
  obtain ⟨σ, hσ, h⟩ := hx
  refine ⟨σ.map (Function.Embedding.subtype (· ∈ s)), hσ.imp (fun h' => by rw [h',
    Finset.map_empty]) (mem_restrict_iff_map _ _ _).mp, fun i hi => ?_⟩
  by_cases his : i ∈ s
  · simp only [his, dite_true]
    exact h ⟨i, his⟩ fun h' => hi (Finset.mem_map_of_mem _ h')
  · simp only [his, dite_false]
    exact ha i his

open Classical in
/-- The inclusion of the polyhedral product of the full subcomplex `K_s` into `(X, A)^K`, for points
`a i ∈ A i`, `i ∉ s`. -/
noncomputable def extendMap (K : PreAbstractSimplicialComplex ι) (A : ∀ i, Set (X i)) (s : Set ι)
    (a : ∀ i, X i) (ha : ∀ i ∉ s, a i ∈ A i) :
    C(polyhedralProduct (K.restrict s) (fun i : s => A i), polyhedralProduct K A) :=
  ⟨fun x => ⟨fun i => if h : i ∈ s then x.1 ⟨i, h⟩ else a i, extend_mem_polyhedralProduct x.2 ha⟩,
    Continuous.subtype_mk (continuous_pi fun i => by
      by_cases h : i ∈ s
      · simp only [h, dite_true]
        exact (continuous_apply _).comp continuous_subtype_val
      · simp only [h, dite_false]
        exact continuous_const) _⟩

/-- **The polyhedral product of a full subcomplex is a retract of the polyhedral product**
(see G. Denham, A. Suciu, *Moment-angle complexes, monomial ideals, and Massey products*,
arXiv:math/0512497). -/
@[simp]
theorem restrictMap_extendMap (s : Set ι) (a : ∀ i, X i) (ha : ∀ i ∉ s, a i ∈ A i) :
    (restrictMap K A s).comp (extendMap K A s a ha) = .id _ := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun i => ?_)
  exact dite_eq_left i.2

/-! ### The simplex and its boundary -/

omit [∀ i, TopologicalSpace (X i)] in
/-- The polyhedral product of the full simplex is the product of the spaces `X i`. -/
@[simp]
theorem polyhedralProduct_top [Finite ι] : polyhedralProduct ⊤ A = univ := by
  have := Fintype.ofFinite ι
  refine eq_univ_of_forall fun x => ⟨Finset.univ, ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
  exact Finset.univ.eq_empty_or_nonempty

omit [∀ i, TopologicalSpace (X i)] in
/-- The polyhedral product of the empty complex is the product of the subspaces `A i`. -/
@[simp]
theorem polyhedralProduct_bot : polyhedralProduct ⊥ A = pi univ A := by
  ext x
  constructor
  · rintro ⟨σ, rfl | hσ, h⟩ i -
    · exact h i (Finset.notMem_empty i)
    · exact absurd hσ (Set.notMem_empty σ)
  · exact fun h => ⟨∅, .inl rfl, fun i _ => h i (mem_univ i)⟩

omit [∀ i, TopologicalSpace (X i)] in
/-- The polyhedral product of the boundary of the simplex with the vertex set `ι` consists of the
points with at least one coordinate in `A i`. -/
theorem mem_polyhedralProduct_simplexBoundary [Fintype ι] [Nonempty ι] {x : ∀ i, X i} :
    x ∈ polyhedralProduct (simplexBoundary Finset.univ) A ↔ ∃ i, x i ∈ A i := by
  classical
  constructor
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨i, hi⟩ : ∃ i, i ∉ σ := by
      by_contra! h'
      have h'' : σ = Finset.univ := Finset.eq_univ_of_forall h'
      subst h''
      rcases hσ with hσ | hσ
      · exact Finset.univ_nonempty.ne_empty hσ
      · exact self_notMem_simplexBoundary hσ
    exact ⟨i, h i hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨Finset.univ.erase i, ?_, fun j hj => ?_⟩
    · refine (Finset.univ.erase i).eq_empty_or_nonempty.imp id fun h => ?_
      exact mem_simplexBoundary.mpr ⟨h, Finset.erase_ssubset (Finset.mem_univ i)⟩
    · obtain rfl : j = i := by simpa using hj
      exact hi

end Topology

end TopComb.PolyhedralProducts
