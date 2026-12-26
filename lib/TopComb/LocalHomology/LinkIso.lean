module

public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TopComb.LocalHomology.Line
public import TopComb.LocalHomology.VertexStar

/-!
# The local homology of a polyhedron is the homology of the links

Let `K` be a simplicial complex on a finite set of vertices, let `x` be a point of the polyhedron
`|K|`, and let `σ` be the carrier of `x`, the face that contains `x` in its relative interior. Then

`H_i(|K|, |K| ∖ {x}) ≅ H̃_{i - |σ|}(|link K σ|)`,

where `|σ|` is the number of vertices of `σ`. In terms of dimensions, `i - |σ| = i - dim σ - 1`. For
`i = |σ| - 1 = dim σ` the right-hand side is `H̃_{-1}`, that is, the coefficients if the link is
empty and zero otherwise.

* `TopComb.LocalHomology.nonempty_iso_link`: the isomorphism for `i ≥ |σ|`.
* `TopComb.LocalHomology.nonempty_iso_of_link_eq_bot`,
  `TopComb.LocalHomology.isZero_of_link_ne_bot`: the degree `|σ| - 1`.
* `TopComb.LocalHomology.isZero_of_lt`: the degrees below `|σ| - 1`.

The proof is by induction on the number of vertices of `σ`. The open star of a vertex `v` is
contractible, and without `v` it is `|link K v| × ℝ`. This gives the theorem at the vertices. If `σ`
has further vertices, a neighbourhood of `x` is `|link K v| × ℝ`, and the local homology of a
product with a line is known (`TopComb.LocalHomology.isoProdReal`).

The coefficients are an object of an abelian category with coproducts. The result is due to
J. Munkres, *Topological results in combinatorics*, Michigan Math. J. 31 (1984), 113–128.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti PreAbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex

universe w v' u

namespace TopComb.LocalHomology

variable {A : Type u} [Category.{v'} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {ι : Type w} [Fintype ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v : ι}

/-! ### The local homology at a vertex -/

/-- The open star of a vertex. -/
abbrev OpenStar (K : PreAbstractSimplicialComplex ι) (v : ι) : Type w :=
  {x : coordSpace K // 0 < x.1 v}

/-- The vertex as a point of its open star. -/
def starVertex (hv : {v} ∈ K) : OpenStar K v := ⟨vertexPoint hv, by simp [vertexPoint]⟩

theorem eq_starVertex_iff (hv : {v} ∈ K) (x : OpenStar K v) : x = starVertex hv ↔ x.1.1 v = 1 := by
  rw [eq_one_iff, Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-- The open star without the vertex is the product of the link and a line. -/
def puncturedStarHomeomorph (hv : {v} ∈ K) :
    ({starVertex hv}ᶜ : Set (OpenStar K v)) ≃ₜ coordSpace (link K {v}) × ℝ :=
  Homeomorph.trans
    { toFun := fun x => ⟨x.1.1, x.1.2, (coord_le_one x.1.1 v).lt_of_ne
        fun h => x.2 ((eq_starVertex_iff hv x.1).mpr h)⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h =>
        x.2.2.ne ((eq_starVertex_iff hv ⟨x.1, x.2.1⟩).mp h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
    (starHomeomorph K v).symm

/-- The product of a space with a line is homotopy equivalent to the space. -/
def prodRealHomotopyEquiv (Y : Type w) [TopologicalSpace Y] :
    ContinuousMap.HomotopyEquiv (Y × ℝ) Y where
  toFun := ⟨Prod.fst, continuous_fst⟩
  invFun := ⟨fun y => (y, 0), by fun_prop⟩
  left_inv := ⟨
    { toFun := fun q => (q.2.1, (q.1 : ℝ) * q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

/-- The pair of the open star and the complement of the vertex. -/
abbrev starPair (hv : {v} ∈ K) : TopPair.{w} :=
  TopPair.ofSubset ({starVertex hv}ᶜ : Set (TopCat.of (OpenStar K v)))

theorem contractibleSpace_starPair_fst (hv : {v} ∈ K) : ContractibleSpace (starPair hv).fst :=
  contractibleSpace_openStar hv

/-- The local homology at a vertex is that of its open star. -/
def isoStar (hv : {v} ∈ K) (k : ℕ) :
    localHomology R {starVertex hv} k ≅ localHomology R {vertexPoint hv} k :=
  localHomologyIsoOfIsOpenEmbedding R (N := coordSpace K) (j := fun x : OpenStar K v => x.1)
    (IsOpen.isOpenEmbedding_subtypeVal (s := {x : coordSpace K | 0 < x.1 v})
      (isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)))
    (starVertex hv) k

/-- **The local homology at a vertex** `v` is the reduced homology of the link of `v`. -/
def isoVertex (hv : {v} ∈ K) (k : ℕ) :
    localHomology R {vertexPoint hv} (k + 1) ≅
      (reducedSingularHomologyFunctor R k).obj (TopCat.of (coordSpace (link K {v}))) :=
  haveI := contractibleSpace_starPair_fst hv
  (isoStar R hv (k + 1)).symm ≪≫ asIso ((starPair hv).reducedSingularHomologyδ R k) ≪≫
    ((puncturedStarHomeomorph hv).toHomotopyEquiv.trans
      (prodRealHomotopyEquiv _)).reducedSingularHomologyIso R k

theorem isZero_vertex (hv : {v} ∈ K) (h : link K {v} ≠ ⊥) :
    IsZero (localHomology R {vertexPoint hv} 0) := by
  have := contractibleSpace_starPair_fst hv
  have : Nonempty (starPair hv).snd := by
    obtain ⟨τ, hτ⟩ : ∃ τ, τ ∈ link K {v} := by
      by_contra! H
      exact h (SetLike.ext fun s => iff_of_false (H s) fun h => h)
    have hne := ((link K {v}).isRelLowerSet_faces hτ).1
    obtain ⟨w, hw⟩ := hne
    exact ⟨(puncturedStarHomeomorph hv).symm (vertexPoint (v := w)
      (((link K {v}).isRelLowerSet_faces hτ).2 (Finset.singleton_subset_iff.mpr hw)
        (Finset.singleton_nonempty w)), 0)⟩
  exact (TopPair.isZero_singularHomology_zero (starPair hv) R).of_iso (isoStar R hv 0).symm

theorem isIso_augmentation (X : Type w) [TopologicalSpace X] (h : ContractibleSpace X) :
    IsIso ((TopCat.of X).singularHomology₀ε R) := by
  have : PathConnectedSpace (TopCat.of X) := inferInstanceAs (PathConnectedSpace X)
  infer_instance

/-- If the vertex is isolated, the local homology in degree `0` is the group of the
coefficients. -/
def isoVertexZero (hv : {v} ∈ K) (h : link K {v} = ⊥) :
    localHomology R {vertexPoint hv} 0 ≅ R :=
  haveI := contractibleSpace_starPair_fst hv
  haveI : IsEmpty (starPair hv).snd :=
    ⟨fun x => by
      have h1 := (puncturedStarHomeomorph hv x).1.2.2.2
      exact (SetLike.ext_iff.mp h _).mp h1⟩
  (isoStar R hv 0).symm ≪≫ (asIso ((starPair hv).singularHomologyπ R 0)).symm ≪≫
    @asIso _ _ _ _ _ (isIso_augmentation R (OpenStar K v) (contractibleSpace_openStar hv))

/-! ### Reduction to the link of a vertex -/

/-- If the carrier of `x` contains the vertex `v` and a further vertex, the local homology of `|K|`
at `x` is the local homology of the link of `v`, in the degree lowered by one, at the projection of
`x` to the link. -/
theorem exists_iso_link_vertex (x : coordSpace K) (hv : v ∈ carrier x.1) (hne : carrier x.1 ≠ {v}) :
    ∃ y : coordSpace (link K {v}), carrier y.1 = (carrier x.1).erase v ∧
      IsZero (localHomology R {x} 0) ∧
      ∀ k, Nonempty (localHomology R {x} (k + 1) ≅ localHomology R {y} k) := by
  have h0 : 0 < x.1 v := (x.2.1 v).lt_of_ne (mem_carrier.mp hv).symm
  have h1 : x.1 v < 1 := (lt_one_iff x v).mpr hne
  obtain ⟨⟨y, r⟩, hy⟩ := (starHomeomorph K v).surjective ⟨x, h0, h1⟩
  have hx : (starHomeomorph K v (y, r)).1 = x := congrArg Subtype.val hy
  have hc := carrier_starHomeomorph (K := K) (v := v) (y, r)
  rw [hx] at hc
  have e (k : ℕ) : localHomology R {(y, r)} k ≅ localHomology R {x} k :=
    localHomologyIsoOfIsOpenEmbedding R (isOpenEmbedding_starHomeomorph K v) (y, r) k ≪≫
      isoOfEq R (congrArg singleton hx) k
  refine ⟨y, ?_, (isZero_prod_real_zero R y r).of_iso (e 0).symm,
    fun k => ⟨(e (k + 1)).symm ≪≫ isoProdReal R y r k⟩⟩
  rw [hc, Finset.erase_insert]
  rw [mem_carrier, not_not]
  exact coord_eq_zero_of_link y

/-! ### The local homology at an arbitrary point -/

/-- The local homology groups of a polyhedron, in coordinates. -/
theorem coord_main (n : ℕ) : ∀ {K : PreAbstractSimplicialComplex ι} (x : coordSpace K),
    (carrier x.1).card = n + 1 →
    (∀ k < n, IsZero (localHomology R {x} k)) ∧
    (link K (carrier x.1) ≠ ⊥ → IsZero (localHomology R {x} n)) ∧
    (link K (carrier x.1) = ⊥ → Nonempty (localHomology R {x} n ≅ R)) ∧
    ∀ k, Nonempty (localHomology R {x} (k + (n + 1)) ≅
      (reducedSingularHomologyFunctor R k).obj
        (TopCat.of (coordSpace (link K (carrier x.1))))) := by
  induction n with
  | zero =>
    intro K x hx
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hx
    have hvK : {v} ∈ K := hv ▸ x.2.2.2
    obtain rfl : x = vertexPoint hvK := by
      refine Subtype.ext ((eq_one_iff x v).mp ?_)
      by_contra h
      exact (lt_one_iff x v).mp ((coord_le_one x v).lt_of_ne h) hv
    rw [hv]
    exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), isZero_vertex R hvK,
      fun h => ⟨isoVertexZero R hvK h⟩, fun k => ⟨isoVertex R hvK k⟩⟩
  | succ n ih =>
    intro K x hx
    obtain ⟨v, hv⟩ : (carrier x.1).Nonempty := carrier_nonempty x
    have hne : carrier x.1 ≠ {v} := fun h => by
      rw [h, Finset.card_singleton] at hx
      omega
    obtain ⟨y, hy, h0, hk⟩ := exists_iso_link_vertex R x hv hne
    obtain ⟨h1, h2, h3, h4⟩ := ih y (by rw [hy, Finset.card_erase_of_mem hv, hx]; rfl)
    rw [hy, link_link_singleton_erase hv] at h2 h3 h4
    refine ⟨fun k hkn => ?_, fun h => ?_, fun h => ?_, fun k => ?_⟩
    · cases k with
      | zero => exact h0
      | succ k => exact (hk k).elim fun e => (h1 k (by omega)).of_iso e
    · exact (hk n).elim fun e => (h2 h).of_iso e
    · exact (hk n).elim fun e => (h3 h).elim fun e' => ⟨e ≪≫ e'⟩
    · exact (hk (k + (n + 1))).elim fun e => (h4 k).elim fun e' => ⟨e ≪≫ e'⟩

omit [Fintype ι] [DecidableEq ι] in
theorem carrier_card_pos (x : Nerve.Poly K) : 0 < x.1.1.support.card :=
  (K.isRelLowerSet_faces x.2).1.card_pos

/-- **The local homology of a polyhedron.** Let `σ` be the carrier of a point `x` of `|K|`. Then
`H_{k + |σ|}(|K|, |K| ∖ {x}) ≅ H̃_k(|link K σ|)`. -/
theorem nonempty_iso_link (x : Nerve.Poly K) (k : ℕ) :
    Nonempty (localHomology R {x} (k + x.1.1.support.card) ≅
      (reducedSingularHomologyFunctor R k).obj
        (TopCat.of (Nerve.Poly (link K x.1.1.support)))) := by
  have hpos := carrier_card_pos x
  have h := coord_main R (x.1.1.support.card - 1) (polyHomeomorphCoordSpace K x)
    (by rw [carrier_polyHomeomorphCoordSpace]; omega)
  rw [carrier_polyHomeomorphCoordSpace, Nat.sub_add_cancel hpos] at h
  exact (h.2.2.2 k).elim fun e => ⟨isoOfHomeomorph R (polyHomeomorphCoordSpace K) x _ ≪≫ e ≪≫
    ((polyHomeomorphCoordSpace _).symm.toHomotopyEquiv).reducedSingularHomologyIso R k⟩

/-- The local homology at `x` vanishes below the dimension of the carrier of `x`. -/
theorem isZero_of_lt (x : Nerve.Poly K) {k : ℕ} (hk : k + 1 < x.1.1.support.card) :
    IsZero (localHomology R {x} k) := by
  have h := coord_main R (x.1.1.support.card - 1) (polyHomeomorphCoordSpace K x)
    (by rw [carrier_polyHomeomorphCoordSpace]; omega)
  exact (h.1 k (by omega)).of_iso (isoOfHomeomorph R (polyHomeomorphCoordSpace K) x _)

/-- The local homology at `x` vanishes in the dimension of the carrier of `x`, if this face is not a
facet. -/
theorem isZero_of_link_ne_bot (x : Nerve.Poly K) (h : link K x.1.1.support ≠ ⊥) {k : ℕ}
    (hk : k + 1 = x.1.1.support.card) : IsZero (localHomology R {x} k) := by
  have h' := coord_main R k (polyHomeomorphCoordSpace K x)
    (by rw [carrier_polyHomeomorphCoordSpace]; omega)
  rw [carrier_polyHomeomorphCoordSpace] at h'
  exact (h'.2.1 h).of_iso (isoOfHomeomorph R (polyHomeomorphCoordSpace K) x _)

/-- If the carrier of `x` is a facet, the local homology at `x` in the dimension of this facet is
the group of the coefficients. -/
theorem nonempty_iso_of_link_eq_bot (x : Nerve.Poly K) (h : link K x.1.1.support = ⊥) {k : ℕ}
    (hk : k + 1 = x.1.1.support.card) : Nonempty (localHomology R {x} k ≅ R) := by
  have h' := coord_main R k (polyHomeomorphCoordSpace K x)
    (by rw [carrier_polyHomeomorphCoordSpace]; omega)
  rw [carrier_polyHomeomorphCoordSpace] at h'
  exact (h'.2.2.1 h).elim fun e =>
    ⟨isoOfHomeomorph R (polyHomeomorphCoordSpace K) x _ ≪≫ e⟩

/-- Every face is the carrier of a point, for example of its barycenter. -/
theorem exists_support_eq {σ : Finset ι} (hσ : σ ∈ K) : ∃ x : Nerve.Poly K, x.1.1.support = σ := by
  have hne := (K.isRelLowerSet_faces hσ).1
  have hpos : (0 : ℝ) < σ.card := by exact_mod_cast hne.card_pos
  have hc : carrier (fun v => if v ∈ σ then (σ.card : ℝ)⁻¹ else 0) = σ := by
    ext v
    rw [mem_carrier]
    by_cases hv : v ∈ σ <;> simp [hv, hpos.ne']
  let f : coordSpace K := ⟨fun v => if v ∈ σ then (σ.card : ℝ)⁻¹ else 0,
    fun v => by dsimp only; split_ifs <;> positivity, by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ hpos.ne'], by rwa [hc]⟩
  refine ⟨(polyHomeomorphCoordSpace K).symm f, ?_⟩
  rw [← carrier_polyHomeomorphCoordSpace, Homeomorph.apply_symm_apply]
  exact hc

end TopComb.LocalHomology
