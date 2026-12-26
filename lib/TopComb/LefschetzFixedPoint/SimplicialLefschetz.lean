module

public import TopComb.GCW.Lefschetz.CellPermutation
public import TopComb.LefschetzFixedPoint.Retracts
public import TopComb.LefschetzFixedPoint.SimplicialNaturality
public import TopComb.LefschetzFixedPoint.SimplicialTrace

/-!
# The Lefschetz number of a simplicial map

Let `K` be a finite simplicial complex and `f : K → K` a simplicial map. The Lefschetz number of its
realization `|f| : |K| → |K|` over a field is computed on the faces of `K`:

* `TopComb.lefschetzNumber_realizationMap_eq_finsum`: `L(|f|) = ∑ (-1)^{dim σ} ε(σ)`, where `σ` runs
  over the faces with `f(σ) = σ` and `ε(σ)` is the sign of the permutation of its vertices;
* `TopComb.lefschetzNumber_realizationMap_eq_one_add_sum_trace`: this is `1` plus the alternating
  sum of the traces of `f` on the reduced simplicial homology of `K`;
* `TopComb.lefschetzNumber_realizationMap_eq_eulerChar`: if `f` fixes the vertices of all faces with
  `f(σ) = σ`, then `L(|f|)` is the Euler characteristic of the subcomplex of the faces with fixed
  vertices;
* `TopComb.exists_face_image_eq_of_lefschetzNumber_ne_zero`: if `L(|f|) ≠ 0`, then `f` maps some
  face onto itself.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, formulas (13.2) and (13.5).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.C.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp Module TauCeti PreAbstractSimplicialComplex AbstractSimplicialComplex

namespace TopComb

section Coefficient

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  (f : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
  (R : Type*) [Ring R]

/-- The coefficient of a cell in its image under the map of ordered chains of a simplicial map is
the sign of the map on this cell. -/
theorem orderedSimplicialChain_map_single_apply_self {n : ℕ} (c : RealizationCell K n) :
    OrderedSimplicialChain.map R f n (single c 1) c = (faceSign f c.1.1 : R) := by
  rw [OrderedSimplicialChain.map_single, one_smul]
  have himage : Finset.univ.image (f ∘ c.vertexEmbedding) = c.1.1.image f := by
    rw [← Finset.image_image, c.image_vertexEmbedding]
  by_cases hinj : Function.Injective (f ∘ c.vertexEmbedding)
  · have hK : Finset.univ.image (f ∘ c.vertexEmbedding) ∈ K := himage ▸ f.map_face c.1.2
    obtain ⟨d, σ, hd⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hK
    have hd' : d.1.1 = c.1.1.image f := by
      rw [← himage, hd, ← Finset.image_image, Finset.image_univ_equiv, d.image_vertexEmbedding]
    rw [hd, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      Finsupp.smul_apply]
    by_cases h : c.1.1.image f = c.1.1
    · obtain rfl : d = c := RealizationCell.ext (hd'.trans h)
      have hb := bijOn_iff_image_eq.2 h
      let e : Fin (n + 1) ≃ d.1.1 := Equiv.ofBijective
        (fun i => ⟨d.vertexEmbedding i, d.vertexEmbedding_mem i⟩)
        ((Fintype.bijective_iff_injective_and_card _).2
          ⟨fun i j h => d.vertexEmbedding.injective (congrArg Subtype.val h), by simp [d.2]⟩)
      have he (i : Fin (n + 1)) : (e i : ι) = d.vertexEmbedding i := rfl
      have hσ : σ = (e.trans (facePerm f d.1.1 hb)).trans e.symm := by
        refine Equiv.ext fun i => ?_
        rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.eq_symm_apply]
        refine Subtype.ext ?_
        rw [he, coe_facePerm, he]
        exact (congrFun hd i).symm
      have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign (facePerm f d.1.1 hb) := by
        rw [hσ]
        exact Equiv.Perm.sign_symm_trans_trans (facePerm f d.1.1 hb) e.symm
      rw [single_eq_same, faceSign_eq_sign hb, hsign, zsmul_one]
    · rw [single_eq_of_ne fun h' => h (by rw [← hd', h']), smul_zero, faceSign_of_image_ne h,
        Int.cast_zero]
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, faceSign_of_not_bijOn,
      Int.cast_zero, Finsupp.zero_apply]
    exact fun h => hinj fun i j hij => c.vertexEmbedding.injective
      (h.injOn (c.vertexEmbedding_mem i) (c.vertexEmbedding_mem j) hij)

end Coefficient

/-- The trace of an endomorphism of a finite free module on a finite set is the sum of the diagonal
coefficients. -/
theorem trace_finsupp_eq_sum {ι k : Type*} [Fintype ι] [Field k] (φ : (ι →₀ k) →ₗ[k] (ι →₀ k)) :
    LinearMap.trace k _ φ = ∑ i, φ (single i 1) i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k Finsupp.basisSingleOne, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne]
    rfl

section Lefschetz

variable {ι : Type} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  (f : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
  (k : Type) [Field k]

private theorem lefschetzNumber_realizationMap_eq_finsum_aux (hfin : K.faces.Finite) :
    f.realizationMap.lefschetzNumber k =
      ((∑ᶠ s ∈ K.faces, (-1) ^ (s.card + 1) * faceSign f s : ℤ) : k) := by
  classical
  have hcell (n : ℕ) : Finite (RealizationCell K n) := by
    have := hfin.to_subtype
    exact Finite.of_injective (fun c : RealizationCell K n => (⟨c.1.1, c.1.2⟩ : K.faces))
      fun c d h => RealizationCell.ext (congrArg Subtype.val h)
  let N := hfin.toFinset.sup Finset.card
  have hN : ∀ s ∈ K, s.card ≤ N := fun s hs => Finset.le_sup (hfin.mem_toFinset.2 hs)
  have hempty (n : ℕ) (hn : N ≤ n) : IsEmpty (RealizationCell K n) := ⟨fun c => by
    have := hN _ c.1.2
    have := c.2
    omega⟩
  let C := orderedSimplicialChainComplex K k
  let φ : C ⟶ C := orderedSimplicialChainComplexMap k f
  have hC (n : ℕ) (hn : N ≤ n) : Limits.IsZero (C.X n) := by
    have := hempty n hn
    change Limits.IsZero ((orderedSimplicialChainComplex K k).X n)
    rw [orderedSimplicialChainComplex_X]
    exact ModuleCat.isZero_iff_subsingleton.2 inferInstance
  have hmod (n : ℕ) : Module.Finite k (C.X n) :=
    Module.Finite.equiv (eqToIso (orderedSimplicialChainComplex_X k n)).toLinearEquiv.symm
  have htr (n : ℕ) : LinearMap.trace k (C.X n) (φ.f n).hom =
      ((∑ s ∈ hfin.toFinset with s.card = n + 1, faceSign f s : ℤ) : k) := by
    have := Fintype.ofFinite (RealizationCell K n)
    have h1 : φ.f n ≫ (eqToIso (orderedSimplicialChainComplex_X k n)).hom =
        (eqToIso (orderedSimplicialChainComplex_X k n)).hom ≫
          ModuleCat.ofHom (OrderedSimplicialChain.map k f n) := by
      change (orderedSimplicialChainComplexMap k f).f n ≫ _ = _
      rw [orderedSimplicialChainComplexMap_f]
      simp
    rw [trace_hom_eq_of_iso _ h1, Int.cast_sum]
    refine (trace_finsupp_eq_sum _).trans (Finset.sum_bij (fun c _ => c.1.1)
      (fun c _ => Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 c.1.2, c.2⟩)
      (fun _ _ _ _ h => RealizationCell.ext h) (fun s hs => ?_) fun c _ => ?_)
    · rw [Finset.mem_filter, hfin.mem_toFinset] at hs
      exact ⟨⟨⟨s, hs.1⟩, hs.2⟩, Finset.mem_univ _, rfl⟩
    · exact orderedSimplicialChain_map_single_apply_self f k c
  have hH (n : ℕ) : LinearMap.trace k _ (HomologicalComplex.homologyMap φ n).hom =
      LinearMap.trace k _ (ContinuousMap.singularHomologyMap k n f.realizationMap) :=
    trace_hom_eq_of_iso (orderedSimplicialHomologyIsoSingularHomology K k n)
      (homologyMap_comp_orderedSimplicialHomologyIsoSingularHomology_hom f k n)
  have hd : C.d (N + 1) N = 0 := (hC (N + 1) (Nat.le_succ N)).eq_of_src _ _
  have hopf := ChainComplex.sum_range_trace_f_eq_sum_range_trace_homologyMap φ
    (fun i _ => hmod i) hd
  rw [ContinuousMap.lefschetzNumber_eq_sum (s := Finset.range (N + 1)) fun n hn => ?_]
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_fiberwise_of_maps_to
      (s := hfin.toFinset) (t := Finset.range (N + 1)) (g := fun s => s.card - 1) fun s hs =>
        Finset.mem_range.2 (by have := hN s (hfin.mem_toFinset.1 hs); omega), Int.cast_sum]
    refine Eq.trans (Finset.sum_congr rfl fun n _ => by rw [hH]) (hopf.symm.trans
      (Finset.sum_congr rfl fun n _ => ?_))
    have hfilter : hfin.toFinset.filter (fun s => s.card - 1 = n) =
        hfin.toFinset.filter fun s => s.card = n + 1 := by
      refine Finset.filter_congr fun s hs => ?_
      have := (K.isRelLowerSet_faces (hfin.mem_toFinset.1 hs)).1.card_pos
      omega
    rw [htr, hfilter, Int.cast_sum, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.1 hs).2]
    push_cast
    ring
  · have h : Limits.IsZero (C.homology n) := by
      refine HomologicalComplex.exactAt_iff_isZero_homology _ _ |>.1 (.of_isZero ?_)
      exact hC n (by simp at hn; omega)
    exact ModuleCat.isZero_iff_subsingleton.1
      (h.of_iso (orderedSimplicialHomologyIsoSingularHomology K k n).symm)

/-- **The Lefschetz number of a simplicial map** (H. Hopf; Björner, *Topological methods*, (13.2)).
Let `f : K → K` be a simplicial map of a finite simplicial complex. The Lefschetz number of its
realization `|f| : |K| → |K|` over any field is `∑ (-1)^{dim σ} ε(σ)`, where `σ` runs over the
faces with `f(σ) = σ` and `ε(σ)` is the sign of the permutation of the vertices of `σ`. -/
theorem lefschetzNumber_realizationMap_eq_finsum {ι : Type} [d : DecidableEq ι]
    {K : AbstractSimplicialComplex ι}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (k : Type) [Field k] (hfin : K.faces.Finite) :
    f.realizationMap.lefschetzNumber k =
      ((∑ᶠ s ∈ K.faces, (-1) ^ (s.card + 1) * faceSign f s : ℤ) : k) := by
  obtain ⟨o⟩ := exists_linearOrder ι
  obtain rfl := Subsingleton.elim d o.toDecidableEq
  exact lefschetzNumber_realizationMap_eq_finsum_aux f k hfin

/-- **The Lefschetz number and the traces on reduced homology**: for a finite nonempty complex
whose faces have at most `N` vertices, `L(|f|) = 1 + ∑_{d < N} (-1)^d tr (f | H̃_d(K; k))`. -/
theorem lefschetzNumber_realizationMap_eq_one_add_sum_trace (hfin : K.faces.Finite) {N : ℕ}
    (hN : ∀ s ∈ K, s.card ≤ N) (hne : K.toPreAbstractSimplicialComplex ≠ ⊥) :
    f.realizationMap.lefschetzNumber k = 1 + ∑ d ∈ Finset.range N, (-1 : k) ^ d *
      LinearMap.trace k (SetChain.RedHom k (augFaces K.toPreAbstractSimplicialComplex) d)
        (SetChain.RedHom.simplicialMap k (image_mem_augFaces fun _ hs => f.map_face hs) d) := by
  rw [lefschetzNumber_realizationMap_eq_finsum f k hfin,
    sum_trace_simplicialMap (fun _ hs => f.map_face hs) hfin hN hne]
  push_cast
  ring

end Lefschetz

section Fixed

variable {ι : Type} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
  (f : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
  (k : Type) [Field k]

/-- **The Lefschetz number of a simplicial map that fixes the vertices of the fixed faces**
(Björner, *Topological methods*, (13.5)): if `f` fixes the vertices of every face with `f(σ) = σ`,
then `L(|f|)` is the Euler characteristic of the subcomplex of the faces whose vertices are fixed
by `f`. -/
theorem lefschetzNumber_realizationMap_eq_eulerChar (hfin : K.faces.Finite)
    (hreg : ∀ s ∈ K, s.image f = s → ∀ v ∈ s, f v = v) :
    f.realizationMap.lefschetzNumber k =
      ((Nerve.fullSub K.toPreAbstractSimplicialComplex {v | f v = v}).eulerChar : k) := by
  rw [lefschetzNumber_realizationMap_eq_finsum f k hfin]
  congr 1
  exact finsum_faceSign_eq_eulerChar_fullSub hfin hreg

variable {f k} in
/-- **If the Lefschetz number is not zero, then the simplicial map `f` maps some face onto
itself.** The barycentre of this face is a fixed point of `|f|`. -/
theorem exists_face_image_eq_of_lefschetzNumber_ne_zero (hfin : K.faces.Finite)
    (h : f.realizationMap.lefschetzNumber k ≠ 0) : ∃ s ∈ K, s.image f = s := by
  by_contra! hs
  refine h ?_
  rw [lefschetzNumber_realizationMap_eq_finsum f k hfin, finsum_mem_congr rfl fun s hs' =>
    show (-1) ^ (s.card + 1) * faceSign f s = 0 by rw [faceSign_of_image_ne (hs s hs'), mul_zero],
    finsum_mem_zero, Int.cast_zero]

end Fixed

end TopComb
