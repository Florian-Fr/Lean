module

public import TopComb.Simplicial.Homology.SetChains
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex

@[expose] public section

/-!
# Set-indexed chains and TauCeti's ordered simplicial chains

For an abstract simplicial complex `K` on a linearly ordered type, the set-indexed chains of
`TopComb.SetChain` on the family `cxFaces K` (the faces of `K` and the empty face) are, in degrees
`k ≥ 1`, TauCeti's ordered simplicial chains: a cell is sent to its vertex set. Hence
`SetChain.HZero R (cxFaces K) k` is the vanishing of the homology of
`TauCeti.orderedSimplicialChainComplex K R` in degree `k ≥ 1` (`isZero_homology_iff_hZero`), and of
the singular homology of the realization `|K|` (`isZero_singularHomology_iff_hZero`).
-/

noncomputable section

open CategoryTheory Finsupp Finset

namespace TopComb.SetChain

variable {α : Type} [LinearOrder α] (K : AbstractSimplicialComplex α)

/-- The faces of `K` together with the empty face. -/
def cxFaces : Set (Finset α) := {s | s = ∅ ∨ s ∈ K}

theorem cxFaces_down : ∀ s ∈ cxFaces K, ∀ t ⊆ s, t ∈ cxFaces K := by
  rintro s (rfl | hs) t ht
  · exact Or.inl (Finset.subset_empty.1 ht)
  · by_cases h : t = ∅
    · exact Or.inl h
    · exact Or.inr (K.isRelLowerSet_faces.mem_of_le hs ht (Finset.nonempty_iff_ne_empty.2 h))

omit [LinearOrder α] in
theorem mem_faces_cxFaces_succ {n : ℕ} {s : Finset α} :
    s ∈ faces (cxFaces K) (n + 1) ↔ s ∈ K ∧ s.card = n + 1 := by
  constructor
  · rintro ⟨rfl | hs, hc⟩
    · simp at hc
    · exact ⟨hs, hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨Or.inr hs, hc⟩

variable (R : Type) [CommRing R]

/-- Ordered chains of `K` as set-indexed chains: a cell goes to its vertex set. -/
def toSet (n : ℕ) :
    (AbstractSimplicialComplex.RealizationCell K n →₀ R) →ₗ[R] (Finset α →₀ R) :=
  Finsupp.lmapDomain R R (fun c => c.1.1)

variable {K}

omit [LinearOrder α] in
theorem toSet_injective (n : ℕ) : Function.Injective (toSet K R n) :=
  Finsupp.mapDomain_injective fun _ _ h => AbstractSimplicialComplex.RealizationCell.ext h

omit [LinearOrder α] in
theorem range_toSet (n : ℕ) :
    LinearMap.range (toSet K R n) = Finsupp.supported R R (faces (cxFaces K) (n + 1)) := by
  rw [toSet, LinearMap.range_eq_map, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported,
    Set.image_univ]
  congr 1
  ext s
  rw [mem_faces_cxFaces_succ]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.1.2, c.2⟩
  · rintro ⟨hs, hc⟩
    exact ⟨⟨⟨s, hs⟩, hc⟩, rfl⟩

omit [LinearOrder α] in
theorem toSet_single {n : ℕ} (c : AbstractSimplicialComplex.RealizationCell K n) (a : R) :
    toSet K R n (single c a) = single c.1.1 a := by
  simp [toSet]

omit [LinearOrder α] in
theorem pos_orderEmbOfFin [LinearOrder α] (s : Finset α) {k : ℕ} (h : s.card = k) (j : Fin k) :
    pos s (s.orderEmbOfFin h j) = j := by
  have : s.filter (· < s.orderEmbOfFin h j) =
      (Finset.univ.filter (fun i : Fin k => i < j)).map (s.orderEmbOfFin h).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hlt⟩
      have hx' : x ∈ Set.range (s.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := hx'
      exact ⟨i, (s.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s h i, (s.orderEmbOfFin h).lt_iff_lt.2 hi⟩
  rw [pos, this, Finset.card_map]
  simp only [Fin.lt_def]
  rw [Fin.card_filter_val_lt]
  omega

theorem pos_vertexEmbedding {n : ℕ} (c : AbstractSimplicialComplex.RealizationCell K n)
    (j : Fin (n + 1)) : pos c.1.1 (c.vertexEmbedding j) = j := by
  have : ⇑c.vertexEmbedding = c.1.1.orderEmbOfFin c.2 :=
    Finset.orderEmbOfFin_unique c.2 c.vertexEmbedding_mem c.strictMono_vertexEmbedding
  rw [this, pos_orderEmbOfFin]

/-- The ordered boundary corresponds to the set-indexed boundary. -/
theorem toSet_boundary (n : ℕ) (c : AbstractSimplicialComplex.RealizationCell K (n + 1) →₀ R) :
    toSet K R n (TauCeti.OrderedSimplicialChain.boundary R n c) = bd R (toSet K R (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single c a =>
    rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum, toSet_single, bd_single, bdFace,
      ← c.image_vertexEmbedding, Finset.sum_image (fun _ _ _ _ h => c.vertexEmbedding.injective h),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, toSet_single, AbstractSimplicialComplex.RealizationCell.face_val,
      c.image_vertexEmbedding, sgn, pos_vertexEmbedding, smul_smul]
    simp only [Finsupp.smul_single, smul_eq_mul, one_mul, mul_comm]

/-- Exactness of the ordered chain complex in degree `m + 1`, on chains. -/
theorem isZero_homology_iff_chains (m : ℕ) :
    Limits.IsZero ((TauCeti.orderedSimplicialChainComplex K R).homology (m + 1)) ↔
      ∀ z : AbstractSimplicialComplex.RealizationCell K (m + 1) →₀ R,
        TauCeti.OrderedSimplicialChain.boundary R m z = 0 →
        ∃ y, TauCeti.OrderedSimplicialChain.boundary R (m + 1) y = z := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (m + 1 + 1) (m + 1) m (by simp) (by simp)]
  exact TauCeti.exact_orderedSimplicialChainComplex_d_iff R _
    (eqToIso (TauCeti.orderedSimplicialChainComplex_X R m))
    (by rw [TauCeti.orderedSimplicialChainComplex_d]; simp)

/-- The homology of TauCeti's ordered chain complex of `K` vanishes in degree `k ≥ 1` iff
`SetChain.HZero R (cxFaces K) k`. -/
theorem isZero_homology_iff_hZero (m : ℕ) :
    Limits.IsZero ((TauCeti.orderedSimplicialChainComplex K R).homology (m + 1)) ↔
      HZero R (cxFaces K) (m + 1) := by
  rw [isZero_homology_iff_chains]
  constructor
  · intro h z hz hbz
    obtain ⟨z', rfl⟩ : z ∈ LinearMap.range (toSet K R (m + 1)) := by rwa [range_toSet]
    have hb : TauCeti.OrderedSimplicialChain.boundary R m z' = 0 := by
      apply toSet_injective R m
      rw [toSet_boundary, hbz, map_zero]
    obtain ⟨y, hy⟩ := h z' hb
    refine ⟨toSet K R (m + 2) y, ?_, ?_⟩
    · rw [supp, ← range_toSet]; exact LinearMap.mem_range_self _ _
    · rw [← toSet_boundary, hy]
  · intro h z hz
    obtain ⟨y, hy, hyz⟩ := h (toSet K R (m + 1) z)
      (by rw [supp, ← range_toSet]; exact LinearMap.mem_range_self _ _)
      (by rw [← toSet_boundary, hz, map_zero])
    obtain ⟨y', rfl⟩ : y ∈ LinearMap.range (toSet K R (m + 2)) := by rwa [range_toSet]
    exact ⟨y', toSet_injective R (m + 1) (by rw [toSet_boundary, hyz])⟩

/-- The singular homology of `|K|` with coefficients in `R` vanishes in degree `k ≥ 1` iff
`SetChain.HZero R (cxFaces K) k`. -/
theorem isZero_singularHomology_iff_hZero (m : ℕ) :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (m + 1)).obj
      (ModuleCat.of R R)).obj (TopCat.of K.Realization)) ↔ HZero R (cxFaces K) (m + 1) := by
  rw [← isZero_homology_iff_hZero]
  exact ⟨fun h => h.of_iso (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R (m + 1)),
    fun h => h.of_iso (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R (m + 1)).symm⟩

end TopComb.SetChain
