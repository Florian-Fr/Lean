module

public import TopComb.BierSymmetry.StellarSubdivisions
public import TopComb.QuasitoricManifolds.Lifting.FacetDeterminants
public import TopComb.QuasitoricManifolds.Lifting.SubdivisionStep

/-!
# Characteristic functions over `𝔽₂` after stellar subdivisions

Let `L` be a pure simplicial complex of dimension `d - 1` whose vertices have nonzero labels in
`𝔽₂^d`. A sequence of stellar subdivisions gives a complex `L'` with labels that extend the given
labels, such that the labels of every facet form a basis. The facets of `L` whose labels form a
basis are not changed, and if `L` is polytopal, then `L'` is polytopal.

Integral lifts of the labels are chosen such that the determinants of all facets are not zero. If
some determinant is even, a face `τ` with even sum of its vectors is subdivided. The sum of
`(d + 1) ^ |det|` over all facets decreases, hence the process ends.

## Main results

* `TopComb.IsPolytopal.map_of_injective`: polytopality does not depend on the names of the vertices.
* `TopComb.QuasitoricManifolds.exists_relative_subdivision`: Lemma 2.5 of arXiv:2610.07631.

## References

* S. Choi, H. Jang, *A finite-geometric obstruction and a polytopal separation of Buchstaber
  invariants*, arXiv:2610.07631.
-/

@[expose] public section

open Matrix Finset TopComb.FaceRing PreAbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex

namespace TopComb

/-- The image of a polytopal complex under an injective map of the vertices is polytopal. -/
theorem IsPolytopal.map_of_injective {V W : Type*} {K : PreAbstractSimplicialComplex V}
    [DecidableEq W] (h : IsPolytopal K) {f : V → W} (hf : Function.Injective f) :
    IsPolytopal (K.map f) := by
  classical
  obtain ⟨n, P, h₁, h₂, g, h₃, h₄⟩ := h
  have hg : Function.extend f g 0 ∘ f = g := funext fun v => hf.extend_apply g 0 v
  refine ⟨n, P, h₁, h₂, Function.extend f g 0, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := singleton_mem_map_iff.mp hx
    obtain ⟨w, hw, rfl⟩ := singleton_mem_map_iff.mp hy
    rw [hf.extend_apply, hf.extend_apply] at hxy
    rw [h₃ hv hw hxy]
  · rw [← h₄]
    refine SetLike.ext fun τ => ?_
    simp only [mem_map_iff]
    constructor
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ, hσ, by rw [image_image, hg]⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨_, ⟨σ, hσ, rfl⟩, by rw [image_image, hg]⟩

end TopComb

namespace TopComb.QuasitoricManifolds

variable {n : ℕ}

/-! ### Changing the names of the vertices -/

theorem facetSet_map {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (K : PreAbstractSimplicialComplex ι) {f : ι → κ} (hf : Function.Injective f) (d : ℕ) :
    facetSet (K.map f) d = (facetSet K d).image (Finset.image f) := by
  ext σ
  simp only [mem_facetSet, mem_map_iff, mem_image]
  constructor
  · rintro ⟨⟨τ, hτ, rfl⟩, hc⟩
    exact ⟨τ, ⟨hτ, by rwa [card_image_of_injective _ hf] at hc⟩, rfl⟩
  · rintro ⟨τ, ⟨hτ, hc⟩, rfl⟩
    exact ⟨⟨τ, hτ, rfl⟩, by rwa [card_image_of_injective _ hf]⟩

theorem facetWeight_map {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {d : ℕ} (K : PreAbstractSimplicialComplex ι) {f : ι → κ} (hf : Function.Injective f)
    (V : κ → Fin d → ℤ) : facetWeight (K.map f) V = facetWeight K (V ∘ f) := by
  rw [facetWeight, facetSet_map K hf, sum_image (image_injective hf).injOn]
  exact sum_congr rfl fun σ hσ => by rw [facetDet_map V hf (mem_facetSet.mp hσ).2]

/-! ### The sequence of subdivisions -/

/-- **The subdivisions for integral vectors.** Let the vertices of a pure complex `K` have integral
vectors that are not zero modulo two, such that the determinants of the facets are not zero. Then
stellar subdivisions give a complex for which all determinants of facets are odd. -/
theorem exists_subdivision_odd {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)}
    {V : Fin m → Fin (n + 1) → ℤ} (hK : K.IsPure n)
    (h₀ : ∀ G ∈ facetSet K (n + 1), facetDet V G ≠ 0) (hV : ∀ i, ∃ j, ¬ (2 : ℤ) ∣ V i j) :
    ∃ (m' : ℕ) (hm : m ≤ m') (K' : PreAbstractSimplicialComplex (Fin m'))
      (V' : Fin m' → Fin (n + 1) → ℤ), K'.IsPure n ∧ (∀ i, V' (Fin.castLE hm i) = V i) ∧
        (∀ G ∈ facetSet K (n + 1), ¬ 2 ∣ facetDet V G → G.image (Fin.castLE hm) ∈ K') ∧
        (∀ i, {i} ∈ K → {Fin.castLE hm i} ∈ K') ∧ (∀ j : Fin m', m ≤ j.val → {j} ∈ K') ∧
        (IsPolytopal K → IsPolytopal K') ∧
        ∀ G ∈ facetSet K' (n + 1), ¬ 2 ∣ facetDet V' G := by
  induction hN : facetWeight K V using Nat.strong_induction_on generalizing m with | _ N ih
  by_cases hodd : ∀ G ∈ facetSet K (n + 1), ¬ 2 ∣ facetDet V G
  · refine ⟨m, le_rfl, K, V, hK, fun _ => rfl, fun G hG _ => ?_, fun _ h => h, fun j hj => ?_, id,
      hodd⟩
    · simpa using (mem_facetSet.mp hG).1
    · exact absurd j.isLt (by omega)
  push Not at hodd
  obtain ⟨G₀, hG₀, h₂⟩ := hodd
  obtain ⟨τ, hτ, hτne, r, W, hr, hW, hWodd⟩ :=
    exists_sum_eq_two_pow_smul (mem_facetSet.mp hG₀).2 (h₀ G₀ hG₀) h₂
  have hτK : τ ∈ K := (K.isRelLowerSet_faces (mem_facetSet.mp hG₀).1).2 hτ hτne
  -- the face `τ` has at least two vertices
  have hτ₂ : ∀ i, τ ≠ {i} := by
    rintro i rfl
    obtain ⟨j, hj⟩ := hV i
    refine hj ?_
    rw [sum_singleton] at hW
    rw [← hW, Pi.smul_apply, smul_eq_mul]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  let f : Fin m → Fin (m + 1) := Fin.castSucc
  have hf : Function.Injective f := Fin.castSucc_injective m
  let V₁ : Fin (m + 1) → Fin (n + 1) → ℤ := Fin.snoc (α := fun _ => Fin (n + 1) → ℤ) V W
  have hV₁ : V₁ ∘ f = V := funext fun i => Fin.snoc_castSucc (α := fun _ => _) W V i
  have hV₁w : V₁ (Fin.last m) = W := Fin.snoc_last (α := fun _ => _) W V
  have hlast : ∀ i, f i ≠ Fin.last m := fun i => (Fin.castSucc_lt_last i).ne
  have hw : ({Fin.last m} : Finset (Fin (m + 1))) ∉ K.map f := fun h => by
    obtain ⟨i, -, hi⟩ := singleton_mem_map_iff.mp h
    exact hlast i hi
  have hτ' : τ.image f ∈ K.map f := mem_map_iff.mpr ⟨τ, hτK, rfl⟩
  have hK₁ : (K.map f).IsPure n := (isPure_map_iff f hf).mpr hK
  have h₀' : ∀ G ∈ facetSet (K.map f) (n + 1), facetDet V₁ G ≠ 0 := by
    rw [facetSet_map K hf]
    intro G' hG'
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hG'
    rw [facetDet_map V₁ hf (mem_facetSet.mp hG).2, hV₁]
    exact h₀ G hG
  have hsum : (2 : ℤ) ^ r • V₁ (Fin.last m) = ∑ j ∈ τ.image f, V₁ j := by
    rw [hV₁w, hW, sum_image hf.injOn]
    exact sum_congr rfl fun i _ => (congrFun hV₁ i).symm
  let K₂ := stellarSubdivision (K.map f) (τ.image f) (Fin.last m)
  have hlt : facetWeight K₂ V₁ < N := by
    rw [← hN, ← hV₁, ← facetWeight_map K hf]
    refine facetWeight_stellarSubdivision_lt hK₁ hr hw hsum h₀' (G₀ := G₀.image f) ?_
      (image_subset_image hτ)
    rw [facetSet_map K hf]
    exact mem_image_of_mem _ hG₀
  have h₀₂ : ∀ G ∈ facetSet K₂ (n + 1), facetDet V₁ G ≠ 0 := fun G' hG' => by
    rcases mem_facets_stellarSubdivision hK₁ hG' with ⟨hG, -⟩ | ⟨G, hG, hτG, i, hi, rfl⟩
    · exact h₀' _ hG
    · exact (facetDet_insert_erase_lt hr hw hsum h₀' hG hτG hi).1
  have hV₂ : ∀ i, ∃ j, ¬ (2 : ℤ) ∣ V₁ i j := fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hV₁w]
      exact hWodd
    · rw [show V₁ i.castSucc = V i from congrFun hV₁ i]
      exact hV i
  obtain ⟨m', hm, K', V', hK', hVV, hodd, hvert, hnew, hpoly, hdet⟩ :=
    ih _ hlt (K := K₂) (V := V₁) (hK₁.stellarSubdivision hw) h₀₂ hV₂ rfl
  have hcast : ∀ i, Fin.castLE hm (f i) = Fin.castLE (Nat.le_of_succ_le hm) i := fun _ => rfl
  have hsing : ∀ i, {i} ∈ K → {f i} ∈ K₂ := fun i hi => by
    refine (mem_stellarSubdivision_iff_of_notMem
      (notMem_singleton.mpr (hlast i).symm)).mpr ⟨singleton_mem_map_iff.mpr ⟨i, hi, rfl⟩, ?_⟩
    intro h
    rw [← image_singleton, image_subset_image_iff hf] at h
    exact hτ₂ i ((subset_singleton_iff.mp h).resolve_left hτne.ne_empty)
  refine ⟨m', Nat.le_of_succ_le hm, K', V', hK', fun i => ?_, fun G hG h => ?_, fun i hi => ?_,
    fun j hj => ?_, fun h => ?_, hdet⟩
  · rw [← hcast, hVV]
    exact congrFun hV₁ i
  · have hG' : G.image f ∈ facetSet (K.map f) (n + 1) := by
      rw [facetSet_map K hf]
      exact mem_image_of_mem _ hG
    have hd : facetDet V₁ (G.image f) = facetDet V G := by
      rw [facetDet_map V₁ hf (mem_facetSet.mp hG).2, hV₁]
    have h₃ : ¬ τ.image f ⊆ G.image f := fun hcon => by
      obtain ⟨i, hi⟩ := hτne
      have := two_pow_mul_facetDet_insert_erase (mem_facetSet.mp hG').2 hcon
        (notMem_of_singleton_notMem hw (mem_facetSet.mp hG').1) hsum (mem_image_of_mem f hi)
      rw [hd] at this
      exact h (this ▸ Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _)
    have h₄ := hodd (G.image f) (mem_facetSet.mpr ⟨(mem_stellarSubdivision_iff_of_notMem
      (notMem_of_singleton_notMem hw (mem_facetSet.mp hG').1)).mpr ⟨(mem_facetSet.mp hG').1, h₃⟩,
        (mem_facetSet.mp hG').2⟩) (by rwa [hd])
    rw [image_image] at h₄
    exact h₄
  · rw [← hcast]
    exact hvert _ (hsing i hi)
  · rcases Nat.eq_or_lt_of_le hj with hj | hj
    · have : j = Fin.castLE hm (Fin.last m) := Fin.ext hj.symm
      rw [this]
      exact hvert _ (singleton_mem_stellarSubdivision_iff.mpr hτ')
    · exact hnew j hj
  · exact hpoly ((h.map_of_injective hf).stellarSubdivision hτ' hw)

/-- **Lemma 2.5 of arXiv:2610.07631.** Let `L` be a pure simplicial complex of dimension `n = d - 1`
on `[q]`, and let `l` assign to every vertex a nonzero vector of `𝔽₂^d`; the vectors are the columns
of a matrix. There is a pure complex `L'` of the same dimension on `[m]`, `m ≥ q`, with a
characteristic function over `𝔽₂` that extends `l`, such that every facet of `L` whose labels have
determinant one is a facet of `L'`, and such that `L'` is polytopal if `L` is polytopal. Moreover,
all vertices of `L` are vertices of `L'`, and all elements of `[m]` outside `[q]` are vertices of
`L'`. -/
theorem exists_relative_subdivision {q : ℕ} {L : PreAbstractSimplicialComplex (Fin q)}
    (hL : L.IsPure n) (l : Matrix (Fin (n + 1)) (Fin q) (ZMod 2)) (hl : ∀ i, l.col i ≠ 0) :
    ∃ (m : ℕ) (hm : q ≤ m) (L' : PreAbstractSimplicialComplex (Fin m))
      (Λ : Matrix (Fin (n + 1)) (Fin m) (ZMod 2)), L'.IsPure n ∧
        ((∀ i, Λ.col (Fin.castLE hm i) = l.col i) ∧ IsCharacteristic L' Λ) ∧
        (∀ F ∈ L, ∀ hF : F.card = n + 1, (l.submatrix id (F.orderEmbOfFin hF)).det = 1 →
          F.map (Fin.castLEEmb hm) ∈ L') ∧
        (IsPolytopal L → IsPolytopal L') ∧
        (∀ i, {i} ∈ L → {Fin.castLE hm i} ∈ L') ∧ ∀ j : Fin m, q ≤ j.val → {j} ∈ L' := by
  obtain ⟨V, hV, hV₀⟩ := exists_int_lift_det_ne_zero fun i j => l j i
  -- the parity of the determinants
  have hpar : ∀ {m : ℕ} (V : Fin m → Fin (n + 1) → ℤ) (e : Fin (n + 1) → Fin m),
      Function.Injective e → (¬ 2 ∣ facetDet V (univ.image e) ↔
        ((of fun j i => (V i j : ZMod 2)).submatrix id e).det ≠ 0) := fun V e he => by
    rw [facetDet_image V he, ← Int.natCast_dvd, not_iff_not]
    refine Iff.trans (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm ?_
    have h : (((of fun k => V (e k))ᵀ.det : ℤ) : ZMod 2) =
        ((of fun j i => (V i j : ZMod 2)).submatrix id e).det :=
      RingHom.map_det (Int.castRingHom (ZMod 2)) _
    rw [← det_transpose, h]
  have hlV : (of fun j i => (V i j : ZMod 2)) = l := by
    ext j i
    exact hV i j
  obtain ⟨m, hm, K', V', hK', hVV, hodd, hvert, hnew, hpoly, hdet⟩ :=
    exists_subdivision_odd (V := V) hL (fun G hG => by
      obtain ⟨e, he, rfl⟩ := exists_enumeration (mem_facetSet.mp hG).2
      rw [facetDet_image V he]
      exact Int.natAbs_ne_zero.mpr (hV₀ e he)) fun i => by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp (hl i)
        exact ⟨j, fun h => hj ((hV i j).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h))⟩
  refine ⟨m, hm, K', of fun j i => (V' i j : ZMod 2), hK', ⟨fun i => ?_, fun σ hσ => ?_⟩,
    fun F hF hc hF₁ => ?_, hpoly, hvert, hnew⟩
  · funext j
    change (V' (Fin.castLE hm i) j : ZMod 2) = l j i
    rw [hVV, hV]
  · obtain ⟨G, hG, hσG, hc⟩ := hK'.exists_coface hσ
    obtain ⟨e, he, rfl⟩ := exists_enumeration hc
    exact ((spansFace_image_iff he).mpr
      ((hpar V' e he).mp (hdet _ (mem_facetSet.mpr ⟨hG, hc⟩))).isUnit).mono hσG
  · have he := (F.orderEmbOfFin hc).injective
    have hFe : univ.image (F.orderEmbOfFin hc) = F := by simp
    have := hodd F (mem_facetSet.mpr ⟨hF, hc⟩) (by
      have h₁ := (hpar V _ he).mpr (by rw [hlV, hF₁]; exact one_ne_zero)
      rwa [hFe] at h₁)
    rw [map_eq_image]
    exact this

end TopComb.QuasitoricManifolds
