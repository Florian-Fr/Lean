module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Pure
public import TopComb.QuasitoricManifolds.Lifting.IntegerLifts

/-!
# Determinants of facets under a stellar subdivision

Let `K` be a pure simplicial complex of dimension `d - 1` with vectors `V i ∈ ℤ^d` for the vertices.
Let `τ` be a face such that the sum of the vectors `V i` for `i ∈ τ` is `2^r W`. In the stellar
subdivision at `τ` with the vertex `w` and the vector `W` for `w`, the facets that contain `w` are
`(G ∖ {i}) ∪ {w}` for facets `G ⊇ τ` of `K` and `i ∈ τ`, and

`2^r |det V_{(G ∖ {i}) ∪ {w}}| = |det V_G|`.

Therefore the sum of `(d + 1) ^ |det V_G|` over all facets `G` decreases if `r ≥ 1`.

## Main results

* `TopComb.QuasitoricManifolds.facetDet V σ`: the absolute value of the determinant.
* `TopComb.QuasitoricManifolds.two_pow_mul_facetDet_insert_erase`: the formula.
* `TopComb.QuasitoricManifolds.mem_facets_stellarSubdivision`: the facets of the subdivision.
* `TopComb.QuasitoricManifolds.facetWeight_stellarSubdivision_lt`: the sum decreases.
* `TopComb.QuasitoricManifolds.exists_sum_eq_two_pow_smul`: if the determinant of a facet is even,
  it has a set `τ` of vertices as above.

## References

* S. Choi, H. Jang, *A finite-geometric obstruction and a polytopal separation of Buchstaber
  invariants*, arXiv:2610.07631, proof of Lemma 2.5.
* W. Bruns, M. von Thaden, *Unimodular triangulations of simplicial cones by short vectors*,
  J. Combin. Theory Ser. A 150 (2017), 137–151.
-/

@[expose] public section

open Matrix Finset PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

variable {ι κ : Type*} {d : ℕ}

/-! ### Determinants of sets of vertices -/

/-- The absolute value of the determinant of the vectors `V i` for `i ∈ σ`, if `σ` has `d` elements.
It does not depend on the order of the elements. -/
noncomputable def facetDet (V : ι → Fin d → ℤ) (σ : Finset ι) : ℕ :=
  if h : σ.card = d then (of fun k => V ((σ.equivFinOfCardEq h).symm k)).det.natAbs else 0

theorem facetDet_image [DecidableEq ι] (V : ι → Fin d → ℤ) {e : Fin d → ι}
    (he : Function.Injective e) :
    facetDet V (univ.image e) = (of fun k => V (e k)).det.natAbs := by
  have hc : (univ.image e).card = d := by simp [card_image_of_injective _ he]
  rw [facetDet, dite_eq_left hc]
  let f : Fin d ≃ (univ.image e : Finset ι) :=
    (Equiv.ofInjective e he).trans (Equiv.subtypeEquivRight fun x => by simp)
  let g := ((univ.image e).equivFinOfCardEq hc).symm
  have h : (of fun k => V (g k)) = (of fun k => V (e k)).submatrix (g.trans f.symm) id := by
    ext k j
    change V (g k) j = V (e (f.symm (g k))) j
    have : e (f.symm (g k)) = g k := congrArg Subtype.val (f.apply_symm_apply (g k))
    rw [this]
  rw [h, det_permute, Int.natAbs_mul, Int.cast_id, Int.natAbs_of_isUnit (Units.isUnit _), one_mul]

/-- Every set with `d` elements has an enumeration. -/
theorem exists_enumeration [DecidableEq ι] {σ : Finset ι} (h : σ.card = d) :
    ∃ e : Fin d → ι, Function.Injective e ∧ univ.image e = σ := by
  refine ⟨fun k => (σ.equivFinOfCardEq h).symm k,
    Subtype.val_injective.comp (Equiv.injective _), ?_⟩
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact Subtype.property _
  · exact fun hx => ⟨σ.equivFinOfCardEq h ⟨x, hx⟩, by simp⟩

theorem facetDet_map [DecidableEq ι] [DecidableEq κ] (V : κ → Fin d → ℤ) {f : ι → κ}
    (hf : Function.Injective f) {σ : Finset ι} (hσ : σ.card = d) :
    facetDet V (σ.image f) = facetDet (V ∘ f) σ := by
  obtain ⟨e, he, rfl⟩ := exists_enumeration hσ
  rw [image_image, facetDet_image _ (hf.comp he), facetDet_image _ he]
  rfl

/-- **The determinants of the additional facets.** If `V w` times `2^r` is the sum of the vectors of
the vertices in `τ`, then replacing a vertex of `τ` in `G ⊇ τ` by `w` divides the determinant by
`2^r`. -/
theorem two_pow_mul_facetDet_insert_erase [DecidableEq ι] {V : ι → Fin d → ℤ} {G τ : Finset ι}
    {w i : ι} {r : ℕ} (hG : G.card = d) (hτ : τ ⊆ G) (hw : w ∉ G)
    (hV : (2 : ℤ) ^ r • V w = ∑ j ∈ τ, V j) (hi : i ∈ τ) :
    2 ^ r * facetDet V (insert w (G.erase i)) = facetDet V G := by
  obtain ⟨e, he, rfl⟩ := exists_enumeration hG
  obtain ⟨k, -, rfl⟩ := mem_image.mp (hτ hi)
  have hew : ∀ l, e l ≠ w := fun l h => hw (h ▸ mem_image_of_mem e (mem_univ l))
  have he' : Function.Injective (Function.update e k w) := by
    intro l l' h
    by_cases hl : l = k <;> by_cases hl' : l' = k
    · exact hl.trans hl'.symm
    · rw [hl, Function.update_self, Function.update_of_ne hl'] at h
      exact (hew _ h.symm).elim
    · rw [hl', Function.update_self, Function.update_of_ne hl] at h
      exact (hew _ h).elim
    · rw [Function.update_of_ne hl, Function.update_of_ne hl'] at h
      exact he h
  have h₁ : insert w ((univ.image e).erase (e k)) = univ.image (Function.update e k w) := by
    ext x
    simp only [mem_insert, mem_erase, mem_image, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨hx, l, rfl⟩)
      · exact ⟨k, Function.update_self ..⟩
      · exact ⟨l, Function.update_of_ne (fun h => hx (congrArg e h)) ..⟩
    · rintro ⟨l, rfl⟩
      rcases eq_or_ne l k with rfl | hl
      · exact .inl (Function.update_self ..)
      · rw [Function.update_of_ne hl]
        exact .inr ⟨fun h => hl (he h), l, rfl⟩
  let M : Matrix (Fin d) (Fin d) ℤ := of fun l => V (e l)
  have h₂ : (of fun l => V (Function.update e k w l)) = M.updateRow k (V w) := by
    ext l j
    rcases eq_or_ne l k with rfl | hl
    · simp [updateRow_self]
    · rw [updateRow_ne hl, of_apply, Function.update_of_ne hl]
      rfl
  let c : Fin d → ℤ := fun l => if e l ∈ τ then 1 else 0
  have h₃ : (2 : ℤ) ^ r • V w = ∑ l, c l • V (e l) := by
    rw [hV]
    simp only [c, ite_smul, one_smul, zero_smul]
    rw [← sum_filter]
    refine (sum_nbij e (fun l hl => (mem_filter.mp hl).2) he.injOn (fun x hx => ?_)
      fun _ _ => rfl).symm
    obtain ⟨l, -, rfl⟩ := mem_image.mp (hτ hx)
    exact ⟨l, by simpa using hx, rfl⟩
  have h₄ : 2 ^ r * (M.updateRow k (V w)).det = M.det := by
    have h₅ := det_updateRow_sum M k c
    have h₆ := det_updateRow_smul M k ((2 : ℤ) ^ r) (V w)
    rw [show c k = 1 from ite_eq_left hi, one_smul] at h₅
    exact (h₆.symm.trans (congrArg (fun x => (M.updateRow k x).det) h₃)).trans h₅
  rw [h₁, facetDet_image V he', facetDet_image V he, h₂]
  change _ = M.det.natAbs
  rw [← h₄, Int.natAbs_mul, Int.natAbs_pow]
  rfl

/-- **A set of vertices with even sum.** If the determinant of `G` is even and not zero, the vectors
of some nonempty set `τ ⊆ G` have the sum `2^r W`, where `r ≥ 1` and `W` is not zero modulo two. -/
theorem exists_sum_eq_two_pow_smul {V : ι → Fin d → ℤ} {G : Finset ι} (hG : G.card = d)
    (h₀ : facetDet V G ≠ 0) (h₂ : 2 ∣ facetDet V G) :
    ∃ τ ⊆ G, τ.Nonempty ∧ ∃ (r : ℕ) (W : Fin d → ℤ), 1 ≤ r ∧
      (2 : ℤ) ^ r • W = ∑ i ∈ τ, V i ∧ ∃ j, ¬ (2 : ℤ) ∣ W j := by
  classical
  obtain ⟨e, he, rfl⟩ := exists_enumeration hG
  rw [facetDet_image V he] at h₀ h₂
  let M : Matrix (Fin d) (Fin d) ℤ := of fun l => V (e l)
  have hM : M.det ≠ 0 := Int.natAbs_ne_zero.mp h₀
  have hM₂ : (M.map (Int.castRingHom (ZMod 2))).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (Int.natCast_dvd.mpr h₂)
  obtain ⟨v, hv, hvM⟩ := exists_vecMul_eq_zero_iff.mpr hM₂
  let T : Finset (Fin d) := {k | v k ≠ 0}
  have hT : T.Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    exact ⟨k, by simpa [T] using hk⟩
  have hv₁ : ∀ k, v k = if k ∈ T then 1 else 0 := fun k => by
    have : ∀ x : ZMod 2, x = if x ≠ 0 then 1 else 0 := by decide
    simpa [T] using this (v k)
  have hsum : ∑ i ∈ T.image e, V i = ∑ k ∈ T, V (e k) := sum_image he.injOn
  have heven : ∀ j, (2 : ℤ) ∣ (∑ i ∈ T.image e, V i) j := fun j => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    rw [hsum, Finset.sum_apply]
    have h := congrFun hvM j
    rw [vecMul_eq_sum, Finset.sum_apply] at h
    simp only [hv₁, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, sum_ite_mem,
      univ_inter] at h
    push_cast
    exact h
  have hne : ∑ i ∈ T.image e, V i ≠ 0 := fun h => by
    have h₃ : (fun k => if k ∈ T then (1 : ℤ) else 0) = 0 := by
      refine eq_zero_of_vecMul_eq_zero hM ?_
      rw [vecMul_eq_sum, ← h, hsum]
      simp only [ite_smul, one_smul, zero_smul]
      change ∑ k, (if k ∈ T then V (e k) else 0) = _
      rw [sum_ite_mem, univ_inter]
    obtain ⟨k, hk⟩ := hT
    have := congrFun h₃ k
    simp [hk] at this
  obtain ⟨r, W, hW, j, hj⟩ := exists_eq_two_pow_smul hne
  refine ⟨T.image e, image_subset_image (subset_univ _), hT.image e, r, W, ?_, hW.symm, j, hj⟩
  by_contra hr
  have h₃ : r = 0 := by omega
  subst h₃
  rw [pow_zero, one_smul] at hW
  exact hj (hW ▸ heven j)

/-! ### The facets of the subdivision -/

section Facets

variable [Fintype ι] {K : PreAbstractSimplicialComplex ι}

open scoped Classical in
/-- The set of the faces of `K` with `d` vertices. -/
noncomputable def facetSet (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Finset (Finset ι) :=
  {σ | σ ∈ K ∧ σ.card = d}

theorem mem_facetSet {σ : Finset ι} : σ ∈ facetSet K d ↔ σ ∈ K ∧ σ.card = d := by
  simp [facetSet]

/-- The weight that decreases under the subdivisions: the sum of `(d + 1) ^ |det V_σ|` over all
faces `σ` of `K` with `d` vertices. -/
noncomputable def facetWeight (K : PreAbstractSimplicialComplex ι) (V : ι → Fin d → ℤ) : ℕ :=
  ∑ σ ∈ facetSet K d, (d + 1) ^ facetDet V σ

variable [DecidableEq ι]

/-- **The facets of a stellar subdivision** of a pure complex: the facets that do not contain `τ`,
and the sets `(G ∖ {i}) ∪ {w}` for facets `G ⊇ τ` and `i ∈ τ`. -/
theorem mem_facets_stellarSubdivision {n : ℕ} (hK : K.IsPure n) {τ σ : Finset ι} {w : ι}
    (hσ : σ ∈ facetSet (stellarSubdivision K τ w) (n + 1)) :
    (σ ∈ facetSet K (n + 1) ∧ ¬ τ ⊆ σ) ∨
      ∃ G ∈ facetSet K (n + 1), τ ⊆ G ∧ ∃ i ∈ τ, insert w (G.erase i) = σ := by
  obtain ⟨hσ, hc⟩ := mem_facetSet.mp hσ
  rcases mem_stellarSubdivision_iff.mp hσ with ⟨-, hσK, hτσ⟩ | ⟨hwσ, hτσ, hK'⟩
  · exact .inl ⟨mem_facetSet.mpr ⟨hσK, hc⟩, hτσ⟩
  · right
    obtain ⟨i, hiτ, hi⟩ := not_subset.mp hτσ
    have h₁ : insert i (σ.erase w) ⊆ σ.erase w ∪ τ :=
      insert_subset (mem_union_right _ hiτ) subset_union_left
    have hc₁ : (insert i (σ.erase w)).card = n + 1 := by
      rw [card_insert_of_notMem hi, card_erase_of_mem hwσ, hc]
      omega
    have h₂ : insert i (σ.erase w) = σ.erase w ∪ τ :=
      eq_of_subset_of_card_le h₁ ((hK.card_le hK').trans hc₁.ge)
    refine ⟨insert i (σ.erase w), mem_facetSet.mpr ⟨h₂ ▸ hK', hc₁⟩, h₂ ▸ subset_union_right, i, hiτ,
      ?_⟩
    rw [erase_insert hi, insert_erase hwσ]

variable {n : ℕ} {V : ι → Fin (n + 1) → ℤ} {τ : Finset ι} {w : ι} {r : ℕ}

/-- The determinant of a facet of the subdivision that contains `w` is not zero and at most half of
the determinant of a facet of `K`. -/
theorem facetDet_insert_erase_lt (hr : 1 ≤ r) (hw : ({w} : Finset ι) ∉ K)
    (hV : (2 : ℤ) ^ r • V w = ∑ j ∈ τ, V j) (h₀ : ∀ G ∈ facetSet K (n + 1), facetDet V G ≠ 0)
    {G : Finset ι} (hG : G ∈ facetSet K (n + 1)) (hτ : τ ⊆ G) {i : ι} (hi : i ∈ τ) :
    facetDet V (insert w (G.erase i)) ≠ 0 ∧
      facetDet V (insert w (G.erase i)) < facetDet V G := by
  obtain ⟨hGK, hGc⟩ := mem_facetSet.mp hG
  have h₁ := two_pow_mul_facetDet_insert_erase hGc hτ (notMem_of_singleton_notMem hw hGK) hV hi
  have h₂ := h₀ G hG
  have h₃ : facetDet V (insert w (G.erase i)) ≠ 0 := fun h => h₂ (by rw [← h₁, h, mul_zero])
  refine ⟨h₃, ?_⟩
  have h₄ : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) hr
  have := Nat.pos_of_ne_zero h₃
  nlinarith

omit [Fintype ι] in
theorem sum_biUnion_le_sum {α : Type*} [DecidableEq α] (B : Finset α) (N : α → Finset ι)
    (f : ι → ℕ) : ∑ x ∈ B.biUnion N, f x ≤ ∑ G ∈ B, ∑ x ∈ N G, f x := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [biUnion_insert, sum_insert ha]
    refine le_trans ?_ (Nat.add_le_add_left ih _)
    rw [← sum_union_inter]
    exact Nat.le_add_right _ _

/-- **The weight decreases** if some facet contains `τ`. -/
theorem facetWeight_stellarSubdivision_lt (hK : K.IsPure n) (hr : 1 ≤ r)
    (hw : ({w} : Finset ι) ∉ K) (hV : (2 : ℤ) ^ r • V w = ∑ j ∈ τ, V j)
    (h₀ : ∀ G ∈ facetSet K (n + 1), facetDet V G ≠ 0) {G₀ : Finset ι}
    (hG₀ : G₀ ∈ facetSet K (n + 1)) (hτ : τ ⊆ G₀) :
    facetWeight (stellarSubdivision K τ w) V < facetWeight K V := by
  classical
  let f : Finset ι → ℕ := fun σ => (n + 1 + 1) ^ facetDet V σ
  let A : Finset (Finset ι) := {G ∈ facetSet K (n + 1) | ¬ τ ⊆ G}
  let B : Finset (Finset ι) := {G ∈ facetSet K (n + 1) | τ ⊆ G}
  let N : Finset ι → Finset (Finset ι) := fun G => τ.image fun i => insert w (G.erase i)
  have h₁ : facetSet (stellarSubdivision K τ w) (n + 1) ⊆ A ∪ B.biUnion N := fun σ hσ => by
    rcases mem_facets_stellarSubdivision hK hσ with h | ⟨G, hG, hτG, i, hi, rfl⟩
    · exact mem_union_left _ (mem_filter.mpr h)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨G, mem_filter.mpr ⟨hG, hτG⟩,
        mem_image_of_mem _ hi⟩)
  have h₂ : ∀ G ∈ B, ∑ σ ∈ N G, f σ < f G := fun G hG => by
    obtain ⟨hG, hτG⟩ := mem_filter.mp hG
    have h₃ : ∀ σ ∈ N G, f σ ≤ (n + 1 + 1) ^ (facetDet V G - 1) := fun σ hσ => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hσ
      have := (facetDet_insert_erase_lt hr hw hV h₀ hG hτG hi).2
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h₄ : (N G).card ≤ n + 1 :=
      card_image_le.trans ((card_le_card hτG).trans (mem_facetSet.mp hG).2.le)
    have h₅ : facetDet V G = facetDet V G - 1 + 1 := by
      have := h₀ G hG
      omega
    calc ∑ σ ∈ N G, f σ ≤ (N G).card * (n + 1 + 1) ^ (facetDet V G - 1) := by
          simpa using sum_le_card_nsmul _ _ _ h₃
      _ ≤ (n + 1) * (n + 1 + 1) ^ (facetDet V G - 1) := Nat.mul_le_mul_right _ h₄
      _ < (n + 1 + 1) * (n + 1 + 1) ^ (facetDet V G - 1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ = f G := by
          change _ = (n + 1 + 1) ^ facetDet V G
          rw [h₅, pow_succ', ← h₅]
  calc facetWeight (stellarSubdivision K τ w) V ≤ ∑ σ ∈ A ∪ B.biUnion N, f σ :=
        sum_le_sum_of_subset h₁
    _ ≤ ∑ σ ∈ A, f σ + ∑ σ ∈ B.biUnion N, f σ := by
        rw [← sum_union_inter]
        exact Nat.le_add_right _ _
    _ ≤ ∑ σ ∈ A, f σ + ∑ G ∈ B, ∑ σ ∈ N G, f σ :=
        Nat.add_le_add_left (sum_biUnion_le_sum _ _ _) _
    _ < ∑ σ ∈ A, f σ + ∑ G ∈ B, f G :=
        Nat.add_lt_add_left (sum_lt_sum_of_nonempty ⟨G₀, mem_filter.mpr ⟨hG₀, hτ⟩⟩ h₂) _
    _ = facetWeight K V := by
        rw [add_comm]
        exact sum_filter_add_sum_filter_not _ _ _

end Facets

end TopComb.QuasitoricManifolds
