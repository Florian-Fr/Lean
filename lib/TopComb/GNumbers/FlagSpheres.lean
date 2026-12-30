module

public import TopComb.ComplexClasses.ConstructibleSpheres
public import TopComb.GNumbers.StarFunctionals

/-!
# Stresses on the stars of several faces, and flag spheres

Affine `i`-stresses on the stars of faces are linearly independent if the faces satisfy a triangular
condition.

* `TopComb.GNumbers.card_le_finrank_of_functionals`: if functionals on the space of affine
  `i`-stresses and monomials of degree `i` form a triangular matrix with nonzero diagonal, then
  their number is at most the dimension of the space.
* `TopComb.GNumbers.card_le_finrank_of_faces`: let `G_a` be faces whose links have nonzero affine
  `i`-stresses, and `ρ_a ⊆ G_a` sets with at most `i` elements. If `ρ_b ∪ G_a` is not a face for
  `a ≠ b` with `r b ≤ r a`, for a function `r` with values in the natural numbers, then the number
  of the faces `G_a` is at most the dimension of the space of affine `i`-stresses.
* `TopComb.GNumbers.exists_notMem_pair`: in a flag complex in which every face of codimension one is
  in two facets, every face `F` that is not a facet has two extensions `F ∪ {u}`, `F ∪ {w}` by
  vertices that are not adjacent.
* `TopComb.GNumbers.IsSphereInClass.mul_card_le_gNumber`: **`g_i ≥ (d + 1 - 2 i) α`** for the flag
  homology spheres of dimension `d` and `2 ≤ i ≤ d / 2`, where `α` is the independence number of the
  graph.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GNumbers

universe u v

section Independent

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] {L : PreAbstractSimplicialComplex ι}
  {d : ℕ}

/-- **Triangular families of affine stresses.** Let `φ_a` be functionals that vanish on the ideal
`stressIdeal k L d`, and `m_a` monomials of degree `i` with `φ_a (m_a) ≠ 0`, and `φ_a (m_b) = 0` for
all `b ≠ a` with `r b ≤ r a`. Then the number of indices is at most the dimension of the space of
affine `i`-stresses. -/
theorem card_le_finrank_of_functionals {κ : Type*} [Fintype κ] {i : ℕ}
    (φ : κ → MvPolynomial ι (GenericField k ι (d + 1)) →ₗ[GenericField k ι (d + 1)]
      GenericField k ι (d + 1)) (m : κ → ι →₀ ℕ) (r : κ → ℕ)
    (h0 : ∀ a, ∀ p ∈ stressIdeal k L d, φ a p = 0) (hm : ∀ a, (m a).degree = i)
    (h1 : ∀ a, φ a (monomial (m a) 1) ≠ 0)
    (h2 : ∀ a b, a ≠ b → r b ≤ r a → φ a (monomial (m b) 1) = 0) :
    Fintype.card κ ≤ finrank (GenericField k ι (d + 1)) (stressPiece k L d i) := by
  let I := (stressIdeal k L d).restrictScalars (GenericField k ι (d + 1))
  let y : κ → stressPiece k L d i := fun a =>
    ⟨I.mkQ (monomial (m a) 1), _, isHomogeneous_monomial _ (hm a), rfl⟩
  have hy : LinearIndependent (GenericField k ι (d + 1)) y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h3 : ∑ a, g a • monomial (m a) 1 ∈ stressIdeal k L d := by
      refine mkQ_eq_zero_iff.mp ?_
      have h4 := congrArg Subtype.val hg
      rw [Submodule.coe_sum] at h4
      rw [map_sum]
      simp only [map_smul]
      exact h4
    classical
    by_contra! hne
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun a => g a ≠ 0) r
      (hne.imp fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
    have h4 := h0 a _ h3
    rw [map_sum, Finset.sum_eq_single a] at h4
    · rw [map_smul, smul_eq_mul] at h4
      exact (mul_eq_zero.mp h4).elim (Finset.mem_filter.mp ha).2 (h1 a)
    · intro b _ hb
      by_cases hgb : g b = 0
      · rw [hgb, zero_smul, map_zero]
      · rw [map_smul, h2 a b hb.symm (hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩)),
          smul_zero]
    · exact fun h => absurd (Finset.mem_univ a) h
  exact hy.fintype_card_le_finrank

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The union of a face of the closed star of `σ` and `σ` is a face. -/
theorem union_mem_of_mem_closedStar {σ ρ τ : Finset ι} (hσ : σ ∈ L) (hρ : ρ ⊆ τ)
    (hτ : τ ∈ augFaces (closedStar L σ)) : ρ ∪ σ ∈ L := by
  rcases hτ with rfl | hτ
  · rwa [Finset.subset_empty.mp hρ, Finset.empty_union]
  · exact (L.isRelLowerSet_faces (mem_closedStar.mp hτ).2).2 (Finset.union_subset_union_left hρ)
      ((L.isRelLowerSet_faces hσ).1.mono Finset.subset_union_right)

/-- **Affine stresses on the stars of several faces.** Let `G_a` be faces of `L` whose links have
nonzero affine `i`-stresses, and `ρ_a ⊆ G_a` sets with at most `i` elements, such that `ρ_b ∪ G_a`
is not a face for all `a ≠ b` with `r b ≤ r a`. Then the number of indices is at most the dimension
of the space of affine `i`-stresses of `L`. -/
theorem card_le_finrank_of_faces {κ : Type*} [Fintype κ] {i : ℕ} (G ρ : κ → Finset ι) (r : κ → ℕ)
    (hG : ∀ a, G a ∈ L) (hρ : ∀ a, ρ a ⊆ G a) (hc : ∀ a, (ρ a).card ≤ i)
    (hi : ∀ a, i + (G a).card ≤ d + 1)
    (h : ∀ a, stressPiece k (link L (G a)) (d - (G a).card) i ≠ ⊥)
    (hne : ∀ a b, a ≠ b → r b ≤ r a → ρ b ∪ G a ∉ L) :
    Fintype.card κ ≤ finrank (GenericField k ι (d + 1)) (stressPiece k L d i) := by
  choose φ _ h2 h3 h4 using fun a => exists_functional_closedStar_monomial (hG a) (hi a) (h a)
  choose m h5 h6 h7 using fun a => h4 a (ρ a) (hρ a) (hc a)
  exact card_le_finrank_of_functionals φ m r h2 h5 h7 fun a b hab hr =>
    h3 a _ (fun hs => hne a b hab hr (union_mem_of_mem_closedStar (hG a) (h6 b) hs)) _

end Independent

/-! ### Flag complexes -/

section Flag

variable {ι : Type*} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **Nonadjacent vertices in links.** Let `L` be a pure complex of dimension `d` all of whose
missing faces have at most two vertices, such that every face with `d` vertices is in exactly two
facets. For every face `F` with at most `d` vertices there are vertices `u, w ∉ F` that are not
adjacent, such that `F ∪ {u}` and `F ∪ {w}` are faces. -/
theorem exists_notMem_pair (hp : IsPure L d)
    (h2 : ∀ ρ ∈ L, ρ.card = d → (L.incidentFacets d ρ).encard = 2)
    (hflag : ∀ t, Leray.IsMissingFace (augFaces L) t → t.card ≤ 2) {F : Finset ι} (hF : F ∈ L)
    (hc : F.card ≤ d) :
    ∃ u w, u ∉ F ∧ w ∉ F ∧ insert u F ∈ L ∧ insert w F ∈ L ∧ {w, u} ∉ L := by
  obtain ⟨Φ, hΦ, hFΦ, hcΦ⟩ := hp.exists_coface hF
  obtain ⟨u, huΦ, huF⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show F.card < Φ.card by omega)
  have hFu : F ⊆ Φ.erase u := Finset.subset_erase.mpr ⟨hFΦ, huF⟩
  have hR : Φ.erase u ∈ L := (L.isRelLowerSet_faces hΦ).2 (Finset.erase_subset _ _)
    ((L.isRelLowerSet_faces hF).1.mono hFu)
  have hRc : (Φ.erase u).card = d := by rw [Finset.card_erase_of_mem huΦ]; omega
  obtain ⟨Ψ, hΨ, hne⟩ : ∃ Ψ ∈ L.incidentFacets d (Φ.erase u), Ψ ≠ Φ := by
    by_contra! hno
    have h3 := Set.encard_le_encard (show L.incidentFacets d (Φ.erase u) ⊆ {Φ} from hno)
    rw [h2 _ hR hRc, Set.encard_singleton] at h3
    exact absurd h3 (by decide)
  obtain ⟨hΨL, hRΨ, hΨc⟩ := mem_incidentFacets_iff.mp hΨ
  obtain ⟨w, hwΨ, hwR⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Φ.erase u).card < Ψ.card by omega)
  have hΨe : insert w (Φ.erase u) = Ψ := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hwΨ hRΨ) (by rw [Finset.card_insert_of_notMem hwR]; omega)
  have hwu : w ≠ u := by
    rintro rfl
    exact hne (hΨe.symm.trans (Finset.insert_erase huΦ))
  have hwΦ : w ∉ Φ := fun h => hwR (Finset.mem_erase.mpr ⟨hwu, h⟩)
  refine ⟨u, w, huF, fun h => hwΦ (hFΦ h), ?_, ?_, fun hwuL => ?_⟩
  · exact (L.isRelLowerSet_faces hΦ).2 (Finset.insert_subset huΦ hFΦ) (Finset.insert_nonempty _ _)
  · exact (L.isRelLowerSet_faces hΨL).2 (Finset.insert_subset hwΨ (hFu.trans hRΨ))
      (Finset.insert_nonempty _ _)
  · have hbig : insert w Φ ∉ augFaces L := by
      rintro (h | h)
      · exact Finset.insert_ne_empty _ _ h
      · obtain ⟨t, ht, hst, htc⟩ := hp.exists_coface h
        have := Finset.card_le_card hst
        rw [Finset.card_insert_of_notMem hwΦ] at this
        omega
    obtain ⟨t, htsub, ht⟩ := Leray.exists_isMissingFace_subset hbig
    have h3 : u ∈ t := by
      by_contra hut
      refine ht.1 (augFaces_down Ψ (.inr hΨL) t fun x hx => ?_)
      rcases Finset.mem_insert.mp (htsub hx) with rfl | hxΦ
      · exact hwΨ
      · exact hRΨ (Finset.mem_erase.mpr ⟨fun h => hut (h ▸ hx), hxΦ⟩)
    have h4 : w ∈ t := by
      by_contra hwt
      exact ht.1 (augFaces_down Φ (.inr hΦ) t fun x hx =>
        (Finset.mem_insert.mp (htsub hx)).resolve_left fun h => hwt (h ▸ hx))
    have h5 : {w, u} = t := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset h4 (Finset.singleton_subset_iff.mpr h3))
      (by rw [Finset.card_pair hwu]; exact hflag t ht)
    exact ht.1 (h5 ▸ .inr hwuL)

/-- Let every face `F` of `L` with at most `m` vertices have two extensions by vertices that are not
adjacent. For a face `F` with `F.card + n ≤ m + 1` and `v ∈ F` there are `n + 1` faces `G_a ⊇ F`
with at most `F.card + n` vertices, and sets `ρ_a ⊆ G_a` with at most two elements that contain `v`,
such that `ρ_b ∪ G_a` is not a face for `b < a`. -/
theorem exists_triangular_faces {m : ℕ} (hL : ∀ F ∈ L, F.card ≤ m →
      ∃ u w, u ∉ F ∧ w ∉ F ∧ insert u F ∈ L ∧ insert w F ∈ L ∧ {w, u} ∉ L)
    {v : ι} (n : ℕ) {F : Finset ι} (hF : F ∈ L) (hv : v ∈ F) (hc : F.card + n ≤ m + 1) :
    ∃ G ρ : Fin (n + 1) → Finset ι, ∀ a, G a ∈ L ∧ F ⊆ G a ∧ (G a).card ≤ F.card + n ∧
      v ∈ ρ a ∧ ρ a ⊆ G a ∧ (ρ a).card ≤ 2 ∧ ∀ b < a, ρ b ∪ G a ∉ L := by
  induction n generalizing F with
  | zero =>
    refine ⟨fun _ => F, fun _ => {v}, fun a => ⟨hF, subset_rfl, le_rfl, Finset.mem_singleton_self v,
      Finset.singleton_subset_iff.mpr hv, by simp, fun b hb => ?_⟩⟩
    omega
  | succ n ih =>
    obtain ⟨u, w, huF, hwF, hu, hw, huw⟩ := hL F hF (by omega)
    have hcu := Finset.card_insert_of_notMem huF
    have hcw := Finset.card_insert_of_notMem hwF
    obtain ⟨G, ρ, h⟩ := ih hu (Finset.mem_insert_of_mem hv) (by omega)
    refine ⟨Fin.cons (insert w F) G, Fin.cons {v, w} ρ, fun a => ?_⟩
    refine Fin.cases ?_ (fun a => ?_) a
    · simp only [Fin.cons_zero]
      refine ⟨hw, Finset.subset_insert _ _, by omega, Finset.mem_insert_self _ _, ?_,
        Finset.card_le_two, fun b hb => absurd hb (Fin.not_lt_zero b)⟩
      exact Finset.insert_subset (Finset.mem_insert_of_mem hv)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    · simp only [Fin.cons_succ]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h a
      refine ⟨h1, (Finset.subset_insert _ _).trans h2, by omega, h4, h5, h6, fun b => ?_⟩
      refine Fin.cases (fun _ hmem => huw ?_) (fun b hb => ?_) b
      · rw [Fin.cons_zero] at hmem
        refine (L.isRelLowerSet_faces hmem).2 ?_ (Finset.insert_nonempty _ _)
        refine Finset.insert_subset (Finset.mem_union_left _ (by simp))
          (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (h2 ?_)))
        exact Finset.mem_insert_self _ _
      · rw [Fin.cons_succ]
        exact h7 b (Fin.succ_lt_succ_iff.mp hb)

end Flag

/-! ### Flag spheres -/

section Spheres

variable {k : Type u} [Field k] {ι : Type v} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
  {d : ℕ}

/-- **Independent sets in flag complexes.** Let `L` be a finite pure complex of dimension `d` all of
whose missing faces have at most two vertices, such that every face with `d` vertices is in exactly
two facets, and let `2 ≤ i` and `2 i ≤ d`. If the links of all faces with at most `d + 1 - 2 i`
vertices have nonzero affine `i`-stresses, then the dimension of the space of affine `i`-stresses of
`L` is at least `d + 1 - 2 i` times the number of elements of any independent set of vertices. -/
theorem mul_card_le_finrank_stressPiece [Fintype ι] (hp : IsPure L d)
    (h2 : ∀ ρ ∈ L, ρ.card = d → (L.incidentFacets d ρ).encard = 2)
    (hflag : ∀ t, Leray.IsMissingFace (augFaces L) t → t.card ≤ 2) {i : ℕ} (hi : 2 ≤ i)
    (hid : 2 * i ≤ d)
    (h : ∀ G ∈ L, G.card + 2 * i ≤ d + 1 → stressPiece k (link L G) (d - G.card) i ≠ ⊥)
    {I : Finset ι} (hI : ∀ v ∈ I, {v} ∈ L) (hind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → {v, w} ∉ L) :
    (d + 1 - 2 * i) * I.card ≤ finrank (GenericField k ι (d + 1)) (stressPiece k L d i) := by
  obtain ⟨n, hn⟩ : ∃ n, d + 1 - 2 * i = n + 1 := ⟨d - 2 * i, by omega⟩
  choose G ρ h1 using fun v : I => exists_triangular_faces (m := d)
    (fun F hF hc => exists_notMem_pair hp h2 hflag hF hc) n (hI v v.2)
    (Finset.mem_singleton_self v.1) (by rw [Finset.card_singleton]; omega)
  simp only [Finset.card_singleton, Finset.singleton_subset_iff] at h1
  have h3 := card_le_finrank_of_faces (k := k) (L := L) (d := d) (i := i)
    (fun a : I × Fin (n + 1) => G a.1 a.2) (fun a => ρ a.1 a.2) (fun a => a.2)
    (fun a => (h1 a.1 a.2).1) (fun a => (h1 a.1 a.2).2.2.2.2.1)
    (fun a => (h1 a.1 a.2).2.2.2.2.2.1.trans hi)
    (fun a => by have := (h1 a.1 a.2).2.2.1; omega)
    (fun a => h _ (h1 a.1 a.2).1 (by have := (h1 a.1 a.2).2.2.1; omega)) ?_
  · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h3
    rwa [hn, mul_comm]
  · rintro ⟨v, a⟩ ⟨w, b⟩ hab hr hmem
    by_cases hvw : v = w
    · subst hvw
      refine (h1 v a).2.2.2.2.2.2 b (lt_of_le_of_ne hr fun h => hab ?_) hmem
      rw [h]
    · refine hind v v.2 w w.2 (fun h => hvw (Subtype.ext h)) ?_
      refine (L.isRelLowerSet_faces hmem).2 ?_ (Finset.insert_nonempty _ _)
      exact Finset.insert_subset (Finset.mem_union_right _ (h1 v a).2.1)
        (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (h1 w b).2.2.2.1))

/-- **The g-numbers of flag spheres and independent sets of vertices** (Theorem 5.1 (2) of
arXiv:2604.16905). Let `L` be a flag homology sphere of dimension `d` over a field of characteristic
two, for example the field with two elements, `2 ≤ i` and `2 i ≤ d`. Then
`g_i(L) ≥ (d + 1 - 2 i) α` for the number `α` of elements of any set of vertices of `L` such that no
two of them are joined by an edge. -/
theorem IsSphereInClass.mul_card_le_gNumber [CharP k 2] [Finite ι] (h : IsSphereInClass k 1 d L)
    {i : ℕ} (hi : 2 ≤ i) (hid : 2 * i ≤ d) {I : Finset ι} (hI : ∀ v ∈ I, {v} ∈ L)
    (hind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → {v, w} ∉ L) :
    ((d : ℤ) + 1 - 2 * i) * I.card ≤ gNumber L (d + 1) i := by
  have := Fintype.ofFinite ι
  rw [← finrank_stressPiece h.isGorensteinStar (by omega)]
  have h1 := mul_card_le_finrank_stressPiece (k := k) h.isGorensteinStar.isHomologyManifold.isPure
    (fun ρ hρ hc => h.isGorensteinStar.encard_incidentFacets (.inr hρ) hc)
    h.card_le_of_isMissingFace hi hid
    (fun G hG hc => h.stressPiece_link hG (by omega) (by omega)) hI hind
  zify [show 2 * i ≤ d + 1 by omega] at h1
  exact h1

/-- The independence number of the graph of a finite complex is the number of elements of a set of
vertices such that no two of them are joined by an edge. -/
theorem exists_card_eq_indepNum [Finite ι] (L : PreAbstractSimplicialComplex ι) :
    ∃ I : Finset ι, (∀ v ∈ I, {v} ∈ L) ∧ (∀ v ∈ I, ∀ w ∈ I, v ≠ w → {v, w} ∉ L) ∧
      I.card = ((Expansion.skeletonGraph L.faces).induce {v | {v} ∈ L}).indepNum := by
  have := Fintype.ofFinite {v | {v} ∈ L}
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum
    (G := (Expansion.skeletonGraph L.faces).induce {v | {v} ∈ L})
  refine ⟨s.map (Function.Embedding.subtype _), fun v hv => ?_, fun v hv w hw hne hvw => ?_,
    (Finset.card_map _).trans hs.card_eq⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hv
    exact v.2
  · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    exact hs.isIndepSet hv' hw' (fun h => hne (congrArg _ h)) ⟨hne, hvw⟩

/-- **The g-numbers of flag spheres and the independence number** (Theorem 5.1 (2) of
arXiv:2604.16905): `g_i(L) ≥ (d + 1 - 2 i) α(L)` for the flag homology spheres `L` of dimension `d`
over a field of characteristic two and `2 ≤ i ≤ d / 2`, where `α(L)` is the independence number of
the graph of `L`. -/
theorem IsSphereInClass.mul_indepNum_le_gNumber [CharP k 2] [Finite ι]
    (h : IsSphereInClass k 1 d L) {i : ℕ} (hi : 2 ≤ i) (hid : 2 * i ≤ d) :
    ((d : ℤ) + 1 - 2 * i) * ((Expansion.skeletonGraph L.faces).induce {v | {v} ∈ L}).indepNum ≤
      gNumber L (d + 1) i := by
  obtain ⟨I, hI, hind, hc⟩ := exists_card_eq_indepNum L
  rw [← hc]
  exact h.mul_card_le_gNumber hi hid hI hind

end Spheres

end TopComb.GNumbers
