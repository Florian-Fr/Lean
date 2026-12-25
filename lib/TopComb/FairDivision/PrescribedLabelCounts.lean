module

public import TopComb.Basic.Defs
public import TopComb.FairDivision.Sperner

/-!
# Several Sperner colorings of one subdivision

The theorem of E. Babson, *Meunier conjecture*, arXiv:1209.0102: let `c i`, for `i` in a finite set
`I`, be Sperner colorings of a subdivision of the simplex on the vertex set `N`, and let `m i` be
nonnegative integers with sum `|N| - 1`. Then the subdivision has a face `σ` with more than `m i`
colors in the coloring `c i`, for every `i`, on which all colors of `N` occur.

As in the paper the subdivision is a finite simplicial complex `K` on a vertex set `V` with a
homeomorphism from the geometric realization of `K` to the simplex, such that the relative interior
of a face `A` goes to the relative interior of a face `f A` (`IsSimplexSubdivision`). A Sperner
coloring is a map `c : V → N` with `c(A) ⊆ f A` for all faces `A` (`IsSubdivisionColoring`). The
homeomorphism need not be affine on the faces.

* `exists_face_label_counts`: the theorem.
* `exists_face_label_counts_of_triangulation`: the theorem for finite geometric triangulations of
  the simplex.
* `exists_face_image_eq_univ`: Sperner's lemma for subdivisions, the case of one coloring.

**Proof.** The weights `(m i + 1 / |I|) / |N|` are positive with sum `1`. The corresponding convex
combination of the simplicial maps `|K| → |N|` given by the colorings, composed with the inverse of
the homeomorphism, is a self-map of the simplex which preserves all faces, so it is surjective. Let
`k` be a point that goes to the barycenter and `σ` the support of `k`. Each coordinate of the
barycenter is positive, so each color occurs on `σ`. The sum of the image of `k` under the coloring
`c i`, with its weight, over the colors of `c i` on `σ` is at most the number of these colors
divided by `|N|`; so there are at least `m i + 1 / |I|` of them.
-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace TopComb.FairDivision

variable {I N V : Type*} [Fintype I] [Fintype N]

/-! ### Convex combinations equal to the barycenter -/

/-- If points `L i` of the simplex on `N` with the weights `(m i + 1 / |I|) / |N|` have the
barycenter as their convex combination, then `L i` has more than `m i` positive coordinates, and
every coordinate is positive in some `L i`. -/
theorem label_counts_of_sum_eq_barycenter [Nonempty I] [Nonempty N] (m : I → ℕ) {L : I → N → ℝ}
    (hL : ∀ i, L i ∈ simplex N)
    (h : ∑ i, (((m i : ℝ) + (Fintype.card I : ℝ)⁻¹) / Fintype.card N) • L i = barycenter N) :
    (∀ i, m i < (Finset.univ.filter fun n => 0 < L i n).card) ∧ ∀ n, ∃ i, 0 < L i n := by
  classical
  have hN : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hI : 0 < (Fintype.card I : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Fintype.card_pos)
  set a : I → ℝ := fun i => ((m i : ℝ) + (Fintype.card I : ℝ)⁻¹) / Fintype.card N with ha
  have ha0 (i) : 0 ≤ a i := by positivity
  have hn (n : N) : ∑ i, a i * L i n = (Fintype.card N : ℝ)⁻¹ := by
    simpa [barycenter] using congrFun h n
  constructor
  · intro i
    set S := Finset.univ.filter fun n => 0 < L i n
    have hmass : ∑ n ∈ S, L i n = 1 := by
      rw [← (hL i).2]
      refine Finset.sum_subset (Finset.subset_univ _) fun n _ hnS => ?_
      exact le_antisymm (not_lt.1 fun hp => hnS (by simp [S, hp])) ((hL i).1 n)
    have hle (n : N) : a i * L i n ≤ (Fintype.card N : ℝ)⁻¹ := by
      rw [← hn n]
      exact Finset.single_le_sum (f := fun i => a i * L i n)
        (fun k _ => mul_nonneg (ha0 k) ((hL k).1 n)) (Finset.mem_univ i)
    have hb : a i ≤ S.card * (Fintype.card N : ℝ)⁻¹ := by
      calc a i = ∑ n ∈ S, a i * L i n := by rw [← Finset.mul_sum, hmass, mul_one]
        _ ≤ ∑ _n ∈ S, (Fintype.card N : ℝ)⁻¹ := Finset.sum_le_sum fun n _ => hle n
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [ha, ← div_eq_mul_inv] at hb
    have := (div_le_div_iff_of_pos_right hN).1 hb
    exact_mod_cast lt_of_lt_of_le (lt_add_of_pos_right (m i : ℝ) hI) this
  · intro n
    by_contra! hneg
    have h0 : ∑ i, a i * L i n = 0 := Finset.sum_eq_zero fun i _ => by
      rw [le_antisymm (hneg i) ((hL i).1 n), mul_zero]
    exact (inv_pos.2 hN).ne' ((hn n).symm.trans h0)

/-- The weights `(m i + 1 / |I|) / |N|` have sum `1` if the integers `m i` have sum `|N| - 1`. -/
theorem sum_label_weights [Nonempty I] [Nonempty N] {m : I → ℕ}
    (hm : ∑ i, m i + 1 = Fintype.card N) :
    ∑ i, ((m i : ℝ) + (Fintype.card I : ℝ)⁻¹) / Fintype.card N = 1 := by
  have hm' : ∑ i, (m i : ℝ) + 1 = Fintype.card N := by exact_mod_cast hm
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), hm',
    div_self (by exact_mod_cast Fintype.card_ne_zero)]

/-! ### Subdivisions given by a homeomorphism -/

variable [Fintype V]

/-- The simplicial complex `K` on `V` with the map `f` from faces to faces is a **subdivision of the
simplex** on `N`: a homeomorphism from the geometric realization of `K` to the simplex sends the
points with support `A` to points with support `f A`. -/
def IsSimplexSubdivision (K : Set (Finset V)) (f : Finset V → Finset N) : Prop :=
  ∃ h : Realization K ≃ₜ simplex N, ∀ k, supp (h k : N → ℝ) = f (supp (k : V → ℝ))

/-- A **Sperner coloring** of the subdivision `f` of the simplex on `N`: a map `c` of the vertices
with `c(A) ⊆ f A` for all faces `A`. -/
def IsSubdivisionColoring (K : Set (Finset V)) (f : Finset V → Finset N) (c : V → N) : Prop :=
  ∀ A ∈ K, ∀ v ∈ A, c v ∈ f A

variable [DecidableEq N]

/-- The simplicial map of geometric realizations of a map `c` of the vertices. -/
def coloringMap (c : V → N) (k : V → ℝ) : N → ℝ := ∑ v, k v • Pi.single (c v) 1

omit [Fintype N] in
theorem continuous_coloringMap (c : V → N) : Continuous (coloringMap c) := by
  unfold coloringMap; fun_prop

theorem coloringMap_mem (c : V → N) {k : V → ℝ} (h0 : ∀ v, 0 ≤ k v) (h1 : ∑ v, k v = 1) :
    coloringMap c k ∈ simplex N :=
  (convex_simplex N).sum_mem (fun v _ => h0 v) h1 fun v _ => single_mem_simplex (c v)

omit [Fintype N] in
theorem exists_mem_supp_of_coloringMap_ne_zero {c : V → N} {k : V → ℝ} {n : N}
    (h : coloringMap c k n ≠ 0) : ∃ v ∈ supp k, c v = n := by
  by_contra! hne
  refine h ?_
  simp only [coloringMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : k v = 0
  · rw [hv, zero_mul]
  · rw [Pi.single_eq_of_ne (hne v (by simp [supp, hv])).symm, mul_zero]

/-- **Babson's theorem** (E. Babson, *Meunier conjecture*, arXiv:1209.0102). Let `K` be a
subdivision of the simplex on `N` and let `c i`, `i ∈ I`, be Sperner colorings. If the integers `m i
≥ 0` have the sum `|N| - 1`, then there is a face `σ` of `K` such that `c i` has more than `m i`
colors on `σ` for every `i`, and every element of `N` is the color of a vertex of `σ` in some
coloring. -/
theorem exists_face_label_counts [Nonempty I] {K : Set (Finset V)} {f : Finset V → Finset N}
    (hK : IsSimplexSubdivision K f) {c : I → V → N} (hc : ∀ i, IsSubdivisionColoring K f (c i))
    {m : I → ℕ} (hm : ∑ i, m i + 1 = Fintype.card N) :
    ∃ σ ∈ K, (∀ i, m i < (σ.image (c i)).card) ∧ Finset.univ.biUnion (fun i => σ.image (c i)) =
      Finset.univ := by
  classical
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨h, hh⟩ := hK
  set a : I → ℝ := fun i => ((m i : ℝ) + (Fintype.card I : ℝ)⁻¹) / Fintype.card N with ha
  have ha0 (i) : 0 ≤ a i := by positivity
  set g : Realization K → N → ℝ := fun k => ∑ i, a i • coloringMap (c i) k with hg
  have hgmem (k : Realization K) (i) : coloringMap (c i) k ∈ simplex N :=
    coloringMap_mem (c i) k.2.1 k.2.2.1
  set F : (N → ℝ) → N → ℝ := fun x => if hx : x ∈ simplex N then g (h.symm ⟨x, hx⟩) else 0 with hF
  have hFx (x : simplex N) : F x = g (h.symm x) := by simp [hF, x.2]
  have hcont : ContinuousOn F (simplex N) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (simplex N).domRestrict F = g ∘ h.symm := funext hFx
    rw [this]
    refine Continuous.comp ?_ h.symm.continuous
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_coloringMap (c i)).comp continuous_subtype_val).const_smul (a i)
  obtain ⟨x, hx, hxb⟩ := simplex_surjective hcont
    (fun x hx => by
      rw [hFx ⟨x, hx⟩]
      exact (convex_simplex N).sum_mem (fun i _ => ha0 i) (sum_label_weights hm) fun i _ =>
        hgmem _ i)
    (fun x hx n hn => by
      rw [hFx ⟨x, hx⟩]
      simp only [hg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_contra hne
      obtain ⟨v, hv, rfl⟩ := exists_mem_supp_of_coloringMap_ne_zero (right_ne_zero_of_mul hne)
      have := hc i _ (h.symm ⟨x, hx⟩).2.2.2 v hv
      rw [← hh, h.apply_symm_apply] at this
      simp [supp, hn] at this)
    (barycenter_mem (ι := N))
  rw [hFx ⟨x, hx⟩] at hxb
  set k := h.symm ⟨x, hx⟩
  obtain ⟨h1, h2⟩ := label_counts_of_sum_eq_barycenter m (hgmem k) hxb
  refine ⟨supp (k : V → ℝ), k.2.2.2, fun i => (h1 i).trans_le (Finset.card_le_card fun n hn => ?_),
    Finset.eq_univ_iff_forall.2 fun n => ?_⟩
  · obtain ⟨v, hv, hvn⟩ :=
      exists_mem_supp_of_coloringMap_ne_zero (Finset.mem_filter.1 hn).2.ne'
    exact Finset.mem_image.2 ⟨v, hv, hvn⟩
  · obtain ⟨i, hi⟩ := h2 n
    obtain ⟨v, hv, hvn⟩ := exists_mem_supp_of_coloringMap_ne_zero hi.ne'
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image.2 ⟨v, hv, hvn⟩⟩

/-- **Sperner's lemma** for a subdivision of the simplex given by a homeomorphism: every Sperner
coloring has a face on which all colors occur. -/
theorem exists_face_image_eq_univ [Nonempty N] {K : Set (Finset V)} {f : Finset V → Finset N}
    (hK : IsSimplexSubdivision K f) {c : V → N} (hc : IsSubdivisionColoring K f c) :
    ∃ σ ∈ K, σ.image c = Finset.univ := by
  obtain ⟨σ, hσ, -, h⟩ := exists_face_label_counts (I := Unit) hK (fun _ => hc)
    (m := fun _ => Fintype.card N - 1) (by
      have := Fintype.card_pos (α := N)
      simp; omega)
  exact ⟨σ, hσ, by simpa using h⟩

/-! ### Geometric triangulations -/

omit [Fintype V] [DecidableEq N] in
/-- **Babson's theorem** for finite geometric triangulations of the standard simplex: if the
integers `m i ≥ 0` have the sum `n`, some face has more than `m i` labels in the Sperner labeling `ℓ
i`, for every `i`, and every label occurs on it. -/
theorem exists_face_label_counts_of_triangulation {n r : ℕ}
    {T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ)} (hfin : T.faces.Finite)
    (hspace : T.space = simplex (Fin (n + 1))) (ℓ : Fin (r + 1) → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (hℓ : ∀ i, IsSpernerLabeling T (ℓ i)) (m : Fin (r + 1) → ℕ) (hm : ∑ i, m i = n) :
    ∃ s ∈ T.faces, (∀ i, m i < (s.image (ℓ i)).card) ∧ ∀ j, ∃ i, j ∈ s.image (ℓ i) := by
  classical
  obtain ⟨x, hx, hxb⟩ := weighted_labelingMap_surjective hfin hspace ℓ hℓ
    (fun i => ((m i : ℝ) + (Fintype.card (Fin (r + 1)) : ℝ)⁻¹) / Fintype.card (Fin (n + 1)))
    (fun i => by positivity) (sum_label_weights (by simp [hm])) barycenter_mem
  obtain ⟨h1, h2⟩ := label_counts_of_sum_eq_barycenter m
    (fun i => labelingMap_mem hfin hspace (ℓ i) hx) hxb
  obtain ⟨s, hs, hxs⟩ := T.mem_space_iff.mp (hspace ▸ hx)
  have hmem {i j} (h : 0 < labelingMap T hfin (ℓ i) x j) : j ∈ s.image (ℓ i) := by
    by_contra hj
    exact h.ne' (labelingMap_zero_of_not_mem_image hfin (ℓ i) hs hxs hj)
  exact ⟨s, hs, fun i => (h1 i).trans_le (Finset.card_le_card fun j hj =>
    hmem (Finset.mem_filter.1 hj).2), fun j => (h2 j).imp fun i hi => hmem hi⟩

end TopComb.FairDivision
