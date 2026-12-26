module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Finset

/-!
# Line shellings

The combinatorial core of the shellings of H. Bruggesser and P. Mani, *Shellable decompositions of
cells and spheres*, Math. Scand. 29 (1971), 197–205, for simplicial complexes with a convexity
structure: points `p v` of a real vector space and, for each facet `F j`, a linear functional `a j`
with `a j ≤ 1` on all points and equality exactly on the vertices of `F j`. If each ridge lies in a
second facet, then for a generic vector `c` the facets ordered by decreasing values `a j c` are a
shelling. For the boundary of a simplicial polytope with `0` in its interior the functionals `a j`
are the vertices of the polar polytope, and this is the order in which the line through `0` in
direction `c` meets the facet hyperplanes.

* `TopComb.FaceNumbers.FacetFunctionals`: the hypotheses.
* `TopComb.FaceNumbers.FacetFunctionals.isShellingOrder`: the order is a shelling.
* `TopComb.FaceNumbers.FacetFunctionals.restrictionSet_neg`: for `-c` in place of `c` the
  restriction sets are the complements in the facets.
* `TopComb.FaceNumbers.FacetFunctionals.hNumber_sub_eq`: hence `h_{d-i} = h_i`.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.FaceNumbers

variable {ι W J : Type*} [AddCommGroup W] [Module ℝ W]

/-- A family of `(d + 1)`-element sets `F j` with points `p v` and linear functionals `a j` such
that `a j ≤ 1` on the points of all sets with equality exactly on `F j`, every ridge `F j \ {v}`
lies in another set, and `c` is a vector in the span of the points of each `F j` on which the
functionals `a j` take distinct values. -/
structure FacetFunctionals (d : ℕ) (F : J → Finset ι) (p : ι → W) (a : J → W →ₗ[ℝ] ℝ)
    (c : W) : Prop where
  card_eq : ∀ j, (F j).card = d + 1
  le_one : ∀ i j, ∀ v ∈ F i, a j (p v) ≤ 1
  eq_one_iff : ∀ i j, ∀ v ∈ F i, (a j (p v) = 1 ↔ v ∈ F j)
  exists_ridge : ∀ j, ∀ v ∈ F j, ∃ k, k ≠ j ∧ ∀ w ∈ F j, w ≠ v → w ∈ F k
  mem_span : ∀ j, c ∈ Submodule.span ℝ (p '' F j)
  injective : Function.Injective fun j => a j c

namespace FacetFunctionals

variable {d : ℕ} {F : J → Finset ι} {p : ι → W} {a : J → W →ₗ[ℝ] ℝ} {c : W}

theorem neg (h : FacetFunctionals d F p a c) : FacetFunctionals d F p a (-c) where
  card_eq := h.card_eq
  le_one := h.le_one
  eq_one_iff := h.eq_one_iff
  exists_ridge := h.exists_ridge
  mem_span j := neg_mem (h.mem_span j)
  injective i j hij := h.injective (by simpa using hij)

/-- Coordinates of `c` with respect to the points of `F j`: the differences `a k c - a j c`. -/
theorem exists_coord (h : FacetFunctionals d F p a c) (j : J) :
    ∃ x : ι → ℝ, ∀ k, a k c - a j c = ∑ v ∈ F j, x v * (a k (p v) - 1) := by
  classical
  obtain ⟨y, hy⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).mp (h.mem_span j)
  obtain ⟨x, hx⟩ : ∃ x : ι → ℝ, ∑ v ∈ F j, x v • p v = c := by
    refine ⟨fun v => if hv : v ∈ F j then y ⟨v, hv⟩ else 0, ?_⟩
    rw [← hy, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun v _ => by simp
  refine ⟨x, fun k => ?_⟩
  rw [← hx, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [map_smul, map_smul, (h.eq_one_iff j j v hv).mpr hv, smul_eq_mul, smul_eq_mul]
  ring

/-- Across the ridge `F j \ {v}` the value of the functionals at `c` changes with the sign of the
coordinate of `c` at `v`. -/
theorem sub_eq_of_ridge (h : FacetFunctionals d F p a c) {j k : J} {v : ι} (hv : v ∈ F j)
    (hk : k ≠ j) (hr : ∀ w ∈ F j, w ≠ v → w ∈ F k) {x : ι → ℝ}
    (hx : ∀ k, a k c - a j c = ∑ v ∈ F j, x v * (a k (p v) - 1)) :
    a k c - a j c = x v * (a k (p v) - 1) ∧ a k (p v) < 1 ∧ v ∉ F k := by
  have h1 : a k c - a j c = x v * (a k (p v) - 1) := by
    rw [hx k]
    refine Finset.sum_eq_single v (fun w hw hwv => ?_) fun h => absurd hv h
    rw [(h.eq_one_iff j k w hw).mpr (hr w hw hwv), sub_self, mul_zero]
  have h2 : a k (p v) ≠ 1 := fun h' => hk (h.injective (sub_eq_zero.mp (by
    rw [h1, h', sub_self, mul_zero])))
  exact ⟨h1, lt_of_le_of_ne (h.le_one j k v hv) h2, fun hvk => h2 ((h.eq_one_iff j k v hv).mpr hvk)⟩

/-- If `a j c < a i c`, there are a vertex `v` of `F j` outside `F i` and a set `F k` that contains
the ridge `F j \ {v}` and has `a j c < a k c`. -/
theorem exists_ridge_of_lt (h : FacetFunctionals d F p a c) {i j : J} (hij : a j c < a i c) :
    ∃ v ∈ F j, v ∉ F i ∧ ∃ k, a j c < a k c ∧ v ∉ F k ∧ ∀ w ∈ F j, w ≠ v → w ∈ F k := by
  obtain ⟨x, hx⟩ := h.exists_coord j
  obtain ⟨v, hv, hpos⟩ := Finset.exists_lt_of_sum_lt (s := F j) (f := fun _ => (0 : ℝ))
    (g := fun v => x v * (a i (p v) - 1)) (by
      rw [Finset.sum_const_zero, ← hx i]; exact sub_pos.mpr hij)
  have hle := h.le_one j i v hv
  have hvi : v ∉ F i := fun hvi => by
    rw [(h.eq_one_iff j i v hv).mpr hvi, sub_self, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hxv : x v < 0 := by
    by_contra hxv
    exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hxv) (by linarith)))
  obtain ⟨k, hk, hr⟩ := h.exists_ridge j v hv
  obtain ⟨h1, h2, h3⟩ := h.sub_eq_of_ridge hv hk hr hx
  exact ⟨v, hv, hvi, k, sub_pos.mp (h1 ▸ mul_pos_of_neg_of_neg hxv (by linarith)), h3, hr⟩

variable {m : ℕ} {e : Fin m ≃ J}

/-- **Line shellings.** The facets in the order of decreasing values of the functionals at a generic
vector are a shelling. -/
theorem isShellingOrder (h : FacetFunctionals d F p a c) (he : StrictAnti fun i => a (e i) c) :
    IsShellingOrder d (F ∘ e) := by
  classical
  refine isShellingOrder_iff_finset.mpr ⟨fun j => h.card_eq _, fun i j hij => ?_⟩
  obtain ⟨v, hv, hvi, k, hk, hvk, hr⟩ := h.exists_ridge_of_lt (he hij)
  have hker : F k ∩ F (e j) = (F (e j)).erase v := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun hw => ⟨fun hwv => hvk (hwv ▸ hw.1), hw.2⟩, fun hw => ⟨hr w hw.2 hw.1, hw.2⟩⟩
  refine ⟨e.symm k, v, ?_, hv, ?_, ?_⟩
  · exact he.lt_iff_gt.mp (by simpa using hk)
  · simp only [Function.comp_apply, Equiv.apply_symm_apply, hker]
    exact fun w hw => Finset.mem_erase.mpr
      ⟨fun hwv => hvi (hwv ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
  · simpa using hker

/-- The restriction sets of the line shelling. -/
theorem mem_restrictionSet_iff (he : StrictAnti fun i => a (e i) c) {j : Fin m} {v : ι} :
    v ∈ restrictionSet (F ∘ e) j ↔
      v ∈ F (e j) ∧ ∃ k, a (e j) c < a k c ∧ ∀ w ∈ F (e j), w ≠ v → w ∈ F k := by
  classical
  rw [mem_restrictionSet_iff_erase_subset]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨i, hi, hs⟩
    exact ⟨e i, he hi, fun w hw hwv => hs (Finset.mem_erase.mpr ⟨hwv, hw⟩)⟩
  · rintro ⟨k, hk, hr⟩
    refine ⟨e.symm k, he.lt_iff_gt.mp (by simpa using hk), fun w hw => ?_⟩
    simpa using hr w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)

/-- The line shelling in the opposite direction: the restriction sets are the complements in the
facets. -/
theorem restrictionSet_neg [DecidableEq ι] (h : FacetFunctionals d F p a c)
    (he : StrictAnti fun i => a (e i) c) {e' : Fin m ≃ J} (he' : StrictAnti fun i => a (e' i) (-c))
    {i j : Fin m} (hij : e i = e' j) :
    restrictionSet (F ∘ e') j = F (e i) \ restrictionSet (F ∘ e) i := by
  ext v
  rw [mem_restrictionSet_iff he', Finset.mem_sdiff, mem_restrictionSet_iff he, ← hij]
  refine and_congr_right fun hv => ?_
  obtain ⟨x, hx⟩ := h.exists_coord (e i)
  obtain ⟨k, hk, hr⟩ := h.exists_ridge (e i) v hv
  obtain ⟨h1, h2, -⟩ := h.sub_eq_of_ridge hv hk hr hx
  simp only [map_neg, neg_lt_neg_iff]
  constructor
  · rintro ⟨l, hl, hrl⟩ ⟨-, l', hl', hrl'⟩
    obtain ⟨h3, h4, -⟩ := h.sub_eq_of_ridge hv (fun h => (h ▸ hl).false) hrl hx
    obtain ⟨h5, h6, -⟩ := h.sub_eq_of_ridge hv (fun h => (h ▸ hl').false) hrl' hx
    have h7 : 0 < x v := by
      by_contra hxv
      have := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hxv) (by linarith : a l (p v) - 1 ≤ 0)
      linarith
    have := mul_neg_of_pos_of_neg h7 (by linarith : a l' (p v) - 1 < 0)
    linarith
  · intro hn
    refine ⟨k, lt_of_le_of_ne (not_lt.mp fun hlt => hn ⟨hv, k, hlt, hr⟩) fun heq => hk ?_, hr⟩
    exact h.injective heq

/-- Orders of a finite index set by decreasing values. -/
theorem exists_strictAnti [Fintype J] {f : J → ℝ} (hf : Function.Injective f) :
    ∃ e : Fin (Fintype.card J) ≃ J, StrictAnti (f ∘ e) := by
  classical
  let _ : LinearOrder J := LinearOrder.lift' (fun j => -f j) (neg_injective.comp hf)
  let e := Fintype.orderIsoFinOfCardEq J rfl
  exact ⟨e.toEquiv, fun i j hij => neg_lt_neg_iff.mp (e.strictMono hij)⟩

variable [Fintype J]

/-- A complex generated by facets with functionals and a generic vector is shellable. -/
theorem isShellable (h : FacetFunctionals d F p a c) {K : PreAbstractSimplicialComplex ι}
    (hK : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ ∃ j, σ ⊆ F j) : K.IsShellable d := by
  obtain ⟨e, he⟩ := exists_strictAnti h.injective
  refine isShellable_iff.mpr ⟨_, F ∘ e, h.isShellingOrder he, SetLike.ext fun σ => ?_⟩
  rw [hK, mem_ofFacets_iff]
  exact and_congr_right fun _ => ⟨fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩,
    fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩

/-- **The Dehn–Sommerville equations** for a complex with functionals and a generic vector, from its
two line shellings in opposite directions. -/
theorem hNumber_sub_eq (h : FacetFunctionals d F p a c) [Nonempty J]
    {K : PreAbstractSimplicialComplex ι} (hK : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ ∃ j, σ ⊆ F j)
    {i : ℕ} (hi : i ≤ d + 1) : K.hNumber (d + 1) (d + 1 - i) = K.hNumber (d + 1) i := by
  classical
  obtain ⟨e, he⟩ := exists_strictAnti h.injective
  obtain ⟨e', he'⟩ := exists_strictAnti h.neg.injective
  have hKe : ∀ e : Fin (Fintype.card J) ≃ J, K = ofFacets (F ∘ e) := fun e =>
    SetLike.ext fun σ => by
      rw [hK, mem_ofFacets_iff]
      exact and_congr_right fun _ => ⟨fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩,
        fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩
  have hm : 0 < Fintype.card J := Fintype.card_pos
  have h1 := (h.isShellingOrder he).hNumber_ofFacets hm i
  have h2 := (h.neg.isShellingOrder he').hNumber_ofFacets hm (d + 1 - i)
  rw [← hKe] at h1 h2
  rw [h1, h2, Nat.cast_inj]
  refine Finset.card_equiv (e'.trans e.symm) fun j => ?_
  have hR := h.restrictionSet_neg he he' (i := e.symm (e' j)) (j := j) (by simp)
  have hs := restrictionSet_subset (F ∘ e) (e.symm (e' j))
  have hc := Finset.card_le_card hs
  have hF : ((F ∘ e) (e.symm (e' j))).card = d + 1 := h.card_eq _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
  simp only [Function.comp_apply] at hF hc hs
  rw [hR, Finset.card_sdiff_of_subset hs]
  omega

end FacetFunctionals

end TopComb.FaceNumbers
