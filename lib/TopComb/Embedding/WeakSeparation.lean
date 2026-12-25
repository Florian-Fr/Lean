module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold

/-!
# Linear embeddings from weakly separating hyperplanes

Let `K` be the simplicial complex on a finite vertex set `V` with facets `F i`, and place the
vertices at integer points `p v ∈ ℤ^d`. An affine functional `h` with integer coefficients *weakly
separates* the facets `F i` and `F j` if `h ≥ 0` on `F i` and `h ≤ 0` on `F j`, or conversely.

* `IsWeaklySeparated`: for all facets `F i, F j` and every vertex `v` of `F i` not in `F j`, one of
  finitely many given functionals weakly separates `F i` and `F j` and does not vanish at `v`; and
  for every vertex `v` of a facet one of the functionals vanishes at the other vertices of the
  facet, but not at `v`. For explicit coordinates this is a finite check with integers.
* `IsWeaklySeparated.injOn`: then the map that is affine on every simplex and sends `v` to `p v` is
  injective on the realization of `K`.
* `IsWeaklySeparated.isEmbedding_realizationMap`: so it embeds the realization of `K` into `ℝ^d`
  with straight simplices.
* `isClosedWeakPseudomanifold_ofFacets`: a finite check for the complex of the facets `F i`
  to be a closed weak pseudomanifold.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex

namespace TopComb.WeakSeparation

variable {V : Type*} {d m n : ℕ}

/-- The value at the vertex `v` of the affine functional with constant term `h 0` and linear
coefficients `h 1, …, h d`. -/
def value (p : V → Fin d → ℤ) (h : Fin (d + 1) → ℤ) (v : V) : ℤ := h 0 + ∑ k, h k.succ * p v k

/-- The functionals `H k` separate the facets `F i` of a simplicial complex with vertices at the
integer points `p v` (see the module docstring). -/
structure IsWeaklySeparated (p : V → Fin d → ℤ) (F : Fin m → Finset V)
    (H : Fin n → Fin (d + 1) → ℤ) : Prop where
  separates : ∀ i j, ∀ v ∈ F i, v ∉ F j → ∃ k,
    ((∀ u ∈ F i, 0 ≤ value p (H k) u) ∧ (∀ u ∈ F j, value p (H k) u ≤ 0) ∨
      (∀ u ∈ F i, value p (H k) u ≤ 0) ∧ (∀ u ∈ F j, 0 ≤ value p (H k) u)) ∧
      value p (H k) v ≠ 0
  independent : ∀ i, ∀ v ∈ F i, ∃ k,
    (∀ u ∈ F i, u ≠ v → value p (H k) u = 0) ∧ value p (H k) v ≠ 0

variable [Fintype V] {p : V → Fin d → ℤ} {F : Fin m → Finset V} {H : Fin n → Fin (d + 1) → ℤ}

/-- The weights of a point on the facet `F i` of the simplex on `V`. -/
structure IsWeight (F : Fin m → Finset V) (i : Fin m) (x : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ x v
  sum_eq : ∑ v, x v = 1
  supp : ∀ v, x v ≠ 0 → v ∈ F i

theorem sum_mul_value (h : Fin (d + 1) → ℤ) (x : V → ℝ) :
    ∑ v, x v * (value p h v : ℝ) =
      (h 0 : ℝ) * ∑ v, x v + ∑ k : Fin d, (h k.succ : ℝ) * ∑ v, x v * (p v k : ℝ) := by
  simp only [value, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => by ring

/-- If two points with weights on the facets `F i` and `F j` have the same image, the weights of
the first vanish off `F j`. -/
theorem IsWeaklySeparated.weight_eq_zero (hH : IsWeaklySeparated p F H) {i j : Fin m}
    {x y : V → ℝ} (hx : IsWeight F i x) (hy : IsWeight F j y)
    (hxy : ∀ k, ∑ v, x v * (p v k : ℝ) = ∑ v, y v * (p v k : ℝ)) {v : V} (hv : v ∉ F j) :
    x v = 0 := by
  by_contra hne
  obtain ⟨k, hsep, hk⟩ := hH.separates i j v (hx.supp v hne) hv
  have heq : ∑ v, x v * (value p (H k) v : ℝ) = ∑ v, y v * (value p (H k) v : ℝ) := by
    simp only [sum_mul_value, hx.sum_eq, hy.sum_eq, hxy]
  have key : ∀ s : ℝ, s ≠ 0 → (∀ u ∈ F i, 0 ≤ s * (value p (H k) u : ℝ)) →
      (∀ u ∈ F j, s * (value p (H k) u : ℝ) ≤ 0) → False := by
    intro s hs h1 h2
    have hx0 : ∀ u, 0 ≤ x u * (s * (value p (H k) u : ℝ)) := fun u => by
      by_cases hu : x u = 0
      · simp [hu]
      · exact mul_nonneg (hx.nonneg u) (h1 u (hx.supp u hu))
    have hy0 : ∀ u, y u * (s * (value p (H k) u : ℝ)) ≤ 0 := fun u => by
      by_cases hu : y u = 0
      · simp [hu]
      · exact mul_nonpos_of_nonneg_of_nonpos (hy.nonneg u) (h2 u (hy.supp u hu))
    have h3 : ∑ u, x u * (s * (value p (H k) u : ℝ)) = ∑ u, y u * (s * (value p (H k) u : ℝ)) := by
      have h4 : ∀ z : V → ℝ, ∑ u, z u * (s * (value p (H k) u : ℝ)) =
          s * ∑ u, z u * (value p (H k) u : ℝ) := fun z => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [h4, h4, heq]
    have h5 : ∑ u, x u * (s * (value p (H k) u : ℝ)) = 0 :=
      le_antisymm (h3 ▸ Finset.sum_nonpos fun u _ => hy0 u) (Finset.sum_nonneg fun u _ => hx0 u)
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hx0 u).mp h5 v (Finset.mem_univ v)
    have hk' : (value p (H k) v : ℝ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero hne (mul_ne_zero hs hk') h6
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine key 1 one_ne_zero (fun u hu => ?_) fun u hu => ?_
    · rw [one_mul]
      exact_mod_cast h1 u hu
    · rw [one_mul]
      exact_mod_cast h2 u hu
  · refine key (-1) (by norm_num) (fun u hu => ?_) fun u hu => ?_
    · have : (value p (H k) u : ℝ) ≤ 0 := by exact_mod_cast h1 u hu
      linarith
    · have : (0 : ℝ) ≤ value p (H k) u := by exact_mod_cast h2 u hu
      linarith

/-- **Weak separation gives injectivity.** Two points of the simplex on `V` with weights on facets
and with the same image `∑ x v • p v` are equal. -/
theorem IsWeaklySeparated.weight_eq (hH : IsWeaklySeparated p F H) {i j : Fin m}
    {x y : V → ℝ} (hx : IsWeight F i x) (hy : IsWeight F j y)
    (hxy : ∀ k, ∑ v, x v * (p v k : ℝ) = ∑ v, y v * (p v k : ℝ)) : x = y := by
  have hyi : ∀ v, v ∉ F i → y v = 0 := fun v hv =>
    hH.weight_eq_zero hy hx (fun k => (hxy k).symm) hv
  have hxi : ∀ v, v ∉ F i → x v = 0 := fun v hv => by_contra fun h => hv (hx.supp v h)
  funext v
  by_cases hv : v ∈ F i
  · obtain ⟨k, h0, hk⟩ := hH.independent i v hv
    have heq : ∑ v, x v * (value p (H k) v : ℝ) = ∑ v, y v * (value p (H k) v : ℝ) := by
      simp only [sum_mul_value, hx.sum_eq, hy.sum_eq, hxy]
    have hsingle : ∀ z : V → ℝ, (∀ v, v ∉ F i → z v = 0) →
        ∑ u, z u * (value p (H k) u : ℝ) = z v * (value p (H k) v : ℝ) := by
      intro z hz
      refine Finset.sum_eq_single v (fun u _ huv => ?_) fun h => absurd (Finset.mem_univ v) h
      by_cases hu : u ∈ F i
      · rw [h0 u hu huv, Int.cast_zero, mul_zero]
      · rw [hz u hu, zero_mul]
    rw [hsingle x hxi, hsingle y hyi] at heq
    exact mul_right_cancel₀ (by exact_mod_cast hk) heq
  · rw [hxi v hv, hyi v hv]

variable (p) in
/-- The map from the realization of a simplicial complex `K` on `V` to `ℝ^d` that is affine on every
simplex and sends the vertex `v` to `p v`. -/
def realizationMap (K : AbstractSimplicialComplex V) (x : K.Realization) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => ∑ v, x.1 v * (p v k : ℝ)

theorem continuous_realizationMap (K : AbstractSimplicialComplex V) :
    Continuous (realizationMap p K) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine continuous_finsetSum _ fun v _ => Continuous.mul ?_ continuous_const
  exact (continuous_apply v).comp K.continuous_realization_coe

/-- **Linear embeddings from weak separation.** If the facets of `K` are the sets `F i` and
finitely many affine functionals separate them, the map that is affine on every simplex and sends
the vertex `v` to `p v` embeds the realization of `K` into `ℝ^d`. -/
theorem IsWeaklySeparated.isEmbedding_realizationMap (hH : IsWeaklySeparated p F H)
    {K : AbstractSimplicialComplex V} (hK : K.toPreAbstractSimplicialComplex = ofFacets F) :
    Topology.IsClosedEmbedding (realizationMap p K) := by
  have hw : ∀ x : K.Realization, ∃ i, IsWeight F i x.1 := by
    intro x
    have h1 : x.1.support ∈ ofFacets F := by
      rw [← hK]
      exact K.support_mem x
    obtain ⟨-, i, hi⟩ := mem_ofFacets_iff.mp h1
    exact ⟨i, AbstractSimplicialComplex.Realization.nonneg K x,
      (Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans
        (AbstractSimplicialComplex.Realization.sum_eq_one K x),
      fun v hv => hi (Finsupp.mem_support_iff.mpr hv)⟩
  refine (continuous_realizationMap K).isClosedEmbedding fun x y hxy => ?_
  obtain ⟨i, hi⟩ := hw x
  obtain ⟨j, hj⟩ := hw y
  refine Subtype.ext (DFunLike.coe_injective (hH.weight_eq hi hj fun k => ?_))
  exact congrArg (fun z : EuclideanSpace ℝ (Fin d) => z k) hxy

omit [Fintype V] in
/-- If the facets `F i` are pairwise different `(d + 1)`-sets and every `d`-element subset of a
facet lies in exactly two of them, the complex with these facets is a closed weak
`d`-pseudomanifold. -/
theorem isClosedWeakPseudomanifold_ofFacets [DecidableEq V] (hinj : Function.Injective F)
    (hcard : ∀ i, (F i).card = d + 1)
    (h2 : ∀ i, ∀ v ∈ F i, (univ.filter fun j => (F i).erase v ⊆ F j).card = 2) :
    (ofFacets F).IsClosedWeakPseudomanifold d := by
  have hinc : ∀ ρ : Finset V, (ofFacets F).IsRidge d ρ →
      ((ofFacets F).incidentFacets d ρ).encard = 2 := by
    intro ρ hρ
    obtain ⟨hρF, hρc⟩ := isRidge_iff.mp hρ
    obtain ⟨hne, i, hi⟩ := mem_ofFacets_iff.mp hρF
    obtain ⟨v, hv, rfl⟩ : ∃ v ∈ F i, (F i).erase v = ρ := by
      obtain ⟨v, hv, hvρ⟩ : ∃ v ∈ F i, v ∉ ρ := by
        by_contra h
        push Not at h
        have := Finset.card_le_card (show F i ⊆ ρ from h)
        have := hcard i
        omega
      refine ⟨v, hv, (Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hi, hvρ⟩) ?_).symm⟩
      rw [Finset.card_erase_of_mem hv, hcard i]
      omega
    have hset : (ofFacets F).incidentFacets d ((F i).erase v) =
        (((univ.filter fun j => (F i).erase v ⊆ F j).image F : Finset _) : Set (Finset V)) := by
      ext σ
      simp only [mem_incidentFacets_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hσ, hsub, hσc⟩
        obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.mp hσ
        have hσj : σ = F j := Finset.eq_of_subset_of_card_le hj (by rw [hcard j, hσc])
        exact ⟨j, hσj ▸ hsub, hσj.symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨mem_ofFacets_iff.mpr ⟨hne.mono hj, j, Finset.Subset.refl _⟩, hj, hcard j⟩
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj, h2 i v hv]
    rfl
  refine (isClosedWeakPseudomanifold_def _ _).mpr ⟨isWeakPseudomanifold_iff.mpr
    ⟨isPure_ofFacets hcard, fun ρ hρ => (hinc ρ hρ).le⟩, ?_⟩
  refine pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ => ?_
  have h3 := (isBoundaryRidge_iff.mp hρ).2
  rw [hinc ρ (isBoundaryRidge_iff.mp hρ).1] at h3
  exact absurd h3 (by decide)

end TopComb.WeakSeparation
