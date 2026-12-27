module

public import TopComb.OrientedMatroid.LawrenceExtensions
public import TopComb.Polytopes.GaleDiagrams

/-!
# Lawrence polytopes

Let `v` be a finite family of vectors and `j : σ → κ` an injective map into its index set. The
*Lawrence extension* of `v` at the elements `j s` replaces each of the vectors `v (j s)` by
`v (j s) + e s` and `v (j s) + 2 • e s`, where the `e s` are additional coordinate vectors. In a
dual configuration `g` this step adds, up to positive factors, the opposite vectors `-g (j s)`. If
all elements are extended, then the resulting vectors are positive multiples of points in an affine
hyperplane. These points are the vertices of the *Lawrence polytope* of `v`, unless some `v i` is
zero. The oriented matroid of `v` is determined by the face lattice of the Lawrence polytope.

For points `x i` in an affine space the extension can be done without passing to the vectors
`(1, x i)`; so `lawrenceLift` is used for vectors and for points.

## Main definitions

* `lawrenceLift v j`: the Lawrence extension at the elements `j s`.
* `lawrencePoints v`, `lawrencePolytope v`: the points of the Lawrence polytope of `v`, and their
  convex hull.
* `IsRigid x`: the oriented matroid of the points `x i` is determined by the face lattice of their
  convex hull.

## Main results

* `ofVectors_lawrenceLift`, `pointMatroid_lawrenceLift`, `pointMatroid_lawrencePoints`: the oriented
  matroids are the Lawrence extensions of the oriented matroid of `v`.
* `isGaleDiagram_lawrenceLift`, `isGaleDiagram_lawrencePoints`: the Gale diagrams.
* `affineDim_lawrencePolytope_add_one`, `convexIndependent_lawrencePoints_iff`: the dimension and
  the vertices; `isFaceSet_lawrencePoints_iff`: the faces.
* `isRigid_lawrencePoints`, `isRigid_lawrenceLift`: **Lawrence polytopes are rigid**.
* `lawrenceLift_lawrenceLift`: two Lawrence extensions one after the other are one extension.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 6.6.
-/

@[expose] public section

noncomputable section

open Set Convex TopComb.SignVector TopComb.VectorConfiguration TopComb.OrientedMatroid Module Sum

namespace TopComb.Polytopes

/-! ### Lawrence extensions of configurations -/

section Algebra

variable {κ σ τ V W E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup E] [Module ℝ E]

open Classical in
/-- **The Lawrence extension** of a family `v` at the elements `j s` (G. M. Ziegler, *Lectures on
Polytopes*, Theorem and Definition 6.26). For injective `j` the vector `v (j s)` is replaced by the
vectors `v (j s) + e s`, with the index `inl (j s)`, and `v (j s) + 2 • e s`, with the index
`inr s`. -/
def lawrenceLift (v : κ → V) (j : σ → κ) : κ ⊕ σ → V × (σ → ℝ) :=
  Sum.elim (fun k => (v k, fun s => if j s = k then 1 else 0)) fun s => (v (j s), Pi.single s 2)

omit [AddCommGroup V] [Module ℝ V] in
open Classical in
theorem lawrenceLift_inl (v : κ → V) (j : σ → κ) (k : κ) :
    lawrenceLift v j (inl k) = (v k, fun s => if j s = k then 1 else 0) := rfl

omit [AddCommGroup V] [Module ℝ V] in
open Classical in
theorem lawrenceLift_inr (v : κ → V) (j : σ → κ) (s : σ) :
    lawrenceLift v j (inr s) = (v (j s), Pi.single s 2) := rfl

variable {v : κ → V} {j : σ → κ}

theorem mem_dependences_lawrenceLift [Fintype κ] [Fintype σ] {a : κ ⊕ σ → ℝ} :
    a ∈ dependences ℝ (lawrenceLift v j) ↔ (∀ s, a (inl (j s)) = -2 * a (inr s)) ∧
      ∑ k, a (inl k) • v k + ∑ s, a (inr s) • v (j s) = 0 := by
  classical
  rw [mem_dependences, Fintype.sum_sum_type, Prod.ext_iff, and_comm]
  refine and_congr ?_ ?_
  · rw [funext_iff]
    refine forall_congr' fun s => ?_
    simp only [lawrenceLift_inl, lawrenceLift_inr, Prod.snd_add, Prod.snd_sum, Prod.smul_snd,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Prod.snd_zero, Pi.zero_apply]
    constructor <;> intro h <;> linarith
  · simp only [lawrenceLift_inl, lawrenceLift_inr, Prod.fst_add, Prod.fst_sum, Prod.smul_fst,
      Prod.fst_zero]

open Classical in
/-- Positive factors for the Gale diagram of a Lawrence extension. -/
private def factor (j : σ → κ) : κ ⊕ σ → ℝ :=
  Sum.elim (fun k => if k ∈ range j then 2 else 1) 1

private theorem factor_pos (j : σ → κ) (a : κ ⊕ σ) : 0 < factor j a := by
  rcases a with k | s
  · rw [factor, Sum.elim_inl]
    split_ifs <;> norm_num
  · exact one_pos

private theorem factor_inl (s : σ) : factor j (inl (j s)) = 2 := ite_eq_left ⟨s, rfl⟩

private theorem sum_factor [Fintype κ] [Fintype σ] (hj : Function.Injective j) (c : κ → ℝ) :
    ∑ k, (factor j (inl k) * c k) • v k + ∑ s, (-c (j s)) • v (j s) = ∑ k, c k • v k := by
  classical
  have h : ∑ s, c (j s) • v (j s) = ∑ k, if k ∈ range j then c k • v k else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_image (s := Finset.univ) (g := j)
      (f := fun k => c k • v k) fun _ _ _ _ h => hj h]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp
  simp only [neg_smul, Finset.sum_neg_distrib, h]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [factor, Sum.elim_inl]
  split_ifs
  · module
  · module

private theorem values_factor [Fintype κ] [Fintype σ] (hj : Function.Injective j) {g : κ → W}
    (hg : values ℝ g = dependences ℝ v) :
    values ℝ (fun a => factor j a • Sum.elim g (fun s => -g (j s)) a) =
      dependences ℝ (lawrenceLift v j) := by
  ext a
  rw [mem_values, mem_dependences_lawrenceLift]
  constructor
  · rintro ⟨φ, hφ⟩
    have h1 : ∀ k, a (inl k) = factor j (inl k) * φ (g k) := fun k => by
      rw [← hφ, map_smul, smul_eq_mul, Sum.elim_inl]
    have h2 : ∀ s, a (inr s) = -φ (g (j s)) := fun s => by
      rw [← hφ, map_smul, smul_eq_mul, Sum.elim_inr, map_neg]
      exact one_mul _
    refine ⟨fun s => ?_, ?_⟩
    · rw [h1, h2, factor_inl]
      ring
    · simp only [h1, h2]
      rw [sum_factor hj fun k => φ (g k), ← mem_dependences, ← hg]
      exact apply_mem_values g φ
  · rintro ⟨h1, h2⟩
    let c : κ → ℝ := fun k => (factor j (inl k))⁻¹ * a (inl k)
    have h3 : ∀ k, a (inl k) = factor j (inl k) * c k := fun k =>
      (mul_inv_cancel_left₀ (factor_pos j _).ne' _).symm
    have h4 : ∀ s, a (inr s) = -c (j s) := fun s => by
      have := h3 (j s)
      rw [h1, factor_inl] at this
      linarith
    simp only [h3, h4] at h2
    rw [sum_factor hj, ← mem_dependences, ← hg, mem_values] at h2
    obtain ⟨φ, hφ⟩ := h2
    refine ⟨φ, ?_⟩
    rintro (k | s)
    · rw [map_smul, smul_eq_mul, Sum.elim_inl, hφ, h3]
    · rw [map_smul, smul_eq_mul, Sum.elim_inr, map_neg, hφ, h4]
      exact one_mul _

/-- **The dual of a Lawrence extension**: if `g` is a dual configuration of `v`, then the vectors
`g k` and `-g (j s)` are, up to positive factors, a dual configuration of the extension. -/
theorem exists_values_smul_eq_dependences_lawrenceLift [Fintype κ] [Fintype σ]
    (hj : Function.Injective j) {g : κ → W} (hg : values ℝ g = dependences ℝ v) :
    ∃ c : κ ⊕ σ → ℝ, (∀ a, 0 < c a) ∧
      values ℝ (fun a => c a • Sum.elim g (fun s => -g (j s)) a) =
        dependences ℝ (lawrenceLift v j) :=
  ⟨_, factor_pos j, values_factor hj hg⟩

/-- **The oriented matroid of a Lawrence extension** is the Lawrence extension of the oriented
matroid. -/
theorem ofVectors_lawrenceLift [Finite κ] [Finite σ] (v : κ → V) (hj : Function.Injective j) :
    ofVectors ℝ (lawrenceLift v j) = (ofVectors ℝ v).lawrence j := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite σ
  have h := values_factor hj (values_dualConfiguration v)
  rw [← (ofVectors ℝ (lawrenceLift v j)).dual_dual, dual_ofVectors_eq h,
    ofVectors_smul _ (factor_pos j), ofVectors_addOpposites, ← dual_ofVectors]
  rfl

/-- **Successive Lawrence extensions**: the extension at the elements `j s` followed by the
extension at the elements `j' t` is, up to the order of coordinates and of indices, the extension at
all these elements. -/
theorem lawrenceLift_lawrenceLift (v : κ → V) {j' : τ → κ}
    (hj : Function.Injective (Sum.elim j j')) (a : (κ ⊕ σ) ⊕ τ) :
    ((LinearEquiv.prodAssoc ℝ V (σ → ℝ) (τ → ℝ)).trans
      ((LinearEquiv.refl ℝ V).prodCongr (LinearEquiv.sumArrowLequivProdArrow σ τ ℝ ℝ).symm))
        (lawrenceLift (lawrenceLift v j) (inl ∘ j') a) =
      lawrenceLift v (Sum.elim j j') (Equiv.sumAssoc κ σ τ a) := by
  classical
  have h0 : ∀ s t, j s ≠ j' t := fun s t h => by simpa using @hj (inl s) (inr t) h
  rcases a with (k | s) | t <;> refine Prod.ext rfl (funext fun u => ?_) <;> rcases u with u | u
  on_goal 1 => exact if_congr Iff.rfl rfl rfl
  on_goal 1 =>
    refine ite_congr (propext (inl_injective.eq_iff (a := j' u) (b := k))) ?_ ?_ <;>
      exact fun _ => rfl
  all_goals
    simp [lawrenceLift, Pi.single_apply, h0, LinearEquiv.sumArrowLequivProdArrow,
      Equiv.sumArrowEquivProdArrow]

/-! ### Points -/

variable {x : κ → E} {g : κ → W}

private theorem values_one_prod_lawrenceLift (x : κ → E) (j : σ → κ) :
    values ℝ (fun a => ((1 : ℝ), lawrenceLift x j a)) =
      values ℝ (lawrenceLift (fun k => ((1 : ℝ), x k)) j) := by
  rw [← values_comp _ (L := (LinearEquiv.prodAssoc ℝ ℝ E (σ → ℝ)).toLinearMap)
    (LinearEquiv.injective _)]
  congr 1
  funext a
  rcases a with k | s <;> rfl

/-- **The Lawrence extension of a point configuration** has the Lawrence extension of its oriented
matroid. -/
theorem pointMatroid_lawrenceLift [Finite κ] [Finite σ] (x : κ → E) (hj : Function.Injective j) :
    pointMatroid (lawrenceLift x j) = (pointMatroid x).lawrence j := by
  rw [pointMatroid, ofVectors_congr (values_one_prod_lawrenceLift x j), ofVectors_lawrenceLift _ hj]
  rfl

/-- **Gale diagrams of Lawrence extensions**: a Gale diagram of the extension of a point
configuration is obtained from a Gale diagram by additional vectors `-g (j s)`. -/
theorem isGaleDiagram_lawrenceLift [Fintype κ] [Fintype σ] (hg : IsGaleDiagram x g)
    (hj : Function.Injective j) :
    IsGaleDiagram (lawrenceLift x j) (Sum.elim g fun s => -g (j s)) := by
  obtain ⟨c, hc, h⟩ := hg
  obtain ⟨b, hb, h'⟩ := exists_values_smul_eq_dependences_lawrenceLift hj h
  refine ⟨fun a => b a * Sum.elim c (c ∘ j) a, ?_, ?_⟩
  · rintro (k | s)
    · exact mul_pos (hb _) (hc _)
    · exact mul_pos (hb _) (hc _)
  · rw [values_eq_iff_dependences_eq.1 (values_one_prod_lawrenceLift x j), ← h']
    congr 1
    funext a
    rcases a with k | s
    · exact mul_smul _ _ _
    · simp only [Sum.elim_inr, Function.comp_apply, mul_smul, smul_neg]

/-- **The points of the Lawrence polytope** of a vector configuration `v`: the positive multiples of
the vectors `v i + e i` and `v i + 2 • e i` with sum of the additional coordinates equal to `1`. -/
def lawrencePoints (v : κ → V) : κ ⊕ κ → V × (κ → ℝ) :=
  fun a => Sum.elim (fun _ => (1 : ℝ)) (fun _ => 1 / 2) a • lawrenceLift v id a

open Classical in
theorem lawrencePoints_inl (v : κ → V) (k : κ) :
    lawrencePoints v (inl k) = (v k, Pi.single k 1) := by
  refine (one_smul ℝ _).trans (Prod.ext rfl (funext fun s => ?_))
  simp [lawrenceLift_inl, Pi.single_apply]

open Classical in
theorem lawrencePoints_inr (v : κ → V) (k : κ) :
    lawrencePoints v (inr k) = ((1 / 2 : ℝ) • v k, Pi.single k 1) := by
  refine Prod.ext rfl (funext fun s => ?_)
  by_cases h : s = k <;> simp [lawrencePoints, lawrenceLift_inr, h]

private theorem half_pos_aux (a : κ ⊕ κ) :
    0 < Sum.elim (fun _ => (1 : ℝ)) (fun _ => 1 / 2) a := by
  rcases a with k | k
  · exact one_pos
  · exact one_half_pos

private theorem sum_snd_lawrencePoints [Fintype κ] (v : κ → V) (a : κ ⊕ κ) :
    ∑ k, (lawrencePoints v a).2 k = 1 := by
  classical
  rcases a with k | k
  · simp [lawrencePoints_inl]
  · simp [lawrencePoints_inr]

private theorem values_one_prod_lawrencePoints [Fintype κ] (v : κ → V) :
    values ℝ (fun a => ((1 : ℝ), lawrencePoints v a)) = values ℝ (lawrencePoints v) := by
  let L : V × (κ → ℝ) →ₗ[ℝ] ℝ × (V × (κ → ℝ)) :=
    ((∑ k, LinearMap.proj k) ∘ₗ LinearMap.snd ℝ V (κ → ℝ)).prod LinearMap.id
  have hL : Function.Injective L := fun a b h => congrArg Prod.snd h
  rw [← values_comp _ hL]
  congr 1
  funext a
  refine Prod.ext ?_ rfl
  simpa [L] using (sum_snd_lawrencePoints v a).symm

/-- **The oriented matroid of the Lawrence polytope** is the Lawrence oriented matroid. -/
theorem pointMatroid_lawrencePoints [Finite κ] (v : κ → V) :
    pointMatroid (lawrencePoints v) = (ofVectors ℝ v).lawrence id := by
  have := Fintype.ofFinite κ
  rw [pointMatroid, ofVectors_congr (values_one_prod_lawrencePoints v),
    ← ofVectors_lawrenceLift v Function.injective_id]
  exact ofVectors_smul _ half_pos_aux

/-- **The Gale diagram of the Lawrence polytope** (G. M. Ziegler, *Lectures on Polytopes*, Theorem
and Definition 6.26): if `g` is, up to positive factors, a dual configuration of `v`, then the
vectors `g i` and `-g i` are a Gale diagram of the Lawrence polytope of `v`. -/
theorem isGaleDiagram_lawrencePoints [Fintype κ] {c : κ → ℝ} (hc : ∀ i, 0 < c i)
    (hg : values ℝ (fun i => c i • g i) = dependences ℝ v) :
    IsGaleDiagram (lawrencePoints v) (Sum.elim g (-g)) := by
  obtain ⟨b, hb, h'⟩ :=
    exists_values_smul_eq_dependences_lawrenceLift (Function.injective_id (α := κ)) hg
  let u : κ ⊕ κ → ℝ := Sum.elim (fun _ => (1 : ℝ)) (fun _ => 1 / 2)
  have hu : ∀ a, 0 < u a := half_pos_aux
  refine ⟨fun a => (u a)⁻¹ * (b a * Sum.elim c c a), ?_, ?_⟩
  · rintro (k | s)
    · exact mul_pos (inv_pos.2 (hu _)) (mul_pos (hb _) (hc _))
    · exact mul_pos (inv_pos.2 (hu _)) (mul_pos (hb _) (hc _))
  · rw [values_eq_iff_dependences_eq.1 (values_one_prod_lawrencePoints v)]
    have h1 : ∀ d : κ ⊕ κ → ℝ, d ∈ dependences ℝ (lawrencePoints v) ↔
        (fun a => u a * d a) ∈ dependences ℝ (lawrenceLift v id) := fun d => by
      rw [mem_dependences, mem_dependences]
      refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun a _ => ?_))
      rw [lawrencePoints, smul_smul, mul_comm]
    have h2 : ∀ a, (Sum.elim g (-g) : κ ⊕ κ → W) a = Sum.elim g (fun s => -g (id s)) a :=
      fun _ => rfl
    ext d
    rw [h1, ← h', mem_values, mem_values]
    refine exists_congr fun φ => forall_congr' fun a => ?_
    have h3 : b a • Sum.elim (fun i => c i • g i) (fun s => -(c (id s) • g (id s))) a =
        (b a * Sum.elim c c a) • (Sum.elim g (-g) : κ ⊕ κ → W) a := by
      rcases a with k | k
      · exact (mul_smul _ _ _).symm
      · simp only [Sum.elim_inr, id, mul_smul, Pi.neg_apply, smul_neg]
    rw [h3, mul_smul, map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (hu a).ne']

/-- Additional opposite vectors do not change the span. -/
theorem span_range_elim_neg (g : κ → W) (j : σ → κ) :
    Submodule.span ℝ (range (Sum.elim g fun s => -g (j s))) = Submodule.span ℝ (range g) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨k | s, rfl⟩
    · exact Submodule.subset_span ⟨k, rfl⟩
    · exact Submodule.neg_mem _ (Submodule.subset_span ⟨j s, rfl⟩)
  · rintro _ ⟨k, rfl⟩
    exact ⟨inl k, rfl⟩

end Algebra

/-! ### Dimension, vertices and faces -/

section Polytope

variable {ι κ σ V W W' E E' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup W]
  [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {v : κ → V} {x : κ → E}

/-- **The Lawrence polytope** `Λ(v)` of a vector configuration `v` (G. M. Ziegler, *Lectures on
Polytopes*, Theorem and Definition 6.26). It lies in the hyperplane of `V × (κ → ℝ)` in which the
sum of the last coordinates is `1`. -/
def lawrencePolytope (v : κ → V) : Set (V × (κ → ℝ)) := convexHull ℝ (range (lawrencePoints v))

theorem isPolytope_lawrencePolytope [Fintype κ] (v : κ → V) : IsPolytope (lawrencePolytope v) :=
  isPolytope_convexHull_range _

/-- **The dimension of the Lawrence polytope** of `n` vectors that span a space of dimension `r` is
`n + r - 1`. -/
theorem affineDim_lawrencePolytope_add_one [Fintype κ] [Nonempty κ] (v : κ → V) :
    affineDim (lawrencePolytope v) + 1 =
      Fintype.card κ + finrank ℝ (Submodule.span ℝ (range v)) := by
  have h0 : values ℝ (fun i => (1 : ℝ) • dualConfiguration ℝ v i) = dependences ℝ v := by
    simp only [one_smul]
    exact values_dualConfiguration v
  have h1 := (isGaleDiagram_lawrencePoints (fun _ => one_pos) h0).finrank_span_add
  have h2 : Submodule.span ℝ (range (Sum.elim (dualConfiguration ℝ v) (-dualConfiguration ℝ v))) =
      ⊤ := (span_range_elim_neg _ id).trans (span_dualConfiguration v)
  have h3 := finrank_dependences_add (K := ℝ) v
  rw [h2, finrank_top, Subspace.dual_finrank_eq, Fintype.card_sum] at h1
  rw [lawrencePolytope]
  generalize affineDim (convexHull ℝ (range (lawrencePoints v))) = a at h1 ⊢
  omega

/-- **The dimension of a Lawrence extension** of a point configuration grows by the number of the
extended elements. -/
theorem affineDim_convexHull_lawrenceLift [Fintype κ] [Nonempty κ] [Fintype σ] (x : κ → E)
    {j : σ → κ} (hj : Function.Injective j) :
    affineDim (convexHull ℝ (range (lawrenceLift x j))) =
      affineDim (convexHull ℝ (range x)) + Fintype.card σ := by
  have h0 := isGaleDiagram_galeTransform x
  have h1 := h0.finrank_span_add
  have h2 := (isGaleDiagram_lawrenceLift h0 hj).finrank_span_add
  rw [span_range_elim_neg, Fintype.card_sum] at h2
  omega

/-- The Lawrence extension of an affinely spanning point configuration is affinely spanning. -/
theorem affineSpan_range_lawrenceLift [Fintype κ] [Nonempty κ] [Fintype σ] [FiniteDimensional ℝ E]
    (hx : affineSpan ℝ (range x) = ⊤) {j : σ → κ} (hj : Function.Injective j) :
    affineSpan ℝ (range (lawrenceLift x j)) = ⊤ := by
  have h0 := isGaleDiagram_galeTransform x
  have h1 := h0.finrank_span_add
  refine (isGaleDiagram_lawrenceLift h0 hj).affineSpan_eq_top ?_
  have h2 : affineDim (convexHull ℝ (range x)) = finrank ℝ E := by
    rw [affineDim, ← direction_affineSpan, affineSpan_convexHull, hx,
      AffineSubspace.direction_top, finrank_top]
  rw [span_range_elim_neg, Fintype.card_sum, finrank_prod, finrank_fintype_fun_eq_card]
  omega

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem exists_covector_ne_zero_iff [Fintype κ] [AddCommGroup V] [Module ℝ V] {v : κ → V}
    {k : κ} :
    (∃ X ∈ (ofVectors ℝ v).covectors, X k ≠ 0) ↔ v k ≠ 0 := by
  constructor
  · rintro ⟨X, ⟨f, hf⟩, h⟩ h0
    rw [← hf, h0, map_zero, sign_zero] at h
    exact h rfl
  · intro h
    obtain ⟨f, hf⟩ : ∃ f : Dual ℝ V, f (v k) ≠ 0 := by
      by_contra! h'
      exact h ((forall_dual_apply_eq_zero_iff ℝ _).1 h')
    exact ⟨_, ⟨f, fun _ => rfl⟩, sign_ne_zero.2 hf⟩

/-- **The vertices of the Lawrence polytope**: the `2 n` points are the vertices of their convex
hull if and only if none of the vectors is zero. -/
theorem convexIndependent_lawrencePoints_iff [Fintype κ] :
    ConvexIndependent ℝ (lawrencePoints v) ↔ ∀ i, v i ≠ 0 := by
  refine (convexIndependent_iff_isFaceSet_singleton (x := lawrencePoints v)).trans ?_
  simp only [pointMatroid_lawrencePoints, isFaceSet_lawrence_singleton_iff,
    exists_covector_ne_zero_iff]
  constructor
  · exact fun h i => h (inl i)
  · rintro h (i | i)
    exacts [h i, h i]

/-- The points of the extension of a point configuration at all its elements are the vertices of
their convex hull. The points `x i` need not be distinct. -/
theorem convexIndependent_lawrenceLift [Fintype κ] (x : κ → E) :
    ConvexIndependent ℝ (lawrenceLift x id) := by
  refine (convexIndependent_iff_isFaceSet_singleton (x := lawrenceLift x id)).2 fun a => ?_
  rw [pointMatroid_lawrenceLift x Function.injective_id, isFaceSet_lawrence_singleton_iff]
  exact ⟨fun _ => 1, mem_covectors_pointMatroid.2 ⟨AffineMap.const ℝ E 1, fun _ => sign_one⟩,
    one_ne_zero⟩

theorem extremePoints_lawrencePolytope [FiniteDimensional ℝ V] [Fintype κ] (hv : ∀ i, v i ≠ 0) :
    (lawrencePolytope v).extremePoints ℝ = range (lawrencePoints v) := by
  have h := (convexIndependent_iff_extremePoints (x := lawrencePoints v)).1
    (convexIndependent_lawrencePoints_iff.2 hv)
  exact h.2

/-- The number of the vertices of the Lawrence polytope. -/
theorem ncard_extremePoints_lawrencePolytope [FiniteDimensional ℝ V] [Fintype κ]
    (hv : ∀ i, v i ≠ 0) :
    ((lawrencePolytope v).extremePoints ℝ).ncard = 2 * Fintype.card κ := by
  have h : Function.Injective (lawrencePoints v) :=
    ((convexIndependent_iff_extremePoints (x := lawrencePoints v)).1
      (convexIndependent_lawrencePoints_iff.2 hv)).1
  rw [extremePoints_lawrencePolytope hv, ← image_univ, ncard_image_of_injective _ h, ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_sum, two_mul]

/-- **The faces of the Lawrence polytope**: a set `J` of indices is the set of the points on a face
if and only if there is a linear functional `f` on the original space with the following property
for all `i`. If `J` contains both points of `i`, then `f (v i) = 0`; if it contains only the second
point, then `f (v i)` is positive; if it contains only the first point, then `f (v i)` is
negative. -/
theorem isFaceSet_lawrencePoints_iff [Fintype κ] {J : Set (κ ⊕ κ)} :
    (pointMatroid (lawrencePoints v)).IsFaceSet J ↔ ∃ f : V →ₗ[ℝ] ℝ, ∀ i,
      (inl i ∈ J → inr i ∈ J → f (v i) = 0) ∧ (inl i ∉ J → inr i ∈ J → 0 < f (v i)) ∧
        (inl i ∈ J → inr i ∉ J → f (v i) < 0) := by
  rw [pointMatroid_lawrencePoints, isFaceSet_lawrence_iff]
  constructor
  · rintro ⟨X, ⟨f, hf⟩, h⟩
    simp only [← hf, sign_eq_zero_iff, sign_eq_one_iff, sign_eq_neg_one_iff] at h
    exact ⟨f, h⟩
  · rintro ⟨f, h⟩
    refine ⟨_, ⟨f, fun _ => rfl⟩, ?_⟩
    simpa only [sign_eq_zero_iff, sign_eq_one_iff, sign_eq_neg_one_iff] using h

/-! ### Rigidity -/

/-- **Rigid configurations** (G. M. Ziegler, *Lectures on Polytopes*, Definition 6.25): the oriented
matroid of the points `x i` is rigid if every labelled configuration that is combinatorially
equivalent to it has the same oriented matroid. For the vertices of a polytope this is the
definition for polytopes. -/
def IsRigid (x : ι → E) [Finite ι] : Prop :=
  ∀ (d : ℕ) (y : ι → EuclideanSpace ℝ (Fin d)), LabelledEquivalent x y →
    pointMatroid y = pointMatroid x

variable [Finite ι] {z : ι → E} {y : ι → E'} [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

theorem IsRigid.pointMatroid_eq (h : IsRigid z) (hzy : LabelledEquivalent z y) :
    pointMatroid y = pointMatroid z := by
  let L : E' ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E')) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin])
  have := Fintype.ofFinite ι
  have h1 : pointMatroid (L.toLinearMap.toAffineMap ∘ y) = pointMatroid y :=
    pointMatroid_affineMap_comp L.injective
  rw [← h1]
  exact h _ _ (hzy.trans (labelledEquivalent_of_pointMatroid_eq h1.symm))

/-- A configuration that is combinatorially equivalent to a rigid one is rigid. -/
theorem IsRigid.of_labelledEquivalent (h : IsRigid z) (hzy : LabelledEquivalent z y) :
    IsRigid y := fun d w hw =>
  (h d w (hzy.trans hw)).trans (h.pointMatroid_eq hzy).symm

theorem isRigid_congr (h : pointMatroid z = pointMatroid y) : IsRigid z ↔ IsRigid y :=
  ⟨fun hz => hz.of_labelledEquivalent (labelledEquivalent_of_pointMatroid_eq h),
    fun hy => hy.of_labelledEquivalent (labelledEquivalent_of_pointMatroid_eq h.symm)⟩

omit [FiniteDimensional ℝ E] in
/-- Rigidity does not depend on the labels. -/
theorem IsRigid.comp_equiv [Finite κ] (h : IsRigid z) (π : κ ≃ ι) : IsRigid (z ∘ π) := by
  intro d w hw
  have h1 : LabelledEquivalent z (w ∘ π.symm) := by
    obtain ⟨e, he⟩ := hw
    have h2 : range (z ∘ π) = range z := π.surjective.range_comp z
    have h3 : range (w ∘ π.symm) = range w := π.symm.surjective.range_comp w
    rw [LabelledEquivalent, h3, ← h2]
    refine ⟨e, fun F => ?_⟩
    rw [preimage_comp, he, preimage_comp, ← preimage_comp]
    ext i
    simp
  have h2 := h d _ h1
  rw [← restrict_pointMatroid z π, ← h2, restrict_pointMatroid]
  congr 1
  funext k
  simp

/-- **Rigidity for polytopes without labels**: if a polytope `P` has a face lattice isomorphic to
that of the convex hull of the vertices `z i`, whose configuration is rigid, then for some numbering
of the vertices of `P` the oriented matroids are equal. -/
theorem IsRigid.exists_equiv (h : IsRigid z) (hz : ConvexIndependent ℝ z) {P : Set E'}
    (hP : IsPolytope P)
    (e : Nonempty (FaceLattice (convexHull ℝ (range z)) ≃o FaceLattice P)) :
    ∃ π : ι ≃ P.extremePoints ℝ, LabelledEquivalent z (fun i => (π i : E')) ∧
      pointMatroid (fun i => (π i : E')) = pointMatroid z := by
  obtain ⟨h1, h2⟩ := hP.vertices
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite.to_subtype
  rw [← h2] at e
  obtain ⟨π, hπ⟩ := (nonempty_orderIso_iff_exists_labelledEquivalent hz h1).1 e
  exact ⟨π, hπ, h.pointMatroid_eq hπ⟩

/-- A configuration with a Lawrence oriented matroid is rigid. -/
theorem isRigid_of_pointMatroid_eq_lawrence [Finite κ] {w : κ ⊕ κ → E} {M : OrientedMatroid κ}
    (h : pointMatroid w = M.lawrence id) : IsRigid w := fun d y hy => by
  rw [h]
  exact eq_lawrence_of_isFaceSet_iff fun J => by rw [← h, ← labelledEquivalent_iff.1 hy J]

/-- **Lawrence polytopes are rigid** (G. M. Ziegler, *Lectures on Polytopes*, Theorem 6.27). -/
theorem isRigid_lawrencePoints [FiniteDimensional ℝ V] [Fintype κ] (v : κ → V) :
    IsRigid (lawrencePoints v) :=
  isRigid_of_pointMatroid_eq_lawrence (pointMatroid_lawrencePoints v)

/-- **Lawrence extensions of point configurations at all elements are rigid.** -/
theorem isRigid_lawrenceLift [Fintype κ] (x : κ → E) : IsRigid (lawrenceLift x id) :=
  isRigid_of_pointMatroid_eq_lawrence (pointMatroid_lawrenceLift x Function.injective_id)

end Polytope

end TopComb.Polytopes
