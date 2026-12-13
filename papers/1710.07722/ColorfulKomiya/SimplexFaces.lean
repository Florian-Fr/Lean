module

public import ColorfulKomiya.ProductSimplex

@[expose] public section

/-!
# The simplex `Δ_k`, its faces, and the covering of Theorem 1.3(1)

The simplex `Δ_k` is realized in the Euclidean space `ℝ^{k+1}` (`SE k`) as `simplexP k`. Its
nonempty faces include the faces `faceOf T` spanned by the vertices `e_j`, `j ∈ T`
(`isFace_faceOf`), with barycenters `bary T`.

* `isPolytope_simplexP`, `affineDim_simplexP_le` (`dim ≤ k`);
* `faceOf_subset`: a face of `Δ_k` that contains `x` contains every face `Δ^T` with `x_j > 0` for
  all `j ∈ T`;
* `simplexFaceSet G σ`: the paper's `A_T` for the face `σ = Δ^T` and `∅` for other faces, with the
  covering condition `cov_simplexFaceSet` (from `τ(G) > k`) and openness `isOpen_simplexFaceSet`;
  the points `simplexFacePoint σ` are the barycenters `b(T)`;
* `exists_balanced_simplex`: the step of the proof of Theorem 1.3(1) that applies the colorful
  polytopal KKMS theorem on `Δ_k`: index sets `T_0, …, T_k` with `1 ≤ |T_i| ≤ d`, a common point
  `x ∈ ⋂ A^i_{T_i}`, and the barycenter of `Δ_k` as a convex combination of the barycenters
  `b(T_i)` (so that `isPerfectFracMatching_of_balanced_simplex` applies).
-/

noncomputable section

open Set Finset

namespace ColorfulKomiya

variable {k : ℕ}

/-- The ambient space `ℝ^{k+1}` of `Δ_k`. -/
abbrev SE (k : ℕ) := EuclideanSpace ℝ (Fin (k + 1))

/-- The coordinates of a point of `ℝ^{k+1}`. -/
def coords (X : SE k) : Fin (k + 1) → ℝ := fun j => X j

/-- The simplex `Δ_k ⊆ ℝ^{k+1}`. -/
def simplexP (k : ℕ) : Set (SE k) := {X | coords X ∈ TopComb.Simplex k}

/-- The vertex `e_j` of `Δ_k`. -/
def evtx (j : Fin (k + 1)) : SE k := WithLp.toLp 2 (Pi.single j 1)

/-- The face `Δ^T` of `Δ_k` spanned by the vertices `e_j`, `j ∈ T`. -/
def faceOf (T : Finset (Fin (k + 1))) : Set (SE k) := {X | X ∈ simplexP k ∧ ∀ j, j ∉ T → X j = 0}

/-- The barycenter `b(T)` of the face `Δ^T`. -/
def bary (T : Finset (Fin (k + 1))) : SE k := WithLp.toLp 2 (faceBarycenter T)

theorem coords_add (X Y : SE k) : coords (X + Y) = coords X + coords Y := rfl

theorem coords_smul (a : ℝ) (X : SE k) : coords (a • X) = a • coords X := rfl

theorem coords_sum {ι : Type*} (s : Finset ι) (X : ι → SE k) :
    coords (∑ i ∈ s, X i) = ∑ i ∈ s, coords (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, coords_add, ih]

theorem coords_injective : Function.Injective (coords : SE k → _) := fun _ _ h =>
  PiLp.ext fun j => congrFun h j

theorem continuous_coords : Continuous (coords : SE k → Fin (k + 1) → ℝ) :=
  PiLp.continuous_ofLp 2 _

theorem convex_simplexP : Convex ℝ (simplexP k) := by
  intro X hX Y hY a b ha hb hab
  show coords (a • X + b • Y) ∈ TopComb.Simplex k
  rw [coords_add, coords_smul, coords_smul]
  exact TopComb.Polytope.convex_simplex k hX hY ha hb hab

theorem evtx_mem_simplexP (j : Fin (k + 1)) : evtx j ∈ simplexP k :=
  TopComb.Polytope.single_mem_simplex j

theorem sum_smul_evtx (X : SE k) : ∑ j, X j • evtx j = X := by
  refine coords_injective ?_
  rw [coords_sum]
  funext i
  simp [coords_smul, coords, evtx]

theorem simplexP_eq_convexHull :
    simplexP k = convexHull ℝ (range (evtx : Fin (k + 1) → SE k)) := by
  refine Subset.antisymm (fun X hX => ?_) (convexHull_min ?_ convex_simplexP)
  · exact mem_convexHull_of_exists_fintype (fun j => X j) evtx (fun j => hX.1 j) hX.2
      (fun j => mem_range_self j) (sum_smul_evtx X)
  · rintro _ ⟨j, rfl⟩; exact evtx_mem_simplexP j

theorem isPolytope_simplexP : Convex.IsPolytope (simplexP k) := by
  classical
  refine ⟨Finset.univ.image evtx, ?_⟩
  rw [simplexP_eq_convexHull, Finset.coe_image, Finset.coe_univ, image_univ]

/-- The coordinate sum `X ↦ ∑_j X_j`. -/
def coordSum (k : ℕ) : SE k →ₗ[ℝ] ℝ where
  toFun X := ∑ j, X j
  map_add' X Y := by simp [Finset.sum_add_distrib]
  map_smul' a X := by simp [Finset.mul_sum]

theorem coordSum_surjective : Function.Surjective (coordSum k) := by
  intro z
  refine ⟨WithLp.toLp 2 fun j => if j = 0 then z else 0, ?_⟩
  simp [coordSum]

/-- `Δ_k` has dimension at most `k`. -/
theorem affineDim_simplexP_le : Convex.affineDim (simplexP k) ≤ k := by
  have hsub : vectorSpan ℝ (simplexP k) ≤ LinearMap.ker (coordSum k) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub]
    have h1 := hX.2
    have h2 := hY.2
    simp only [coords] at h1 h2
    simp [coordSum, h1, h2]
  have hrk := LinearMap.finrank_range_add_finrank_ker (coordSum k)
  rw [LinearMap.range_eq_top.2 coordSum_surjective, finrank_top, Module.finrank_self,
    finrank_euclideanSpace, Fintype.card_fin] at hrk
  rw [Convex.affineDim_def]
  exact (Submodule.finrank_mono hsub).trans (by omega)

theorem evtx_mem_faceOf_iff {T : Finset (Fin (k + 1))} {j : Fin (k + 1)} :
    evtx j ∈ faceOf T ↔ j ∈ T := by
  constructor
  · intro h
    by_contra hj
    have := h.2 j hj
    simp [evtx] at this
  · intro hj
    refine ⟨evtx_mem_simplexP j, fun i hi => ?_⟩
    have : i ≠ j := fun h => hi (h ▸ hj)
    simp [evtx, this]

theorem faceOf_injective : Function.Injective (faceOf : Finset (Fin (k + 1)) → Set (SE k)) := by
  intro T T' h
  ext j
  rw [← evtx_mem_faceOf_iff (k := k), ← evtx_mem_faceOf_iff (k := k), h]

theorem bary_mem_faceOf {T : Finset (Fin (k + 1))} (hT : T.Nonempty) : bary T ∈ faceOf T := by
  refine ⟨⟨fun j => ?_, ?_⟩, fun j hj => ?_⟩
  · simp only [coords, bary, faceBarycenter]; split_ifs <;> positivity
  · simp only [coords, bary, faceBarycenter]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    have : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
    field_simp
  · simp [bary, faceBarycenter, hj]

/-- The faces `Δ^T` are faces of `Δ_k`, exposed by `X ↦ ∑_{j ∈ T} X_j`. -/
theorem isFace_faceOf (T : Finset (Fin (k + 1))) : Convex.IsFace (simplexP k) (faceOf T) := by
  rw [Convex.isFace_iff]
  rintro ⟨Z, hZ⟩
  let l : SE k →L[ℝ] ℝ := ∑ j ∈ T, EuclideanSpace.proj j
  have hl : ∀ X : SE k, l X = ∑ j ∈ T, X j := fun X => by simp [l]
  have hle : ∀ X ∈ simplexP k, l X ≤ 1 := fun X hX => by
    rw [hl, ← hX.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hX.1 j
  have hface : ∀ X ∈ faceOf T, l X = 1 := fun X hX => by
    rw [hl, ← hX.1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hX.2 j hj
  refine ⟨l, Subset.antisymm ?_ ?_⟩
  · intro X hX
    exact ⟨hX.1, fun Y hY => (hle Y hY).trans (hface X hX).ge⟩
  · rintro X ⟨hX, hmax⟩
    have h1 : 1 ≤ l X := (hface Z hZ).symm.le.trans (hmax Z hZ.1)
    refine ⟨hX, fun j hj => ?_⟩
    have hs := hX.2
    simp only [coords] at hs
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)] at hs
    have hT : ∑ i ∈ Finset.univ.filter (· ∈ T), X i = l X := by
      rw [hl, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hT] at hs
    have hrest : ∑ i ∈ Finset.univ.filter (· ∉ T), X i = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => hX.1 i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hX.1 i).1 hrest j
      (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)

/-- A face of `Δ_k` that contains `x` contains the face `Δ^T` whenever `x_j > 0` for all
`j ∈ T`. -/
theorem faceOf_subset {σ : Set (SE k)} (hσ : Convex.IsFace (simplexP k) σ) {X : SE k}
    (hXσ : X ∈ σ) {T : Finset (Fin (k + 1))} (hT : ∀ j ∈ T, 0 < X j) : faceOf T ⊆ σ := by
  have hX : X ∈ simplexP k := hσ.subset hXσ
  have hv : ∀ j ∈ T, evtx j ∈ σ := fun j hj =>
    mem_face_of_sum_smul hσ evtx_mem_simplexP (μ := fun i => X i) (fun i => hX.1 i) hX.2
      ((sum_smul_evtx X).symm ▸ hXσ) (hT j hj)
  have hconv : Convex ℝ σ := (Convex.isFace_iff.1 hσ).convex convex_simplexP
  intro Y hY
  have hYsum : ∑ j ∈ T, Y j = 1 := by
    rw [← hY.1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hY.2 j hj
  have hYeq : ∑ j ∈ T, Y j • evtx j = Y := by
    conv_rhs => rw [← sum_smul_evtx Y]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by simp [hY.2 j hj]
  rw [← hYeq]
  exact hconv.sum_mem (fun j _ => hY.1.1 j) hYsum hv

/-! ## The sets `A_T` indexed by the faces of `Δ_k` -/

/-- The face `Δ^T` as a nonempty face, for `T ≠ ∅`. -/
def faceOfFace {T : Finset (Fin (k + 1))} (hT : T.Nonempty) : Face (simplexP k) :=
  ⟨faceOf T, isFace_faceOf T, ⟨_, bary_mem_faceOf hT⟩⟩

open scoped Classical in
/-- The paper's sets `A_T` on `Δ_k`, indexed by faces: `A_σ = Δ_k ∩ A_T` if `σ = Δ^T`, and
`A_σ = ∅` for every other face. -/
def simplexFaceSet (G : Finset (Set ℝ)) (σ : Face (simplexP k)) : Set (SE k) :=
  if h : ∃ T, σ.1 = faceOf T then simplexP k ∩ coords ⁻¹' simplexSet G h.choose else ∅

open scoped Classical in
/-- The points `y_σ`: the barycenter `b(T)` for `σ = Δ^T`, any point of `σ` otherwise. -/
def simplexFacePoint (σ : Face (simplexP k)) : SE k :=
  if h : ∃ T, T.Nonempty ∧ σ.1 = faceOf T then bary h.choose else σ.2.2.some

theorem simplexFacePoint_mem (σ : Face (simplexP k)) : simplexFacePoint σ ∈ σ.1 := by
  unfold simplexFacePoint
  split_ifs with h
  · have hb := bary_mem_faceOf h.choose_spec.1
    rwa [← h.choose_spec.2] at hb
  · exact σ.2.2.some_mem

theorem simplexFacePoint_of_eq {σ : Face (simplexP k)} {T : Finset (Fin (k + 1))}
    (hT : T.Nonempty) (h : σ.1 = faceOf T) : simplexFacePoint σ = bary T := by
  have h' : ∃ T, T.Nonempty ∧ σ.1 = faceOf T := ⟨T, hT, h⟩
  have : h'.choose = T := faceOf_injective (h'.choose_spec.2.symm.trans h)
  simp only [simplexFacePoint, h', ↓reduceDIte, this]

theorem mem_simplexFaceSet_faceOfFace {G : Finset (Set ℝ)} {T : Finset (Fin (k + 1))}
    (hT : T.Nonempty) {X : SE k} :
    X ∈ simplexFaceSet G (faceOfFace hT) ↔ X ∈ simplexP k ∧ coords X ∈ simplexSet G T := by
  have h : ∃ T', (faceOfFace hT).1 = faceOf T' := ⟨T, rfl⟩
  have hT' : h.choose = T := faceOf_injective h.choose_spec.symm
  simp only [simplexFaceSet, h, ↓reduceDIte, hT']
  rfl

theorem exists_of_mem_simplexFaceSet {G : Finset (Set ℝ)} {σ : Face (simplexP k)} {X : SE k}
    (hX : X ∈ simplexFaceSet G σ) :
    ∃ T, σ.1 = faceOf T ∧ X ∈ simplexP k ∧ coords X ∈ simplexSet G T := by
  unfold simplexFaceSet at hX
  split_ifs at hX with h
  · exact ⟨h.choose, h.choose_spec, hX⟩
  · exact absurd hX (Set.notMem_empty X)

/-- **Openness.** For compact members, the sets `A_σ` are open in `Δ_k`. -/
theorem isOpen_simplexFaceSet {G : Finset (Set ℝ)} (hG : ∀ f ∈ G, IsCompact f)
    (σ : Face (simplexP k)) :
    IsOpen (((↑) : simplexP k → SE k) ⁻¹' simplexFaceSet G σ) := by
  unfold simplexFaceSet
  split_ifs with h
  · have : ((↑) : simplexP k → SE k) ⁻¹' (simplexP k ∩ coords ⁻¹' simplexSet G h.choose) =
        ((↑) : simplexP k → SE k) ⁻¹' (coords ⁻¹' simplexSet G h.choose) := by
      ext X; simp
    rw [this]
    exact ((isOpen_simplexSet hG _).preimage continuous_coords).preimage continuous_subtype_val
  · simp

/-- **Covering condition.** If `τ(G) > k` and the members of `G` are nonempty subsets of `(0, 1)`,
then `σ ⊆ ⋃_{τ ⊆ σ} A_τ` for every nonempty face `σ` of `Δ_k`. -/
theorem cov_simplexFaceSet {G : Finset (Set ℝ)} (hG : ∀ f ∈ G, f.Nonempty ∧ f ⊆ Set.Ioo 0 1)
    (hτ : ¬ Pierces k G) (σ : Face (simplexP k)) :
    σ.1 ⊆ ⋃ (τ : Face (simplexP k)) (_ : τ.1 ⊆ σ.1), simplexFaceSet G τ := by
  intro X hXσ
  have hX : X ∈ simplexP k := σ.2.1.subset hXσ
  obtain ⟨T, hT⟩ := exists_mem_simplexSet (fun f hf => (hG f hf).2) hτ hX
  have hTne : T.Nonempty := nonempty_of_mem_simplexSet (fun f hf => (hG f hf).1) hT
  have hsub : faceOf T ⊆ σ.1 := faceOf_subset σ.2.1 hXσ fun j hj => pos_of_mem_simplexSet hT hj
  exact mem_iUnion₂.2 ⟨faceOfFace hTne, hsub, (mem_simplexFaceSet_faceOfFace hTne).2 ⟨hX, hT⟩⟩

/-- **The colorful KKMS step of the proof of Theorem 1.3(1) of arXiv:1710.07722.** Let
`F_0, …, F_k` be finite hypergraphs of `d`-intervals in `(0, 1)` with `τ(F_i) > k`. Then there
are index sets `T_0, …, T_k ⊆ [k+1]` with `1 ≤ |T_i| ≤ d`, a point `x ∈ Δ_k` with
`x ∈ A^i_{T_i}` for every `i`, and weights `λ_i ≥ 0` with `∑ λ_i b(T_i)` the barycenter of `Δ_k`. -/
theorem exists_balanced_simplex {d : ℕ} (F : Fin (k + 1) → Finset (Set ℝ))
    (hF : ∀ i, ∀ f ∈ F i, IsDInterval d f ∧ f ⊆ Set.Ioo 0 1) (hτ : ∀ i, ¬ Pierces k (F i)) :
    ∃ (T : Fin (k + 1) → Finset (Fin (k + 1))) (x : Fin (k + 1) → ℝ) (lam : Fin (k + 1) → ℝ),
      (∀ i, (T i).Nonempty ∧ (T i).card ≤ d) ∧ x ∈ TopComb.Simplex k ∧
      (∀ i, x ∈ simplexSet (F i) (T i)) ∧ (∀ i, 0 ≤ lam i) ∧
      ∑ i, lam i • faceBarycenter (T i) = fun _ => 1 / (k + 1 : ℝ) := by
  classical
  have hctr : bary (Finset.univ : Finset (Fin (k + 1))) ∈ simplexP k :=
    (bary_mem_faceOf Finset.univ_nonempty).1
  obtain ⟨σ, hconv, X, hX⟩ := TopComb.Polytope.colorful_komiya_isOpen
    isPolytope_simplexP affineDim_simplexP_le
    (fun _ σ => simplexFacePoint σ) (fun _ σ => simplexFacePoint_mem σ)
    (fun i σ => simplexFaceSet (F i) σ)
    (fun i σ => isOpen_simplexFaceSet (fun f hf => (hF i f hf).1.isCompact) σ)
    (fun i σ => cov_simplexFaceSet (fun f hf => ⟨(hF i f hf).1.nonempty, (hF i f hf).2⟩) (hτ i) σ)
    hctr
  rw [mem_iInter] at hX
  choose T hTσ hXP hXT using fun i => exists_of_mem_simplexFaceSet (hX i)
  have hTne : ∀ i, (T i).Nonempty := fun i =>
    nonempty_of_mem_simplexSet (fun f hf => (hF i f hf).1.nonempty) (hXT i)
  have hrange : (range fun i => simplexFacePoint (σ i)) = range fun i => bary (T i) := by
    simp only [simplexFacePoint_of_eq (hTne _) (hTσ _)]
  rw [hrange, convexHull_range_eq_exists_affineCombination] at hconv
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hconv
  refine ⟨T, coords X, fun i => if i ∈ s then w i else 0,
    fun i => ⟨hTne i, card_le_of_mem_simplexSet (fun f hf => (hF i f hf).1)
      (fun j => (hXP i).1 j) (hXT i)⟩, hXP 0, hXT, fun i => ?_, ?_⟩
  · dsimp only; split_ifs with hi; exacts [hw0 i hi, le_rfl]
  · have hsum : ∑ i, (if i ∈ s then w i else 0) • bary (T i) = bary Finset.univ := by
      rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have := congrArg coords hsum
    rw [coords_sum] at this
    simp only [coords_smul] at this
    rw [show coords (bary (Finset.univ : Finset (Fin (k + 1)))) = fun _ => 1 / (k + 1 : ℝ) by
      funext j; simp [coords, bary, faceBarycenter]] at this
    exact this

end ColorfulKomiya
