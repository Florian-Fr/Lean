module

public import ColorfulKomiya.Defs
public import ColorfulKomiya.DIntervals
public import ColorfulKomiya.Matchings
public import TopComb.Polytope.Simplex
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-!
# The polytope `(Δ_k)^d` and the covering of Theorem 1.3(2)

The product `(Δ_k)^d` is realized in the Euclidean space `ℝ^{[d] × [k+1]}` (`PE d k`) as
`prodSimplex d k`, the points whose rows `rows X t = (X (t, j))_j` lie in the standard simplex.

* `isPolytope_prodSimplex`, `affineDim_prodSimplex_le` (`dim ≤ k d`), `center_mem_prodSimplex`;
* `sum_prodWeight_smul_vtx`: every point `X` is the convex combination
  `∑_T (∏_t X(t, T_t)) v(T)` of the vertices `v(T) = e_{T_0} × ⋯ × e_{T_{d-1}}`;
* `isFace_singleton_vtx`: the vertices are faces; `vtx_mem_face`: a face containing `X` contains
  every vertex `v(T)` with `X(t, T_t) > 0` for all `t`;
* `faceSet G σ`: the paper's `A_T` for a vertex face `σ = {v(T)}` and `∅` for other faces, with
  the covering condition `cov_faceSet` (from `τ(G) > kd`) and openness `isOpen_faceSet`.
-/

noncomputable section

open Set Finset

namespace ColorfulKomiya

/-- A point of a face that is a convex combination of points of `P` with positive weight at
`v i₀` forces `v i₀` into the face (faces are exposed). -/
theorem mem_face_of_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {P σ : Set V} (hσ : Convex.IsFace P σ) {ι : Type*} [Fintype ι] {v : ι → V}
    (hv : ∀ i, v i ∈ P) {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (hx : ∑ i, μ i • v i ∈ σ) {i₀ : ι} (hi₀ : 0 < μ i₀) : v i₀ ∈ σ := by
  obtain ⟨l, hl⟩ := Convex.isFace_iff.1 hσ ⟨_, hx⟩
  rw [hl] at hx ⊢
  refine ⟨hv i₀, fun y hy => (hx.2 y hy).trans ?_⟩
  have hlx : l (∑ i, μ i • v i) = ∑ i, μ i * l (v i) := by simp [map_sum]
  have hle : ∀ i, l (v i) ≤ l (∑ i, μ i • v i) := fun i => hx.2 _ (hv i)
  have hsum : ∑ i, μ i * (l (∑ i, μ i • v i) - l (v i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, ← hlx, sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hμ i) (sub_nonneg.2 (hle i))).1 hsum i₀ (Finset.mem_univ _)
  have := (mul_eq_zero.1 h0).resolve_left hi₀.ne'
  linarith

variable {d k : ℕ}

/-- The ambient space `ℝ^{[d] × [k+1]}` of `(Δ_k)^d`. -/
abbrev PE (d k : ℕ) := EuclideanSpace ℝ (Fin d × Fin (k + 1))

/-- The rows `x^t = (X (t, j))_j` of a point of `ℝ^{[d] × [k+1]}`. -/
def rows (X : PE d k) : Fin d → Fin (k + 1) → ℝ := fun t j => X (t, j)

/-- The polytope `(Δ_k)^d`. -/
def prodSimplex (d k : ℕ) : Set (PE d k) := {X | ∀ t, rows X t ∈ TopComb.Simplex k}

/-- The vertex `v(T) = e_{T_0} × ⋯ × e_{T_{d-1}}` of `(Δ_k)^d`. -/
def vtx (T : Fin d → Fin (k + 1)) : PE d k := WithLp.toLp 2 fun p => prodVertex T p.1 p.2

/-- The center `(1/(k+1), …, 1/(k+1))` of `(Δ_k)^d`. -/
def center (d k : ℕ) : PE d k := WithLp.toLp 2 fun _ => 1 / (k + 1 : ℝ)

theorem rows_vtx (T : Fin d → Fin (k + 1)) : rows (vtx T) = prodVertex T := rfl

theorem rows_center : rows (center d k) = fun _ _ => 1 / (k + 1 : ℝ) := rfl

theorem rows_add (X Y : PE d k) : rows (X + Y) = rows X + rows Y := rfl

theorem rows_smul (a : ℝ) (X : PE d k) : rows (a • X) = a • rows X := rfl

theorem rows_sum {ι : Type*} (s : Finset ι) (X : ι → PE d k) :
    rows (∑ i ∈ s, X i) = ∑ i ∈ s, rows (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, rows_add, ih]

theorem rows_injective : Function.Injective (rows : PE d k → _) := fun _ _ h =>
  PiLp.ext fun p => congrFun (congrFun h p.1) p.2

theorem continuous_rows : Continuous (rows : PE d k → Fin d → Fin (k + 1) → ℝ) :=
  continuous_pi fun t => continuous_pi fun j =>
    (continuous_apply (t, j)).comp (PiLp.continuous_ofLp 2 _)

theorem convex_prodSimplex : Convex ℝ (prodSimplex d k) := by
  intro X hX Y hY a b ha hb hab t
  rw [rows_add, rows_smul, rows_smul]
  exact TopComb.Polytope.convex_simplex k (hX t) (hY t) ha hb hab

theorem vtx_mem_prodSimplex (T : Fin d → Fin (k + 1)) : vtx T ∈ prodSimplex d k := by
  intro t
  refine ⟨fun j => ?_, ?_⟩
  · simp only [rows_vtx, prodVertex]; split_ifs <;> norm_num
  · simp [rows_vtx, prodVertex]

theorem center_mem_prodSimplex : center d k ∈ prodSimplex d k := by
  intro t
  refine ⟨fun j => by simp only [rows_center]; positivity, ?_⟩
  simp only [rows_center, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- The product weights `∏_t X(t, T_t)`. -/
def prodWeight (x : Fin d → Fin (k + 1) → ℝ) (T : Fin d → Fin (k + 1)) : ℝ := ∏ t, x t (T t)

theorem sum_prodWeight {x : Fin d → Fin (k + 1) → ℝ} (hx : ∀ t, x t ∈ TopComb.Simplex k) :
    ∑ T, prodWeight x T = 1 := by
  have := (Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin (k + 1)))) x).symm
  rw [Fintype.piFinset_univ] at this
  simp only [prodWeight]
  rw [this]
  exact Finset.prod_eq_one fun t _ => (hx t).2

theorem prodWeight_nonneg {x : Fin d → Fin (k + 1) → ℝ} (hx : ∀ t, x t ∈ TopComb.Simplex k)
    (T : Fin d → Fin (k + 1)) : 0 ≤ prodWeight x T :=
  Finset.prod_nonneg fun t _ => (hx t).1 _

/-- The product weights reproduce the coordinates: `∑_{T : T_t = j} ∏_s X(s, T_s) = X(t, j)`. -/
theorem sum_prodWeight_mul_prodVertex {x : Fin d → Fin (k + 1) → ℝ}
    (hx : ∀ t, x t ∈ TopComb.Simplex k) (t : Fin d) (j : Fin (k + 1)) :
    ∑ T, prodWeight x T * prodVertex T t j = x t j := by
  classical
  let f : Fin d → Fin (k + 1) → ℝ := fun s i => if s = t then (if i = j then x s i else 0)
    else x s i
  have h := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin (k + 1)))) f
  rw [Fintype.piFinset_univ] at h
  have hl : ∏ s, ∑ i, f s i = x t j := by
    rw [Finset.prod_eq_single t]
    · simp [f]
    · intro s _ hst; simp only [f, hst]; exact (hx s).2
    · simp
  rw [hl] at h
  rw [h]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [prodWeight, prodVertex]
  by_cases hT : T t = j
  · simp only [hT, ite_true, mul_one]
    refine Finset.prod_congr rfl fun s _ => ?_
    by_cases hs : s = t
    · subst hs; simp [f, hT]
    · simp [f, hs]
  · simp only [hT, ite_false, mul_zero]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    show (if t = t then (if T t = j then x t (T t) else 0) else x t (T t)) = 0
    simp [hT]

/-- Every point of `(Δ_k)^d` is the convex combination `∑_T (∏_t X(t, T_t)) v(T)`. -/
theorem sum_prodWeight_smul_vtx {X : PE d k} (hX : X ∈ prodSimplex d k) :
    ∑ T, prodWeight (rows X) T • vtx T = X := by
  refine rows_injective ?_
  rw [rows_sum]
  funext t j
  simp only [Finset.sum_apply, rows_smul, rows_vtx, Pi.smul_apply, smul_eq_mul]
  exact sum_prodWeight_mul_prodVertex hX t j

theorem prodSimplex_eq_convexHull :
    prodSimplex d k = convexHull ℝ (range (vtx : (Fin d → Fin (k + 1)) → PE d k)) := by
  refine Subset.antisymm (fun X hX => ?_) (convexHull_min ?_ convex_prodSimplex)
  · exact mem_convexHull_of_exists_fintype _ _ (prodWeight_nonneg hX) (sum_prodWeight hX)
      (fun T => mem_range_self T) (sum_prodWeight_smul_vtx hX)
  · rintro _ ⟨T, rfl⟩; exact vtx_mem_prodSimplex T

theorem isPolytope_prodSimplex : Convex.IsPolytope (prodSimplex d k) := by
  classical
  refine ⟨Finset.univ.image vtx, ?_⟩
  rw [prodSimplex_eq_convexHull, Finset.coe_image, Finset.coe_univ, image_univ]

/-- The row sums `X ↦ (∑_j X(t, j))_t`. -/
def rowSums (d k : ℕ) : PE d k →ₗ[ℝ] (Fin d → ℝ) where
  toFun X t := ∑ j, X (t, j)
  map_add' X Y := by funext t; simp [Finset.sum_add_distrib]
  map_smul' a X := by funext t; simp [Finset.mul_sum]

theorem rowSums_surjective : Function.Surjective (rowSums d k) := by
  intro z
  refine ⟨WithLp.toLp 2 fun p => if p.2 = 0 then z p.1 else 0, ?_⟩
  funext t
  simp [rowSums]

/-- `(Δ_k)^d` has dimension at most `k d`. -/
theorem affineDim_prodSimplex_le : Convex.affineDim (prodSimplex d k) ≤ k * d := by
  have hsub : vectorSpan ℝ (prodSimplex d k) ≤ LinearMap.ker (rowSums d k) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub]
    funext t
    have h1 := (hX t).2
    have h2 := (hY t).2
    simp only [rows] at h1 h2
    simp [rowSums, h1, h2]
  have hrk := LinearMap.finrank_range_add_finrank_ker (rowSums d k)
  rw [LinearMap.range_eq_top.2 rowSums_surjective, finrank_top, Module.finrank_fin_fun,
    finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrk
  rw [Convex.affineDim_def]
  refine (Submodule.finrank_mono hsub).trans ?_
  have : Module.finrank ℝ (LinearMap.ker (rowSums d k)) = d * k := by
    rw [mul_add, mul_one] at hrk; omega
  rw [this, mul_comm]

theorem prodVertex_self (T : Fin d → Fin (k + 1)) (t : Fin d) : prodVertex T t (T t) = 1 := by
  simp [prodVertex]

theorem vtx_injective : Function.Injective (vtx : (Fin d → Fin (k + 1)) → PE d k) := by
  intro T T' h
  funext t
  have := congrFun (congrFun (congrArg rows h) t) (T t)
  rw [rows_vtx, rows_vtx, prodVertex_self] at this
  simp only [prodVertex] at this
  by_contra hne
  simp only [Ne.symm hne, ite_false] at this
  exact one_ne_zero this

/-- The vertices `{v(T)}` are faces of `(Δ_k)^d`, exposed by `X ↦ ∑_t X(t, T_t)`. -/
theorem isFace_singleton_vtx (T : Fin d → Fin (k + 1)) :
    Convex.IsFace (prodSimplex d k) {vtx T} := by
  rw [Convex.isFace_iff]
  intro _
  let l : PE d k →L[ℝ] ℝ := ∑ t, EuclideanSpace.proj (t, T t)
  have hl : ∀ X : PE d k, l X = ∑ t, rows X t (T t) := fun X => by
    simp [l, rows]
  have hle : ∀ X ∈ prodSimplex d k, ∀ t, rows X t (T t) ≤ 1 := fun X hX t => by
    rw [← (hX t).2]
    exact Finset.single_le_sum (fun j _ => (hX t).1 j) (Finset.mem_univ _)
  have hlv : l (vtx T) = d := by
    rw [hl]; simp [rows_vtx, prodVertex_self]
  refine ⟨l, Subset.antisymm ?_ ?_⟩
  · rintro _ rfl
    refine ⟨vtx_mem_prodSimplex T, fun Y hY => ?_⟩
    rw [hlv, hl]
    calc ∑ t, rows Y t (T t) ≤ ∑ _t : Fin d, (1 : ℝ) := Finset.sum_le_sum fun t _ => hle Y hY t
      _ = d := by simp
  · rintro X ⟨hX, hmax⟩
    have hge := hmax _ (vtx_mem_prodSimplex T)
    rw [hlv, hl] at hge
    -- every `X(t, T_t) = 1`
    have h1 : ∀ t, rows X t (T t) = 1 := by
      have hsum : ∑ t, (1 - rows X t (T t)) = 0 := by
        refine le_antisymm ?_ (Finset.sum_nonneg fun t _ => sub_nonneg.2 (hle X hX t))
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        linarith
      intro t
      have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sub_nonneg.2 (hle X hX t)).1 hsum t
        (Finset.mem_univ _)
      linarith
    refine mem_singleton_iff.2 (rows_injective ?_)
    funext t j
    rw [rows_vtx, prodVertex]
    split_ifs with hj
    · rw [← hj, h1]
    · have hs := (hX t).2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (T t)), h1 t] at hs
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hX t).1 i).1 (by linarith) j
        (Finset.mem_erase.2 ⟨Ne.symm hj, Finset.mem_univ _⟩)
      exact hz

/-- A face of `(Δ_k)^d` that contains `X` contains every vertex `v(T)` with `X(t, T_t) > 0` for all
`t`. -/
theorem vtx_mem_face {σ : Set (PE d k)} (hσ : Convex.IsFace (prodSimplex d k) σ) {X : PE d k}
    (hXσ : X ∈ σ) {T : Fin d → Fin (k + 1)} (hT : ∀ t, 0 < rows X t (T t)) : vtx T ∈ σ := by
  have hX : X ∈ prodSimplex d k := hσ.subset hXσ
  refine mem_face_of_sum_smul hσ vtx_mem_prodSimplex (prodWeight_nonneg hX) (sum_prodWeight hX)
    ((sum_prodWeight_smul_vtx hX).symm ▸ hXσ) ?_
  exact Finset.prod_pos fun t _ => hT t

/-! ## The sets `A_T` indexed by the faces of `(Δ_k)^d` -/

/-- The vertex face `{v(T)}`. -/
def vtxFace (T : Fin d → Fin (k + 1)) : Face (prodSimplex d k) :=
  ⟨{vtx T}, isFace_singleton_vtx T, singleton_nonempty _⟩

open scoped Classical in
/-- The paper's sets `A_T` on `(Δ_k)^d`, indexed by faces: `A_σ = (Δ_k)^d ∩ A_T` if `σ` is the
vertex face `{v(T)}`, and `A_σ = ∅` for every other face. -/
def faceSet (G : Finset (Set ℝ)) (σ : Face (prodSimplex d k)) : Set (PE d k) :=
  if h : ∃ T, σ.1 = {vtx T} then prodSimplex d k ∩ rows ⁻¹' prodSet G h.choose else ∅

theorem mem_faceSet_vtxFace {G : Finset (Set ℝ)} {T : Fin d → Fin (k + 1)} {X : PE d k} :
    X ∈ faceSet G (vtxFace T) ↔ X ∈ prodSimplex d k ∧ rows X ∈ prodSet G T := by
  have h : ∃ T', (vtxFace T).1 = {vtx T'} := ⟨T, rfl⟩
  have hT : h.choose = T := vtx_injective (singleton_eq_singleton_iff.1 h.choose_spec.symm)
  simp only [faceSet, h, ↓reduceDIte, hT]
  rfl

theorem exists_of_mem_faceSet {G : Finset (Set ℝ)} {σ : Face (prodSimplex d k)} {X : PE d k}
    (hX : X ∈ faceSet G σ) :
    ∃ T, σ.1 = {vtx T} ∧ X ∈ prodSimplex d k ∧ rows X ∈ prodSet G T := by
  unfold faceSet at hX
  split_ifs at hX with h
  · exact ⟨h.choose, h.choose_spec, hX⟩
  · exact absurd hX (Set.notMem_empty X)

/-- **Openness.** The sets `A_σ` are open in `(Δ_k)^d`. -/
theorem isOpen_faceSet {G : Finset (Set ℝ)} (hG : ∀ f ∈ G, IsSepDInterval d f)
    (σ : Face (prodSimplex d k)) :
    IsOpen (((↑) : prodSimplex d k → PE d k) ⁻¹' faceSet G σ) := by
  unfold faceSet
  split_ifs with h
  · have : ((↑) : prodSimplex d k → PE d k) ⁻¹' (prodSimplex d k ∩ rows ⁻¹' prodSet G h.choose) =
        ((↑) : prodSimplex d k → PE d k) ⁻¹' (rows ⁻¹' prodSet G h.choose) := by
      ext X; simp
    rw [this]
    exact ((isOpen_prodSet hG _).preimage continuous_rows).preimage continuous_subtype_val
  · simp

/-- **Covering condition.** If `τ(G) > kd`, then `σ ⊆ ⋃_{τ ⊆ σ} A_τ` for every nonempty face `σ`
of `(Δ_k)^d`. -/
theorem cov_faceSet {G : Finset (Set ℝ)} (hG : ∀ f ∈ G, IsSepDInterval d f)
    (hτ : ¬ Pierces (k * d) G) (σ : Face (prodSimplex d k)) :
    σ.1 ⊆ ⋃ (τ : Face (prodSimplex d k)) (_ : τ.1 ⊆ σ.1), faceSet G τ := by
  intro X hXσ
  have hX : X ∈ prodSimplex d k := σ.2.1.subset hXσ
  obtain ⟨T, hT⟩ := exists_mem_prodSet hG hτ hX
  have hv : vtx T ∈ σ.1 := vtx_mem_face σ.2.1 hXσ (pos_of_mem_prodSet hG hT)
  refine mem_iUnion₂.2 ⟨vtxFace T, singleton_subset_iff.2 hv, ?_⟩
  exact mem_faceSet_vtxFace.2 ⟨hX, hT⟩

/-- The points `y_σ ∈ σ`: any point of the face (the vertex itself for a vertex face). -/
def facePoint (σ : Face (prodSimplex d k)) : PE d k := σ.2.2.some

theorem facePoint_mem (σ : Face (prodSimplex d k)) : facePoint σ ∈ σ.1 := σ.2.2.some_mem

theorem facePoint_of_eq {σ : Face (prodSimplex d k)} {T : Fin d → Fin (k + 1)}
    (h : σ.1 = {vtx T}) : facePoint σ = vtx T := by
  have := facePoint_mem σ
  rwa [h, mem_singleton_iff] at this

end ColorfulKomiya
