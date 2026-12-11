module

public import TopComb.PLTop.Codim
public import TopComb.MW.Global.Ball.ConeFn

@[expose] public section

/-!
# Faces of the simplex: affine span, gauge, chart (Ball package)

For a face `σ` of `Δ_N` (vertex set `σ ⊆ Fin (N + 1)`):

* `TopComb.MW.InAff σ x`: `x` lies in the affine span of the face (coordinates vanish off `σ` and sum
  to `1`).
* `TopComb.MW.faceGauge σ p v = max_{u ∈ σ} (−v u / p u)`, for `p` in the open face: the gauge of the
  face about `p`. A point `x` of the affine span lies in the closed face iff
  `faceGauge (x − p) ≤ 1` (`mem_face_iff_faceGauge`), and in the open face iff `< 1`
  (`mem_openFace_iff_faceGauge`). This gives the radial structure used by the annulus
  (`Radial.lean`) without any boundary theory.
* `TopComb.MW.faceChart σ hσ : ℝⁿ →ᵃ ℝ^{N+1}` (`#σ = n + 1`): an affine parametrization of the affine
  span by the coordinates at the vertices `v₁, …, vₙ`; injective with injective linear part
  (`faceChartLin_injective`), onto the affine span (`faceChart_coords`).
* `TopComb.MW.convexHull_insert_eq`, `TopComb.MW.affineIndependent_insert`: cones over simplices are
  simplices.
-/

noncomputable section

open Set Finset Module TopComb

namespace TopComb.MW

/-! ### Cones over simplices -/

section Simplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convex hull of a set with one point added is the cone over its convex hull, with the
apex. -/
theorem convexHull_insert_eq (a : E) (s : Set E) :
    convexHull ℝ (insert a s) = insert a (coneOver a (convexHull ℝ s)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [coneOver]
  rw [convexHull_insert hs, convexJoin_singleton_left]
  ext x
  simp only [mem_iUnion, mem_insert_iff, exists_prop]
  constructor
  · rintro ⟨z, hz, hx⟩
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact Or.inr ⟨z, hz, t, ht, rfl⟩
  · rintro (rfl | ⟨z, hz, t, ht, rfl⟩)
    · obtain ⟨z, hz⟩ := (convexHull_nonempty_iff (𝕜 := ℝ)).2 hs
      exact ⟨z, hz, left_mem_segment ℝ _ _⟩
    · exact ⟨z, hz, by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩⟩

/-- A point off the affine span of an affinely independent set can be added to it. -/
theorem affineIndependent_insert [DecidableEq E] {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {a : E}
    (ha : a ∉ affineSpan ℝ (s : Set E)) :
    AffineIndependent ℝ ((↑) : ↥(insert a s : Finset E) → E) := by
  have has : a ∉ s := fun h => ha (subset_affineSpan ℝ _ h)
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨a, Finset.mem_insert_self a s⟩ :
    (insert a s : Finset E))]
  -- the index set `{x // x ≠ a}` is `s`
  set e : {x : (insert a s : Finset E) // x ≠ ⟨a, Finset.mem_insert_self a s⟩} → s := fun x =>
    ⟨x.1.1, (Finset.mem_insert.1 x.1.2).resolve_left fun h => x.2 (Subtype.ext h)⟩
  have he : Function.Injective e := fun x y h =>
    Subtype.ext (Subtype.ext (by simpa [e] using congrArg Subtype.val h))
  have := (linearIndependent_sub_of_notMem_affineSpan hs ha).comp e he
  convert this using 1
  funext i
  simp [e, vsub_eq_sub]

end Simplex

variable {N : ℕ}

/-! ### The affine span of a face -/

/-- `x` lies in the affine span of the face `σ`. -/
def InAff (σ : Finset (Fin (N + 1))) (x : Fin (N + 1) → ℝ) : Prop :=
  (∀ u ∉ σ, x u = 0) ∧ ∑ u, x u = 1

theorem inAff_of_mem_face {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) :
    InAff σ x := by
  refine ⟨fun u hu => ?_, hx.1.2⟩
  by_contra h
  exact hu (hx.2 (by simpa [supp] using h))

theorem InAff.add_smul_sub {σ : Finset (Fin (N + 1))} {p x : Fin (N + 1) → ℝ} (hp : InAff σ p)
    (hx : InAff σ x) (t : ℝ) : InAff σ (p + t • (x - p)) := by
  refine ⟨fun u hu => by simp [hp.1 u hu, hx.1 u hu], ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, hp.2, hx.2]
  ring

/-! ### The gauge of a face -/

/-- The gauge of the face `σ` about a point `p` of its interior: `max_{u ∈ σ} (−v u / p u)`. -/
def faceGauge (σ : Finset (Fin (N + 1))) (hσ : σ.Nonempty) (p v : Fin (N + 1) → ℝ) : ℝ :=
  σ.sup' hσ fun u => -v u / p u

variable {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty) {p : Fin (N + 1) → ℝ}

theorem continuous_faceGauge (p : Fin (N + 1) → ℝ) : Continuous (faceGauge σ hσ p) := by
  unfold faceGauge
  exact Continuous.finset_sup'_apply hσ fun u _ =>
    (continuous_apply u).neg.div_const _

theorem faceGauge_smul {t : ℝ} (ht : 0 ≤ t) (v : Fin (N + 1) → ℝ) :
    faceGauge σ hσ p (t • v) = t * faceGauge σ hσ p v := by
  unfold faceGauge
  rw [Finset.apply_sup'_eq_sup'_comp hσ (fun y => t * y) fun x y => mul_max_of_nonneg x y ht]
  congr 1
  funext u
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  ring

include hσ in
theorem mem_face_iff_faceGauge (hp : p ∈ openFace σ) {x : Fin (N + 1) → ℝ} (hx : InAff σ x) :
    x ∈ face σ ↔ faceGauge σ hσ p (x - p) ≤ 1 := by
  unfold faceGauge
  rw [Finset.sup'_le_iff]
  constructor
  · intro h u hu
    have hpu := pos_of_mem_openFace hp hu
    rw [div_le_one hpu]
    have := h.1.1 u
    simp only [Pi.sub_apply]
    linarith
  · intro h
    refine ⟨⟨fun u => ?_, hx.2⟩, fun u hu => ?_⟩
    · by_cases hu : u ∈ σ
      · have hpu := pos_of_mem_openFace hp hu
        have := h u hu
        rw [div_le_one hpu] at this
        simp only [Pi.sub_apply] at this
        linarith
      · rw [hx.1 u hu]
    · by_contra hσu
      exact (by simpa [supp] using hu : x u ≠ 0) (hx.1 u hσu)

include hσ in
theorem mem_openFace_iff_faceGauge (hp : p ∈ openFace σ) {x : Fin (N + 1) → ℝ} (hx : InAff σ x) :
    x ∈ openFace σ ↔ faceGauge σ hσ p (x - p) < 1 := by
  unfold faceGauge
  rw [Finset.sup'_lt_iff]
  constructor
  · intro h u hu
    have hpu := pos_of_mem_openFace hp hu
    have hxu := pos_of_mem_openFace h hu
    rw [div_lt_one hpu]
    simp only [Pi.sub_apply]
    linarith
  · intro h
    refine mem_openFace_of_pos (fun u hu => ?_) hx.1 hx.2
    have hpu := pos_of_mem_openFace hp hu
    have := h u hu
    rw [div_lt_one hpu] at this
    simp only [Pi.sub_apply] at this
    linarith

include hσ in
theorem faceGauge_pos (hp : p ∈ openFace σ) {v : Fin (N + 1) → ℝ} (hv : ∀ u ∉ σ, v u = 0)
    (hsum : ∑ u, v u = 0) (hv0 : v ≠ 0) : 0 < faceGauge σ hσ p v := by
  unfold faceGauge
  rw [Finset.lt_sup'_iff]
  by_contra h
  push Not at h
  have hnn : ∀ u, 0 ≤ v u := fun u => by
    by_cases hu : u ∈ σ
    · have hpu := pos_of_mem_openFace hp hu
      have := h u hu
      rw [div_nonpos_iff] at this
      rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    · rw [hv u hu]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hnn u).1 hsum
  exact hv0 (funext fun u => hz u (Finset.mem_univ u))

/-! ### The chart of a face -/

variable {n : ℕ}

/-- The vertices of the face `σ`, in increasing order. -/
def faceVert (σ : Finset (Fin (N + 1))) (hσ : #σ = n + 1) (j : Fin (n + 1)) : Fin (N + 1) :=
  σ.orderEmbOfFin hσ j

/-- The linear part of the chart of a face. -/
def faceChartLin (σ : Finset (Fin (N + 1))) (hσ : #σ = n + 1) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun y := ∑ j, y j • (Pi.single (faceVert σ hσ j.succ) (1 : ℝ) -
    Pi.single (faceVert σ hσ 0) (1 : ℝ))
  map_add' y z := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.smul_sum, smul_smul]

/-- The chart of a face: `y ↦ v₀ + ∑ yⱼ (vⱼ₊₁ − v₀)`. -/
def faceChart (σ : Finset (Fin (N + 1))) (hσ : #σ = n + 1) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) :=
  (faceChartLin σ hσ).toAffineMap +
    AffineMap.const ℝ (Fin n → ℝ) (Pi.single (faceVert σ hσ 0) (1 : ℝ) : Fin (N + 1) → ℝ)

variable (hσn : #σ = n + 1)

theorem faceVert_injective : Function.Injective (faceVert σ hσn) :=
  (σ.orderEmbOfFin hσn).injective

theorem faceVert_mem (j : Fin (n + 1)) : faceVert σ hσn j ∈ σ :=
  σ.orderEmbOfFin_mem hσn j

theorem faceChart_linear : (faceChart σ hσn).linear = faceChartLin σ hσn := by
  simp [faceChart]

theorem faceChart_apply (y : Fin n → ℝ) :
    faceChart σ hσn y = faceChartLin σ hσn y + Pi.single (faceVert σ hσn 0) (1 : ℝ) := by
  simp [faceChart]

theorem faceChartLin_apply_vert (y : Fin n → ℝ) (j : Fin n) :
    faceChartLin σ hσn y (faceVert σ hσn j.succ) = y j := by
  have hinj := faceVert_injective hσn
  simp only [faceChartLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne (fun h => Fin.succ_ne_zero j (hinj h))]
    ring
  · intro l _ hlj
    rw [Pi.single_eq_of_ne (fun h => hlj (Fin.succ_injective _ (hinj h)).symm),
      Pi.single_eq_of_ne (fun h => Fin.succ_ne_zero j (hinj h))]
    ring
  · simp

theorem faceChartLin_injective : Function.Injective (faceChartLin σ hσn) := by
  intro y z h
  funext j
  have := congrFun h (faceVert σ hσn j.succ)
  rwa [faceChartLin_apply_vert, faceChartLin_apply_vert] at this

theorem faceChart_injective : Function.Injective (faceChart σ hσn) := by
  intro y z h
  rw [faceChart_apply, faceChart_apply] at h
  exact faceChartLin_injective hσn (add_right_cancel h)

/-- Sums over the face `σ` are sums over its ordered vertices. -/
theorem sum_face_eq (g : Fin (N + 1) → ℝ) :
    ∑ u ∈ σ, g u = ∑ j : Fin (n + 1), g (faceVert σ hσn j) := by
  rw [← Finset.sum_coe_sort σ]
  exact ((σ.orderIsoOfFin hσn).toEquiv.sum_comp (fun u : σ => g u)).symm.trans (by
    simp [faceVert, coe_orderIsoOfFin_apply])

theorem inAff_faceChart (y : Fin n → ℝ) : InAff σ (faceChart σ hσn y) := by
  have hmem := faceVert_mem hσn
  refine ⟨fun u hu => ?_, ?_⟩
  · have h0 : ∀ j : Fin (n + 1), u ≠ faceVert σ hσn j := fun j h => hu (h ▸ hmem j)
    rw [faceChart_apply]
    simp [faceChartLin, h0]
  · rw [faceChart_apply]
    simp only [faceChartLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_eq_right]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp

/-- A point of the affine span is the image of its coordinates at `v₁, …, vₙ`. -/
theorem faceChart_coords {x : Fin (N + 1) → ℝ} (hx : InAff σ x) :
    faceChart σ hσn (fun j => x (faceVert σ hσn j.succ)) = x := by
  set y : Fin n → ℝ := fun j => x (faceVert σ hσn j.succ)
  have hy := inAff_faceChart hσn y
  set z := faceChart σ hσn y
  -- `z` and `x` agree off `σ` and at `v₁, …, vₙ`; their sums agree, so they agree at `v₀`
  have hvert : ∀ j : Fin n, z (faceVert σ hσn j.succ) = x (faceVert σ hσn j.succ) := fun j => by
    simp only [z, faceChart_apply, Pi.add_apply, faceChartLin_apply_vert]
    rw [Pi.single_eq_of_ne (fun h => Fin.succ_ne_zero j (faceVert_injective hσn h)), add_zero]
  have hsum : ∀ w : Fin (N + 1) → ℝ, InAff σ w →
      w (faceVert σ hσn 0) + ∑ j : Fin n, w (faceVert σ hσn j.succ) = 1 := fun w hw => by
    rw [← Fin.sum_univ_succ (f := fun j => w (faceVert σ hσn j)), ← sum_face_eq hσn,
      Finset.sum_subset (Finset.subset_univ σ) fun u _ hu => hw.1 u hu]
    exact hw.2
  have h0 : z (faceVert σ hσn 0) = x (faceVert σ hσn 0) := by
    have h1 := hsum z hy
    have h2 := hsum x hx
    simp only [hvert] at h1
    linarith
  funext u
  by_cases hu : u ∈ σ
  · obtain ⟨j, rfl⟩ : ∃ j, faceVert σ hσn j = u := by
      have : u ∈ Set.range (σ.orderEmbOfFin hσn) := by
        rw [Finset.range_orderEmbOfFin]; exact hu
      exact this
    induction j using Fin.cases with
    | zero => exact h0
    | succ j => exact hvert j
  · rw [hy.1 u hu, hx.1 u hu]

end TopComb.MW
