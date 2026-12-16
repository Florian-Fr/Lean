module

public import TopComb.Simplicial.Tucker
public import TopComb.Simplicial.BallCyclesModTwo
public import TopComb.Simplicial.ChainMapModTwo

/-!
# Triangulations of the ball respecting the hemispheres

J. Matoušek, *Using the Borsuk–Ulam Theorem*, Section 2.4, p. 43, requires of a triangulation
`T` of `Bⁿ` that the "hemispheres"

`Hₖ^± = {x ∈ Sⁿ⁻¹ : ±x_{k+1} ≥ 0, x_{k+2} = ⋯ = xₙ = 0}`,  `k = 0, …, n - 1`,

are triangulated by subcomplexes of `T`. With coordinates `x₀, …, xₙ₋₁` of `ℝⁿ` these are the
sets `hemi n k 1` and `hemi n k (-1)` (`x_k ≥ 0` resp. `≤ 0`, `x_j = 0` for `j > k`), and a
`HemisphereTriangulation n V` is a `BallTriangulation n V` with subcomplexes `P k`, `N k` whose
polyhedra are the parts of `‖T‖` that `T.h` sends to `Hₖ^+` and `Hₖ^-`.

* `hemiBall`: for `1 ≤ k < n` the polyhedron of `P k` (or `N k`) is homeomorphic to the ball
  `Bᵏ` (projection to the first `k` coordinates), its boundary going to `Hₖ₋₁^+ ∪ Hₖ₋₁^-`;
* `bd_faceChain_hemi`, `bd_faceChain_P_N`: hence, mod 2, the boundary of the sum of the
  `k`-simplices of `P k` (or `N k`) is the sum of the `(k - 1)`-simplices of `P (k - 1)` and
  `N (k - 1)` (`TopComb.BallCycles.bd_faceChain_ball`), the identity `∂A⁺ₖ = ∂A⁻ₖ = Aₖ₋₁` of the
  book;
* `card_le_of_mem_P_of_mem_N`: a common simplex of `P k` and `N k` has at most `k` vertices (it
  lies in the sphere `Hₖ^+ ∩ Hₖ^- ≅ Sᵏ⁻¹`).
-/

@[expose] public section

noncomputable section

open Finset Function AbstractSimplicialComplex Metric TopComb.Examples TopComb.SetChain
  TopComb.SphereCycles

namespace TopComb

/-! ### Hemispheres -/

namespace Hemi

/-- The hemisphere `{x ∈ Sⁿ⁻¹ : ε x_k ≥ 0, x_j = 0 for j > k}` of `ℝⁿ`. -/
def hemi (n k : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ‖y‖ = 1 ∧ (∀ j : Fin n, k < j.val → y j = 0) ∧ ∀ j : Fin n, j.val = k → 0 ≤ ε * y j}

/-- The first `k` coordinates. -/
def proj {n k : ℕ} (hk : k ≤ n) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j => y (Fin.castLE hk j)

theorem continuous_proj {n k : ℕ} (hk : k ≤ n) : Continuous (proj hk) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))

/-- `|y|² = |proj y|² + y_k²` when the coordinates of `y` beyond `k` vanish. -/
theorem norm_sq_eq {n k : ℕ} (hk : k < n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ j : Fin n, k < j.val → y j = 0) :
    ‖y‖ ^ 2 = ‖proj hk.le y‖ ^ 2 + y ⟨k, hk⟩ ^ 2 := by
  let g : ℕ → ℝ := fun i => if h : i < n then y ⟨i, h⟩ ^ 2 else 0
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have h1 : ∑ j : Fin n, y j ^ 2 = ∑ i ∈ range n, g i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [g, j.2]
  have h2 : ∑ j : Fin k, (proj hk.le y) j ^ 2 = ∑ i ∈ range k, g i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      simp [g, proj, show (j : ℕ) < n from j.2.trans hk]
      rfl
  have h3 : ∑ i ∈ Finset.Ico (k + 1) n, g i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      simp [g, hi2, hy ⟨i, hi2⟩ (by simp; omega)]
  rw [h1, h2, ← Finset.sum_range_add_sum_Ico _ hk, h3, add_zero, Finset.sum_range_succ]
  simp [g, hk]

theorem mem_hemi_iff {n k : ℕ} {ε : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ hemi n k ε ↔ ‖y‖ = 1 ∧ (∀ j : Fin n, k < j.val → y j = 0) ∧
      ∀ j : Fin n, j.val = k → 0 ≤ ε * y j := Iff.rfl

/-- Lower hemispheres lie in the higher ones, on their equator. -/
theorem hemi_subset {n j k : ℕ} (hjk : j < k) (δ ε : ℝ) : hemi n j δ ⊆ hemi n k ε :=
  fun y ⟨h1, h2, _⟩ => ⟨h1, fun i hi => h2 i (hjk.trans hi), fun i hi => by
    rw [h2 i (by omega), mul_zero]⟩

theorem neg_mem_hemi {n k : ℕ} {ε : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ hemi n k ε) :
    -y ∈ hemi n k (-ε) :=
  ⟨by rw [norm_neg, hy.1], fun j hj => by simp [hy.2.1 j hj], fun j hj => by
    simpa using hy.2.2 j hj⟩

/-- On `Hₖ^±`, the `k`-th coordinate vanishes exactly on `Hₖ₋₁^+ ∪ Hₖ₋₁^-`. -/
theorem coord_eq_zero_iff {n m : ℕ} (hk : m + 1 < n) {ε : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ hemi n (m + 1) ε) :
    y ⟨m + 1, hk⟩ = 0 ↔ y ∈ hemi n m 1 ∨ y ∈ hemi n m (-1) := by
  constructor
  · intro h0
    have hz : ∀ j : Fin n, m < j.val → y j = 0 := fun j hj => by
      rcases (show m + 1 < j.val ∨ j.val = m + 1 by omega) with h | h
      · exact hy.2.1 j h
      · rw [show j = ⟨m + 1, hk⟩ from Fin.ext h, h0]
    rcases le_total 0 (y ⟨m, by omega⟩) with h | h
    · refine Or.inl ⟨hy.1, hz, fun j hj => ?_⟩
      rw [show j = ⟨m, by omega⟩ from Fin.ext hj, one_mul]
      exact h
    · refine Or.inr ⟨hy.1, hz, fun j hj => ?_⟩
      rw [show j = ⟨m, by omega⟩ from Fin.ext hj]
      linarith
  · rintro (h | h) <;> exact h.2.1 _ (by simp)

theorem mem_hemi_or (n : ℕ) {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ = 1) :
    y ∈ hemi (n + 1) n 1 ∨ y ∈ hemi (n + 1) n (-1) := by
  have hz : ∀ j : Fin (n + 1), n < j.val → y j = 0 := fun j hj => absurd j.2 (by omega)
  rcases le_total 0 (y (Fin.last n)) with h | h
  · refine Or.inl ⟨hy, hz, fun j hj => ?_⟩
    rw [show j = Fin.last n from Fin.ext hj, one_mul]
    exact h
  · refine Or.inr ⟨hy, hz, fun j hj => ?_⟩
    rw [show j = Fin.last n from Fin.ext hj]
    linarith

/-- `H₀^+` is the single point `e₀`. -/
theorem eq_of_mem_hemi_zero {n : ℕ} {y y' : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ hemi (n + 1) 0 1) (hy' : y' ∈ hemi (n + 1) 0 1) : y = y' := by
  have key : ∀ z ∈ hemi (n + 1) 0 1, z 0 = 1 := fun z hz => by
    have h := norm_sq_eq (k := 0) (Nat.succ_pos n) hz.2.1
    rw [hz.1] at h
    have hp : ‖proj (Nat.zero_le _) z‖ = 0 := by
      rw [norm_eq_zero]
      ext j
      exact j.elim0
    rw [hp, show (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 from rfl] at h
    have h0 : 0 ≤ z 0 := by simpa using hz.2.2 0 rfl
    nlinarith
  ext j
  rcases Nat.eq_zero_or_pos j.val with h | h
  · rw [show j = 0 from Fin.ext h, key y hy, key y' hy']
  · rw [hy.2.1 j h, hy'.2.1 j h]

/-- The point of `Hₖ^ε` over a point `z` of `Bᵏ`. -/
def lift {n k : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => if h : j.val < k then z ⟨j.val, h⟩
    else if j.val = k then ε * √(1 - ‖z‖ ^ 2) else 0

theorem proj_lift {n k : ℕ} (hk : k < n) (ε : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    proj hk.le (lift (n := n) ε z) = z := by
  ext j
  simp [proj, lift]

theorem lift_mem {n k : ℕ} (hk : k < n) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {z : EuclideanSpace ℝ (Fin k)} (hz : ‖z‖ ≤ 1) : lift (n := n) ε z ∈ hemi n k ε := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hz' : ∀ j : Fin n, k < j.val → lift (n := n) ε z j = 0 := fun j hj => by
    simp [lift, show ¬ j.val < k by omega, show j.val ≠ k by omega]
  have hk' : lift (n := n) ε z ⟨k, hk⟩ = ε * √(1 - ‖z‖ ^ 2) := by simp [lift]
  have hnn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  refine ⟨?_, hz', fun j hj => ?_⟩
  · have h := norm_sq_eq hk hz'
    have hε2' : ε ^ 2 = 1 := by rw [pow_two, hε2]
    rw [proj_lift hk, hk', mul_pow, Real.sq_sqrt hnn, hε2', one_mul] at h
    have h1 : ‖lift (n := n) ε z‖ ^ 2 = 1 := by linarith
    have h0 := norm_nonneg (lift (n := n) ε z)
    nlinarith
  · rw [show j = ⟨k, hk⟩ from Fin.ext hj, hk', ← mul_assoc, hε2, one_mul]
    exact Real.sqrt_nonneg _

theorem norm_proj_sq {n k : ℕ} (hk : k < n) {ε : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ hemi n k ε) : ‖proj hk.le y‖ ^ 2 = 1 - y ⟨k, hk⟩ ^ 2 := by
  have h := norm_sq_eq hk hy.2.1
  rw [hy.1] at h
  linarith

theorem eq_of_proj_eq {n k : ℕ} (hk : k < n) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {y y' : EuclideanSpace ℝ (Fin n)} (hy : y ∈ hemi n k ε) (hy' : y' ∈ hemi n k ε)
    (h : proj hk.le y = proj hk.le y') : y = y' := by
  have hsq : y ⟨k, hk⟩ ^ 2 = y' ⟨k, hk⟩ ^ 2 := by
    have := norm_proj_sq hk hy
    rw [h, norm_proj_sq hk hy'] at this
    linarith
  have hkk : y ⟨k, hk⟩ = y' ⟨k, hk⟩ := by
    have a := hy.2.2 ⟨k, hk⟩ rfl
    have b := hy'.2.2 ⟨k, hk⟩ rfl
    rcases hε with rfl | rfl
    · exact (sq_eq_sq₀ (by simpa using a) (by simpa using b)).1 hsq
    · have := (sq_eq_sq₀ (a := -y ⟨k, hk⟩) (b := -y' ⟨k, hk⟩) (by linarith) (by linarith)).1
        (by rw [neg_sq, neg_sq, hsq])
      linarith
  ext j
  rcases lt_trichotomy j.val k with hj | hj | hj
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin k) => z ⟨j.val, hj⟩) h
    simpa [proj] using this
  · rw [show j = ⟨k, hk⟩ from Fin.ext hj, hkk]
  · rw [hy.2.1 j hj, hy'.2.1 j hj]

end Hemi

open Hemi

/-- A triangulation of `Bⁿ`, antipodally symmetric on the boundary, in which every hemisphere
`Hₖ^±` (`k < n`) is triangulated by a subcomplex (J. Matoušek, *Using the Borsuk–Ulam Theorem*,
Section 2.4, p. 43): the points of `‖T‖` that `T.h` sends to `Hₖ^+` (`Hₖ^-`) are exactly those
whose support is a face of `P k` (`N k`). -/
structure HemisphereTriangulation (n : ℕ) (V : Type*) extends BallTriangulation n V where
  /-- The subcomplexes triangulating `Hₖ^+`. -/
  P : ℕ → PreAbstractSimplicialComplex V
  /-- The subcomplexes triangulating `Hₖ^-`. -/
  N : ℕ → PreAbstractSimplicialComplex V
  P_le : ∀ k < n, P k ≤ K.toPreAbstractSimplicialComplex
  N_le : ∀ k < n, N k ≤ K.toPreAbstractSimplicialComplex
  mem_P : ∀ k < n, ∀ p : K.Realization, (h p : EuclideanSpace ℝ (Fin n)) ∈ hemi n k 1 ↔
    p.1.support ∈ P k
  mem_N : ∀ k < n, ∀ p : K.Realization, (h p : EuclideanSpace ℝ (Fin n)) ∈ hemi n k (-1) ↔
    p.1.support ∈ N k

/-! ### The hemispheres are balls -/

section Ball

variable {n : ℕ} {V : Type*} (T : BallTriangulation n V)

variable {k : ℕ} (hk : k < n) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
  (Q : PreAbstractSimplicialComplex V) (hQ : Q ≤ T.K.toPreAbstractSimplicialComplex)
  (hmem : ∀ p : T.K.Realization, (T.h p : EuclideanSpace ℝ (Fin n)) ∈ hemi n k ε ↔
    p.1.support ∈ Q)

include hmem in
theorem proj_mem_ball (x : {x : T.K.Realization // x.1.support ∈ Q}) :
    proj hk.le (T.h x.1 : EuclideanSpace ℝ (Fin n)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
  rw [mem_closedBall_zero_iff]
  have h := norm_proj_sq hk ((hmem x.1).2 x.2)
  have h0 := norm_nonneg (proj hk.le (T.h x.1 : EuclideanSpace ℝ (Fin n)))
  nlinarith [sq_nonneg ((T.h x.1 : EuclideanSpace ℝ (Fin n)) ⟨k, hk⟩)]

/-- The projection of the polyhedron of `Q` to `Bᵏ`. -/
def hemiBallFun (x : {x : T.K.Realization // x.1.support ∈ Q}) :
    closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  ⟨proj hk.le (T.h x.1 : EuclideanSpace ℝ (Fin n)), proj_mem_ball T hk Q hmem x⟩

include hε in
theorem hemiBallFun_injective : Injective (hemiBallFun T hk Q hmem) := fun x y hxy => by
  have h := eq_of_proj_eq hk hε ((hmem x.1).2 x.2) ((hmem y.1).2 y.2)
    (congrArg Subtype.val hxy)
  exact Subtype.ext (T.h.injective (Subtype.ext h))

include hε in
theorem hemiBallFun_surjective : Surjective (hemiBallFun T hk Q hmem) := by
  intro z
  have hz : ‖(z : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have hl : lift (n := n) ε (z : EuclideanSpace ℝ (Fin k)) ∈ hemi n k ε := lift_mem hk hε hz
  have hl1 : ‖lift (n := n) ε (z : EuclideanSpace ℝ (Fin k))‖ = 1 := hl.1
  have hb : lift (n := n) ε (z : EuclideanSpace ℝ (Fin k)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := mem_closedBall_zero_iff.2 hl1.le
  obtain ⟨p, hp⟩ := T.h.surjective ⟨_, hb⟩
  have hp' : (T.h p : EuclideanSpace ℝ (Fin n)) = lift ε (z : EuclideanSpace ℝ (Fin k)) := by
    rw [hp]
  have hpQ : p.1.support ∈ Q := (hmem p).1 (by rw [hp']; exact hl)
  refine ⟨⟨p, hpQ⟩, Subtype.ext ?_⟩
  change proj hk.le (T.h p : EuclideanSpace ℝ (Fin n)) = (z : EuclideanSpace ℝ (Fin k))
  rw [hp', proj_lift hk]

theorem continuous_hemiBallFun : Continuous (hemiBallFun T hk Q hmem) :=
  Continuous.subtype_mk ((continuous_proj hk.le).comp
    (continuous_subtype_val.comp (T.h.continuous.comp continuous_subtype_val))) _

/-- The polyhedron of a subcomplex triangulating `Hₖ^ε`, as `Bᵏ`. -/
def hemiBall [Finite V] : {x : T.K.Realization // x.1.support ∈ Q} ≃ₜ
    closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  have : CompactSpace {x : T.K.Realization // x.1.support ∈ Q} :=
    isCompact_iff_compactSpace.1 (T.K.isCompact_setOf_support_mem hQ (Set.toFinite _))
  (continuous_hemiBallFun T hk Q hmem).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hemiBallFun_injective T hk hε Q hmem,
      hemiBallFun_surjective T hk hε Q hmem⟩)

theorem hemiBall_apply [Finite V] (x : {x : T.K.Realization // x.1.support ∈ Q}) :
    (hemiBall T hk hε Q hQ hmem x : EuclideanSpace ℝ (Fin k)) =
      proj hk.le (T.h x.1 : EuclideanSpace ℝ (Fin n)) := rfl

end Ball

/-! ### Points with a given support -/

section Support

variable {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι)

/-- Every face `σ` of `K` is the support of a point of `‖K‖` (its barycenter). -/
theorem exists_support_eq {σ : Finset ι} (hσ : σ ∈ K) : ∃ p : K.Realization, p.1.support = σ := by
  classical
  have hne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
  refine ⟨⟨bary σ, bary_mem K hσ hne⟩, ?_⟩
  ext v
  simp only [bary, Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm]
  split_ifs with hv
  · simp only [hv, iff_true]
    have : (#σ : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    simpa using this
  · simp [hv]

end Support

/-! ### Consequences of the hemisphere structure -/

namespace HemisphereTriangulation

variable {n : ℕ} {V : Type*} [LinearOrder V] [Fintype V] (T : HemisphereTriangulation n V)

omit [LinearOrder V] in
theorem P_le_boundary {k : ℕ} (hk : k < n) : T.P k ≤ T.boundary := fun σ hσ => by
  obtain ⟨p, rfl⟩ := exists_support_eq T.K (T.P_le k hk hσ)
  exact (T.norm_eq_one_iff p).1 ((T.mem_P k hk p).2 hσ).1

omit [LinearOrder V] in
theorem N_le_boundary {k : ℕ} (hk : k < n) : T.N k ≤ T.boundary := fun σ hσ => by
  obtain ⟨p, rfl⟩ := exists_support_eq T.K (T.N_le k hk hσ)
  exact (T.norm_eq_one_iff p).1 ((T.mem_N k hk p).2 hσ).1

omit [LinearOrder V] in
/-- `Hₘ^+ ∪ Hₘ^- ⊆ Hₘ₊₁^ε`, for the subcomplexes. -/
theorem sup_le {m : ℕ} (hm : m + 1 < n) :
    T.P m ⊔ T.N m ≤ T.P (m + 1) ∧ T.P m ⊔ T.N m ≤ T.N (m + 1) := by
  constructor <;>
  · rintro σ (hσ | hσ)
    · obtain ⟨p, rfl⟩ := exists_support_eq T.K (T.P_le m (by omega) hσ)
      first
        | exact (T.mem_P (m + 1) hm p).1 (hemi_subset (Nat.lt_succ_self m) 1 1
            ((T.mem_P m (by omega) p).2 hσ))
        | exact (T.mem_N (m + 1) hm p).1 (hemi_subset (Nat.lt_succ_self m) 1 (-1)
            ((T.mem_P m (by omega) p).2 hσ))
    · obtain ⟨p, rfl⟩ := exists_support_eq T.K (T.N_le m (by omega) hσ)
      first
        | exact (T.mem_P (m + 1) hm p).1 (hemi_subset (Nat.lt_succ_self m) (-1) 1
            ((T.mem_N m (by omega) p).2 hσ))
        | exact (T.mem_N (m + 1) hm p).1 (hemi_subset (Nat.lt_succ_self m) (-1) (-1)
            ((T.mem_N m (by omega) p).2 hσ))

/-- The ball lemma for a subcomplex `Q` triangulating `Hₘ₊₁^ε`: mod 2, `∂` of the sum of its
`(m + 1)`-simplices is the sum of the `m`-simplices of `P m ⊔ N m`. -/
theorem bd_faceChain_hemi {m : ℕ} (hm : m + 1 < n) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {Q : PreAbstractSimplicialComplex V} (hQ : Q ≤ T.K.toPreAbstractSimplicialComplex)
    (hmem : ∀ p : T.K.Realization, (T.h p : EuclideanSpace ℝ (Fin n)) ∈ hemi n (m + 1) ε ↔
      p.1.support ∈ Q) (hle : T.P m ⊔ T.N m ≤ Q) :
    bd (ZMod 2) (faceChain Q (m + 2)) = faceChain (T.P m ⊔ T.N m) (m + 1) := by
  refine BallCycles.bd_faceChain_ball hle hQ
    (hemiBall T.toBallTriangulation hm hε Q hQ hmem) fun x => ?_
  rw [hemiBall_apply]
  have hy := (hmem x.1).2 x.2
  have h := norm_proj_sq hm hy
  have h0 := norm_nonneg (proj hm.le (T.h x.1 : EuclideanSpace ℝ (Fin n)))
  have e1 : ‖proj hm.le (T.h x.1 : EuclideanSpace ℝ (Fin n))‖ = 1 ↔
      (T.h x.1 : EuclideanSpace ℝ (Fin n)) ⟨m + 1, hm⟩ = 0 := by
    constructor
    · intro h1
      rw [h1] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    · intro h1
      rw [h1] at h
      exact (sq_eq_sq₀ h0 zero_le_one).1 (by rw [h]; ring)
  rw [e1, coord_eq_zero_iff hm hy, T.mem_P m (by omega), T.mem_N m (by omega)]
  rfl

/-- **`∂A⁺ₖ = Aₖ₋₁`** and **`∂A⁻ₖ = Aₖ₋₁`**, mod 2, for `1 ≤ k < n`: the hemispheres are balls. -/
theorem bd_faceChain_P_N {m : ℕ} (hm : m + 1 < n) :
    bd (ZMod 2) (faceChain (T.P (m + 1)) (m + 2)) = faceChain (T.P m ⊔ T.N m) (m + 1) ∧
      bd (ZMod 2) (faceChain (T.N (m + 1)) (m + 2)) = faceChain (T.P m ⊔ T.N m) (m + 1) :=
  ⟨T.bd_faceChain_hemi hm (Or.inl rfl) (T.P_le _ hm) (T.mem_P _ hm) (T.sup_le hm).1,
    T.bd_faceChain_hemi hm (Or.inr rfl) (T.N_le _ hm) (T.mem_N _ hm) (T.sup_le hm).2⟩

/-- **A common simplex of `P k` and `N k` has at most `k` vertices**: its polyhedron lies in
`Hₖ^+ ∩ Hₖ^- ≅ Sᵏ⁻¹`. -/
theorem card_le_of_mem_P_of_mem_N {k : ℕ} (hk : k < n) {σ : Finset V} (hP : σ ∈ T.P k)
    (hN : σ ∈ T.N k) : #σ ≤ k := by
  classical
  have hcoord : ∀ p : T.K.Realization, p.1.support ∈ T.P k → p.1.support ∈ T.N k →
      (T.h p : EuclideanSpace ℝ (Fin n)) ⟨k, hk⟩ = 0 := fun p h1 h2 => by
    have a := ((T.mem_P k hk p).2 h1).2.2 ⟨k, hk⟩ rfl
    have b := ((T.mem_N k hk p).2 h2).2.2 ⟨k, hk⟩ rfl
    linarith
  obtain ⟨p, hp⟩ := exists_support_eq T.K (T.P_le k hk hP)
  rcases k with _ | m
  · exfalso
    have hy := (T.mem_P 0 hk p).2 (hp ▸ hP)
    have h0 := hcoord p (hp ▸ hP) (hp ▸ hN)
    have : (T.h p : EuclideanSpace ℝ (Fin n)) = 0 := by
      ext j
      rcases Nat.eq_zero_or_pos j.val with h | h
      · rw [show j = ⟨0, hk⟩ from Fin.ext h, h0]
        rfl
      · exact hy.2.1 j h
    have := hy.1
    simp_all
  · let S := TauCeti.PreAbstractSimplicialComplex.ofGenerators {σ}
    have hSσ : ∀ τ ∈ S, τ.Nonempty ∧ τ ⊆ σ := fun τ hτ => by
      obtain ⟨hne, t, ht, hτt⟩ := TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.1 hτ
      rw [Set.mem_singleton_iff] at ht
      exact ⟨hne, ht ▸ hτt⟩
    have hS : S ≤ T.K.toPreAbstractSimplicialComplex := fun τ hτ =>
      (T.K.isRelLowerSet_faces (T.P_le _ hk hP)).2 (hSσ τ hτ).2 (hSσ τ hτ).1
    have hSP : ∀ τ ∈ S, τ ∈ T.P (m + 1) := fun τ hτ =>
      ((T.P (m + 1)).isRelLowerSet_faces hP).2 (hSσ τ hτ).2 (hSσ τ hτ).1
    have hSN : ∀ τ ∈ S, τ ∈ T.N (m + 1) := fun τ hτ =>
      ((T.N (m + 1)).isRelLowerSet_faces hN).2 (hSσ τ hτ).2 (hSσ τ hτ).1
    let e := onVertsHomeomorph (S := S) hS
    have hnorm : ∀ z, ‖proj hk.le (T.h (e z).1 : EuclideanSpace ℝ (Fin n))‖ = 1 := fun z => by
      have h := norm_proj_sq hk ((T.mem_P _ hk (e z).1).2 (hSP _ (e z).2))
      rw [hcoord _ (hSP _ (e z).2) (hSN _ (e z).2)] at h
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h]; ring)
    let φ : (onVerts S).Realization → Sphere m := fun z =>
      ⟨proj hk.le (T.h (e z).1 : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.2 (hnorm z)⟩
    have hφc : Continuous φ := Continuous.subtype_mk ((continuous_proj hk.le).comp
      (continuous_subtype_val.comp (T.h.continuous.comp
        (continuous_subtype_val.comp e.continuous)))) _
    have hφi : Injective φ := fun z z' hzz => by
      have h := eq_of_proj_eq hk (Or.inl rfl) ((T.mem_P _ hk (e z).1).2 (hSP _ (e z).2))
        ((T.mem_P _ hk (e z').1).2 (hSP _ (e z').2)) (congrArg Subtype.val hzz)
      exact e.injective (Subtype.ext (T.h.injective (Subtype.ext h)))
    have hσS : σ ∈ S := TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.2
      ⟨(T.K.isRelLowerSet_faces (T.P_le _ hk hP)).1, σ, rfl, subset_rfl⟩
    obtain ⟨s, hs⟩ := exists_map_eq hσS
    have := AbstractSimplicialComplex.card_le_of_injective_sphere hφc hφi
      (σ := s) (mem_onVerts.2 (hs ▸ hσS))
    rw [← hs, Finset.card_map]
    exact this

/-- The sum of the `(m + 1)`-vertex faces of `P m ⊔ N m` splits. -/
theorem faceChain_sup {m : ℕ} (hm : m < n) :
    faceChain (T.P m ⊔ T.N m) (m + 1) = faceChain (T.P m) (m + 1) + faceChain (T.N m) (m + 1) := by
  classical
  ext σ
  simp only [Finsupp.add_apply, faceChain_apply]
  have hsup : σ ∈ T.P m ⊔ T.N m ↔ σ ∈ T.P m ∨ σ ∈ T.N m := Iff.rfl
  by_cases hP : σ ∈ T.P m <;> by_cases hN : σ ∈ T.N m <;> by_cases hc : #σ = m + 1 <;>
    simp [hsup, hP, hN, hc]
  have := T.card_le_of_mem_P_of_mem_N hm hP hN
  omega

/-- The `(n - 1)`-simplices of the boundary are those of `Hₙ₋₁^+` and of `Hₙ₋₁^-`. -/
theorem faceChain_boundary {m : ℕ} (T : HemisphereTriangulation (m + 1) V) :
    faceChain T.boundary (m + 1) = faceChain (T.P m) (m + 1) + faceChain (T.N m) (m + 1) := by
  classical
  rw [← T.faceChain_sup (Nat.lt_succ_self m)]
  ext σ
  simp only [faceChain_apply]
  have h : σ ∈ T.boundary ↔ σ ∈ T.P m ⊔ T.N m := by
    constructor
    · intro hσ
      obtain ⟨p, rfl⟩ := exists_support_eq T.K (T.boundary_le hσ)
      rcases mem_hemi_or m ((T.norm_eq_one_iff p).2 hσ) with h | h
      · exact Or.inl ((T.mem_P m (Nat.lt_succ_self m) p).1 h)
      · exact Or.inr ((T.mem_N m (Nat.lt_succ_self m) p).1 h)
    · rintro (h | h)
      · exact T.P_le_boundary (Nat.lt_succ_self m) h
      · exact T.N_le_boundary (Nat.lt_succ_self m) h
  simp only [h]

omit [LinearOrder V] [Fintype V] in
/-- `H₀^+` is a vertex `u`: the faces of `P 0` are `{u}`. -/
theorem exists_P_zero {m : ℕ} (T : HemisphereTriangulation (m + 1) V) :
    ∃ u : V, ∀ σ, σ ∈ T.P 0 ↔ σ = {u} := by
  classical
  have h0 : (0 : ℕ) < m + 1 := Nat.succ_pos m
  have hl := lift_mem (n := m + 1) h0 (Or.inl rfl) (z := 0) (by simp)
  obtain ⟨p, hp⟩ := T.h.surjective ⟨_, mem_closedBall_zero_iff.2 (le_of_eq hl.1)⟩
  have hpP : p.1.support ∈ T.P 0 := (T.mem_P 0 h0 p).1 (by rw [hp]; exact hl)
  obtain ⟨u, hu⟩ := ((T.P 0).isRelLowerSet_faces hpP).1
  have hvert : ∀ v, {v} ∈ T.P 0 → v = u := fun v hv => by
    have a := (T.mem_P 0 h0 (vertex T.K v)).2 (by rwa [support_vertex])
    have b := (T.mem_P 0 h0 (vertex T.K u)).2 (by
      rw [support_vertex]
      exact ((T.P 0).isRelLowerSet_faces hpP).2 (Finset.singleton_subset_iff.2 hu)
        (Finset.singleton_nonempty u))
    exact vertex_injective T.K (T.h.injective (Subtype.ext (eq_of_mem_hemi_zero a b)))
  refine ⟨u, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · obtain ⟨v, hv⟩ := ((T.P 0).isRelLowerSet_faces hσ).1
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hvert v ((T.P 0).isRelLowerSet_faces hσ |>.2
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)) ▸ hv, fun w hw => ?_⟩
    exact hvert w (((T.P 0).isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hw)
      (Finset.singleton_nonempty w))
  · rw [hσ]
    exact ((T.P 0).isRelLowerSet_faces hpP).2 (Finset.singleton_subset_iff.2 hu)
      (Finset.singleton_nonempty u)

omit [LinearOrder V] [Fintype V] in
/-- The vertex map `ν` is an involution of the boundary vertices. -/
theorem nu_nu {v : V} (hv : {v} ∈ T.boundary) : T.ν (T.ν v) = v ∧ {T.ν v} ∈ T.boundary := by
  classical
  have hb : ∀ w : V, {w} ∈ T.boundary → {T.ν w} ∈ T.boundary := fun w hw => by
    have := T.map_boundary {w} hw
    simpa using this
  have hant : ∀ w : V, ∀ hw : (vertex T.K w).1.support ∈ T.boundary,
      T.antipode (vertex T.K w) hw = vertex T.K (T.ν w) := fun w hw => by
    apply Subtype.ext
    change Finsupp.mapDomain T.ν (vertex T.K w).1 = (vertex T.K (T.ν w)).1
    rw [vertex_val, vertex_val, Finsupp.mapDomain_single]
  have hs : ∀ w, {w} ∈ T.boundary → (vertex T.K w).1.support ∈ T.boundary := fun w hw => by
    rwa [support_vertex]
  have h1 := T.h_antipode _ (hs v hv)
  rw [hant] at h1
  have h2 := T.h_antipode _ (hs _ (hb v hv))
  rw [hant, h1, neg_neg] at h2
  exact ⟨vertex_injective T.K (T.h.injective h2), hb v hv⟩

omit [LinearOrder V] [Fintype V] in
theorem nu_nu_of_mem {σ : Finset V} (hσ : σ ∈ T.boundary) {v : V} (hv : v ∈ σ) :
    T.ν (T.ν v) = v :=
  (T.nu_nu ((T.boundary.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v))).1

omit [LinearOrder V] [Fintype V] in
theorem injOn_nu {σ : Finset V} (hσ : σ ∈ T.boundary) : Set.InjOn T.ν σ := fun a ha b hb hab => by
  rw [← T.nu_nu_of_mem hσ ha, ← T.nu_nu_of_mem hσ hb, hab]

/-- `ν` maps the simplices of `Hₖ^ε` to those of `Hₖ^{-ε}`. -/
theorem image_nu_mem {k : ℕ} {ε : ℝ} {Q Q' : PreAbstractSimplicialComplex V}
    (hQ : Q ≤ T.boundary)
    (hmQ : ∀ p : T.K.Realization, p.1.support ∈ Q →
      (T.h p : EuclideanSpace ℝ (Fin n)) ∈ hemi n k ε)
    (hmQ' : ∀ p : T.K.Realization, (T.h p : EuclideanSpace ℝ (Fin n)) ∈ hemi n k (-ε) →
      p.1.support ∈ Q')
    {σ : Finset V} (hσ : σ ∈ Q) : σ.image T.ν ∈ Q' := by
  classical
  obtain ⟨p, rfl⟩ := exists_support_eq T.K (T.boundary_le (hQ hσ))
  have hpb := hQ hσ
  have hq := hmQ' (T.antipode p hpb) (by rw [T.h_antipode]; exact neg_mem_hemi (hmQ p hσ))
  have hsupp : (T.antipode p hpb).1.support = p.1.support.image T.ν :=
    Finsupp.mapDomain_support_of_injOn _ (T.injOn_nu hpb)
  rw [hsupp] at hq
  convert hq

/-- A vertex map that is an involution on the faces of `Q₁` and `Q₂` and exchanges them carries
the sum of the `j`-vertex faces of `Q₁` to that of `Q₂`. -/
theorem pushTwo_faceChain {Q₁ Q₂ : PreAbstractSimplicialComplex V} (ν : V → V)
    (hinv₁ : ∀ σ : Finset V, σ ∈ Q₁ → ∀ v ∈ σ, ν (ν v) = v)
    (hinv₂ : ∀ σ : Finset V, σ ∈ Q₂ → ∀ v ∈ σ, ν (ν v) = v)
    (h₁₂ : ∀ σ : Finset V, σ ∈ Q₁ → σ.image ν ∈ Q₂)
    (h₂₁ : ∀ σ : Finset V, σ ∈ Q₂ → σ.image ν ∈ Q₁) (j : ℕ) :
    pushTwo ν (faceChain Q₁ j) = faceChain Q₂ j := by
  classical
  have himg : ∀ σ : Finset V, (∀ v ∈ σ, ν (ν v) = v) → (σ.image ν).image ν = σ := fun σ h => by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := σ)]
    exact Finset.image_congr fun v hv => h v hv
  have hinj : ∀ σ : Finset V, (∀ v ∈ σ, ν (ν v) = v) → Set.InjOn ν σ :=
    fun σ h a ha b hb hab => by
    rw [← h a ha, ← h b hb, hab]
  ext τ
  rw [pushTwo_apply, faceChain_apply]
  split_ifs with hτ
  · obtain ⟨hτQ, hτc⟩ := hτ
    have hs0 : τ.image ν ∈ Q₁ := h₂₁ τ hτQ
    have hc0 : #(τ.image ν) = j := by
      rw [Finset.card_image_of_injOn (hinj τ (hinv₂ τ hτQ)), hτc]
    rw [Finset.sum_eq_single_of_mem (τ.image ν)]
    · simp [faceChain_apply, hs0, hc0]
    · simp only [Finset.mem_filter, Finsupp.mem_support_iff, faceChain_apply]
      refine ⟨by simp [hs0, hc0], himg τ (hinv₂ τ hτQ), by rw [hc0, hτc]⟩
    · intro s hs hne
      simp only [Finset.mem_filter] at hs
      exact absurd (by rw [← hs.2.1, himg s (hinv₁ s (by
        have := hs.1
        rw [Finsupp.mem_support_iff, faceChain_apply] at this
        split_ifs at this with h
        · exact h.1
        · exact absurd rfl this))]) hne
  · refine Finset.sum_eq_zero fun s hs => ?_
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, faceChain_apply] at hs
    obtain ⟨hs1, hs2, hs3⟩ := hs
    split_ifs at hs1 with h
    · exact absurd ⟨hs2 ▸ h₁₂ s h.1, hs3 ▸ h.2⟩ hτ
    · exact absurd rfl hs1

end HemisphereTriangulation

end TopComb
