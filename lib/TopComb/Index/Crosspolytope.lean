module

public import TopComb.Basic.Continuity
public import TopComb.Index.Antipodal
public import TopComb.Index.Products.Hopf
public import TopComb.Prescribable.Complex
public import TopComb.Tverberg.Constraints.Crosspolytope

@[expose] public section

/-!
# The crosspolytope boundary, the join map of a simplex, and Fan-type covering theorems

The boundary `{z | ∑ |zᵢ| = 1}` of the crosspolytope is the deleted join `(Δ_M)^{*2}_Δ`: a point
`z` lies in the face spanned by its positive support `σ` and the negatives of its negative
support `τ`. This module collects the constructions on it used by arXiv:2010.11996 (spaces of
embeddings, Section 3.2 and Corollary 1.4) and arXiv:2509.07247 (F. Frick, Z. Wellner, covering
generalizations of the Borsuk–Ulam theorem in the style of Fan's theorem).

1. *Supports and positive parts.* `posSupp`, `negSupp`; the positive part `posCoords z` and its
   mass `posMass z = ∑ max(zᵢ, 0)`; `(posMass z)⁻¹ • posCoords z` is a point of the simplex
   supported in `posSupp z`.
2. *The sphere and the crosspolytope boundary.* `crossNormalize z = z / ∑ |zᵢ|`;
   `sphereToDeletedJoin` (Section 3.2 of arXiv:2010.11996) and `boundarySphereMap`, a map from
   the `p`-sphere to the boundary of the `(p+1)`-simplex whose antipodal values have disjoint
   supports (Corollary 1.4 of arXiv:2010.11996).
3. *The join map of a simplex.* `simplexJoinMap h z = (t⁺ h(z⁺/t⁺) − t⁻ h(z⁻/t⁻), t⁺ − t⁻)` of
   `h : Δ_M → V`: continuous, odd, and its zeros give disjoint faces whose images under `h` meet.
4. *The covering map and the limit `ε → 0`.* `coverMap ε B B'` turns closed sets `Bᵢ` and their
   images `B'ᵢ` under an involution into an odd map `y ↦ (max(0, ε − d(y, Bᵢ)) −
   max(0, ε − d(y, B'ᵢ)))ᵢ`; `exists_of_forall_thickening` passes from thickenings to the closed
   sets by compactness.
5. *The covering theorem on spheres.* `exists_pattern_of_odd`: for closed `Aᵢ ⊆ Sⁿ` with
   `Aᵢ ∩ −Aᵢ = ∅` whose copies `±Aᵢ` cover `Sⁿ`, and any continuous odd map
   `f : ℝ^{M+1} ∖ 0 → ℝⁿ`, some zero `z` of `f` has a sign pattern `(S, T)` with
   `⋂_S Aᵢ ∩ ⋂_T (−Aᵢ) ≠ ∅` (the argument of Theorem 2.5 of arXiv:2509.07247).
-/

noncomputable section

open Set Metric Filter Topology

namespace TopComb

/-! ### 1. Supports and positive parts -/

/-- The positive support `{i | z i > 0}`. -/
def posSupp {ι : Type*} [Fintype ι] (z : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => 0 < z i

/-- The negative support `{i | z i < 0}`. -/
def negSupp {ι : Type*} [Fintype ι] (z : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => z i < 0

/-- The positive part `(max(zᵢ, 0))ᵢ` of a vector. -/
def posCoords {ι : Type*} (z : ι → ℝ) : ι → ℝ := fun i => max (z i) 0

/-- The mass `∑ max(zᵢ, 0)` of the positive part of a vector. -/
def posMass {ι : Type*} [Fintype ι] (z : ι → ℝ) : ℝ := ∑ i, max (z i) 0

section Supports

variable {ι : Type*} [Fintype ι]

@[simp] theorem mem_posSupp {z : ι → ℝ} {i : ι} : i ∈ posSupp z ↔ 0 < z i := by
  simp [posSupp]

@[simp] theorem mem_negSupp {z : ι → ℝ} {i : ι} : i ∈ negSupp z ↔ z i < 0 := by
  simp [negSupp]

theorem disjoint_posSupp_negSupp (z : ι → ℝ) : Disjoint (posSupp z) (negSupp z) :=
  Finset.disjoint_left.2 fun _ h h' => (mem_posSupp.1 h).not_gt (mem_negSupp.1 h')

theorem posSupp_neg (z : ι → ℝ) : posSupp (-z) = negSupp z := by
  ext i; simp

theorem negSupp_neg (z : ι → ℝ) : negSupp (-z) = posSupp z := by
  ext i; simp

theorem posMass_nonneg (z : ι → ℝ) : 0 ≤ posMass z :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem continuous_posMass : Continuous (posMass (ι := ι)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).max continuous_const

omit [Fintype ι] in
theorem continuous_posCoords : Continuous (posCoords (ι := ι)) :=
  continuous_pi fun i => (continuous_apply i).max continuous_const

theorem posMass_add_posMass_neg (z : ι → ℝ) : posMass z + posMass (-z) = ∑ i, |z i| := by
  simp only [posMass, ← Finset.sum_add_distrib, Pi.neg_apply,
    max_zero_add_max_neg_zero_eq_abs_self]

/-- A nonzero vector with coordinate sum zero has positive mass in its positive part. -/
theorem posMass_pos_of_sum_eq_zero {z : ι → ℝ} (hs : ∑ i, z i = 0) (hne : z ≠ 0) :
    0 < posMass z := by
  obtain ⟨i, -, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero z hs
    (by obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; exact ⟨i, Finset.mem_univ i, hi⟩)
  exact (lt_max_of_lt_left hi).trans_le
    (Finset.single_le_sum (fun j _ => le_max_right (z j) 0) (Finset.mem_univ i))

theorem supp_posCoords_subset (z : ι → ℝ) : supp (posCoords z) ⊆ posSupp z :=
  fun _ hi => mem_posSupp.2 (lt_of_not_ge fun h => mem_supp.1 hi (max_eq_right h))

/-- The normalized positive part is supported in the positive support. -/
theorem supp_inv_posMass_smul_subset (z : ι → ℝ) :
    supp ((posMass z)⁻¹ • posCoords z) ⊆ posSupp z := by
  intro i hi
  rw [mem_supp] at hi
  rw [mem_posSupp]
  by_contra hc
  exact hi (by simp [posCoords, max_eq_right (not_lt.1 hc)])

end Supports

theorem inv_posMass_smul_mem_Simplex {M : ℕ} {z : Fin (M + 1) → ℝ} (hz : 0 < posMass z) :
    (posMass z)⁻¹ • posCoords z ∈ Simplex M := by
  refine ⟨fun v => mul_nonneg (inv_nonneg.2 hz.le) (le_max_right _ _), ?_⟩
  simp only [posCoords, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hz.ne'

/-! ### 2. The sphere and the crosspolytope boundary -/

/-- Radial projection `z ↦ z / ∑ |zᵢ|` onto the boundary of the crosspolytope. -/
def crossNormalize {ι : Type*} [Fintype ι] (z : ι → ℝ) : ι → ℝ := (∑ i, |z i|)⁻¹ • z

section CrossNormalize

variable {ι : Type*} [Fintype ι]

theorem crossNormalize_neg (z : ι → ℝ) : crossNormalize (-z) = -crossNormalize z := by
  simp [crossNormalize]

theorem sum_abs_crossNormalize {z : ι → ℝ} (hz : z ≠ 0) : ∑ i, |crossNormalize z i| = 1 := by
  have hp := sum_abs_pos hz
  simp only [crossNormalize, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hp,
    ← Finset.mul_sum]
  exact inv_mul_cancel₀ hp.ne'

theorem posSupp_crossNormalize {z : ι → ℝ} (hz : z ≠ 0) :
    posSupp (crossNormalize z) = posSupp z := by
  ext i
  simp [crossNormalize, mul_pos_iff_of_pos_left (inv_pos.2 (sum_abs_pos hz))]

theorem negSupp_crossNormalize {z : ι → ℝ} (hz : z ≠ 0) :
    negSupp (crossNormalize z) = negSupp z := by
  rw [← posSupp_neg, ← posSupp_neg, ← crossNormalize_neg]
  exact posSupp_crossNormalize (neg_ne_zero.2 hz)

theorem continuousOn_crossNormalize : ContinuousOn (crossNormalize (ι := ι)) {z | z ≠ 0} :=
  ((continuous_finsetSum _ fun i _ => (continuous_apply i).abs).continuousOn.inv₀
    fun _ hz => (sum_abs_pos hz).ne').smul continuousOn_id

end CrossNormalize

theorem crossNormalize_mem {M : ℕ} {z : Fin (M + 1) → ℝ} (hz : z ≠ 0) :
    crossNormalize z ∈ CrosspolytopeBoundary M :=
  sum_abs_crossNormalize hz

open Examples

theorem sphere_vector_ne_zero {p : ℕ} (x : Sphere p) : x.val ≠ 0 := by
  intro h
  have := x.property
  simp [h] at this

/-- The coordinates `(x₀, …, x_p)` of a point of the sphere do not all vanish. -/
theorem sphere_coords_ne_zero {p : ℕ} (x : Sphere p) : (fun i => x.val i) ≠ 0 := fun h =>
  sphere_vector_ne_zero x (by ext i; exact congrFun h i)

/-- The vector `(−∑ xᵢ, x₀, …, x_p)` with coordinate sum zero. -/
def balancedCoords {p : ℕ} (x : Sphere p) : Fin (p+2) → ℝ :=
  Fin.cons (-∑ i, x.val i) (fun i => x.val i)

theorem balancedCoords_sum {p : ℕ} (x : Sphere p) :
    ∑ i, balancedCoords x i = 0 := by
  simp [balancedCoords, Fin.sum_univ_succ]

theorem balancedCoords_ne_zero {p : ℕ} (x : Sphere p) : balancedCoords x ≠ 0 := by
  intro h
  apply sphere_vector_ne_zero x
  ext i
  have := congrFun h i.succ
  simpa [balancedCoords] using this

theorem balancedCoords_neg {p : ℕ} (x : Sphere p) :
    balancedCoords (-x) = -balancedCoords x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [balancedCoords, Finset.sum_neg_distrib]

theorem continuous_balancedCoords (p : ℕ) :
    Continuous (balancedCoords : Sphere p → Fin (p+2) → ℝ) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [balancedCoords, Fin.cons_zero]
    fun_prop
  · simp only [balancedCoords, Fin.cons_succ]
    fun_prop

theorem posMass_balancedCoords_pos {p : ℕ} (x : Sphere p) : 0 < posMass (balancedCoords x) :=
  posMass_pos_of_sum_eq_zero (balancedCoords_sum x) (balancedCoords_ne_zero x)

/-- The normalized positive part of `balancedCoords x`, a point of the `(p+1)`-simplex. -/
def boundaryCoords {p : ℕ} (x : Sphere p) : Fin (p+2) → ℝ :=
  (posMass (balancedCoords x))⁻¹ • posCoords (balancedCoords x)

theorem boundaryCoords_simplex {p : ℕ} (x : Sphere p) :
    boundaryCoords x ∈ Simplex (p+1) :=
  inv_posMass_smul_mem_Simplex (posMass_balancedCoords_pos x)

theorem supp_boundaryCoords_subset {p : ℕ} (x : Sphere p) :
    supp (boundaryCoords x) ⊆ posSupp (balancedCoords x) :=
  supp_inv_posMass_smul_subset _

theorem boundaryCoords_card {p : ℕ} (x : Sphere p) :
    (supp (boundaryCoords x)).card ≤ p+1 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (balancedCoords (-x))
    (balancedCoords_sum (-x)) (by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (balancedCoords_ne_zero (-x))
      exact ⟨i, Finset.mem_univ i, hi⟩)
  rw [balancedCoords_neg] at hj
  have hsub : supp (boundaryCoords x) ⊆ Finset.univ.erase j := fun i hi =>
    Finset.mem_erase.mpr ⟨fun h => by
      subst i
      exact (mem_posSupp.1 (supp_boundaryCoords_subset x hi)).not_gt (neg_pos.mp hj),
      Finset.mem_univ i⟩
  simpa using Finset.card_le_card hsub

theorem boundaryCoords_mem {p : ℕ} (x : Sphere p) :
    boundaryCoords x ∈ ((Cx.full (p+1)).skel p).space := by
  have hs := boundaryCoords_simplex x
  exact ⟨hs.1, hs.2, supp_nonempty_of_mem_Simplex hs, boundaryCoords_card x⟩

theorem continuous_boundaryCoords (p : ℕ) :
    Continuous (boundaryCoords : Sphere p → Fin (p+2) → ℝ) :=
  ((continuous_posMass.comp (continuous_balancedCoords p)).inv₀
    fun x => (posMass_balancedCoords_pos x).ne').smul
    (continuous_posCoords.comp (continuous_balancedCoords p))

/-- A sphere parametrizes pairs of points in disjoint faces of a simplex boundary.
The construction used for Corollary 1.4 of arXiv:2010.11996. -/
def boundarySphereMap (p : ℕ) : C(Sphere p, ((Cx.full (p+1)).skel p).space) :=
  ⟨fun x => ⟨boundaryCoords x, boundaryCoords_mem x⟩,
    (continuous_boundaryCoords p).subtype_mk _⟩

/-- Antipodal sphere points give disjoint supports in the simplex boundary.
The configuration underlying Corollary 1.4 of arXiv:2010.11996. -/
theorem boundarySphereMap_disjoint (p : ℕ) (x : Sphere p) :
    Disjoint (supp (boundarySphereMap p x).val) (supp (boundarySphereMap p (-x)).val) := by
  refine (disjoint_posSupp_negSupp (balancedCoords x)).mono (supp_boundaryCoords_subset x) ?_
  rw [← posSupp_neg, ← balancedCoords_neg]
  exact supp_boundaryCoords_subset (-x)

/-- The positive and negative parts `(z⁺, z⁻)` of `z = crossNormalize x` for a sphere point `x`,
a point of the deleted join `J 2 N`. -/
def sphereSplit {N : ℕ} (x : Sphere N) : Fin 2 → Fin (N+1) → ℝ :=
  ![posCoords (crossNormalize fun i => x.val i), posCoords (-crossNormalize fun i => x.val i)]

theorem sphereSplit_mem {N : ℕ} (x : Sphere N) : sphereSplit x ∈ J 2 N := by
  set z := crossNormalize fun i => x.val i
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> exact le_max_right _ _
  · simp only [Fin.sum_univ_two, sphereSplit, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (posMass_add_posMass_neg z).trans (sum_abs_crossNormalize (sphere_coords_ne_zero x))
  · have h := (disjoint_posSupp_negSupp z).mono (supp_posCoords_subset z)
      ((supp_posCoords_subset (-z)).trans (posSupp_neg z).le)
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h
    · exact h.symm
    · exact (hij rfl).elim

theorem continuous_sphereSplit (N : ℕ) :
    Continuous (sphereSplit : Sphere N → Fin 2 → Fin (N+1) → ℝ) := by
  have hz : Continuous fun x : Sphere N => crossNormalize fun i => x.val i :=
    continuousOn_crossNormalize.comp_continuous (by fun_prop) sphere_coords_ne_zero
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_posCoords.comp hz
  · exact continuous_posCoords.comp hz.neg

/-- Positive and negative coordinates, normalized by their total absolute sum, give a map
from the sphere to the deleted join; see Section 3.2 of arXiv:2010.11996. -/
def sphereToDeletedJoin (N : ℕ) : C(Sphere N, ↥(J 2 N)) :=
  ⟨fun x => ⟨sphereSplit x, sphereSplit_mem x⟩,
    (continuous_sphereSplit N).subtype_mk _⟩

/-- The antipodal action becomes interchange of the two deleted-join factors.
Section 3.2 of arXiv:2010.11996. -/
theorem sphereToDeletedJoin_neg (N : ℕ) (x : Sphere N) :
    (sphereToDeletedJoin N (-x)).val =
      tupAct (Equiv.swap (0 : Fin 2) 1) (sphereToDeletedJoin N x).val := by
  have hc : (crossNormalize fun i => -x.val i) = -crossNormalize fun i => x.val i :=
    crossNormalize_neg fun i => x.val i
  ext i j
  fin_cases i <;> simp [sphereToDeletedJoin, sphereSplit, tupAct, hc]

/-! ### 3. The join map of a simplex -/

section JoinMap

variable {M : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `t⁺ h(z⁺/t⁺)` with `t⁺ = posMass z`, and `0` when `t⁺ = 0`. -/
def simplexHalfJoin (h : (Fin (M + 1) → ℝ) → V) (z : Fin (M + 1) → ℝ) : V :=
  if 0 < posMass z then posMass z • h ((posMass z)⁻¹ • posCoords z) else 0

/-- The join map `ĥ(z) = (t⁺ h(z⁺/t⁺) − t⁻ h(z⁻/t⁻), t⁺ − t⁻)` of `h : Δ_M → V`, where
`z⁻ = (−z)⁺` and `t⁻ = ∑ z⁻ᵢ`. On the boundary of the crosspolytope, `∑ |zᵢ| = 1`, it sends
`λx + (1 − λ)(−y)` (`x, y ∈ Δ_M` with disjoint supports) to `(λh(x) − (1 − λ)h(y), 2λ − 1)`;
see the proof of Theorem 2.5 of arXiv:2509.07247. -/
def simplexJoinMap (h : (Fin (M + 1) → ℝ) → V) (z : Fin (M + 1) → ℝ) : V × ℝ :=
  (simplexHalfJoin h z - simplexHalfJoin h (-z), posMass z - posMass (-z))

theorem simplexJoinMap_neg (h : (Fin (M + 1) → ℝ) → V) (z : Fin (M + 1) → ℝ) :
    simplexJoinMap h (-z) = -simplexJoinMap h z := by
  simp only [simplexJoinMap, neg_neg, Prod.neg_mk, neg_sub]

theorem continuous_simplexHalfJoin {h : (Fin (M + 1) → ℝ) → V}
    (hh : ContinuousOn h (Simplex M)) : Continuous (simplexHalfJoin h) := by
  obtain ⟨C, hC⟩ := norm_le_of_isCompact_continuousOn (isCompact_Simplex M) hh
  rw [← continuousOn_univ]
  refine continuousOn_ite_pos_smul (C := C) continuous_posMass.continuousOn
    (fun z _ => posMass_nonneg z) ?_ fun z _ hz => hC _ (inv_posMass_smul_mem_Simplex hz)
  have hX : ContinuousOn (fun z : Fin (M + 1) → ℝ => (posMass z)⁻¹ • posCoords z)
      {z | z ∈ Set.univ ∧ 0 < posMass z} :=
    ((continuous_posMass (ι := Fin (M + 1))).continuousOn.inv₀
      (s := {z | z ∈ Set.univ ∧ 0 < posMass z}) fun _ hz => hz.2.ne').smul
      continuous_posCoords.continuousOn
  exact hh.comp hX fun z hz => inv_posMass_smul_mem_Simplex hz.2

theorem continuous_simplexJoinMap {h : (Fin (M + 1) → ℝ) → V}
    (hh : ContinuousOn h (Simplex M)) : Continuous (simplexJoinMap h) :=
  ((continuous_simplexHalfJoin hh).sub
    ((continuous_simplexHalfJoin hh).comp continuous_neg)).prodMk
    (continuous_posMass.sub (continuous_posMass.comp continuous_neg))

/-- A zero `z ≠ 0` of the join map has nonempty positive and negative supports, and `h` maps the
faces they span to sets that meet. -/
theorem simplexJoinMap_eq_zero {h : (Fin (M + 1) → ℝ) → V} {z : Fin (M + 1) → ℝ} (hz : z ≠ 0)
    (h0 : simplexJoinMap h z = 0) :
    (posSupp z).Nonempty ∧ (negSupp z).Nonempty ∧
      (h '' face (posSupp z) ∩ h '' face (negSupp z)).Nonempty := by
  simp only [simplexJoinMap, Prod.mk_eq_zero, sub_eq_zero] at h0
  obtain ⟨hh, ht⟩ := h0
  have hsum : 0 < posMass z + posMass (-z) := by
    rw [posMass_add_posMass_neg]
    exact sum_abs_pos hz
  have hp : 0 < posMass z := by linarith
  have hn : 0 < posMass (-z) := by linarith
  have hpS := inv_posMass_smul_mem_Simplex hp
  have hnS := inv_posMass_smul_mem_Simplex hn
  have hpF : (posMass z)⁻¹ • posCoords z ∈ face (posSupp z) :=
    ⟨hpS, supp_inv_posMass_smul_subset z⟩
  have hnF : (posMass (-z))⁻¹ • posCoords (-z) ∈ face (negSupp z) :=
    ⟨hnS, (posSupp_neg z) ▸ supp_inv_posMass_smul_subset (-z)⟩
  refine ⟨(supp_nonempty_of_mem_Simplex hpS).mono (supp_inv_posMass_smul_subset z),
    ((supp_nonempty_of_mem_Simplex hnS).mono (supp_inv_posMass_smul_subset (-z))).mono
      (posSupp_neg z).le, ⟨_, ⟨_, hpF, rfl⟩, _, hnF, ?_⟩⟩
  simp only [simplexHalfJoin, ite_eq_left hp, ite_eq_left hn] at hh
  rw [← ht] at hh ⊢
  exact (smul_right_injective V hp.ne' hh).symm

end JoinMap

/-! ### 4. The covering map and the limit `ε → 0` -/

section CoverMap

variable {Y ι : Type*} [PseudoMetricSpace Y]

/-- The covering map of the families `B`, `B'`: coordinate `i` is
`max(0, ε − d(y, Bᵢ)) − max(0, ε − d(y, B'ᵢ))`. -/
def coverMap (ε : ℝ) (B B' : ι → Set Y) (y : Y) : ι → ℝ :=
  fun i => max 0 (ε - infDist y (B i)) - max 0 (ε - infDist y (B' i))

theorem continuous_coverMap (ε : ℝ) (B B' : ι → Set Y) : Continuous (coverMap ε B B') :=
  continuous_pi fun _ =>
    (continuous_const.max (continuous_const.sub (continuous_infDist_pt _))).sub
      (continuous_const.max (continuous_const.sub (continuous_infDist_pt _)))

/-- Distances transform along an isometric involution `ρ`: `d(ρ y, s) = d(y, ρ⁻¹ s)`. -/
theorem infDist_apply_of_involutive {ρ : Y → Y} (hρ : Isometry ρ) (hinv : Function.Involutive ρ)
    (y : Y) (s : Set Y) : infDist (ρ y) s = infDist y (ρ ⁻¹' s) := by
  rw [← Set.image_eq_preimage_of_inverse hinv.leftInverse hinv.rightInverse, ← infDist_image hρ,
    hinv y]

/-- The covering map is odd under any map `ρ` that exchanges the distances to `Bᵢ` and `B'ᵢ`. -/
theorem coverMap_apply_of_infDist {ε : ℝ} {B B' : ι → Set Y} {ρ : Y → Y}
    (h₁ : ∀ y i, infDist (ρ y) (B i) = infDist y (B' i))
    (h₂ : ∀ y i, infDist (ρ y) (B' i) = infDist y (B i)) (y : Y) :
    coverMap ε B B' (ρ y) = -coverMap ε B B' y := by
  ext i
  simp only [coverMap, h₁, h₂, Pi.neg_apply, neg_sub]

theorem coverMap_ne_zero {ε : ℝ} (hε : 0 < ε) {B B' : ι → Set Y}
    (hne : ∀ i, (B i).Nonempty ↔ (B' i).Nonempty)
    (hdisj : ∀ i, Disjoint (thickening ε (B i)) (thickening ε (B' i)))
    (hcov : ∀ y, ∃ i, y ∈ B i ∨ y ∈ B' i) (y : Y) : coverMap ε B B' y ≠ 0 := by
  obtain ⟨i, hi⟩ := hcov y
  intro h0
  have h := congrFun h0 i
  simp only [coverMap, Pi.zero_apply] at h
  rcases hi with hi | hi
  · have hne' : (B' i).Nonempty := (hne i).1 ⟨y, hi⟩
    have hy : y ∉ thickening ε (B' i) := fun hy' =>
      Set.disjoint_left.1 (hdisj i) (self_subset_thickening hε _ hi) hy'
    rw [mem_thickening_iff_infDist_lt hne', not_lt] at hy
    rw [infDist_zero_of_mem hi, max_eq_right (by linarith), max_eq_left (by linarith)] at h
    linarith
  · have hne' : (B i).Nonempty := (hne i).2 ⟨y, hi⟩
    have hy : y ∉ thickening ε (B i) := fun hy' =>
      Set.disjoint_left.1 (hdisj i) hy' (self_subset_thickening hε _ hi)
    rw [mem_thickening_iff_infDist_lt hne', not_lt] at hy
    rw [infDist_zero_of_mem hi, max_eq_left (a := 0) (by linarith),
      max_eq_right (a := 0) (by linarith)] at h
    linarith

theorem mem_thickening_of_coverMap_pos {ε : ℝ} {B B' : ι → Set Y}
    (hne : ∀ i, (B i).Nonempty ↔ (B' i).Nonempty) {y : Y} {i : ι}
    (h : 0 < coverMap ε B B' y i) : y ∈ thickening ε (B i) := by
  simp only [coverMap] at h
  rcases (B i).eq_empty_or_nonempty with he | hne'
  · have he' : B' i = ∅ := Set.not_nonempty_iff_eq_empty.1 fun h' =>
      (Set.not_nonempty_iff_eq_empty.2 he) ((hne i).2 h')
    simp [he, he'] at h
  · rw [mem_thickening_iff_infDist_lt hne']
    by_contra hc
    rw [max_eq_left (by linarith)] at h
    linarith [le_max_left 0 (ε - infDist y (B' i))]

theorem mem_thickening_of_coverMap_neg {ε : ℝ} {B B' : ι → Set Y}
    (hne : ∀ i, (B i).Nonempty ↔ (B' i).Nonempty) {y : Y} {i : ι}
    (h : coverMap ε B B' y i < 0) : y ∈ thickening ε (B' i) := by
  simp only [coverMap] at h
  rcases (B' i).eq_empty_or_nonempty with he | hne'
  · have he' : B i = ∅ := Set.not_nonempty_iff_eq_empty.1 fun h' =>
      (Set.not_nonempty_iff_eq_empty.2 he) ((hne i).1 h')
    simp [he, he'] at h
  · rw [mem_thickening_iff_infDist_lt hne']
    by_contra hc
    have h0 : max 0 (ε - infDist y (B' i)) = 0 := max_eq_left (by linarith)
    rw [h0] at h
    linarith [le_max_left 0 (ε - infDist y (B i))]

/-- Two families of closed sets in a compact space have disjoint `ε`-thickenings for some `ε > 0`,
if the sets are pairwise disjoint. -/
theorem exists_thickenings_disjoint [Finite ι] [CompactSpace Y] {B B' : ι → Set Y}
    (hB : ∀ i, IsClosed (B i)) (hB' : ∀ i, IsClosed (B' i)) (hdisj : ∀ i, Disjoint (B i) (B' i)) :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀, ∀ i, Disjoint (thickening ε (B i)) (thickening ε (B' i)) := by
  have h : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (thickening ε (B i)) (thickening ε (B' i)) := by
    intro i
    obtain ⟨δ, hδ, hd⟩ := (hdisj i).exists_thickenings (hB i).isCompact (hB' i)
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
    exact hd.mono (thickening_mono hε.2 _) (thickening_mono hε.2 _)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (Filter.eventually_all.2 h)
  refine ⟨u / 2, half_pos hu, fun ε hε i => ?_⟩
  rcases le_or_gt ε 0 with h0 | h0
  · simp [thickening_of_nonpos h0]
  · exact hsub ⟨h0, by linarith⟩ i

end CoverMap

/-- If for every `ε > 0` some pattern `(S, T)` with `P S T` is realized by a point in the
`ε`-thickenings of `Bᵢ`, `i ∈ S`, and of `B'ᵢ`, `i ∈ T`, then some pattern with `P` is realized
in the closed sets themselves. -/
theorem exists_of_forall_thickening {Y ι : Type*} [MetricSpace Y] [CompactSpace Y] [Fintype ι]
    [DecidableEq ι] {B B' : ι → Set Y} (hB : ∀ i, IsClosed (B i)) (hB' : ∀ i, IsClosed (B' i))
    (P : Finset ι → Finset ι → Prop)
    (h : ∀ ε > 0, ∃ S T, P S T ∧ ∃ y, (∀ i ∈ S, y ∈ thickening ε (B i)) ∧
      ∀ i ∈ T, y ∈ thickening ε (B' i)) :
    ∃ S T, P S T ∧ ∃ y, (∀ i ∈ S, y ∈ B i) ∧ ∀ i ∈ T, y ∈ B' i := by
  by_contra H
  push Not at H
  -- For each pattern, some thickening already fails.
  have key : ∀ p : Finset ι × Finset ι, ∃ ε > 0, ¬ (P p.1 p.2 ∧ ∃ y,
      (∀ i ∈ p.1, y ∈ thickening ε (B i)) ∧ ∀ i ∈ p.2, y ∈ thickening ε (B' i)) := by
    rintro ⟨S, T⟩
    by_cases hP : P S T
    swap
    · exact ⟨1, one_pos, fun h' => hP h'.1⟩
    by_cases hne : (∀ i ∈ S, (B i).Nonempty) ∧ ∀ i ∈ T, (B' i).Nonempty
    swap
    · refine ⟨1, one_pos, fun ⟨_, y, hy₁, hy₂⟩ => hne ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
      · exact Set.nonempty_iff_ne_empty.2 fun he => by simpa [he] using hy₁ i hi
      · exact Set.nonempty_iff_ne_empty.2 fun he => by simpa [he] using hy₂ i hi
    rcases isEmpty_or_nonempty Y with hY | hY
    · exact ⟨1, one_pos, fun ⟨_, y, _⟩ => hY.false y⟩
    set D : Y → ℝ := fun y => (∑ i ∈ S, infDist y (B i)) + ∑ i ∈ T, infDist y (B' i) with hDdef
    have hD : Continuous D :=
      (continuous_finsetSum _ fun _ _ => continuous_infDist_pt _).add
        (continuous_finsetSum _ fun _ _ => continuous_infDist_pt _)
    have hDpos : ∀ y, 0 < D y := by
      intro y
      have h₁ : 0 ≤ ∑ i ∈ S, infDist y (B i) := Finset.sum_nonneg fun _ _ => infDist_nonneg
      have h₂ : 0 ≤ ∑ i ∈ T, infDist y (B' i) := Finset.sum_nonneg fun _ _ => infDist_nonneg
      by_contra hle
      have e₁ : ∑ i ∈ S, infDist y (B i) = 0 := by simp only [D] at hle; linarith
      have e₂ : ∑ i ∈ T, infDist y (B' i) = 0 := by simp only [D] at hle; linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => infDist_nonneg] at e₁ e₂
      obtain ⟨i, hi, hyi⟩ := H S T hP y fun i hi => ((hB i).mem_iff_infDist_zero (hne.1 i hi)).2
        (e₁ i hi)
      exact hyi (((hB' i).mem_iff_infDist_zero (hne.2 i hi)).2 (e₂ i hi))
    obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hD.continuousOn
    set c := D y₀
    have hc : 0 < c := hDpos y₀
    have hn : (0 : ℝ) < S.card + T.card + 1 := by positivity
    refine ⟨c / (S.card + T.card + 1), div_pos hc hn, fun ⟨_, y, hy₁, hy₂⟩ => ?_⟩
    have b₁ : ∑ i ∈ S, infDist y (B i) ≤ S.card • (c / (S.card + T.card + 1)) :=
      Finset.sum_le_card_nsmul _ _ _ fun i hi =>
        ((mem_thickening_iff_infDist_lt (hne.1 i hi)).1 (hy₁ i hi)).le
    have b₂ : ∑ i ∈ T, infDist y (B' i) ≤ T.card • (c / (S.card + T.card + 1)) :=
      Finset.sum_le_card_nsmul _ _ _ fun i hi =>
        ((mem_thickening_iff_infDist_lt (hne.2 i hi)).1 (hy₂ i hi)).le
    have hmin : c ≤ D y := hy₀ (Set.mem_univ y)
    simp only [nsmul_eq_mul] at b₁ b₂
    have : D y ≤ (S.card + T.card) * (c / (S.card + T.card + 1)) := by
      simp only [D]; nlinarith
    have hlt : (S.card + T.card : ℝ) * (c / (S.card + T.card + 1)) < c := by
      rw [mul_div_assoc', div_lt_iff₀ hn]; nlinarith
    linarith
  choose ε hε hfail using key
  have hε₀ : 0 < Finset.univ.inf' Finset.univ_nonempty ε :=
    (Finset.lt_inf'_iff _).2 fun p _ => hε p
  obtain ⟨S, T, hP, y, hy₁, hy₂⟩ := h _ hε₀
  have hle := Finset.inf'_le ε (Finset.mem_univ (S, T))
  exact hfail (S, T) ⟨hP, y, fun i hi => thickening_mono hle _ (hy₁ i hi),
    fun i hi => thickening_mono hle _ (hy₂ i hi)⟩

/-! ### 5. The covering theorem on spheres -/

/-- **Fan-type covering theorem.** Let `A₀, …, A_M ⊆ Sⁿ` be closed with `Aᵢ ∩ −Aᵢ = ∅`, whose
copies `±Aᵢ` cover `Sⁿ`, and let `f : ℝ^{M+1} → ℝⁿ` be continuous and odd away from `0`. If every
zero `z ≠ 0` of `f` has a sign pattern `(posSupp z, negSupp z)` satisfying `P`, then some pattern
`(S, T)` satisfying `P` has `⋂_{i ∈ S} Aᵢ ∩ ⋂_{i ∈ T} (−Aᵢ) ≠ ∅`. This is the argument of
Theorem 2.5 of arXiv:2509.07247, with the covering map `coverMap` in place of a partition of
unity and a limit `ε → 0`. -/
theorem exists_pattern_of_odd {n M : ℕ} (A : Fin (M + 1) → Set (Sphere n))
    (hA : ∀ i, IsClosed (A i)) (hdisj : ∀ i, ∀ x ∈ A i, -x ∉ A i)
    (hcov : ∀ x, ∃ i, x ∈ A i ∨ -x ∈ A i) (f : (Fin (M + 1) → ℝ) → Fin n → ℝ)
    (hf : ContinuousOn f {z | z ≠ 0}) (hodd : ∀ z, z ≠ 0 → f (-z) = -f z)
    (P : Finset (Fin (M + 1)) → Finset (Fin (M + 1)) → Prop)
    (hP : ∀ z, z ≠ 0 → f z = 0 → P (posSupp z) (negSupp z)) :
    ∃ S T, P S T ∧ ∃ y : Sphere n, (∀ i ∈ S, y ∈ A i) ∧ ∀ i ∈ T, -y ∈ A i := by
  set A' : Fin (M + 1) → Set (Sphere n) := fun i => {y | -y ∈ A i} with hA'def
  have hA' : ∀ i, IsClosed (A' i) := fun i => (hA i).preimage continuous_neg
  have hneg : Isometry (fun y : Sphere n => -y) := Isometry.of_dist_eq fun x y => by
    simp [Subtype.dist_eq, dist_neg_neg]
  have himg : ∀ i, (fun y : Sphere n => -y) '' A i = A' i := fun i => by
    ext y; simp only [Set.mem_image, A', Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (neg_neg x).symm ▸ hx, fun hy => ⟨-y, hy, neg_neg y⟩⟩
  have hd₁ : ∀ (y : Sphere n) i, infDist (-y) (A i) = infDist y (A' i) := fun y i => by
    rw [← himg, ← infDist_image hneg, neg_neg]
  have hd₂ : ∀ (y : Sphere n) i, infDist (-y) (A' i) = infDist y (A i) := fun y i => by
    rw [← hd₁, neg_neg]
  have hne : ∀ i, (A i).Nonempty ↔ (A' i).Nonempty := fun i => by
    rw [← himg, Set.image_nonempty]
  obtain ⟨ε₀, hε₀, hthick⟩ := exists_thickenings_disjoint hA hA'
    fun i => Set.disjoint_left.2 fun y hy hy' => hdisj i y hy hy'
  refine exists_of_forall_thickening hA hA' P fun ε hε => ?_
  set δ := min ε ε₀
  have hδ : 0 < δ := lt_min hε hε₀
  set φ := coverMap δ A A'
  have hφ0 : ∀ y, φ y ≠ 0 := coverMap_ne_zero hδ hne (hthick δ (min_le_right _ _)) fun y => by
    obtain ⟨i, hi⟩ := hcov y; exact ⟨i, hi⟩
  have hφodd : ∀ y, φ (-y) = -φ y := coverMap_apply_of_infDist hd₁ hd₂
  let F : C(Sphere n, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y => (EuclideanSpace.equiv (Fin n) ℝ).symm (f (φ y)),
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
        (hf.comp_continuous (continuous_coverMap _ _ _) hφ0)⟩
  obtain ⟨y, hy⟩ := oddSphere_zero F fun y => by
    change (EuclideanSpace.equiv (Fin n) ℝ).symm (f (φ (-y))) =
      -(EuclideanSpace.equiv (Fin n) ℝ).symm (f (φ y))
    rw [hφodd, hodd _ (hφ0 y), map_neg]
  have hfy : f (φ y) = 0 := (EuclideanSpace.equiv (Fin n) ℝ).symm.map_eq_zero_iff.1 hy
  refine ⟨_, _, hP _ (hφ0 y) hfy, y, fun i hi => ?_, fun i hi => ?_⟩
  · exact thickening_mono (min_le_left _ _) _
      (mem_thickening_of_coverMap_pos hne (mem_posSupp.1 hi))
  · exact thickening_mono (min_le_left _ _) _
      (mem_thickening_of_coverMap_neg hne (mem_negSupp.1 hi))

end TopComb
