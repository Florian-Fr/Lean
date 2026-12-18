module

public import TopComb.MassPartition.Scheme
public import TopComb.Cohomology.OpenCodimOne
public import TopComb.Index.SphereDegree

@[expose] public section

/-!
# Homology of `Z_{d,k}` in codimension one

The free configuration space `Z_{d,k} = freeConfig d k ⊆ Y_{d,k} = (S^d)^k` is the complement of
`Y_{d,k}^{>1}`, the configurations with two equal or opposite points. For `d ≥ 2` and `k ≥ 3`,
`H_{dk−1}(Z_{d,k}; F) = 0` for every abelian group `F`
(`subsingleton_homology_freeOpens`), and also over every ring (`subsingleton_homology_freeOpens_ring`).

This is the duality statement `H_{dk−1}(Z_{d,k}) ≅ H¹_c(Z_{d,k}) = 0` of
`TopComb.CodimOne.subsingleton_singularHomology_of_isOpen`: `(S^d)^k` is simply connected and
oriented, and every compact subset of `Z_{d,k}` lies in the complement of an `ε`-thickening of
`Y^{>1}`, which is path-connected:

* `isPathConnected_compl_freeConfig`: `Y^{>1}` is path-connected for `d ≥ 1`, `k ≥ 3` (each set
  `x_s = ± x_r` is the image of `Y_{d,k}`, the sets `x_s = x_r` share the diagonal, and a point
  with `x_s = −x_r` and `x_t = x_r` joins `x_s = −x_r` to `x_t = x_r`);
* `isPathConnected_thickening`: so is its `ε`-thickening for `ε ≤ 1`, joining each point to a
  nearest point of `Y^{>1}` by normalized straight segments (`segPath`), which do not increase
  distances (`norm_segPath_sub_le`).

Used for Theorem 6.1 of arXiv:1502.02975 in the case `dk = (2^k − 1) j + 1`.
-/

noncomputable section

open Metric Set Topology

namespace TopComb.MassPartition

variable {d k : ℕ}

/-! ## Normalized segments on the sphere -/

theorem inner_self_sphere (a : Examples.Sphere d) :
    inner ℝ (a : EuclideanSpace ℝ (Fin (d + 1))) a = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a]
  norm_num

theorem inner_sphere_le_one (a b : Examples.Sphere d) :
    inner ℝ (a : EuclideanSpace ℝ (Fin (d + 1))) b ≤ 1 := by
  have := real_inner_le_norm (a : EuclideanSpace ℝ (Fin (d + 1))) b
  rwa [norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b, one_mul] at this

theorem norm_sub_sq_sphere (a b : Examples.Sphere d) :
    ‖(a : EuclideanSpace ℝ (Fin (d + 1))) - b‖ ^ 2 =
      2 - 2 * inner ℝ (a : EuclideanSpace ℝ (Fin (d + 1))) b := by
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b]
  ring

/-- The segment `(1 − t) a + t b`. -/
def segVec (a b : Examples.Sphere d) (t : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  (1 - t) • (a : EuclideanSpace ℝ (Fin (d + 1))) + t • (b : EuclideanSpace ℝ (Fin (d + 1)))

theorem inner_segVec (a b : Examples.Sphere d) (t : ℝ) :
    inner ℝ (segVec a b t) (b : EuclideanSpace ℝ (Fin (d + 1))) =
      (1 - t) * inner ℝ (a : EuclideanSpace ℝ (Fin (d + 1))) b + t := by
  rw [segVec, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_sphere,
    mul_one]

theorem norm_segVec_le (a b : Examples.Sphere d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖segVec a b t‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
  linarith

theorem inner_segVec_ge {a b : Examples.Sphere d} {t : ℝ} (ht0 : 0 ≤ t) :
    inner ℝ (a : EuclideanSpace ℝ (Fin (d + 1))) b ≤ inner ℝ (segVec a b t) b := by
  rw [inner_segVec]
  nlinarith [inner_sphere_le_one a b]

theorem segVec_ne_zero {a b : Examples.Sphere d}
    (hab : 0 < inner ℝ (a : EuclideanSpace ℝ (Fin (d + 1))) b) {t : ℝ} (ht0 : 0 ≤ t) :
    segVec a b t ≠ 0 := by
  intro h
  have := inner_segVec_ge (a := a) (b := b) ht0
  rw [h, inner_zero_left] at this
  linarith

/-- The normalized segment from `a` to `b`, for `⟨a, b⟩ > 0`. -/
def segPath (a b : Examples.Sphere d) (hab : 0 < inner ℝ (a : EuclideanSpace ℝ (Fin (d + 1))) b) :
    Path a b where
  toFun t := ⟨‖segVec a b t‖⁻¹ • segVec a b t, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (segVec_ne_zero hab t.2.1))]⟩
  continuous_toFun := by
    have hc : Continuous fun t : unitInterval => segVec a b t := by
      unfold segVec
      fun_prop
    exact ((hc.norm.inv₀ fun t => norm_ne_zero_iff.2 (segVec_ne_zero hab t.2.1)).smul
      hc).subtype_mk _
  source' := by
    apply Subtype.ext
    simp [segVec, norm_eq_of_mem_sphere a]
  target' := by
    apply Subtype.ext
    simp [segVec, norm_eq_of_mem_sphere b]

/-- **Normalized segments do not increase the distance to the endpoint.** -/
theorem norm_segPath_sub_le {a b : Examples.Sphere d}
    (hab : 0 < inner ℝ (a : EuclideanSpace ℝ (Fin (d + 1))) b) (t : unitInterval) :
    ‖((segPath a b hab t : Examples.Sphere d) : EuclideanSpace ℝ (Fin (d + 1))) - b‖ ≤
      ‖(a : EuclideanSpace ℝ (Fin (d + 1))) - b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_sphere, norm_sub_sq_sphere]
  have hv := segVec_ne_zero hab t.2.1
  have hn0 : 0 < ‖segVec a b t‖ := norm_pos_iff.2 hv
  have hn1 := norm_segVec_le a b t.2.1 t.2.2
  have hge := inner_segVec_ge (a := a) (b := b) t.2.1
  have hpos : 0 < inner ℝ (segVec a b t) (b : EuclideanSpace ℝ (Fin (d + 1))) := hab.trans_le hge
  change 2 - 2 * inner ℝ (‖segVec a b t‖⁻¹ • segVec a b t) (b : EuclideanSpace ℝ _) ≤ _
  rw [real_inner_smul_left]
  have : inner ℝ (segVec a b t) (b : EuclideanSpace ℝ (Fin (d + 1))) ≤
      ‖segVec a b t‖⁻¹ * inner ℝ (segVec a b t) (b : EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [le_mul_iff_one_le_left hpos]
    exact one_le_inv₀ hn0 |>.2 hn1
  linarith

/-! ## `Y^{>1}` and its thickenings are path-connected -/

theorem mem_compl_freeConfig {y : Fin k → Examples.Sphere d} :
    y ∈ (freeConfig d k)ᶜ ↔ ∃ r s, r ≠ s ∧ (y r = y s ∨ y r = -y s) := by
  simp only [freeConfig, mem_compl_iff, mem_ofPred_eq, not_forall, not_and_or, not_not]
  constructor
  · rintro ⟨r, s, hrs, h⟩
    exact ⟨r, s, hrs, h⟩
  · rintro ⟨r, s, hrs, h⟩
    exact ⟨r, s, hrs, h⟩

/-- The configuration with all points at a fixed point of `S^d`. -/
def basePt (d k : ℕ) : Fin k → Examples.Sphere d :=
  fun _ => ⟨EuclideanSpace.single 0 1, by simp⟩

theorem isPathConnected_compl_freeConfig (hd : 1 ≤ d) (hk : 3 ≤ k) :
    IsPathConnected (freeConfig d k)ᶜ := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]
    omega
  have : PathConnectedSpace (Examples.Sphere d) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hrank 0 zero_le_one)
  -- the sets `x_s = x_r` and `x_s = -x_r`, as ranges
  let pl (r s : Fin k) (z : Fin k → Examples.Sphere d) := Function.update z s (z r)
  let mi (r s : Fin k) (z : Fin k → Examples.Sphere d) := Function.update z s (-z r)
  have hpl : ∀ r s, r ≠ s → range (pl r s) ⊆ (freeConfig d k)ᶜ := by
    rintro r s hrs _ ⟨z, rfl⟩
    refine mem_compl_freeConfig.2 ⟨r, s, hrs, Or.inl ?_⟩
    simp [pl, Function.update_of_ne hrs]
  have hmi : ∀ r s, r ≠ s → range (mi r s) ⊆ (freeConfig d k)ᶜ := by
    rintro r s hrs _ ⟨z, rfl⟩
    refine mem_compl_freeConfig.2 ⟨r, s, hrs, Or.inr ?_⟩
    simp [mi, Function.update_of_ne hrs]
  have hcpl : ∀ r s, IsPathConnected (range (pl r s)) := fun r s =>
    isPathConnected_range (continuous_id.update s (continuous_apply r))
  have hcmi : ∀ r s, IsPathConnected (range (mi r s)) := fun r s =>
    isPathConnected_range (continuous_id.update s (continuous_apply r).neg)
  have hb : ∀ r s, basePt d k ∈ range (pl r s) := fun r s =>
    ⟨basePt d k, by simp [pl, basePt]⟩
  -- every point of `Y^{>1}` is joined to the base point
  refine ⟨basePt d k, (hpl ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])) (hb _ _),
    fun {y} hy => ?_⟩
  obtain ⟨r, s, hrs, h | h⟩ := mem_compl_freeConfig.1 hy
  · have hy' : y ∈ range (pl r s) := ⟨y, by simp [pl, h]⟩
    exact ((hcpl r s).joinedIn _ (hb r s) _ hy').mono (hpl r s hrs)
  · have hy' : y ∈ range (mi r s) := ⟨y, by simp [mi, h]⟩
    obtain ⟨t, htr, hts⟩ : ∃ t : Fin k, t ≠ r ∧ t ≠ s := by
      have hc : 1 ≤ ((Finset.univ.erase r).erase s).card := by
        have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase r) (a := s)
        have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin k))) (a := r)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        omega
      obtain ⟨t, ht⟩ := Finset.card_pos.1 hc
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
      exact ⟨t, ht.2, ht.1⟩
    let q := mi r s (basePt d k)
    have hq : q ∈ range (mi r s) := ⟨_, rfl⟩
    have hq' : q ∈ range (pl r t) := ⟨q, by
      funext u
      by_cases hu : u = t
      · subst hu
        simp [pl, q, mi, Function.update_of_ne hts, Function.update_of_ne hrs, basePt]
      · simp [pl, Function.update_of_ne hu]⟩
    exact (((hcpl r t).joinedIn _ (hb r t) _ hq').mono (hpl r t (Ne.symm htr))).trans
      (((hcmi r s).joinedIn _ hq _ hy').mono (hmi r s hrs))

theorem dist_sphere (a b : Examples.Sphere d) :
    dist a b = ‖(a : EuclideanSpace ℝ (Fin (d + 1))) - b‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

theorem inner_pos_of_dist_lt {a b : Examples.Sphere d} (h : dist a b < 1) :
    0 < inner ℝ (a : EuclideanSpace ℝ (Fin (d + 1))) b := by
  rw [dist_sphere] at h
  have h2 : ‖(a : EuclideanSpace ℝ (Fin (d + 1))) - b‖ ^ 2 < 1 := by
    have := norm_nonneg ((a : EuclideanSpace ℝ (Fin (d + 1))) - b)
    nlinarith
  rw [norm_sub_sq_sphere] at h2
  linarith

theorem isPathConnected_thickening (hd : 1 ≤ d) (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : IsPathConnected (thickening ε (freeConfig d k)ᶜ) := by
  obtain ⟨b, hb, hL⟩ := isPathConnected_compl_freeConfig hd hk
  refine ⟨b, self_subset_thickening hε _ hb, fun {y} hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.1 hy
  have hpos : ∀ s, 0 < inner ℝ ((y s : Examples.Sphere d) : EuclideanSpace ℝ (Fin (d + 1))) (x s) :=
    fun s => inner_pos_of_dist_lt ((dist_le_pi_dist y x s).trans_lt (hxy.trans_le hε1))
  let γ : Path y x := Path.pi fun s => segPath (y s) (x s) (hpos s)
  have hγ : ∀ t, γ t ∈ thickening ε (freeConfig d k)ᶜ := fun t => by
    refine mem_thickening_iff.2 ⟨x, hx, lt_of_le_of_lt ?_ hxy⟩
    refine (dist_pi_le_iff dist_nonneg).2 fun s => ?_
    rw [dist_sphere]
    refine (norm_segPath_sub_le (hpos s) t).trans ?_
    rw [← dist_sphere]
    exact dist_le_pi_dist y x s
  exact ((hL hx).mono (self_subset_thickening hε _)).trans
    (JoinedIn.symm (⟨γ, hγ⟩ : JoinedIn (thickening ε (freeConfig d k)ᶜ) y x))

/-- **Every compact subset of `Z_{d,k}`** lies in a compact `K' ⊆ Z_{d,k}` with path-connected
complement. -/
theorem exists_compact_superset (hd : 1 ≤ d) (hk : 3 ≤ k) (K : Set (Fin k → Examples.Sphere d))
    (hK : IsCompact K) (hKU : K ⊆ freeConfig d k) :
    ∃ K', IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ freeConfig d k ∧ IsPathConnected K'ᶜ := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open isOpen_freeConfig hKU
  have hε : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨(thickening (min δ 1) (freeConfig d k)ᶜ)ᶜ, isOpen_thickening.isClosed_compl.isCompact,
    fun y hy hy' => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.1 hy'
    have : x ∈ thickening δ K :=
      mem_thickening_iff.2 ⟨y, hy, by rw [dist_comm]; exact hxy.trans_le (min_le_left _ _)⟩
    exact hx (hsub this)
  · by_contra h
    exact hy (self_subset_thickening hε _ h)
  · rw [compl_compl]
    exact isPathConnected_thickening hd hk hε (min_le_right _ _)

/-! ## `H_{dk−1}(Z_{d,k}) = 0` -/

/-- `Z_{d,k}` as an open subset of `(S^d)^k`. -/
def freeOpens (d k : ℕ) : TopologicalSpace.Opens (Fin k → Examples.Sphere d) :=
  ⟨freeConfig d k, isOpen_freeConfig⟩

/-- **`H_{dk−1}(Z_{d,k}; F) = 0`** for `d ≥ 2`, `k ≥ 3` and every abelian group `F`. -/
theorem subsingleton_homology_freeOpens (hd : 2 ≤ d) (hk : 3 ≤ k) (F : ModuleCat.{0} ℤ) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (d * k - 1)).obj
      F).obj (TopCat.of (freeOpens d k))) := by
  have := SphereDegree.simplyConnectedSpace_examplesSphere hd
  have : SimplyConnectedSpace (Fin k → Examples.Sphere d) := SphereDegree.simplyConnectedSpace_pi
  obtain ⟨o⟩ := SphereDegree.nonempty_orientation_spherePow k hd
  have hdk : 1 ≤ d * k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  exact CodimOne.subsingleton_singularHomology_of_isOpen o (SphereDegree.finrank_spherePowModel k d)
    F (freeOpens d k) (exists_compact_superset (by omega) hk) (by rw [Nat.mul_comm k d]; omega)

/-- **`H_{dk−1}(Z_{d,k}; R) = 0`** over every ring `R`, for `d ≥ 2`, `k ≥ 3`. -/
theorem subsingleton_homology_freeOpens_ring (hd : 2 ≤ d) (hk : 3 ≤ k) (R : Type) [Ring R] :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (d * k - 1)).obj
      (ModuleCat.of R R)).obj (TopCat.of (freeOpens d k))) :=
  CodimOne.subsingleton_singularHomology_of_restrictScalars R _ _
    (subsingleton_homology_freeOpens hd hk _)

end TopComb.MassPartition
