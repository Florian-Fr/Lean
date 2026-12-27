module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.SegmentDivision.Basic

/-!
# The boundary of the simplex and the sphere of the vectors of sum zero

Let `W_n` be the space of the vectors of `ℝ^n` with sum of the coordinates zero, with the
Euclidean inner product. The symmetric group acts on `W_n` by permutations of the coordinates.

* `CenteredSpace n`: the space `W_n`, `CenteredSpace.finrank_eq`: its dimension is `n - 1`;
* `CenteredSpace.perm`: the action of a permutation as a linear isometry;
* `CenteredSpace.supported G`: the vectors of `W_n` that are zero outside the set `G` of
  coordinates; its dimension is `#G - 1` (`CenteredSpace.finrank_supported`);
* `CenteredSpace.faceCenter F`: a positive multiple of the center of the face `F` minus the center
  of the simplex, `CenteredSpace.facePoint F`: this vector normalized;
* `boundaryToSphere`, `sphereToBoundary`: the radial projection between the boundary of the simplex
  and the unit sphere of `W_n`, and its inverse. Both commute with permutations.

These are the identifications in Sections 4 and 5 of S. Avvakumov, R. Karasev, *Envy-free division
using mapping degree*, arXiv:1907.11183.
-/

@[expose] public section

noncomputable section

open Finset Metric

namespace TopComb.SegmentDivision

/-- The vectors of `ℝ^n` with sum of the coordinates zero. -/
def centeredSubmodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∑ i, x i = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp [Finset.sum_add_distrib, hx, hy]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp [← Finset.mul_sum, hx]

/-- The space `W_n` of the vectors with sum zero, with the Euclidean inner product. -/
abbrev CenteredSpace (n : ℕ) := ↥(centeredSubmodule n)

namespace CenteredSpace

variable {n : ℕ}

theorem sum_eq_zero (x : CenteredSpace n) : ∑ i, x.1 i = 0 := x.2

theorem ext_coord {x y : CenteredSpace n} (h : ∀ i, x.1 i = y.1 i) : x = y :=
  Subtype.ext (PiLp.ext h)

theorem inner_eq (x y : CenteredSpace n) : @inner ℝ _ _ x y = ∑ i, x.1 i * y.1 i := by
  rw [Submodule.coe_inner]
  simp [PiLp.inner_apply, mul_comm]

theorem norm_sq_eq (x : CenteredSpace n) : ‖x‖ ^ 2 = ∑ i, x.1 i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  simp [sq]

theorem abs_coord_le (x : CenteredSpace n) (i : Fin n) : |x.1 i| ≤ ‖x‖ :=
  PiLp.norm_apply_le x.1 i

theorem continuous_coord (i : Fin n) : Continuous fun x : CenteredSpace n => x.1 i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

/-! ### The action of the symmetric group -/

/-- The permutation of the coordinates as a linear map, `(π x) i = x (π⁻¹ i)`. -/
def permLin (π : Equiv.Perm (Fin n)) : CenteredSpace n →ₗ[ℝ] CenteredSpace n where
  toFun x := ⟨WithLp.toLp 2 fun i => x.1 (π.symm i), by
    change ∑ i, x.1 (π.symm i) = 0
    rw [Equiv.sum_comp π.symm fun i => x.1 i, x.sum_eq_zero]⟩
  map_add' x y := ext_coord fun i => by simp
  map_smul' c x := ext_coord fun i => by simp

/-- The permutation of the coordinates as a linear isometry, `(π x) i = x (π⁻¹ i)`. -/
def perm (π : Equiv.Perm (Fin n)) : CenteredSpace n ≃ₗᵢ[ℝ] CenteredSpace n where
  toLinearEquiv := LinearEquiv.ofLinearMap (permLin π) (permLin π.symm)
    (LinearMap.ext fun x => ext_coord fun i => by simp [permLin])
    (LinearMap.ext fun x => ext_coord fun i => by simp [permLin])
  norm_map' x := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eq, norm_sq_eq]
    exact Equiv.sum_comp π.symm fun i => x.1 i ^ 2

@[simp] theorem perm_apply (π : Equiv.Perm (Fin n)) (x : CenteredSpace n) (i : Fin n) :
    (perm π x).1 i = x.1 (π.symm i) := rfl

/-! ### Subspaces of coordinates -/

/-- The vectors of `W_n` that are zero outside `G`. -/
def supported (G : Finset (Fin n)) : Submodule ℝ (CenteredSpace n) where
  carrier := {x | ∀ i, i ∉ G → x.1 i = 0}
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' i _ := by simp
  smul_mem' c x hx i hi := by simp [hx i hi]

theorem mem_supported {G : Finset (Fin n)} {x : CenteredSpace n} :
    x ∈ supported G ↔ ∀ i, i ∉ G → x.1 i = 0 := Iff.rfl

theorem sum_of_mem_supported {G : Finset (Fin n)} {x : CenteredSpace n} (hx : x ∈ supported G) :
    ∑ i ∈ G, x.1 i = 0 := by
  rw [← x.sum_eq_zero]
  exact Finset.sum_subset (subset_univ G) fun i _ hi => hx i hi

theorem supported_map (G : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    supported (G.map π.toEmbedding) =
      (supported G).map ((perm π).toLinearEquiv : CenteredSpace n →ₗ[ℝ] CenteredSpace n) := by
  ext x
  rw [Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨perm π.symm x, fun i hi => ?_, ext_coord fun i => ?_⟩
    · exact hx (π i) (by simpa using hi)
    · simp [perm, permLin]
  · rintro ⟨y, hy, rfl⟩ i hi
    exact hy (π.symm i) fun h => hi (by simpa using h)

/-- The vectors of `W_n` that are zero outside `G` are the functions on `G` with sum zero. -/
def supportedEquiv (G : Finset (Fin n)) :
    supported G ≃ₗ[ℝ] LinearMap.ker (∑ i : G, LinearMap.proj (R := ℝ) (φ := fun _ : G => ℝ) i) where
  toFun x := ⟨fun i => x.1.1 i, by
    rw [LinearMap.mem_ker, LinearMap.sum_apply]
    simpa using (Finset.sum_coe_sort G fun i => x.1.1 i).trans (sum_of_mem_supported x.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨⟨WithLp.toLp 2 fun i => if h : i ∈ G then u.1 ⟨i, h⟩ else 0, by
    have hu := u.2
    rw [LinearMap.mem_ker, LinearMap.sum_apply] at hu
    change ∑ i, (if h : i ∈ G then u.1 ⟨i, h⟩ else 0) = 0
    rw [← Finset.sum_subset (subset_univ G) fun i _ hi => dite_eq_right hi, ← Finset.sum_coe_sort G]
    simpa using hu⟩, fun i hi => dite_eq_right hi⟩
  left_inv x := Subtype.ext (ext_coord fun i => by
    by_cases h : i ∈ G
    · simp [h]
    · simp [h, x.2 i h])
  right_inv u := Subtype.ext (funext fun i => by simp)

/-- The dimension of the space of the vectors of `W_n` that are zero outside `G`. -/
theorem finrank_supported {G : Finset (Fin n)} (hG : G.Nonempty) :
    Module.finrank ℝ (supported G) + 1 = #G := by
  classical
  obtain ⟨i₀, hi₀⟩ := hG
  rw [(supportedEquiv G).finrank_eq]
  set s : (G → ℝ) →ₗ[ℝ] ℝ := ∑ i : G, LinearMap.proj i with hs
  have hsurj : Function.Surjective s := by
    intro c
    refine ⟨Pi.single ⟨i₀, hi₀⟩ c, ?_⟩
    rw [hs, LinearMap.sum_apply]
    simp
  have h := s.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  omega

/-- The dimension of `W_n` is `n - 1`. -/
theorem finrank_eq (hn : 1 ≤ n) : Module.finrank ℝ (CenteredSpace n) + 1 = n := by
  have h := finrank_supported (n := n) (G := univ) ⟨⟨0, hn⟩, mem_univ _⟩
  have ht : supported (univ : Finset (Fin n)) = ⊤ := by
    ext x; simp [mem_supported]
  rwa [ht, finrank_top, card_univ, Fintype.card_fin] at h

theorem nontrivial (hn : 2 ≤ n) : Nontrivial (CenteredSpace n) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by have := finrank_eq (n := n) (by omega); omega)

/-! ### The centers of the faces -/

/-- The vector with coordinates `n - #F` in `F` and `-#F` outside `F`. It is a positive multiple of
the center of the face `F` of the simplex minus the center of the simplex. -/
def faceCenter (F : Finset (Fin n)) : CenteredSpace n :=
  ⟨WithLp.toLp 2 fun i => (if i ∈ F then (n : ℝ) else 0) - #F, by
    change ∑ i, ((if i ∈ F then (n : ℝ) else 0) - #F) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, univ_inter]
    simp [mul_comm]⟩

theorem faceCenter_apply (F : Finset (Fin n)) (i : Fin n) :
    (faceCenter F).1 i = (if i ∈ F then (n : ℝ) else 0) - #F := rfl

theorem faceCenter_ne_zero {F : Finset (Fin n)} (h₁ : F.Nonempty) (h₂ : #F < n) :
    faceCenter F ≠ 0 := by
  obtain ⟨i, hi⟩ := h₁
  intro h
  have := congrArg (fun x : CenteredSpace n => x.1 i) h
  simp only [faceCenter_apply, hi, ite_true] at this
  have h₃ : (#F : ℝ) < n := by exact_mod_cast h₂
  have h₄ : (n : ℝ) - #F = 0 := this
  linarith

/-- The normalized vector from the center of the simplex to the center of the face `F`. -/
def facePoint (F : Finset (Fin n)) : CenteredSpace n := ‖faceCenter F‖⁻¹ • faceCenter F

theorem facePoint_apply (F : Finset (Fin n)) (i : Fin n) :
    (facePoint F).1 i = ‖faceCenter F‖⁻¹ * ((if i ∈ F then (n : ℝ) else 0) - #F) := rfl

theorem norm_facePoint {F : Finset (Fin n)} (h₁ : F.Nonempty) (h₂ : #F < n) :
    ‖facePoint F‖ = 1 := norm_smul_inv_norm (faceCenter_ne_zero h₁ h₂)

theorem faceCenter_map (F : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    faceCenter (F.map π.toEmbedding) = perm π (faceCenter F) :=
  ext_coord fun i => by
    rw [perm_apply, faceCenter_apply, faceCenter_apply, card_map]
    congr 2
    simp

theorem facePoint_map (F : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    facePoint (F.map π.toEmbedding) = perm π (facePoint F) := by
  rw [facePoint, facePoint, faceCenter_map, LinearIsometryEquiv.norm_map, map_smul]

/-- The vectors of `W_n` with support in a subset of `F` are orthogonal to the center of `F`. -/
theorem inner_facePoint_of_mem_supported {F G : Finset (Fin n)} (hG : G ⊆ F) {u : CenteredSpace n}
    (hu : u ∈ supported G) : @inner ℝ _ _ u (facePoint F) = 0 := by
  refine (real_inner_smul_right u (faceCenter F) _).trans ?_
  rw [inner_eq]
  have h (i : Fin n) : u.1 i * (faceCenter F).1 i = u.1 i * ((n : ℝ) - #F) := by
    rw [faceCenter_apply]
    by_cases hi : i ∈ F
    · simp [hi]
    · simp [hu i fun h => hi (hG h)]
  simp_rw [h, ← Finset.sum_mul, u.sum_eq_zero]
  simp

/-- The difference of a coordinate of `facePoint F` in `F` and one outside `F`. -/
theorem facePoint_sub_pos {F : Finset (Fin n)} (h₁ : F.Nonempty) (h₂ : #F < n) :
    0 < ‖faceCenter F‖⁻¹ * n := by
  have : 0 < ‖faceCenter F‖ := norm_pos_iff.2 (faceCenter_ne_zero h₁ h₂)
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt h₂
  positivity

/-- The center of the face determines the face. -/
theorem facePoint_inj {F G : Finset (Fin n)} (hF : F.Nonempty) (hF' : #F < n) (hG : G.Nonempty)
    (hG' : #G < n) (h : facePoint F = facePoint G) : F = G := by
  have key {F : Finset (Fin n)} (h₁ : F.Nonempty) (h₂ : #F < n) (i : Fin n) :
      0 < (facePoint F).1 i ↔ i ∈ F := by
    have h₃ : 0 < ‖faceCenter F‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (faceCenter_ne_zero h₁ h₂))
    have h₄ : (#F : ℝ) < n := by exact_mod_cast h₂
    have h₅ : (0 : ℝ) < #F := by exact_mod_cast h₁.card_pos
    rw [facePoint_apply, mul_pos_iff_of_pos_left h₃]
    split_ifs with hi
    · simp [hi, h₄]
    · simp [hi]
  ext i
  rw [← key hF hF', ← key hG hG', h]

end CenteredSpace

/-! ## The boundary of the simplex and the sphere -/

section Boundary

open CenteredSpace FairDivision

variable {n : ℕ}

theorem permute_mem_simplex (π : Equiv.Perm (Fin n)) {x : Fin n → ℝ}
    (hx : x ∈ simplex (Fin n)) : x ∘ π.symm ∈ simplex (Fin n) :=
  ⟨fun _ => hx.1 _, (Equiv.sum_comp π.symm x).trans hx.2⟩

theorem permute_mem_simplexBoundary (π : Equiv.Perm (Fin n)) {x : Fin n → ℝ}
    (hx : x ∈ simplexBoundary n) : x ∘ π.symm ∈ simplexBoundary n := by
  obtain ⟨hx, i, hi⟩ := hx
  exact ⟨permute_mem_simplex π hx, π i, by simpa using hi⟩

theorem barycenter_notMem_simplexBoundary : barycenter (Fin n) ∉ simplexBoundary n := by
  rintro ⟨-, i, hi⟩
  have : NeZero n := ⟨fun h => by subst h; exact i.elim0⟩
  simp [barycenter, NeZero.ne n] at hi

/-- The vector from the center of the simplex to the point `x`; it is defined for all `x`, as the
projection to `W_n`. -/
def centered (x : Fin n → ℝ) : CenteredSpace n :=
  ⟨WithLp.toLp 2 fun i => x i - (∑ j, x j) / n, by
    change ∑ i, (x i - (∑ j, x j) / n) = 0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n : ℝ) ≠ 0 := by positivity
      simp [Finset.sum_sub_distrib, mul_div_cancel₀ _ this]⟩

theorem centered_apply {x : Fin n → ℝ} (hx : x ∈ simplex (Fin n)) (i : Fin n) :
    (centered x).1 i = x i - (n : ℝ)⁻¹ := by
  change x i - (∑ j, x j) / n = _
  rw [hx.2, one_div]

theorem continuous_centered : Continuous (centered : (Fin n → ℝ) → CenteredSpace n) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
  fun_prop

theorem centered_comp_symm (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    centered (x ∘ π.symm) = perm π (centered x) :=
  ext_coord fun i => by
    change x (π.symm i) - (∑ j, x (π.symm j)) / n = x (π.symm i) - (∑ j, x j) / n
    rw [Equiv.sum_comp π.symm x]

theorem centered_eq_zero_iff {x : Fin n → ℝ} (hx : x ∈ simplex (Fin n)) :
    centered x = 0 ↔ x = barycenter (Fin n) := by
  constructor
  · intro h
    funext i
    have h₁ := centered_apply hx i
    rw [h] at h₁
    have h₂ : (0 : ℝ) = x i - (n : ℝ)⁻¹ := h₁
    simp only [barycenter, Fintype.card_fin]
    linarith
  · rintro rfl
    exact ext_coord fun i => by
      rw [centered_apply hx]; simp [barycenter]

theorem centered_ne_zero {x : Fin n → ℝ} (hx : x ∈ simplexBoundary n) : centered x ≠ 0 :=
  fun h => barycenter_notMem_simplexBoundary ((centered_eq_zero_iff hx.1).1 h ▸ hx)

/-- The radial projection from the boundary of the simplex to the unit sphere of `W_n`. -/
def boundaryToSphere (n : ℕ) : C(simplexBoundary n, sphere (0 : CenteredSpace n) 1) where
  toFun x := ⟨‖centered x.1‖⁻¹ • centered x.1, by
    rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (centered_ne_zero x.2)⟩
  continuous_toFun := by
    have hc : Continuous fun x : simplexBoundary n => centered x.1 :=
      continuous_centered.comp continuous_subtype_val
    exact ((hc.norm.inv₀ fun x => norm_ne_zero_iff.2 (centered_ne_zero x.2)).smul hc).subtype_mk _

theorem coe_boundaryToSphere (x : simplexBoundary n) :
    (boundaryToSphere n x : CenteredSpace n) = ‖centered x.1‖⁻¹ • centered x.1 := rfl

/-- The smallest coordinate of a vector. -/
def minCoord [NeZero n] (v : Fin n → ℝ) : ℝ := univ.inf' univ_nonempty v

theorem minCoord_le [NeZero n] (v : Fin n → ℝ) (i : Fin n) : minCoord v ≤ v i :=
  inf'_le _ (mem_univ i)

theorem exists_eq_minCoord [NeZero n] (v : Fin n → ℝ) : ∃ i, v i = minCoord v := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty v
  exact ⟨i, hi.symm⟩

theorem minCoord_comp_symm [NeZero n] (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    minCoord (v ∘ π.symm) = minCoord v := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eq_minCoord v
    rw [← hi]
    simpa using minCoord_le (v ∘ π.symm) (π i)
  · obtain ⟨i, hi⟩ := exists_eq_minCoord (v ∘ π.symm)
    rw [← hi]
    exact minCoord_le v _

theorem continuous_minCoord [NeZero n] : Continuous (minCoord : (Fin n → ℝ) → ℝ) :=
  Continuous.finset_inf'_apply _ fun i _ => continuous_apply i

/-- The smallest coordinate of a nonzero vector of sum zero is negative. -/
theorem minCoord_neg [NeZero n] {v : CenteredSpace n} (hv : v ≠ 0) :
    minCoord (fun i => v.1 i) < 0 := by
  by_contra h
  push Not at h
  have h₁ : ∀ i, 0 ≤ v.1 i := fun i => h.trans (minCoord_le (fun i => v.1 i) i)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h₁ i).1 v.sum_eq_zero
  exact hv (ext_coord fun i => h₂ i (mem_univ i))

/-- The point where the ray from the center of the simplex in the direction `v` leaves the
simplex. -/
def exitPoint [NeZero n] (v : CenteredSpace n) (i : Fin n) : ℝ :=
  (n : ℝ)⁻¹ - (n * minCoord fun i => v.1 i)⁻¹ * v.1 i

theorem exitPoint_mem [NeZero n] {v : CenteredSpace n} (hv : v ≠ 0) :
    exitPoint v ∈ simplexBoundary n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hm := minCoord_neg hv
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · have h₁ := minCoord_le (fun i => v.1 i) i
    have h₂ : exitPoint v i = (n : ℝ)⁻¹ * ((minCoord fun i => v.1 i) - v.1 i) /
        minCoord fun i => v.1 i := by
      unfold exitPoint; field_simp [hm.ne]
    rw [h₂]
    exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa using h₁))
      hm.le
  · unfold exitPoint
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, v.sum_eq_zero]
    simp [hn.ne']
  · obtain ⟨i, hi⟩ := exists_eq_minCoord fun i => v.1 i
    refine ⟨i, ?_⟩
    simp only [exitPoint, hi]
    field_simp [hm.ne]
    ring

theorem continuousAt_exitPoint [NeZero n] {v : CenteredSpace n} (hv : v ≠ 0) :
    ContinuousAt (exitPoint : CenteredSpace n → Fin n → ℝ) v := by
  refine continuousAt_pi.2 fun i => ?_
  have hm : Continuous fun v : CenteredSpace n => minCoord fun i => v.1 i :=
    continuous_minCoord.comp (continuous_pi continuous_coord)
  refine continuousAt_const.sub (((continuous_const.mul hm).continuousAt.inv₀ ?_).mul
    (continuous_coord i).continuousAt)
  exact mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n)) (minCoord_neg hv).ne

/-- The inverse of the radial projection from the boundary of the simplex to the sphere. -/
def sphereToBoundary (n : ℕ) [NeZero n] : C(sphere (0 : CenteredSpace n) 1, simplexBoundary n) where
  toFun v := ⟨exitPoint v.1, exitPoint_mem fun h => by simpa [h] using v.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun v =>
    (continuousAt_exitPoint fun h => by simpa [h] using v.2).comp
      continuous_subtype_val.continuousAt) _

theorem coe_sphereToBoundary [NeZero n] (v : sphere (0 : CenteredSpace n) 1) :
    (sphereToBoundary n v : Fin n → ℝ) = exitPoint v.1 := rfl

theorem exitPoint_perm [NeZero n] (π : Equiv.Perm (Fin n)) (v : CenteredSpace n) :
    exitPoint (perm π v) = exitPoint v ∘ π.symm := by
  funext i
  have h : (minCoord fun i => (perm π v).1 i) = minCoord fun i => v.1 i :=
    minCoord_comp_symm π fun i => v.1 i
  rw [exitPoint, h]
  rfl

theorem exitPoint_smul [NeZero n] {c : ℝ} (hc : 0 < c) (v : CenteredSpace n) :
    exitPoint (c • v) = exitPoint v := by
  have h : (minCoord fun i => (c • v).1 i) = c * minCoord fun i => v.1 i := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := exists_eq_minCoord fun i => v.1 i
      rw [← hi]
      exact minCoord_le (fun i => (c • v).1 i) i
    · obtain ⟨i, hi⟩ := exists_eq_minCoord fun i => (c • v).1 i
      rw [← hi]
      exact mul_le_mul_of_nonneg_left (minCoord_le (fun i => v.1 i) i) hc.le
  funext i
  have h' : (c • v).1 i = c * v.1 i := rfl
  rw [exitPoint, exitPoint, h, h']
  congr 1
  rw [show (n : ℝ) * (c * minCoord fun i => v.1 i) = c * (n * minCoord fun i => v.1 i) by ring,
    mul_inv]
  field_simp

/-- A point of the boundary is the exit point of its direction from the center. -/
theorem exitPoint_centered [NeZero n] {x : Fin n → ℝ} (hx : x ∈ simplexBoundary n) :
    exitPoint (centered x) = x := by
  have h : (minCoord fun i => (centered x).1 i) = -(n : ℝ)⁻¹ := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := hx.2
      refine (minCoord_le (fun i => (centered x).1 i) i).trans_eq ?_
      rw [centered_apply hx.1, hi, zero_sub]
    · obtain ⟨i, hi⟩ := exists_eq_minCoord fun i => (centered x).1 i
      rw [← hi, centered_apply hx.1]
      linarith [hx.1.1 i]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  funext i
  rw [exitPoint, h, centered_apply hx.1]
  field_simp
  ring

end Boundary

end TopComb.SegmentDivision
