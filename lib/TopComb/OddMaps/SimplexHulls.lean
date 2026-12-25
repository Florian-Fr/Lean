module

public import TopComb.OddMaps.OrthogonalSimplex
public import TopComb.Rips.Critical.RegularSimplex

@[expose] public section

/-!
# Zeros in the convex hulls of images of regular simplices under odd maps

Let `1 ≤ m ≤ 2^r ≤ n < 2^{r+1}`. For every odd continuous map `f` from the unit sphere of `ℝⁿ` to
`ℝ^{m+n-1}` there is a set `X` of at most `m + n` points of the sphere, of diameter at most
`π - arccos(1/n)` in the angular metric, such that `0` lies in the convex hull of `f(X)`. The
diameter is that of an inscribed regular simplex, and it is the best possible bound for all `m ≥ 1`.

* `TopComb.OddMaps.exists_zero_hull_of_le_two_pow`: Theorem 1.2 of the source;
* `TopComb.OddMaps.exists_rotation_zero_mem_convexHull`: Theorem 3.1 of the source, where `X`
  consists of the points `±g vᵢ` for the vertices `vᵢ` of a given regular simplex and a rotation `g`
  that fixes the vectors `vᵢ - v_{i+s}`, `i < s = n - 2^r`;
* `TopComb.OddMaps.exists_odd_map_avoiding_zero_of_diam_lt`: the sharpness of the bound for the
  diameter.

Source: M. C. Crabb, *On Borsuk–Ulam theorems and convex sets*, Mathematika 69 (2023), 366–370,
arXiv:2108.10705. The case `m ≤ 2` is Theorem 3 of H. Adams, J. Bush and F. Frick, *Metric
thickenings, Borsuk–Ulam theorems, and orbitopes*, Mathematika 66 (2020), 79–102, arXiv:1907.06276.
The proof is that of the source: the map `(g, μ) ↦ ∑ μᵢ f(g vᵢ)` has a zero, because the group
`O(2^r)` with the involution `g ↦ -g` has height `2^r - 1`.
-/

noncomputable section

open Topology Module Set Metric
open scoped RealInnerProductSpace
open TopComb.Examples TopComb.Rips

namespace TopComb.OddMaps

/-! ### The linear algebra of the simplex -/

section Simplex

variable {s t d N : ℕ}

/-- The involution of the index set `(s ⊔ s) ⊔ t` that exchanges the two copies of `s`. -/
def swapIdx (s t : ℕ) : (Fin s ⊕ Fin s) ⊕ Fin t → (Fin s ⊕ Fin s) ⊕ Fin t := Sum.map Sum.swap id

theorem swapIdx_involutive : Function.Involutive (swapIdx s t) := by
  rintro ((i | i) | j) <;> rfl

/-- The eigenspace decomposition of `μ ↦ μ ∘ swapIdx s t` on `ℝ^{2s + t}`, for `s + t = N + 1`: the
eigenvalue `1` has multiplicity `1 + N` and the eigenvalue `-1` has multiplicity `s`. -/
theorem exists_eigen_swapIdx (h : s + t = N + 1) :
    ∃ e : (ℝ × (Fin 1 → Fin N → ℝ) × (Fin s → ℝ)) →ₗ[ℝ] ((Fin s ⊕ Fin s) ⊕ Fin t → ℝ),
      Function.Injective e ∧ ∀ a v w i, e (a, v, w) (swapIdx s t i) = e (a, v, -w) i := by
  let κ : (ℝ × (Fin 1 → Fin N → ℝ)) ≃ₗ[ℝ] (Fin s → ℝ) × (Fin t → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_pi_fintype, h, add_comm])
  let e : (ℝ × (Fin 1 → Fin N → ℝ) × (Fin s → ℝ)) →ₗ[ℝ] ((Fin s ⊕ Fin s) ⊕ Fin t → ℝ) :=
    { toFun p := Sum.elim (Sum.elim ((κ (p.1, p.2.1)).1 + p.2.2) ((κ (p.1, p.2.1)).1 - p.2.2))
        (κ (p.1, p.2.1)).2
      map_add' p p' := by
        have h1 : κ ((p + p').1, (p + p').2.1) = κ (p.1, p.2.1) + κ (p'.1, p'.2.1) :=
          κ.map_add (p.1, p.2.1) (p'.1, p'.2.1)
        rw [h1]
        ext ((i | i) | j)
        · simp only [Sum.elim_inl, Pi.add_apply, Prod.fst_add, Prod.snd_add]
          ring
        · simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply, Prod.fst_add,
            Prod.snd_add]
          ring
        · rfl
      map_smul' c p := by
        have h1 : κ ((c • p).1, (c • p).2.1) = c • κ (p.1, p.2.1) := κ.map_smul c (p.1, p.2.1)
        rw [h1]
        ext ((i | i) | j)
        · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, RingHom.id_apply]
          ring
        · simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring
        · rfl }
  refine ⟨e, (injective_iff_map_eq_zero e).2 fun p hp => ?_, fun a v w i => ?_⟩
  · have h1 : ∀ i, (κ (p.1, p.2.1)).1 i + p.2.2 i = 0 := fun i => congrFun hp (.inl (.inl i))
    have h2 : ∀ i, (κ (p.1, p.2.1)).1 i - p.2.2 i = 0 := fun i => congrFun hp (.inl (.inr i))
    have h3 : (κ (p.1, p.2.1)).2 = 0 := funext fun j => congrFun hp (.inr j)
    have h4 : p.2.2 = 0 := funext fun i => by
      change p.2.2 i = 0
      linarith [h1 i, h2 i]
    have h5 : (κ (p.1, p.2.1)).1 = 0 := funext fun i => by
      change (κ (p.1, p.2.1)).1 i = 0
      linarith [h1 i, h2 i]
    have h6 : (p.1, p.2.1) = 0 := κ.injective ((Prod.ext h5 h3).trans (map_zero κ).symm)
    exact Prod.ext (Prod.ext_iff.1 h6).1 (Prod.ext (Prod.ext_iff.1 h6).2 h4)
  · rcases i with (i | i) | j
    · change (κ (a, v)).1 i - w i = (κ (a, v)).1 i + -w i
      ring
    · change (κ (a, v)).1 i + w i = (κ (a, v)).1 i - -w i
      ring
    · rfl

/-- The unit vectors `vᵢ` of `ℝ^{d+1}` have the pairwise inner products `-1/(d+1)` of the
vertices of an inscribed regular simplex. -/
def IsRegularSimplex {ι : Type*} (v : ι → Sphere d) : Prop :=
  ∀ i j, i ≠ j → ⟪(v i).val, (v j).val⟫ = -1 / ((d : ℝ) + 1)

theorem inner_self_sphere (x : Sphere d) : ⟪x.val, x.val⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]

variable {v : (Fin s ⊕ Fin s) ⊕ Fin t → Sphere d}

/-- The subspace `V₊`, the orthogonal complement of the differences `vᵢ - v_{i+s}`. -/
def plusSpace (v : (Fin s ⊕ Fin s) ⊕ Fin t → Sphere d) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  (Submodule.span ℝ (range fun i : Fin s => (v (.inl (.inl i))).val - (v (.inl (.inr i))).val))ᗮ

theorem mem_plusSpace {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ plusSpace v ↔ ∀ i, ⟪(v (.inl (.inl i))).val - (v (.inl (.inr i))).val, x⟫ = 0 := by
  rw [plusSpace, Submodule.mem_orthogonal]
  refine ⟨fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩), fun h u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨i, rfl⟩ := hu; exact h i
  | zero => exact inner_zero_left _
  | add u w _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
  | smul c u _ h1 => rw [inner_smul_left, h1, mul_zero]

theorem finrank_plusSpace (hv : IsRegularSimplex v) (h : N + s = d + 1) :
    finrank ℝ (plusSpace v) = N := by
  have hli : LinearIndependent ℝ
      fun i : Fin s => (v (.inl (.inl i))).val - (v (.inl (.inr i))).val := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h1 : ∀ i, ⟪(v (.inl (.inl i))).val - (v (.inl (.inr i))).val, (v (.inl (.inl j))).val⟫ =
        if i = j then 1 + 1 / ((d : ℝ) + 1) else 0 := fun i => by
      rw [inner_sub_left, hv _ _ (by simp : Sum.inl (Sum.inr i) ≠ Sum.inl (Sum.inl j))]
      split_ifs with hij
      · subst hij
        rw [inner_self_sphere]
        ring
      · rw [hv _ _ (by simpa using hij), sub_self]
    have h2 := congrArg (fun x => ⟪x, (v (.inl (.inl j))).val⟫) hc
    simp only [sum_inner, real_inner_smul_left, h1, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, inner_zero_left] at h2
    exact (mul_eq_zero.1 h2).resolve_right (by positivity)
  have h1 := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ (range fun i : Fin s => (v (.inl (.inl i))).val - (v (.inl (.inr i))).val))
  rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin] at h1
  change s + finrank ℝ (plusSpace v) = _ at h1
  omega

theorem sub_mem_plusSpace_orthogonal (i : Fin s) :
    (v (.inl (.inl i))).val - (v (.inl (.inr i))).val ∈ (plusSpace v)ᗮ := by
  rw [plusSpace, Submodule.orthogonal_orthogonal]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The reflection in `V₊` exchanges `vᵢ` and `v_{i+s}` and fixes the other vertices. -/
theorem add_mem_sub_mem (hv : IsRegularSimplex v) (i : (Fin s ⊕ Fin s) ⊕ Fin t) :
    (v i).val + (v (swapIdx s t i)).val ∈ plusSpace v ∧
      (v i).val - (v (swapIdx s t i)).val ∈ (plusSpace v)ᗮ := by
  have key : ∀ i k, ⟪(v (.inl (.inl i))).val - (v (.inl (.inr i))).val,
      (v (.inl (.inl k))).val + (v (.inl (.inr k))).val⟫ = 0 := fun i k => by
    rw [inner_sub_left, inner_add_right, inner_add_right]
    by_cases hik : i = k
    · subst hik
      rw [inner_self_sphere, inner_self_sphere, real_inner_comm]
      ring
    · rw [hv (.inl (.inl i)) (.inl (.inl k)) (by simpa),
        hv (.inl (.inl i)) (.inl (.inr k)) (by simp),
        hv (.inl (.inr i)) (.inl (.inl k)) (by simp), hv (.inl (.inr i)) (.inl (.inr k)) (by simpa)]
      ring
  rcases i with (i | i) | j
  · exact ⟨mem_plusSpace.2 fun k => key k i, sub_mem_plusSpace_orthogonal i⟩
  · refine ⟨mem_plusSpace.2 fun k => ?_, ?_⟩
    · have h1 := key k i
      rwa [add_comm (v (.inl (.inl i))).val] at h1
    · rw [← neg_sub]
      exact Submodule.neg_mem _ (sub_mem_plusSpace_orthogonal i)
  · refine ⟨mem_plusSpace.2 fun k => ?_, ?_⟩
    · change ⟪_, (v (.inr j)).val + (v (.inr j)).val⟫ = 0
      rw [inner_sub_left, inner_add_right, inner_add_right, hv _ _ (by simp), hv _ _ (by simp),
        sub_self]
    · change (v (.inr j)).val - (v (.inr j)).val ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _

/-- The point `g x` of the sphere, for a linear isometry `g`. -/
def sphereMap (g : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (x : Sphere d) : Sphere d :=
  ⟨g x.val, mem_sphere_zero_iff_norm.2 ((g.norm_map _).trans (mem_sphere_zero_iff_norm.1 x.2))⟩

/-- The theorem on the vertices of a regular simplex, for a free `ℤ/2`-space `X` of height at least
`N - 1` with an odd map to `O(N)`. -/
theorem exists_zero_mem_convexHull_simplex {X : Type} [TopologicalSpace X] [T2Space X]
    [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X]
    [NeZero N] (h : Z2.HeightGE X (N - 1)) (M : EquivariantMap ℤˣ X (AntipodalO N))
    (hst : s + t = N + 1) (hNs : N + s = d + 1) (hv : IsRegularSimplex v) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : finrank ℝ F ≤ N + d)
    {f : Sphere d → F} (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) :
    ∃ (x : X) (g : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
      (y : (Fin s ⊕ Fin s) ⊕ Fin t → Sphere d),
      LinearMap.det g.toLinearEquiv.toLinearMap = (M.toContinuousMap x).mat.det ∧
      (∀ i, g ((v (.inl (.inl i))).val - (v (.inl (.inr i))).val) =
        (v (.inl (.inl i))).val - (v (.inl (.inr i))).val) ∧
      (∀ i, y i = sphereMap g (v i) ∨ y i = -sphereMap g (v i)) ∧
      (0 : F) ∈ convexHull ℝ (f '' range y) := by
  let L : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] plusSpace v :=
    ((stdOrthonormalBasis ℝ (plusSpace v)).reindex (finCongr (finrank_plusSpace hv hNs))).repr.symm
  obtain ⟨e, he, hT⟩ := exists_eigen_swapIdx hst
  obtain ⟨x, y, hy, h0⟩ := exists_zero_mem_convexHull_of_involution h M (F := F)
    (by have := NeZero.pos N; omega)
    (swapIdx s t) swapIdx_involutive e he hT
    (p := fun x i => sphereMap (extendO L (M.toContinuousMap x)) (v i))
    (fun i => ((continuous_extendO L (v i).val).comp M.toContinuousMap.continuous).subtype_mk _)
    (fun x i => Subtype.ext (by
      have h1 : M.toContinuousMap ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • M.toContinuousMap x :=
        M.map_smul' (-1) x
      change extendO L (M.toContinuousMap ((-1 : ℤˣ) • x)) (v i).val = _
      rw [h1]
      exact extendO_neg L _ (add_mem_sub_mem hv i).1 (add_mem_sub_mem hv i).2)) hf hodd
  exact ⟨x, _, y, det_extendO L _, fun i => extendO_of_mem_orthogonal L _
    (sub_mem_plusSpace_orthogonal i), hy, h0⟩

/-- Two points `±x` and `±y` of the sphere, for unit vectors with `⟪x, y⟫ = -1/(d+1)`, have distance
at most `r_d = π - arccos(1/(d+1))`. -/
theorem angle_le_simplexAngle {x y x' y' : Sphere d} (h : ⟪x.val, y.val⟫ = -1 / ((d : ℝ) + 1))
    (hx : x' = x ∨ x' = -x) (hy : y' = y ∨ y' = -y) : θ x' y' ≤ simplexAngle d := by
  have h0 : θ x y = simplexAngle d := by rw [angle_formula, h, simplexAngle]
  have h1 : Real.pi - simplexAngle d ≤ simplexAngle d := by
    have h2 : Real.pi / 2 ≤ simplexAngle d := by
      rw [simplexAngle, ← Real.arccos_zero]
      exact Real.arccos_le_arccos (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    linarith
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact h0.le
  · rw [Rips.neg_right, h0]
    exact h1
  · rw [Rips.neg_left, h0]
    exact h1
  · rw [Rips.neg_both, h0]

theorem simplexAngle_nonneg (d : ℕ) : 0 ≤ simplexAngle d := Real.arccos_nonneg _

/-- The equivalence of `(s ⊔ s) ⊔ t` with `{0, …, d + 1}`; the elements of the two copies of `s` are
mapped to `i` and to `i + s`. -/
def idxEquiv (h : s + s + t = d + 2) : (Fin s ⊕ Fin s) ⊕ Fin t ≃ Fin (d + 2) :=
  ((finSumFinEquiv.sumCongr (.refl _)).trans finSumFinEquiv).trans (finCongr h)

theorem idxEquiv_inl_inl (h : s + s + t = d + 2) (i : Fin s) :
    idxEquiv h (.inl (.inl i)) = ⟨i, by omega⟩ := Fin.ext (by simp [idxEquiv])

theorem idxEquiv_inl_inr (h : s + s + t = d + 2) (i : Fin s) :
    idxEquiv h (.inl (.inr i)) = ⟨i + s, by omega⟩ := Fin.ext (by simp [idxEquiv, add_comm])

end Simplex

/-! ### The theorems -/

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Theorem 3.1 of arXiv:2108.10705.** Let `n = d + 1 = 2^{r+1} + s` with `s < 2^{r+1}`, let
`v₀, …, v_n` be the vertices of a regular simplex inscribed in the unit sphere of `ℝⁿ`, and let `G`
be the group of all `g ∈ SO(n)` that fix the vectors `vᵢ - v_{i+s}`, `i < s`. For every odd
continuous map `f` from the sphere to a space of dimension at most `n + 2^{r+1} - 1` there are `g ∈
G` and signs `eᵢ` such that `0` lies in the convex hull of the points `f(eᵢ g vᵢ)`. The points `eᵢ
g vᵢ` have pairwise distances at most `r_d = π - arccos(1/n)`. -/
theorem exists_rotation_zero_mem_convexHull {r s : ℕ} (hs : s < 2 ^ (r + 1))
    (hd : d + 1 = 2 ^ (r + 1) + s) {v : Fin (d + 2) → Sphere d} (hv : IsRegularSimplex v)
    (hF : finrank ℝ F ≤ d + 1 + 2 ^ (r + 1) - 1) {f : Sphere d → F} (hf : Continuous f)
    (hodd : ∀ x, f (-x) = -f x) :
    ∃ (g : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
      (y : Fin (d + 2) → Sphere d), LinearMap.det g.toLinearEquiv.toLinearMap = 1 ∧
      (∀ (i : ℕ) (hi : i < s), g ((v ⟨i, by omega⟩).val - (v ⟨i + s, by omega⟩).val) =
        (v ⟨i, by omega⟩).val - (v ⟨i + s, by omega⟩).val) ∧
      (∀ i, y i = sphereMap g (v i) ∨ y i = -sphereMap g (v i)) ∧
      (∀ i j, θ (y i) (y j) ≤ simplexAngle d) ∧ (0 : F) ∈ convexHull ℝ (f '' range y) := by
  have hN : 2 * (2 ^ r * 1) = 2 ^ (r + 1) := by ring
  have : NeZero (2 * (2 ^ r * 1)) := ⟨by positivity⟩
  let e := idxEquiv (s := s) (t := d + 2 - 2 * s) (d := d) (by omega)
  have h : Z2.HeightGE (AntipodalSO (2 ^ r * 1)) (2 * (2 ^ r * 1) - 1) := by
    rw [hN]
    exact Z2.heightGE_antipodalSO r 1
  obtain ⟨x, g, y, h1, h2, h3, h4⟩ := exists_zero_mem_convexHull_simplex h
    (AntipodalSO.inclusion _) (by omega) (by omega) (v := v ∘ e)
    (fun i j hij => hv _ _ (e.injective.ne hij)) (hF.trans (by omega)) hf hodd
  have h5 : ∀ i, (y ∘ e.symm) i = sphereMap g (v i) ∨ (y ∘ e.symm) i = -sphereMap g (v i) :=
    fun i => by simpa using h3 (e.symm i)
  refine ⟨g, y ∘ e.symm, h1.trans x.2, fun i hi => ?_, h5, fun i j => ?_, ?_⟩
  · have h6 := h2 ⟨i, hi⟩
    simp only [Function.comp_apply, e, idxEquiv_inl_inl, idxEquiv_inl_inr] at h6
    exact h6
  · by_cases hij : i = j
    · rw [hij, Rips.self]
      exact simplexAngle_nonneg d
    · exact angle_le_simplexAngle ((g.inner_map_map _ _).trans (hv i j hij)) (h5 i) (h5 j)
  · rwa [e.symm.surjective.range_comp]

/-- **Theorem 1.2 of arXiv:2108.10705**, for `n = d + 1`. Let `1 ≤ m ≤ 2^r ≤ n < 2^{r+1}`. For every
odd continuous map `f` from the unit sphere of `ℝⁿ` to `ℝ^{m+n-1}` there is a set `X` of at most
`m + n` points of the sphere, of diameter at most `r_d = π - arccos(1/n)`, such that `0` lies in the
convex hull of `f(X)`. Here `n + 1` points are enough. The case `m = 2` is Theorem 3 of
arXiv:1907.06276 (`TopComb.CircleThickening.exists_zero_hull_at_simplex_angle`). -/
theorem exists_zero_hull_of_le_two_pow {m r : ℕ} (hm : 1 ≤ m) (hmr : m ≤ 2 ^ r) (hr : 2 ^ r ≤ d + 1)
    (hr' : d + 1 < 2 ^ (r + 1)) (f : C(GeoSphere d, EuclideanSpace ℝ (Fin (m + (d + 1) - 1))))
    (hf : ∀ x, f (-x) = -f x) :
    ∃ X : Set (GeoSphere d), X.Finite ∧ X.ncard ≤ d + 2 ∧ X.ncard ≤ m + (d + 1) ∧
      Metric.diam X ≤ simplexAngle d ∧
      (0 : EuclideanSpace ℝ (Fin (m + (d + 1) - 1))) ∈ convexHull ℝ (f '' X) := by
  have : NeZero (2 ^ r * 1) := ⟨by positivity⟩
  rw [pow_succ] at hr'
  let s := d + 1 - 2 ^ r
  let e := idxEquiv (s := s) (t := d + 2 - 2 * s) (d := d) (by omega)
  have h : Z2.HeightGE (AntipodalO (2 ^ r * 1)) (2 ^ r * 1 - 1) := by
    have := Z2.heightGE_antipodalO r 1
    rwa [show 2 ^ r - 1 = 2 ^ r * 1 - 1 by rw [mul_one]] at this
  have hv : IsRegularSimplex (RegularSimplex.vertex d ∘ e) := fun i j hij =>
    RegularSimplex.inner_vertex_ne (e.injective.ne hij)
  obtain ⟨-, g, y, -, -, h3, h4⟩ := exists_zero_mem_convexHull_simplex h
    { toContinuousMap := .id _, map_smul' := fun _ _ => rfl } (by omega) (by omega) hv
    (by rw [finrank_euclideanSpace_fin]; omega)
    (f := fun x => f (GeoSphere.ofSphere x))
    (f.continuous.comp (GeoSphere.homeomorph d).symm.continuous) fun x => hf _
  have hcard : (range fun i => GeoSphere.ofSphere (y i)).ncard ≤ d + 2 := by
    rw [← image_univ]
    refine (ncard_image_le finite_univ).trans ?_
    rw [ncard_univ, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨range fun i => GeoSphere.ofSphere (y i), finite_range _, hcard, by omega,
    Metric.diam_le_of_forall_dist_le (simplexAngle_nonneg d) ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    by_cases hij : i = j
    · rw [hij, dist_self]
      exact simplexAngle_nonneg d
    · exact angle_le_simplexAngle ((g.inner_map_map _ _).trans (hv i j hij)) (h3 i) (h3 j)
  · rw [← range_comp] at h4 ⊢
    exact h4

/-- **The sharpness in Theorems 1.2 and 3.1 of arXiv:2108.10705**: for `e ≥ n = d + 1` the inclusion
of the unit sphere of `ℝⁿ` in `ℝᵉ` is odd, and `0` is not in the convex hull of the image of a set
of diameter less than `r_d = π - arccos(1/n)`. -/
theorem exists_odd_map_avoiding_zero_of_diam_lt {e : ℕ} (h : d + 1 ≤ e) :
    ∃ f : C(GeoSphere d, EuclideanSpace ℝ (Fin e)), (∀ x, f (-x) = -f x) ∧
      ∀ X : Set (GeoSphere d), Metric.diam X < simplexAngle d →
        (0 : EuclideanSpace ℝ (Fin e)) ∉ convexHull ℝ (f '' X) := by
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin (d + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin e)) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using h)
  refine ⟨⟨fun x => L x.toSphere.val, L.continuous.comp (continuous_subtype_val.comp
    (GeoSphere.homeomorph d).continuous)⟩, fun x => L.map_neg _, fun X hX => ?_⟩
  have h1 := CircleThickening.zero_notMem_convexHull_image_of_injective L.toLinearMap L.injective
    (CircleThickening.zero_notMem_convexHull_inclusion d hX)
  rwa [image_image] at h1

end TopComb.OddMaps
