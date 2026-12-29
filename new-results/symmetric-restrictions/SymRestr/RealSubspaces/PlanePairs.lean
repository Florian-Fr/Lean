module

public import SymRestr.RealSubspaces.BilinearEquations
public import Mathlib.GroupTheory.CosetCover

/-!
# Equations for pairs of orthogonal planes in subspaces of dimension four

Let `f₁, …, fₘ` be real forms on `ℝⁿ`, and let `p, q ∈ ℝⁿ`. We assume that every zero subspace `V`
of dimension 4 meets the orthogonal complement of `p` and `q` in a plane `P_V`. This holds for
generic `p` and `q` if there are finitely many zero subspaces. For the unit vectors `z_0, z_1 ∈ ℂⁿ`
of an isometry `X : ℂ² → ℝⁿ` we consider the equations

`z_0 · z_0 = 0`, `p · z_0 = 0`, `q · z_0 = 0`, `z_1 · z_1 = 0`, `z_0 · z_1 = 0`,
`\bar z_0 · z_1 = 0`

of the weights `(2, 0)`, `(1, 0)`, `(1, 0)`, `(0, 2)`, `(1, 1)` and `(-1, 1)`. For an isometry with
the image `V` they mean that `X (ℂ e_0) = P_V`, and then `X (ℂ e_1)` is the orthogonal complement of
`P_V` in `V`. The first three equations are complex linear in the direction of `z_0`, and the last
three are complex linear in the direction of `z_1`, so the sign of their derivative is positive.

* `SymRestr.exists_generic_pair`: the choice of `p` and `q` for finitely many subspaces;
* `SymRestr.planeEquations_two`: the equations have the properties of `SymRestr.PlaneEquations`.
-/

@[expose] public section

noncomputable section

open Set Topology Module ComplexConjugate
open scoped InnerProductSpace

namespace SymRestr

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)
local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

variable {n m : ℕ} {d : Fin m → ℕ}

/-! ### Generic pairs of vectors -/

theorem mem_orthogonal_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q x : E} :
    x ∈ (Submodule.span ℝ {p, q})ᗮ ↔ ⟪p, x⟫_ℝ = 0 ∧ ⟪q, x⟫_ℝ = 0 := by
  rw [Submodule.span_insert, ← Submodule.inf_orthogonal, Submodule.mem_inf,
    Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- For finitely many subspaces `V` of dimension at least 2 there are vectors `p` and `q` whose
orthogonal complement meets every `V` in a subspace of codimension 2 in `V`. -/
theorem exists_generic_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set (Submodule ℝ E)} (hS : S.Finite)
    (h2 : ∀ V ∈ S, 2 ≤ finrank ℝ V) :
    ∃ p q : E, ∀ V ∈ S, finrank ℝ ↥(V ⊓ (Submodule.span ℝ {p, q})ᗮ) + 2 = finrank ℝ V := by
  classical
  have hne {t : Finset (Submodule ℝ E)} (ht : ∀ K ∈ t, finrank ℝ K < finrank ℝ E) :
      ∃ p, ∀ K ∈ t, p ∉ K := by
    have h := Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (s := t) fun h => by
      have := ht _ h
      rw [finrank_top] at this
      exact lt_irrefl _ this
    obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 h
    exact ⟨p, fun K hK hpK => hp (mem_iUnion₂.2 ⟨K, hK, hpK⟩)⟩
  have hdim (V : Submodule ℝ E) := V.finrank_add_finrank_orthogonal
  obtain ⟨p, hp⟩ := hne (t := hS.toFinset.image fun V => Vᗮ) fun K hK => by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hK
    have h1 := h2 V (hS.mem_toFinset.1 hV)
    have h3 := hdim V
    omega
  have hp1 (V) (hV : V ∈ S) : finrank ℝ ↥(Vᗮ ⊔ Submodule.span ℝ {p}) = finrank ℝ Vᗮ + 1 :=
    Submodule.finrank_sup_span_singleton
      (hp _ (Finset.mem_image_of_mem _ (hS.mem_toFinset.2 hV)))
  obtain ⟨q, hq⟩ := hne (t := hS.toFinset.image fun V => Vᗮ ⊔ Submodule.span ℝ {p}) fun K hK => by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hK
    have h1 := h2 V (hS.mem_toFinset.1 hV)
    have h3 := hdim V
    have h4 := hp1 V (hS.mem_toFinset.1 hV)
    omega
  refine ⟨p, q, fun V hV => ?_⟩
  have h3 : finrank ℝ ↥(Vᗮ ⊔ Submodule.span ℝ {p} ⊔ Submodule.span ℝ {q}) =
      finrank ℝ Vᗮ + 1 + 1 := by
    rw [← hp1 V hV]
    exact Submodule.finrank_sup_span_singleton
      (hq _ (Finset.mem_image_of_mem _ (hS.mem_toFinset.2 hV)))
  have h4 : V ⊓ (Submodule.span ℝ {p, q})ᗮ =
      (Vᗮ ⊔ Submodule.span ℝ {p} ⊔ Submodule.span ℝ {q})ᗮ := by
    rw [sup_assoc, ← Submodule.span_union, ← Submodule.inf_orthogonal,
      Submodule.orthogonal_orthogonal]
    rfl
  have h5 := hdim (Vᗮ ⊔ Submodule.span ℝ {p} ⊔ Submodule.span ℝ {q})
  have h6 := hdim V
  rw [h4]
  omega

/-! ### Isometries of `ℂ²` with given lines -/

/-- The inclusion of the coordinate line `ℂ e_j`. -/
def lineIsometry {s : ℕ} (j : Fin s) : ℂ →ₗᵢ[ℝ] CSpace s where
  toFun c := coordVec j c
  map_add' _ _ := PiLp.single_add ..
  map_smul' r x := by
    refine PiLp.ext fun i => ?_
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  norm_map' c := norm_coordVec j c

@[simp] theorem lineIsometry_apply {s : ℕ} (j : Fin s) (c : ℂ) :
    lineIsometry j c = coordVec j c := rfl

/-- The image of the coordinate line `ℂ e_j`. -/
def lineImage {s : ℕ} (X : CSpace s →ₗᵢ[ℝ] ℝ^n) (j : Fin s) : Submodule ℝ (ℝ^n) :=
  LinearMap.range (X.comp (lineIsometry j)).toLinearMap

theorem mem_lineImage {s : ℕ} {X : CSpace s →ₗᵢ[ℝ] ℝ^n} {j : Fin s} {x : ℝ^n} :
    x ∈ lineImage X j ↔ ∃ c, X (coordVec j c) = x := Iff.rfl

theorem finrank_lineImage {s : ℕ} (X : CSpace s →ₗᵢ[ℝ] ℝ^n) (j : Fin s) :
    finrank ℝ (lineImage X j) = 2 :=
  (finrank_range_isometry (X.comp (lineIsometry j))).trans Complex.finrank_real_complex

/-- A subspace `V` of dimension 4 with a plane `P ⊆ V` is the image of an isometry of `ℂ²` that maps
`ℂ e_0` to `P` and `ℂ e_1` to the orthogonal complement of `P` in `V`. -/
theorem exists_isometry_lines {V P : Submodule ℝ (ℝ^n)} (hV : finrank ℝ V = 4)
    (hP : finrank ℝ P = 2) (hPV : P ≤ V) : ∃ X : CSpace 2 →ₗᵢ[ℝ] ℝ^n,
      LinearMap.range X.toLinearMap = V ∧ lineImage X 0 = P ∧ lineImage X 1 = Pᗮ ⊓ V := by
  have h1 := Submodule.finrank_add_inf_finrank_orthogonal hPV
  obtain ⟨A, hA⟩ := exists_isometry_range_eq (U := ℂ) P (hP.trans Complex.finrank_real_complex.symm)
  obtain ⟨B, hB⟩ := exists_isometry_range_eq (U := ℂ) (Pᗮ ⊓ V)
    ((by omega : finrank ℝ ↥(Pᗮ ⊓ V) = 2).trans Complex.finrank_real_complex.symm)
  have hAP (c : ℂ) : A c ∈ P := hA ▸ ⟨c, rfl⟩
  have hBP (c : ℂ) : B c ∈ Pᗮ ⊓ V := hB ▸ ⟨c, rfl⟩
  let X : CSpace 2 →ₗᵢ[ℝ] ℝ^n :=
    { toFun := fun u => A (u 0) + B (u 1)
      map_add' := fun u v => by
        simp only [PiLp.add_apply, map_add]
        abel
      map_smul' := fun c u => by
        rw [PiLp.smul_apply, PiLp.smul_apply, map_smul, map_smul, ← smul_add]
        rfl
      norm_map' := fun u => by
        have h2 : ⟪A (u 0), B (u 1)⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 (hBP _).1 _ (hAP _)
        have h3 := norm_add_sq_real (A (u 0)) (B (u 1))
        rw [h2, A.norm_map, B.norm_map] at h3
        change ‖A (u 0) + B (u 1)‖ = ‖u‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h3, PiLp.norm_sq_eq_of_L2,
          Fin.sum_univ_two]
        ring }
  have hX (u : CSpace 2) : X u = A (u 0) + B (u 1) := rfl
  have h0 (c : ℂ) : X (coordVec 0 c) = A c := by simp [hX]
  have h1' (c : ℂ) : X (coordVec 1 c) = B c := by simp [hX]
  refine ⟨X, Submodule.eq_of_le_of_finrank_eq ?_ ((finrank_range_isometry X).trans
    ((finrank_cspace 2).trans hV.symm)), ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact V.add_mem (hPV (hAP _)) (hBP _).2
  · rw [← hA]
    ext x
    exact exists_congr fun c => by
      change X (coordVec 0 c) = x ↔ A c = x
      rw [h0]
  · rw [← hB]
    ext x
    exact exists_congr fun c => by
      change X (coordVec 1 c) = x ↔ B c = x
      rw [h1']

/-! ### The equations -/

/-- The equations `z_0 · z_0 = 0`, `p · z_0 = 0`, `q · z_0 = 0` and `z_1 · z_1 = 0`,
`z_0 · z_1 = 0`, `\bar z_0 · z_1 = 0`. -/
def planeEquation (p q : EuclideanSpace ℝ (Fin n)) (z : Fin 2 → EuclideanSpace ℂ (Fin n)) :
    Fin 3 ⊕ Fin 3 → ℂ :=
  Sum.elim ![dotB n (z 0) (z 0), dotB n (realV n p) (z 0), dotB n (realV n q) (z 0)]
    ![dotB n (z 1) (z 1), dotB n (z 0) (z 1), dotB n (conjV n (z 0)) (z 1)]

/-- The weights of the equations `SymRestr.planeEquation`. -/
def planeWeight : Fin 3 ⊕ Fin 3 → Fin 2 → ℤ :=
  Sum.elim ![![2, 0], ![1, 0], ![1, 0]] ![![0, 2], ![1, 1], ![-1, 1]]

/-- The derivative of `SymRestr.planeEquation`. -/
theorem planeEquation_hasFDerivAt (p q : ℝ^n) (z : Fin 2 → 𝔼 n) :
    ∃ A : (Fin 2 → 𝔼 n) →L[ℝ] (Fin 3 ⊕ Fin 3 → ℂ), HasFDerivAt (planeEquation p q) A z ∧ ∀ v, A v =
      Sum.elim ![dotB n (z 0) (v 0) + dotB n (v 0) (z 0), dotB n (realV n p) (v 0),
        dotB n (realV n q) (v 0)]
      ![dotB n (z 1) (v 1) + dotB n (v 1) (z 1), dotB n (z 0) (v 1) + dotB n (v 0) (z 1),
        dotB n (conjV n (z 0)) (v 1) + dotB n (conjV n (v 0)) (z 1)] := by
  have h1 := hasFDerivAt_dotAt (LinearMap.id : (𝔼 n) →ₗ[ℝ] 𝔼 n) (0 : Fin 2) 0 z
  have h2 := hasFDerivAt_dotB_const (realV n p) (0 : Fin 2) z
  have h3 := hasFDerivAt_dotB_const (realV n q) (0 : Fin 2) z
  have h4 := hasFDerivAt_dotAt (LinearMap.id : (𝔼 n) →ₗ[ℝ] 𝔼 n) (1 : Fin 2) 1 z
  have h5 := hasFDerivAt_dotAt (LinearMap.id : (𝔼 n) →ₗ[ℝ] 𝔼 n) (0 : Fin 2) 1 z
  have h6 := hasFDerivAt_dotAt (conjV n) (0 : Fin 2) 1 z
  have h : ∀ l, ∃ A : (Fin 2 → 𝔼 n) →L[ℝ] ℂ, HasFDerivAt (fun z => planeEquation p q z l) A z ∧
      ∀ v, A v = Sum.elim ![dotB n (z 0) (v 0) + dotB n (v 0) (z 0), dotB n (realV n p) (v 0),
        dotB n (realV n q) (v 0)]
      ![dotB n (z 1) (v 1) + dotB n (v 1) (z 1), dotB n (z 0) (v 1) + dotB n (v 0) (z 1),
        dotB n (conjV n (z 0)) (v 1) + dotB n (conjV n (v 0)) (z 1)] l := by
    intro l
    rcases l with l | l <;> fin_cases l
    exacts [⟨_, h1, fun _ => rfl⟩, ⟨_, h2, fun _ => rfl⟩, ⟨_, h3, fun _ => rfl⟩,
      ⟨_, h4, fun _ => rfl⟩, ⟨_, h5, fun _ => rfl⟩, ⟨_, h6, fun _ => rfl⟩]
  choose A hA hAv using h
  exact ⟨ContinuousLinearMap.pi A, hasFDerivAt_pi.2 hA, fun v => funext fun l => hAv l v⟩

theorem isTorusEquivariant_planeEquation (p q : ℝ^n) :
    IsTorusEquivariant planeWeight (planeEquation p q) := by
  intro t z _ l
  have h (j : Fin 2) : (t • z) j = (t j : ℂ) • z j := rfl
  have hc (j : Fin 2) : conj (t j : ℂ) = (t j : ℂ)⁻¹ := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
  rcases l with l | l <;> fin_cases l <;>
    simp only [planeEquation, planeWeight, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two, h,
      conjV_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, zpow_neg, hc, zpow_ofNat] <;> ring

/-- The two triples of equations with the normalizations of `z_0` and `z_1`. -/
def regroup : ((Fin 3 ⊕ Fin 3 → ℂ) × (Fin 2 → ℂ)) ≃ₗ[ℂ] (Fin 4 → ℂ) × (Fin 4 → ℂ) where
  toFun x := (![x.1 (.inl 0), x.1 (.inl 1), x.1 (.inl 2), x.2 0],
    ![x.1 (.inr 0), x.1 (.inr 1), x.1 (.inr 2), x.2 1])
  invFun y := (Sum.elim ![y.1 0, y.1 1, y.1 2] ![y.2 0, y.2 1, y.2 2], ![y.1 3, y.2 3])
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
  map_smul' c x := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rcases i with i | i <;> fin_cases i <;> rfl
    · fin_cases i <;> rfl
  right_inv y := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl

variable {p q : EuclideanSpace ℝ (Fin n)} {f : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i)}

/-- The equations for an isometry: the image of `ℂ e_0` is orthogonal to `p` and `q`. -/
theorem planeEquation_frameVec_eq_zero_iff (X : CSpace 2 →ₗᵢ[ℝ] ℝ^n) :
    planeEquation p q (frameVec X) = 0 ↔ lineImage X 0 ≤ (Submodule.span ℝ {p, q})ᗮ := by
  constructor
  · rintro h _ ⟨c, rfl⟩
    have h1 : dotB n (realV n p) (frameVec X 0) = 0 := congrFun h (.inl 1)
    have h2 : dotB n (realV n q) (frameVec X 0) = 0 := congrFun h (.inl 2)
    exact mem_orthogonal_pair.2
      ⟨(dotB_realV_frameVec p X 0).1 h1 c, (dotB_realV_frameVec q X 0).1 h2 c⟩
  · intro h
    have h1 (c : ℂ) := mem_orthogonal_pair.1 (h (mem_lineImage.2 ⟨c, rfl⟩))
    funext l
    rcases l with l | l <;> fin_cases l
    · exact dotB_frameVec_frameVec X 0 0
    · exact (dotB_realV_frameVec p X 0).2 fun c => (h1 c).1
    · exact (dotB_realV_frameVec q X 0).2 fun c => (h1 c).2
    · exact dotB_frameVec_frameVec X 1 1
    · exact dotB_frameVec_frameVec X 0 1
    · exact dotB_conjV_frameVec_frameVec X (by decide)

/-- If the equations hold, the image of `ℂ e_0` is the plane `P_V`. -/
theorem lineImage_eq {X : CSpace 2 →ₗᵢ[ℝ] ℝ^n}
    (hV : finrank ℝ ↥(LinearMap.range X.toLinearMap ⊓ (Submodule.span ℝ {p, q})ᗮ) = 2)
    (h : planeEquation p q (frameVec X) = 0) :
    lineImage X 0 = LinearMap.range X.toLinearMap ⊓ (Submodule.span ℝ {p, q})ᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq (le_inf ?_ ((planeEquation_frameVec_eq_zero_iff X).1 h))
    ((finrank_lineImage X 0).trans hV.symm)
  rintro _ ⟨c, rfl⟩
  exact ⟨_, rfl⟩

theorem exists_lines_two {V : Submodule ℝ (ℝ^n)} (h4 : finrank ℝ V = 4)
    (hV : finrank ℝ ↥(V ⊓ (Submodule.span ℝ {p, q})ᗮ) = 2) :
    ∃ X₀ : CSpace 2 →ₗᵢ[ℝ] ℝ^n, LinearMap.range X₀.toLinearMap = V ∧
      ∀ X : CSpace 2 →ₗᵢ[ℝ] ℝ^n, LinearMap.range X.toLinearMap = V →
        (planeEquation p q (frameVec X) = 0 ↔
          ∀ j c, ∃ c', X (coordVec j c) = X₀ (coordVec j c')) := by
  obtain ⟨X₀, h1, h2, h3⟩ := exists_isometry_lines h4 hV inf_le_left
  refine ⟨X₀, h1, fun X hX => ⟨fun h j c => ?_, fun h => ?_⟩⟩
  · have h5 := lineImage_eq (hX.symm ▸ hV) h
    rw [hX, ← h2] at h5
    have key : X (coordVec j c) ∈ lineImage X₀ j := by
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
      · exact h5 ▸ ⟨c, rfl⟩
      · rw [h3, ← h2, ← h5]
        refine ⟨(Submodule.mem_orthogonal _ _).2 ?_, hX ▸ ⟨_, rfl⟩⟩
        rintro _ ⟨c', rfl⟩
        change ⟪X (coordVec 0 c'), X (coordVec 1 c)⟫_ℝ = 0
        rw [X.inner_map_map, inner_coordVec]
        simp
    obtain ⟨c', hc⟩ := key
    exact ⟨c', hc.symm⟩
  · rw [planeEquation_frameVec_eq_zero_iff]
    rintro _ ⟨c, rfl⟩
    obtain ⟨c', hc⟩ := h 0 c
    have h5 : X (coordVec 0 c) ∈ lineImage X₀ 0 := ⟨c', hc.symm⟩
    rw [h2] at h5
    exact h5.2

/-- The derivative of the equations has positive determinant in the directions of `V ⊗ ℂ`. -/
theorem orientSign_planeEquation {X : CSpace 2 →ₗᵢ[ℝ] ℝ^n}
    (hV : finrank ℝ ↥(LinearMap.range X.toLinearMap ⊓ (Submodule.span ℝ {p, q})ᗮ) = 2)
    (h : planeEquation p q (frameVec X) = 0) {Z : (ℝ^(2 * 2)) →ₗᵢ[ℝ] ℝ^n}
    (hZ : LinearMap.range Z.toLinearMap = LinearMap.range X.toLinearMap) :
    orientSign (tangentMap (fderiv ℝ (planeEquation p q) (frameVec X)).toLinearMap (frameVec X) Z) =
      1 := by
  have h5 := lineImage_eq hV h
  set z := frameVec X with hz
  let C := complexify Z.toContinuousLinearMap
  obtain ⟨A, hA, hAv⟩ := planeEquation_hasFDerivAt p q z
  let T := tangentMap A.toLinearMap z Z
  have hT (u : Fin 2 → 𝔼 (2 * 2)) : T u = (A fun j => C (u j),
      fun j => dotB n (conjV n (z j)) (C (u j))) :=
    Prod.ext rfl (funext fun j => inner_eq_dotB _ _)
  let L₁ : (𝔼 (2 * 2)) →ₗ[ℂ] (Fin 4 → ℂ) := LinearMap.pi ![(2 : ℂ) • dotB n (z 0) ∘ₗ C,
    dotB n (realV n p) ∘ₗ C, dotB n (realV n q) ∘ₗ C, dotB n (conjV n (z 0)) ∘ₗ C]
  let L₂ : (𝔼 (2 * 2)) →ₗ[ℂ] (Fin 4 → ℂ) := LinearMap.pi ![(2 : ℂ) • dotB n (z 1) ∘ₗ C,
    dotB n (z 0) ∘ₗ C, dotB n (conjV n (z 0)) ∘ₗ C, dotB n (conjV n (z 1)) ∘ₗ C]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hL₁ : Function.Injective L₁ := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have e0 : dotB n (z 0) (C u) = 0 :=
      (mul_eq_zero.1 (congrFun hu 0 : 2 * dotB n (z 0) (C u) = 0)).resolve_left h2
    have e1 : dotB n (realV n p) (C u) = 0 := congrFun hu 1
    have e2 : dotB n (realV n q) (C u) = 0 := congrFun hu 2
    have e3 : dotB n (conjV n (z 0)) (C u) = 0 := congrFun hu 3
    obtain ⟨a, b, h6, h7⟩ := exists_complexify_eq hZ u
    change C u = _ at h6
    rw [h6] at e0 e1 e2 e3
    rw [dotB_realV_add] at e1 e2
    have h8 := eq_zero_of_dotB e0 e3
    have key (a : CSpace 2) (hp : ⟪p, X a⟫_ℝ = 0) (hq : ⟪q, X a⟫_ℝ = 0) (h0 : a 0 = 0) : a = 0 := by
      have h9 : X a ∈ lineImage X 0 := by
        rw [h5]
        exact ⟨⟨a, rfl⟩, mem_orthogonal_pair.2 ⟨hp, hq⟩⟩
      obtain ⟨c, hc⟩ := h9
      have h10 : coordVec 0 c = a := X.injective hc
      rw [← h10] at h0 ⊢
      have h11 : c = 0 := by simpa using h0
      rw [h11]
      simp
    exact h7 (key a e1.1 e2.1 h8.1) (key b e1.2 e2.2 h8.2)
  have hL₂ : Function.Injective L₂ := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have e0 : dotB n (z 1) (C u) = 0 :=
      (mul_eq_zero.1 (congrFun hu 0 : 2 * dotB n (z 1) (C u) = 0)).resolve_left h2
    have e1 : dotB n (z 0) (C u) = 0 := congrFun hu 1
    have e2 : dotB n (conjV n (z 0)) (C u) = 0 := congrFun hu 2
    have e3 : dotB n (conjV n (z 1)) (C u) = 0 := congrFun hu 3
    obtain ⟨a, b, h6, h7⟩ := exists_complexify_eq hZ u
    change C u = _ at h6
    rw [h6] at e0 e1 e2 e3
    have h8 := eq_zero_of_dotB e0 e3
    have h9 := eq_zero_of_dotB e1 e2
    exact h7 (PiLp.ext (Fin.forall_fin_two.2 ⟨h9.1, h8.1⟩))
      (PiLp.ext (Fin.forall_fin_two.2 ⟨h9.2, h8.2⟩))
  have hb {L : (𝔼 (2 * 2)) →ₗ[ℂ] (Fin 4 → ℂ)} (hL : Function.Injective L) :
      orientSign (L.restrictScalars ℝ) = 1 :=
    orientSign_restrictScalars (LinearEquiv.ofBijective L
      ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hL⟩)
  let Q : ((𝔼 (2 * 2)) × 𝔼 (2 * 2)) ≃ₗ[ℂ] (Fin 2 → 𝔼 (2 * 2)) := (LinearEquiv.finTwoArrow ℂ _).symm
  let T' := regroup.toLinearMap.restrictScalars ℝ ∘ₗ T ∘ₗ Q.toLinearMap.restrictScalars ℝ
  have hT' (u v : 𝔼 (2 * 2)) : T' (u, v) =
      (![dotB n (z 0) (C u) + dotB n (C u) (z 0), dotB n (realV n p) (C u),
          dotB n (realV n q) (C u), dotB n (conjV n (z 0)) (C u)],
        ![dotB n (z 1) (C v) + dotB n (C v) (z 1), dotB n (z 0) (C v) + dotB n (C u) (z 1),
          dotB n (conjV n (z 0)) (C v) + dotB n (conjV n (C u)) (z 1),
          dotB n (conjV n (z 1)) (C v)]) := by
    change regroup (T (Q (u, v))) = _
    rw [hT, hAv]
    rfl
  rw [hA.fderiv]
  change orientSign T = 1
  rw [← orientSign_comp_right T Q, ← orientSign_comp_left regroup]
  change orientSign T' = 1
  rw [orientSign_of_triangular' (by simp) (by simp) (L₁.restrictScalars ℝ)
    (LinearMap.snd ℝ _ _ ∘ₗ T' ∘ₗ LinearMap.inl ℝ _ _) (L₂.restrictScalars ℝ), hb hL₁, hb hL₂,
    one_mul]
  intro u v
  have h6 : T' (u, v) = T' (u, 0) + T' (0, v) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h7 : (T' (u, 0)).1 = L₁ u := by
    rw [hT', dotB_comm (C u) (z 0), ← two_mul]
    funext i
    fin_cases i <;> rfl
  have h8 : T' (0, v) = (0, L₂ v) := by
    rw [hT', dotB_comm (C v) (z 1), ← two_mul]
    simp only [map_zero, LinearMap.zero_apply, add_zero]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl
  rw [h6, h8]
  refine Prod.ext ?_ rfl
  change (T' (u, 0)).1 + 0 = L₁ u
  rw [add_zero, h7]

/-- **The equations for pairs of planes** have the properties of `SymRestr.PlaneEquations`, if the
orthogonal complement of `p` and `q` meets every zero subspace of dimension 4 in a plane. -/
theorem planeEquations_two (hpq : ∀ V ∈ realZeroSubspaces 4 f,
    finrank ℝ ↥(V ⊓ (Submodule.span ℝ {p, q})ᗮ) = 2) :
    PlaneEquations planeWeight f (planeEquation p q) where
  equivariant := isTorusEquivariant_planeEquation p q
  differentiable z :=
    let ⟨_, hA, _⟩ := planeEquation_hasFDerivAt p q z
    hA.differentiableAt
  exists_isometry z hz h := by
    have e1 : dotB n (z 0) (z 0) = 0 := congrFun h (.inl 0)
    have e2 : dotB n (z 1) (z 1) = 0 := congrFun h (.inr 0)
    have e3 : dotB n (z 0) (z 1) = 0 := congrFun h (.inr 1)
    have e4 : dotB n (conjV n (z 0)) (z 1) = 0 := congrFun h (.inr 2)
    refine exists_frameVec_eq hz (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨e1, e3⟩,
      Fin.forall_fin_two.2 ⟨(dotB_comm _ _).trans e3, e2⟩⟩) fun i j hij => ?_
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
    · exact absurd rfl hij
    · exact e4
    · have h1 : conj (dotB n (conjV n (z 0)) (z 1)) = dotB n (conjV n (z 1)) (z 0) := by
        simp [dotB_apply, mul_comm]
      rw [← h1, e4, map_zero]
    · exact absurd rfl hij
  exists_lines V hV := exists_lines_two hV.1 (hpq V hV)
  orientSign_eq X hX h Z hZ := orientSign_planeEquation (hpq _ hX) h hZ

end SymRestr
