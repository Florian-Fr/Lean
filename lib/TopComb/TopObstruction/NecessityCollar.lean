module

public import TopComb.Basic.ProbabilitySimplex
public import TopComb.TopObstruction.Alternating
public import TopComb.TopObstruction.Chart
public import TopComb.Index.Hyperoctahedral.Collar

@[expose] public section

/-!
# The collar identity on a simplex

Let `φ` and `γ` be continuous maps from the standard simplex with vertices `0, …, m + 1` to a real
vector space `V` of dimension `m + 1`. Suppose that `φ` has no zeros on the boundary, `γ` has no
zeros, and the segments from `φ β` to `γ β` avoid `0` for all points `β` of the faces of
codimension two. Then the degree of `φ` on the open simplex is
`∑ⱼ (-1)ʲ · (-dⱼ)`, where `dⱼ` is the degree of the straight homotopy
`(t, β) ↦ (1 - t) φ β + t γ β` on `(0, 1) ×` the open facet opposite to `j`
(`brouwerDegree_eq_sum_cylDeg`).

* `fbary b w`, `cylInt b`: the coordinates `(b.repr w 0, fbary b w)` identify the open set
  `cylInt b` of `V` with `(0, 1) ×` the open standard simplex with vertices `0, …, m`;
* `cylMap b f₀ f₁`, `cylDeg b f₀ f₁`: the straight homotopy from `f₀` to `f₁` in these coordinates
  and its degree at `0`;
* `cylDeg_comp_linear`, `cylDeg_comp_perm`: the behaviour under linear automorphisms of the target
  and permutations of the vertices.

For the proof, let `τ = min (1, minᵢ βᵢ / ε)`. The map `(1 - τ) φ + τ γ` agrees with `φ` on the
boundary, so it has the same degree. For small `ε` its zeros lie in the disjoint regions where
`βⱼ < ε` for one index `j` and the other coordinates are larger than some `δ`. On such a region
the map is close to the straight homotopy on the facet opposite to `j`, composed with an affine
map whose determinant has the sign `-(-1)ʲ` (`hdet_collarVtx`).
-/

noncomputable section

open Finset Metric Set TauCeti Topology

namespace TopComb.TopObstruction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V)

/-! ## Degrees under affine changes of coordinates -/

/-- `sign det T · deg(F, T Ω + c, 0) = deg(u ↦ F (T u + c), Ω, 0)`. -/
theorem brouwerDegree_comp_affineEquiv [FiniteDimensional ℝ V] (T : V ≃L[ℝ] V) (c : V)
    (F : V → V) (Ω : Set V) :
    brouwerDegree (fun u => F (T u + c)) Ω 0 =
      SignType.sign (T : V →L[ℝ] V).det * brouwerDegree F ((fun u => T u + c) '' Ω) 0 := by
  let h : V ≃ₜ V := T.toHomeomorph.trans (Homeomorph.addRight c)
  have hh : ∀ u, h u = T u + c := fun u => rfl
  have h1 := brouwerDegree_conj_homeomorph h (fun u => F (T u + c)) Ω 0
  rw [← h1, ← brouwerDegree_linear_comp, ← brouwerDegree_sub_const]
  refine brouwerDegree_congr_on fun v _ => ?_
  have hv : T (h.symm v) + c = v := by rw [← hh, h.apply_symm_apply]
  simp [hh, hv]

/-! ## Coordinates of the cylinder over a facet -/

/-- Barycentric coordinates of the facet, read off from all coordinates but the first. -/
def fbary (w : V) : Fin (m + 1) → ℝ :=
  Fin.cons (1 - ∑ k : Fin m, b.repr w k.succ) fun k => b.repr w k.succ

/-- The open cylinder `(0, 1) ×` open simplex. -/
def cylInt : Set V := {w | (0 < b.repr w 0 ∧ b.repr w 0 < 1) ∧ ∀ i, 0 < fbary b w i}

/-- The straight homotopy from `f₀` to `f₁` in the coordinates of the cylinder. -/
def cylMap (f₀ f₁ : (Fin (m + 1) → ℝ) → V) (w : V) : V :=
  (1 - b.repr w 0) • f₀ (fbary b w) + b.repr w 0 • f₁ (fbary b w)

/-- The degree at `0` of the straight homotopy from `f₀` to `f₁` on the open cylinder. -/
def cylDeg [FiniteDimensional ℝ V] (f₀ f₁ : (Fin (m + 1) → ℝ) → V) : ℤ :=
  brouwerDegree (cylMap b f₀ f₁) (cylInt b) 0

@[simp] theorem fbary_zero (w : V) : fbary b w 0 = 1 - ∑ k : Fin m, b.repr w k.succ := rfl

@[simp] theorem fbary_succ (w : V) (k : Fin m) : fbary b w k.succ = b.repr w k.succ := rfl

theorem sum_fbary (w : V) : ∑ i, fbary b w i = 1 := by
  rw [Fin.sum_univ_succ]
  simp

section Topology

variable [FiniteDimensional ℝ V]

theorem continuous_repr (i : Fin (m + 1)) : Continuous fun w => b.repr w i :=
  (b.coord i).continuous_of_finiteDimensional

theorem continuous_fbary : Continuous (fbary b) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact continuous_const.sub (continuous_finsetSum _ fun k _ => continuous_repr b _)
  | succ i => exact continuous_repr b _

theorem isOpen_cylInt : IsOpen (cylInt b) := by
  have h : IsOpen {w : V | ∀ i, 0 < fbary b w i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp (continuous_fbary b))
  exact ((isOpen_lt continuous_const (continuous_repr b 0)).inter
    (isOpen_lt (continuous_repr b 0) continuous_const)).inter h

theorem closure_cylInt_subset : closure (cylInt b) ⊆
    {w | b.repr w 0 ∈ Icc (0 : ℝ) 1 ∧ fbary b w ∈ simplex (Fin (m + 1))} := by
  refine closure_minimal (fun w hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, fun i => (hw.2 i).le,
    sum_fbary b w⟩) ?_
  exact (isClosed_Icc.preimage (continuous_repr b 0)).inter
    ((closed_simplex (Fin (m + 1))).preimage (continuous_fbary b))

omit [FiniteDimensional ℝ V] in
theorem isBounded_cylInt : Bornology.IsBounded (cylInt b) := by
  have h : cylInt b ⊆ b.equivFunL.symm '' Icc 0 1 := by
    intro w hw
    refine ⟨b.equivFunL w, ?_, by simp⟩
    have hle : ∀ i, b.repr w i ∈ Icc (0 : ℝ) 1 := by
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨hw.1.1.le, hw.1.2.le⟩
      | succ i =>
        have hs := sum_fbary b w
        rw [← Finset.add_sum_erase _ _ (mem_univ i.succ)] at hs
        have h0 : 0 ≤ ∑ j ∈ univ.erase i.succ, fbary b w j :=
          Finset.sum_nonneg fun j _ => (hw.2 j).le
        have := hw.2 i.succ
        rw [fbary_succ] at hs this
        exact ⟨this.le, by linarith⟩
    exact ⟨fun i => by simpa using (hle i).1, fun i => by simpa using (hle i).2⟩
  exact ((isCompact_Icc.image b.equivFunL.symm.continuous).isBounded).subset h

theorem continuousOn_cylMap {f₀ f₁ : (Fin (m + 1) → ℝ) → V}
    (h₀ : ContinuousOn f₀ (simplex (Fin (m + 1))))
    (h₁ : ContinuousOn f₁ (simplex (Fin (m + 1)))) :
    ContinuousOn (cylMap b f₀ f₁) {w | fbary b w ∈ simplex (Fin (m + 1))} := by
  have ht := (continuous_repr b 0).continuousOn (s := {w | fbary b w ∈ simplex (Fin (m + 1))})
  have hm : MapsTo (fbary b) {w | fbary b w ∈ simplex (Fin (m + 1))}
    (simplex (Fin (m + 1))) := fun w hw => hw
  exact ((continuousOn_const.sub ht).smul (h₀.comp (continuous_fbary b).continuousOn hm)).add
    (ht.smul (h₁.comp (continuous_fbary b).continuousOn hm))

/-- If the segments from `f₀` to `f₁` avoid `0`, the degree on the cylinder is `0`. -/
theorem cylDeg_eq_zero {f₀ f₁ : (Fin (m + 1) → ℝ) → V}
    (h : ∀ μ ∈ simplex (Fin (m + 1)), ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f₀ μ + t • f₁ μ ≠ 0) :
    cylDeg b f₀ f₁ = 0 :=
  brouwerDegree_eq_zero_of_forall_ne fun w hw =>
    h _ ⟨fun i => (hw.2 i).le, sum_fbary b w⟩ _ ⟨hw.1.1.le, hw.1.2.le⟩

/-- A linear automorphism of the target multiplies the degree by the sign of its determinant. -/
theorem cylDeg_comp_linear (T : V ≃L[ℝ] V) {f₀ f₁ f₀' f₁' : (Fin (m + 1) → ℝ) → V}
    (h₀ : ∀ μ ∈ simplex (Fin (m + 1)), f₀' μ = T (f₀ μ))
    (h₁ : ∀ μ ∈ simplex (Fin (m + 1)), f₁' μ = T (f₁ μ)) :
    cylDeg b f₀' f₁' = SignType.sign (T : V →L[ℝ] V).det * cylDeg b f₀ f₁ := by
  rw [cylDeg, cylDeg, ← brouwerDegree_linear_comp]
  refine brouwerDegree_congr_on fun w hw => ?_
  have hμ : fbary b w ∈ simplex (Fin (m + 1)) := ⟨fun i => (hw.2 i).le, sum_fbary b w⟩
  simp [cylMap, h₀ _ hμ, h₁ _ hμ]

end Topology

/-! ## Permutations of the vertices -/

section Permutation

variable (π : Equiv.Perm (Fin (m + 1)))

/-- The vertices of the facet of the cylinder at the first coordinate `0`. -/
def facetVtx : Fin (m + 1) → V := Fin.cons 0 fun k : Fin m => b k.succ

/-- The linear part of the affine map of the cylinder that permutes the coordinates `fbary`. -/
def permLin : V →ₗ[ℝ] V :=
  b.constr ℝ (Fin.cons (b 0) fun k : Fin m =>
    facetVtx b (π.symm k.succ) - facetVtx b (π.symm 0))

theorem det_permLin : LinearMap.det (permLin b π) = (Equiv.Perm.sign π : ℝ) := by
  have h1 : LinearMap.det (permLin b π) = b.det (permLin b π ∘ b) := by
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  have h2 : permLin b π ∘ b = Fin.cons (b 0) fun k : Fin m =>
      (facetVtx b ∘ π.symm) k.succ - (facetVtx b ∘ π.symm) 0 := by
    funext i
    exact b.constr_basis ℝ _ i
  have h3 : rdet b (b 0) (facetVtx b) = -1 := by
    rw [rdet_eq_det]
    have : (Fin.cons (b 0) fun k : Fin m => facetVtx b k.succ - facetVtx b 0 :
        Fin (m + 1) → V) = b := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ k => simp [facetVtx]
    rw [this, Module.Basis.det_self]
  have h4 := rdet_eq_det b (b 0) (facetVtx b ∘ π.symm)
  rw [rdet_comp_perm, h3, Equiv.Perm.sign_symm] at h4
  rw [h1, h2]
  linarith

theorem permLin_add_eq (w : V) : permLin b π w + facetVtx b (π.symm 0) =
    b.repr w 0 • b 0 + ∑ k : Fin m, fbary b w (π k.succ) • b k.succ := by
  have h : ∑ k : Fin m, fbary b w (π k.succ) • b k.succ =
      ∑ i, fbary b w i • facetVtx b (π.symm i) := by
    rw [← Equiv.sum_comp π, Fin.sum_univ_succ]
    simp [facetVtx]
  rw [h, permLin, Module.Basis.constr_apply_fintype, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Module.Basis.equivFun_apply, Fin.cons_zero, Fin.cons_succ, fbary_zero, fbary_succ,
    smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
  abel

theorem repr_permLin_add_zero (w : V) :
    b.repr (permLin b π w + facetVtx b (π.symm 0)) 0 = b.repr w 0 := by
  rw [permLin_add_eq]
  simp

theorem fbary_permLin_add (w : V) :
    fbary b (permLin b π w + facetVtx b (π.symm 0)) = fbary b w ∘ π := by
  have h : ∀ k : Fin m, b.repr (permLin b π w + facetVtx b (π.symm 0)) k.succ =
      fbary b w (π k.succ) := by
    intro k
    rw [permLin_add_eq]
    simp [Finsupp.single_apply]
  funext i
  cases i using Fin.cases with
  | zero =>
    have h1 := (Equiv.sum_comp π (fbary b w)).trans (sum_fbary b w)
    rw [Fin.sum_univ_succ] at h1
    simp only [fbary_zero, h, Function.comp_apply]
    linarith
  | succ k => exact h k

/-- A permutation of the vertices of the facet multiplies the degree on the cylinder by its
sign. -/
theorem cylDeg_comp_perm [FiniteDimensional ℝ V] (f₀ f₁ : (Fin (m + 1) → ℝ) → V) :
    cylDeg b (fun μ => f₀ (μ ∘ π)) (fun μ => f₁ (μ ∘ π)) =
      (Equiv.Perm.sign π : ℤ) * cylDeg b f₀ f₁ := by
  have hdet : LinearMap.det (permLin b π) ≠ 0 := by
    rw [det_permLin]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  let T : V ≃L[ℝ] V := (LinearMap.equivOfDetNeZero (permLin b π) hdet).toContinuousLinearEquiv
  have hT : ∀ w, T w = permLin b π w := fun w => rfl
  have hsign : (SignType.sign (T : V →L[ℝ] V).det : ℤ) = (Equiv.Perm.sign π : ℤ) := by
    have h : (T : V →L[ℝ] V).det = (Equiv.Perm.sign π : ℝ) := (det_permLin b π ▸ rfl)
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · simp [h]
    · simp [h]
  have himg : (fun w => T w + facetVtx b (π.symm 0)) '' cylInt b = cylInt b := by
    have hmem : ∀ w, T w + facetVtx b (π.symm 0) ∈ cylInt b ↔ w ∈ cylInt b := by
      intro w
      simp only [cylInt, Set.mem_ofPred_eq, hT, repr_permLin_add_zero, fbary_permLin_add,
        Function.comp_apply]
      exact and_congr_right fun _ => π.forall_congr_right (q := fun i => 0 < fbary b w i)
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hmem v).2 hv
    · intro hw
      have h : T (T.symm (w - facetVtx b (π.symm 0))) + facetVtx b (π.symm 0) = w := by
        rw [T.apply_symm_apply, sub_add_cancel]
      exact ⟨_, (hmem _).1 (h.symm ▸ hw), h⟩
  have h := brouwerDegree_comp_affineEquiv T (facetVtx b (π.symm 0)) (cylMap b f₀ f₁) (cylInt b)
  rw [himg, hsign] at h
  rw [cylDeg, cylDeg, ← h]
  refine brouwerDegree_congr_on fun w _ => ?_
  simp only [cylMap, hT, repr_permLin_add_zero, fbary_permLin_add]

end Permutation

/-! ## The affine map of a collar -/

/-- The vertices of the image of the standard simplex under the affine map that sends the point
with coordinates `β` to the point of the cylinder over the facet opposite to `j` with first
coordinate `ε⁻¹ βⱼ` and the coordinates `βᵢ`, where `βⱼ` is added to the first of them. -/
def collarVtx (j : Fin (m + 2)) (ε : ℝ) : Fin (m + 2) → V :=
  j.insertNth (ε⁻¹ • b 0) (facetVtx b)

/-- The affine map of a collar. -/
def collarAff (j : Fin (m + 2)) (ε : ℝ) (v : V) : V :=
  ∑ i, bary b v i • collarVtx b j ε i

theorem collarAff_eq (j : Fin (m + 2)) (ε : ℝ) (v : V) :
    collarAff b j ε v = (ε⁻¹ * bary b v j) • b 0 +
      ∑ k : Fin m, bary b v (j.succAbove k.succ) • b k.succ := by
  rw [collarAff, Fin.sum_univ_succAbove _ j, Fin.sum_univ_succ]
  simp [collarVtx, facetVtx, smul_smul, mul_comm]

theorem repr_collarAff_zero (j : Fin (m + 2)) (ε : ℝ) (v : V) :
    b.repr (collarAff b j ε v) 0 = ε⁻¹ * bary b v j := by
  rw [collarAff_eq]
  simp

theorem repr_collarAff_succ (j : Fin (m + 2)) (ε : ℝ) (v : V) (k : Fin m) :
    b.repr (collarAff b j ε v) k.succ = bary b v (j.succAbove k.succ) := by
  rw [collarAff_eq]
  simp [Finsupp.single_apply]

theorem fbary_collarAff_zero (j : Fin (m + 2)) (ε : ℝ) (v : V) :
    fbary b (collarAff b j ε v) 0 = bary b v (j.succAbove 0) + bary b v j := by
  have h := sum_bary b v
  rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succ] at h
  simp only [fbary_zero, repr_collarAff_succ]
  linarith

theorem fbary_collarAff_succ (j : Fin (m + 2)) (ε : ℝ) (v : V) (k : Fin m) :
    fbary b (collarAff b j ε v) k.succ = bary b v (j.succAbove k.succ) := by
  rw [fbary_succ, repr_collarAff_succ]

/-- The orientation of the affine map of a collar is `(-1)ʲ · (-ε⁻¹)`. -/
theorem hdet_collarVtx (j : Fin (m + 2)) (ε : ℝ) :
    hdet b (collarVtx b j ε) = (-1) ^ (j : ℕ) * -ε⁻¹ := by
  rw [collarVtx, facetVtx, hdet_insertNth, hdet_eq_det, Module.Basis.det_apply]
  congr 1
  have hent : ∀ i k, b.toMatrix (fun i => (Fin.cons (ε⁻¹ • b 0)
      (Fin.cons 0 fun k : Fin m => b k.succ) : Fin (m + 2) → V) i.succ -
        (Fin.cons (ε⁻¹ • b 0) (Fin.cons 0 fun k : Fin m => b k.succ) : Fin (m + 2) → V) 0) i k =
      (if i = k ∧ k ≠ 0 then 1 else 0) - if i = 0 then ε⁻¹ else 0 := by
    intro i k
    cases k using Fin.cases with
    | zero => simp [Module.Basis.toMatrix_apply, Finsupp.single_apply, eq_comm]
    | succ k => simp [Module.Basis.toMatrix_apply, Finsupp.single_apply, eq_comm]
  rw [Matrix.det_of_isUpperTriangular, Fin.prod_univ_succ]
  · simp only [hent]
    simp
  · intro i k hik
    have hik' : k < i := hik
    rw [hent, ite_eq_right (by rintro ⟨rfl, -⟩; exact lt_irrefl _ hik'),
      ite_eq_right (by rintro rfl; exact absurd hik' (Fin.not_lt_zero _)), sub_zero]

/-- The linear part of the affine map of a collar. -/
def collarLin [FiniteDimensional ℝ V] (j : Fin (m + 2)) {ε : ℝ} (hε : ε ≠ 0) : V ≃L[ℝ] V :=
  (LinearMap.equivOfDetNeZero (linPart b (collarVtx b j ε)) (by
    rw [det_linPart, hdet_collarVtx]
    simp [hε])).toContinuousLinearEquiv

theorem collarAff_eq_collarLin [FiniteDimensional ℝ V] (j : Fin (m + 2)) {ε : ℝ} (hε : ε ≠ 0)
    (v : V) : collarAff b j ε v = collarLin b j hε v +
      ∑ i, (1 / ((m : ℝ) + 2)) • collarVtx b j ε i := by
  have h := sum_bary_smul_eq b (collarVtx b j ε) v
  rw [collarAff, h, add_comm, ← linPart_apply b]
  rfl

theorem sign_det_collarLin [FiniteDimensional ℝ V] (j : Fin (m + 2)) {ε : ℝ} (hε : 0 < ε) :
    (SignType.sign (collarLin b j hε.ne' : V →L[ℝ] V).det : ℤ) = -(-1) ^ (j : ℕ) := by
  have h : (collarLin b j hε.ne' : V →L[ℝ] V).det = (-1) ^ (j : ℕ) * -ε⁻¹ := by
    rw [← hdet_collarVtx b, ← det_linPart]
    rfl
  have h1 : SignType.sign (-ε⁻¹) = -1 := by
    rw [Left.sign_neg, sign_pos (inv_pos.2 hε)]
  rw [h, sign_mul, h1]
  rcases neg_one_pow_eq_or ℝ (j : ℕ) with h2 | h2 <;>
    rcases neg_one_pow_eq_or ℤ (j : ℕ) with h3 | h3 <;> rw [h2, h3]
  · simp
  · exfalso
    rcases Nat.even_or_odd (j : ℕ) with h4 | h4
    · rw [h4.neg_one_pow] at h3; norm_num at h3
    · rw [h4.neg_one_pow] at h2; norm_num at h2
  · exfalso
    rcases Nat.even_or_odd (j : ℕ) with h4 | h4
    · rw [h4.neg_one_pow] at h2; norm_num at h2
    · rw [h4.neg_one_pow] at h3; norm_num at h3
  · simp

theorem collarAff_surjective [FiniteDimensional ℝ V] (j : Fin (m + 2)) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Surjective (collarAff b j ε) := by
  intro w
  refine ⟨(collarLin b j hε).symm (w - ∑ i, (1 / ((m : ℝ) + 2)) • collarVtx b j ε i), ?_⟩
  rw [collarAff_eq_collarLin b j hε, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]

/-! ## The collar regions -/

/-- The collar region of the facet opposite to `j`: the `j`-th coordinate is less than `ε`, the
others are larger than `δ`. -/
def collarReg (j : Fin (m + 2)) (ε δ : ℝ) : Set V :=
  {v | (0 < bary b v j ∧ bary b v j < ε) ∧ ∀ i, i ≠ j → δ < bary b v i}

/-- The image of the collar region in the cylinder. -/
def collarImg (ε δ : ℝ) : Set V :=
  {w | (0 < b.repr w 0 ∧ b.repr w 0 < 1) ∧ δ + ε * b.repr w 0 < fbary b w 0 ∧
    ∀ k : Fin m, δ < fbary b w k.succ}

theorem collarAff_mem_iff (j : Fin (m + 2)) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (v : V) :
    collarAff b j ε v ∈ collarImg b ε δ ↔ v ∈ collarReg b j ε δ := by
  simp only [collarImg, collarReg, Set.mem_ofPred_eq, repr_collarAff_zero, fbary_collarAff_zero,
    fbary_collarAff_succ, mul_inv_cancel_left₀ hε.ne', add_lt_add_iff_right]
  refine and_congr (and_congr ?_ ?_) ⟨fun h i hi => ?_, fun h => ⟨?_, fun k => ?_⟩⟩
  · exact mul_pos_iff_of_pos_left (inv_pos.2 hε)
  · rw [inv_mul_lt_one₀ hε]
  · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
    cases i' using Fin.cases with
    | zero => exact h.1
    | succ k => exact h.2 k
  · exact h _ (Fin.succAbove_ne _ _)
  · exact h _ (Fin.succAbove_ne _ _)

theorem image_collarReg [FiniteDimensional ℝ V] (j : Fin (m + 2)) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :
    collarAff b j ε '' collarReg b j ε δ = collarImg b ε δ := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (collarAff_mem_iff b j hε δ v).2 hv
  · intro hw
    obtain ⟨v, rfl⟩ := collarAff_surjective b j hε.ne' w
    exact ⟨v, (collarAff_mem_iff b j hε δ v).1 hw, rfl⟩

theorem isOpen_collarReg [FiniteDimensional ℝ V] (j : Fin (m + 2)) (ε δ : ℝ) :
    IsOpen (collarReg b j ε δ) := by
  have h : IsOpen {v : V | ∀ i, i ≠ j → δ < bary b v i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (continuous_bary b i)
  exact ((isOpen_lt continuous_const (continuous_bary b j)).inter
    (isOpen_lt (continuous_bary b j) continuous_const)).inter h

theorem isOpen_collarImg [FiniteDimensional ℝ V] (ε δ : ℝ) : IsOpen (collarImg b ε δ) := by
  have h : IsOpen {w : V | ∀ k : Fin m, δ < fbary b w k.succ} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const ((continuous_apply _).comp (continuous_fbary b))
  exact ((isOpen_lt continuous_const (continuous_repr b 0)).inter
    (isOpen_lt (continuous_repr b 0) continuous_const)).inter
    ((isOpen_lt (continuous_const.add (continuous_const.mul (continuous_repr b 0)))
      ((continuous_apply 0).comp (continuous_fbary b))).inter h)

theorem closure_collarReg_subset [FiniteDimensional ℝ V] (j : Fin (m + 2)) (ε δ : ℝ) :
    closure (collarReg b j ε δ) ⊆
      {v | bary b v j ∈ Icc 0 ε ∧ ∀ i, i ≠ j → δ ≤ bary b v i} := by
  refine closure_minimal (fun v hv => ⟨⟨hv.1.1.le, hv.1.2.le⟩, fun i hi => (hv.2 i hi).le⟩) ?_
  have h : IsClosed {v : V | ∀ i, i ≠ j → δ ≤ bary b v i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_bary b i)
  exact (isClosed_Icc.preimage (continuous_bary b j)).inter h

/-! ## The collar function -/

/-- The collar function `min (1, minᵢ βᵢ / ε)`. -/
def collarFn {k : ℕ} (ε : ℝ) (β : Fin (k + 1) → ℝ) : ℝ :=
  min 1 (ε⁻¹ * univ.inf' univ_nonempty β)

theorem continuous_collarFn {k : ℕ} (ε : ℝ) : Continuous (collarFn (k := k) ε) :=
  continuous_const.min (continuous_const.mul
    (Continuous.finset_inf'_apply univ_nonempty fun i _ => continuous_apply i))

theorem collarFn_of_le {k : ℕ} {ε : ℝ} (hε : 0 < ε) {β : Fin (k + 1) → ℝ} {j : Fin (k + 1)}
    (hj : β j ≤ ε) (h : ∀ i, β j ≤ β i) : collarFn ε β = ε⁻¹ * β j := by
  have h1 : univ.inf' univ_nonempty β = β j :=
    le_antisymm (inf'_le _ (mem_univ j)) (le_inf' _ _ fun i _ => h i)
  rw [collarFn, h1, min_eq_right ((inv_mul_le_one₀ hε).2 hj)]

theorem collarFn_of_ge {k : ℕ} {ε : ℝ} (hε : 0 < ε) {β : Fin (k + 1) → ℝ}
    (h : ∀ i, ε ≤ β i) : collarFn ε β = 1 :=
  min_eq_left ((one_le_inv_mul₀ hε).2 (le_inf' _ _ fun i _ => h i))

/-! ## The collar identity -/

section Identity

variable {φ γ : (Fin (m + 2) → ℝ) → V}

omit b in
private theorem exists_collar_const (hφ : ContinuousOn φ (simplex (Fin (m + 2))))
    (hγ : ContinuousOn γ (simplex (Fin (m + 2)))) (hγ0 : ∀ β ∈ simplex (Fin (m + 2)), γ β ≠ 0)
    (h2 : ∀ β ∈ simplex (Fin (m + 2)), ∀ i j, i ≠ j → β i = 0 → β j = 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • φ β + t • γ β ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (∀ β ∈ simplex (Fin (m + 2)), r ≤ ‖γ β‖) ∧
      ∀ β ∈ simplex (Fin (m + 2)), ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → β i ≤ r → β j ≤ r →
        r ≤ ‖(1 - t) • φ β + t • γ β‖ := by
  obtain ⟨r₀, hr₀, h₀⟩ := (compact_simplex (Fin (m + 2))).exists_forall_le' hγ.norm
    fun β hβ => norm_pos_iff.2 (hγ0 β hβ)
  have hpair : ∀ p : Fin (m + 2) × Fin (m + 2), ∀ᶠ r in 𝓝[>] (0 : ℝ), p.1 ≠ p.2 →
      ∀ β ∈ simplex (Fin (m + 2)), ∀ t ∈ Icc (0 : ℝ) 1, β p.1 ≤ r → β p.2 ≤ r →
        r ≤ ‖(1 - t) • φ β + t • γ β‖ := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun r h => absurd hij h
    have hH : ContinuousOn (fun p : ℝ × (Fin (m + 2) → ℝ) => (1 - p.1) • φ p.2 + p.1 • γ p.2)
        (Icc (0 : ℝ) 1 ×ˢ simplex (Fin (m + 2))) :=
      ((continuousOn_const.sub continuousOn_fst).smul
        (hφ.comp continuousOn_snd mapsTo_snd_prod)).add
        (continuousOn_fst.smul (hγ.comp continuousOn_snd mapsTo_snd_prod))
    obtain ⟨r, hr, h⟩ := (isCompact_Icc.prod (compact_simplex (Fin (m + 2)))).exists_forall_le'
      (f := fun p : ℝ × (Fin (m + 2) → ℝ) =>
        max ‖(1 - p.1) • φ p.2 + p.1 • γ p.2‖ (max (p.2 i) (p.2 j))) (a := 0)
      (hH.norm.sup (((continuous_apply i).comp continuous_snd).max
        ((continuous_apply j).comp continuous_snd)).continuousOn) (by
        rintro ⟨t, β⟩ ⟨ht, hβ⟩
        rcases (hβ.1 i).eq_or_lt with hi | hi
        · rcases (hβ.1 j).eq_or_lt with hj | hj
          · exact lt_max_of_lt_left (norm_pos_iff.2 (h2 β hβ i j hij hi.symm hj.symm t ht))
          · exact lt_max_of_lt_right (lt_max_of_lt_right hj)
        · exact lt_max_of_lt_right (lt_max_of_lt_left hi))
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs _ β hβ t ht hi hj
    have h3 := h (t, β) ⟨ht, hβ⟩
    rcases le_max_iff.1 h3 with h4 | h4
    · exact hs.2.le.trans h4
    · rcases le_max_iff.1 h4 with h5 | h5
      · exact absurd (h5.trans hi) (not_le.2 hs.2)
      · exact absurd (h5.trans hj) (not_le.2 hs.2)
  have hIoo : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 r₀ := Ioo_mem_nhdsGT hr₀
  obtain ⟨r, h1, h3⟩ := ((Filter.eventually_all.2 hpair).and hIoo).exists
  exact ⟨r, h3.1, fun β hβ => h3.2.le.trans (h₀ β hβ), fun β hβ t ht i j hij hi hj =>
    h1 (i, j) hij β hβ t ht hi hj⟩

theorem insertNth_mem_simplex {k : ℕ} (j : Fin (k + 1)) {μ : Fin k → ℝ}
    (hμ : μ ∈ simplex (Fin k)) : (j.insertNth 0 μ : Fin (k + 1) → ℝ) ∈ simplex (Fin (k + 1)) := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i = j
    · subst hi; simp
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
      simpa using hμ.1 i'
  · rw [Fin.sum_univ_succAbove _ j]
    simpa using hμ.2

theorem continuous_insertNth_zero {k : ℕ} (j : Fin (k + 1)) :
    Continuous fun μ : Fin k → ℝ => (j.insertNth 0 μ : Fin (k + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = j
  · subst hi; simpa using continuous_const
  · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
    simpa using continuous_apply i'

/-- **The collar identity.** The degree of `φ` on the open simplex is the alternating sum over the
facets of `-1` times the degree of the straight homotopy from `φ` to `γ`, if `φ` has no zeros on
the boundary, `γ` has none, and the homotopy has none on the faces of codimension two. -/
theorem brouwerDegree_eq_sum_cylDeg [FiniteDimensional ℝ V]
    (hφ : ContinuousOn φ (simplex (Fin (m + 2)))) (hγ : ContinuousOn γ (simplex (Fin (m + 2))))
    (hφ0 : ∀ β ∈ simplex (Fin (m + 2)), (∃ i, β i = 0) → φ β ≠ 0)
    (hγ0 : ∀ β ∈ simplex (Fin (m + 2)), γ β ≠ 0)
    (h2 : ∀ β ∈ simplex (Fin (m + 2)), ∀ i j, i ≠ j → β i = 0 → β j = 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • φ β + t • γ β ≠ 0) :
    brouwerDegree (fun v => φ (bary b v)) (simplexInt b) 0 =
      ∑ j : Fin (m + 2), (-1) ^ (j : ℕ) *
        -cylDeg b (fun μ => φ (j.insertNth 0 μ)) (fun μ => γ (j.insertNth 0 μ)) := by
  obtain ⟨r, hr, hrγ, hrH⟩ := exists_collar_const hφ hγ hγ0 h2
  obtain ⟨e₁, he₁, hu₁⟩ := Metric.uniformContinuousOn_iff.1
    ((compact_simplex (Fin (m + 2))).uniformContinuousOn_of_continuous hφ) r hr
  obtain ⟨e₂, he₂, hu₂⟩ := Metric.uniformContinuousOn_iff.1
    ((compact_simplex (Fin (m + 2))).uniformContinuousOn_of_continuous hγ) r hr
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min (half_pos hr) (lt_min he₁ he₂))
  rw [lt_min_iff, lt_min_iff] at hεlt
  obtain ⟨hεr, hεe₁, hεe₂⟩ := hεlt
  set δ : ℝ := r / 2 with hδ
  have hδr : δ < r := by linarith
  have hS : ∀ v ∈ closure (simplexInt b), bary b v ∈ simplex (Fin (m + 2)) := fun v hv =>
    ⟨closure_simplexInt_subset b hv, sum_bary b v⟩
  have hbc : Continuous (bary b) := continuous_pi fun i => continuous_bary b i
  -- the collar map
  let F : V → V := fun v => (1 - collarFn ε (bary b v)) • φ (bary b v) +
    collarFn ε (bary b v) • γ (bary b v)
  have hφc : ContinuousOn (fun v => φ (bary b v)) (closure (simplexInt b)) :=
    hφ.comp hbc.continuousOn hS
  have hγc : ContinuousOn (fun v => γ (bary b v)) (closure (simplexInt b)) :=
    hγ.comp hbc.continuousOn hS
  have hτc : Continuous fun v => collarFn ε (bary b v) := (continuous_collarFn ε).comp hbc
  have hF : ContinuousOn F (closure (simplexInt b)) :=
    ((continuous_const.sub hτc).continuousOn.smul hφc).add (hτc.continuousOn.smul hγc)
  -- on the boundary it is `φ`
  have hfr : ∀ v ∈ frontier (simplexInt b), F v = φ (bary b v) ∧ φ (bary b v) ≠ 0 := by
    intro v hv
    obtain ⟨h0, i, hi⟩ := frontier_simplexInt_subset b hv
    refine ⟨?_, hφ0 _ ⟨h0, sum_bary b v⟩ ⟨i, hi⟩⟩
    have : collarFn ε (bary b v) = 0 := by
      rw [collarFn_of_le hε (j := i) (by rw [hi]; exact hε.le) fun k => by rw [hi]; exact h0 k, hi,
        mul_zero]
    simp only [F, this, sub_zero, one_smul, zero_smul, add_zero]
  have hstep1 : brouwerDegree (fun v => φ (bary b v)) (simplexInt b) 0 =
      brouwerDegree F (simplexInt b) 0 := by
    refine brouwerDegree_eq_of_norm_sub_lt (isOpen_simplexInt b) (isBounded_simplexInt b) hφc hF
      fun v hv => ?_
    rw [(hfr v hv).1, sub_self, norm_zero, sub_zero]
    exact norm_pos_iff.2 (hfr v hv).2
  have hregsub : ∀ j, collarReg b j ε δ ⊆ simplexInt b := by
    intro j v hv i
    by_cases hi : i = j
    · subst hi; exact hv.1.1
    · exact (half_pos hr).trans (hv.2 i hi)
  have hstep2 : brouwerDegree F (simplexInt b) 0 =
      ∑ j, brouwerDegree F (collarReg b j ε δ) 0 := by
    refine Hyperoctahedral.brouwerDegree_eq_sum (isOpen_simplexInt b)
      (fun j => isOpen_collarReg b j ε δ) hregsub (hF.mono subset_closure) ?_ ?_ ?_
    · refine isCompact_zeros_of_notMem_image_frontier (isOpen_simplexInt b)
        (isBounded_simplexInt b) hF ?_
      rintro ⟨v, hv, h0⟩
      exact (hfr v hv).2 ((hfr v hv).1 ▸ h0)
    · intro v hv h0
      obtain ⟨j, -, hj⟩ := exists_min_image univ (bary b v) univ_nonempty
      have hβ : bary b v ∈ simplex (Fin (m + 2)) := ⟨fun i => (hv i).le, sum_bary b v⟩
      have hjε : bary b v j < ε := by
        by_contra hcon
        have h1 : collarFn ε (bary b v) = 1 :=
          collarFn_of_ge hε fun i => (not_lt.1 hcon).trans (hj i (mem_univ i))
        simp only [F, h1, sub_self, zero_smul, zero_add, one_smul] at h0
        exact hγ0 _ hβ h0
      refine ⟨j, ⟨hv j, hjε⟩, fun i hi => ?_⟩
      by_contra hcon
      have h1 := collarFn_of_le hε hjε.le fun i => hj i (mem_univ i)
      have h3 := hrH _ hβ (collarFn ε (bary b v)) (by
        rw [h1]
        exact ⟨mul_nonneg (inv_pos.2 hε).le (hv j).le, (inv_mul_le_one₀ hε).2 hjε.le⟩) i j hi
        (by linarith [not_lt.1 hcon]) (by linarith)
      change r ≤ ‖F v‖ at h3
      rw [h0, norm_zero] at h3
      exact absurd h3 (not_le.2 hr)
    · intro i j hij
      rw [Set.disjoint_left]
      intro v hv hv'
      linarith [hv.1.2, hv'.2 i hij]
  rw [hstep1, hstep2]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- comparison with the straight homotopy on the facet
  set f₀ : (Fin (m + 1) → ℝ) → V := fun μ => φ (j.insertNth 0 μ) with hf₀
  set f₁ : (Fin (m + 1) → ℝ) → V := fun μ => γ (j.insertNth 0 μ) with hf₁
  have hf₀c : ContinuousOn f₀ (simplex (Fin (m + 1))) :=
    hφ.comp (continuous_insertNth_zero j).continuousOn fun μ hμ => insertNth_mem_simplex j hμ
  have hf₁c : ContinuousOn f₁ (simplex (Fin (m + 1))) :=
    hγ.comp (continuous_insertNth_zero j).continuousOn fun μ hμ => insertNth_mem_simplex j hμ
  have hcl : ∀ v ∈ closure (collarReg b j ε δ), bary b v ∈ simplex (Fin (m + 2)) := fun v hv =>
    hS v (closure_mono (hregsub j) hv)
  have hfb : ∀ v, bary b v ∈ simplex (Fin (m + 2)) →
      fbary b (collarAff b j ε v) ∈ simplex (Fin (m + 1)) := by
    intro v hv
    refine ⟨fun i => ?_, sum_fbary b _⟩
    cases i using Fin.cases with
    | zero => rw [fbary_collarAff_zero]; exact add_nonneg (hv.1 _) (hv.1 _)
    | succ k => rw [fbary_collarAff_succ]; exact hv.1 _
  have hAc : Continuous (collarAff b j ε) := by
    have : collarAff b j ε = fun v => collarLin b j hε.ne' v +
        ∑ i, (1 / ((m : ℝ) + 2)) • collarVtx b j ε i :=
      funext fun v => collarAff_eq_collarLin b j hε.ne' v
    rw [this]
    exact (collarLin b j hε.ne').continuous.add continuous_const
  have hdist : ∀ v, bary b v ∈ simplex (Fin (m + 2)) →
      dist (j.insertNth 0 (fbary b (collarAff b j ε v)) : Fin (m + 2) → ℝ) (bary b v) ≤
        bary b v j := by
    intro v hv
    refine (dist_pi_le_iff (hv.1 j)).2 fun i => ?_
    by_cases hi : i = j
    · subst hi
      rw [Fin.insertNth_apply_same, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hv.1 _)]
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
      rw [Fin.insertNth_apply_succAbove]
      cases i' using Fin.cases with
      | zero =>
        rw [fbary_collarAff_zero, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (hv.1 _)]
      | succ k => rw [fbary_collarAff_succ, dist_self]; exact hv.1 _
  have hstep3 : brouwerDegree F (collarReg b j ε δ) 0 =
      brouwerDegree (fun v => cylMap b f₀ f₁ (collarAff b j ε v)) (collarReg b j ε δ) 0 := by
    refine brouwerDegree_eq_of_norm_sub_lt (isOpen_collarReg b j ε δ)
      ((isBounded_simplexInt b).subset (hregsub j)) (hF.mono (closure_mono (hregsub j)))
      ((continuousOn_cylMap b hf₀c hf₁c).comp hAc.continuousOn fun v hv => hfb v (hcl v hv))
      fun v hv => ?_
    have hvc : v ∈ closure (collarReg b j ε δ) := frontier_subset_closure hv
    have hβ := hcl v hvc
    obtain ⟨⟨hj0, hjε⟩, hjδ⟩ := closure_collarReg_subset b j ε δ hvc
    have hmin : ∀ i, bary b v j ≤ bary b v i := by
      intro i
      by_cases hi : i = j
      · rw [hi]
      · linarith [hjδ i hi]
    have hτ := collarFn_of_le hε hjε hmin
    have hτI : ε⁻¹ * bary b v j ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (inv_pos.2 hε).le hj0, (inv_mul_le_one₀ hε).2 hjε⟩
    have hins := insertNth_mem_simplex j (hfb v hβ)
    have hd := hdist v hβ
    set t : ℝ := ε⁻¹ * bary b v j with ht
    set β' : Fin (m + 2) → ℝ := j.insertNth 0 (fbary b (collarAff b j ε v)) with hβ'
    have hFv : F v = (1 - t) • φ (bary b v) + t • γ (bary b v) := by
      simp only [F, hτ]
    have hGv : cylMap b f₀ f₁ (collarAff b j ε v) = (1 - t) • φ β' + t • γ β' := by
      simp only [cylMap, repr_collarAff_zero, hf₀, hf₁, ht, hβ']
    rw [hFv, hGv, sub_zero]
    have hdiff : ‖(1 - t) • φ β' + t • γ β' - ((1 - t) • φ (bary b v) + t • γ (bary b v))‖ < r := by
      have h1 : dist (φ β') (φ (bary b v)) < r := hu₁ _ hins _ hβ (by linarith)
      have h3 : dist (γ β') (γ (bary b v)) < r := hu₂ _ hins _ hβ (by linarith)
      rw [dist_eq_norm] at h1 h3
      have h4 : (1 - t) • φ β' + t • γ β' - ((1 - t) • φ (bary b v) + t • γ (bary b v)) =
          (1 - t) • (φ β' - φ (bary b v)) + t • (γ β' - γ (bary b v)) := by module
      have h5 : (1 - t) • (φ β' - φ (bary b v)) + t • (γ β' - γ (bary b v)) ∈
          Metric.ball (0 : V) r :=
        convex_ball (0 : V) r (by simpa using h1) (by simpa using h3) (sub_nonneg.2 hτI.2) hτI.1
          (by ring)
      rw [h4]
      simpa using h5
    -- a boundary point of the region
    rcases hj0.eq_or_lt with h0 | h0
    · have hββ : β' = bary b v := by
        rw [← h0] at hd
        exact dist_le_zero.1 hd
      have ht0 : t = 0 := by rw [ht, ← h0, mul_zero]
      rw [hββ, sub_self, norm_zero, ht0]
      simpa using hφ0 _ hβ ⟨j, h0.symm⟩
    · refine hdiff.trans_le ?_
      rcases hjε.eq_or_lt with h1 | h1
      · have ht1 : t = 1 := by rw [ht, h1, inv_mul_cancel₀ hε.ne']
        rw [ht1]
        simpa using hrγ _ hβ
      · have hnot : ¬ ∀ i, i ≠ j → δ < bary b v i := by
          intro hall
          rw [(isOpen_collarReg b j ε δ).frontier_eq] at hv
          exact hv.2 ⟨⟨h0, h1⟩, hall⟩
        push Not at hnot
        obtain ⟨i, hi, hiδ⟩ := hnot
        exact hrH _ hβ t hτI i j hi (by linarith) (by linarith)
  have hstep4 : brouwerDegree (fun v => cylMap b f₀ f₁ (collarAff b j ε v))
      (collarReg b j ε δ) 0 =
        -(-1) ^ (j : ℕ) * brouwerDegree (cylMap b f₀ f₁) (collarImg b ε δ) 0 := by
    rw [← sign_det_collarLin b j hε, ← image_collarReg b j hε δ]
    have h := brouwerDegree_comp_affineEquiv (collarLin b j hε.ne')
      (∑ i, (1 / ((m : ℝ) + 2)) • collarVtx b j ε i) (cylMap b f₀ f₁) (collarReg b j ε δ)
    simpa only [← collarAff_eq_collarLin] using h
  have hstep5 : brouwerDegree (cylMap b f₀ f₁) (collarImg b ε δ) 0 = cylDeg b f₀ f₁ := by
    have hsub : collarImg b ε δ ⊆ cylInt b := by
      intro w hw
      refine ⟨hw.1, fun i => ?_⟩
      have hδ0 : 0 < δ := half_pos hr
      cases i using Fin.cases with
      | zero => exact (add_pos hδ0 (mul_pos hε hw.1.1)).trans hw.2.1
      | succ k => exact hδ0.trans (hw.2.2 k)
    refine brouwerDegree_subset_of_zeros_subset (isOpen_collarImg b ε δ) (isOpen_cylInt b) hsub
      (isBounded_cylInt b) ((continuousOn_cylMap b hf₀c hf₁c).mono fun w hw =>
        (closure_cylInt_subset b hw).2) fun w hw h0 => ?_
    obtain ⟨ht, hμ⟩ := closure_cylInt_subset b hw
    have hβ := insertNth_mem_simplex j hμ
    have hlarge : ∀ i, r < fbary b w i := by
      intro i
      by_contra hcon
      have h3 := hrH _ hβ _ ht (j.succAbove i) j (Fin.succAbove_ne _ _)
        (by rw [Fin.insertNth_apply_succAbove]; exact not_lt.1 hcon)
        (by rw [Fin.insertNth_apply_same]; exact hr.le)
      change r ≤ ‖cylMap b f₀ f₁ w‖ at h3
      rw [h0, norm_zero] at h3
      exact absurd h3 (not_le.2 hr)
    have ht0 : b.repr w 0 ≠ 0 := by
      intro h
      simp only [cylMap, h, sub_zero, one_smul, zero_smul, add_zero] at h0
      exact hφ0 _ hβ ⟨j, Fin.insertNth_apply_same _ _ _⟩ h0
    have ht1 : b.repr w 0 ≠ 1 := by
      intro h
      simp only [cylMap, h, sub_self, one_smul, zero_smul, zero_add] at h0
      exact hγ0 _ hβ h0
    refine ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, ?_,
      fun k => hδr.trans (hlarge _)⟩
    have := mul_le_mul_of_nonneg_left ht.2 hε.le
    linarith [hlarge 0]
  rw [hstep3, hstep4, hstep5]
  ring

end Identity

end TopComb.TopObstruction
