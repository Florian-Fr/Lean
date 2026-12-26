module

public import TopComb.SpinorBundles.Transitions
public import TopComb.SpinorBundles.Frames
public import TopComb.CliffordClasses.Bundles
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.PartitionOfUnity

/-!
# Clifford bundles from sign cocycles

Let `ξ` be a real vector bundle of rank `r` over a compact Hausdorff space `X`, and let
`M` be a graded irreducible Clifford module of `ℝʳ` in the real matrices of size `d`. Let `P ⊆ X` be
a subset such that `ξ` is trivial over `P` and the restriction from `X` to `P` is injective in
Alexander–Spanier cohomology of the degrees 1 and 2 with coefficients in `ℤ/2`. Then there is a real
Clifford bundle for `ξ` of rank `d` (`TopComb.exists_cliffordBundle_of_module`).

The fibre over `x` is the image of the isometry `J x : ℝᵈ → (ℝᵈ)ᴺ` with the components
`√(ρ_p x) • B_p x`, for a partition of unity `ρ` and adapted charts `B_p`. The isometries `J x` need
not depend continuously on `x`; the matrices `J x N (J x)ᵀ` do, for `N = 1`, the Clifford
multiplications, and the gradings.
-/

@[expose] public section

noncomputable section

open Topology Module Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace TopComb

open ZMod2 ProjectionBundle AlexanderSpanier

/-! ### Isometries built from a partition of unity -/

namespace SpinorGluing

variable {X κ : Type*} [TopologicalSpace X] [Fintype κ] [DecidableEq κ] {n N : ℕ}

/-- The matrix with the blocks `√(ρ_p) • B_p`. -/
def glue (e : Fin N ≃ Fin n × κ) (ρ : Fin n → ℝ) (B : Fin n → Matrix κ κ ℝ) :
    Matrix (Fin N) κ ℝ := .of fun k j ↦ √(ρ (e k).1) * B (e k).1 (e k).2 j

omit [DecidableEq κ] in
theorem glue_mul_mul (e : Fin N ≃ Fin n × κ) (ρ : Fin n → ℝ) (B : Fin n → Matrix κ κ ℝ)
    (C : Matrix κ κ ℝ) (k l : Fin N) : (glue e ρ B * C * (glue e ρ B)ᵀ) k l =
      √(ρ (e k).1) * √(ρ (e l).1) * (B (e k).1 * C * star (B (e l).1)) (e k).2 (e l).2 := by
  simp only [Matrix.mul_apply, transpose_apply, glue, of_apply, Finset.sum_mul, Finset.mul_sum,
    star_eq_conjTranspose, conjTranspose_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem glue_transpose_mul (e : Fin N ≃ Fin n × κ) {ρ : Fin n → ℝ} (hρ : ∀ p, 0 ≤ ρ p)
    (h1 : ∑ p, ρ p = 1) {B : Fin n → Matrix κ κ ℝ}
    (hB : ∀ p, ρ p ≠ 0 → B p ∈ unitary (Matrix κ κ ℝ)) : (glue e ρ B)ᵀ * glue e ρ B = 1 := by
  ext i j
  have h (p) : ∑ k, √(ρ p) * B p k i * (√(ρ p) * B p k j) =
      ρ p * (1 : Matrix κ κ ℝ) i j := by
    by_cases hp : ρ p = 0
    · simp [hp]
    · rw [← Unitary.star_mul_self_of_mem (hB p hp), Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_eq_conjTranspose, conjTranspose_apply, star_trivial]
      linear_combination (B p k i * B p k j) * Real.mul_self_sqrt (hρ p)
  rw [Matrix.mul_apply]
  simp only [transpose_apply, glue, of_apply]
  rw [e.sum_comp (fun z ↦ √(ρ z.1) * B z.1 z.2 i * (√(ρ z.1) * B z.1 z.2 j)),
    Fintype.sum_prod_type]
  simp only [h]
  rw [← Finset.sum_mul, h1, one_mul]

omit [DecidableEq κ] in
/-- **Continuity of the glued matrices.** If `B_p N = R_p B_p` with functions `R_p` that are
continuous on the support of `ρ_p`, and the products `B_p B_q^*` are continuous on the
intersections of the supports, then the matrices `J N Jᵀ` are continuous. -/
theorem continuous_glue {Z : Type*} [TopologicalSpace Z] (e : Fin N ≃ Fin n × κ) {π : Z → X}
    (hπ : Continuous π) {ρ : Fin n → C(X, ℝ)} {B : Fin n → X → Matrix κ κ ℝ}
    (hB : ∀ p q, ∀ x ∈ tsupport (ρ p), x ∈ tsupport (ρ q) →
      ContinuousAt (fun y ↦ B p y * star (B q y)) x)
    {C : Z → Matrix κ κ ℝ} {R : Fin n → Z → Matrix κ κ ℝ}
    (hR : ∀ p z, π z ∈ tsupport (ρ p) → ContinuousAt (R p) z)
    (hC : ∀ p z, π z ∈ tsupport (ρ p) → B p (π z) * C z = R p z * B p (π z)) :
    Continuous fun z ↦ glue e (fun p ↦ ρ p (π z)) (fun p ↦ B p (π z)) * C z *
      (glue e (fun p ↦ ρ p (π z)) fun p ↦ B p (π z))ᵀ := by
  refine continuous_matrix fun k l ↦ continuous_iff_continuousAt.2 fun z ↦ ?_
  simp only [glue_mul_mul]
  set p := (e k).1
  set q := (e l).1
  have hzero (s : Fin n) (hs : π z ∉ tsupport (ρ s)) : ∀ᶠ y in 𝓝 z, ρ s (π y) = 0 :=
    hπ.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 hs)
  by_cases hp : π z ∈ tsupport (ρ p)
  · by_cases hq : π z ∈ tsupport (ρ q)
    · have h1 : ContinuousAt (fun y ↦ R p y * (B p (π y) * star (B q (π y)))) z :=
        (hR p z hp).mul ((hB p q _ hp hq).comp (f := π) hπ.continuousAt)
      have h2 : ContinuousAt (fun y ↦ √(ρ p (π y)) * √(ρ q (π y)) *
          (R p y * (B p (π y) * star (B q (π y)))) (e k).2 (e l).2) z := by
        refine ContinuousAt.mul ?_ ?_
        · exact (((ρ p).continuous.comp hπ).sqrt.mul ((ρ q).continuous.comp hπ).sqrt).continuousAt
        · exact ((continuous_apply_apply (e k).2 (e l).2).continuousAt.comp
            (f := fun y ↦ R p y * (B p (π y) * star (B q (π y)))) h1)
      refine h2.congr (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : π y ∈ tsupport (ρ p)
      · have h3 : B p (π y) * C y * star (B q (π y)) = R p y * (B p (π y) * star (B q (π y))) := by
          rw [hC p y hy, mul_assoc]
        exact congrArg (fun D : Matrix κ κ ℝ ↦ √(ρ p (π y)) * √(ρ q (π y)) * D (e k).2 (e l).2)
          h3.symm
      · change √(ρ p (π y)) * _ * _ = √(ρ p (π y)) * _ * _
        rw [image_eq_zero_of_notMem_tsupport hy, Real.sqrt_zero, zero_mul, zero_mul, zero_mul]
    · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
      filter_upwards [hzero q hq] with y hy
      rw [hy, Real.sqrt_zero, mul_zero, zero_mul]
  · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
    filter_upwards [hzero p hp] with y hy
    rw [hy, Real.sqrt_zero, zero_mul, zero_mul]

end SpinorGluing

/-! ### The bundle -/

section Main

variable {X V κ : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype κ] [DecidableEq κ] [Nonempty κ] {r : ℕ}
  {ξ : ProjectionBundle X V}

/-- A partition of unity for a family of open sets that contain their indices. -/
theorem exists_fin_partitionOfUnity {U : X → Set X} (hU : ∀ x, IsOpen (U x)) (hx : ∀ x, x ∈ U x) :
    ∃ (n : ℕ) (p : Fin n → X) (ρ : Fin n → C(X, ℝ)), (∀ i x, 0 ≤ ρ i x) ∧ (∀ x, ∑ i, ρ i x = 1) ∧
      ∀ i, tsupport (ρ i) ⊆ U (p i) := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U fun x ↦ (hU x).mem_nhds (hx x)
  let p : Fin t.card → X := fun i ↦ (t.equivFin.symm i : X)
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate (ι := Fin t.card) (s := Set.univ)
    isClosed_univ (fun i ↦ U (p i)) (fun i ↦ hU _) fun x _ ↦ by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht.symm ▸ Set.mem_univ x : x ∈ ⋃ y ∈ t, U y)
      refine Set.mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, ?_⟩
      simpa [p] using hxy
  refine ⟨_, p, f, fun i x ↦ f.nonneg i x, fun x ↦ ?_, hf⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one (Set.mem_univ x)

/-- **Clifford bundles from an irreducible module.** Let `ξ` be a real vector bundle of rank `r`
over a compact Hausdorff space `X` that is trivial over the subset `P`, let the restriction from `X`
to `P` be injective in the cohomology of the degrees 1 and 2 with coefficients in `ℤ/2`, and let `M`
be a graded irreducible Clifford module of `ℝʳ` in the real matrices of size `d`. Then `ξ` has a
real Clifford bundle of rank `d`. -/
theorem exists_cliffordBundle_of_module
    (M : CliffordRep (EuclideanSpace ℝ (Fin r)) (Matrix κ κ ℝ)) (hr : ξ.HasRank r) {P : Set X}
    (hP₁ : Function.Injective (map (M := ZMod 2) (n := 1) (ZMod 2) (incl P)))
    (hP₂ : Function.Injective (map (M := ZMod 2) (n := 2) (ZMod 2) (incl P)))
    {T : ↥P → EuclideanSpace ℝ (Fin r) →L[ℝ] V} (hT : Continuous T)
    (hmem : ∀ (x : P) v, T x v ∈ ξ.fiber x) (hinj : ∀ x, Function.Injective (T x)) :
    ∃ (N : ℕ) (S : CliffordBundle ℝ ξ (Fin N)), S.HasRank (Fintype.card κ) := by
  -- frames of the fibres, not continuous
  choose f hf using hr.exists_isFrame
  set c : X → V →L[ℝ] Matrix κ κ ℝ := fun x ↦ M.frameMul (f x) with hcdef
  have hc (x) : M.Spans (c x) := M.spans_frameMul (hf x)
  have hcm := M.continuous_frameMul (V := V)
  -- local charts
  choose U₀ φ hU₀ hxU₀ hφc hφ using hr.exists_continuousOn_isFrame
  have hlift : ∀ p x, ∃ (B : Matrix κ κ ℝ) (d : ZMod 2), x ∈ U₀ p → B ∈ unitary (Matrix κ κ ℝ) ∧
      (∀ w, B * c x w = M.frameMul (φ p x) w * B) ∧ M.IsDeg d B := fun p x ↦ by
    by_cases hx : x ∈ U₀ p
    · obtain ⟨B, h1, h2, d, h3⟩ := M.exists_lift_frame (hf x) (hφ p x hx)
      exact ⟨B, d, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hx⟩
  choose B d hB using hlift
  have hnhds (p) : ∀ᶠ x in 𝓝 p, x ∈ U₀ p := (hU₀ p).mem_nhds (hxU₀ p)
  have hchart (p) : CliffordRep.IsChart c (fun x ↦ M.frameMul (φ p x)) (B p) p :=
    ⟨hcm.continuousAt.comp (f := φ p) (hφc p p (hxU₀ p)),
      (hnhds p).mono fun x hx ↦ (hB p x hx).1, (hnhds p).mono fun x hx ↦ (hB p x hx).2.1⟩
  have hdeg (p) : ∀ᶠ x in 𝓝 p, M.IsDeg (d p x) (B p x) :=
    (hnhds p).mono fun x hx ↦ (hB p x hx).2.2
  -- the chart over `P`
  obtain ⟨φ', hφ'c, hφ'⟩ := exists_continuous_isFrame (ξ := ξ.pullback (incl P))
    (hr.pullback (incl P)) hT hmem hinj
  choose B' hB'u hB'm d' hd' using fun x : P ↦ M.exists_lift_frame (hf x) (hφ' x)
  have hPchart (x : P) : CliffordRep.IsChart (fun x : P ↦ c x) (fun x ↦ M.frameMul (φ' x)) B' x :=
    ⟨(hcm.comp hφ'c).continuousAt, Eventually.of_forall hB'u, Eventually.of_forall hB'm⟩
  -- the signs
  obtain ⟨a, ha, ha₁, ha₂⟩ := CliffordRep.exists_connection hc hP₂
    (fun x ↦ ⟨_, _, hchart x⟩) hPchart
  obtain ⟨b, hb⟩ := CliffordRep.exists_degree hc hP₁
    (fun x ↦ ⟨_, _, hchart x, _, hdeg x⟩) hPchart hd'
  have hadapted (p) := CliffordRep.exists_isAdapted hc ha (ha₁ p) (ha₂ p)
    ((hnhds p).mono fun x hx ↦ hcm.continuousAt.comp (f := φ p) (hφc p x hx)) (hchart p) (hdeg p)
    (hb p _ _ _ (hchart p) (hdeg p))
  choose U Q t hpU hQ using hadapted
  obtain ⟨n, p, ρ, hρ0, hρ1, hρU⟩ := exists_fin_partitionOfUnity (fun x ↦ (hQ x).isOpen) hpU
  let e : Fin (Fintype.card (Fin n × κ)) ≃ Fin n × κ := (Fintype.equivFin _).symm
  let J : X → Matrix (Fin (Fintype.card (Fin n × κ))) κ ℝ := fun x ↦
    SpinorGluing.glue e (fun i ↦ ρ i x) fun i ↦ Q (p i) x
  have hJ (x) : (J x)ᵀ * J x = 1 := SpinorGluing.glue_transpose_mul e (fun i ↦ hρ0 i x) (hρ1 x)
    fun i hi ↦ (hQ (p i)).mem_unitary x (hρU i (subset_tsupport _ hi))
  have hQQ (i j : Fin n) (x : X) (hi : x ∈ tsupport (ρ i)) (hj : x ∈ tsupport (ρ j)) :
      ContinuousAt (fun y ↦ Q (p i) y * star (Q (p j) y)) x :=
    (hQ (p i)).continuousAt_transition hc (hQ (p j)) ha (hρU i hi) (hρU j hj)
  -- products of glued matrices
  have hmul (x) (C D : Matrix κ κ ℝ) :
      J x * C * (J x)ᵀ * (J x * D * (J x)ᵀ) = J x * (C * D) * (J x)ᵀ := by
    rw [Matrix.mul_assoc (J x * C), ← Matrix.mul_assoc (J x)ᵀ, ← Matrix.mul_assoc (J x)ᵀ, hJ,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (J x) C D]
  have hstar (x) {C : Matrix κ κ ℝ} (hC : star C = C) :
      (J x * C * (J x)ᵀ)ᴴ = J x * C * (J x)ᵀ := by
    rw [star_eq_conjTranspose] at hC
    rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hC, Matrix.mul_assoc]
  have hc_star (x w) : star (c x w) = c x w := M.star_gam _
  have hg_star (x) : star (sgn (b x) • M.gr) = sgn (b x) • M.gr := by
    rw [star_smul, M.star_gr, star_trivial]
  have hcl (x) (w : V) : c x w * c x w = (‖ξ.pr x w‖ ^ 2) • (1 : Matrix κ κ ℝ) := by
    rw [← (hf x).norm_adjoint]
    exact M.gam_mul_self _
  have hgg (x) : (sgn (b x) • M.gr) * (sgn (b x) • M.gr) = 1 := by
    rw [smul_mul_smul_comm, sgn_mul_self, M.gr_mul_gr, one_smul]
  have hgc (x) (w : V) : (sgn (b x) • M.gr) * c x w = -(c x w * (sgn (b x) • M.gr)) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_neg]
    exact congrArg _ (M.gr_mul_gam _)
  let S : CliffordBundle ℝ ξ (Fin (Fintype.card (Fin n × κ))) :=
    { pr := fun x ↦ J x * (1 : Matrix κ κ ℝ) * (J x)ᵀ
      gr := fun x ↦ J x * (sgn (b x) • M.gr) * (J x)ᵀ
      cl := fun x ↦
        { toFun := fun w ↦ J x * c x w * (J x)ᵀ
          map_add' := fun v w ↦ by rw [map_add, Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun s w ↦ by
            rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
      continuous_pr := SpinorGluing.continuous_glue e continuous_id hQQ
        (C := fun _ ↦ 1) (R := fun _ _ ↦ 1) (fun _ _ _ ↦ continuousAt_const)
        fun _ _ _ ↦ by rw [mul_one, one_mul]
      continuous_gr := SpinorGluing.continuous_glue e continuous_id hQQ
        (C := fun x ↦ sgn (b x) • M.gr) (R := fun i _ ↦ sgn (t (p i)) • M.gr)
        (fun _ _ _ ↦ continuousAt_const) fun i x hx ↦ by
          have h := (hQ (p i)).isDeg x (hρU i hx)
          rw [CliffordRep.IsDeg] at h
          change Q (p i) x * (sgn (b x) • M.gr) = _
          rw [mul_smul_comm, h, smul_smul, sgn_add, ← mul_assoc, sgn_mul_self,
            one_mul, smul_mul_assoc]
          rfl
      continuous_cl := SpinorGluing.continuous_glue e continuous_fst hQQ (C := fun z ↦ c z.1 z.2)
        (R := fun i z ↦ M.frameMul (φ (p i) z.1) z.2)
        (fun i z hz ↦ (((hQ (p i)).continuousAt z.1 (hρU i hz)).comp (f := Prod.fst)
          continuousAt_fst).clm_apply continuousAt_snd)
        fun i z hz ↦ (hQ (p i)).mul_eq z.1 (hρU i hz) z.2
      pr_conjTranspose := fun x ↦ hstar x (star_one _)
      gr_conjTranspose := fun x ↦ hstar x (hg_star x)
      cl_conjTranspose := fun x w ↦ hstar x (hc_star x w)
      pr_mul_pr := fun x ↦ by rw [hmul, one_mul]
      gr_mul_gr := fun x ↦ by rw [hmul, hgg]
      pr_mul_gr := fun x ↦ by rw [hmul, one_mul]
      pr_mul_cl := fun x w ↦ (hmul x _ _).trans (by rw [one_mul]; rfl)
      gr_mul_cl := fun x w ↦ (hmul x _ _).trans <| by
        rw [hgc, Matrix.mul_neg, Matrix.neg_mul, ← hmul]
        rfl
      cl_mul_self := fun x w ↦ (hmul x _ _).trans <| by
        rw [hcl, Matrix.mul_smul, Matrix.smul_mul] }
  refine ⟨_, S, fun x ↦ ?_⟩
  change (J x * (1 : Matrix κ κ ℝ) * (J x)ᵀ).rank = _
  rw [Matrix.mul_one, rank_self_mul_transpose, ← rank_transpose_mul_self, hJ, rank_one]

end Main

end TopComb
