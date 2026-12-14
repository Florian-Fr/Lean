module

public import SignRank.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Sign rank is the linear index of the sign complex

Lemma 1 of arXiv:2604.01510 (`lemma_1`): `ind^lin(S(A)) = rank^±(A) − 1`, in the form
`linIndex A + 1 = signRank A`, and Corollary 2 (`corollary_2`, `corollary_2_index`):
`ind(S(A)) ≤ rank^±(A) − 1`. Also the remark after Lemma 1 (`lemma_1_simplexwise`): a map that is
affine on the simplices of `S(A)` and equivariant on its vertices comes from a linear map of `ℝ^J`.

From a realization `u, v` in `ℝ^d` the linear map `e_j ↦ v_j` has `⟪±u_r, g(x)⟫ > 0` on the face
of the signed row `±r`. Conversely, for a linear map `g` that does not vanish on `|S(A)|`, the row
vector `u_r` is the point of the compact convex set `g(|σ_r^+|)` closest to the origin.
-/

noncomputable section
open Set Finset
open scoped RealInnerProductSpace

namespace SignRank
open TopComb TopologicalFLM Signed

variable {I J : Type*}

/-- The sign of a signed label: `1` for `j⁺`, `-1` for `j⁻`. -/
def sgn : Label I → ℝ
  | .inl _ => 1
  | .inr _ => -1

theorem sgn_mul_sgn_eq (a : Label I) (x : Label J) : sgn a * sgn x = 1 ∨ sgn a * sgn x = -1 := by
  rcases a with a | a <;> rcases x with x | x <;> norm_num [sgn]

/-- A signed row hits a signed column iff the entry has the product of their signs. -/
theorem hit_iff (A : I → J → ℝ) (a : Label I) (x : Label J) :
    Sign.hit A a x ↔ A (base a) (base x) = sgn a * sgn x := by
  rcases a with a | a <;> rcases x with x | x <;>
    simp only [Sign.hit, Sign.val, Sum.elim_inl, Sum.elim_inr, base, id, sgn, neg_neg] <;>
    constructor <;> intro h <;> linarith

theorem kappa_single [DecidableEq J] (x : Label J) : kappa (Pi.single x (1 : ℝ)) = vtx x := by
  funext j
  rcases x with x | x <;> by_cases h : j = x <;> simp [kappa, vtx, h]

/-- No realization in `ℝ^0` once there is a row or a column. -/
theorem not_signRankLE_zero [Nonempty (I ⊕ J)] (A : I → J → ℝ) : ¬ SignRankLE A 0 := by
  rintro ⟨u, v, hu, hv, -⟩
  rcases (inferInstance : Nonempty (I ⊕ J)) with ⟨i | j⟩
  · exact hu i (Subsingleton.elim _ _)
  · exact hv j (Subsingleton.elim _ _)

variable [Fintype J]

/-- A point of `S(A)` has a positive barycentric coordinate. -/
theorem exists_ne_zero_of_mem_simplex {p : Label J → ℝ} (hp : p ∈ simplex (Label J)) :
    ∃ x, p x ≠ 0 := by
  by_contra! h
  have := hp.2
  simp [h] at this

/-- Lemma 1, first half: a realization in `ℝ^{d+1}` gives a linear map `ℝ^J → ℝ^{d+1}` that does
not vanish on `|S(A)|`. -/
theorem linIndexLE_of_signRankLE {A : I → J → ℝ} {d : ℕ} (h : SignRankLE A (d + 1)) :
    LinIndexLE A d := by
  classical
  obtain ⟨u, v, -, -, huv⟩ := h
  let g : (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    ∑ j, (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ).smulRight (v j)
  have hg (x : Label J) : g (vtx x) = sgn x • v (base x) := by
    rcases x with j | j <;> simp [g, vtx, sgn, Pi.single_apply]
  refine ⟨g, fun p ⟨hp, a, ha⟩ h0 => ?_⟩
  have hgp : g (kappa p) = ∑ x, (p x * sgn x) • v (base x) := by
    rw [kappa_eq_sum, map_sum]
    simp [hg, smul_smul]
  have hterm (x : Label J) :
      ⟪sgn a • u (base a), (p x * sgn x) • v (base x)⟫ =
        p x * ((sgn a * sgn x) * ⟪u (base a), v (base x)⟫) := by
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hpos (x : Label J) (hx : p x ≠ 0) : 0 < (sgn a * sgn x) * ⟪u (base a), v (base x)⟫ := by
    have he := (hit_iff A a x).mp (ha x hx)
    rcases sgn_mul_sgn_eq a x with hs | hs <;> rw [hs] at he ⊢
    · simpa using (huv _ _).1 he
    · simpa using (huv _ _).2 he
  have hsum : 0 < ⟪sgn a • u (base a), g (kappa p)⟫ := by
    rw [hgp, inner_sum]
    obtain ⟨x, hx⟩ := exists_ne_zero_of_mem_simplex hp
    refine Finset.sum_pos' (fun y _ => ?_) ⟨x, Finset.mem_univ _, ?_⟩
    · rw [hterm]
      by_cases hy : p y = 0
      · simp [hy]
      · exact mul_nonneg (hp.1 y) (hpos y hy).le
    · rw [hterm]
      exact mul_pos (lt_of_le_of_ne (hp.1 x) (Ne.symm hx)) (hpos x hx)
  rw [h0, inner_zero_right] at hsum
  exact lt_irrefl _ hsum

/-- The face of a signed row in barycentric coordinates. -/
def rowFace (A : I → J → ℝ) (a : Label I) : Set (Label J → ℝ) :=
  {p | p ∈ simplex (Label J) ∧ ∀ x, p x ≠ 0 → Sign.hit A a x}

theorem convex_rowFace (A : I → J → ℝ) (a : Label I) : Convex ℝ (rowFace A a) := by
  intro p hp q hq s t hs ht hst
  refine ⟨⟨fun x => ?_, ?_⟩, fun x hx => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hp.1.1 x)) (mul_nonneg ht (hq.1.1 x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.1.2, hq.1.2, mul_one, hst]
  · by_cases h : p x = 0
    · by_cases h' : q x = 0
      · simp [h, h'] at hx
      · exact hq.2 x h'
    · exact hp.2 x h

theorem isCompact_rowFace (A : I → J → ℝ) (a : Label I) : IsCompact (rowFace A a) := by
  classical
  have he : rowFace A a = simplex (Label J) ∩ ⋂ x, {p | ¬ Sign.hit A a x → p x = 0} := by
    ext p
    simp only [rowFace, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr_right fun _ => forall_congr' fun x => not_imp_comm
  rw [he]
  refine (compact_simplex _).inter_right (isClosed_iInter fun x => ?_)
  by_cases h : Sign.hit A a x
  · simp [h]
  · simpa [h] using isClosed_eq (continuous_apply x) continuous_const

/-- Lemma 1, second half: a linear map `ℝ^J → ℝ^{d+1}` that does not vanish on `|S(A)|` gives a
realization in `ℝ^{d+1}`. -/
theorem signRankLE_of_linIndexLE {A : I → J → ℝ} {d : ℕ} (h : LinIndexLE A d) :
    SignRankLE A (d + 1) := by
  classical
  obtain ⟨g, hg⟩ := h
  let e0 : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have he0 : e0 ≠ 0 := fun h => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) => z 0) h
    simp [e0] at this
  let w : J → EuclideanSpace ℝ (Fin (d + 1)) := fun j => g (Pi.single j 1)
  let v : J → EuclideanSpace ℝ (Fin (d + 1)) := fun j => if w j = 0 then e0 else w j
  have hvert (a : Label I) (x : Label J) (hx : Sign.hit A a x) :
      Pi.single x (1 : ℝ) ∈ rowFace A a := by
    refine ⟨⟨fun y => ?_, by simp⟩, fun y hy => ?_⟩
    · by_cases h : y = x <;> simp [h]
    · by_cases h : y = x
      · exact h ▸ hx
      · simp [h] at hy
  have hgv (x : Label J) : g (vtx x) = sgn x • w (base x) := by
    rcases x with j | j <;> simp [vtx, sgn, w]
  have hw (a : Label I) (x : Label J) (hx : Sign.hit A a x) : w (base x) ≠ 0 := by
    intro h
    apply hg _ ⟨(hvert a x hx).1, a, (hvert a x hx).2⟩
    rw [kappa_single, hgv, h, smul_zero]
  have hrow (a : Label I) : ∃ ua : EuclideanSpace ℝ (Fin (d + 1)), ua ≠ 0 ∧
      ∀ x, Sign.hit A a x → 0 < ⟪ua, g (vtx x)⟫ := by
    let C := (g ∘ₗ kappaL) '' rowFace A a
    by_cases hne : C.Nonempty
    · have hCc : Convex ℝ C := (convex_rowFace A a).linear_image _
      have hCk : IsCompact C :=
        (isCompact_rowFace A a).image (LinearMap.continuous_of_finiteDimensional _)
      obtain ⟨u0, hu0, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hCk.isComplete hCc 0
      have hle := (norm_eq_iInf_iff_real_inner_le_zero hCc hu0).mp hmin
      have hne0 : u0 ≠ 0 := by
        obtain ⟨q, hq, rfl⟩ := hu0
        exact hg q ⟨hq.1, a, hq.2⟩
      refine ⟨u0, hne0, fun x hx => ?_⟩
      have hmem : g (vtx x) ∈ C :=
        ⟨_, hvert a x hx, by simp [kappaL, kappa_single]⟩
      have h1 := hle _ hmem
      have h2 : 0 < ⟪u0, u0⟫ := real_inner_self_pos.mpr hne0
      simp only [zero_sub, inner_neg_left, inner_sub_right] at h1
      linarith
    · exact ⟨e0, he0, fun x hx => absurd ⟨_, _, hvert a x hx, rfl⟩ hne⟩
  choose U hU0 hU using hrow
  refine ⟨fun i => U (.inl i), v, fun i => hU0 _, fun j => ?_,
    fun i j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases h : w j = 0 <;> simp [v, h, he0]
  · have hx : Sign.hit A (.inl i) (.inl j) := (hit_iff A _ _).mpr (by simp [sgn, base, h])
    have h1 := hU _ _ hx
    rw [hgv] at h1
    have hwj : w j ≠ 0 := hw _ _ hx
    simpa [v, hwj, sgn, base] using h1
  · have hx : Sign.hit A (.inl i) (.inr j) := (hit_iff A _ _).mpr (by simp [sgn, base, h])
    have h1 := hU _ _ hx
    rw [hgv] at h1
    simp only [sgn, neg_smul, one_smul, inner_neg_right, base, Sum.elim_inr, id] at h1
    have hwj : w j ≠ 0 := hw _ _ hx
    simpa [v, hwj] using h1

/-- `ind^lin(S(A)) ≤ d` exactly when `A` has a realization in `ℝ^{d+1}`. -/
theorem signRankLE_succ_iff {A : I → J → ℝ} {d : ℕ} : SignRankLE A (d + 1) ↔ LinIndexLE A d :=
  ⟨linIndexLE_of_signRankLE, signRankLE_of_linIndexLE⟩

/-- A point of `S(A)` has a nonzero crosspolytope coordinate. -/
theorem kappa_ne_zero {A : I → J → ℝ} {p : Label J → ℝ} (hp : p ∈ Sign.points A) :
    kappa p ≠ 0 := by
  obtain ⟨hs, a, ha⟩ := hp
  obtain ⟨x, hx⟩ := exists_ne_zero_of_mem_simplex hs
  have hflip : p (Signed.flip J x) = 0 := by
    by_contra hf
    have h1 := (hit_iff A a x).mp (ha x hx)
    have h2 := (hit_iff A a _).mp (ha _ hf)
    have hb : base (Signed.flip J x) = base x := by cases x <;> rfl
    have hsg : sgn (Signed.flip J x) = -sgn x := by cases x <;> simp [sgn]
    rw [hb, hsg, h1] at h2
    rcases sgn_mul_sgn_eq a x with h | h <;> nlinarith
  intro h
  have hj := congrFun h (base x)
  rcases x with x | x
  · have h0 : p (.inr x) = 0 := hflip
    simp only [kappa, base, Sum.elim_inl, id, h0, sub_zero, Pi.zero_apply] at hj
    exact hx hj
  · have h0 : p (.inl x) = 0 := hflip
    simp only [kappa, base, Sum.elim_inr, id, h0, zero_sub, Pi.zero_apply, neg_eq_zero] at hj
    exact hx hj

/-- The linear index is attained: the coordinate map `ℝ^J → ℝ^{|J|+1}` does not vanish on
`|S(A)|`. -/
theorem exists_linIndexLE (A : I → J → ℝ) : ∃ d, LinIndexLE A d := by
  classical
  let e := Fintype.equivFin J
  let g : (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card J + 1)) :=
    { toFun := fun x => WithLp.toLp 2 fun k =>
        if h : (k : ℕ) < Fintype.card J then x (e.symm ⟨k, h⟩) else 0
      map_add' := fun x y => by
        ext k; by_cases h : (k : ℕ) < Fintype.card J <;> simp [h]
      map_smul' := fun c x => by
        ext k; by_cases h : (k : ℕ) < Fintype.card J <;> simp [h] }
  refine ⟨Fintype.card J, g, fun p hp h0 => kappa_ne_zero hp (funext fun j => ?_)⟩
  have := congrArg (fun z : EuclideanSpace ℝ (Fin (Fintype.card J + 1)) =>
    z ⟨e j, (e j).isLt.trans (Nat.lt_succ_self _)⟩) h0
  simpa [g, e] using this

theorem linIndexLE_linIndex (A : I → J → ℝ) : LinIndexLE A (linIndex A) :=
  Nat.sInf_mem (s := {d | LinIndexLE A d}) (exists_linIndexLE A)

/-- **Lemma 1** of arXiv:2604.01510 (Main Lemma 1): `ind^lin(S(A)) = rank^±(A) − 1`, for a matrix
with at least one row or column. -/
theorem lemma_1 [Nonempty (I ⊕ J)] (A : I → J → ℝ) : linIndex A + 1 = signRank A := by
  have hm : LinIndexLE A (linIndex A) := linIndexLE_linIndex A
  have hs : SignRankLE A (signRank A) :=
    Nat.sInf_mem (s := {d | SignRankLE A d}) ⟨_, signRankLE_of_linIndexLE hm⟩
  refine le_antisymm ?_ (signRank_le (signRankLE_of_linIndexLE hm))
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero
    (fun h => not_signRankLE_zero A (h ▸ hs))
  rw [he] at hs ⊢
  exact Nat.succ_le_succ (Nat.sInf_le (linIndexLE_of_signRankLE hs))

/-- A linear map that does not vanish on `|S(A)|` gives an equivariant map to the sphere. -/
theorem indexLE_of_linIndexLE {A : I → J → ℝ} {d : ℕ} (h : LinIndexLE A d) :
    IndexLE (Sign.neg A) d := by
  obtain ⟨g, hg⟩ := h
  have hgc : Continuous g := LinearMap.continuous_of_finiteDimensional g
  refine indexLE_of_nonzero ⟨fun p => g (kappa p.val), ?_⟩ (fun p => hg p.val p.property)
    (fun p => ?_)
  · exact hgc.comp ((by unfold kappa; fun_prop : Continuous kappa).comp continuous_subtype_val)
  · change g (kappa (p.val ∘ flip J)) = -g (kappa p.val)
    rw [kappa_flip, map_neg]

/-- **Corollary 2** of arXiv:2604.01510 (Main inequality): `ind(S(A)) ≤ rank^±(A) − 1`, as an
equivariant map from `|S(A)|` to the sphere of dimension `rank^±(A) − 1`. -/
theorem corollary_2 [Nonempty (I ⊕ J)] (A : I → J → ℝ) :
    IndexLE (Sign.neg A) (signRank A - 1) := by
  rw [← lemma_1 A, Nat.add_sub_cancel]
  exact indexLE_of_linIndexLE (linIndexLE_linIndex A)

/-- **Corollary 2** of arXiv:2604.01510 for the numerical index: `ind(S(A)) ≤ rank^±(A) − 1`. -/
theorem corollary_2_index [Nonempty (I ⊕ J)] (A : I → J → ℝ) :
    index (Sign.neg A) ≤ (((signRank A : ℝ) - 1 : ℝ) : WithTop ℝ) := by
  refine (corollary_2 A).index_le (le_of_eq ?_)
  rw [← lemma_1 A]
  push_cast
  ring

/-- The remark after Lemma 1 of arXiv:2604.01510: values `f x` at the vertices of `S(A)` with
`f (x̄) = -f x` are the values of a linear map `g : ℝ^J → E` at `±e_j`, and the map that is
affine on each simplex of `S(A)` with these vertex values is `g` on the crosspolytope
realization. -/
theorem lemma_1_simplexwise {E : Type*} [AddCommGroup E] [Module ℝ E] (A : I → J → ℝ)
    (f : Label J → E) (hf : ∀ a x, Sign.hit A a x → f (flip J x) = -f x) :
    ∃ g : (J → ℝ) →ₗ[ℝ] E, ∀ p ∈ Sign.points A, g (kappa p) = ∑ x, p x • f x := by
  classical
  refine ⟨∑ j, (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ).smulRight (f (.inl j)),
    fun p ⟨_, a, ha⟩ => ?_⟩
  have hg (y : J → ℝ) : (∑ j, (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ).smulRight (f (.inl j))) y =
      ∑ j, y j • f (.inl j) := by
    simp [LinearMap.sum_apply]
  rw [hg]
  simp only [kappa, sub_smul, Finset.sum_sub_distrib, Fintype.sum_sum_type]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p (.inr j) = 0
  · simp [h]
  · have := hf a _ (ha _ h)
    simp only [Signed.flip, Equiv.sumComm_apply, Sum.swap_inr] at this
    rw [this, smul_neg, neg_neg]

end SignRank
