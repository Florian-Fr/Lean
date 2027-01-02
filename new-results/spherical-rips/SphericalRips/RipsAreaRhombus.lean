import SphericalRips.RipsAreaTrig
import SphericalRips.RipsKatzFace

/-!
# Rhombi of the polar tiling and consecutive tight neighbours

Manuscript, §`sec:s2stat`, "An area bound": the polar triangles at `x` have apex `-x` and base
two *consecutive* tight neighbours `y, z` of `x` (consecutive in the azimuthal order around `x`).
Across the base `yz` the triangle meets the triangle of the other facet `F_{x'}` through the edge
`[y, z]`; together they form the rhombus `-x, y, -x', z` with four sides `arccos a`. This module
proves the two facts about these rhombi that the discrete Gauss–Bonnet argument needs:

* `rhomb_inner`: if `x ≠ x'` are both tight to `y ≠ z`, then `⟪x, x'⟫ = 4a²/(1 + ⟪y, z⟫) - 1`
  (`rhombInner`). Pure linear algebra on `S²`; the common tight neighbours of `y, z` are the two
  points of a line meeting the sphere.
* For a polar representation `R` of the tight neighbours of `x` (with points `R.pt n` in
  azimuthal order), an ordered pair `(y, z)` of tight neighbours of `x` is consecutive
  (`(y, z) ∈ R.cons`) iff `y ≠ z` and some `x' ∈ S \ {x}` is tight to both (`mem_cons_iff`).
  - `PolarRep.exists_common`: consecutive tight neighbours have a second common tight neighbour.
    This is where the polar-body identity `{w | ∀ z ∈ S, -a ≤ ⟪z, w⟫} ⊆ conv S` enters (Katz's
    tiling; module `RipsKatzCount`): a point just outside the edge `[y, z]` of the polygon `F_x`
    lies in `conv S`, so it must lie beyond another facet through that edge.
  - `PolarRep.not_common_of_gap`: non-consecutive tight neighbours have no second common tight
    neighbour (a sinusoid with two zeros cannot be nonnegative on both arcs).
* `PolarRep.sum_cons`: summing over the ordered consecutive pairs counts every gap twice
  (`3 ≤ k`).
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## The rhombus relation -/

/-- A vector orthogonal to `y` and `z` is orthogonal to their span. -/
theorem mem_orthogonal_pair {y z w : Eu 3} (hy : ⟪y, w⟫ = 0) (hz : ⟪z, w⟫ = 0) :
    w ∈ (Submodule.span ℝ (Set.range ![y, z]))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction (fun v hv => ?_) (by simp) (fun v₁ v₂ _ _ h₁ h₂ => ?_)
    (fun r v _ h => ?_) hu
  · obtain ⟨i, rfl⟩ := hv
    fin_cases i
    · simpa using hy
    · simpa using hz
  · rw [inner_add_left, h₁, h₂, add_zero]
  · rw [inner_smul_left, h, mul_zero]

/-- **The rhombus relation.** If `p ≠ p'` are unit vectors, both at inner product `-a ≠ 0` with
the distinct unit vectors `y, y'`, then `⟪p, p'⟫ = 4a²/(1 + ⟪y, y'⟫) - 1`. -/
theorem rhomb_inner {a : ℝ} {p p' y y' : Eu 3} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1)
    (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) (ha : a ≠ 0) (hyy : y ≠ y') (hpp : p ≠ p')
    (h1 : ⟪y, p⟫ = -a) (h2 : ⟪y', p⟫ = -a) (h3 : ⟪y, p'⟫ = -a) (h4 : ⟪y', p'⟫ = -a) :
    ⟪p, p'⟫ = rhombInner a ⟪y, y'⟫ := by
  classical
  set c := ⟪y, y'⟫ with hcdef
  have nyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have ny'y' : ⟪y', y'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy', one_pow]
  have npp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have np'p' : ⟪p', p'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp', one_pow]
  have hc : 1 + c ≠ 0 := by
    intro h0
    have h5 : ⟪y + y', y + y'⟫ = 0 := by
      simp only [inner_add_left, inner_add_right]
      rw [real_inner_comm y y', nyy, ny'y']; linarith
    have hz : y + y' = 0 := inner_self_eq_zero.mp h5
    have : y' = -y := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hz
    rw [this, inner_neg_left] at h2
    exact ha (by linarith)
  -- `y` and `y'` are linearly independent
  have hind : LinearIndependent ℝ ![y, y'] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e1 : s * ⟪y, p⟫ + t * ⟪y', p⟫ = 0 := by
      have := congrArg (fun v => ⟪v, p⟫) hst
      simpa [inner_add_left, inner_smul_left] using this
    rw [h1, h2] at e1
    have hst0 : s + t = 0 := by
      have : (s + t) * a = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h ha
    have ht : t = -s := by linarith
    subst ht
    have h6 : s • (y - y') = 0 := by
      rw [smul_sub, sub_eq_add_neg, ← neg_smul]; exact hst
    rcases smul_eq_zero.1 h6 with h | h
    · exact ⟨h, by rw [h, neg_zero]⟩
    · exact absurd (sub_eq_zero.1 h) hyy
  set K : Submodule ℝ (Eu 3) := Submodule.span ℝ (Set.range ![y, y'])
  have hK : Module.finrank ℝ K = 2 := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  have hKo : Module.finrank ℝ Kᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal K
    rw [hK, finrank_euclideanSpace_fin] at this
    omega
  set α := -a / (1 + c) with hαdef
  have hαc : α * (1 + c) = -a := by rw [hαdef]; field_simp
  set m : Eu 3 := α • (y + y') with hmdef
  clear_value m
  have hym : ⟪y, m⟫ = -a := by
    rw [hmdef, inner_smul_right, inner_add_right, nyy]; linarith
  have hy'm : ⟪y', m⟫ = -a := by
    rw [hmdef, inner_smul_right, inner_add_right, ny'y', real_inner_comm y y']; linarith
  have e1 : ⟪y, p - m⟫ = 0 := by rw [inner_sub_right, h1, hym, sub_self]
  have e2 : ⟪y', p - m⟫ = 0 := by rw [inner_sub_right, h2, hy'm, sub_self]
  have e3 : ⟪y, p' - m⟫ = 0 := by rw [inner_sub_right, h3, hym, sub_self]
  have e4 : ⟪y', p' - m⟫ = 0 := by rw [inner_sub_right, h4, hy'm, sub_self]
  have hmu : ⟪m, p - m⟫ = 0 := by
    have : ⟪α • (y + y'), p - m⟫ = 0 := by
      rw [inner_smul_left, inner_add_left, e1, e2]; simp
    rwa [← hmdef] at this
  have hmu' : ⟪m, p' - m⟫ = 0 := by
    have : ⟪α • (y + y'), p' - m⟫ = 0 := by
      rw [inner_smul_left, inner_add_left, e3, e4]; simp
    rwa [← hmdef] at this
  have hmp : ⟪m, p⟫ = -2 * a * α := by
    rw [hmdef, inner_smul_left, inner_add_left, h1, h2]; simp; ring
  have hmm : ⟪m, m⟫ = -2 * a * α := by
    have := hmu; rw [inner_sub_right, hmp] at this; linarith
  have huu : ⟪p - m, p - m⟫ = 1 + 2 * a * α := by
    rw [inner_sub_left, hmu, inner_sub_right, npp, real_inner_comm m p, hmp]; ring
  have hmp' : ⟪m, p'⟫ = -2 * a * α := by
    have := hmu'; rw [inner_sub_right, hmm] at this; linarith
  have hu'u' : ⟪p' - m, p' - m⟫ = 1 + 2 * a * α := by
    rw [inner_sub_left, hmu', inner_sub_right, np'p', real_inner_comm m p', hmp']; ring
  have hq : 1 + 2 * a * α ≠ 0 := by
    intro hq0
    rw [hq0] at huu hu'u'
    have hu0 : p - m = 0 := inner_self_eq_zero.mp huu
    have hu0' : p' - m = 0 := inner_self_eq_zero.mp hu'u'
    exact hpp (by rw [sub_eq_zero.mp hu0, sub_eq_zero.mp hu0'])
  have hne : (⟨p - m, mem_orthogonal_pair e1 e2⟩ : Kᗮ) ≠ 0 := by
    intro h0
    have : p - m = 0 := congrArg Subtype.val h0
    rw [this, inner_zero_left] at huu
    exact hq huu.symm
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hKo ⟨p' - m, mem_orthogonal_pair e3 e4⟩
  have ht' : p' - m = t • (p - m) := (congrArg Subtype.val ht).symm
  have ht2 : t ^ 2 = 1 := by
    have := hu'u'
    rw [ht', inner_smul_left, inner_smul_right, huu] at this
    simp only [RCLike.conj_to_real] at this
    have h7 : (t ^ 2 - 1) * (1 + 2 * a * α) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h7 with h | h
    · linarith
    · exact absurd h hq
  have htm : t = -1 := by
    have : (t - 1) * (t + 1) = 0 := by linear_combination ht2
    rcases mul_eq_zero.1 this with h | h
    · exfalso
      have : t = 1 := by linarith
      rw [this, one_smul] at ht'
      exact hpp (sub_left_injective ht').symm
    · linarith
  have hpp' : ⟪p, p'⟫ = ⟪m, m⟫ + t * ⟪p - m, p - m⟫ := by
    have ep : p = m + (p - m) := by abel
    have ep' : p' = m + t • (p - m) := by rw [← ht']; abel
    conv_lhs => rw [ep, ep']
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      hmu, real_inner_comm m (p - m), hmu]
    ring
  rw [hpp', hmm, huu, htm, rhombInner, hαdef]
  field_simp
  ring

/-! ## Sinusoids on the tight circle -/

/-- `cos x < cos h` for `h < |x| < 2π - h`, `0 ≤ h`. -/
theorem cos_lt_cos_of_abs {h x : ℝ} (h0 : 0 ≤ h) (h1 : h < |x|) (h2 : |x| < 2 * π - h) :
    cos x < cos h := by
  rw [← cos_abs x]
  rcases le_or_gt |x| π with hx | hx
  · exact cos_lt_cos_of_nonneg_of_le_pi h0 hx h1
  · rw [← cos_sub_two_pi, ← cos_neg, neg_sub]
    exact cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)

/-- `cos x ≤ cos h` for `h ≤ x ≤ 2π - h`, `0 ≤ h`. -/
theorem cos_le_cos_of_mem {h x : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ x) (h2 : x ≤ 2 * π - h) :
    cos x ≤ cos h := by
  rcases le_or_gt x π with hx | hx
  · exact cos_le_cos_of_nonneg_of_le_pi h0 hx h1
  · rw [← cos_sub_two_pi, ← cos_neg, neg_sub]
    exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)

/-- **A sinusoid with two zeros `α < β` (`β - α < 2π`) that is nonnegative at a point of each
of the two arcs vanishes at both points.** Here the arcs are `(α, β)` and `(β, α + 2π)`. -/
theorem sinusoid_zero {A B C α β γ δ : ℝ} (hαγ : α < γ) (hγβ : γ < β)
    (hδ : (β < δ ∧ δ < α + 2 * π) ∨ (β - 2 * π < δ ∧ δ < α))
    (hα : A * cos α + B * sin α + C = 0) (hβ : A * cos β + B * sin β + C = 0)
    (hγ : 0 ≤ A * cos γ + B * sin γ + C) (hδ0 : 0 ≤ A * cos δ + B * sin δ + C) :
    A * cos γ + B * sin γ + C = 0 := by
  set μ := (α + β) / 2
  set h := (β - α) / 2
  have hβα : β - α < 2 * π := by rcases hδ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hh0 : 0 < h := by simp only [h]; linarith
  have hhπ : h < π := by simp only [h]; linarith
  set A' := A * cos μ + B * sin μ
  set B' := B * cos μ - A * sin μ
  have hrot : ∀ θ, A * cos θ + B * sin θ = A' * cos (θ - μ) + B' * sin (θ - μ) := by
    intro θ
    have e : θ = (θ - μ) + μ := by ring
    conv_lhs => rw [e, cos_add, sin_add]
    ring
  have hαμ : α - μ = -h := by simp only [μ, h]; ring
  have hβμ : β - μ = h := by simp only [μ, h]; ring
  rw [hrot, hαμ, cos_neg, sin_neg] at hα
  rw [hrot, hβμ] at hβ
  have hsh : 0 < sin h := sin_pos_of_pos_of_lt_pi hh0 hhπ
  have hB' : B' = 0 := by
    have : B' * sin h = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' hsh.ne'
  have hC : C = -(A' * cos h) := by rw [hB'] at hβ; linarith
  have hf : ∀ θ, A * cos θ + B * sin θ + C = A' * (cos (θ - μ) - cos h) := by
    intro θ; rw [hrot, hB', hC]; ring
  rw [hf] at hγ hδ0 ⊢
  have hγ' : cos h < cos (γ - μ) := by
    rw [← cos_abs (γ - μ)]
    refine cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hhπ.le ?_
    rw [abs_lt]; constructor <;> simp only [μ, h] <;> linarith
  have hδ' : cos (δ - μ) < cos h := by
    refine cos_lt_cos_of_abs hh0.le ?_ ?_ <;>
    rcases hδ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos (by simp only [μ]; linarith)]; simp only [μ, h]; linarith
    · rw [abs_of_neg (by simp only [μ]; linarith)]; simp only [μ, h]; linarith
    · rw [abs_of_pos (by simp only [μ]; linarith)]; simp only [μ, h]; linarith
    · rw [abs_of_neg (by simp only [μ]; linarith)]; simp only [μ, h]; linarith
  have hA1 : 0 ≤ A' := by
    by_contra hc; push Not at hc
    have := mul_neg_of_neg_of_pos hc (sub_pos.mpr hγ'); linarith
  have hA2 : A' ≤ 0 := by
    by_contra hc; push Not at hc
    have := mul_neg_of_pos_of_neg hc (sub_neg.mpr hδ'); linarith
  rw [le_antisymm hA2 hA1, zero_mul]

/-- The inner product with a point of the tight circle of the north pole, in coordinates. -/
theorem inner_ringPt_left (a θ : ℝ) (v : Eu 3) :
    ⟪ringPt a θ, v⟫ = √(1 - a ^ 2) * v 0 * cos θ + √(1 - a ^ 2) * v 1 * sin θ - a * v 2 := by
  rw [real_inner_comm, ringPt, inner_eu3]; ring

theorem inner_hDir_self (ψ : ℝ) : ⟪hDir ψ, hDir ψ⟫ = 1 := by
  rw [hDir, inner_three, ← sin_sq_add_cos_sq ψ]; ring

theorem norm_hDir (ψ : ℝ) : ‖hDir ψ‖ = 1 := by
  have h := inner_hDir_self ψ
  rw [real_inner_self_eq_norm_sq] at h
  have h0 := norm_nonneg (hDir ψ)
  nlinarith

/-! ## Points of a polar representation -/

namespace PolarRep

variable {S : Finset (Eu 3)} {a : ℝ} {x : Eu 3} (R : PolarRep S a x)

/-- The `n`-th tight neighbour of `x` in azimuthal order (indices modulo `k`). -/
def pt (n : ℕ) : Eu 3 := R.L.symm (ringPt a (R.θN n))

theorem pt_add_k (h : 0 < R.k) (n : ℕ) : R.pt (n + R.k) = R.pt n := by
  unfold pt
  rw [R.θN_add_k h, show R.θN n + 2 * π = R.θN n + 2 * π * ((1 : ℕ) : ℝ) by simp,
    ringPt_add_two_pi]

theorem pt_of_lt {n : ℕ} (hn : n < R.k) : R.pt n = R.L.symm (ringPt a (R.θ ⟨n, hn⟩)) := by
  rw [pt, R.θN_of_lt hn]

theorem pt_mem (h : 0 < R.k) (n : ℕ) : R.pt n ∈ tightNbrs S a x := R.mem_tightNbrs_θN h n

theorem pt_inj (ha2 : a ^ 2 < 1) {m n : ℕ} (hm : m < R.k) (hn : n < R.k)
    (e : R.pt m = R.pt n) : m = n := by
  rw [R.pt_of_lt hm, R.pt_of_lt hn] at e
  have := R.injective_θ ha2 e
  exact congrArg Fin.val this

theorem exists_pt {y : Eu 3} (hy : y ∈ tightNbrs S a x) : ∃ n, n < R.k ∧ R.pt n = y := by
  obtain ⟨i, hi⟩ := R.exists_of_mem hy
  exact ⟨i, i.2, by rw [R.pt_of_lt i.2]; exact hi⟩

theorem inner_pt_succ (ha : a ^ 2 ≤ 1) (i : Fin R.k) :
    ⟪R.pt i, R.pt (i + 1)⟫ = a ^ 2 + (1 - a ^ 2) * cos (R.gap i) := R.inner_next ha i

theorem inner_pt_left (n : ℕ) (v : Eu 3) : ⟪R.pt n, v⟫ = ⟪ringPt a (R.θN n), R.L v⟫ := by
  rw [pt, ← LinearIsometryEquiv.inner_map_map R.L, LinearIsometryEquiv.apply_symm_apply]

/-- The last index wraps around: `pt k = pt 0`. -/
theorem pt_succ_last (h : 0 < R.k) : R.pt (R.k - 1 + 1) = R.pt 0 := by
  rw [Nat.sub_add_cancel h, ← R.pt_add_k h 0, zero_add]

/-! ## Ordered consecutive pairs -/

/-- The map `(i, b) ↦ (pt i, pt (i+1))` (`b = true`) or `(pt (i+1), pt i)` (`b = false`). -/
def consMap (ib : Fin R.k × Bool) : Eu 3 × Eu 3 :=
  if ib.2 then (R.pt ib.1, R.pt ((ib.1 : ℕ) + 1)) else (R.pt ((ib.1 : ℕ) + 1), R.pt ib.1)

/-- The ordered pairs of consecutive tight neighbours of `x`. -/
def cons : Finset (Eu 3 × Eu 3) := (univ : Finset (Fin R.k × Bool)).image R.consMap

/-- The index of the successor of `i` modulo `k`. -/
def succIdx (i : Fin R.k) : ℕ := if (i : ℕ) + 1 < R.k then (i : ℕ) + 1 else 0

theorem succIdx_lt (h : 0 < R.k) (i : Fin R.k) : R.succIdx i < R.k := by
  unfold succIdx; split_ifs <;> omega

theorem pt_succ_eq (h : 0 < R.k) (i : Fin R.k) : R.pt ((i : ℕ) + 1) = R.pt (R.succIdx i) := by
  unfold succIdx
  split_ifs with hi
  · rfl
  · have : (i : ℕ) + 1 = 0 + R.k := by have := i.2; omega
    rw [this, R.pt_add_k h]

theorem succIdx_cases (i : Fin R.k) :
    (R.succIdx i = (i : ℕ) + 1 ∧ (i : ℕ) + 1 < R.k) ∨ (R.succIdx i = 0 ∧ (i : ℕ) + 1 = R.k) := by
  unfold succIdx; have := i.2; split_ifs with hi
  · left; exact ⟨rfl, hi⟩
  · right; exact ⟨rfl, by omega⟩

theorem consMap_injective (ha2 : a ^ 2 < 1) (hk : 3 ≤ R.k) : Function.Injective R.consMap := by
  have h0 : 0 < R.k := by omega
  rintro ⟨i, b⟩ ⟨j, b'⟩ e
  have inj : ∀ {m n : ℕ}, m < R.k → n < R.k → R.pt m = R.pt n → m = n :=
    fun hm hn e => R.pt_inj ha2 hm hn e
  have hsi := R.succIdx_lt h0 i
  have hsj := R.succIdx_lt h0 j
  have ci := R.succIdx_cases i
  have cj := R.succIdx_cases j
  have hi := i.2
  have hj := j.2
  unfold consMap at e
  rw [R.pt_succ_eq h0 i, R.pt_succ_eq h0 j] at e
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at e
  · exact Prod.ext (Fin.ext (inj i.2 j.2 e.2)) rfl
  · have h1 := inj hsi j.2 e.1
    have h2 := inj i.2 hsj e.2
    exfalso; omega
  · have h1 := inj i.2 hsj e.1
    have h2 := inj hsi j.2 e.2
    exfalso; omega
  · exact Prod.ext (Fin.ext (inj i.2 j.2 e.1)) rfl

/-- **Each gap is counted twice** by the ordered consecutive pairs. -/
theorem sum_cons (ha2 : a ^ 2 < 1) (hk : 3 ≤ R.k) (f : Eu 3 × Eu 3 → ℝ) :
    ∑ q ∈ R.cons, f q = ∑ i : Fin R.k, (f (R.pt i, R.pt ((i : ℕ) + 1)) +
      f (R.pt ((i : ℕ) + 1), R.pt i)) := by
  rw [cons, sum_image fun u _ v _ e => R.consMap_injective ha2 hk e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [consMap]

/-! ## Non-consecutive tight neighbours -/

/-- **Non-consecutive tight neighbours have no second common tight neighbour**: if `s + 1 < t`
and `(s, t) ≠ (0, k - 1)`, no `p' ∈ S \ {x}` is tight to both `pt s` and `pt t`. Otherwise the
sinusoid `θ ↦ ⟪p', L⁻¹ ringPt θ⟫ + a`, nonnegative at all tight neighbours of `x`, vanishes at
`θ_s` and `θ_t` and hence (`sinusoid_zero`) at `θ_{s+1}`, giving three common tight neighbours of
`x` and `p'`. -/
theorem not_common_of_gap (hS : IsStressedSet S a) (ha0 : 0 < a) (ha1 : a < 1) {s t : ℕ}
    (hst : s + 1 < t) (htk : t < R.k) (hend : ¬(s = 0 ∧ t + 1 = R.k)) {p' : Eu 3}
    (hp'S : p' ∈ S) (hp'x : p' ≠ x) (h1 : ⟪R.pt s, p'⟫ = -a) (h2 : ⟪R.pt t, p'⟫ = -a) :
    False := by
  classical
  have hk : 0 < R.k := by omega
  have ha2 : a ^ 2 < 1 := by nlinarith
  set v := R.L p'
  set A := √(1 - a ^ 2) * v 0
  set B := √(1 - a ^ 2) * v 1
  set C := a - a * v 2
  have hF : ∀ n, ⟪R.pt n, p'⟫ + a = A * cos (R.θN n) + B * sin (R.θN n) + C := by
    intro n; rw [R.inner_pt_left, inner_ringPt_left]; ring
  have hnn : ∀ n, -a ≤ ⟪R.pt n, p'⟫ := by
    intro n
    have hmem := (mem_tightNbrs.mp (R.pt_mem hk n)).1
    by_cases e : R.pt n = p'
    · rw [e, real_inner_self_eq_norm_sq, hS.2.1 p' hp'S]; linarith
    · exact hS.2.2.1 _ hmem _ hp'S e
  have hmono := R.θN_strictMono hk
  have hspread : ∀ m n, m < R.k → n < R.k → R.θN n - R.θN m < 2 * π := by
    intro m n hm hn
    rw [R.θN_of_lt hm, R.θN_of_lt hn]; exact R.spread _ _
  have hz : ⟪R.pt (s + 1), p'⟫ + a = 0 := by
    rw [hF]
    refine sinusoid_zero (α := R.θN s) (β := R.θN t) (hmono (by omega)) (hmono hst) ?_
      (by rw [← hF, h1]; ring) (by rw [← hF, h2]; ring) (by rw [← hF]; linarith [hnn (s + 1)])
      (δ := if 0 < s then R.θN 0 else R.θN (R.k - 1)) ?_
    · split_ifs with hs0
      · right
        exact ⟨by linarith [hspread 0 t (by omega) htk], hmono hs0⟩
      · left
        exact ⟨hmono (by omega), by linarith [hspread s (R.k - 1) (by omega) (by omega)]⟩
    · split_ifs <;> (rw [← hF]; linarith [hnn 0, hnn (R.k - 1)])
  -- three common tight neighbours of `x` and `p'`
  have htp : ∀ n, ⟪R.pt n, p'⟫ = -a → R.pt n ∈ tightNbrs S a x ∩ tightNbrs S a p' := by
    intro n hn
    refine mem_inter.mpr ⟨R.pt_mem hk n, mem_tightNbrs.mpr ⟨(mem_tightNbrs.mp
      (R.pt_mem hk n)).1, fun e => ?_, by rw [real_inner_comm]; exact hn⟩⟩
    rw [e, real_inner_self_eq_norm_sq, hS.2.1 p' hp'S] at hn
    linarith
  have hcard := card_inter_tightNbrs_le_two hS.2.1 ha0.ne' (Ne.symm hp'x)
  have h3 : 2 < (tightNbrs S a x ∩ tightNbrs S a p').card := by
    rw [two_lt_card_iff]
    refine ⟨R.pt s, R.pt (s + 1), R.pt t, htp s h1, htp (s + 1) (by linarith), htp t h2,
      fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := R.pt_inj ha2 (by omega) (by omega) e; omega
    · have := R.pt_inj ha2 (by omega) (by omega) e; omega
    · have := R.pt_inj ha2 (by omega) (by omega) e; omega
  omega

/-! ## Consecutive tight neighbours -/

/-- The apex direction of a gap: the tight neighbours of `x` are never farther along
`L⁻¹ (hDir ψ)`, `ψ` the mid-azimuth of the gap `i`, than the two ends of the gap. -/
theorem inner_hDir_le (hk : 0 < R.k) (i : Fin R.k) (j : Fin R.k) :
    cos (R.θ j - (R.θN i + R.θN (i + 1)) / 2) ≤ cos (R.gap i / 2) := by
  set ψ := (R.θN i + R.θN (i + 1)) / 2
  have hmono := R.θN_strictMono hk
  obtain ⟨n, hn1, hn2, hnθ⟩ : ∃ n : ℕ, (i : ℕ) + 1 ≤ n ∧ n ≤ (i : ℕ) + R.k ∧
      cos (R.θN n - ψ) = cos (R.θ j - ψ) := by
    rcases Nat.lt_or_ge (i : ℕ) j with hij | hij
    · exact ⟨j, by omega, by omega, by rw [R.θN_of_lt j.2]⟩
    · refine ⟨j + R.k, by omega, by omega, ?_⟩
      rw [R.θN_add_k hk, R.θN_of_lt j.2, show R.θ ⟨j, j.2⟩ + 2 * π - ψ = (R.θ j - ψ) + 2 * π by
        simp; ring, cos_add_two_pi]
  rw [← hnθ]
  have l1 := hmono.monotone hn1
  have l2 := hmono.monotone hn2
  have e2 := R.θN_add_k hk i
  have hg := R.gap_pos i
  have hgπ : R.gap i = R.θN (i + 1) - R.θN i := rfl
  exact cos_le_cos_of_mem (by linarith) (by simp only [ψ]; linarith)
    (by simp only [ψ]; linarith)

/-- **Consecutive tight neighbours have a second common tight neighbour** `x' ≠ x`, given the
polar-body identity `{w | ∀ z ∈ S, -a ≤ ⟪z, w⟫} ⊆ conv S` (which follows from Katz's tiling,
`polarBody_eq_convexHull`). The edge `[pt i, pt (i+1)]` of `F_x` lies in a second facet of
`conv S`: otherwise a point just beyond the edge, in the plane of `F_x`, would lie in the polar
body, hence in `conv S ∩ {⟪x, ·⟫ = -a} = F_x`, which it does not. -/
theorem exists_common (hS : IsStressedSet S a) (ha0 : 0 < a) (ha1 : a < 1) (hx : x ∈ S)
    (hpol : polarBody S a ⊆ convexHull ℝ (S : Set (Eu 3))) (hk : 0 < R.k) (i : Fin R.k) :
    ∃ p' ∈ S, p' ≠ x ∧ ⟪R.pt i, p'⟫ = -a ∧ ⟪R.pt ((i : ℕ) + 1), p'⟫ = -a := by
  classical
  by_contra hno
  push Not at hno
  have ha2 : a ^ 2 < 1 := by nlinarith
  set y := R.pt i
  set y' := R.pt ((i : ℕ) + 1)
  set ψ := (R.θN i + R.θN (i + 1)) / 2
  set n := R.L.symm (hDir ψ)
  set m : Eu 3 := (1 / 2 : ℝ) • (y + y') with hmdef
  clear_value m
  set s0 := √(1 - a ^ 2)
  set M0 := s0 * cos (R.gap i / 2)
  have hgap : R.gap i = R.θN (i + 1) - R.θN i := rfl
  have hn1 : ‖n‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_hDir]
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn1, one_pow]
  have hxn : ⟪x, n⟫ = 0 := by
    rw [← LinearIsometryEquiv.inner_map_map R.L, LinearIsometryEquiv.apply_symm_apply, R.hL,
      inner_zN_hDir]
  have hptn : ∀ k, ⟪R.pt k, n⟫ = s0 * cos (R.θN k - ψ) := by
    intro k
    rw [pt, LinearIsometryEquiv.inner_map_map, inner_ringPt_hDir]
  have hmn : ⟪n, m⟫ = M0 := by
    rw [real_inner_comm, hmdef, inner_smul_left, inner_add_left, hptn, hptn]
    simp only [RCLike.conj_to_real, M0]
    have e1 : R.θN i - ψ = -(R.gap i / 2) := by simp only [ψ]; rw [hgap]; ring
    have e2 : R.θN ((i : ℕ) + 1) - ψ = R.gap i / 2 := by simp only [ψ]; rw [hgap]; ring
    rw [e1, e2, cos_neg]; ring
  have hTn : ∀ u ∈ tightNbrs S a x, ⟪n, u⟫ ≤ M0 := by
    intro u hu
    obtain ⟨k, hk', rfl⟩ := R.exists_pt hu
    rw [real_inner_comm, hptn, R.θN_of_lt hk']
    exact mul_le_mul_of_nonneg_left (R.inner_hDir_le hk i ⟨k, hk'⟩) (sqrt_nonneg _)
  have hy : y ∈ S := (mem_tightNbrs.mp (R.pt_mem hk _)).1
  have hy' : y' ∈ S := (mem_tightNbrs.mp (R.pt_mem hk _)).1
  have hxy : ⟪x, y⟫ = -a := (mem_tightNbrs.mp (R.pt_mem hk _)).2.2
  have hxy' : ⟪x, y'⟫ = -a := (mem_tightNbrs.mp (R.pt_mem hk _)).2.2
  have hge : ∀ z ∈ S, ∀ w ∈ S, -a ≤ ⟪z, w⟫ := by
    intro z hz w hw
    by_cases e : z = w
    · rw [e, real_inner_self_eq_norm_sq, hS.2.1 w hw]; linarith
    · exact hS.2.2.1 z hz w hw e
  have hxm : ⟪x, m⟫ = -a := by
    rw [hmdef, inner_smul_right, inner_add_right, hxy, hxy']; ring
  have hstrict : ∀ z ∈ S, z ≠ x → -a < ⟪z, m⟫ := by
    intro z hz hzx
    rw [hmdef, inner_smul_right, inner_add_right]
    have a1 := hge z hz y hy
    have a2 := hge z hz y' hy'
    by_contra hc
    push Not at hc
    have b1 : ⟪z, y⟫ = -a := by linarith
    have b2 : ⟪z, y'⟫ = -a := by linarith
    exact hno z hz hzx (by rw [real_inner_comm]; exact b1) (by rw [real_inner_comm]; exact b2)
  -- a uniform margin
  obtain ⟨ε, hε0, hε⟩ : ∃ ε > 0, ∀ z ∈ S, z ≠ x → ε ≤ ⟪z, m⟫ + a := by
    set f : Eu 3 → ℝ := fun z => if z = x then 1 else ⟪z, m⟫ + a
    obtain ⟨z0, hz0, hmin⟩ := S.exists_min_image f ⟨x, hx⟩
    refine ⟨f z0, ?_, fun z hz hzx => ?_⟩
    · simp only [f]; split_ifs with h
      · norm_num
      · linarith [hstrict z0 hz0 h]
    · have := hmin z hz; simp only [f, hzx, ↓reduceIte] at this; exact this
  set c := m + ε • n
  have hcpol : c ∈ polarBody S a := by
    intro z hz
    rw [inner_add_right, inner_smul_right]
    by_cases hzx : z = x
    · rw [hzx, hxm, hxn]; simp
    · have hzn : -1 ≤ ⟪z, n⟫ := by
        have := abs_real_inner_le_norm z n
        rw [hS.2.1 z hz, hn1, one_mul] at this
        linarith [neg_abs_le ⟪z, n⟫]
      have := hε z hz hzx
      nlinarith
  have hcF : c ∈ tightFace S a x := by
    rw [tightFace_eq hS.2.1 hS.2.2.1 (by linarith) hx]
    refine ⟨hpol hcpol, ?_⟩
    rw [inner_add_right, inner_smul_right, hxm, hxn]; ring
  have hle := inner_le_of_mem_convexHull hTn hcF
  rw [inner_add_right, inner_smul_right, hmn, hnn] at hle
  linarith

/-- **Consecutive pairs of tight neighbours**, characterized without azimuths: given the
polar-body identity, `(y, y')` is an ordered pair of consecutive tight neighbours of `x` iff
`y ≠ y'` are tight neighbours of `x` with a common tight neighbour `p' ∈ S \ {x}`. -/
theorem mem_cons_iff (hS : IsStressedSet S a) (ha0 : 0 < a) (ha1 : a < 1) (hx : x ∈ S)
    (hpol : polarBody S a ⊆ convexHull ℝ (S : Set (Eu 3))) (hk : 3 ≤ R.k) {y y' : Eu 3} :
    (y, y') ∈ R.cons ↔ y ∈ tightNbrs S a x ∧ y' ∈ tightNbrs S a x ∧ y ≠ y' ∧
      ∃ p' ∈ S, p' ≠ x ∧ ⟪y, p'⟫ = -a ∧ ⟪y', p'⟫ = -a := by
  classical
  have hk0 : 0 < R.k := by omega
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hne : ∀ i : Fin R.k, R.pt i ≠ R.pt ((i : ℕ) + 1) := by
    intro i e
    rw [R.pt_succ_eq hk0] at e
    have := R.pt_inj ha2 i.2 (R.succIdx_lt hk0 i) e
    have := R.succIdx_cases i
    omega
  constructor
  · intro hq
    obtain ⟨⟨i, b⟩, -, e⟩ := mem_image.mp hq
    obtain ⟨p', hp'S, hp'x, h1, h2⟩ := R.exists_common hS ha0 ha1 hx hpol hk0 i
    cases b <;> simp only [consMap, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at e <;>
      obtain ⟨rfl, rfl⟩ := e
    · exact ⟨R.pt_mem hk0 _, R.pt_mem hk0 _, (hne i).symm, p', hp'S, hp'x, h2, h1⟩
    · exact ⟨R.pt_mem hk0 _, R.pt_mem hk0 _, hne i, p', hp'S, hp'x, h1, h2⟩
  · rintro ⟨hy, hy', hyy, p', hp'S, hp'x, h1, h2⟩
    obtain ⟨s, hs, rfl⟩ := R.exists_pt hy
    obtain ⟨t, ht, rfl⟩ := R.exists_pt hy'
    have hst : s ≠ t := fun e => hyy (by rw [e])
    have hmem : ∀ ib : Fin R.k × Bool, R.consMap ib ∈ R.cons :=
      fun ib => mem_image_of_mem _ (mem_univ _)
    rcases Nat.lt_or_gt_of_ne hst with hlt | hlt
    · by_cases h1' : t = s + 1
      · subst h1'
        have := hmem (⟨s, hs⟩, true); simpa [consMap] using this
      · by_cases h2' : s = 0 ∧ t + 1 = R.k
        · obtain ⟨rfl, hk'⟩ := h2'
          have := hmem (⟨t, ht⟩, false)
          simp only [consMap, Bool.false_eq_true, ↓reduceIte] at this
          rwa [show t + 1 = 0 + R.k by omega, R.pt_add_k hk0] at this
        · exact (R.not_common_of_gap hS ha0 ha1 (by omega) ht h2' hp'S hp'x h1 h2).elim
    · by_cases h1' : s = t + 1
      · subst h1'
        have := hmem (⟨t, ht⟩, false); simpa [consMap] using this
      · by_cases h2' : t = 0 ∧ s + 1 = R.k
        · obtain ⟨rfl, hk'⟩ := h2'
          have := hmem (⟨s, hs⟩, true)
          simp only [consMap, ↓reduceIte] at this
          rwa [show s + 1 = 0 + R.k by omega, R.pt_add_k hk0] at this
        · exact (R.not_common_of_gap hS ha0 ha1 (by omega) hs h2' hp'S hp'x h2 h1).elim

end PolarRep

end SphericalRips
