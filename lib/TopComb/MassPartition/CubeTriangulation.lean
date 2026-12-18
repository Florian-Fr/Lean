module

public import TopComb.Nerve.ProductChains
public import TopComb.MassPartition.Scheme

@[expose] public section

/-!
# A `W_k`-equivariant triangulation of `(S^d)^k` with `Y^{>1}` a subcomplex

Let `V = {0 < +, 0 < −}` (`Vee`), a poset whose order complex is the segment `[−1, 1]`
(`0 ↦ 0`, `± ↦ ±1`). By the product theorem for order complexes (`ProductChains`), the order
complex of `V^{d+1}` is the cube `[−1, 1]^{d+1}`: a point `y` goes to
`(y_j(+) − y_j(−))_j`, where `y_j` is the `j`-th marginal (`blk`). The chains that avoid the least
element `0` triangulate the boundary of the cube, and radial projection identifies it with `S^d`.
Taking `k` factors, `T = Δ((V^{d+1} ∖ 0)^k)` (`tri d k`, the chains of `Cell d k` all of whose
elements have nonzero blocks) triangulates `(S^d)^k = Y_{d,k}`:

* `triHomeo d k : Realization (tri d k) ≃ₜ (Fin k → Sphere d)`, the point `z` going to
  `(‖v_s‖⁻¹ v_s)_s` with `v_s = blk (marg z s)` (`xi`);
* `xi_pAct`: it is `W_k`-equivariant, for `W_k` acting on `Cell d k` by `wkAct` (signs negate a
  block, permutations permute the blocks) and on `(S^d)^k` by `wkAct`;
* `mem_freeConfig_triHomeo_iff`: `Y_{d,k}^{>1}`, the complement of `Z_{d,k} = freeConfig d k`, is
  the subcomplex `lcx d k` of the chains along which two blocks agree (`c_s = c_r`) or are
  opposite (`c_s = −c_r`) at every element.

This is the triangulation of arXiv:1502.02975, Section 6 (step 1 of the plan for Theorem 6.1):
`V^{d+1} ∖ 0` is the face poset of the boundary of the cross-polytope (a face is a set of signed
coordinates without opposite pairs), and `T` is the order complex of the product of `k` copies of
it.
-/

noncomputable section

open Finset TopComb.AKS TopComb.ProductChains Classical

namespace TopComb.MassPartition

/-- The poset `{0 < +, 0 < −}`, whose order complex is a segment. -/
inductive Vee
  | zero
  | pos
  | neg
  deriving DecidableEq

namespace Vee

instance : Fintype Vee where
  elems := {zero, pos, neg}
  complete a := by cases a <;> simp

instance : PartialOrder Vee where
  le a b := a = zero ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with h | rfl
    · exact Or.inl h
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl
    · rcases hba with h | h <;> exact h.symm
    · rfl

theorem le_def {a b : Vee} : a ≤ b ↔ a = zero ∨ a = b := Iff.rfl

instance : InvolutiveNeg Vee where
  neg
    | zero => zero
    | pos => neg
    | neg => pos
  neg_neg a := by cases a <;> rfl

@[simp] theorem neg_zero' : -zero = zero := rfl
@[simp] theorem neg_pos' : -pos = neg := rfl
@[simp] theorem neg_neg' : -neg = pos := rfl

theorem neg_le_neg {a b : Vee} (h : a ≤ b) : -a ≤ -b := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact le_rfl

theorem sum_univ (f : Vee → ℝ) : ∑ v, f v = f zero + f pos + f neg := by
  show ∑ v ∈ ({zero, pos, neg} : Finset Vee), f v = _
  simp [add_assoc]

/-- The point of the segment `|Δ(V)|` with coordinate `t ∈ [−1, 1]`. -/
def pt (t : ℝ) : Vee → ℝ
  | zero => 1 - |t|
  | pos => max t 0
  | neg => max (-t) 0

theorem pt_mem {t : ℝ} (ht : |t| ≤ 1) : pt t ∈ Realization (chains Vee) := by
  have h1 : ∑ v, pt t v = 1 := by
    rw [sum_univ]
    simp only [pt]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  refine ⟨fun v => ?_, h1, supp_nonempty_of_sum h1, ?_⟩
  · cases v <;> simp only [pt] <;> first | linarith | exact le_max_right _ _
  · intro a ha b hb hab
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
      try (first | exact Or.inl (Or.inl rfl) | exact Or.inr (Or.inl rfl) | exact absurd rfl hab)
    all_goals
      exfalso
      rw [mem_coe, mem_supp] at ha hb
      simp only [pt] at ha hb
      rcases le_total 0 t with h | h
      · first | exact hb (max_eq_right (by linarith)) | exact ha (max_eq_right (by linarith))
      · first | exact ha (max_eq_right h) | exact hb (max_eq_right h)

/-- A point of `|Δ(V)|` is `pt` of its coordinate. -/
theorem eq_pt {w : Vee → ℝ} (hw : w ∈ Realization (chains Vee)) : w = pt (w pos - w neg) := by
  obtain ⟨h0, h1, -, hch⟩ := hw
  rw [sum_univ] at h1
  have hpn : w pos = 0 ∨ w neg = 0 := by
    by_contra h
    push Not at h
    rcases hch (mem_coe.2 (mem_supp.2 h.1)) (mem_coe.2 (mem_supp.2 h.2)) (by decide) with h' | h'
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
  funext v
  have hp := h0 pos
  have hn := h0 neg
  cases v
  · show w zero = 1 - |w pos - w neg|
    rcases hpn with h | h
    · rw [h, zero_sub, abs_neg, abs_of_nonneg hn]; linarith
    · rw [h, sub_zero, abs_of_nonneg hp]; linarith
  · show w pos = max (w pos - w neg) 0
    rcases hpn with h | h
    · rw [h, zero_sub, max_eq_right (by linarith)]
    · rw [h, sub_zero, max_eq_left hp]
  · show w neg = max (-(w pos - w neg)) 0
    rcases hpn with h | h
    · rw [h, zero_sub, neg_neg, max_eq_left hn]
    · rw [h, sub_zero, max_eq_right (by linarith)]

theorem pt_pos_sub_neg (t : ℝ) : pt t pos - pt t neg = t := by
  simp only [pt]
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

end Vee

open Vee

variable {d k : ℕ}

/-- The vertices of the cube complex: `V^{d+1}`. -/
abbrev Q (d : ℕ) := Fin (d + 1) → Vee

/-- The least element of `V^{d+1}` (the center of the cube). -/
def qbot : Q d := fun _ => .zero

/-- The cube coordinates of a point of `|Δ(V^{d+1})|`. -/
def blk (y : Q d → ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun j => marg y j .pos - marg y j .neg

@[simp] theorem blk_apply (y : Q d → ℝ) (j : Fin (d + 1)) :
    blk y j = marg y j .pos - marg y j .neg := rfl

theorem continuous_blk : Continuous (blk (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (continuous_marg j _).sub (continuous_marg j _))

theorem marg_eq_pt {y : Q d → ℝ} (hy : y ∈ Realization (chains (Q d))) (j : Fin (d + 1)) :
    marg y j = pt (blk y j) :=
  eq_pt (marg_mem hy j)

theorem abs_blk {y : Q d → ℝ} (hy : y ∈ Realization (chains (Q d))) (j : Fin (d + 1)) :
    |blk y j| = 1 - marg y j .zero := by
  rw [marg_eq_pt hy j]
  simp [pt]

theorem abs_blk_le {y : Q d → ℝ} (hy : y ∈ Realization (chains (Q d))) (j : Fin (d + 1)) :
    |blk y j| ≤ 1 := by
  rw [abs_blk hy]
  linarith [marg_nonneg hy.1 j .zero]

/-- A point of `|Δ(V^{d+1})|` lies on the boundary of the cube iff its chain avoids the center. -/
theorem qbot_notMem_supp_iff {y : Q d → ℝ} (hy : y ∈ Realization (chains (Q d))) :
    qbot ∉ supp y ↔ ∃ j, marg y j .zero = 0 := by
  obtain ⟨h0, -, hne, hch⟩ := hy
  constructor
  · intro hb
    obtain ⟨m, hm, hmin⟩ := (supp y).exists_minimal hne
    have hm' : ∀ c ∈ supp y, m ≤ c := by
      intro c hc
      rcases eq_or_ne m c with h | h
      · exact h.le
      rcases hch hm hc h with h' | h'
      · exact h'
      · exact hmin hc h'
    have : m ≠ qbot := fun h => hb (h ▸ hm)
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ .zero := by
      by_contra h
      push Not at h
      exact this (funext h)
    refine ⟨j, ?_⟩
    by_contra h
    obtain ⟨c, hc, hcj⟩ := (mem_supp_marg h0 j .zero).1 (mem_supp.2 h)
    rcases hm' c hc j with h' | h'
    · exact hj h'
    · exact hj (h'.trans hcj)
  · rintro ⟨j, hj⟩ hb
    exact (mem_supp.1 ((mem_supp_marg h0 j .zero).2 ⟨qbot, hb, rfl⟩)) hj

/-- Normalization to the unit sphere. -/
def sph (v : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) := ‖v‖⁻¹ • v

/-- Two vectors of sup-norm one with the same direction are equal. -/
theorem eq_of_sph_eq {v w : EuclideanSpace ℝ (Fin (d + 1))} (hv : ∃ j, |v j| = 1)
    (hv' : ∀ j, |v j| ≤ 1) (hw : ∃ j, |w j| = 1) (hw' : ∀ j, |w j| ≤ 1) (h : sph v = sph w) :
    v = w := by
  have hv0 : v ≠ 0 := by
    rintro rfl; obtain ⟨j, hj⟩ := hv; simp at hj
  have hw0 : w ≠ 0 := by
    rintro rfl; obtain ⟨j, hj⟩ := hw; simp at hj
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set l := ‖v‖ * ‖w‖⁻¹ with hl
  have hlpos : 0 < l := mul_pos hnv (inv_pos.2 hnw)
  have hvw : v = l • w := by
    have := congrArg (‖v‖ • ·) h
    simp only [sph, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul] at this
    rw [this, hl]
  have hcoord : ∀ j, v j = l * w j := fun j => by rw [hvw]; rfl
  obtain ⟨j₀, hj₀⟩ := hv
  obtain ⟨j₁, hj₁⟩ := hw
  have h1 : 1 ≤ l := by
    have := hw' j₀
    rw [hcoord, abs_mul, abs_of_pos hlpos] at hj₀
    nlinarith
  have h2 : l ≤ 1 := by
    have := hv' j₁
    rw [hcoord, abs_mul, abs_of_pos hlpos, hj₁] at this
    linarith
  rw [hvw, le_antisymm h2 h1, one_smul]

theorem norm_sph {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : v ≠ 0) : ‖sph v‖ = 1 := by
  rw [sph, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem sph_smul {v : EuclideanSpace ℝ (Fin (d + 1))} {a : ℝ} (ha : 0 < a) :
    sph (a • v) = sph v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  simp only [sph, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, mul_inv_rev]
  rw [mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem sph_neg (v : EuclideanSpace ℝ (Fin (d + 1))) : sph (-v) = -sph v := by
  simp [sph]

/-! ## The complex `T` and the map `|T| → (S^d)^k` -/

/-- The vertices of `T`: `k`-tuples of elements of `V^{d+1}`. -/
abbrev Cell (d k : ℕ) := Fin k → Q d

/-- The triangulation `T` of `(S^d)^k`: chains of `(V^{d+1})^k` whose elements have no block
equal to the center `0`. -/
def tri (d k : ℕ) : Set (Finset (Cell d k)) :=
  {C | C ∈ chains (Cell d k) ∧ ∀ c ∈ C, ∀ s, c s ≠ qbot}

/-- The map `|T| → (S^d)^k`, block by block. -/
def xi (z : Cell d k → ℝ) (s : Fin k) : EuclideanSpace ℝ (Fin (d + 1)) := sph (blk (marg z s))

theorem mem_chains_of_mem_tri {z : Cell d k → ℝ} (hz : z ∈ Realization (tri d k)) :
    z ∈ Realization (chains (Cell d k)) :=
  ⟨hz.1, hz.2.1, hz.2.2.1⟩

theorem qbot_notMem_supp_marg {z : Cell d k → ℝ} (hz : z ∈ Realization (tri d k)) (s : Fin k) :
    qbot ∉ supp (marg z s) := by
  intro h
  obtain ⟨c, hc, hcs⟩ := (mem_supp_marg hz.1 s qbot).1 h
  exact hz.2.2.2 c hc s hcs

theorem exists_abs_blk_eq_one {z : Cell d k → ℝ} (hz : z ∈ Realization (tri d k)) (s : Fin k) :
    ∃ j, |blk (marg z s) j| = 1 := by
  have hm := marg_mem (mem_chains_of_mem_tri hz) s
  obtain ⟨j, hj⟩ := (qbot_notMem_supp_iff hm).1 (qbot_notMem_supp_marg hz s)
  exact ⟨j, by rw [abs_blk hm, hj, sub_zero]⟩

theorem blk_ne_zero {z : Cell d k → ℝ} (hz : z ∈ Realization (tri d k)) (s : Fin k) :
    blk (marg z s) ≠ 0 := by
  intro h
  obtain ⟨j, hj⟩ := exists_abs_blk_eq_one hz s
  rw [h] at hj
  simp at hj

theorem norm_xi {z : Cell d k → ℝ} (hz : z ∈ Realization (tri d k)) (s : Fin k) :
    ‖xi z s‖ = 1 :=
  norm_sph (blk_ne_zero hz s)

theorem continuousOn_xi (s : Fin k) : ContinuousOn (fun z => xi z s) (Realization (tri d k)) := by
  have hb : Continuous fun z : Cell d k → ℝ => blk (marg z s) :=
    continuous_blk.comp (continuous_pi fun q => continuous_marg s q)
  have hn : ContinuousOn (fun z : Cell d k → ℝ => ‖blk (marg z s)‖⁻¹) (Realization (tri d k)) :=
    hb.norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 (blk_ne_zero hz s)
  exact hn.smul hb.continuousOn

/-- The block map is injective on `|Δ(V^{d+1})|`. -/
theorem eq_of_blk_eq {y y' : Q d → ℝ} (hy : y ∈ Realization (chains (Q d)))
    (hy' : y' ∈ Realization (chains (Q d))) (h : blk y = blk y') : y = y' :=
  eq_of_marg_eq hy.1 hy'.1 hy.2.2.2 hy'.2.2.2 fun j => by
    rw [marg_eq_pt hy, marg_eq_pt hy', h]

theorem marg_eq_of_xi_eq {z z' : Cell d k → ℝ} (hz : z ∈ Realization (tri d k))
    (hz' : z' ∈ Realization (tri d k)) {s s' : Fin k} (h : xi z s = xi z' s') :
    marg z s = marg z' s' := by
  have hm := marg_mem (mem_chains_of_mem_tri hz) s
  have hm' := marg_mem (mem_chains_of_mem_tri hz') s'
  exact eq_of_blk_eq hm hm' (eq_of_sph_eq (exists_abs_blk_eq_one hz s) (abs_blk_le hm)
    (exists_abs_blk_eq_one hz' s') (abs_blk_le hm') h)

theorem xi_injOn [NeZero k] {z z' : Cell d k → ℝ} (hz : z ∈ Realization (tri d k))
    (hz' : z' ∈ Realization (tri d k)) (h : xi z = xi z') : z = z' :=
  eq_of_marg_eq hz.1 hz'.1 hz.2.2.1.2 hz'.2.2.1.2 fun s =>
    marg_eq_of_xi_eq hz hz' (congrFun h s)

theorem xi_surj [NeZero k] {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))} (hx : ∀ s, ‖x s‖ = 1) :
    ∃ z ∈ Realization (tri d k), xi z = x := by
  have hx0 : ∀ s, x s ≠ 0 := fun s h => by simpa [h] using hx s
  -- the sup-norms
  let M : Fin k → ℝ := fun s => univ.sup' univ_nonempty fun j => |x s j|
  have hM : ∀ s, ∃ j, |x s j| = M s := fun s => by
    obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty fun j => |x s j|
    exact ⟨j, hj.symm⟩
  have hMle : ∀ s j, |x s j| ≤ M s := fun s j => le_sup' (fun j => |x s j|) (mem_univ j)
  have hMpos : ∀ s, 0 < M s := by
    intro s
    by_contra h
    push Not at h
    refine hx0 s (PiLp.ext fun j => ?_)
    have := (abs_nonneg (x s j)).trans ((hMle s j).trans h)
    have h' : |x s j| = 0 := le_antisymm ((hMle s j).trans h) (abs_nonneg _)
    simpa using h'
  let t : Fin k → Fin (d + 1) → ℝ := fun s j => x s j / M s
  have ht : ∀ s j, |t s j| ≤ 1 := fun s j => by
    simp only [t, abs_div, abs_of_pos (hMpos s)]
    exact (div_le_one (hMpos s)).2 (hMle s j)
  have hy : ∀ s, ∃ y ∈ Realization (chains (Q d)), ∀ j, marg y j = pt (t s j) :=
    fun s => exists_marg_eq fun j => pt_mem (ht s j)
  choose y hy hym using hy
  obtain ⟨z, hz, hzm⟩ := exists_marg_eq hy
  have hztri : z ∈ Realization (tri d k) := by
    refine ⟨hz.1, hz.2.1, ⟨hz.2.2.1, hz.2.2.2⟩, fun c hc s hcs => ?_⟩
    have hb : qbot ∈ supp (y s) := by
      rw [← hzm s]
      exact (mem_supp_marg hz.1 s qbot).2 ⟨c, hc, hcs⟩
    refine (qbot_notMem_supp_iff (hy s)).2 ?_ hb
    obtain ⟨j, hj⟩ := hM s
    refine ⟨j, ?_⟩
    rw [hym s j]
    simp only [pt, t, abs_div, abs_of_pos (hMpos s), hj, div_self (hMpos s).ne', sub_self]
  refine ⟨z, hztri, funext fun s => ?_⟩
  have hblk : blk (marg z s) = (M s)⁻¹ • x s := by
    ext j
    rw [blk_apply, hzm s, hym s j, pt_pos_sub_neg]
    simp [t, div_eq_inv_mul]
  rw [xi, hblk, sph_smul (inv_pos.2 (hMpos s)), sph, hx s, inv_one, one_smul]

theorem isCompact_realization_tri : IsCompact (Realization (tri d k)) := by
  have heq : Realization (tri d k) = ⋃ C ∈ tri d k, face C := by
    ext z
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hz
      exact ⟨supp z, hz.2.2, mem_face_supp hz.1 hz.2.1⟩
    · rintro ⟨C, hC, hzC⟩
      have hs := supp_subset_of_mem_face hzC
      refine ⟨hzC.1, hzC.2.1, ⟨supp_nonempty_of_sum hzC.2.1, ?_⟩, fun c hc => hC.2 c (hs hc)⟩
      exact hC.1.2.mono (by exact_mod_cast hs)
  rw [heq]
  refine (Set.toFinite (tri d k)).isCompact_biUnion fun C _ => ?_
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_face C) fun z hz u _ => ⟨hz.1 u, ?_⟩
  calc z u = ∑ v ∈ {u}, z v := by simp
    _ ≤ ∑ v, z v := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hz.1 v
    _ = 1 := hz.2.1

/-- **The triangulation** `|T| ≃ₜ (S^d)^k`. -/
def triHomeo (d k : ℕ) [NeZero k] : Realization (tri d k) ≃ₜ (Fin k → Examples.Sphere d) :=
  have : CompactSpace (Realization (tri d k)) :=
    isCompact_iff_compactSpace.1 isCompact_realization_tri
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun z s => ⟨xi z.1 s, mem_sphere_zero_iff_norm.2 (norm_xi z.2 s)⟩)
      ⟨fun z z' h => Subtype.ext (xi_injOn z.2 z'.2 (funext fun s =>
          congrArg Subtype.val (congrFun h s))),
        fun x => by
          obtain ⟨z, hz, hzx⟩ := xi_surj (x := fun s => (x s : EuclideanSpace ℝ (Fin (d + 1))))
            fun s => mem_sphere_zero_iff_norm.1 (x s).2
          exact ⟨⟨z, hz⟩, funext fun s => Subtype.ext (congrFun hzx s)⟩⟩)
    (continuous_pi fun s => ((continuousOn_xi s).comp_continuous continuous_subtype_val
      fun z => z.2).subtype_mk _)

theorem triHomeo_apply [NeZero k] (z : Realization (tri d k)) (s : Fin k) :
    (triHomeo d k z s : EuclideanSpace ℝ (Fin (d + 1))) = xi z.1 s := rfl

/-! ## Equivariance -/

/-- `W_k` acts on the vertices of `T`: `(β ⋊ σ) · c = ((−1)^{β_s} c_{σ⁻¹ s})_s`. -/
instance instMulActionWkCell : MulAction (Wk k) (Cell d k) where
  smul := wkAct
  one_smul := isGroupAct_wkAct.one
  mul_smul := isGroupAct_wkAct.mul

theorem wk_smul_cell (g : Wk k) (c : Cell d k) : g • c = wkAct g c := rfl

theorem signFlip_le_signFlip {a b : Q d} (b' : ZMod 2) (h : a ≤ b) :
    signFlip b' a ≤ signFlip b' b := by
  rcases zmod2_cases b' with rfl | rfl
  · simpa using h
  · simp only [signFlip_one]
    exact fun j => Vee.neg_le_neg (h j)

theorem smul_le_smul {a b : Cell d k} (g : Wk k) (h : a ≤ b) : g • a ≤ g • b := fun _ =>
  signFlip_le_signFlip _ (h _)

theorem signFlip_eq_qbot_iff (b : ZMod 2) (q : Q d) : signFlip b q = qbot ↔ q = qbot := by
  rcases zmod2_cases b with rfl | rfl
  · simp
  · simp only [signFlip_one]
    constructor
    · intro h
      funext j
      have := congrFun h j
      simp only [Pi.neg_apply, qbot] at this ⊢
      revert this
      cases q j <;> simp
    · rintro rfl; rfl

theorem pAct_mem_tri {z : Cell d k → ℝ} (hz : z ∈ Realization (tri d k)) (g : Wk k) :
    pAct g z ∈ Realization (tri d k) := by
  obtain ⟨h0, h1, ⟨hne, hch⟩, hbot⟩ := hz
  have hsupp : ∀ c, c ∈ supp (pAct g z) ↔ g⁻¹ • c ∈ supp z := fun c => by simp [mem_supp, pAct]
  have hsum : ∑ c, pAct g z c = 1 := by
    rw [← h1]
    exact Equiv.sum_comp (MulAction.toPerm g⁻¹) z
  refine ⟨fun c => h0 _, hsum, ⟨supp_nonempty_of_sum hsum, ?_⟩, fun c hc s hcs => ?_⟩
  · intro a ha b hb hab
    rw [mem_coe, hsupp] at ha hb
    have hab' : g⁻¹ • a ≠ g⁻¹ • b := fun h => hab (smul_left_cancel _ h)
    rcases hch ha hb hab' with h | h
    · left; simpa using smul_le_smul g h
    · right; simpa using smul_le_smul g h
  · rw [hsupp] at hc
    have hc' : c = g • (g⁻¹ • c) := (smul_inv_smul g c).symm
    rw [hc', wk_smul_cell, wkAct, signFlip_eq_qbot_iff] at hcs
    exact hbot _ hc _ hcs

theorem signFlip_signFlip {α : Type*} [InvolutiveNeg α] (b : ZMod 2) (a : α) :
    signFlip b (signFlip b a) = a := by
  rcases zmod2_cases b with rfl | rfl <;> simp

theorem signFlip_eq_iff {α : Type*} [InvolutiveNeg α] (b : ZMod 2) (a q : α) :
    signFlip b a = q ↔ a = signFlip b q := by
  constructor
  · rintro rfl; rw [signFlip_signFlip]
  · rintro rfl; rw [signFlip_signFlip]

/-- The marginals of `g · z`. -/
theorem marg_pAct (g : Wk k) (z : Cell d k → ℝ) (s : Fin k) (q : Q d) :
    marg (pAct g z) s q =
      marg z (g.right.symm s) (signFlip (Multiplicative.toAdd g.left s) q) := by
  simp only [marg, sum_filter, pAct]
  rw [← Equiv.sum_comp (MulAction.toPerm g)]
  refine sum_congr rfl fun c _ => ?_
  simp only [MulAction.toPerm_apply, inv_smul_smul]
  simp only [wk_smul_cell, wkAct, signFlip_eq_iff]

theorem marg_comp_neg (y : Q d → ℝ) (j : Fin (d + 1)) (v : Vee) :
    marg (fun q => y (-q)) j v = marg y j (-v) := by
  simp only [marg, sum_filter]
  rw [← Equiv.sum_comp (Equiv.neg (Q d))]
  refine sum_congr rfl fun q _ => ?_
  simp only [Equiv.neg_apply, neg_neg, Pi.neg_apply, neg_eq_iff_eq_neg]

theorem blk_comp_neg (y : Q d → ℝ) : blk (fun q => y (-q)) = -blk y := by
  ext j
  simp only [blk_apply, marg_comp_neg, neg_pos', neg_neg', PiLp.neg_apply]
  ring

theorem blk_comp_signFlip (b : ZMod 2) (y : Q d → ℝ) :
    blk (fun q => y (signFlip b q)) = signFlip b (blk y) := by
  rcases zmod2_cases b with rfl | rfl
  · simp
  · simp only [signFlip_one]; exact blk_comp_neg y

theorem sph_signFlip (b : ZMod 2) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    sph (signFlip b v) = signFlip b (sph v) := by
  rcases zmod2_cases b with rfl | rfl
  · simp
  · simp only [signFlip_one]; exact sph_neg v

/-- **The map `|T| → (S^d)^k` is `W_k`-equivariant.** -/
theorem xi_pAct (g : Wk k) (z : Cell d k → ℝ) : xi (pAct g z) = wkAct g (xi z) := by
  funext s
  have : marg (pAct g z) s =
      fun q => marg z (g.right.symm s) (signFlip (Multiplicative.toAdd g.left s) q) :=
    funext (marg_pAct g z s)
  rw [xi, this, blk_comp_signFlip, sph_signFlip]
  rfl

theorem coe_wkAct_sphere (g : Wk k) (x : Fin k → Examples.Sphere d) (s : Fin k) :
    ((wkAct g x s : Examples.Sphere d) : EuclideanSpace ℝ (Fin (d + 1))) =
      wkAct g (fun t => (x t : EuclideanSpace ℝ (Fin (d + 1)))) s := by
  simp only [wkAct]
  rcases zmod2_cases (Multiplicative.toAdd g.left s) with h | h <;> rw [h] <;> simp

/-- The triangulation `|T| ≃ₜ (S^d)^k` is `W_k`-equivariant. -/
theorem triHomeo_pAct [NeZero k] (g : Wk k) (z : Realization (tri d k)) :
    triHomeo d k ⟨pAct g z.1, pAct_mem_tri z.2 g⟩ = wkAct g (triHomeo d k z) := by
  funext s
  apply Subtype.ext
  rw [triHomeo_apply, xi_pAct, coe_wkAct_sphere]
  rfl

/-! ## `Y^{>1}` is a subcomplex -/

/-- The subcomplex `L ⊆ T` of `Y_{d,k}^{>1}`: chains along which two blocks agree, or are
opposite, at every element. -/
def lcx (d k : ℕ) : Set (Finset (Cell d k)) :=
  {C | C ∈ tri d k ∧ ∃ s r, s ≠ r ∧ ((∀ c ∈ C, c s = c r) ∨ ∀ c ∈ C, c s = -c r)}

theorem lcx_subset_tri : lcx d k ⊆ tri d k := fun _ h => h.1

theorem lcx_isLowerSet {C C' : Finset (Cell d k)} (hC : C ∈ lcx d k) (hC' : C' ∈ tri d k)
    (h : C' ⊆ C) : C' ∈ lcx d k := by
  obtain ⟨-, s, r, hsr, h1 | h1⟩ := hC
  · exact ⟨hC', s, r, hsr, Or.inl fun c hc => h1 c (h hc)⟩
  · exact ⟨hC', s, r, hsr, Or.inr fun c hc => h1 c (h hc)⟩

theorem pAct_eq_of_wkAct_xi [NeZero k] {z : Cell d k → ℝ} (hz : z ∈ Realization (tri d k))
    {g : Wk k} (h : wkAct g (xi z) = xi z) : pAct g z = z :=
  xi_injOn (pAct_mem_tri hz g) hz (by rw [xi_pAct, h])

theorem le_smul_or_smul_le {z : Cell d k → ℝ} (hz : z ∈ Realization (tri d k)) {g : Wk k}
    (h : pAct g z = z) {c : Cell d k} (hc : c ∈ supp z) : c ≤ g • c ∨ g • c ≤ c := by
  have hgc : g • c ∈ supp z := by
    rw [← h, mem_supp, pAct, inv_smul_smul]
    exact mem_supp.1 hc
  by_cases heq : c = g • c
  · exact Or.inl heq.le
  · exact hz.2.2.1.2 hc hgc heq

theorem wkAct_swap_apply {α : Type*} [Neg α] (s r : Fin k) (x : Fin k → α) (t : Fin k) :
    wkAct (Wk.perm (Equiv.swap s r)) x t = x (Equiv.swap s r t) := by
  rw [wkAct_perm, Function.comp_apply, Equiv.symm_swap]

theorem wkAct_refl_apply {α : Type*} [InvolutiveNeg α] {s r : Fin k} (hsr : s ≠ r)
    (x : Fin k → α) (t : Fin k) :
    wkAct (Wk.flip s * Wk.flip r * Wk.perm (Equiv.swap s r)) x t =
      if t = s then -x r else if t = r then -x s else x t := by
  rw [isGroupAct_wkAct.mul, isGroupAct_wkAct.mul, wkAct_flip, wkAct_flip, wkAct_perm]
  by_cases hs : t = s
  · subst hs
    simp [hsr]
  · by_cases hr : t = r
    · subst hr
      simp [Function.update_apply, hs]
    · simp [Function.update_apply, hs, hr, Equiv.swap_apply_of_ne_of_ne hs hr]

theorem qneg_le {a b : Q d} (h : a ≤ b) : -a ≤ -b := fun j => Vee.neg_le_neg (h j)

theorem marg_eq_of_forall {z : Cell d k → ℝ} {s r : Fin k} (h : ∀ c ∈ supp z, c s = c r) :
    marg z s = marg z r := by
  funext q
  simp only [marg, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : z c = 0
  · simp [hc]
  · rw [h c (mem_supp.2 hc)]

theorem marg_eq_neg_of_forall {z : Cell d k → ℝ} {s r : Fin k} (h : ∀ c ∈ supp z, c s = -c r) :
    marg z s = fun q => marg z r (-q) := by
  funext q
  simp only [marg, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : z c = 0
  · simp [hc]
  · simp only [h c (mem_supp.2 hc), neg_eq_iff_eq_neg]

/-- **`Y^{>1}` is the subcomplex `L`**: two coordinates of the image of `z ∈ |T|` agree or are
opposite iff they do so along the whole support chain of `z`. -/
theorem xi_eq_or_iff [NeZero k] {z : Cell d k → ℝ} (hz : z ∈ Realization (tri d k)) {s r : Fin k}
    (hsr : s ≠ r) :
    (xi z s = xi z r ∨ xi z s = -xi z r) ↔
      ((∀ c ∈ supp z, c s = c r) ∨ ∀ c ∈ supp z, c s = -c r) := by
  constructor
  · rintro (h | h)
    · left
      have hfix : wkAct (Wk.perm (Equiv.swap s r)) (xi z) = xi z := by
        funext t
        rw [wkAct_swap_apply]
        by_cases hs : t = s
        · subst hs; rw [Equiv.swap_apply_left, h]
        · by_cases hr : t = r
          · subst hr; rw [Equiv.swap_apply_right, h]
          · rw [Equiv.swap_apply_of_ne_of_ne hs hr]
      intro c hc
      have h1 := le_smul_or_smul_le hz (pAct_eq_of_wkAct_xi hz hfix) hc
      simp only [wk_smul_cell] at h1
      rcases h1 with h1 | h1
      · have a := h1 s
        have b := h1 r
        rw [wkAct_swap_apply, Equiv.swap_apply_left] at a
        rw [wkAct_swap_apply, Equiv.swap_apply_right] at b
        exact le_antisymm a b
      · have a := h1 s
        have b := h1 r
        rw [wkAct_swap_apply, Equiv.swap_apply_left] at a
        rw [wkAct_swap_apply, Equiv.swap_apply_right] at b
        exact le_antisymm b a
    · right
      have hfix : wkAct (Wk.flip s * Wk.flip r * Wk.perm (Equiv.swap s r)) (xi z) = xi z := by
        funext t
        rw [wkAct_refl_apply hsr]
        by_cases hs : t = s
        · subst hs; simp [h]
        · by_cases hr : t = r
          · subst hr; simp [hs, h]
          · simp [hs, hr]
      intro c hc
      have h1 := le_smul_or_smul_le hz (pAct_eq_of_wkAct_xi hz hfix) hc
      simp only [wk_smul_cell] at h1
      rcases h1 with h1 | h1
      · have a := h1 s
        have b := qneg_le (h1 r)
        simp only [wkAct_refl_apply hsr, Ne.symm hsr, ↓reduceIte, neg_neg]
          at a b
        exact le_antisymm a b
      · have a := h1 s
        have b := qneg_le (h1 r)
        simp only [wkAct_refl_apply hsr, Ne.symm hsr, ↓reduceIte, neg_neg]
          at a b
        exact le_antisymm b a
  · rintro (h | h)
    · left
      rw [xi, xi, marg_eq_of_forall h]
    · right
      rw [xi, xi, marg_eq_neg_of_forall h, blk_comp_neg, sph_neg]

/-- **`Z_{d,k}` is the complement of `|L|`** under the triangulation. -/
theorem mem_freeConfig_triHomeo_iff [NeZero k] (z : Realization (tri d k)) :
    triHomeo d k z ∈ freeConfig d k ↔ supp z.1 ∉ lcx d k := by
  have hcoe : ∀ s r, (triHomeo d k z s = triHomeo d k z r ∨
      triHomeo d k z s = -triHomeo d k z r) ↔ (xi z.1 s = xi z.1 r ∨ xi z.1 s = -xi z.1 r) := by
    intro s r
    simp only [Subtype.ext_iff, triHomeo_apply, coe_neg_sphere]
  constructor
  · rintro hfree ⟨-, s, r, hsr, hL⟩
    have := (hcoe s r).2 ((xi_eq_or_iff z.2 hsr).2 hL)
    rcases this with h | h
    · exact (hfree s r hsr).1 h
    · exact (hfree s r hsr).2 h
  · intro hL s r hsr
    by_contra h
    rw [not_and_or, not_not, not_not] at h
    exact hL ⟨z.2.2.2, s, r, hsr, (xi_eq_or_iff z.2 hsr).1 ((hcoe s r).1 h)⟩

end TopComb.MassPartition
