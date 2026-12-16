module

public import TopComb.Index.Dihedral.Cell0
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
# Counting zeros on the cell `θ₀`

Let `(φ, ψ)` be a pair of maps on `(S^n)²` whose common zeros in the region
`{0 < x₀ < y₀}` (`region₀`) are finitely many, odd in number, and at which the Walsh coordinates
`coordMap φ ψ` form a local homeomorphism. Then the joined map in the angle chart of `θ₀`, read
in coordinates through any linear identification `ι` of the target, has odd degree on the cell
(`odd_degree_joinMap_cell₀`).

The zeros of the joined map on the cell correspond to those of `(φ, ψ)` in the region
(`ptOf_chart₀_mem_iff`, `exists_mem_cellDom₀_of_mem`): a zero of the joined map has `|x| = |y|`,
so it is `(x̂, ŷ)/√2`. Near such a zero, the joined map is injective (the joined map remembers
`|x|² − |y|²` and, up to a nonzero factor, the Walsh coordinates of `(x̂, ŷ)`), so by invariance
of domain (`IsOpen.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn`) it is a local
homeomorphism there. The parity count is `TopComb.odd_brouwerDegree_iff`.
-/

noncomputable section

open Set Real Topology TauCeti

namespace TopComb.Dihedral

variable {n m e : ℕ}

theorem chart₀_injOn : InjOn (chart₀ (n := n)) (cellDom₀ n) := by
  rintro ⟨α, w⟩ hu ⟨α', w'⟩ hu' h
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨h1', h2', h3'⟩ := hu'
  have hw : w = w' := by
    ext i j
    have := congrArg (fun z : Amb n => z i j.succ) h
    fin_cases i <;> simpa [chart₀, col_succ] using this
  subst hw
  have hr := rad_pos h3
  have hc : cos α = cos α' := by
    have := congrArg (fun z : Amb n => z 0 0) h
    simp only [chart₀_apply_zero_zero] at this
    exact mul_left_cancel₀ hr.ne' this
  have := injOn_cos ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hc
  rw [this]

theorem norm_sq_eq_sum (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖v‖ ^ 2 = v 0 ^ 2 + ∑ j : Fin n, v j.succ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

theorem chart₀_ne_zero {u : Dom n} (hu : u ∈ cellDom₀ n) (i : Fin 2) : chart₀ u i ≠ 0 := by
  obtain ⟨h1, h2⟩ := chart₀_mem_cell hu
  intro h
  fin_cases i
  · have := congrArg (· 0) h; simp at this; linarith
  · have := congrArg (· 0) h; simp at this; linarith

theorem normalize_coe_apply {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) (k : Fin (n + 1)) :
    (normalize v : EuclideanSpace ℝ (Fin (n + 1))) k = ‖v‖⁻¹ * v k := by
  rw [normalize_coe hv]; rfl

theorem eq_norm_smul_normalize {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    v = ‖v‖ • (normalize v : EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [normalize_coe hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

theorem normalize_of_norm_eq_one (p : Examples.Sphere n) :
    normalize (p : EuclideanSpace ℝ (Fin (n + 1))) = p := by
  have hp : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have hp0 : (p : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h => by simp [h] at hp
  apply Subtype.ext
  rw [normalize_coe hp0, hp, inv_one, one_smul]

/-- A zero of the joined map on the cell lies over a zero of `(φ, ψ)` in `region₀`. -/
theorem ptOf_chart₀_mem_of_joinMap_eq_zero {φ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ : Pt n → Fin 2 → Fin e → ℝ} (hsum : ∀ x l, ∑ β, φ x l β = 0) {u : Dom n}
    (hu : u ∈ cellDom₀ n) (h0 : joinMap φ ψ (chart₀ u) = 0) :
    ptOf (chart₀ u) ∈ zeroSet φ ψ ∩ region₀ n := by
  have hz := norm_chart₀_sq (n := n) (z := u) hu.2.2.le
  obtain ⟨hnorm, hzero⟩ := (joinMap_eq_zero_iff hsum hz).1 h0
  refine ⟨hzero, ?_⟩
  obtain ⟨c1, c2⟩ := chart₀_mem_cell hu
  have hpos : 0 < ‖chart₀ u 0‖ := norm_pos_iff.2 (chart₀_ne_zero hu 0)
  simp only [region₀, mem_ofPred_eq, ptOf, normalize_coe_apply (chart₀_ne_zero hu 0),
    normalize_coe_apply (chart₀_ne_zero hu 1), ← hnorm]
  exact ⟨mul_pos (inv_pos.2 hpos) c1, mul_lt_mul_of_pos_left c2 (inv_pos.2 hpos)⟩

/-- The angle chart maps the cell domain onto `θ₀`: every point `z` of the join with
`0 < x₀ < y₀` is `chart₀ u` for some `u` in the cell domain. -/
theorem exists_chart₀_eq {z : Amb n} (hJ' : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1) (ha : 0 < z 0 0)
    (hab : z 0 0 < z 1 0) : ∃ u ∈ cellDom₀ n, chart₀ u = z := by
  set a := z 0 0
  set b := z 1 0
  let w : Fin 2 → Fin n → ℝ := fun i j => z i j.succ
  have hsqn : sqn w = 1 - (a ^ 2 + b ^ 2) := by
    have h0 := norm_sq_eq_sum (z 0)
    have h1 := norm_sq_eq_sum (z 1)
    simp only [sqn, Fin.sum_univ_two, w]
    simp only [a, b]
    linarith
  set t := b / a
  have ht : 1 < t := (one_lt_div ha).2 hab
  set R := √(a ^ 2 + b ^ 2)
  have hR : rad w = R := by rw [rad, hsqn]; congr 1; ring
  have hRt : R = a * √(1 + t ^ 2) := by
    have : a ^ 2 + b ^ 2 = a ^ 2 * (1 + t ^ 2) := by simp only [t]; field_simp
    rw [show R = √(a ^ 2 + b ^ 2) from rfl, this, sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  have hsq : 0 < √(1 + t ^ 2) := sqrt_pos.2 (by positivity)
  refine ⟨(arctan t, w), ⟨?_, arctan_lt_pi_div_two t, ?_⟩, ?_⟩
  · rw [← arctan_one]; exact arctan_strictMono ht
  · rw [hsqn]; nlinarith
  have e0 : chart₀ (arctan t, w) 0 0 = a := by
    rw [chart₀_apply_zero_zero, hR, cos_arctan, hRt]; field_simp
  have e1 : chart₀ (arctan t, w) 1 0 = b := by
    rw [chart₀_apply_one_zero, hR, sin_arctan, hRt]; simp only [t]; field_simp
  ext1 i
  ext k
  fin_cases i <;> refine Fin.cases ?_ (fun j => ?_) k
  · exact e0
  · simp [chart₀, col_succ, w]
  · exact e1
  · simp [chart₀, col_succ, w]

/-- Every zero of `(φ, ψ)` in `region₀` lies under a zero of the joined map on the cell. -/
theorem exists_mem_cellDom₀_of_mem {φ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ : Pt n → Fin 2 → Fin e → ℝ} (hsum : ∀ x l, ∑ β, φ x l β = 0) {p : Pt n}
    (hp : p ∈ zeroSet φ ψ ∩ region₀ n) :
    ∃ u ∈ cellDom₀ n, joinMap φ ψ (chart₀ u) = 0 ∧ ptOf (chart₀ u) = p := by
  obtain ⟨hzero, hp1, hp2⟩ := hp
  set s : ℝ := (√2)⁻¹
  have hs : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / 2 := by simp [s, inv_pow]
  let z : Amb n := fun i => s • (p i : EuclideanSpace ℝ (Fin (n + 1)))
  have hzi (i : Fin 2) (k : Fin (n + 1)) : z i k = s * (p i : EuclideanSpace ℝ (Fin (n + 1))) k :=
    rfl
  have hnp (i : Fin 2) : ‖(p i : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have hnz (i : Fin 2) : ‖z i‖ ^ 2 = 1 / 2 := by
    simp only [z, norm_smul, Real.norm_of_nonneg hs.le, hnp, mul_one, hs2]
  have hz : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1 := by rw [hnz, hnz]; norm_num
  have hpt : ptOf z = p := by
    ext1 i
    simp only [ptOf, z]
    rw [normalize_smul hs, normalize_of_norm_eq_one]
  obtain ⟨u, hu, hzu⟩ := exists_chart₀_eq hz (show 0 < z 0 0 by rw [hzi]; exact mul_pos hs hp1)
    (show z 0 0 < z 1 0 by rw [hzi, hzi]; exact mul_lt_mul_of_pos_left hp2 hs)
  refine ⟨u, hu, ?_, by rw [hzu, hpt]⟩
  rw [hzu]
  refine (joinMap_eq_zero_iff hsum hz).2 ⟨?_, by rw [hpt]; exact hzero⟩
  exact (sq_eq_sq₀ (norm_nonneg (z 0)) (norm_nonneg (z 1))).1 (by rw [hnz, hnz])

/-- On the cell, `|x|² − |y|²` and the Walsh coordinates of `(x̂, ŷ)` determine the point. -/
theorem eq_of_joinMap_eq {φ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ : Pt n → Fin 2 → Fin e → ℝ} {u u' : Dom n} (hu : u ∈ cellDom₀ n) (hu' : u' ∈ cellDom₀ n)
    (hinj : coordMap φ ψ (ptOf (chart₀ u)) = coordMap φ ψ (ptOf (chart₀ u')) →
      ptOf (chart₀ u) = ptOf (chart₀ u'))
    (h : joinMap φ ψ (chart₀ u) = joinMap φ ψ (chart₀ u')) : u = u' := by
  set z := chart₀ u
  set z' := chart₀ u'
  have hz := norm_chart₀_sq (n := n) (z := u) hu.2.2.le
  have hz' := norm_chart₀_sq (n := n) (z := u') hu'.2.2.le
  have h1 : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = ‖z' 0‖ ^ 2 - ‖z' 1‖ ^ 2 := congrArg Prod.fst h
  have h2 : (‖z 0‖ * ‖z 1‖) • coordMap φ ψ (ptOf z) =
      (‖z' 0‖ * ‖z' 1‖) • coordMap φ ψ (ptOf z') := congrArg Prod.snd h
  have n0 : ‖z 0‖ = ‖z' 0‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have n1 : ‖z 1‖ = ‖z' 1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hne : ‖z 0‖ * ‖z 1‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.2 (chart₀_ne_zero hu 0))
      (norm_ne_zero_iff.2 (chart₀_ne_zero hu 1))
  rw [n0, n1] at h2 hne
  have hp := hinj (smul_right_injective _ hne h2)
  refine chart₀_injOn hu hu' (funext fun i => ?_)
  rw [eq_norm_smul_normalize (chart₀_ne_zero hu i), eq_norm_smul_normalize (chart₀_ne_zero hu' i)]
  have hpi := congrFun hp i
  simp only [ptOf] at hpi
  rw [hpi]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; rw [show ‖chart₀ u 0‖ = ‖z' 0‖ from n0]
  · simp only [Fin.mk_one, Fin.isValue]; rw [show ‖chart₀ u 1‖ = ‖z' 1‖ from n1]

theorem continuousOn_ptOf_chart₀ : ContinuousOn (fun u => ptOf (chart₀ (n := n) u)) (cellDom₀ n) :=
  fun _ hu => (continuous_ptOf_at (chart₀_ne_zero hu 0)
    (chart₀_ne_zero hu 1)).comp_continuousWithinAt continuous_chart₀.continuousWithinAt

theorem isOpen_cellDom₀ : IsOpen (cellDom₀ n) := by
  rw [cellDom₀_eq]; exact isOpen_Ioo.prod isOpen_ballW

/-- **Odd degree on `θ₀` from an odd count.** If the zeros of `(φ, ψ)` in `region₀` are finitely
many, odd in number, and `coordMap φ ψ` is a local homeomorphism at each of them, the joined map
in the angle chart of `θ₀`, read through a linear identification `ι` of the target with the
chart domain, has odd degree on the cell. -/
theorem odd_degree_joinMap_cell₀ {φ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ : Pt n → Fin 2 → Fin e → ℝ} (hφ : IsD4Map φ ψ) (ι : Tgt m e ≃L[ℝ] Dom n)
    (hfin : (zeroSet φ ψ ∩ region₀ n).Finite) (hodd : Odd (zeroSet φ ψ ∩ region₀ n).ncard)
    (hloc : IsLocalHomeomorphOn (coordMap φ ψ) (zeroSet φ ψ ∩ region₀ n)) :
    Odd (brouwerDegree (fun u => ι (joinMap φ ψ (chart₀ u))) (cellDom₀ n) 0) := by
  set f : Dom n → Dom n := fun u => ι (joinMap φ ψ (chart₀ u))
  have hfc : Continuous f :=
    ι.continuous.comp ((continuous_joinMap hφ.continuous_F hφ.continuous_G).comp
      continuous_chart₀)
  set Zu := {u ∈ cellDom₀ n | f u = 0}
  have hf0 : ∀ u, f u = 0 ↔ joinMap φ ψ (chart₀ u) = 0 := fun u => by
    simp only [f]; exact ι.map_eq_zero_iff
  have himg : (fun u => ptOf (chart₀ u)) '' Zu = zeroSet φ ψ ∩ region₀ n := by
    ext p
    constructor
    · rintro ⟨u, ⟨hu, hfu⟩, rfl⟩
      exact ptOf_chart₀_mem_of_joinMap_eq_zero hφ.sum_eq_zero hu ((hf0 u).1 hfu)
    · intro hp
      obtain ⟨u, hu, h0, rfl⟩ := exists_mem_cellDom₀_of_mem hφ.sum_eq_zero hp
      exact ⟨u, ⟨hu, (hf0 u).2 h0⟩, rfl⟩
  have hinjZ : InjOn (fun u => ptOf (chart₀ u)) Zu := by
    intro u hu u' hu' h
    have h0 := (hf0 u).1 hu.2
    have h0' := (hf0 u').1 hu'.2
    exact eq_of_joinMap_eq hu.1 hu'.1 (fun _ => h) (h0.trans h0'.symm)
  have hfinZ : Zu.Finite := Set.Finite.of_finite_image (himg ▸ hfin) hinjZ
  have hcard : Zu.ncard = (zeroSet φ ψ ∩ region₀ n).ncard := by
    rw [← himg, hinjZ.ncard_image]
  have hlocZ : IsLocalHomeomorphOn f Zu := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro u hu
    have hp := ptOf_chart₀_mem_of_joinMap_eq_zero hφ.sum_eq_zero hu.1 ((hf0 u).1 hu.2)
    obtain ⟨E, hpE, hE⟩ := hloc _ hp
    set V := cellDom₀ n ∩ (fun u => ptOf (chart₀ u)) ⁻¹' E.source
    have hV : IsOpen V := continuousOn_ptOf_chart₀.isOpen_inter_preimage isOpen_cellDom₀
      E.open_source
    have hinjV : InjOn f V := by
      intro v hv v' hv' h
      refine eq_of_joinMap_eq hv.1 hv'.1 (fun hc => ?_) (ι.injective h)
      rw [hE] at hc
      exact E.injOn hv.2 hv'.2 hc
    refine ⟨V, hV.mem_nhds ⟨hu.1, hpE⟩, ?_⟩
    exact hV.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := Dom n) (F := Dom n)
      hfc.continuousOn hinjV rfl
  have := odd_brouwerDegree_iff isOpen_cellDom₀ hfc.continuousOn hfinZ hlocZ
  rw [this, hcard]
  exact hodd

end TopComb.Dihedral
