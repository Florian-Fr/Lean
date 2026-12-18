module

public import IntersectionPatterns.CyclicIntervals
public import IntersectionPatterns.FiberSimplex
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.LocallyFinite

/-!
# Example 4.9: the complex of cyclic intervals is a solid torus

Let `t = 2p + e + 2` with `e ∈ {0, 1}` and `M = t - 1`, and let `K = cycIntervals N t` be the
complex of cyclic `t`-intervals on the `n = N + 1` vertices of `Δ_N`, with `n > 2M`, and `n` even
if `e = 1`. A point `x` of `K` is supported on a cyclic window `{A, …, A + M}`; lifting the window
to integers, `x` becomes a weight `X` on `ℤ` supported on `[A, A + M]` (`lift`). The map

`x ↦ (rot (-s) (fibHomeo y), s mod n)`,  `s = ∑ X j * j`,  `y = ∑ X j • vtxPt j`,

does not depend on the lift (`psi_eq`), is continuous, and is a bijection from `|K|` onto
`B × ℝ/nℤ`, where `B` is the closed unit ball of `ℂ^p × ℝ^e`: injectivity and surjectivity are the
uniqueness and existence of window-supported weights with given class sums and mean
(`IntersectionPatterns.Screw`). So `|K| ≅ B^{t-2} × S¹`.
-/

@[expose] public section

noncomputable section

open Finset Set Metric TopComb IntersectionPatterns.Screw Fin.NatCast

namespace IntersectionPatterns

namespace SolidTorus

variable {N p e : ℕ}

/-! ### Vertices of `Δ_N` indexed by integers -/

variable (N) in
/-- The vertex `j mod (N + 1)` of `Δ_N`. -/
def vtx (j : ℤ) : Fin (N + 1) :=
  ⟨(j % (N + 1 : ℤ)).toNat, by
    have h1 := Int.emod_nonneg j (by omega : (N + 1 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < N + 1)
    omega⟩

theorem vtx_eq_vtx_iff {j j' : ℤ} : vtx N j = vtx N j' ↔ (N + 1 : ℤ) ∣ j' - j := by
  rw [← Int.modEq_iff_dvd, Int.ModEq, Fin.ext_iff]
  have h1 := Int.emod_nonneg j (by omega : (N + 1 : ℤ) ≠ 0)
  have h2 := Int.emod_nonneg j' (by omega : (N + 1 : ℤ) ≠ 0)
  simp only [vtx]
  omega

theorem vtx_add_mul (j q : ℤ) : vtx N (j + (N + 1) * q) = vtx N j :=
  vtx_eq_vtx_iff.mpr ⟨-q, by ring⟩

theorem vtx_val (a : Fin (N + 1)) : vtx N (a.val : ℤ) = a := by
  ext
  simp only [vtx]
  have := a.isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem vtx_add_natCast (A : ℤ) (k : ℕ) : vtx N A + (k : Fin (N + 1)) = vtx N (A + k) := by
  rw [← vtx_val (vtx N A + (k : Fin (N + 1))), vtx_eq_vtx_iff]
  simp only [Fin.val_add, Fin.val_natCast, vtx]
  have h1 := Int.emod_nonneg A (by omega : (N + 1 : ℤ) ≠ 0)
  have h3 : (((A % (N + 1 : ℤ)).toNat : ℕ) : ℤ) = A % (N + 1) := Int.toNat_of_nonneg h1
  push_cast
  rw [h3]
  refine Int.ModEq.dvd ?_
  unfold Int.ModEq
  rw [Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]

/-- Two vertices in a window of at most `N + 1` consecutive integers are distinct. -/
theorem eq_of_vtx_eq {i j : ℤ} (h : vtx N i = vtx N j) (h1 : j - i ≤ N) (h2 : i - j ≤ N) :
    i = j := by
  obtain ⟨c, hc⟩ := vtx_eq_vtx_iff.mp h
  rcases lt_trichotomy c 0 with hc0 | rfl | hc0
  · nlinarith
  · linarith
  · nlinarith

/-- The cyclic interval starting at `vtx N A` consists of the vertices of `A, …, A + t - 1`. -/
theorem mem_cycInterval_vtx {t : ℕ} {A : ℤ} {v : Fin (N + 1)} :
    v ∈ cycInterval N t (vtx N A) ↔ ∃ j, A ≤ j ∧ j < A + t ∧ vtx N j = v := by
  simp only [cycInterval, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨A + k, by omega, by omega, (vtx_add_natCast A k).symm⟩
  · rintro ⟨j, h1, h2, rfl⟩
    refine ⟨(j - A).toNat, by omega, ?_⟩
    rw [vtx_add_natCast]
    congr 1
    omega

/-! ### Lifting points of `K` to weights on a window of integers -/

variable (N p e) in
/-- The lift of `x` to the window `[A, A + 2p + e + 1]` of integers. -/
def lift (x : Fin (N + 1) → ℝ) (A : ℤ) : ℤ → ℝ :=
  fun j => if A ≤ j ∧ j ≤ A + ((2 * p + e + 1 : ℕ) : ℤ) then x (vtx N j) else 0

variable (N p e) in
/-- The projection of a weight on the window `[A, A + 2p + e + 1]` to `Δ_N`. -/
def proj (X : ℤ → ℝ) (A : ℤ) (v : Fin (N + 1)) : ℝ :=
  wsum (2 * p + e + 1) X A fun j => if vtx N j = v then 1 else 0

theorem winSupp_lift {x : Fin (N + 1) → ℝ} (hx : ∀ v, 0 ≤ x v) (A : ℤ) :
    WinSupp (2 * p + e + 1) (lift N p e x A) A := by
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · unfold lift
    split_ifs
    · exact hx _
    · exact le_rfl
  · unfold lift at hj
    split_ifs at hj with h
    · exact h
    · exact absurd rfl hj

theorem proj_lift {x : Fin (N + 1) → ℝ} {A : ℤ} (hpN : 2 * p + e + 1 ≤ N)
    (hx : ∀ v, v ∉ cycInterval N (2 * p + e + 2) (vtx N A) → x v = 0) :
    proj N p e (lift N p e x A) A = x := by
  funext v
  unfold proj wsum lift
  dsimp only
  by_cases hv : x v = 0
  · rw [hv]
    refine sum_eq_zero fun j hj => ?_
    rw [ite_eq_left (Finset.mem_Icc.mp hj)]
    split_ifs with h
    · rw [h, hv, zero_smul]
    · rw [smul_zero]
  · have hmem : v ∈ cycInterval N (2 * p + e + 2) (vtx N A) := by
      by_contra h
      exact hv (hx v h)
    obtain ⟨j₀, h1, h2, rfl⟩ := mem_cycInterval_vtx.mp hmem
    have h2' : j₀ ≤ A + ((2 * p + e + 1 : ℕ) : ℤ) := by omega
    rw [sum_eq_single j₀]
    · rw [ite_eq_left ⟨h1, h2'⟩, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro j hj hne
      have hj' := Finset.mem_Icc.mp hj
      have hne' : vtx N j ≠ vtx N j₀ := fun h => hne (eq_of_vtx_eq h (by omega) (by omega))
      rw [ite_eq_right hne', smul_zero]
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨h1, h2'⟩) h

theorem lift_proj {X : ℤ → ℝ} {A : ℤ} (hpN : 2 * p + e + 1 ≤ N) (hX : WinSupp (2 * p + e + 1) X A) :
    lift N p e (proj N p e X A) A = X := by
  funext j
  unfold lift
  split_ifs with hj
  · unfold proj wsum
    dsimp only
    rw [sum_eq_single j]
    · rw [ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro i hi hne
      have hi' := Finset.mem_Icc.mp hi
      have hne' : vtx N i ≠ vtx N j := fun h => hne (eq_of_vtx_eq h (by omega) (by omega))
      rw [ite_eq_right hne', smul_zero]
    · intro h
      exact absurd (Finset.mem_Icc.mpr hj) h
  · by_contra hne
    exact hj (hX.2 j (Ne.symm hne))

theorem sum_proj (X : ℤ → ℝ) (A : ℤ) :
    ∑ v, proj N p e X A v = wsum (2 * p + e + 1) X A fun _ => (1 : ℝ) := by
  unfold proj wsum
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [smul_eq_mul]

theorem proj_nonneg {X : ℤ → ℝ} {A : ℤ} (hX : WinSupp (2 * p + e + 1) X A) (v : Fin (N + 1)) :
    0 ≤ proj N p e X A v := by
  unfold proj wsum
  dsimp only
  refine sum_nonneg fun j _ => ?_
  have := hX.1 j
  split_ifs <;> simp [this]

theorem proj_eq_zero {X : ℤ → ℝ} {A : ℤ} {v : Fin (N + 1)}
    (hv : v ∉ cycInterval N (2 * p + e + 2) (vtx N A)) : proj N p e X A v = 0 := by
  unfold proj wsum
  dsimp only
  refine sum_eq_zero fun j hj => ?_
  rw [ite_eq_right, smul_zero]
  rintro rfl
  exact hv (mem_cycInterval_vtx.mpr ⟨j, (Finset.mem_Icc.mp hj).1, by
    have := (Finset.mem_Icc.mp hj).2; push_cast at this ⊢; omega, rfl⟩)

/-- The projection of a window-supported weight of total mass `1` is a point of `K`. -/
theorem proj_mem_space {X : ℤ → ℝ} {A : ℤ} (hX : WinSupp (2 * p + e + 1) X A)
    (h1 : wsum (2 * p + e + 1) X A (fun _ => (1 : ℝ)) = 1) :
    proj N p e X A ∈ (cycIntervals N (2 * p + e + 2)).space := by
  have hsum : ∑ v, proj N p e X A v = 1 := by rw [sum_proj, h1]
  have hS : proj N p e X A ∈ Simplex N := ⟨proj_nonneg hX, hsum⟩
  refine ⟨proj_nonneg hX, hsum, supp_nonempty_of_mem_Simplex hS, vtx N A, fun v hv => ?_⟩
  by_contra h
  exact (mem_supp.mp hv) (proj_eq_zero h)

theorem proj_congr_window {X : ℤ → ℝ} {A A' : ℤ}
    (h : ∀ j, X j ≠ 0 → A ≤ j ∧ j ≤ A + ((2 * p + e + 1 : ℕ) : ℤ))
    (h' : ∀ j, X j ≠ 0 → A' ≤ j ∧ j ≤ A' + ((2 * p + e + 1 : ℕ) : ℤ)) :
    proj N p e X A = proj N p e X A' := by
  funext v
  exact wsum_congr_window h h' _

theorem proj_shift (X : ℤ → ℝ) (A q : ℤ) :
    proj N p e (fun j => X (j - (N + 1) * q)) (A + (N + 1) * q) = proj N p e X A := by
  funext v
  unfold proj
  rw [wsum_shift]
  simp only [vtx_add_mul]

/-! ### Points of `K` and their windows -/

/-- The support of a point of `K` lies in a cyclic window. -/
theorem exists_window {x : Fin (N + 1) → ℝ} (hx : x ∈ (cycIntervals N (2 * p + e + 2)).space) :
    ∃ A : ℤ, ∀ v, v ∉ cycInterval N (2 * p + e + 2) (vtx N A) → x v = 0 := by
  obtain ⟨a, ha⟩ := hx.2.2.2
  refine ⟨a.val, fun v hv => ?_⟩
  rw [vtx_val] at hv
  by_contra h
  exact hv (ha (mem_supp.mpr h))

theorem wsum_lift_one {x : Fin (N + 1) → ℝ} (hx : x ∈ (cycIntervals N (2 * p + e + 2)).space)
    {A : ℤ} (hpN : 2 * p + e + 1 ≤ N)
    (hA : ∀ v, v ∉ cycInterval N (2 * p + e + 2) (vtx N A) → x v = 0) :
    wsum (2 * p + e + 1) (lift N p e x A) A (fun _ => (1 : ℝ)) = 1 := by
  rw [← sum_proj (N := N), proj_lift hpN hA]
  exact hx.2.1

/-- Two lifts of a point of `K` differ by a translation by a multiple of `N + 1`. -/
theorem exists_lift_eq_shift {x : Fin (N + 1) → ℝ} (hx : x ∈ (cycIntervals N (2 * p + e + 2)).space)
    (hpN : 2 * (2 * p + e + 1) < N + 1) {A A' : ℤ}
    (hA : ∀ v, v ∉ cycInterval N (2 * p + e + 2) (vtx N A) → x v = 0)
    (hA' : ∀ v, v ∉ cycInterval N (2 * p + e + 2) (vtx N A') → x v = 0) :
    ∃ q : ℤ, lift N p e x A' = fun j => lift N p e x A (j - (N + 1) * q) := by
  obtain ⟨v₀, hv₀⟩ := supp_nonempty_of_mem_Simplex (N := N) ⟨hx.1, hx.2.1⟩
  have hv₀' : x v₀ ≠ 0 := mem_supp.mp hv₀
  have hmem : ∀ {B v}, (∀ v, v ∉ cycInterval N (2 * p + e + 2) (vtx N B) → x v = 0) → x v ≠ 0 →
      ∃ j, B ≤ j ∧ j ≤ B + (2 * p + e + 1) ∧ vtx N j = v := by
    intro B v hB hv
    have : v ∈ cycInterval N (2 * p + e + 2) (vtx N B) := by
      by_contra h
      exact hv (hB v h)
    obtain ⟨j, h1, h2, h3⟩ := mem_cycInterval_vtx.mp this
    exact ⟨j, h1, by push_cast at h2; omega, h3⟩
  obtain ⟨j₀, a1, a2, a3⟩ := hmem hA hv₀'
  obtain ⟨j₀', b1, b2, b3⟩ := hmem hA' hv₀'
  obtain ⟨q, hq⟩ := vtx_eq_vtx_iff.mp (a3.trans b3.symm)
  -- the common shift
  have key : ∀ i j, A ≤ i → i ≤ A + (2 * p + e + 1) → A' ≤ j → j ≤ A' + (2 * p + e + 1) →
      vtx N i = vtx N j → j = i + (N + 1) * q := by
    intro i j h1 h2 h3 h4 h
    obtain ⟨r, hr⟩ := vtx_eq_vtx_iff.mp h
    have : r = q := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : r + 1 ≤ q := hlt
        nlinarith
      · have : q + 1 ≤ r := hlt
        nlinarith
    subst this
    linarith
  refine ⟨q, funext fun j => ?_⟩
  simp only [lift]
  push_cast
  have hv : vtx N (j - (N + 1) * q) = vtx N j := by
    rw [show j = (j - (N + 1) * q) + (N + 1) * q by ring, vtx_add_mul]
    congr 1
    ring
  rw [hv]
  by_cases hj : A' ≤ j ∧ j ≤ A' + (2 * p + e + 1)
  · rw [ite_eq_left hj]
    by_cases hi : A ≤ j - (N + 1) * q ∧ j - (N + 1) * q ≤ A + (2 * p + e + 1)
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi]
      by_contra hne
      obtain ⟨i, c1, c2, c3⟩ := hmem hA hne
      have := key i j c1 c2 hj.1 hj.2 c3
      exact hi ⟨by linarith, by linarith⟩
  · rw [ite_eq_right hj]
    by_cases hi : A ≤ j - (N + 1) * q ∧ j - (N + 1) * q ≤ A + (2 * p + e + 1)
    · rw [ite_eq_left hi]
      by_contra hne
      obtain ⟨j', c1, c2, c3⟩ := hmem hA' (Ne.symm hne)
      rw [← hv] at c3
      have := key (j - (N + 1) * q) j' hi.1 hi.2 c1 c2 c3.symm
      exact hj ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hi]

/-! ### The map to the solid torus -/

instance : Fact (0 < ((N + 1 : ℕ) : ℝ)) := ⟨by positivity⟩

variable [Fact (e ≤ 1)]

variable (N p e) in
/-- The point of `B × ℝ/(N+1)ℤ` of a weight on the window `[A, A + 2p + e + 1]`. -/
def psiW (X : ℤ → ℝ) (A : ℤ) : Fib p e × AddCircle ((N + 1 : ℕ) : ℝ) :=
  (rot p e (-(mean (2 * p + e + 1) X A)) (fibHomeo p e (wsum (2 * p + e + 1) X A (vtxPt p e))),
    ((mean (2 * p + e + 1) X A : ℝ) : AddCircle ((N + 1 : ℕ) : ℝ)))

theorem psiW_congr_window {X : ℤ → ℝ} {A A' : ℤ}
    (h : ∀ j, X j ≠ 0 → A ≤ j ∧ j ≤ A + ((2 * p + e + 1 : ℕ) : ℤ))
    (h' : ∀ j, X j ≠ 0 → A' ≤ j ∧ j ≤ A' + ((2 * p + e + 1 : ℕ) : ℤ)) :
    psiW N p e X A = psiW N p e X A' := by
  simp only [psiW, mean, wsum_congr_window h h']

omit [Fact (e ≤ 1)] in
theorem wsum_vtxPt_shift (hn : e = 0 ∨ Even (N + 1)) (X : ℤ → ℝ) (A q : ℤ) :
    wsum (2 * p + e + 1) (fun j => X (j - (N + 1) * q)) (A + (N + 1) * q) (vtxPt p e) =
      rot p e (((N + 1 : ℕ) : ℝ) * q) (wsum (2 * p + e + 1) X A (vtxPt p e)) := by
  rw [wsum_shift]
  simp only [wsum, map_sum, map_smul]
  refine sum_congr rfl fun j _ => ?_
  have := vtxPt_add_mul (p := p) (e := e) hn j q
  push_cast at this ⊢
  rw [this]

omit [Fact (e ≤ 1)] in
theorem mean_shift_one {X : ℤ → ℝ} {A : ℤ} (h1 : wsum (2 * p + e + 1) X A (fun _ => (1 : ℝ)) = 1)
    (q : ℤ) : mean (2 * p + e + 1) (fun j => X (j - (N + 1) * q)) (A + (N + 1) * q) =
      mean (2 * p + e + 1) X A + ((N + 1 : ℕ) : ℝ) * q := by
  rw [mean_shift, h1]
  push_cast
  ring

theorem coe_add_mul (s : ℝ) (q : ℤ) :
    ((s + ((N + 1 : ℕ) : ℝ) * q : ℝ) : AddCircle ((N + 1 : ℕ) : ℝ)) = (s : AddCircle _) := by
  refine (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-q, ?_⟩)
  rw [zsmul_eq_mul]
  push_cast
  ring

theorem psiW_shift (hn : e = 0 ∨ Even (N + 1)) {X : ℤ → ℝ} {A : ℤ}
    (h1 : wsum (2 * p + e + 1) X A (fun _ => (1 : ℝ)) = 1) (q : ℤ) :
    psiW N p e (fun j => X (j - (N + 1) * q)) (A + (N + 1) * q) = psiW N p e X A := by
  have hy := wsum_vtxPt_shift (p := p) (e := e) hn X A q
  simp only [psiW, mean_shift_one h1, hy]
  refine Prod.ext ?_ (coe_add_mul _ _)
  dsimp only
  have := fibHomeo_rot (p := p) (e := e) hn q (wsum (2 * p + e + 1) X A (vtxPt p e))
  push_cast at this ⊢
  rw [this, ← rot_add]
  congr 1
  ring_nf

open Classical in
variable (N p e) in
/-- The start of a window containing the support of `x`. -/
def winStart (x : Fin (N + 1) → ℝ) : ℤ :=
  if h : ∃ A : ℤ, ∀ v, v ∉ cycInterval N (2 * p + e + 2) (vtx N A) → x v = 0 then
    Classical.choose h else 0

omit [Fact (e ≤ 1)] in
theorem winStart_spec {x : Fin (N + 1) → ℝ} (hx : x ∈ (cycIntervals N (2 * p + e + 2)).space) :
    ∀ v, v ∉ cycInterval N (2 * p + e + 2) (vtx N (winStart N p e x)) → x v = 0 := by
  unfold winStart
  split_ifs with h
  · exact Classical.choose_spec h
  · exact absurd (exists_window hx) h

variable (N p e) in
/-- The map `|K| → B × ℝ/(N+1)ℤ`. -/
def psi (x : Fin (N + 1) → ℝ) : Fib p e × AddCircle ((N + 1 : ℕ) : ℝ) :=
  psiW N p e (lift N p e x (winStart N p e x)) (winStart N p e x)

/-- The map does not depend on the window. -/
theorem psi_eq (hn : e = 0 ∨ Even (N + 1)) (hpN : 2 * (2 * p + e + 1) < N + 1) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ (cycIntervals N (2 * p + e + 2)).space) {A : ℤ}
    (hA : ∀ v, v ∉ cycInterval N (2 * p + e + 2) (vtx N A) → x v = 0) :
    psi N p e x = psiW N p e (lift N p e x A) A := by
  have hA₀ := winStart_spec (p := p) (e := e) hx
  obtain ⟨q, hq⟩ := exists_lift_eq_shift hx hpN hA hA₀
  have h1 := wsum_lift_one hx (by omega) hA
  unfold psi
  rw [hq, psiW_congr_window (A' := A + (N + 1) * q), psiW_shift hn h1]
  · intro j hj
    rw [← congrFun hq j] at hj
    exact (winSupp_lift hx.1 _).2 j hj
  · exact (winSupp_shift (winSupp_lift hx.1 A) _).2

theorem continuous_psiW_lift (A : ℤ) :
    Continuous fun x : Fin (N + 1) → ℝ => psiW N p e (lift N p e x A) A := by
  have hl : ∀ j, Continuous fun x : Fin (N + 1) → ℝ => lift N p e x A j := fun j => by
    unfold lift
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have hm : Continuous fun x => mean (2 * p + e + 1) (lift N p e x A) A := by
    unfold mean wsum
    exact continuous_finsetSum _ fun j _ => (hl j).smul continuous_const
  have hy : Continuous fun x => wsum (2 * p + e + 1) (lift N p e x A) A (vtxPt p e) :=
    continuous_finsetSum _ fun j _ => (hl j).smul continuous_const
  unfold psiW
  refine Continuous.prodMk ?_ ?_
  · exact continuous_rot.comp (hm.neg.prodMk ((fibHomeo p e).continuous.comp hy))
  · exact continuous_quotient_mk'.comp hm

theorem continuousOn_psi (hn : e = 0 ∨ Even (N + 1)) (hpN : 2 * (2 * p + e + 1) < N + 1) :
    ContinuousOn (psi N p e) (cycIntervals N (2 * p + e + 2)).space := by
  set K := cycIntervals N (2 * p + e + 2)
  let F : Fin (N + 1) → Set (Fin (N + 1) → ℝ) := fun a =>
    K.space ∩ ⋂ v, ⋂ (_ : v ∉ cycInterval N (2 * p + e + 2) (vtx N (a.val : ℤ))), {x | x v = 0}
  have hcover : K.space = ⋃ a, F a := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, F]
    constructor
    · intro hx
      obtain ⟨A, hA⟩ := exists_window hx
      exact ⟨vtx N A, hx, by rw [vtx_val]; exact hA⟩
    · rintro ⟨a, hx, -⟩
      exact hx
  rw [hcover]
  refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun a => ?_) (fun a => ?_)
  · exact (Polytope.isCompact_space K).isClosed.inter (isClosed_iInter fun v =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const)
  · refine (continuous_psiW_lift (a.val : ℤ)).continuousOn.congr fun x hx => ?_
    simp only [Set.mem_inter_iff, Set.mem_iInter, F] at hx
    exact psi_eq hn hpN hx.1 hx.2

omit [Fact (e ≤ 1)] in
theorem wsum_vtxPt_mem_B {X : ℤ → ℝ} {A : ℤ} (hX : WinSupp (2 * p + e + 1) X A)
    (h1 : wsum (2 * p + e + 1) X A (fun _ => (1 : ℝ)) = 1) :
    wsum (2 * p + e + 1) X A (vtxPt p e) ∈ B p e := by
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => hX.1 j) ?_
    (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
  simpa [wsum] using h1

theorem psi_fst_mem (hpN : 2 * (2 * p + e + 1) < N + 1) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ (cycIntervals N (2 * p + e + 2)).space) :
    (psi N p e x).1 ∈ closedBall (0 : Fib p e) 1 := by
  have hA := winStart_spec (p := p) (e := e) hx
  have hy := wsum_vtxPt_mem_B (p := p) (e := e) (winSupp_lift hx.1 (winStart N p e x))
    (wsum_lift_one hx (by omega) hA)
  have : fibHomeo p e (wsum (2 * p + e + 1) (lift N p e x (winStart N p e x))
      (winStart N p e x) (vtxPt p e)) ∈ closedBall (0 : Fib p e) 1 :=
    (image_fibHomeo (p := p) (e := e)) ▸ Set.mem_image_of_mem _ hy
  rw [mem_closedBall_zero_iff] at this ⊢
  rw [show (psi N p e x).1 = rot p e _ (fibHomeo p e _) from rfl, norm_rot]
  exact this

/-- The barycentric coordinates of the fibre point of a weight are its class sums. -/
theorem coord_wsum {X : ℤ → ℝ} {A : ℤ} (h1 : wsum (2 * p + e + 1) X A (fun _ => (1 : ℝ)) = 1)
    (i : ZMod (2 * p + e + 1)) :
    (basis p e).coord i (wsum (2 * p + e + 1) X A (vtxPt p e)) = clsSum (2 * p + e + 1) X A i := by
  have hs : ∑ k, clsSum (2 * p + e + 1) X A k = 1 := by rw [sum_clsSum, h1]
  have : wsum (2 * p + e + 1) X A (vtxPt p e) =
      ∑ k, clsSum (2 * p + e + 1) X A k • (basis p e) k := by
    rw [show vtxPt p e = fun j : ℤ => bv p e ((j : ℤ) : ZMod (2 * p + e + 1)) from
      funext vtxPt_eq_bv,
      wsum_eq_sum_clsSum, coe_basis]
  rw [this, ← Finset.affineCombination_eq_linear_combination _ _ _ hs]
  exact AffineBasis.coord_apply_combination_of_mem _ (mem_univ i) hs

theorem psi_injOn (hn : e = 0 ∨ Even (N + 1)) (hpN : 2 * (2 * p + e + 1) < N + 1) :
    InjOn (psi N p e) (cycIntervals N (2 * p + e + 2)).space := by
  intro x hx x' hx' h
  simp only [psi, psiW, Prod.mk.injEq] at h
  have hA := winStart_spec (p := p) (e := e) hx
  have hA' := winStart_spec (p := p) (e := e) hx'
  set A := winStart N p e x
  set A' := winStart N p e x'
  set X := lift N p e x A with hXdef
  set X' := lift N p e x' A' with hX'def
  have hX : WinSupp (2 * p + e + 1) X A := winSupp_lift hx.1 A
  have hX' : WinSupp (2 * p + e + 1) X' A' := winSupp_lift hx'.1 A'
  have h1 : wsum (2 * p + e + 1) X A (fun _ => (1 : ℝ)) = 1 := wsum_lift_one hx (by omega) hA
  have h1' : wsum (2 * p + e + 1) X' A' (fun _ => (1 : ℝ)) = 1 := wsum_lift_one hx' (by omega) hA'
  obtain ⟨hfib, hcirc⟩ := h
  obtain ⟨q, hq⟩ : ∃ q : ℤ,
      mean (2 * p + e + 1) X' A' = mean (2 * p + e + 1) X A + ((N + 1 : ℕ) : ℝ) * q := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp hcirc)
    exact ⟨k, by rw [zsmul_eq_mul] at hk; linarith⟩
  set Xs : ℤ → ℝ := fun j => X (j - (N + 1) * q) with hXsdef
  have hXs : WinSupp (2 * p + e + 1) Xs (A + (N + 1) * q) := winSupp_shift hX _
  have h1s : wsum (2 * p + e + 1) Xs (A + (N + 1) * q) (fun _ => (1 : ℝ)) = 1 := by
    rw [wsum_shift]
    exact h1
  have hms : mean (2 * p + e + 1) Xs (A + (N + 1) * q) = mean (2 * p + e + 1) X' A' := by
    rw [mean_shift_one h1, hq]
  have hy' : wsum (2 * p + e + 1) X' A' (vtxPt p e) =
      wsum (2 * p + e + 1) Xs (A + (N + 1) * q) (vtxPt p e) := by
    apply (fibHomeo p e).injective
    rw [wsum_vtxPt_shift hn, fibHomeo_rot hn]
    have := congrArg (rot p e (mean (2 * p + e + 1) X' A')) hfib
    rw [rot_rot_neg] at this
    rw [← this, ← rot_add, hq]
    congr 1
    ring_nf
  have hc : clsSum (2 * p + e + 1) X' A' = clsSum (2 * p + e + 1) Xs (A + (N + 1) * q) := by
    funext i
    rw [← coord_wsum h1' i, ← coord_wsum h1s i, hy']
  have hXX : X' = Xs := eq_of_winSupp hX' hXs hc hms.symm
  have hwin : ∀ j, X' j ≠ 0 → A + (N + 1) * q ≤ j ∧
      j ≤ A + (N + 1) * q + ((2 * p + e + 1 : ℕ) : ℤ) := by
    rw [hXX]
    exact hXs.2
  calc x = proj N p e X A := (proj_lift (by omega) hA).symm
    _ = proj N p e Xs (A + (N + 1) * q) := (proj_shift X A q).symm
    _ = proj N p e X' (A + (N + 1) * q) := by rw [hXX]
    _ = proj N p e X' A' := proj_congr_window hwin hX'.2
    _ = x' := proj_lift (by omega) hA'

theorem psi_surj (hn : e = 0 ∨ Even (N + 1)) (hpN : 2 * (2 * p + e + 1) < N + 1) {w : Fib p e}
    (hw : w ∈ closedBall (0 : Fib p e) 1) (u : AddCircle ((N + 1 : ℕ) : ℝ)) :
    ∃ x ∈ (cycIntervals N (2 * p + e + 2)).space, psi N p e x = (w, u) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
  have hz : rot p e s w ∈ closedBall (0 : Fib p e) 1 := by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rwa [norm_rot]
  rw [← image_fibHomeo] at hz
  obtain ⟨y, hyB, hyz⟩ := hz
  have hc0 : ∀ i, 0 ≤ (basis p e).coord i y := by
    rw [B_eq, AffineBasis.convexHull_eq_nonneg_coord] at hyB
    exact hyB
  have hc1 : ∑ i, (basis p e).coord i y = 1 := AffineBasis.sum_coord_apply_eq_one _ y
  obtain ⟨A, X, hX, hcls, hmean⟩ := exists_winSupp _ hc0 hc1 s
  have h1 : wsum (2 * p + e + 1) X A (fun _ => (1 : ℝ)) = 1 := by rw [← sum_clsSum, hcls, hc1]
  have hy : wsum (2 * p + e + 1) X A (vtxPt p e) = y := by
    rw [show vtxPt p e = fun j : ℤ => bv p e ((j : ℤ) : ZMod (2 * p + e + 1)) from
      funext vtxPt_eq_bv,
      wsum_eq_sum_clsSum, hcls, ← coe_basis]
    exact (basis p e).linear_combination_coord_eq_self y
  have hmem := proj_mem_space (N := N) hX h1
  refine ⟨proj N p e X A, hmem, ?_⟩
  rw [psi_eq hn hpN hmem (fun v hv => proj_eq_zero hv), lift_proj (by omega) hX]
  simp only [psiW, hmean, hy, hyz, rot_neg_rot]

/-- **The complex of cyclic `(2p+e+2)`-intervals is a solid torus**, in the model
`B × ℝ/(N+1)ℤ` with `B` the closed unit ball of `ℂ^p × ℝ^e`. -/
theorem nonempty_homeomorph_fib (hn : e = 0 ∨ Even (N + 1)) (hpN : 2 * (2 * p + e + 1) < N + 1) :
    Nonempty ((cycIntervals N (2 * p + e + 2)).space ≃ₜ
      closedBall (0 : Fib p e) 1 × AddCircle ((N + 1 : ℕ) : ℝ)) := by
  set K := cycIntervals N (2 * p + e + 2)
  have : CompactSpace K.space := isCompact_iff_compactSpace.mp (Polytope.isCompact_space K)
  let f : K.space → closedBall (0 : Fib p e) 1 × AddCircle ((N + 1 : ℕ) : ℝ) :=
    fun x => (⟨(psi N p e x).1, psi_fst_mem hpN x.2⟩, (psi N p e x).2)
  have hf : Continuous f := by
    have hc := continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_psi (p := p) (e := e) hn hpN)
    exact Continuous.prodMk (Continuous.subtype_mk (continuous_fst.comp hc) _)
      (continuous_snd.comp hc)
  have hinj : Function.Injective f := by
    intro x x' h
    have h1 := congrArg (fun z => z.1.val) h
    have h2 := congrArg Prod.snd h
    exact Subtype.ext (psi_injOn hn hpN x.2 x'.2 (Prod.ext h1 h2))
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨w, hw⟩, u⟩
    obtain ⟨x, hx, hxw⟩ := psi_surj hn hpN hw u
    refine ⟨⟨x, hx⟩, Prod.ext (Subtype.ext ?_) ?_⟩
    · simp only [f]
      rw [hxw]
    · simp only [f]
      rw [hxw]
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)⟩

end SolidTorus

end IntersectionPatterns
