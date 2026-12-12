module

public import TransversalEquipartitions.RadonPairs
public import TopComb.MassPartition.MomentCurve.AvisRamos

/-!
# The lower bound of Avis and Ramos

Section 1.1 of arXiv:2210.15423 recalls the lower bound `Δ(m, k) ≥ ⌈(2^k - 1) m / k⌉` of Avis
and Ramos, obtained by placing the sets `X_1, …, X_m` along the moment curve. This file proves
it in the form `(2^k - 1) m ≤ k c` for every `c` with `Δ(m, k) ≤ c`.

Each of the `k` hyperplanes meets the moment curve `x ↦ (x, x², …, x^c)` in at most `c` points,
so the product of the `k` polynomials `⟪u_t, γ(x)⟫ - c_t` has at most `kc` roots. The set `X_l`
consists of `2^k k c + 1` points of the curve with parameters in `[l, l + 1)`. An equipartition
puts points of `X_l` into all `2^k` open orthants, and between two parameters in different
orthants lies a root; hence every interval `[l, l + 1]` contains at least `2^k - 1` roots.

Consequences: the bound for the number `Δ(m, k)` (`avis_ramos_pointDelta`), Remark 3.4
(`remark_3_4`) and, with Theorem 1.3, Theorem 1.4(i) (`theorem_1_4_i`).
-/

@[expose] public section

noncomputable section

open Finset TopComb
open scoped RealInnerProductSpace
open TopComb.MassPartition (momentCurve momentCurve_injective)

namespace TransversalEquipartitions

/-! ### Roots along the moment curve

The moment curve and the roots of hyperplanes along it are those of the library
(`TopComb.MassPartition.momentCurve`, `TopComb.MassPartition.curveRoots`), where a hyperplane
`⟪u, z⟫ = a` is the point `(u, a)` of `ℝ^{c+1}`; `hypPoints H` gives these points for the
hyperplanes `H t = (u_t, c_t)`. -/

variable {c k : ℕ}

/-- The hyperplanes `H t = (u_t, c_t)` as points `(u_t, c_t)` of `ℝ^{c+1}`. -/
def hypPoints (H : Fin k → Pt c × ℝ) (t : Fin k) : EuclideanSpace ℝ (Fin (c + 1)) :=
  MassPartition.hypPoint (H t).1 (H t).2

theorem hypValue_hypPoints (H : Fin k → Pt c × ℝ) (t : Fin k) (z : Pt c) :
    MassPartition.hypValue (hypPoints H t) z = ⟪(H t).1, z⟫ - (H t).2 :=
  MassPartition.hypValue_hypPoint _ _ _

theorem hypPoints_ne_zero {H : Fin k → Pt c × ℝ} (hH : ∀ t, (H t).1 ≠ 0) (t : Fin k) :
    hypPoints H t ≠ 0 := by
  intro h0
  refine hH t (PiLp.ext fun i => ?_)
  have := congrArg (fun p : EuclideanSpace ℝ (Fin (c + 1)) => p (Fin.castSucc i)) h0
  simpa [hypPoints, MassPartition.hypPoint] using this

/-- The sign pattern `s` in the convention of `TopComb.MassPartition.orthant`: `0` for the
positive side, `1` for the negative side. -/
def zmodSigns (s : Fin k → Bool) (t : Fin k) : ZMod 2 := if s t then 0 else 1

theorem zmodSigns_injective : Function.Injective (zmodSigns (k := k)) := by
  intro s s' h
  funext t
  have := congrFun h t
  cases hs : s t <;> cases hs' : s' t <;> simp_all [zmodSigns]

theorem mem_orthant_iff {H : Fin k → Pt c × ℝ} {s : Fin k → Bool} {z : Pt c} :
    z ∈ orthant H s ↔ z ∈ MassPartition.orthant (hypPoints H) (zmodSigns s) := by
  simp only [orthant, MassPartition.orthant, Set.mem_ofPred_eq, hypValue_hypPoints, zmodSigns]
  refine forall_congr' fun t => ?_
  cases s t <;> simp [Products.walshSign_zero, Products.walshSign_one]

/-- The parameters of the points of the moment curve on one of the hyperplanes `H t`: the
library's `TopComb.MassPartition.curveRoots` for the points `hypPoints H`. -/
def curveRoots (H : Fin k → Pt c × ℝ) : Finset ℝ :=
  MassPartition.curveRoots (hypPoints H)

theorem card_curveRoots_le {H : Fin k → Pt c × ℝ} : (curveRoots H).card ≤ k * c :=
  MassPartition.card_curveRoots_le _

theorem mem_curveRoots {H : Fin k → Pt c × ℝ} (hH : ∀ t, (H t).1 ≠ 0) {x : ℝ} (t : Fin k)
    (hx : ⟪(H t).1, momentCurve c x⟫ = (H t).2) : x ∈ curveRoots H :=
  MassPartition.mem_curveRoots (hypPoints_ne_zero hH) t (by rw [hypValue_hypPoints, hx, sub_self])

/-- The number of roots below `x`. -/
def rootsBelow (H : Fin k → Pt c × ℝ) (x : ℝ) : ℕ :=
  ((curveRoots H).filter (· < x)).card

theorem rootsBelow_mono (H : Fin k → Pt c × ℝ) {x y : ℝ} (h : x ≤ y) :
    rootsBelow H x ≤ rootsBelow H y :=
  Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans_le h⟩

theorem rootsBelow_le (H : Fin k → Pt c × ℝ) (x : ℝ) : rootsBelow H x ≤ k * c :=
  (Finset.card_filter_le _ _).trans card_curveRoots_le

theorem eq_of_mem_orthant {H : Fin k → Pt c × ℝ} {s s' : Fin k → Bool} {z : Pt c}
    (h : z ∈ orthant H s) (h' : z ∈ orthant H s') : s = s' := by
  funext t
  have h1 := h t
  have h2 := h' t
  cases hs : s t <;> cases hs' : s' t <;> simp [hs, hs'] at h1 h2 <;>
    first | rfl | (exfalso; linarith)

/-- Between two points of the moment curve in different open orthants lies a root: the
library's `TopComb.MassPartition.exists_root_between` for hyperplanes `H t = (u_t, c_t)`. -/
theorem exists_root_between {H : Fin k → Pt c × ℝ} (hH : ∀ t, (H t).1 ≠ 0) {x y : ℝ}
    (hxy : x < y) {s s' : Fin k → Bool} (hx : momentCurve c x ∈ orthant H s)
    (hy : momentCurve c y ∈ orthant H s') (hss : s ≠ s') :
    ∃ z ∈ curveRoots H, x < z ∧ z < y :=
  MassPartition.exists_root_between (hypPoints_ne_zero hH) hxy (mem_orthant_iff.mp hx)
    (mem_orthant_iff.mp hy) (zmodSigns_injective.ne hss)

theorem rootsBelow_lt {H : Fin k → Pt c × ℝ} (hH : ∀ t, (H t).1 ≠ 0) {x y : ℝ}
    (hxy : x < y) {s s' : Fin k → Bool} (hx : momentCurve c x ∈ orthant H s)
    (hy : momentCurve c y ∈ orthant H s') (hss : s ≠ s') :
    rootsBelow H x < rootsBelow H y := by
  obtain ⟨z, hz, hxz, hzy⟩ := exists_root_between hH hxy hx hy hss
  refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans hxy⟩
  · have := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hz, hzy⟩))).2
    linarith

/-! ### The point sets on the moment curve -/

/-- `N` parameters in `[l, l + 1)`. -/
def clusterParams (N l : ℕ) : Finset ℝ :=
  (Finset.range N).image fun j : ℕ => (l : ℝ) + j / N

theorem mem_clusterParams {N l : ℕ} {x : ℝ} (hx : x ∈ clusterParams N l) :
    (l : ℝ) ≤ x ∧ x ≤ l + 1 := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hj' : j < N := Finset.mem_range.mp hj
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le j).trans_lt hj'
  have h1 : (0 : ℝ) ≤ j / N := by positivity
  have h2 : (j : ℝ) / N ≤ 1 := by
    rw [div_le_one hN]
    exact_mod_cast hj'.le
  constructor <;> linarith

theorem card_clusterParams (N l : ℕ) : (clusterParams N l).card = N := by
  rw [clusterParams, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j _ hij
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Finset.mem_range.mp hi; omega)
  have := add_left_cancel hij
  rw [div_left_inj₀ hN] at this
  exact_mod_cast this

/-- If `2^k k c < |T|`, an equipartition of the points of the moment curve with parameters in
`T` puts some point into every open orthant. -/
theorem exists_mem_orthant {N : ℕ} (hc : 1 ≤ c) (hN : 2 ^ k * (k * c) < N)
    {H : Fin k → Pt c × ℝ} (hH : ∀ t, (H t).1 ≠ 0) (T : Finset ℝ) (hT : T.card = N)
    (hX : IsPointEquipartition H (T.image (momentCurve c))) (s : Fin k → Bool) :
    ∃ x ∈ T, momentCurve c x ∈ orthant H s := by
  classical
  by_contra hno
  push Not at hno
  have hinj := momentCurve_injective hc
  have hcardX : (T.image (momentCurve c)).card = N := by
    rw [Finset.card_image_of_injective _ hinj, hT]
  have hbound (s' : Fin k → Bool) :
      2 ^ k * (T.filter fun x => momentCurve c x ∈ orthant H s').card ≤ N := by
    have hO : ((T.image (momentCurve c) : Set (Pt c)) ∩ orthant H s').ncard =
        (T.filter fun x => momentCurve c x ∈ orthant H s').card := by
      rw [← Finset.card_image_of_injective _ hinj, ← Set.ncard_coe_finset]
      congr 1
      ext z
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        exact ⟨x, ⟨hx, hz⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hz⟩
    rw [← hO, ← hcardX]
    exact hX s'
  let sg : ℝ → Fin k → Bool := fun x t => decide ((H t).2 < ⟪(H t).1, momentCurve c x⟫)
  have hsg (x : ℝ) (hx : x ∉ curveRoots H) : momentCurve c x ∈ orthant H (sg x) := by
    intro t
    have hne : ⟪(H t).1, momentCurve c x⟫ ≠ (H t).2 := fun h => hx (mem_curveRoots hH t h)
    by_cases hlt : (H t).2 < ⟪(H t).1, momentCurve c x⟫
    · simp [sg, hlt]
    · simp only [sg, hlt, decide_false, Bool.false_eq_true, ite_false]
      exact lt_of_le_of_ne (not_lt.mp hlt) hne
  set S := ∑ s' ∈ Finset.univ.erase s, (T.filter fun x => momentCurve c x ∈ orthant H s').card
  have h1 : (T.filter (· ∈ curveRoots H)).card ≤ k * c :=
    (Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2).trans card_curveRoots_le
  have h2 : (T.filter fun x => x ∉ curveRoots H).card ≤ S := by
    rw [Finset.card_eq_sum_card_fiberwise (f := sg) (t := Finset.univ.erase s) ?_]
    · refine Finset.sum_le_sum fun s' _ => Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1.1, hx.2 ▸ hsg x hx.1.2⟩
    · intro x hx
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun h => hno x hx'.1 (h ▸ hsg x hx'.2), Finset.mem_univ _⟩)
  have h3 := Finset.card_filter_add_card_filter_not (s := T) (· ∈ curveRoots H)
  have hS : 2 ^ k * S ≤ (2 ^ k - 1) * N := by
    rw [Finset.mul_sum]
    calc ∑ s' ∈ Finset.univ.erase s, 2 ^ k * (T.filter fun x => momentCurve c x ∈ orthant H s').card
        ≤ ∑ _s' ∈ Finset.univ.erase s, N := Finset.sum_le_sum fun s' _ => hbound s'
      _ = (2 ^ k - 1) * N := by simp
  obtain ⟨P, hP⟩ : ∃ P, 2 ^ k = P + 1 := ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩
  rw [hP] at hS hN
  have hle : (P + 1) * N ≤ (P + 1) * (k * c) + (P + 1) * S := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_sub_cancel] at hS
  nlinarith

/-! ### The lower bound -/

/-- The lower bound of Avis and Ramos recalled in Section 1.1 of arXiv:2210.15423,
`Δ(m, k) ≥ ⌈(2^k - 1) m / k⌉`, in the form `(2^k - 1) m ≤ k c` for every `c` with
`Δ(m, k) ≤ c`. -/
theorem avis_ramos {m : ℕ} (h : PointEquipartProp m k c) : (2 ^ k - 1) * m ≤ k * c := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · obtain ⟨H, hH, -⟩ := h fun _ => ∅
    exact absurd (Subsingleton.elim _ _) (hH ⟨0, hk⟩)
  obtain ⟨H, hH, hX⟩ := h fun l => (clusterParams (2 ^ k * (k * c) + 1) l).image (momentCurve c)
  have hstep (l : Fin m) :
      rootsBelow H (l : ℕ) + 2 ^ k ≤ rootsBelow H ((l : ℕ) + 1) + 1 := by
    have hx (s : Fin k → Bool) := exists_mem_orthant hc (Nat.lt_succ_self _) hH _
      (card_clusterParams _ l) (hX l) s
    choose x hxT hxO using hx
    have hmaps : Set.MapsTo (fun s => rootsBelow H (x s)) (Finset.univ : Finset (Fin k → Bool))
        (Finset.Icc (rootsBelow H (l : ℕ)) (rootsBelow H ((l : ℕ) + 1)) : Finset ℕ) := by
      intro s _
      obtain ⟨h1, h2⟩ := mem_clusterParams (hxT s)
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨rootsBelow_mono H h1, rootsBelow_mono H h2⟩)
    have hinj : Set.InjOn (fun s => rootsBelow H (x s)) (Finset.univ : Finset (Fin k → Bool)) := by
      intro s _ s' _ hss
      by_contra hne
      rcases lt_trichotomy (x s) (x s') with hlt | heq | hgt
      · exact (rootsBelow_lt hH hlt (hxO s) (hxO s') hne).ne hss
      · exact hne (eq_of_mem_orthant (hxO s) (heq ▸ hxO s'))
      · exact (rootsBelow_lt hH hgt (hxO s') (hxO s) (Ne.symm hne)).ne' hss
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.card_Icc] at this
    have := Nat.one_le_two_pow (n := k)
    omega
  have hind : ∀ j, j ≤ m → j * (2 ^ k - 1) ≤ rootsBelow H (j : ℕ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep ⟨j, by omega⟩
      simp only at h2
      rw [Nat.cast_succ, Nat.succ_mul]
      have := Nat.one_le_two_pow (n := k)
      omega
  rw [mul_comm]
  exact (hind m le_rfl).trans (rootsBelow_le H _)

/-- The lower bound of Avis and Ramos recalled in Section 1.1 of arXiv:2210.15423, for the number
`Δ(m, k)`, which is finite by Theorem 1.3. -/
theorem avis_ramos_pointDelta (m k : ℕ) : (2 ^ k - 1) * m ≤ k * pointDelta m k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨p, q, hq, rfl⟩ := exists_pow_add hm
  exact avis_ramos (Nat.sInf_mem (s := {c | PointEquipartProp (2 ^ p + q) k c})
    ⟨_, theorem_1_3 hq⟩)

/-- Remark 3.4 of arXiv:2210.15423: every `c ≥ 1` satisfying one of the statements (1), (2) and
(3) of Theorem 3.3 has `c ≥ ⌈(2^k - 1) m / k⌉`, that is `(2^k - 1) m ≤ k c`. Statement (1) is
taken for all `d ≥ 1`, as in `theorem_3_3`. -/
theorem remark_3_4 {m : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (h : (∀ d, 1 ≤ d → RadonForm c d k m) ∨ AffinePiercing c k m ∨ PointEquipartProp m k c) :
    (2 ^ k - 1) * m ≤ k * c := by
  rcases h with h | h | h
  · exact avis_ramos (theorem_3_3 hc hk hm h)
  · exact avis_ramos (theorem_3_3_piercing_equipart h)
  · exact avis_ramos h

/-- Theorem 1.4(i) of arXiv:2210.15423: `Δ(2^s - 1, 2) = 3 · 2^{s-1} - 1` for `s ≥ 1`. The upper
bound is Theorem 1.3 and the lower bound is the bound of Avis and Ramos. -/
theorem theorem_1_4_i {s : ℕ} (hs : 1 ≤ s) : pointDelta (2 ^ s - 1) 2 = 3 * 2 ^ (s - 1) - 1 := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hP : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hm : 2 ^ (s + 1) - 1 = 2 ^ s + (2 ^ s - 1) := by rw [pow_succ]; omega
  have hup := theorem_1_3_le (p := s) (q := 2 ^ s - 1) (k := 2) (by omega)
  have hlow := avis_ramos_pointDelta (2 ^ s + (2 ^ s - 1)) 2
  have h3 : (2 ^ 2 - 1) * (2 ^ s + (2 ^ s - 1)) = 3 * (2 ^ s + (2 ^ s - 1)) := by norm_num
  rw [h3] at hlow
  rw [show 2 + s - 1 = s + 1 by omega, pow_succ] at hup
  rw [show s + 1 - 1 = s by omega, hm]
  omega

end TransversalEquipartitions
