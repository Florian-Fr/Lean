module

public import TopComb.MassPartition.MomentCurve.SliceJacobian
public import TopComb.MassPartition.MomentCurve.Reference
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# The reference map on the cell `θ₁`

For `2(c + 1) = 3m + 1` and every `e`, the interval reference map on `(S^{(c+1)+e})²`, read on
`(S^{c+e+1})²` (`refF₁`, `refG₁`), satisfies the reference hypotheses `IsReference₁` on the cell
`θ₁` of arXiv:1509.02959, Section 4 (`ℓ = 1`), provided the signed count of the sets `S` with
`2|S| = m + 1` is `2 mod 4`; this holds for `m = 2^s + 1`, `s ≥ 2` (`exists_isReference₁`).

* The zeros in the graph chart are the points `sliceInv S 0`, one for each `S` with
  `2|S| = m + 1`.
* At such a zero, `sliceInv S` is a left inverse of the reference map in coordinates, with
  invertible derivative `sliceDerivSl`; so the reference map has the inverse derivative
  (`hasFDerivAt_sliceRef`), of sign `sliceSign · (-1)^{m + |S|(m − |S|) + |S|} · (-1)^{inv S}`.
* The Brouwer degree is `± signedCount m ((m + 1)/2)` (`brouwerDegree_sliceRef_eq`); for
  `m = 2^s + 1` it is `±C(2^{s-1}, 2^{s-2})` (`brouwerDegree_sliceRef_two_pow_add_one`), which is
  `2 mod 4` (`sliceRef_residue`).
-/

@[expose] public section

noncomputable section

open Finset Polynomial Topology
open TopComb.Dihedral TopComb.Products TauCeti

namespace TopComb.MassPartition

variable {c e m : ℕ}

/-- The reference map `refF` on `(S^{c+e+1})²`. -/
def refF₁ (c e : ℕ) (a b : Fin m → ℝ) (x : Pt (c + e + 1)) : Fin m → (Fin 2 → ZMod 2) → ℝ :=
  refF (c + 1) e a b (castPt (slice_dim c e) x)

/-- The reference map `refG` on `(S^{c+e+1})²`. -/
def refG₁ (c e : ℕ) (x : Pt (c + e + 1)) : Fin 2 → Fin e → ℝ :=
  refG (c + 1) e (castPt (slice_dim c e) x)

/-- The reference map in the graph chart, in coordinates. -/
def sliceRef (c e : ℕ) (a b : Fin m → ℝ) (hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1)
    (v : Sl (c + e)) : Sl (c + e) :=
  crdSl hdim (coordMap (refF₁ c e a b) (refG₁ c e) (slice₁ v))

section

variable {a b : Fin m → ℝ} {hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1}

theorem sliceRef_eq (v : Sl (c + e)) : sliceRef c e a b hdim v =
    crdSl hdim (coordMap (refF (c + 1) e a b) (refG (c + 1) e) (slicePt c e v)) := rfl

theorem continuous_sliceRef (hab : ∀ l, a l < b l) : Continuous (sliceRef c e a b hdim) :=
  (crdSl hdim).continuous.comp
    ((continuous_coordMap_ref (c := c + 1) (e := e) a b hab).comp continuous_slicePt)

theorem sliceRef_eq_zero_iff (hab : ∀ l, a l < b l) {v : Sl (c + e)} :
    sliceRef c e a b hdim v = 0 ↔
      slicePt c e v ∈ zeroSet (refF (c + 1) e a b) (refG (c + 1) e) := by
  rw [sliceRef_eq, ContinuousLinearEquiv.map_eq_zero_iff,
    coordMap_eq_zero_iff (isD4Map_ref a b hab).sum_eq_zero]

end

theorem Intervals.ownLex_cards {a b : Fin m → ℝ} (hI : Intervals a b)
    (hc : 2 * (c + 1) = 3 * m + 1) {S : Finset (Fin m)} (hS : 2 * S.card = m + 1) :
    (ownLex S).card = c ∧ (ownLex S)ᶜ.card = c + 1 ∧ c + (c + 1) = m * 3 := by
  have h := (hI.card_own₁ hc hS).1
  have h1 : (ownLex S).card = c := by rw [ownLex, card_map, h]
  refine ⟨h1, ?_, by omega⟩
  rw [card_compl, Fintype.card_fin, h1]
  omega

theorem sign_inv' (x : ℝ) : SignType.sign x⁻¹ = SignType.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (inv_lt_zero.2 h)]
  · simp
  · rw [sign_pos h, sign_pos (inv_pos.2 h)]

/-- **The derivative at a zero.** At a zero `v` of the reference map in the graph chart, with
set `S`, the reference map in coordinates has a derivative of determinant
`(det sliceDerivSl S)⁻¹`. -/
theorem hasFDerivAt_sliceRef {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m)
    (ha : ∀ l, 0 ≤ a l) (hc : 2 * (c + 1) = 3 * m + 1) (hc0 : 0 < c)
    (hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1) {v : Sl (c + e)} (hv : v ∈ sliceDom₁ (c + e))
    (hx : slicePt c e v ∈ zeroSet (refF (c + 1) e a b) (refG (c + 1) e)) {S : Finset (Fin m)}
    (hSv : midSet a b (refPoly (c + 1) e (slicePt c e v 0)).divX = S)
    (hk : (ownLex S).card = c) (hk' : (ownLex S)ᶜ.card = c + 1) (hN : c + (c + 1) = m * 3) :
    ∃ L : Sl (c + e) →L[ℝ] Sl (c + e), HasFDerivAt (sliceRef c e a b hdim) L v ∧ L.det ≠ 0 ∧
      SignType.sign L.det = sliceSign c e m hN hdim *
        ((-1) ^ (m + S.card * (m - S.card)) * (-1) ^ S.card) * (-1) ^ invCount S := by
  obtain ⟨hS, hsrc⟩ := slicePt_mem_chartSrc hI ha hc hv hx
  rw [hSv] at hS hsrc
  set D := sliceDerivSl c a b S hk hk' hN hdim
  have hsgn := sign_det_sliceDerivSl (e := e) hI ha hc0 hk hk' hN hdim
  have hD : D.det ≠ 0 := by
    intro h0
    rw [h0, sign_zero] at hsgn
    rcases sliceSign_eq_or hc0 hN hdim with h | h <;>
      rcases neg_one_pow_eq_or SignType (m + S.card * (m - S.card)) with h' | h' <;>
      rcases neg_one_pow_eq_or SignType S.card with h'' | h'' <;>
      rcases neg_one_pow_eq_or SignType (invCount S) with h''' | h''' <;>
      simp [h, h', h'', h'''] at hsgn
  set Deq : Sl (c + e) ≃L[ℝ] Sl (c + e) :=
    (LinearMap.equivOfDetNeZero (D : Sl (c + e) →ₗ[ℝ] Sl (c + e)) hD).toContinuousLinearEquiv
  have hE : (Deq : Sl (c + e) →L[ℝ] Sl (c + e)) = D := by
    exact ContinuousLinearMap.ext fun _ => rfl
  have hF0 : sliceRef c e a b hdim v = 0 := (sliceRef_eq_zero_iff hI.lt).2 hx
  set G : Sl (c + e) → Sl (c + e) := fun y => sliceInv c a b S ((crdSl hdim).symm y)
  have hGeq : G = fun y => assembleEquiv c e (sliceMap c a b S hk hk' hN ((crdSl hdim).symm y)) :=
    funext fun y => (assembleEquiv_sliceMap a b hk hk' hN _).symm
  have hG : HasFDerivAt G (Deq : Sl (c + e) →L[ℝ] Sl (c + e)) (sliceRef c e a b hdim v) := by
    rw [hF0, hGeq, hE]
    have h1 := hasFDerivAt_sliceMap (e := e) a b hk hk' hN
    rw [← (crdSl hdim).symm.map_zero] at h1
    exact ((assembleEquiv c e).toContinuousLinearEquiv :
      (((Fin c → ℝ) × (Fin (c + 1) → ℝ)) × (Fin 2 → Fin e → ℝ)) →L[ℝ] Sl (c + e)).hasFDerivAt.comp
        0 (h1.comp 0 (crdSl hdim).symm.hasFDerivAt)
  have hU : IsOpen (sliceDom₁ (c + e) ∩
      slicePt c e ⁻¹' chartSrc (c + 1) e a b S ((-1) ^ c) ((-1) ^ (c + 1))) :=
    isOpen_sliceDom₁.inter ((isOpen_chartSrc a b S _ _).preimage continuous_slicePt)
  have hleft : ∀ᶠ v' in 𝓝 v, G (sliceRef c e a b hdim v') = v' := by
    filter_upwards [hU.mem_nhds ⟨hv, hsrc⟩] with v' hv'
    simp only [G, sliceRef_eq, ContinuousLinearEquiv.symm_apply_apply]
    exact sliceInv_coordMap hI hm ha hc hS hv'.1 hv'.2
  refine ⟨(Deq.symm : Sl (c + e) →L[ℝ] Sl (c + e)),
    HasFDerivAt.of_local_left_inverse (continuous_sliceRef hI.lt).continuousAt hG hleft, ?_, ?_⟩
  · rw [ContinuousLinearEquiv.det_coe_symm, hE]
    exact inv_ne_zero hD
  · rw [ContinuousLinearEquiv.det_coe_symm, hE, sign_inv', ← hsgn]

/-- A vector of the closed unit ball has norm at most `1`. -/
theorem norm_le_one_of_sqv {k : ℕ} {w : Fin k → ℝ} (h : sqv w ≤ 1) : ‖w‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  rw [Real.norm_eq_abs]
  have hj : w j ^ 2 ≤ sqv w :=
    single_le_sum (f := fun j => w j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  by_contra hlt
  push Not at hlt
  nlinarith [sq_abs (w j), abs_nonneg (w j)]

theorem isBounded_sliceDom₁ {n : ℕ} : Bornology.IsBounded (sliceDom₁ n) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun v hv => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
  exact ⟨norm_le_one_of_sqv hv.1.le, norm_le_one_of_sqv hv.2.le⟩

theorem frontier_sliceDom₁ {n : ℕ} {v : Sl n} (hv : v ∈ frontier (sliceDom₁ n)) :
    sqv v.1 ≤ 1 ∧ sqv v.2 ≤ 1 ∧ (sqv v.1 = 1 ∨ sqv v.2 = 1) := by
  rw [isOpen_sliceDom₁.frontier_eq] at hv
  obtain ⟨hcl, hn⟩ := hv
  have hcl' : v ∈ closure ({v : Sl n | sqv v.1 < 1} ∩ {v | sqv v.2 < 1}) := hcl
  have h := closure_inter_subset_inter_closure _ _ hcl'
  have h1 := closure_lt_subset_le (continuous_sqv.comp continuous_fst) continuous_const h.1
  have h2 := closure_lt_subset_le (continuous_sqv.comp continuous_snd) continuous_const h.2
  simp only [Set.mem_ofPred_eq, Function.comp_apply] at h1 h2
  refine ⟨h1, h2, ?_⟩
  by_contra hne
  push Not at hne
  exact hn ⟨lt_of_le_of_ne h1 hne.1, lt_of_le_of_ne h2 hne.2⟩

/-- **The degree on the slice.** The Brouwer degree of the reference map in the graph chart is
the signed count of its zeros, `κ · signedCount m ((m + 1)/2)` with one sign `κ = ±1` for all of
them: the local sign at the zero of the set `S` is `κ · (-1)^{inv S}`. By `signedCount_eq` the
signed count is the Gaussian binomial coefficient `[m, (m + 1)/2]_q` at `q = -1`. -/
theorem brouwerDegree_sliceRef_eq {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m)
    (ha : ∀ l, 0 ≤ a l) (hc : 2 * (c + 1) = 3 * m + 1)
    (hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧
      brouwerDegree (sliceRef c e a b hdim) (sliceDom₁ (c + e)) 0 =
        κ * signedCount m ((m + 1) / 2) := by
  have hc0 : 0 < c := by omega
  have hN : c + (c + 1) = m * 3 := by omega
  set F := sliceRef c e a b hdim
  set Sv : Sl (c + e) → Finset (Fin m) := fun v =>
    midSet a b (refPoly (c + 1) e (slicePt c e v 0)).divX
  set k := (m + 1) / 2
  set κ : ℤ := ((sliceSign c e m hN hdim * ((-1) ^ (m + k * (m - k)) * (-1) ^ k) : SignType) : ℤ)
  have hzero : ∀ v ∈ sliceDom₁ (c + e), F v = 0 →
      HasFDerivAt F (fderiv ℝ F v) v ∧ (fderiv ℝ F v).det ≠ 0 ∧
        (SignType.sign (fderiv ℝ F v).det : ℤ) = κ * (-1) ^ invCount (Sv v) ∧
          2 * (Sv v).card = m + 1 := by
    intro v hv hF
    have hx := (sliceRef_eq_zero_iff hI.lt).1 hF
    have hS := (slicePt_mem_chartSrc hI ha hc hv hx).1
    obtain ⟨hk, hk', -⟩ := hI.ownLex_cards hc hS
    obtain ⟨L, hL, hdet, hsgn⟩ := hasFDerivAt_sliceRef hI hm ha hc hc0 hdim hv hx rfl hk hk' hN
    have hkS : (Sv v).card = k := by simp only [Sv, k]; omega
    rw [hL.fderiv]
    refine ⟨hL, hdet, ?_, hS⟩
    rw [hsgn, hkS]
    simp only [κ, SignType.coe_mul, SignType.coe_pow, SignType.coe_neg_one]
    rfl
  have hp : (0 : Sl (c + e)) ∉ F '' frontier (sliceDom₁ (c + e)) := by
    rintro ⟨v, hv, hF⟩
    obtain ⟨h1, h2, h12⟩ := frontier_sliceDom₁ hv
    obtain ⟨c0, c1, c2, -, -⟩ := slicePt_coords (c := c) (e := e) h1 h2
    refine ref_not_mem_zeroSet_wall₁ hI ha hc _ c0 ?_ ((sliceRef_eq_zero_iff hI.lt).1 hF)
    rcases h12 with h | h
    · left; rw [c1, h, sub_self, Real.sqrt_zero]
    · right; rw [c2, h, sub_self, Real.sqrt_zero]
  have key : ∀ Z : Finset (Sl (c + e)), (∀ v, v ∈ Z ↔ v ∈ sliceDom₁ (c + e) ∧ F v = 0) →
      ∑ v ∈ Z, (SignType.sign (fderiv ℝ F v).det : ℤ) = κ * signedCount m k := by
    intro Z hZ
    have hpt : ∀ S ∈ powersetCard k (univ : Finset (Fin m)),
        sliceInv c a b S (0 : Crd m e) ∈ sliceDom₁ (c + e) ∧
          F (sliceInv c a b S (0 : Crd m e)) = 0 ∧ Sv (sliceInv c a b S (0 : Crd m e)) = S := by
      intro S hS
      rw [mem_powersetCard] at hS
      have hS2 : 2 * S.card = m + 1 := by omega
      obtain ⟨hz, p0, p1, p2, hmid, hinv⟩ := sliceZero_spec (e := e) hI ha hc hS2
      obtain ⟨hpt, s1, s2⟩ := sliceCoords_facts _ p0 p1.le p2.le
      rw [hinv]
      refine ⟨⟨by rw [s1]; nlinarith, by rw [s2]; nlinarith⟩,
        (sliceRef_eq_zero_iff hI.lt).2 (by rw [hpt]; exact hz), ?_⟩
      simp only [Sv, hpt, hmid]
    rw [signedCount, mul_sum]
    refine sum_nbij' Sv (fun S => sliceInv c a b S (0 : Crd m e)) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv, hF⟩ := (hZ v).1 hv
      rw [mem_powersetCard]
      have h2 := (hzero v hv hF).2.2.2
      exact ⟨subset_univ _, by simp only [Sv, k] at h2 ⊢; omega⟩
    · intro S hS
      obtain ⟨h1, h2, -⟩ := hpt S hS
      exact (hZ _).2 ⟨h1, h2⟩
    · intro v hv
      obtain ⟨hv, hF⟩ := (hZ v).1 hv
      have hx := (sliceRef_eq_zero_iff hI.lt).1 hF
      obtain ⟨hS, hsrc⟩ := slicePt_mem_chartSrc hI ha hc hv hx
      have h := sliceInv_coordMap hI hm ha hc hS hv hsrc
      rwa [(coordMap_eq_zero_iff (isD4Map_ref a b hI.lt).sum_eq_zero _).2 hx] at h
    · intro S hS
      exact (hpt S hS).2.2
    · intro v hv
      obtain ⟨hv, hF⟩ := (hZ v).1 hv
      exact (hzero v hv hF).2.2.1
  rw [brouwerDegree_eq_sum_sign_det isOpen_sliceDom₁ isBounded_sliceDom₁
    (continuous_sliceRef hI.lt).continuousOn hp (fun v hv hF => (hzero v hv hF).1)
    (fun v hv hF => (hzero v hv hF).2.1), key _ fun v => by simp; exact fun _ => Iff.rfl]
  refine ⟨κ, ?_, rfl⟩
  rcases sliceSign_eq_or hc0 hN hdim with h | h <;>
    rcases neg_one_pow_eq_or SignType (m + k * (m - k)) with h' | h' <;>
    rcases neg_one_pow_eq_or SignType k with h'' | h'' <;>
    simp [κ, h, h', h'']

/-- **The exact degree for `m = 2^s + 1`** (`s ≥ 2`): the Brouwer degree of the reference map in
the graph chart is `±C(2^{s-1}, 2^{s-2})`, the Gaussian binomial coefficient
`[2^s + 1, 2^{s-1} + 1]_q` at `q = -1` (`brouwerDegree_sliceRef_eq`,
`signedCount_two_pow_add_one_eq`). -/
theorem brouwerDegree_sliceRef_two_pow_add_one {s : ℕ} (hs : 2 ≤ s) {a b : Fin (2 ^ s + 1) → ℝ}
    (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l) (hc : 2 * (c + 1) = 3 * (2 ^ s + 1) + 1)
    (hdim : 2 * (c + e + 1) = 3 * (2 ^ s + 1) + 2 * e + 1) :
    brouwerDegree (sliceRef c e a b hdim) (sliceDom₁ (c + e)) 0 =
        (Nat.choose (2 ^ (s - 1)) (2 ^ (s - 2)) : ℤ) ∨
      brouwerDegree (sliceRef c e a b hdim) (sliceDom₁ (c + e)) 0 =
        -(Nat.choose (2 ^ (s - 1)) (2 ^ (s - 2)) : ℤ) := by
  obtain ⟨κ, hκ, hdeg⟩ := brouwerDegree_sliceRef_eq hI (by positivity) ha hc hdim
  have hk : (2 ^ s + 1 + 1) / 2 = 2 ^ (s - 1) + 1 := by
    have : 2 ^ s = 2 * 2 ^ (s - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  rw [hdeg, hk, signedCount_two_pow_add_one_eq hs]
  rcases hκ with rfl | rfl
  · left; rw [one_mul]
  · right; rw [neg_one_mul]

/-- **The residue on the slice.** The Brouwer degree of the reference map in the graph chart is
`± signedCount m ((m + 1)/2)` (`brouwerDegree_sliceRef_eq`), so it is `2 mod 4` when the signed
count is. -/
theorem sliceRef_residue {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m)
    (ha : ∀ l, 0 ≤ a l) (hc : 2 * (c + 1) = 3 * m + 1)
    (hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1)
    (hres : signedCount m ((m + 1) / 2) ≡ 2 [ZMOD 4]) :
    brouwerDegree (sliceRef c e a b hdim) (sliceDom₁ (c + e)) 0 ≡ 2 [ZMOD 4] := by
  obtain ⟨κ, hκ, hdeg⟩ := brouwerDegree_sliceRef_eq hI hm ha hc hdim
  rw [hdeg]
  rcases hκ with rfl | rfl
  · rw [one_mul]; exact hres
  · rw [neg_one_mul]
    exact hres.neg.trans (by decide)

theorem castPt_apply_zero {N N' : ℕ} (h : N = N') (x : Pt N) (i : Fin 2) :
    (castPt h x i : EuclideanSpace ℝ (Fin (N' + 1))) 0 =
      (x i : EuclideanSpace ℝ (Fin (N + 1))) 0 := by
  subst h; simp

theorem castPt_apply_one {N N' : ℕ} (h : N = N') (x : Pt N) (i : Fin 2) :
    (castPt h x i : EuclideanSpace ℝ (Fin (N' + 1))) 1 =
      (x i : EuclideanSpace ℝ (Fin (N + 1))) 1 := by
  subst h; simp

/-- **The reference map on the cell `θ₁`.** For intervals in `[0, ∞)` and `2(c + 1) = 3m + 1`,
the reference map `(refF₁, refG₁)` on `(S^{c+e+1})²` satisfies the reference hypotheses on
`θ₁`, provided `signedCount m ((m + 1)/2) ≡ 2 mod 4`. -/
theorem isReference₁_ref {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m)
    (ha : ∀ l, 0 ≤ a l) (hc : 2 * (c + 1) = 3 * m + 1)
    (hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1)
    (hres : signedCount m ((m + 1) / 2) ≡ 2 [ZMOD 4]) :
    IsReference₁ hdim (refF₁ c e a b) (refG₁ c e) where
  isD4Map := isD4Map_castPt (slice_dim c e) (F := refF (c + 1) e a b) (G := refG (c + 1) e)
    (isD4Map_ref a b hI.lt)
  isShielded := isShielded_castPt (slice_dim c e) (F := refF (c + 1) e a b)
    (isShielded_ref a b hI.lt)
  notMem_diag := fun _ hx => ref_not_mem_zeroSet_of_diag a b hI.lt hm (castPt_diag _ hx)
  notMem_wall := fun p h0 _ _ h => by
    refine ref_not_mem_zeroSet_wall₁ hI ha hc (castPt (slice_dim c e) p) ?_ ?_
    · rw [castPt_apply_zero]; exact h0
    · rcases h with h | h
      · left; rw [castPt_apply_one]; exact h
      · right; rw [castPt_apply_zero]; exact h
  regular := fun v hv hx => by
    have hS := (slicePt_mem_chartSrc hI ha hc hv hx).1
    obtain ⟨hk, hk', hN⟩ := hI.ownLex_cards hc hS
    obtain ⟨L, hL, hdet, -⟩ :=
      hasFDerivAt_sliceRef hI hm ha hc (by omega) hdim hv hx rfl hk hk' hN
    exact ⟨L, hdet, hL⟩
  residue := sliceRef_residue hI hm ha hc hdim hres

/-- **The reference on `θ₁` for `m = 2^s + 1`** (`s ≥ 2`, every `e`): with the unit intervals
`(2l + 1, 2l + 2)`, the reference map satisfies `IsReference₁` (arXiv:1509.02959, Section 4,
`ℓ = 1`). -/
theorem exists_isReference₁ {n e s : ℕ} (hs : 2 ≤ s)
    (hdim : 2 * (n + 1) = 3 * (2 ^ s + 1) + 2 * e + 1) :
    ∃ (φ : Pt (n + 1) → Fin (2 ^ s + 1) → (Fin 2 → ZMod 2) → ℝ)
      (ψ : Pt (n + 1) → Fin 2 → Fin e → ℝ), IsReference₁ hdim φ ψ := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + e := ⟨n - e, by omega⟩
  have hc : 2 * (c + 1) = 3 * (2 ^ s + 1) + 1 := by omega
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hk : (2 ^ s + 1 + 1) / 2 = 2 ^ (s - 1) + 1 := by omega
  have ha : ∀ l, 0 ≤ unitIntervalsLo (2 ^ s + 1) l := fun l => by
    simp only [unitIntervalsLo]; positivity
  refine ⟨_, _, isReference₁_ref (intervals_unit _) (by positivity) ha hc hdim ?_⟩
  rw [hk]
  exact signedCount_two_pow_add_one hs

end TopComb.MassPartition
