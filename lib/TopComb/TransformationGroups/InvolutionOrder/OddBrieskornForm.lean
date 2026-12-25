module

public import TopComb.TransformationGroups.BrieskornManifolds.CoordinatePages
public import TopComb.TransformationGroups.InvolutionOrder.BrieskornOrder
public import TopComb.TransformationGroups.InvolutionOrder.OddBrieskornClass
public import TopComb.TransformationGroups.InvolutionOrder.OddDefiniteForm

/-!
# The definite form of the Brieskorn manifolds with the exponents `(3, 5, 2, …, 2)`

Bredon, *Introduction to Compact Transformation Groups*, Section VI.8 (p. 346). Let `W_a` be the
Brieskorn manifold with the exponents `a_u = 3`, `a_v = 5` and `a_j = 2` for the other of the
`m + 2` coordinates, `m ≥ 3` odd, and let `T` be the change of the signs of the coordinates in a set
`s` that contains `k`, `a_k = 2`. Let `W₊` and `W₋` be the halves `Re z_k ≥ 0` and `Re z_k ≤ 0`.

* `TopComb.Brieskorn.exists_isPositivePairing`: for a linear form `ev` the bilinear form
  `g(x, y) = ev(δ(x ∪ T^* y))` on `Ȟᵐ(W₊; ℚ)` is positive definite.

The form is symmetric, since `m` is odd and `T` is homotopic to the identity; it is invariant under
`h = R_{-2π}^*` for the rotations `R` of the phase, which satisfies `h¹⁵ = 1` and has no invariant
subspaces; and `g(e, h e) = g(e, h² e) = g(e, h⁴ e) = 0` for the class `e` that is the pullback of
a class of a sphere, since each point `z` of `W_a` has a neighbourhood on which `e` or the pullback
of `e` by `R T` is zero. These properties determine `g` up to a factor
(`TopComb.exists_pos_of_order_fifteen`).
-/

@[expose] public section

noncomputable section

open Set Function Module Filter Topology Metric

open scoped Real

namespace TopComb

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}

/-- **The change of signs is homotopic to the identity**, if the exponents are `(3, 5, 2, …, 2)`
with an odd number of entries `2`. -/
theorem homotopic_signsMap (ha : ∀ i, 0 < a i) {u v : ι} (huv : u ≠ v) (h3 : a u = 3)
    (h5 : a v = 5) (h2 : ∀ j, j ≠ u → j ≠ v → a j = 2) (hι : Odd (Fintype.card ι))
    {s : Finset ι} (hs : ∀ i ∈ s, a i = 2) : (signsMap hs).Homotopic (.id (Brieskorn a)) := by
  rcases Nat.even_or_odd s.card with h | h
  · obtain ⟨r, hr⟩ := h.two_dvd
    exact homotopic_signsMap_even hs hr
  · exact homotopic_signsMap_odd ha huv h3 h5 h2 hι hs h

/-- **The class `e` and the rotations.** Let `z'_u = e^{-4πil/3} z_u`, `z'_v = e^{-4πil/5} z_v` and
`Im z'_k = -Im z_k` for `l = 1, 2, 4`. Then the coordinates `Q_u`, `Q_v` are not all positive at `z`
and `z'`. -/
theorem halfMap_not_pos {k u v : ι} (hu : u ≠ k) (hv : v ≠ k) (h3 : a u = 3) (h5 : a v = 5)
    {l : ℕ} (hl : l = 1 ∨ l = 2 ∨ l = 4) {z z' : Brieskorn a}
    (hzu : z'.1 u = Complex.exp ((-(4 * π * l / 3) : ℝ) * Complex.I) * z.1 u)
    (hzv : z'.1 v = Complex.exp ((-(4 * π * l / 5) : ℝ) * Complex.I) * z.1 v)
    (hzk : (z'.1 k).im = -(z.1 k).im) (h₁ : 0 < halfMap k z ⟨u, hu⟩) (h₂ : 0 < halfMap k z ⟨v, hv⟩)
    (h₃ : 0 < halfMap k z' ⟨u, hu⟩) (h₄ : 0 < halfMap k z' ⟨v, hv⟩) : False := by
  have hπ := Real.pi_pos
  set t := (z.1 k).im with ht
  have hle : |t| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans ((PiLp.norm_apply_le z.1 k).trans_eq z.2.1)
  obtain ⟨hl₁, hl₂⟩ := abs_le.1 hle
  have key : ∀ (p : ℕ) (_ : 3 ≤ p) (i : ι) (hi : i ≠ k) (_ : a i = p)
      (_ : z'.1 i = Complex.exp ((-(4 * π * l / p) : ℝ) * Complex.I) * z.1 i)
      (_ : 0 < halfMap k z ⟨i, hi⟩) (_ : 0 < halfMap k z' ⟨i, hi⟩),
      ∃ n : ℤ, |t - 4 * l - 2 * p * n| < 2 := by
    rintro p hp i hi rfl hz h₁ h₂
    have hp0 : (0 : ℝ) < a i := by
      have : 0 < a i := by omega
      exact_mod_cast this
    rw [halfMap_apply] at h₁ h₂
    obtain ⟨n, hn⟩ := exists_int_of_sectorFn_pos hp (ψ := π * t / a i - 4 * π * l / a i) h₁ (by
      convert h₂ using 2
      change _ = Complex.exp ((-(π / 2 * (z'.1 k).im / a i) : ℝ) * Complex.I) * z'.1 i
      rw [hz, hzk, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast
      ring)
    refine ⟨n, ?_⟩
    have h6 : π * t / a i - 4 * π * l / a i - 2 * π * n = π / a i * (t - 4 * l - 2 * a i * n) := by
      field_simp
    rw [h6, abs_mul, abs_of_pos (div_pos hπ hp0), show 2 * π / a i = π / a i * 2 by ring] at hn
    exact lt_of_mul_lt_mul_left hn (div_pos hπ hp0).le
  obtain ⟨n, hn⟩ := key 3 le_rfl u hu h3 hzu h₁ h₃
  obtain ⟨n', hn'⟩ := key 5 (by norm_num) v hv h5 hzv h₂ h₄
  rw [abs_lt] at hn hn'
  push_cast at hn hn'
  have e₁ : (-3 : ℝ) < -4 * l - 6 * n ∧ -4 * (l : ℝ) - 6 * n < 3 :=
    ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have e₂ : (-3 : ℝ) < -4 * l - 10 * n' ∧ -4 * (l : ℝ) - 10 * n' < 3 :=
    ⟨by linarith [hn'.1], by linarith [hn'.2]⟩
  have e₃ : (-3 : ℤ) < -4 * l - 6 * n ∧ -4 * (l : ℤ) - 6 * n < 3 := by exact_mod_cast e₁
  have e₄ : (-3 : ℤ) < -4 * l - 10 * n' ∧ -4 * (l : ℤ) - 10 * n' < 3 := by exact_mod_cast e₂
  rcases hl with rfl | rfl | rfl
  · omega
  · obtain rfl : n = -1 := by omega
    obtain rfl : n' = -1 := by omega
    push_cast at hn hn'
    linarith [hn.1, hn'.2]
  · omega

/-- **The positive definite form.** Let `a_u = 3`, `a_v = 5` and `a_j = 2` for the other of the
`m + 2` coordinates, `m ≥ 3` odd, and let `T` change the signs of the coordinates in `s ∋ k`. Then
there is a linear form `ev` on `Ȟ^{2m+1}(W_a; ℚ)` with `ev(δ(x ∪ T^* x)) > 0` for all `x ≠ 0` in
`Ȟᵐ({Re z_k ≥ 0}; ℚ)`, and this space is not zero. -/
theorem exists_isPositivePairing (ha : ∀ i, 0 < a i) {u v k : ι} (huv : u ≠ v) (h3 : a u = 3)
    (h5 : a v = 5) (h2 : ∀ j, j ≠ u → j ≠ v → a j = 2) {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m)
    (hι : Fintype.card ι = m + 2) {s : Finset ι} (hs : ∀ i ∈ s, a i = 2) (hk : k ∈ s) :
    ∃ ev : FieldCohomology ℚ (m + m + 1) (Brieskorn a) →ₗ[ℚ] ℚ,
      IsPositivePairing m (signsMap hs) {x : Brieskorn a | 0 ≤ (coord k x).re}
        {x | (coord k x).re ≤ 0} ev := by
  have hπ := Real.pi_pos
  have hak := hs k hk
  have hku : u ≠ k := fun h => by rw [h, hak] at h3; omega
  have hkv : v ≠ k := fun h => by rw [h, hak] at h5; omega
  have hus : u ∉ s := fun h => by have := hs u h; omega
  have hvs : v ∉ s := fun h => by have := hs v h; omega
  have ha2 : ∀ i, 2 ≤ a i := fun i => by
    by_cases h : i = u
    · rw [h, h3]; norm_num
    by_cases h' : i = v
    · rw [h', h5]; norm_num
    rw [h2 i h h']
  let F := phase a ha k
  let P : PhasedSpace (Brieskorn a) := phasedSpaceOf F.g
  have hP : P.IsGivenBy (coord k) := isGivenBy_phasedSpaceOf F.g
  have hP' : P.IsGivenBy F.g := hP
  rw [← hP.sector_right_eq, ← hP.sector_left_eq]
  have hA : IsClosed (P.sector rightArc) := PhasedSpace.isClosed_sector (isClosed_circleArc _ _)
  have hB : IsClosed (P.sector leftArc) := PhasedSpace.isClosed_sector (isClosed_circleArc _ _)
  have hAB : P.sector rightArc ∪ P.sector leftArc = univ :=
    PhasedSpace.sector_union_eq_univ rightArc_union_leftArc
  let T := signsMap hs
  have hTk : ∀ z, coord k (T z) = -coord k z := coord_signsChange hs hk
  have hTT : ∀ z, T (T z) = z := signsChange_signsChange hs
  have hT₁ : MapsTo T (P.sector rightArc) (P.sector leftArc) := fun x hx => by
    rw [hP.mem_left_iff, hTk, Complex.neg_re]
    linarith [(hP.mem_right_iff _).1 hx]
  have hT₂ : MapsTo T (P.sector leftArc) (P.sector rightArc) := fun x hx => by
    rw [hP.mem_right_iff, hTk, Complex.neg_re]
    linarith [(hP.mem_left_iff _).1 hx]
  have hTid : T.Homotopic (.id _) := homotopic_signsMap ha huv h3 h5 h2 (by
    rw [hι]; exact hodd.add_even even_two) hs
  let S := pullClass ℚ m (mapsToMap T hT₂)
  let S' := pullClass ℚ m (mapsToMap T hT₁)
  have hSS' : ∀ y, S (S' y) = y := fun y =>
    (pullClass_pullClass (h := .id _) (fun x => Subtype.ext (hTT x.1)) y).trans
      (pullClass_eq_self (fun _ => rfl) y)
  have hS'S : ∀ y, S' (S y) = y := fun y =>
    (pullClass_pullClass (h := .id _) (fun x => Subtype.ext (hTT x.1)) y).trans
      (pullClass_eq_self (fun _ => rfl) y)
  let b := closedPairing ℚ m hA hB hAB
  -- the pairing is symmetric
  have hsymm : ∀ x y, b x (S y) = b y (S x) := fun x y => by
    have h1 := closedPairing_naturality_swap (k := ℚ) (m := m) hA hB hAB hA hB hAB T hT₁ hT₂ x (S y)
    rw [pullClass_eq_of_homotopic hTid, pullClass_eq_self (fun _ => rfl),
      (hodd.mul hodd).neg_one_pow, neg_one_smul, neg_neg] at h1
    refine h1.trans ?_
    exact congrArg (fun w => b w (S x)) (hS'S y)
  -- the rotations
  let ρ : ℕ → C(Brieskorn a, Brieskorn a) := fun l => F.rot (-(l * (2 * π)))
  have hρ : ∀ l x i, (ρ l x).1 i =
      Complex.exp ((-(l * (2 * π)) * (a k / a i : ℝ) : ℝ) * Complex.I) * x.1 i := fun l x i =>
    rot_phase_apply ha k _ x i
  have hexp : ∀ (q : ℝ) (l : ℤ), q = l * (2 * π) → Complex.exp (q * Complex.I) = 1 :=
    fun q l h => Complex.exp_eq_one_iff.2 ⟨l, by rw [h]; push_cast; ring⟩
  have hρk : ∀ l x i, a i = 2 → (ρ l x).1 i = x.1 i := fun l x i hi => by
    rw [hρ, hak, hi, hexp _ (-l) (by push_cast; ring), one_mul]
  have hρA : ∀ l, MapsTo (ρ l) (P.sector rightArc) (P.sector rightArc) := fun l x hx => by
    have h := (hP.mem_right_iff _).1 hx
    rw [hP.mem_right_iff]
    change 0 ≤ ((ρ l x).1 k).re
    rwa [hρk l x k hak]
  have hρB : ∀ l, MapsTo (ρ l) (P.sector leftArc) (P.sector leftArc) := fun l x hx => by
    have h := (hP.mem_left_iff _).1 hx
    rw [hP.mem_left_iff]
    change ((ρ l x).1 k).re ≤ 0
    rwa [hρk l x k hak]
  have hρT : ∀ l x, ρ l (T x) = T (ρ l x) := fun l x => by
    ext i
    rw [hρ]
    change _ * (if i ∈ s then -x.1 i else x.1 i) = if i ∈ s then -(ρ l x).1 i else (ρ l x).1 i
    rw [hρ]
    split_ifs
    · rw [mul_neg]
    · rfl
  let h : FieldCohomology ℚ m (P.sector rightArc) →ₗ[ℚ] FieldCohomology ℚ m (P.sector rightArc) :=
    pullClass ℚ m (mapsToMap (ρ 1) (hρA 1))
  have hpow : ∀ l x, (h ^ l) x = pullClass ℚ m (mapsToMap (ρ l) (hρA l)) x := fun l => by
    induction l with
    | zero =>
      intro x
      refine (pullClass_eq_self (fun y => Subtype.ext ?_) x).symm
      change F.rot (-((0 : ℕ) * (2 * π))) y.1 = y.1
      change Circle.exp (-((0 : ℕ) * (2 * π)) / F.w) • y.1 = y.1
      rw [Nat.cast_zero, zero_mul, neg_zero, zero_div, Circle.exp_zero, one_smul]
    | succ l ih =>
      intro x
      rw [pow_succ']
      refine (congrArg h (ih x)).trans (pullClass_pullClass (fun y => Subtype.ext ?_) x)
      change Circle.exp (-(l * (2 * π)) / F.w) • Circle.exp (-((1 : ℕ) * (2 * π)) / F.w) • y.1 =
        Circle.exp (-((l + 1 : ℕ) * (2 * π)) / F.w) • y.1
      rw [smul_smul, ← Circle.exp_add]
      congr 2
      push_cast
      ring
  have hinv : ∀ x y, b (h x) (S (h y)) = b x (S y) := fun x y => by
    have h1 := closedPairing_naturality (k := ℚ) (m := m) hA hB hAB hA hB hAB (ρ 1) (hρA 1) (hρB 1)
      x (S y)
    have h4 : pullClass ℚ (m + m + 1) (ρ 1) (b x (S y)) = b x (S y) :=
      (pullClass_eq_of_homotopic (g := .id _) ⟨(F.rotHomotopy _).symm⟩ _).trans
        (pullClass_eq_self (fun _ => rfl) _)
    refine Eq.trans ?_ (h1.symm.trans h4)
    refine congrArg (b (h x)) ?_
    let f : C(P.sector leftArc, P.sector rightArc) := (mapsToMap T hT₂).comp (mapsToMap _ (hρB 1))
    exact (pullClass_pullClass (h := f) (fun x => Subtype.ext (hρT 1 x.1)) y).trans
      (pullClass_pullClass (h := f) (fun _ => rfl) y).symm
  -- the endomorphism `h` has order `15` and no invariant subspaces
  obtain ⟨hd, hN, hirr, -⟩ := pageData_three_five ha huv hku hkv h3 h5 h2 hm hι hP 0
  have h0 : (0 : ℝ) ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  let r := LinearEquiv.ofBijective (P.restrictSector ℚ m (singleton_subset_circleArc h0))
    (RotatingPhase.bijective_restrictSector (B := F) hP' ℚ m h0 (by linarith))
  have hr : ∀ x, h (r.symm x) = r.symm (pageMonodromy ha hP m 0 x) := fun x => by
    refine r.injective (Eq.trans ?_ (r.apply_symm_apply _).symm)
    have hf := RotatingPhase.isPhasedMap_rot (B := F) hP' RotatingPhase.exp_neg_two_pi
    have h1 := hf.fieldRestrict_sectorMap (k := ℚ) (n := m) (singleton_subset_circleArc h0)
      (r.symm x)
    have h4 : h (r.symm x) = pullClass ℚ m (hf.sectorMap rightArc) (r.symm x) := by
      refine congrArg (fun f => pullClass ℚ m f (r.symm x)) (ContinuousMap.ext fun y =>
        Subtype.ext ?_)
      change F.rot (-((1 : ℕ) * (2 * π))) y.1 = F.rot (-(2 * π)) y.1
      rw [Nat.cast_one, one_mul]
    rw [h4]
    refine Eq.trans h1 ?_
    exact congrArg (pageMonodromy ha hP m 0) (r.apply_symm_apply x)
  obtain ⟨hN', hirr'⟩ := irreducible_of_conj r.symm hr hN hirr
  -- the class `e`
  obtain ⟨σ, hσ⟩ := @exists_ne _ (nontrivial_fieldCohomology_sphere
    (E := EuclideanSpace ℝ {j // j ≠ k}) ℚ (m := m) (by omega) (by
      rw [finrank_euclideanSpace, Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega)) 0
  have hA' : ∀ z, z ∈ P.sector rightArc ↔ 0 ≤ (z.1 k).re := hP.mem_right_iff
  let e := pullClass ℚ m (halfSphereMap ha2 hak fun z => (hA' z).1) σ
  have he : e ≠ 0 := pullClass_halfSphereMap_ne_zero ha2 hak hA' hσ
  let C : Set (Brieskorn a) := {z | ¬ (0 < halfMap k z ⟨u, hku⟩ ∧ 0 < halfMap k z ⟨v, hkv⟩)}
  have hC : IsClosed C := by
    have hj : ∀ j, Continuous fun z : Brieskorn a => halfMap k z j := fun j =>
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_halfMap k))
    exact ((isOpen_lt continuous_const (hj _)).inter
      (isOpen_lt continuous_const (hj _))).isClosed_compl
  have heC : fieldRestrict ℚ m (inter_subset_left : P.sector rightArc ∩ C ⊆ _) e = 0 :=
    pullClass_halfSphereMap_restrict ha2 hak (fun z => (hA' z).1) (by omega) σ
      (hA.inter hC).isCompact inter_subset_left (u := ⟨u, hku⟩) (v := ⟨v, hkv⟩) fun z hz => hz.2
  have hel : ∀ l, l = 1 ∨ l = 2 ∨ l = 4 → b e (S ((h ^ l) e)) = 0 := fun l hl => by
    have hcov : C ∪ (fun z => ρ l (T z)) ⁻¹' C = univ := eq_univ_of_forall fun z => by
      by_contra hz
      obtain ⟨h₁, h₂⟩ := not_or.1 hz
      obtain ⟨h₁, h₁'⟩ := not_not.1 h₁
      obtain ⟨h₂, h₂'⟩ := not_not.1 h₂
      refine halfMap_not_pos hku hkv h3 h5 hl ?_ ?_ ?_ h₁ h₁' h₂ h₂'
      · rw [hρ, hak, h3, show (T z).1 u = z.1 u from ite_eq_right hus]
        congr 3
        push_cast
        ring
      · rw [hρ, hak, h5, show (T z).1 v = z.1 v from ite_eq_right hvs]
        congr 3
        push_cast
        ring
      · rw [hρk l _ k hak, show (T z).1 k = -z.1 k from ite_eq_left hk, Complex.neg_im]
    refine closedPairing_eq_zero hA hB hAB hC
      (hC.preimage ((ρ l).continuous.comp T.continuous)) hcov e _ heC ?_
    rw [hpow]
    let f : C(↥(P.sector leftArc ∩ (fun z => ρ l (T z)) ⁻¹' C), P.sector rightArc) :=
      ⟨fun z => ⟨ρ l (T z.1), hρA l (hT₂ z.2.1)⟩, by fun_prop⟩
    let f' : C(↥(P.sector leftArc ∩ (fun z => ρ l (T z)) ⁻¹' C), ↥(P.sector rightArc ∩ C)) :=
      ⟨fun z => ⟨ρ l (T z.1), hρA l (hT₂ z.2.1), z.2.2⟩, by fun_prop⟩
    let f₁ : C(P.sector leftArc, P.sector rightArc) := (mapsToMap (ρ l) (hρA l)).comp
      (mapsToMap T hT₂)
    have e₁ : S (pullClass ℚ m (mapsToMap (ρ l) (hρA l)) e) = pullClass ℚ m f₁ e :=
      pullClass_pullClass (fun _ => rfl) e
    have e₂ : fieldRestrict ℚ m (inter_subset_left : P.sector leftArc ∩
        (fun z => ρ l (T z)) ⁻¹' C ⊆ _) (pullClass ℚ m f₁ e) = pullClass ℚ m f e :=
      pullClass_pullClass (fun _ => rfl) e
    have e₃ : pullClass ℚ m f' (fieldRestrict ℚ m
        (inter_subset_left : P.sector rightArc ∩ C ⊆ _) e) = pullClass ℚ m f e :=
      pullClass_pullClass (fun _ => rfl) e
    refine (congrArg _ e₁).trans (e₂.trans (e₃.symm.trans ?_))
    rw [heC, map_zero]
  -- the pairing is not zero
  obtain ⟨x₀, y₀, h₀⟩ : ∃ x y, b x y ≠ 0 := by
    have hlink : F.IsLinked ℚ m (-(π / 2)) (-(π / 2) + π) :=
      isLinked ha (k := k) (u := u) (fun j => by
        by_cases hj : j = u
        · rw [hj, h3]; exact hasSignShear_three
        by_cases hj' : j = v
        · rw [hj', h5]; exact hasSignShear_five
        rw [h2 j hj hj']; exact hasSignShear_two) hak
        (fun j hj => coprime_of_eq_two (by norm_num) (by norm_num) h3 h5 h2 j hj)
        (by omega) hι (by linarith) (by linarith)
    have key : ∀ c, c = -(π / 2) + π → ∃ (x : FieldCohomology ℚ m
        (P.sector (circleArc (-(π / 2)) c))) (y : FieldCohomology ℚ m
          (P.sector (circleArc c (-(π / 2) + 2 * π)))),
        P.pairing ℚ m (isClosed_circleArc _ _) (isClosed_circleArc _ _)
          (circleArc_union (-(π / 2)) c) x y ≠ 0 := by
      rintro _ rfl
      exact RotatingPhase.exists_pairing_ne_zero (B := F) hP' _ hlink
    exact key (π / 2) (by ring)
  obtain ⟨ev, hev⟩ : ∃ ev : Dual ℚ (FieldCohomology ℚ (m + m + 1) (Brieskorn a)),
      ev (b x₀ y₀) ≠ 0 := by
    by_contra! h
    exact h₀ ((forall_dual_apply_eq_zero_iff ℚ _).1 h)
  let g := (b.compl₂ S).compr₂ ev
  have hg : ∀ x y, g x y = ev (b x (S y)) := fun _ _ => rfl
  obtain ⟨c, -, hc⟩ := exists_pos_of_order_fifteen hN' (r.finrank_eq.trans hd) hirr' (g := g)
    (fun x y => congrArg ev (hsymm x y)) (fun x y => congrArg ev (hinv x y)) (fun h0 => hev (by
      have h1 := hg x₀ (S' y₀)
      rw [hSS', h0] at h1
      exact h1.symm)) he
    ((congrArg ev (hel 1 (Or.inl rfl))).trans (map_zero ev))
    ((congrArg ev (hel 2 (Or.inr (Or.inl rfl)))).trans (map_zero ev))
    ((congrArg ev (hel 4 (Or.inr (Or.inr rfl)))).trans (map_zero ev))
  exact ⟨c • ev, hA, hB, hAB, hT₂, ⟨e, 0, he⟩, hc⟩

end Brieskorn

end TopComb
