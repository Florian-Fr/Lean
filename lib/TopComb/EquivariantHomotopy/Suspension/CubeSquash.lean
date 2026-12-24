module

public import TopComb.EquivariantHomotopy.Suspension.DiskPair

/-!
# Moving a cube off a set of small dimension

The local step of D. Puppe's proof of the excision theorem of Blakers and Massey (T. tom Dieck,
K. H. Kamps, D. Puppe, *Homotopietheorie*, Lecture Notes in Mathematics 157, Section 15).

Let `A₀ ⊆ A` be a `p`-connected pair and let `J` be one of the intervals `(0, 1/2)`, `(1/2, 1)`.
Let `f : Iᴺ → A` be a map and `h` a homotopy of `f|∂Iᴺ` such that `h₁(x) ∉ A₀` implies that at
least `p + 1` coordinates of `x` are in `J`. Then `h` extends to a homotopy of `f` with the same
property (`TopComb.exists_homotopy_coordinates`). For `|N| ≤ p` the end of the homotopy is
compressed into `A₀`; for `|N| > p` one composes with the radial retraction of the cube away from
the point with all coordinates `1/4` (or `3/4`).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti
open scoped Topology.Homotopy

namespace TopComb

/-! ### Correcting the end of a homotopy -/

/-- Let `(P, B)` be a disk pair, `e` a homotopy on `P` and `M` a homotopy of its end relative to
`B`. Then there is a homotopy with the start of `e`, the end of `M`, and equal to `e` on `B`. -/
theorem IsDiskPair.exists_homotopy_correct {P : Type*} [TopologicalSpace P] {B : Set P} {n : ℕ}
    (hP : IsDiskPair B n) {A : Type*} [TopologicalSpace A] (e M : C(I × P, A))
    (hM0 : ∀ x, M (0, x) = e (1, x)) (hMB : ∀ s, ∀ x ∈ B, M (s, x) = e (1, x)) :
    ∃ K : C(I × P, A), (∀ x, K (0, x) = e (0, x)) ∧ (∀ t, ∀ x ∈ B, K (t, x) = e (t, x)) ∧
      ∀ x, K (1, x) = M (1, x) := by
  classical
  set B' : Set (I × P) := {w | w.1 ∈ ({0, 1} : Set I) ∨ w.2 ∈ B} with hB'
  let g : I × (I × P) → A := fun r ↦ if r.2.1 = 1 then M (r.1, r.2.2) else e r.2
  have hg : ContinuousOn g (univ ×ˢ B') := by
    have hcov : (univ : Set I) ×ˢ B' = {r : I × (I × P) | r.2.1 = 1} ∪
        {r | r.2.1 = 0 ∨ r.2.2 ∈ B} := by
      ext r
      simp only [hB', mem_prod, mem_univ, true_and, mem_insert_iff, mem_singleton_iff,
        mem_ofPred_eq, mem_union]
      tauto
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq (by fun_prop) continuous_const)
      ((isClosed_eq (by fun_prop) continuous_const).union (hP.isClosed.preimage (by fun_prop)))
    · refine (M.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
        ).continuousOn.congr fun r hr ↦ ?_
      exact ite_eq_left hr
    · refine (e.continuous.comp continuous_snd).continuousOn.congr fun r hr ↦ ?_
      simp only [g]
      split_ifs with h1
      · rcases hr with h0 | hb
        · rw [h1] at h0
          exact absurd h0 one_ne_zero
        · rw [hMB _ _ hb, ← h1]
          rfl
      · rfl
  obtain ⟨Ĝ, -, hG⟩ := (IsDiskPair.interval.prod hP).exists_homotopy_extension e
    ⟨fun r ↦ g (r.1, r.2), hg.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun r ↦ ⟨mem_univ _, r.2.2⟩⟩ (by
      rintro ⟨⟨t, x⟩, hp⟩
      change g (0, (t, x)) = e (t, x)
      simp only [g]
      split_ifs with h1
      · subst h1
        exact hM0 x
      · rfl)
  have hG' : ∀ w ∈ B', Ĝ (1, w) = g (1, w) := fun w hw ↦ hG 1 ⟨w, hw⟩
  refine ⟨⟨fun w ↦ Ĝ (1, w), by fun_prop⟩, fun x ↦ ?_, fun t x hx ↦ ?_, fun x ↦ ?_⟩
  · exact (hG' (0, x) (.inl (.inl rfl))).trans (ite_eq_right zero_ne_one)
  · refine (hG' (t, x) (.inr hx)).trans ?_
    simp only [g]
    split_ifs with h1
    · subst h1
      exact hMB _ _ hx
    · rfl
  · exact (hG' (1, x) (.inl (.inr rfl))).trans (ite_eq_left rfl)

/-! ### The radial retraction of the cube -/

section Squash

variable {N : Type*} [Fintype N]

/-- The gauge of the cube `Iᴺ` seen from the point with all coordinates `1/4`. -/
def quarterGauge (x : N → I) : ℝ :=
  ‖fun i ↦ max (1 - 4 * (x i : ℝ)) ((4 * (x i : ℝ) - 1) / 3)‖

theorem quarterGauge_nonneg (x : N → I) : 0 ≤ quarterGauge x := norm_nonneg _

theorem continuous_quarterGauge : Continuous (quarterGauge (N := N)) := by
  unfold quarterGauge
  fun_prop

theorem max_quarter_nonneg (t : ℝ) : 0 ≤ max (1 - 4 * t) ((4 * t - 1) / 3) := by
  rcases le_total t (1 / 4) with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

theorem le_quarterGauge (x : N → I) (i : N) :
    1 - 4 * (x i : ℝ) ≤ quarterGauge x ∧ (4 * (x i : ℝ) - 1) / 3 ≤ quarterGauge x := by
  have h := norm_le_pi_norm (fun i ↦ max (1 - 4 * (x i : ℝ)) ((4 * (x i : ℝ) - 1) / 3)) i
  rw [Real.norm_eq_abs, abs_of_nonneg (max_quarter_nonneg _)] at h
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

theorem quarterGauge_le_one (x : N → I) : quarterGauge x ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (max_quarter_nonneg _)]
  exact max_le (by linarith [(x i).2.1]) (by linarith [(x i).2.2])

/-- If the gauge is positive, it is attained. -/
theorem exists_quarterGauge_eq {x : N → I} (hx : 0 < quarterGauge x) :
    ∃ i, 1 - 4 * (x i : ℝ) = quarterGauge x ∨ (4 * (x i : ℝ) - 1) / 3 = quarterGauge x := by
  by_contra h
  push Not at h
  refine lt_irrefl (quarterGauge x) ((pi_norm_lt_iff hx).2 fun i ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (max_quarter_nonneg _)]
  exact max_lt ((le_quarterGauge x i).1.lt_of_ne (h i).1) ((le_quarterGauge x i).2.lt_of_ne (h i).2)

theorem quarterGauge_of_mem_boundary {x : N → I} (hx : x ∈ Cube.boundary N) :
    quarterGauge x = 1 := by
  obtain ⟨i, hi | hi⟩ := hx
  · refine le_antisymm (quarterGauge_le_one x) ?_
    have := (le_quarterGauge x i).1
    simpa [hi] using this
  · refine le_antisymm (quarterGauge_le_one x) ?_
    have := (le_quarterGauge x i).2
    norm_num [hi] at this
    exact this

/-- The radial retraction of the cube `Iᴺ` away from the point with all coordinates `1/4`: the
points of gauge at least `1/3` are moved to the boundary. -/
def quarterSquash (x : N → I) : N → I := fun i ↦
  ⟨1 / 4 + ((x i : ℝ) - 1 / 4) / max (quarterGauge x) (1 / 3), by
    have hpos : 0 < max (quarterGauge x) (1 / 3) := lt_max_of_lt_right (by norm_num)
    have h1 := (le_quarterGauge x i).1.trans (le_max_left _ (1 / 3))
    have h2 := (le_quarterGauge x i).2.trans (le_max_left _ (1 / 3))
    constructor
    · have : -(1 / 4) ≤ ((x i : ℝ) - 1 / 4) / max (quarterGauge x) (1 / 3) := by
        rw [le_div_iff₀ hpos]
        linarith
      linarith
    · have : ((x i : ℝ) - 1 / 4) / max (quarterGauge x) (1 / 3) ≤ 3 / 4 := by
        rw [div_le_iff₀ hpos]
        linarith
      linarith⟩

theorem continuous_quarterSquash : Continuous (quarterSquash (N := N)) := by
  refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
  refine continuous_const.add (Continuous.div (by fun_prop)
    (continuous_quarterGauge.max continuous_const) fun x ↦ ?_)
  exact (lt_max_of_lt_right (by norm_num)).ne'

theorem quarterSquash_of_mem_boundary {x : N → I} (hx : x ∈ Cube.boundary N) :
    quarterSquash x = x := by
  funext i
  refine Subtype.ext ?_
  change 1 / 4 + ((x i : ℝ) - 1 / 4) / max (quarterGauge x) (1 / 3) = x i
  rw [quarterGauge_of_mem_boundary hx, max_eq_left (by norm_num), div_one]
  ring

/-- Either all coordinates of `x` are in `(0, 1/2)`, or the image of `x` is on the boundary and
every coordinate of the image in `(0, 1/2)` comes from a coordinate of `x` in `(0, 1/2)`. -/
theorem quarterSquash_spec (x : N → I) :
    (∀ i, 0 < (x i : ℝ) ∧ (x i : ℝ) < 1 / 2) ∨ (quarterSquash x ∈ Cube.boundary N ∧
      ∀ i, 0 < (quarterSquash x i : ℝ) ∧ (quarterSquash x i : ℝ) < 1 / 2 →
        0 < (x i : ℝ) ∧ (x i : ℝ) < 1 / 2) := by
  rcases lt_or_ge (quarterGauge x) (1 / 3) with h | h
  · refine .inl fun i ↦ ?_
    have h1 := (le_quarterGauge x i).1
    have h2 := (le_quarterGauge x i).2
    constructor <;> linarith
  · have hpos : 0 < quarterGauge x := lt_of_lt_of_le (by norm_num) h
    have hval : ∀ i, (quarterSquash x i : ℝ) = 1 / 4 + ((x i : ℝ) - 1 / 4) / quarterGauge x :=
      fun i ↦ by
        change 1 / 4 + ((x i : ℝ) - 1 / 4) / max (quarterGauge x) (1 / 3) = _
        rw [max_eq_left h]
    refine .inr ⟨?_, fun i hi ↦ ?_⟩
    · obtain ⟨i, hi | hi⟩ := exists_quarterGauge_eq hpos
      · refine ⟨i, .inl (Subtype.ext ?_)⟩
        rw [hval, show (x i : ℝ) - 1 / 4 = -(1 / 4) * quarterGauge x by linarith,
          mul_div_cancel_right₀ _ hpos.ne']
        norm_num
      · refine ⟨i, .inr (Subtype.ext ?_)⟩
        rw [hval, show (x i : ℝ) - 1 / 4 = 3 / 4 * quarterGauge x by linarith,
          mul_div_cancel_right₀ _ hpos.ne']
        norm_num
    · rw [hval] at hi
      have hle := quarterGauge_le_one x
      set j := quarterGauge x
      set r := ((x i : ℝ) - 1 / 4) / j with hr
      have hx : (x i : ℝ) = 1 / 4 + r * j := by
        rw [hr, div_mul_cancel₀ _ hpos.ne']
        ring
      rw [hx]
      constructor <;> nlinarith [hi.1, hi.2]

/-- The intervals `(0, 1/2)` and `(1/2, 1)`, selected by a Boolean. -/
def halfInterval (b : Bool) : Set ℝ := bif b then Ioo 0 (1 / 2) else Ioo (1 / 2) 1

theorem ne_zero_one_of_mem_halfInterval {b : Bool} {t : ℝ} (ht : t ∈ halfInterval b) :
    t ≠ 0 ∧ t ≠ 1 := by
  cases b
  · exact ⟨(lt_trans (by norm_num) ht.1).ne', ht.2.ne⟩
  · exact ⟨ht.1.ne', (ht.2.trans (by norm_num)).ne⟩

theorem disjoint_halfInterval : Disjoint (halfInterval true) (halfInterval false) :=
  Set.disjoint_left.2 fun _ h h' ↦ lt_irrefl _ (h.2.trans h'.1)

/-- A retraction of the cube relative to its boundary such that every point either has all
coordinates in `J`, or is moved to a point of the boundary without new coordinates in `J`; here
`J` is `(0, 1/2)` or `(1/2, 1)`. -/
theorem exists_cube_squash (b : Bool) : ∃ ρ : C(N → I, N → I),
    (∀ x ∈ Cube.boundary N, ρ x = x) ∧ ∀ x : N → I, (∀ i, (x i : ℝ) ∈ halfInterval b) ∨
      (ρ x ∈ Cube.boundary N ∧ ∀ i, (ρ x i : ℝ) ∈ halfInterval b → (x i : ℝ) ∈ halfInterval b) := by
  cases b
  · have hb : ∀ {x : N → I}, x ∈ Cube.boundary N → (fun i ↦ σ (x i)) ∈ Cube.boundary N := by
      rintro x ⟨i, hi | hi⟩
      · exact ⟨i, .inr (by simp [hi])⟩
      · exact ⟨i, .inl (by simp [hi])⟩
    have hσ : ∀ t : I, 0 < ((σ t : I) : ℝ) ∧ ((σ t : I) : ℝ) < 1 / 2 ↔
        (t : ℝ) ∈ halfInterval false := fun t ↦ by
      rw [coe_symm_eq]
      change _ ↔ 1 / 2 < (t : ℝ) ∧ (t : ℝ) < 1
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    refine ⟨⟨fun x i ↦ σ (quarterSquash (fun k ↦ σ (x k)) i), ?_⟩, fun x hx ↦ ?_, fun x ↦ ?_⟩
    · exact continuous_pi fun i ↦ continuous_symm.comp ((continuous_apply i).comp
        (continuous_quarterSquash.comp (continuous_pi fun k ↦
          continuous_symm.comp (continuous_apply k))))
    · funext i
      change σ (quarterSquash (fun k ↦ σ (x k)) i) = x i
      rw [quarterSquash_of_mem_boundary (hb hx), unitInterval.symm_symm]
    · rcases quarterSquash_spec (fun k ↦ σ (x k)) with h | ⟨h, h'⟩
      · exact .inl fun i ↦ (hσ _).1 (h i)
      · refine .inr ⟨hb h, fun i hi ↦ (hσ _).1 (h' i ?_)⟩
        have := (hσ (σ (quarterSquash (fun k ↦ σ (x k)) i))).2 hi
        rwa [unitInterval.symm_symm] at this
  · exact ⟨⟨quarterSquash, continuous_quarterSquash⟩, fun x ↦ quarterSquash_of_mem_boundary,
      fun x ↦ quarterSquash_spec x⟩

/-! ### The local step -/

open Classical in
/-- The number of coordinates of `x` in the interval `halfInterval b`. -/
def halfCount (b : Bool) (x : N → I) : ℕ :=
  (Finset.univ.filter fun i ↦ (x i : ℝ) ∈ halfInterval b).card

open Classical in
theorem halfCount_lt_card (b : Bool) {x : N → I} (hx : x ∈ Cube.boundary N) :
    halfCount b x < Fintype.card N := by
  obtain ⟨i, hi⟩ := hx
  refine Finset.card_lt_univ_of_notMem (x := i) fun h ↦ ?_
  have := ne_zero_one_of_mem_halfInterval (Finset.mem_filter.1 h).2
  rcases hi with hi | hi
  · exact this.1 (by simp [hi])
  · exact this.2 (by simp [hi])

open Classical in
/-- **The local step of the excision theorem.** Let the pair `(A, A₀)` be `p`-connected, let
`f : Iᴺ → A` be a map and `h` a homotopy of `f|∂Iᴺ` such that a point `x` of the boundary with
`h₁(x) ∉ A₀` has at least `p + 1` coordinates in `J`, where `J` is `(0, 1/2)` or `(1/2, 1)`. Then
`h` extends to a homotopy `K` of `f` such that a point `x` with `K₁(x) ∉ A₀` has at least `p + 1`
coordinates in `J`. -/
theorem exists_homotopy_coordinates {A : Type*} [TopologicalSpace A] {A₀ : Set A} {p : ℕ}
    (hA : (ContinuousMap.subtypeVal A₀).IsNConnected p) (b : Bool) (f : C(N → I, A))
    (h : C(I × Cube.boundary N, A)) (h0 : ∀ x, h (0, x) = f x)
    (h1 : ∀ x : Cube.boundary N, h (1, x) ∉ A₀ → p + 1 ≤ halfCount b x.1) :
    ∃ K : C(I × (N → I), A), (∀ x, K (0, x) = f x) ∧
      (∀ t (x : Cube.boundary N), K (t, x) = h (t, x)) ∧
      ∀ x, K (1, x) ∉ A₀ → p + 1 ≤ halfCount b x := by
  have hP : IsDiskPair (Cube.boundary N) (Fintype.card N) := by
    let φ := Fintype.equivFin N
    refine (IsDiskPair.cube _).of_homeomorph
      { toFun := fun x i ↦ x (φ.symm i)
        invFun := fun x i ↦ x (φ i)
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp } fun x ↦ ?_
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨φ.symm i, hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨φ i, ?_⟩
      change x (φ.symm (φ i)) = 0 ∨ x (φ.symm (φ i)) = 1
      rwa [φ.symm_apply_apply]
  obtain ⟨e, he0, heB⟩ := hP.exists_homotopy_extension f h h0
  -- The end of `e` is homotopic relative to the boundary to a map with the property.
  obtain ⟨M, hM0, hMB, hM1⟩ : ∃ M : C(I × (N → I), A), (∀ x, M (0, x) = e (1, x)) ∧
      (∀ s, ∀ x ∈ Cube.boundary N, M (s, x) = e (1, x)) ∧
      ∀ x, M (1, x) ∉ A₀ → p + 1 ≤ halfCount b x := by
    rcases le_or_gt (Fintype.card N) p with hN | hN
    · have hmem : ∀ x : Cube.boundary N, e (1, x) ∈ A₀ := fun x ↦ by
        by_contra hx
        rw [heB] at hx
        have h2 := halfCount_lt_card b x.2
        have h3 := h1 x hx
        omega
      obtain ⟨a', -, L, hL0, hL1, hLs⟩ := (hA.hasDiskLifting hN).exists_lift_pair hP
        ⟨fun x ↦ ⟨e (1, x), hmem x⟩, by fun_prop⟩ ⟨fun x ↦ e (1, x), by fun_prop⟩ fun x ↦ rfl
      exact ⟨L, hL0, fun s x hx ↦ hLs s ⟨x, hx⟩, fun x hx ↦ (hx (by
        rw [hL1]
        exact (a' x).2)).elim⟩
    · obtain ⟨ρ, hρ, hρ'⟩ := exists_cube_squash (N := N) b
      let c : I × (N → I) → N → I := fun w i ↦ ⟨(1 - (w.1 : ℝ)) * w.2 i + w.1 * ρ w.2 i, by
        have h1 := w.1.2
        have h2 := (w.2 i).2
        have h3 := (ρ w.2 i).2
        have h4 : 0 ≤ 1 - (w.1 : ℝ) := by linarith [h1.2]
        constructor
        · have := mul_nonneg h4 h2.1
          have := mul_nonneg h1.1 h3.1
          linarith
        · nlinarith [h1.1, h2.2, h3.2]⟩
      have hc : Continuous c := by
        refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
        have : Continuous fun w : I × (N → I) ↦ (ρ w.2 i : ℝ) := by fun_prop
        fun_prop
      have hc0 : ∀ x, c (0, x) = x := fun x ↦ by
        funext i
        exact Subtype.ext (by simp [c])
      have hc1 : ∀ x, c (1, x) = ρ x := fun x ↦ by
        funext i
        exact Subtype.ext (by simp [c])
      have hcb : ∀ s, ∀ x ∈ Cube.boundary N, c (s, x) = x := fun s x hx ↦ by
        funext i
        refine Subtype.ext ?_
        change (1 - (s : ℝ)) * x i + s * ρ x i = x i
        rw [hρ x hx]
        ring
      refine ⟨⟨fun w ↦ e (1, c w), by fun_prop⟩, fun x ↦ ?_, fun s x hx ↦ ?_, fun x hx ↦ ?_⟩
      · change e (1, c (0, x)) = _
        rw [hc0]
      · change e (1, c (s, x)) = _
        rw [hcb s x hx]
      · change e (1, c (1, x)) ∉ A₀ at hx
        rw [hc1] at hx
        rcases hρ' x with h' | ⟨h', h''⟩
        · have : halfCount b x = Fintype.card N := by
            rw [halfCount, Finset.filter_true_of_mem fun i _ ↦ h' i, Finset.card_univ]
          omega
        · refine (h1 ⟨ρ x, h'⟩ (by rwa [← heB])).trans (Finset.card_le_card fun i hi ↦ ?_)
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, h'' i hi.2⟩
  obtain ⟨K, hK0, hKB, hK1⟩ := hP.exists_homotopy_correct e M hM0 hMB
  refine ⟨K, fun x ↦ (hK0 x).trans (he0 x), fun t x ↦ (hKB t x x.2).trans (heB t x),
    fun x hx ↦ hM1 x (by rwa [← hK1])⟩

end Squash

end TopComb
