module

public import TopComb.EquivariantHomotopy.Suspension.Excision

/-!
# A pair from an open cover

Let the space `Z` be covered by the open sets `Z₁` and `Z₂`, let the pair `(Z₁, Z₁ ∩ Z₂)` be
`p`-connected and let every point of `Z₂` be joined in `Z₂` to a point of `Z₁ ∩ Z₂`. Then the pair
`(Z, Z₂)` is `p`-connected (`TopComb.isNConnected_subtypeVal_of_cover`). This is a special case of
the excision theorem of Blakers and Massey; the proof uses the deformation of a map on a cubical
grid from D. Puppe's proof (`TopComb.exists_grid_deformation`).

The lemma `TopComb.IsDiskPair.exists_homotopy_rel` replaces a homotopy of maps of pairs
`(Dⁿ, S^{n-1}) → (Z, S)` by a homotopy relative to `S^{n-1}`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti
open scoped Topology.Homotopy

namespace TopComb

variable {Z : Type*} [TopologicalSpace Z]

/-- The radial coordinate `x / max(|x|, 1 - s / 2)` in the disk. -/
def radialPush {n : ℕ} (s : I) (x : CubeDisk n) : CubeDisk n :=
  ⟨(max ‖(x : Fin n → ℝ)‖ (1 - s / 2))⁻¹ • (x : Fin n → ℝ), by
    have h2 := s.2.2
    have h : 0 < max ‖(x : Fin n → ℝ)‖ (1 - (s : ℝ) / 2) := lt_max_of_lt_right (by linarith)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h,
      mul_one]
    exact le_max_left _ _⟩

theorem continuous_radialPush {n : ℕ} :
    Continuous fun w : I × CubeDisk n ↦ radialPush w.1 w.2 := by
  have h1 : Continuous fun w : I × CubeDisk n ↦ (w.2 : Fin n → ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h2 : Continuous fun w : I × CubeDisk n ↦ (w.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀
    (h1.norm.max (continuous_const.sub (h2.div_const 2))) fun w ↦ ?_) h1) _
  have h3 : (0 : ℝ) < 1 - (w.1 : ℝ) / 2 := by linarith [w.1.2.2]
  exact (lt_max_of_lt_right h3).ne'

theorem radialPush_zero {n : ℕ} (x : CubeDisk n) : radialPush 0 x = x := by
  have hx := mem_closedBall_zero_iff.1 x.2
  refine Subtype.ext ?_
  change (max ‖(x : Fin n → ℝ)‖ (1 - (0 : ℝ) / 2))⁻¹ • (x : Fin n → ℝ) = x
  rw [zero_div, sub_zero, max_eq_right hx, inv_one, one_smul]

theorem radialPush_of_norm_eq_one {n : ℕ} (s : I) {x : CubeDisk n}
    (hx : ‖(x : Fin n → ℝ)‖ = 1) : radialPush s x = x := by
  have h := s.2.1
  refine Subtype.ext ?_
  change (max ‖(x : Fin n → ℝ)‖ (1 - (s : ℝ) / 2))⁻¹ • (x : Fin n → ℝ) = x
  rw [hx, max_eq_left (by linarith), inv_one, one_smul]

theorem norm_radialPush_one {n : ℕ} {x : CubeDisk n} (hx : (1 / 2 : ℝ) ≤ ‖(x : Fin n → ℝ)‖) :
    ‖(radialPush 1 x : Fin n → ℝ)‖ = 1 := by
  have h0 : 0 < ‖(x : Fin n → ℝ)‖ := by linarith
  change ‖(max ‖(x : Fin n → ℝ)‖ (1 - (1 : ℝ) / 2))⁻¹ • (x : Fin n → ℝ)‖ = 1
  rw [max_eq_left (by linarith), norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']

/-- The time coordinate `min(s, 2(1 - |x|))`. -/
def radialTime {n : ℕ} (s : I) (x : CubeDisk n) : I :=
  ⟨min s (2 * (1 - ‖(x : Fin n → ℝ)‖)), le_min s.2.1 (by
    have := mem_closedBall_zero_iff.1 x.2
    linarith), (min_le_left _ _).trans s.2.2⟩

theorem continuous_radialTime {n : ℕ} :
    Continuous fun w : I × CubeDisk n ↦ radialTime w.1 w.2 := by
  have h1 : Continuous fun w : I × CubeDisk n ↦ (w.2 : Fin n → ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h2 : Continuous fun w : I × CubeDisk n ↦ (w.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact Continuous.subtype_mk
    (h2.min (continuous_const.mul (continuous_const.sub h1.norm))) _

theorem radialTime_zero {n : ℕ} (x : CubeDisk n) : radialTime 0 x = 0 := by
  have hx := mem_closedBall_zero_iff.1 x.2
  refine Subtype.ext ?_
  change min (0 : ℝ) (2 * (1 - ‖(x : Fin n → ℝ)‖)) = 0
  exact min_eq_left (by linarith)

theorem radialTime_of_norm_eq_one {n : ℕ} (s : I) {x : CubeDisk n}
    (hx : ‖(x : Fin n → ℝ)‖ = 1) : radialTime s x = 0 := by
  refine Subtype.ext ?_
  change min (s : ℝ) (2 * (1 - ‖(x : Fin n → ℝ)‖)) = 0
  rw [hx, sub_self, mul_zero]
  exact min_eq_right s.2.1

theorem radialTime_one {n : ℕ} {x : CubeDisk n} (hx : ‖(x : Fin n → ℝ)‖ < 1 / 2) :
    radialTime 1 x = 1 := by
  refine Subtype.ext ?_
  change min (1 : ℝ) (2 * (1 - ‖(x : Fin n → ℝ)‖)) = 1
  exact min_eq_left (by linarith)

/-- The map `(s, x) ↦ (min(s, 2(1 - |x|)), x / max(|x|, 1 - s / 2))` of `I × Dⁿ` to itself. -/
def radialMap (n : ℕ) : C(I × CubeDisk n, I × CubeDisk n) :=
  ContinuousMap.prodMk ⟨_, continuous_radialTime⟩ ⟨_, continuous_radialPush⟩

/-- **Homotopies of pairs.** Let `H` be a homotopy of maps `P → Z` on a disk with boundary `B` which
keeps `B` in the subset `S` and ends in `S`. Then its beginning is homotopic relative to `B` to a
map into `S`. -/
theorem IsDiskPair.exists_homotopy_rel {P : Type*} [TopologicalSpace P] {B : Set P} {n : ℕ}
    (hP : IsDiskPair B n) {S : Set Z} (H : C(I × P, Z)) (hB : ∀ t, ∀ x ∈ B, H (t, x) ∈ S)
    (h1 : ∀ x, H (1, x) ∈ S) :
    ∃ K : C(I × P, Z), (∀ x, K (0, x) = H (0, x)) ∧ (∀ t, ∀ x ∈ B, K (t, x) = H (0, x)) ∧
      ∀ x, K (1, x) ∈ S := by
  obtain ⟨e, he⟩ := hP
  let K : C(I × P, Z) := (H.comp ((ContinuousMap.id I).prodMap (e.symm : C(CubeDisk n, P)))).comp
    ((radialMap n).comp ((ContinuousMap.id I).prodMap (e : C(P, CubeDisk n))))
  refine ⟨K, fun x ↦ ?_, fun t x hx ↦ ?_, fun x ↦ ?_⟩
  · change H (radialTime 0 (e x), e.symm (radialPush 0 (e x))) = _
    rw [radialTime_zero, radialPush_zero, e.symm_apply_apply]
  · change H (radialTime t (e x), e.symm (radialPush t (e x))) = _
    rw [radialTime_of_norm_eq_one t ((he x).2 hx), radialPush_of_norm_eq_one t ((he x).2 hx),
      e.symm_apply_apply]
  · change H (radialTime 1 (e x), e.symm (radialPush 1 (e x))) ∈ S
    rcases le_or_gt (1 / 2 : ℝ) ‖(e x : Fin n → ℝ)‖ with hx | hx
    · refine hB _ _ ((he _).1 ?_)
      rw [e.apply_symm_apply]
      exact norm_radialPush_one hx
    · rw [radialTime_one hx]
      exact h1 _

open Classical in
/-- **A pair from an open cover.** Let `Z₁`, `Z₂` be open and cover `Z`, let the pair
`(Z₁, Z₁ ∩ Z₂)` be `p`-connected and the pair `(Z₂, Z₁ ∩ Z₂)` be `0`-connected. Then the pair
`(Z, Z₂)` is `p`-connected. -/
theorem isNConnected_subtypeVal_of_cover {Z₁ Z₂ : Set Z} {p : ℕ} (ho₁ : IsOpen Z₁)
    (ho₂ : IsOpen Z₂) (hcov : Z₁ ∪ Z₂ = univ)
    (hp : (ContinuousMap.subtypeVal ((↑) ⁻¹' Z₂ : Set Z₁)).IsNConnected p)
    (h0 : (ContinuousMap.subtypeVal ((↑) ⁻¹' Z₁ : Set Z₂)).IsNConnected 0) :
    (ContinuousMap.subtypeVal Z₂).IsNConnected p := by
  refine isNConnected_of_hasDiskLifting fun n hn ↦
    HasDiskLifting.of_pair (IsDiskPair.cube n) fun a b hab ↦ ?_
  let φ : C(I × (Fin n → I), Z) := b.comp ContinuousMap.snd
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (α := I × (Fin n → I))
    (c := fun b : Bool ↦ bif b then φ ⁻¹' Z₁ else φ ⁻¹' Z₂) isCompact_univ (fun b ↦ by
      cases b
      exacts [ho₂.preimage φ.continuous, ho₁.preimage φ.continuous]) (fun w _ ↦ by
      rcases (hcov ▸ mem_univ (φ w) : φ w ∈ Z₁ ∪ Z₂) with h | h
      · exact mem_iUnion.2 ⟨true, h⟩
      · exact mem_iUnion.2 ⟨false, h⟩)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  set M : ℕ := m + 1 with hMdef
  have hM : 0 < M := Nat.succ_pos m
  have hM1 : (1 : ℝ) / M < δ := by
    rw [hMdef]
    exact_mod_cast hm
  let F : C(Option (Fin n) → ℝ, Z) := φ.comp ⟨shrink M, continuous_shrink M⟩
  have hF : ∀ x, gridFace x ⊆ F ⁻¹' Z₁ ∨ gridFace x ⊆ F ⁻¹' Z₂ := fun x ↦ by
    obtain ⟨b, hb⟩ := hball (shrink M x) (mem_univ _)
    have hsub : ∀ z ∈ gridFace x, shrink M z ∈ Metric.ball (shrink M x) δ := fun z hz ↦
      (dist_shrink_le hM hz).trans_lt hM1
    cases b
    · exact .inr fun z hz ↦ hb (hsub z hz)
    · exact .inl fun z hz ↦ hb (hsub z hz)
  obtain ⟨H, hH0, -, hH₂, -, hHe, -⟩ := exists_grid_deformation hp h0 F hF
  let Φ : C(I × (Fin n → I), Z) := H.comp ⟨fun r ↦ (r.1, stretch M (0, r.2)),
    continuous_fst.prodMk ((continuous_stretch M).comp (continuous_const.prodMk continuous_snd))⟩
  have hΦ0 : ∀ x, Φ (0, x) = b x := fun x ↦ by
    change H (0, stretch M (0, x)) = b x
    rw [hH0]
    change b (shrink M (stretch M (0, x))).2 = b x
    rw [shrink_stretch hM]
  obtain ⟨K, hK0, hKB, hK1⟩ := (IsDiskPair.cube n).exists_homotopy_rel (S := Z₂) Φ
    (fun t x hx ↦ hH₂ _ (fun z hz ↦ by
      obtain ⟨i, hi⟩ := hx
      have hz' : (shrink M z).2 ∈ Cube.boundary (Fin n) :=
        ⟨i, by rwa [shrink_snd_eq (w := (0, x)) hM hi hz]⟩
      change b (shrink M z).2 ∈ Z₂
      have := hab ⟨_, hz'⟩
      exact this ▸ (a ⟨_, hz'⟩).2) t)
    (fun x ↦ by
      by_contra h
      have h3 : p + 1 ≤ fractCount true (stretch M ((0 : I), x)) := hHe _ h
      have h4 : fractCount true (stretch M ((0 : I), x)) ≤ n := by
        have h5 : (Finset.univ.filter fun i ↦
            Int.fract (stretch M ((0 : I), x) i) ∈ halfInterval true) ⊆
              Finset.univ.erase none := fun i hi ↦ by
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
          rintro rfl
          have h6 : Int.fract (stretch M ((0 : I), x) none) = 0 := by simp [stretch]
          exact (ne_zero_one_of_mem_halfInterval (Finset.mem_filter.1 hi).2).1 h6
        refine (Finset.card_le_card h5).trans ?_
        simp
      omega)
  refine ⟨⟨fun x ↦ ⟨K (1, x), hK1 x⟩, by fun_prop⟩, fun x ↦ Subtype.ext ?_, K, fun x ↦ ?_,
    fun x ↦ rfl, fun t x ↦ ?_⟩
  · exact (hKB 1 x x.2).trans ((hΦ0 x).trans (hab x))
  · exact (hK0 x).trans (hΦ0 x)
  · exact (hKB t x x.2).trans (hΦ0 x)

end TopComb
