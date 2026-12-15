module

public import FanCovering.Examples
public import FanCovering.Colorful
public import TopComb.Tverberg.LinearRadon

@[expose] public section

/-!
# Fan families: Theorems 7.2 and 7.3

Section 7 of arXiv:2509.07247. A pair `(σ, τ)` of disjoint index sets stands for the face
`σ ∪ −τ` of the boundary `∂◇` of the crosspolytope. A family `K` of such pairs is *Fan* for `Sᵈ`
(`FanCovering.IsFan`) if every antipodal covering of `Sᵈ` has `(σ, τ) ∈ K` with
`⋂_{i ∈ σ} Aᵢ ∩ ⋂_{i ∈ τ} (−Aᵢ) ≠ ∅`.

The families are closed under enlarging a face (`FanCovering.UpClosed`), as the Radon pairs of
Theorem 7.3 are, and under the antipodal map. The faces not in `K` then form a subcomplex of
`∂◇`; `K^c` is its barycentric subdivision, whose realization is the union of these faces,
`FanCovering.complSpace K = {z ∈ ∂◇ | (z⁺, z⁻) ∉ K}`.

* `FanCovering.theorem_7_2_fan`: an odd map `K^c → ℝᵈ ∖ {0}` makes `K` Fan.
* `FanCovering.theorem_7_2_not_fan`: an odd map `Sᵈ → K^c` makes `K` not Fan.
* `FanCovering.isFan_iff_of_isTidy`: for tidy `K^c`, the Fan families are those of Theorem 7.1.
* `FanCovering.theorem_7_3`: for generic points and a minimal Radon pair `(A, B)`, the Radon pairs
  other than `(A, B)`, `(B, A)` are not Fan.
-/

noncomputable section

open Set Finset TopComb TopComb.Examples

namespace FanCovering

variable {d M : ℕ}

/-! ### Fan families and `K^c` -/

/-- `K` is *Fan* for `Sᵈ`: for every antipodal covering `A₀, …, A_M` of `Sᵈ` there are disjoint
`σ`, `τ` with `σ ∪ −τ ∈ K` and `⋂_{i ∈ σ} Aᵢ ∩ ⋂_{i ∈ τ} (−Aᵢ) ≠ ∅`. -/
def IsFan (d : ℕ) (K : Set (Finset (Fin (M + 1)) × Finset (Fin (M + 1)))) : Prop :=
  ∀ C : AntipodalCover d M, ∃ σ τ, Disjoint σ τ ∧ (σ, τ) ∈ K ∧
    ∃ y, (∀ i ∈ σ, y ∈ C.A i) ∧ ∀ i ∈ τ, -y ∈ C.A i

/-- `K` contains every face of `∂◇` that contains a face of `K`. -/
def UpClosed (K : Set (Finset (Fin (M + 1)) × Finset (Fin (M + 1)))) : Prop :=
  ∀ σ τ σ' τ', (σ, τ) ∈ K → σ ⊆ σ' → τ ⊆ τ' → Disjoint σ' τ' → (σ', τ') ∈ K

/-- `K` is invariant under the antipodal map `σ ∪ −τ ↦ τ ∪ −σ`. -/
def SwapInvariant (K : Set (Finset (Fin (M + 1)) × Finset (Fin (M + 1)))) : Prop :=
  ∀ σ τ, (σ, τ) ∈ K → (τ, σ) ∈ K

/-- The realization of `K^c`: the points of `∂◇` whose sign pattern is not in `K`. -/
def complSpace (K : Set (Finset (Fin (M + 1)) × Finset (Fin (M + 1)))) :
    Set (Fin (M + 1) → ℝ) :=
  {z | z ∈ CrosspolytopeBoundary M ∧ (posSupp z, negSupp z) ∉ K}

variable {K : Set (Finset (Fin (M + 1)) × Finset (Fin (M + 1)))}

/-- The points whose sign pattern is in an upward closed `K` form an open set. -/
theorem isOpen_setOf_pattern_mem (hK : UpClosed K) :
    IsOpen {z : Fin (M + 1) → ℝ | (posSupp z, negSupp z) ∈ K} := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have h₁ : ∀ᶠ w in nhds z, ∀ i ∈ posSupp z, 0 < w i :=
    (Filter.eventually_all_finset _).2 fun i hi =>
      continuousAt_const.eventually_lt (continuous_apply i).continuousAt (mem_posSupp.1 hi)
  have h₂ : ∀ᶠ w in nhds z, ∀ i ∈ negSupp z, w i < 0 :=
    (Filter.eventually_all_finset _).2 fun i hi =>
      (continuous_apply i).continuousAt.eventually_lt continuousAt_const (mem_negSupp.1 hi)
  filter_upwards [h₁, h₂] with w hw₁ hw₂
  exact hK _ _ _ _ hz (fun i hi => mem_posSupp.2 (hw₁ i hi))
    (fun i hi => mem_negSupp.2 (hw₂ i hi)) (disjoint_posSupp_negSupp w)

theorem isClosed_complSpace (hK : UpClosed K) : IsClosed (complSpace K) :=
  (isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).abs)
    continuous_const).inter (isOpen_setOf_pattern_mem hK).isClosed_compl

theorem neg_mem_complSpace (hS : SwapInvariant K) {z : Fin (M + 1) → ℝ}
    (hz : z ∈ complSpace K) : -z ∈ complSpace K := by
  refine ⟨by simpa [CrosspolytopeBoundary] using hz.1, fun h => hz.2 ?_⟩
  · rw [posSupp_neg, negSupp_neg] at h
    exact hS _ _ h

/-! ### Theorem 7.2 -/

/-- The construction of Theorem 7.2, first part: a continuous odd map `K^c → ℝᵈ ∖ {0}` extends to
a continuous odd map `ℝ^{M+1} → ℝᵈ` whose zeros on `∂◇` have their sign patterns in `K`. -/
theorem exists_odd_of_complSpace (hK : UpClosed K) (hS : SwapInvariant K)
    (h : (Fin (M + 1) → ℝ) → Fin d → ℝ) (hh : ContinuousOn h (complSpace K))
    (hodd : ∀ z ∈ complSpace K, h (-z) = -h z) (hne : ∀ z ∈ complSpace K, h z ≠ 0) :
    ∃ f : (Fin (M + 1) → ℝ) → Fin d → ℝ, Continuous f ∧ (∀ z, f (-z) = -f z) ∧
      ∀ z ∈ CrosspolytopeBoundary M, f z = 0 → (posSupp z, negSupp z) ∈ K := by
  obtain ⟨H, hH⟩ := ContinuousMap.exists_restrict_eq (isClosed_complSpace hK)
    ⟨(complSpace K).domRestrict h, hh.domRestrict⟩
  have hHz : ∀ z ∈ complSpace K, H z = h z := fun z hz =>
    DFunLike.congr_fun hH ⟨z, hz⟩
  refine ⟨fun z => (1 / 2 : ℝ) • (H z - H (-z)), by fun_prop, fun z => ?_, fun z hz h0 => ?_⟩
  · simp only [neg_neg]
    rw [← smul_neg, neg_sub]
  · by_contra hK'
    have hc : z ∈ complSpace K := ⟨hz, hK'⟩
    simp only at h0
    rw [hHz z hc, hHz _ (neg_mem_complSpace hS hc), hodd z hc, sub_neg_eq_add, ← two_smul ℝ,
      smul_smul] at h0
    norm_num at h0
    exact hne z hc h0

/-- **Theorem 7.2**, first part. Let `K` be closed under enlarging faces and under the antipodal
map. If there is a continuous odd map from `K^c` to `ℝᵈ ∖ {0}` (that is, a `ℤ/2`-map
`K^c → S^{d−1}`), then `K` is Fan for `Sᵈ`. Theorem 7.2 of arXiv:2509.07247. -/
theorem theorem_7_2_fan (hK : UpClosed K) (hS : SwapInvariant K)
    (h : (Fin (M + 1) → ℝ) → Fin d → ℝ) (hh : ContinuousOn h (complSpace K))
    (hodd : ∀ z ∈ complSpace K, h (-z) = -h z) (hne : ∀ z ∈ complSpace K, h z ≠ 0) :
    IsFan d K := by
  obtain ⟨f, hf, hfo, hz⟩ := exists_odd_of_complSpace hK hS h hh hodd hne
  exact fun C => theorem_7_1 K f hf.continuousOn (fun z _ => hfo z) hz C

/-- **Theorem 7.2**, second part. Let `K` be closed under enlarging faces. If there is a continuous
odd map `Sᵈ → K^c`, then `K` is not Fan for `Sᵈ`. Theorem 7.2 of arXiv:2509.07247. -/
theorem theorem_7_2_not_fan (hK : UpClosed K) (g : Sphere d → Fin (M + 1) → ℝ)
    (hg : Continuous g) (hodd : ∀ y, g (-y) = -g y) (hmem : ∀ y, g y ∈ complSpace K) :
    ¬ IsFan d K := by
  intro hF
  have hne : ∀ y, g y ≠ 0 := fun y h0 => by
    have := (hmem y).1
    rw [h0] at this
    simp [CrosspolytopeBoundary] at this
  let f : Fin (M + 1) → C(Sphere d, ℝ) := fun i => ⟨fun y => g y i, (continuous_apply i).comp hg⟩
  have hf : ∀ i y, f i y = g y i := fun _ _ => rfl
  have hnz : ∀ y, ∃ i, f i y ≠ 0 := fun y => Function.ne_iff.1 (hne y)
  obtain ⟨σ, τ, -, hK', y, hσ, hτ⟩ :=
    hF (AntipodalCover.ofOdd f (fun i y => by simp [hf, hodd]) hnz)
  obtain ⟨k, hk⟩ := hnz y
  have hk' : 0 < |g y k| := abs_pos.2 hk
  apply (hmem y).2
  refine hK σ τ _ _ hK' (fun i hi => ?_) (fun i hi => ?_) (disjoint_posSupp_negSupp _)
  · have := (AntipodalCover.mem_ofOdd.1 (hσ i hi)) k
    rw [hf, hf] at this
    exact mem_posSupp.2 (lt_of_lt_of_le hk' this)
  · have := (AntipodalCover.mem_ofOdd.1 (hτ i hi)) k
    rw [hf, hf, hodd, Pi.neg_apply, Pi.neg_apply, abs_neg] at this
    exact mem_negSupp.2 (by linarith)

/-! ### Tidy spaces -/

/-- A `ℤ/2`-map `Sⁿ → X` into a subset of `ℝ^{M+1}` (with the action `z ↦ −z`). -/
def HasSphereMap (n : ℕ) (X : Set (Fin (M + 1) → ℝ)) : Prop :=
  ∃ g : Sphere n → Fin (M + 1) → ℝ, Continuous g ∧ (∀ y, g (-y) = -g y) ∧ ∀ y, g y ∈ X

/-- `X` is *tidy*: for the largest `n` with a `ℤ/2`-map `Sⁿ → X` there is a `ℤ/2`-map
`X → Sⁿ`, that is, a continuous odd map `X → ℝ^{n+1} ∖ {0}`. -/
def IsTidy (X : Set (Fin (M + 1) → ℝ)) : Prop :=
  ∀ n, HasSphereMap n X → (∀ m, n < m → ¬ HasSphereMap m X) →
    ∃ h : (Fin (M + 1) → ℝ) → Fin (n + 1) → ℝ, ContinuousOn h X ∧ (∀ z ∈ X, h (-z) = -h z) ∧
      ∀ z ∈ X, h z ≠ 0

/-- The coordinates of `y ∈ Sᵈ` followed by zeros, in `ℝ^{m+1}`. -/
def padSphere {m : ℕ} (y : Sphere d) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun j => if hj : (j : ℕ) < d + 1 then coord ⟨j, hj⟩ y else 0

theorem padSphere_ne_zero {m : ℕ} (hdm : d ≤ m) (y : Sphere d) :
    padSphere (m := m) y ≠ 0 := fun h0 => by
  obtain ⟨k, hk⟩ := exists_coord_ne_zero y
  have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v ⟨k, by omega⟩) h0
  simp only [padSphere, PiLp.toLp_apply, k.2, dite_true, PiLp.zero_apply] at this
  exact hk this

theorem continuous_padSphere {m : ℕ} : Continuous (padSphere (d := d) (m := m)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
    by_cases hj : (j : ℕ) < d + 1
    · simp only [hj, dite_true]; exact (coord _).continuous
    · simp only [hj, dite_false]; exact continuous_const)

theorem padSphere_neg {m : ℕ} (y : Sphere d) : padSphere (m := m) (-y) = -padSphere y := by
  ext j
  simp only [padSphere, PiLp.toLp_apply, PiLp.neg_apply]
  split_ifs <;> simp

/-- The odd inclusion `Sᵈ → Sᵐ` for `d ≤ m`. -/
def sphereIncl {m : ℕ} (hdm : d ≤ m) (y : Sphere d) : Sphere m :=
  ⟨‖padSphere (m := m) y‖⁻¹ • padSphere y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (padSphere_ne_zero hdm y))]⟩

theorem continuous_sphereIncl {m : ℕ} (hdm : d ≤ m) : Continuous (sphereIncl hdm) :=
  Continuous.subtype_mk ((continuous_padSphere.norm.inv₀ fun y =>
    norm_ne_zero_iff.2 (padSphere_ne_zero hdm y)).smul continuous_padSphere) _

theorem sphereIncl_neg {m : ℕ} (hdm : d ≤ m) (y : Sphere d) :
    sphereIncl hdm (-y) = -sphereIncl hdm y :=
  Subtype.ext (by simp [sphereIncl, padSphere_neg])

theorem HasSphereMap.mono {m : ℕ} {X : Set (Fin (M + 1) → ℝ)} (h : HasSphereMap m X)
    (hdm : d ≤ m) : HasSphereMap d X := by
  obtain ⟨g, hg, hodd, hmem⟩ := h
  exact ⟨g ∘ sphereIncl hdm, hg.comp (continuous_sphereIncl hdm),
    fun y => by simp [sphereIncl_neg, hodd], fun y => hmem _⟩

/-- **Tidy spaces** (Section 7). Let `K` be closed under enlarging faces and under the antipodal
map, with `K^c` tidy. Then `K` is Fan for `Sᵈ` if and only if `K` contains the sign patterns of
the zeros on `∂◇` of a continuous odd map `∂◇ → ℝᵈ`: Theorem 7.1 characterizes these Fan families.
Section 7 of arXiv:2509.07247. -/
theorem isFan_iff_of_isTidy (hK : UpClosed K) (hS : SwapInvariant K)
    (hT : IsTidy (complSpace K)) :
    IsFan d K ↔ ∃ f : (Fin (M + 1) → ℝ) → Fin d → ℝ,
      ContinuousOn f (CrosspolytopeBoundary M) ∧
      (∀ z ∈ CrosspolytopeBoundary M, f (-z) = -f z) ∧
      ∀ z ∈ CrosspolytopeBoundary M, f z = 0 → (posSupp z, negSupp z) ∈ K := by
  classical
  refine ⟨fun hF => ?_, fun ⟨f, hf, hodd, hz⟩ C => theorem_7_1 K f hf hodd hz C⟩
  by_cases hE : (complSpace K).Nonempty
  swap
  · refine ⟨fun _ => 0, continuousOn_const, fun _ _ => by simp, fun z hz _ => ?_⟩
    by_contra h
    exact hE ⟨z, hz, h⟩
  obtain ⟨z₀, hz₀⟩ := hE
  have hnot : ∀ m, d ≤ m → ¬ HasSphereMap m (complSpace K) := fun m hm ⟨g, hg, hodd, hmem⟩ => by
    obtain ⟨g', hg', hodd', hmem'⟩ := HasSphereMap.mono ⟨g, hg, hodd, hmem⟩ hm
    exact theorem_7_2_not_fan hK g' hg' hodd' hmem' hF
  have h0 : HasSphereMap 0 (complSpace K) := by
    refine ⟨fun y => coord 0 y • z₀, (coord 0).continuous.smul continuous_const,
      fun y => by simp [neg_smul], fun y => ?_⟩
    have hsq : coord 0 y ^ 2 = 1 := by simpa using sum_coord_sq y
    rcases sq_eq_one_iff.1 hsq with h | h
    · simpa [h] using hz₀
    · simpa [h] using neg_mem_complSpace hS hz₀
  let n₀ := Nat.findGreatest (fun n => HasSphereMap n (complSpace K)) d
  have hn₀ : HasSphereMap n₀ (complSpace K) :=
    Nat.findGreatest_spec (P := fun n => HasSphereMap n (complSpace K)) (Nat.zero_le d) h0
  have hn₀d : n₀ < d := lt_of_le_of_ne (Nat.findGreatest_le d) fun h => hnot _ h.ge hn₀
  obtain ⟨h, hh, hodd, hne⟩ := hT n₀ hn₀ fun m hm hmap => by
    rcases le_or_gt m d with hmd | hmd
    · exact Nat.findGreatest_is_greatest hm hmd hmap
    · exact hnot m hmd.le hmap
  let h' : (Fin (M + 1) → ℝ) → Fin d → ℝ := fun z j =>
    if hj : (j : ℕ) < n₀ + 1 then h z ⟨j, hj⟩ else 0
  have hc : ContinuousOn h' (complSpace K) := continuousOn_pi.2 fun j => by
    by_cases hj : (j : ℕ) < n₀ + 1
    · simp only [h', hj, dite_true]; exact (continuous_apply _).comp_continuousOn hh
    · simp only [h', hj, dite_false]; exact continuousOn_const
  have ho : ∀ z ∈ complSpace K, h' (-z) = -h' z := fun z hz => by
    funext j
    simp only [h', Pi.neg_apply]
    split_ifs <;> simp [hodd z hz]
  have hn : ∀ z ∈ complSpace K, h' z ≠ 0 := fun z hz h0' => by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (hne z hz)
    have := congrFun h0' ⟨k, by omega⟩
    simp only [h', k.2, dite_true, Pi.zero_apply] at this
    exact hk this
  obtain ⟨f, hf, hfo, hz⟩ := exists_odd_of_complSpace hK hS h' hc ho hn
  exact ⟨f, hf.continuousOn, fun z _ => hfo z, hz⟩

/-! ### Radon pairs and affine dependences -/

variable {e : ℕ}

/-- `(S, T)` is a Radon pair for `x₀, …, x_M ∈ ℝᵉ`: `S`, `T` are disjoint and
`conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅`. -/
def IsRadon (x : Fin (M + 1) → Fin e → ℝ) (S T : Finset (Fin (M + 1))) : Prop :=
  Disjoint S T ∧ (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty

/-- The points `x₀, …, x_M ∈ ℝᵉ` are *generic*: every Radon pair involves at least `e + 2` of
them (`d + 1` for `ℝ^{d−1}`), as a family (`IsGenericFamily`). -/
def IsGeneric (x : Fin (M + 1) → Fin e → ℝ) : Prop :=
  IsGenericFamily x

/-- `(A, B)` is a *minimal* Radon pair: a Radon pair none of whose proper subpairs `(P, Q)`,
`P ⊆ A`, `Q ⊆ B`, is a Radon pair. -/
def IsMinimalRadon (x : Fin (M + 1) → Fin e → ℝ) (A B : Finset (Fin (M + 1))) : Prop :=
  IsRadon x A B ∧ ∀ P Q, P ⊆ A → Q ⊆ B → IsRadon x P Q → P = A ∧ Q = B

/-- The family of Theorem 7.3: the Radon pairs other than `(A, B)` and `(B, A)`. -/
def radonFamily (x : Fin (M + 1) → Fin e → ℝ) (A B : Finset (Fin (M + 1))) :
    Set (Finset (Fin (M + 1)) × Finset (Fin (M + 1))) :=
  {p | IsRadon x p.1 p.2 ∧ p ≠ (A, B) ∧ p ≠ (B, A)}

variable {x : Fin (M + 1) → Fin e → ℝ}

theorem IsRadon.symm {S T : Finset (Fin (M + 1))} (h : IsRadon x S T) : IsRadon x T S :=
  ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩

theorem IsRadon.mono {S T S' T' : Finset (Fin (M + 1))} (h : IsRadon x S T) (hS : S ⊆ S')
    (hT : T ⊆ T') (hd : Disjoint S' T') : IsRadon x S' T' := by
  obtain ⟨p, hp₁, hp₂⟩ := h.2
  exact ⟨hd, p, convexHull_mono (image_mono (coe_subset.2 hS)) hp₁,
    convexHull_mono (image_mono (coe_subset.2 hT)) hp₂⟩

/-- A sum `∑ lᵢ Fᵢ` splits over the positive and the negative support of `l`. -/
theorem sum_smul_eq_pos_add_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : Fin (M + 1) → ℝ) (F : Fin (M + 1) → E) :
    ∑ i, l i • F i = ∑ i ∈ posSupp l, l i • F i + ∑ i ∈ negSupp l, l i • F i := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => 0 < l i),
    ← sum_filter_add_sum_filter_not (univ.filter fun i => ¬0 < l i) (fun i => l i < 0)]
  have h0 : ∑ i ∈ (univ.filter fun i => ¬0 < l i).filter fun i => ¬l i < 0, l i • F i = 0 :=
    sum_eq_zero fun i hi => by
      rw [mem_filter, mem_filter] at hi
      have h1 := hi.1.2
      have h2 := hi.2
      rw [not_lt] at h1 h2
      rw [show l i = 0 by linarith, zero_smul]
  have hneg : ((univ.filter fun i => ¬0 < l i).filter fun i => l i < 0) = negSupp l := by
    ext i
    simp only [negSupp, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, not_lt.2 h.2.le⟩, h.2⟩⟩
  rw [h0, add_zero, hneg]
  rfl

theorem exists_pos_of_isAffRel {l : Fin (M + 1) → ℝ} (hl : IsAffRel x l) (h0 : l ≠ 0) :
    ∃ j, 0 < l j := by
  by_contra h
  push Not at h
  exact h0 (funext fun i => (sum_eq_zero_iff_of_nonpos fun j _ => h j).1 hl.1 i (mem_univ i))

/-- A nonzero affine dependence `l` gives the Radon pair `({l > 0}, {l < 0})` (Lemma 2.1). -/
theorem isRadon_of_isAffRel {l : Fin (M + 1) → ℝ} (hl : IsAffRel x l) (h0 : l ≠ 0) :
    IsRadon x (posSupp l) (negSupp l) := by
  have hsum := sum_smul_eq_pos_add_neg l fun _ => (1 : ℝ)
  have hvec := sum_smul_eq_pos_add_neg l x
  simp only [smul_eq_mul, mul_one] at hsum
  rw [hl.1] at hsum
  rw [hl.2] at hvec
  obtain ⟨j, hj⟩ := exists_pos_of_isAffRel hl h0
  have hP : 0 < ∑ i ∈ posSupp l, l i :=
    sum_pos' (fun i hi => (mem_posSupp.1 hi).le) ⟨j, mem_posSupp.2 hj, hj⟩
  have hN : ∑ i ∈ negSupp l, -l i = ∑ i ∈ posSupp l, l i := by
    rw [sum_neg_distrib]; linarith
  refine ⟨disjoint_posSupp_negSupp l, (posSupp l).centerMass l x, ?_, ?_⟩
  · exact (posSupp l).centerMass_mem_convexHull (fun i hi => (mem_posSupp.1 hi).le) hP
      fun i hi => mem_image_of_mem x (mem_coe.2 hi)
  · have hc : (posSupp l).centerMass l x = (negSupp l).centerMass (fun i => -l i) x := by
      simp only [centerMass, hN, neg_smul, sum_neg_distrib]
      rw [eq_neg_of_add_eq_zero_left hvec.symm]
    rw [hc]
    exact (negSupp l).centerMass_mem_convexHull (fun i hi => by linarith [mem_negSupp.1 hi])
      (hN ▸ hP) fun i hi => mem_image_of_mem x (mem_coe.2 hi)

/-- A Radon pair `(S, T)` carries a nonzero affine dependence `l` with `{l > 0} ⊆ S` and
`{l < 0} ⊆ T`. -/
theorem exists_isAffRel_of_isRadon {S T : Finset (Fin (M + 1))} (h : IsRadon x S T) :
    ∃ l, IsAffRel x l ∧ l ≠ 0 ∧ posSupp l ⊆ S ∧ negSupp l ⊆ T := by
  obtain ⟨p, hp₁, hp₂⟩ := h.2
  rw [← affMap_image_face] at hp₁ hp₂
  obtain ⟨a, ha, rfl⟩ := hp₁
  obtain ⟨b, hb, hab⟩ := hp₂
  obtain ⟨ha0, ha1, has⟩ := mem_face_iff.1 ha
  obtain ⟨hb0, hb1, hbs⟩ := mem_face_iff.1 hb
  refine ⟨a - b, ⟨?_, ?_⟩, fun h0 => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp [sum_sub_distrib, ha1, hb1]
  · simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
    simp only [affMap] at hab
    rw [hab, sub_self]
  · have hz : ∀ i, a i = 0 := fun i => by
      by_cases hi : i ∈ S
      · have := congrFun h0 i
        simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
        rw [this]; exact hbs i (disjoint_left.1 h.1 hi)
      · exact has i hi
    simp [hz] at ha1
  · by_contra hS
    have := mem_posSupp.1 hi
    simp only [Pi.sub_apply, has i hS] at this
    linarith [hb0 i]
  · by_contra hT
    have := mem_negSupp.1 hi
    simp only [Pi.sub_apply, hbs i hT] at this
    linarith [ha0 i]

/-- At least `e + 2` of the points carry a nonzero affine dependence. -/
theorem exists_isAffRel_supported (x : Fin (M + 1) → Fin e → ℝ) (s : Finset (Fin (M + 1)))
    (hs : e + 2 ≤ #s) : ∃ μ, IsAffRel x μ ∧ μ ≠ 0 ∧ ∀ i ∉ s, μ i = 0 := by
  let v : s → (Fin e → ℝ) × ℝ := fun i => (x i, 1)
  have hni : ¬ LinearIndependent ℝ v := fun hli => by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_self] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hni
  let μ : Fin (M + 1) → ℝ := fun j => if h : j ∈ s then g ⟨j, h⟩ else 0
  have key : ∀ F : Fin (M + 1) → (Fin e → ℝ) × ℝ, ∑ j, μ j • F j = ∑ i : s, g i • F i := by
    intro F
    rw [← sum_subset (subset_univ s) (fun j _ hj => by simp [μ, hj]), ← sum_attach s,
      univ_eq_attach]
    exact sum_congr rfl fun j _ => by simp [μ, j.2]
  have h₀ := key fun j => (x j, 1)
  rw [hg] at h₀
  refine ⟨μ, ⟨?_, ?_⟩, fun h0 => hi ?_, fun j hj => by simp [μ, hj]⟩
  · simpa [Prod.snd_sum] using congrArg Prod.snd h₀
  · simpa [Prod.fst_sum] using congrArg Prod.fst h₀
  · simpa [μ, i.2] using congrFun h0 i.1

/-- Given `ν` and a nonzero `μ`, some `ν − tμ` vanishes at a coordinate where `μ` does not, and
keeps the sign of `ν` at every coordinate where it does not vanish. -/
theorem exists_sub_smul_eq_zero (ν μ : Fin (M + 1) → ℝ) (hμ : μ ≠ 0) :
    ∃ t : ℝ, ∃ i₀, μ i₀ ≠ 0 ∧ ν i₀ - t * μ i₀ = 0 ∧
      ∀ i, (0 < ν i → 0 ≤ ν i - t * μ i) ∧ (ν i < 0 → ν i - t * μ i ≤ 0) := by
  have hne : (univ.filter fun i => μ i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
    exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image _ (fun i => |ν i| / |μ i|) hne
  have hμ₀ : μ i₀ ≠ 0 := (mem_filter.1 hi₀).2
  refine ⟨ν i₀ / μ i₀, i₀, hμ₀, by field_simp; ring, fun i => ?_⟩
  have hb : |ν i₀ / μ i₀ * μ i| ≤ |ν i| := by
    by_cases hμi : μ i = 0
    · simp [hμi]
    · have := hmin i (mem_filter.2 ⟨mem_univ i, hμi⟩)
      rw [abs_mul, abs_div]
      calc |ν i₀| / |μ i₀| * |μ i| ≤ |ν i| / |μ i| * |μ i| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = |ν i| := div_mul_cancel₀ _ (abs_ne_zero.2 hμi)
  have h₁ := le_abs_self (ν i₀ / μ i₀ * μ i)
  have h₂ := neg_abs_le (ν i₀ / μ i₀ * μ i)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [abs_of_pos h] at hb; linarith
  · rw [abs_of_neg h] at hb; linarith

theorem card_add_card_le {P Q V : Finset (Fin (M + 1))} (hPQ : Disjoint P Q) (h : P ∪ Q ⊆ V) :
    #P + #Q ≤ #V := by
  rw [← card_union_of_disjoint hPQ]
  exact card_le_card h

section Minimal

variable {A B : Finset (Fin (M + 1))}

/-- The dependence of a minimal Radon pair `(A, B)` is positive on `A` and negative on `B`. -/
theorem IsMinimalRadon.exists_isAffRel (hAB : IsMinimalRadon x A B) :
    ∃ ν, IsAffRel x ν ∧ ν ≠ 0 ∧ posSupp ν = A ∧ negSupp ν = B := by
  obtain ⟨ν, hν, hν0, hA, hB⟩ := exists_isAffRel_of_isRadon hAB.1
  obtain ⟨h₁, h₂⟩ := hAB.2 _ _ hA hB (isRadon_of_isAffRel hν hν0)
  exact ⟨ν, hν, hν0, h₁, h₂⟩

theorem eq_zero_of_notMem {ν : Fin (M + 1) → ℝ} {i : Fin (M + 1)}
    (hi : i ∉ posSupp ν ∪ negSupp ν) : ν i = 0 := by
  simp only [Finset.mem_union, mem_posSupp, mem_negSupp, not_or, not_lt] at hi
  linarith [hi.1, hi.2]

/-- For generic points, a minimal Radon pair involves exactly `e + 2` points. -/
theorem IsMinimalRadon.card_eq (hgen : IsGeneric x) (hAB : IsMinimalRadon x A B) :
    #(A ∪ B) = e + 2 := by
  rw [card_union_of_disjoint hAB.1.1]
  refine le_antisymm ?_ (hgen _ _ hAB.1.1 hAB.1.2)
  by_contra hlt
  push Not at hlt
  obtain ⟨ν, hν, hν0, hA, hB⟩ := hAB.exists_isAffRel
  obtain ⟨j, hj⟩ := exists_pos_of_isAffRel hν hν0
  have hjA : j ∈ A := hA ▸ mem_posSupp.2 hj
  have hs : e + 2 ≤ #((A ∪ B).erase j) := by
    rw [card_erase_of_mem (mem_union_left _ hjA), card_union_of_disjoint hAB.1.1]
    omega
  obtain ⟨μ, hμ, hμ0, hμs⟩ := exists_isAffRel_supported x _ hs
  obtain ⟨t, i₀, hμi₀, hw₀, hsign⟩ := exists_sub_smul_eq_zero ν μ hμ0
  have hw : IsAffRel x (ν - t • μ) := hν.sub (hμ.smul t)
  have hwj : (ν - t • μ) j = ν j := by
    rw [Pi.sub_apply, Pi.smul_apply, hμs j (notMem_erase j _), smul_zero, sub_zero]
  have hw0 : ν - t • μ ≠ 0 := fun h => by
    have := congrFun h j
    rw [hwj] at this
    simp only [Pi.zero_apply] at this
    linarith
  have hμout : ∀ i, ν i = 0 → μ i = 0 := fun i hi => hμs i fun hm => by
    have : i ∈ posSupp ν ∪ negSupp ν := by
      rw [hA, hB]; exact mem_of_mem_erase hm
    simp only [Finset.mem_union, mem_posSupp, mem_negSupp] at this
    rcases this with h | h <;> linarith
  have hP : posSupp (ν - t • μ) ⊆ A := fun i hi => by
    rw [← hA, mem_posSupp]
    have hi' := mem_posSupp.1 hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi'
    rcases lt_trichotomy (ν i) 0 with h | h | h
    · linarith [(hsign i).2 h]
    · rw [h, hμout i h] at hi'; simp at hi'
    · exact h
  have hN : negSupp (ν - t • μ) ⊆ B := fun i hi => by
    rw [← hB, mem_negSupp]
    have hi' := mem_negSupp.1 hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi'
    rcases lt_trichotomy (ν i) 0 with h | h | h
    · exact h
    · rw [h, hμout i h] at hi'; simp at hi'
    · linarith [(hsign i).1 h]
  obtain ⟨h₁, h₂⟩ := hAB.2 _ _ hP hN (isRadon_of_isAffRel hw hw0)
  have hi₀ : i₀ ∈ A ∪ B := mem_of_mem_erase (by_contra fun h => hμi₀ (hμs i₀ h))
  rw [← h₁, ← h₂] at hi₀
  have := eq_zero_of_notMem (ν := ν - t • μ) (i := i₀)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Finset.mem_union, mem_posSupp, mem_negSupp, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, hw₀] at hi₀
  simp at hi₀

/-- For generic points and a minimal Radon pair `(A, B)`, no partition of `A ∪ B` other than
`(A, B)`, `(B, A)` is a Radon pair. -/
theorem IsMinimalRadon.eq_of_isRadon (hgen : IsGeneric x) (hAB : IsMinimalRadon x A B)
    {P Q : Finset (Fin (M + 1))} (hPQ : IsRadon x P Q) (hP : P ⊆ A ∪ B) (hQ : Q ⊆ A ∪ B) :
    (P, Q) = (A, B) ∨ (P, Q) = (B, A) := by
  have hcard := hAB.card_eq hgen
  obtain ⟨ν, hν, hν0, hA, hB⟩ := hAB.exists_isAffRel
  obtain ⟨μ, hμ, hμ0, hμP, hμQ⟩ := exists_isAffRel_of_isRadon hPQ
  obtain ⟨t, i₀, hμi₀, hw₀, -⟩ := exists_sub_smul_eq_zero ν μ hμ0
  have hμU : ∀ i, i ∉ A ∪ B → μ i = 0 := fun i hi => eq_zero_of_notMem fun h => hi (by
    rcases Finset.mem_union.1 h with h | h
    · exact hP (hμP h)
    · exact hQ (hμQ h))
  have hνU : ∀ i, i ∉ A ∪ B → ν i = 0 := fun i hi => eq_zero_of_notMem (by rwa [hA, hB])
  have hi₀U : i₀ ∈ A ∪ B := by_contra fun h => hμi₀ (hμU i₀ h)
  have hw : IsAffRel x (ν - t • μ) := hν.sub (hμ.smul t)
  have hw0 : ν - t • μ = 0 := by
    by_contra hw0
    have hgw := hgen _ _ (isRadon_of_isAffRel hw hw0).1 (isRadon_of_isAffRel hw hw0).2
    have hsub : posSupp (ν - t • μ) ∪ negSupp (ν - t • μ) ⊆ (A ∪ B).erase i₀ := fun i hi => by
      refine mem_erase.2 ⟨fun h => ?_, by_contra fun h => ?_⟩
      · subst h
        simp only [Finset.mem_union, mem_posSupp, mem_negSupp, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hw₀] at hi
        simp at hi
      · simp only [Finset.mem_union, mem_posSupp, mem_negSupp, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hνU i h, hμU i h] at hi
        simp at hi
    have := card_add_card_le (disjoint_posSupp_negSupp _) hsub
    rw [card_erase_of_mem hi₀U, hcard] at this
    omega
  have hνt : ∀ i, ν i = t * μ i := fun i => by
    have := congrFun hw0 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  have key : ∀ {A' B' : Finset (Fin (M + 1))}, A' ⊆ P → B' ⊆ Q → A' ∪ B' = A ∪ B →
      P = A' ∧ Q = B' := by
    intro A' B' hA' hB' hU
    refine ⟨Subset.antisymm (fun i hi => ?_) hA', Subset.antisymm (fun i hi => ?_) hB'⟩
    · have := hP hi
      rw [← hU] at this
      rcases Finset.mem_union.1 this with h | h
      · exact h
      · exact absurd (hB' h) (disjoint_left.1 hPQ.1 hi)
    · have := hQ hi
      rw [← hU] at this
      rcases Finset.mem_union.1 this with h | h
      · exact absurd (hA' h) (disjoint_right.1 hPQ.1 hi)
      · exact h
  rcases lt_trichotomy t 0 with ht | ht | ht
  · right
    obtain ⟨h₁, h₂⟩ := key (A' := B) (B' := A)
      (fun i hi => hμP (mem_posSupp.2 (by
        have := mem_negSupp.1 (hB ▸ hi); rw [hνt] at this; nlinarith)))
      (fun i hi => hμQ (mem_negSupp.2 (by
        have := mem_posSupp.1 (hA ▸ hi); rw [hνt] at this; nlinarith))) (union_comm _ _)
    rw [h₁, h₂]
  · exact absurd (funext fun i => by simp [hνt i, ht]) hν0
  · left
    obtain ⟨h₁, h₂⟩ := key (A' := A) (B' := B)
      (fun i hi => hμP (mem_posSupp.2 (by
        have := mem_posSupp.1 (hA ▸ hi); rw [hνt] at this; nlinarith)))
      (fun i hi => hμQ (mem_negSupp.2 (by
        have := mem_negSupp.1 (hB ▸ hi); rw [hνt] at this; nlinarith))) rfl
    rw [h₁, h₂]

theorem upClosed_radonFamily (hAB : IsMinimalRadon x A B) : UpClosed (radonFamily x A B) := by
  rintro σ τ σ' τ' ⟨hR, hne₁, hne₂⟩ hσ hτ hd
  refine ⟨hR.mono hσ hτ hd, fun h => ?_, fun h => ?_⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hne₁ (by rw [(hAB.2 _ _ hσ hτ hR).1, (hAB.2 _ _ hσ hτ hR).2])
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := hAB.2 _ _ hτ hσ hR.symm
    exact hne₂ (by rw [this.1, this.2])

end Minimal

/-! ### Theorem 7.3 -/

/-- **Theorem 7.3.** Let `x₀, …, x_M ∈ ℝᵉ` be generic and `(A, B)` a minimal Radon pair. The
family of all Radon pairs other than `(A, B)` and `(B, A)` is not Fan for `S^{e+1}`. So in
Theorem 1.2 one cannot exclude a single minimal Radon pair. Theorem 7.3 of arXiv:2509.07247. -/
theorem theorem_7_3 (x : Fin (M + 1) → Fin e → ℝ) (hgen : IsGeneric x)
    {A B : Finset (Fin (M + 1))} (hAB : IsMinimalRadon x A B) :
    ¬ IsFan (e + 1) (radonFamily x A B) := by
  have hcard : #(A ∪ B) = e + 1 + 1 := hAB.card_eq hgen
  let ψ := (A ∪ B).equivFinOfCardEq hcard
  let w : Sphere (e + 1) → Fin (M + 1) → ℝ := fun y i =>
    if h : i ∈ A ∪ B then coord (ψ ⟨i, h⟩) y else 0
  have hwc : Continuous w := continuous_pi fun i => by
    by_cases h : i ∈ A ∪ B
    · simp only [w, h, dite_true]; exact (coord _).continuous
    · simp only [w, h, dite_false]; exact continuous_const
  have hwne : ∀ y, w y ≠ 0 := fun y h0 => by
    obtain ⟨k, hk⟩ := exists_coord_ne_zero y
    have := congrFun h0 (ψ.symm k).1
    simp only [w, (ψ.symm k).2, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply,
      Pi.zero_apply] at this
    exact hk this
  have hwodd : ∀ y, w (-y) = -w y := fun y => funext fun i => by
    simp only [w, Pi.neg_apply]
    split_ifs <;> simp
  have hsupp : ∀ y, posSupp (w y) ∪ negSupp (w y) ⊆ A ∪ B := fun y i hi =>
    by_contra fun h => by
      have h' : ¬(i ∈ A ∨ i ∈ B) := by simpa using h
      rw [Finset.mem_union, mem_posSupp, mem_negSupp] at hi
      simp [w, h'] at hi
  refine theorem_7_2_not_fan (upClosed_radonFamily hAB) (fun y => crossNormalize (w y))
    (continuousOn_crossNormalize.comp_continuous hwc hwne)
    (fun y => by simp only [hwodd, crossNormalize_neg]) fun y => ⟨crossNormalize_mem (hwne y), ?_⟩
  rw [posSupp_crossNormalize (hwne y), negSupp_crossNormalize (hwne y)]
  rintro ⟨hR, hne₁, hne₂⟩
  rcases hAB.eq_of_isRadon hgen hR (subset_union_left.trans (hsupp y))
    (subset_union_right.trans (hsupp y)) with h | h
  · exact hne₁ h
  · exact hne₂ h

end FanCovering
