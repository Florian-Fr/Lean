module

public import TopComb.MW.Global.Ball.Face

@[expose] public section

/-!
# The radial annulus (Ball package)

Annulus♭: `∂σ^×` is a strong deformation retract of `σ^× − Int N^×`. No PL annulus theorem is used.
In each face the disk is carried onto a star body about an interior point `pᵢ` by a homeomorphism
fixing the boundary of the face (`Compare.lean`). There the retraction is radial: with
`M(x) = maxᵢ faceGaugeᵢ (xᵢ − pᵢ)` (the gauge of the product of the faces about `p`),

`H(t, x) = p + (1 − t + t / M(x)) • (x − p)`

pushes `x` along the ray from `p` to the boundary of the product (`M = 1`), staying outside the
product of the open star bodies, because the gauges are homogeneous.

* `TopComb.MW.IsSDR A B H`: `H` is a strong deformation retraction of `A` onto `B`.
* `TopComb.MW.isSDR_radial`: the radial retraction for star bodies.
* `TopComb.MW.IsSDR.transport`: transport along a homeomorphism.
-/

noncomputable section

open Set Finset TopComb

namespace TopComb.MW

/-- `H : ℝ → X → X` is a strong deformation retraction of `A` onto `B`: continuous on
`[0, 1] × A`, the identity at time `0`, fixing `B` at all times, keeping `A` in `A`, and carrying
`A` into `B` at time `1`. -/
def IsSDR {X : Type*} [TopologicalSpace X] (A B : Set X) (H : ℝ → X → X) : Prop :=
  ContinuousOn (fun q : ℝ × X => H q.1 q.2) (Set.Icc 0 1 ×ˢ A) ∧ (∀ x ∈ A, H 0 x = x) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ B, H t x = x) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, MapsTo (H t) A A) ∧
    MapsTo (H 1) A B

/-- **Transport of strong deformation retractions** along a homeomorphism of pairs. -/
theorem IsSDR.transport {X : Type*} [TopologicalSpace X] {A B A' B' : Set X} {H : ℝ → X → X}
    (hH : IsSDR A B H) {Φ Ψ : X → X} (hΦc : ContinuousOn Φ A') (hΨc : ContinuousOn Ψ A)
    (hΦA : MapsTo Φ A' A) (hΦB : MapsTo Φ B' B) (hΨA : MapsTo Ψ A A') (hΨB : MapsTo Ψ B B')
    (hΨΦ : LeftInvOn Ψ Φ A') (hBA : B' ⊆ A') : IsSDR A' B' fun t x => Ψ (H t (Φ x)) := by
  obtain ⟨hc, h0, hB, hA, h1⟩ := hH
  refine ⟨?_, fun x hx => ?_, fun t ht x hx => ?_, fun t ht x hx => hΨA (hA t ht (hΦA hx)),
    fun x hx => hΨB (h1 (hΦA hx))⟩
  · have hmap : MapsTo (fun q : ℝ × X => (q.1, Φ q.2)) (Set.Icc 0 1 ×ˢ A') (Set.Icc 0 1 ×ˢ A) :=
      fun q hq => ⟨hq.1, hΦA hq.2⟩
    have h2 : ContinuousOn (fun q : ℝ × X => (q.1, Φ q.2)) (Set.Icc 0 1 ×ˢ A') :=
      continuousOn_fst.prodMk (hΦc.comp continuousOn_snd fun q hq => hq.2)
    exact hΨc.comp (hc.comp h2 hmap) fun q hq => hA q.1 hq.1 (hΦA hq.2)
  · simp only [h0 _ (hΦA hx), hΨΦ hx]
  · have hΦx : Φ x ∈ B := hΦB hx
    simp only [hB t ht _ hΦx]
    exact hΨΦ (hBA hx)

variable {N r : ℕ}

/-- The product of faces `σ₁ × ⋯ × σ_r`. -/
def prodFace (σ : Fin r → Finset (Fin (N + 1))) : Set (Fin r → Fin (N + 1) → ℝ) :=
  {x | ∀ i, x i ∈ face (σ i)}

/-- The boundary of the product of faces: some coordinate is off its open face. -/
def prodFaceBd (σ : Fin r → Finset (Fin (N + 1))) : Set (Fin r → Fin (N + 1) → ℝ) :=
  {x | x ∈ prodFace σ ∧ ∃ i, x i ∉ openFace (σ i)}

/-- **The radial annulus.** For star bodies `{γᵢ (· − pᵢ) ≤ 1}` about points `pᵢ` of the open
faces (`γᵢ` homogeneous), the boundary of the product of faces is a strong deformation
retract of the product minus the product of the open star bodies. -/
theorem isSDR_radial [NeZero r] {σ : Fin r → Finset (Fin (N + 1))} (hσ : ∀ i, (σ i).Nonempty)
    {p : Fin r → Fin (N + 1) → ℝ} (hp : ∀ i, p i ∈ openFace (σ i))
    {γ : Fin r → (Fin (N + 1) → ℝ) → ℝ} (hhom : ∀ i (t : ℝ) x, 0 ≤ t → γ i (t • x) = t * γ i x) :
    ∃ H, IsSDR {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γ i (x i - p i)} (prodFaceBd σ) H := by
  classical
  have hune : (Finset.univ : Finset (Fin r)).Nonempty := Finset.univ_nonempty
  set g : Fin r → (Fin (N + 1) → ℝ) → ℝ := fun i v => faceGauge (σ i) (hσ i) (p i) v
  set M : (Fin r → Fin (N + 1) → ℝ) → ℝ := fun x =>
    (Finset.univ : Finset (Fin r)).sup' hune fun i => g i (x i - p i)
  set A := {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γ i (x i - p i)}
  have hpA : ∀ i, InAff (σ i) (p i) := fun i => inAff_of_mem_face (openFace_subset_face _ (hp i))
  have hγ0 : ∀ i, γ i 0 = 0 := fun i => by simpa using hhom i 0 0 le_rfl
  -- basic bounds on `M`
  have hMle : ∀ x ∈ prodFace σ, M x ≤ 1 := fun x hx =>
    Finset.sup'_le hune _ fun i _ =>
      (mem_face_iff_faceGauge (hσ i) (hp i) (inAff_of_mem_face (hx i))).1 (hx i)
  have hMpos : ∀ x ∈ A, 0 < M x := by
    rintro x ⟨hx, i, hi⟩
    have hne : x i - p i ≠ 0 := fun h => by
      rw [h, hγ0] at hi
      linarith
    have hxA := inAff_of_mem_face (hx i)
    have hpos := faceGauge_pos (hσ i) (hp i) (v := x i - p i)
      (fun u hu => by simp [hxA.1 u hu, (hpA i).1 u hu])
      (by simp [Finset.sum_sub_distrib, hxA.2, (hpA i).2]) hne
    exact hpos.trans_le (Finset.le_sup' (fun i => g i (x i - p i)) (Finset.mem_univ i))
  have hcontM : Continuous M := by
    refine Continuous.finset_sup'_apply hune fun i _ => ?_
    exact (continuous_faceGauge (hσ i) (p i)).comp ((continuous_apply i).sub continuous_const)
  set lam : ℝ → (Fin r → Fin (N + 1) → ℝ) → ℝ := fun t x => 1 - t + t / M x
  set H : ℝ → (Fin r → Fin (N + 1) → ℝ) → (Fin r → Fin (N + 1) → ℝ) := fun t x i =>
    p i + lam t x • (x i - p i)
  have hlam1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A, 1 ≤ lam t x := fun t ht x hx => by
    have h1 := hMpos x hx
    have h2 := hMle x hx.1
    have : t ≤ t / M x := by
      rw [le_div_iff₀ h1]
      nlinarith [ht.1]
    simp only [lam]
    linarith
  have hlamM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A, lam t x * M x ≤ 1 := fun t ht x hx => by
    have h1 := hMpos x hx
    have h2 := hMle x hx.1
    have : lam t x * M x = (1 - t) * M x + t := by
      simp only [lam]
      field_simp
    rw [this]
    nlinarith [ht.1, ht.2]
  -- the gauge of `H t x - p` in each coordinate
  have hgH : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A, ∀ i,
      g i (H t x i - p i) = lam t x * g i (x i - p i) := fun t ht x hx i => by
    simp only [H, add_sub_cancel_left]
    exact faceGauge_smul (hσ i) (by linarith [hlam1 t ht x hx]) _
  refine ⟨H, ?_, fun x hx => ?_, fun t ht x hx => ?_, fun t ht x hx => ?_, fun x hx => ?_⟩
  · -- continuity
    have hM0 : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ A, M q.2 ≠ 0 := fun q hq => (hMpos q.2 hq.2).ne'
    have hlamc : ContinuousOn (fun q : ℝ × (Fin r → Fin (N + 1) → ℝ) => lam q.1 q.2)
        (Set.Icc 0 1 ×ˢ A) := by
      simp only [lam]
      exact ((continuous_const.sub continuous_fst).continuousOn).add
        (continuous_fst.continuousOn.div (hcontM.comp continuous_snd).continuousOn hM0)
    refine continuousOn_pi.2 fun i => ?_
    exact continuous_const.continuousOn.add (hlamc.smul
      (((continuous_apply i).comp continuous_snd).sub continuous_const).continuousOn)
  · -- time 0
    funext i
    simp [H, lam]
  · -- the boundary is fixed
    obtain ⟨hxf, j, hj⟩ := hx
    have hM1 : M x = 1 := by
      refine le_antisymm (hMle x hxf) ?_
      have := (mem_openFace_iff_faceGauge (hσ j) (hp j) (inAff_of_mem_face (hxf j))).not.1 hj
      push Not at this
      exact this.trans (Finset.le_sup' (fun i => g i (x i - p i)) (Finset.mem_univ j))
    funext i
    simp [H, lam, hM1]
  · -- `A` is kept
    obtain ⟨hxf, j, hj⟩ := hx
    refine ⟨fun i => ?_, j, ?_⟩
    · have hiA : InAff (σ i) (H t x i) := (hpA i).add_smul_sub (inAff_of_mem_face (hxf i)) _
      refine (mem_face_iff_faceGauge (hσ i) (hp i) hiA).2 ?_
      show g i (H t x i - p i) ≤ 1
      rw [hgH t ht x ⟨hxf, j, hj⟩ i]
      calc lam t x * g i (x i - p i) ≤ lam t x * M x :=
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => g i (x i - p i))
              (Finset.mem_univ i)) (by linarith [hlam1 t ht x ⟨hxf, j, hj⟩])
        _ ≤ 1 := hlamM t ht x ⟨hxf, j, hj⟩
    · simp only [H, add_sub_cancel_left]
      rw [hhom j _ _ (by linarith [hlam1 t ht x ⟨hxf, j, hj⟩])]
      have := hlam1 t ht x ⟨hxf, j, hj⟩
      nlinarith
  · -- time 1 lands on the boundary
    have hx' := hx
    obtain ⟨hxf, j, hj⟩ := hx
    have ht1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hkeep : ∀ i, H 1 x i ∈ face (σ i) := fun i => by
      have hiA : InAff (σ i) (H 1 x i) := (hpA i).add_smul_sub (inAff_of_mem_face (hxf i)) _
      refine (mem_face_iff_faceGauge (hσ i) (hp i) hiA).2 ?_
      show g i (H 1 x i - p i) ≤ 1
      rw [hgH 1 ht1 x hx' i]
      calc lam 1 x * g i (x i - p i) ≤ lam 1 x * M x :=
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => g i (x i - p i))
              (Finset.mem_univ i)) (by linarith [hlam1 1 ht1 x hx'])
        _ ≤ 1 := hlamM 1 ht1 x hx'
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hune fun i => g i (x i - p i)
    refine ⟨hkeep, k, fun hko => ?_⟩
    have hlt := (mem_openFace_iff_faceGauge (hσ k) (hp k)
      ((hpA k).add_smul_sub (inAff_of_mem_face (hxf k)) _)).1 hko
    change g k (H 1 x k - p k) < 1 at hlt
    rw [hgH 1 ht1 x hx' k, ← hk] at hlt
    have hM := hMpos x hx'
    simp only [lam, sub_self, zero_add, one_div] at hlt
    rw [inv_mul_cancel₀ hM.ne'] at hlt
    exact lt_irrefl _ hlt

end TopComb.MW
