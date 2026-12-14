module

public import FanCovering.Main
public import TopComb.Index.Products.Hopf

@[expose] public section

/-!
# A Fan-type theorem on a product of spheres: Theorems 6.1 and 6.2

Theorem 6.1 of arXiv:2509.07247 (Ramos) is Hopf's theorem `TopComb.hopf` for
`Sᵈ × S^{d−1}`, `d = 2ᵗ`. Theorem 6.2 follows from the covering argument of Theorem 2.5 on
`Sᵐ × S^q` (`exists_pattern_product`, for any `m`, `q` without common binary digits and any
continuous map of the simplex), with the covering map built from `Bᵢ = Aᵢ ∪ g₁g₂Aᵢ` and its
image `g₁Bᵢ = g₂Bᵢ`.
-/

noncomputable section

open Set Metric TopComb TopComb.Examples

namespace FanCovering

section Action

variable {m q : ℕ}

@[simp] theorem g₁_g₁ (v : Sphere m × Sphere q) : g₁ (g₁ v) = v := by simp [g₁]

@[simp] theorem g₂_g₂ (v : Sphere m × Sphere q) : g₂ (g₂ v) = v := by simp [g₂]

@[simp] theorem g₂_g₁ (v : Sphere m × Sphere q) : g₂ (g₁ v) = g₁ (g₂ v) := rfl

theorem isometry_neg_sphere (n : ℕ) : Isometry fun x : Sphere n => -x :=
  Isometry.of_dist_eq fun x y => by simp [Subtype.dist_eq, dist_neg_neg]

theorem isometry_g₁ : Isometry (g₁ (m := m) (q := q)) :=
  (isometry_neg_sphere m).prodMap isometry_id

theorem isometry_g₂ : Isometry (g₂ (m := m) (q := q)) :=
  isometry_id.prodMap (isometry_neg_sphere q)

theorem involutive_g₁ : Function.Involutive (g₁ (m := m) (q := q)) := g₁_g₁

theorem involutive_g₂ : Function.Involutive (g₂ (m := m) (q := q)) := g₂_g₂

theorem continuous_g₁ : Continuous (g₁ (m := m) (q := q)) := isometry_g₁.continuous

theorem continuous_g₂ : Continuous (g₂ (m := m) (q := q)) := isometry_g₂.continuous

end Action

/-- Reindexing a vector along `e + 1 = n`. -/
def castVec {e n : ℕ} (he : e + 1 = n) (u : Fin (e + 1) → ℝ) : Fin n → ℝ :=
  fun j => u (Fin.cast he.symm j)

/-- **The covering theorem on `Sᵐ × S^q`.** If `m` and `q` have no common binary digit and
`e + 1 = m + q`, then for closed `Aᵢ ⊆ Sᵐ × S^q` with `Aᵢ ∩ g₁Aᵢ = ∅`, `Aᵢ ∩ g₂Aᵢ = ∅` whose
`(ℤ/2)²`-orbits cover, and every continuous `h : Δ_M → ℝᵉ`, there are disjoint nonempty faces
`S`, `T` with `h(S) ∩ h(T) ≠ ∅` and a point `v` with `v ∈ g₁Aᵢ ∪ g₂Aᵢ` for `i ∈ S` and
`v ∈ Aᵢ ∪ g₁g₂Aᵢ` for `i ∈ T`. The argument of Theorem 6.2 of arXiv:2509.07247, for any two
spheres with disjoint binary digits. -/
theorem exists_pattern_product {m q e M : ℕ} (hbits : DisjointBits m q) (he : e + 1 = m + q)
    (A : Fin (M + 1) → Set (Sphere m × Sphere q)) (hA : ∀ i, IsClosed (A i))
    (hd₁ : ∀ i, ∀ v ∈ A i, g₁ v ∉ A i) (hd₂ : ∀ i, ∀ v ∈ A i, g₂ v ∉ A i)
    (hcov : ∀ v, ∃ i, v ∈ A i ∨ g₁ v ∈ A i ∨ g₂ v ∈ A i ∨ g₁ (g₂ v) ∈ A i)
    (h : (Fin (M + 1) → ℝ) → Fin e → ℝ) (hh : ContinuousOn h (Simplex M)) :
    ∃ S T : Finset (Fin (M + 1)), S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
      (h '' face S ∩ h '' face T).Nonempty ∧
      ∃ v, (∀ i ∈ S, g₁ v ∈ A i ∨ g₂ v ∈ A i) ∧ ∀ i ∈ T, v ∈ A i ∨ g₁ (g₂ v) ∈ A i := by
  set B : Fin (M + 1) → Set (Sphere m × Sphere q) := fun i => {v | v ∈ A i ∨ g₁ (g₂ v) ∈ A i}
  set B' : Fin (M + 1) → Set (Sphere m × Sphere q) := fun i => {v | g₁ v ∈ B i}
  have hB : ∀ i, IsClosed (B i) := fun i =>
    (hA i).union ((hA i).preimage (continuous_g₁.comp continuous_g₂))
  have hB' : ∀ i, IsClosed (B' i) := fun i => (hB i).preimage continuous_g₁
  have p₁ : ∀ i, g₁ ⁻¹' B i = B' i := fun i => rfl
  have p₁' : ∀ i, g₁ ⁻¹' B' i = B i := fun i => by ext v; simp [B']
  have p₂ : ∀ i, g₂ ⁻¹' B i = B' i := fun i => by ext v; simp [B, B', or_comm]
  have p₂' : ∀ i, g₂ ⁻¹' B' i = B i := fun i => by ext v; simp [B, B', or_comm]
  have hne : ∀ i, (B i).Nonempty ↔ (B' i).Nonempty := fun i =>
    ⟨fun ⟨v, hv⟩ => ⟨g₁ v, by simpa [B'] using hv⟩, fun ⟨v, hv⟩ => ⟨g₁ v, hv⟩⟩
  have hdisj : ∀ i, Disjoint (B i) (B' i) := fun i => Set.disjoint_left.2 fun v hv hv' => by
    simp only [B', B, mem_ofPred_eq, g₂_g₁, g₁_g₁] at hv hv'
    rcases hv with hv | hv <;> rcases hv' with hv' | hv'
    · exact hd₁ i v hv hv'
    · exact hd₂ i v hv hv'
    · exact hd₂ i _ hv' hv
    · exact hd₁ i _ hv' hv
  have hcovB : ∀ v, ∃ i, v ∈ B i ∨ v ∈ B' i := fun v => by
    obtain ⟨i, hi | hi | hi | hi⟩ := hcov v
    · exact ⟨i, Or.inl (Or.inl hi)⟩
    · exact ⟨i, Or.inr (Or.inl hi)⟩
    · exact ⟨i, Or.inr (Or.inr (by simpa using hi))⟩
    · exact ⟨i, Or.inl (Or.inr hi)⟩
  obtain ⟨ε₀, hε₀, hthick⟩ := exists_thickenings_disjoint hB hB' hdisj
  obtain ⟨S, T, ⟨hS, hT, hST, hmeet⟩, v, hv, hv'⟩ := exists_of_forall_thickening hB hB'
    (fun S T => S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ (h '' face S ∩ h '' face T).Nonempty)
    (by
      intro ε hε
      set δ := min ε ε₀
      have hδ : 0 < δ := lt_min hε hε₀
      set φ := coverMap δ B B'
      have hφ0 : ∀ v, φ v ≠ 0 := coverMap_ne_zero hδ hne (hthick δ (min_le_right _ _)) hcovB
      have hodd₁ : ∀ v, φ (g₁ v) = -φ v := coverMap_apply_of_infDist
        (fun v i => by rw [infDist_apply_of_involutive isometry_g₁ involutive_g₁, p₁])
        (fun v i => by rw [infDist_apply_of_involutive isometry_g₁ involutive_g₁, p₁'])
      have hodd₂ : ∀ v, φ (g₂ v) = -φ v := coverMap_apply_of_infDist
        (fun v i => by rw [infDist_apply_of_involutive isometry_g₂ involutive_g₂, p₂])
        (fun v i => by rw [infDist_apply_of_involutive isometry_g₂ involutive_g₂, p₂'])
      let G : Sphere m × Sphere q → EuclideanSpace ℝ (Fin (m + q)) := fun v =>
        (EuclideanSpace.equiv (Fin (m + q)) ℝ).symm (castVec he (snocMap (simplexJoinMap h (φ v))))
      have hG : Continuous G := (EuclideanSpace.equiv (Fin (m + q)) ℝ).symm.continuous.comp
        (continuous_pi fun j => (continuous_apply _).comp (continuous_snocMap.comp
          ((continuous_simplexJoinMap hh).comp (continuous_coverMap _ _ _))))
      have hGneg : ∀ v w, φ w = -φ v → G w = -G v := fun v w hw => by
        simp only [G, hw, simplexJoinMap_neg, snocMap_neg]
        rw [← map_neg]
        rfl
      obtain ⟨z, hz⟩ := hopf hbits G hG (fun x y => hGneg (x, y) (g₁ (x, y)) (hodd₁ _))
        (fun x y => hGneg (x, y) (g₂ (x, y)) (hodd₂ _))
      have hz' : simplexJoinMap h (φ z) = 0 := by
        apply snocMap_eq_zero
        funext k
        have := congrFun ((EuclideanSpace.equiv (Fin (m + q)) ℝ).symm.map_eq_zero_iff.1 hz)
          (Fin.cast he k)
        simpa [castVec] using this
      obtain ⟨h₁, h₂, h₃⟩ := simplexJoinMap_eq_zero (hφ0 z) hz'
      exact ⟨_, _, ⟨h₁, h₂, disjoint_posSupp_negSupp _, h₃⟩, z,
        fun i hi => thickening_mono (min_le_left _ _) _
          (mem_thickening_of_coverMap_pos hne (mem_posSupp.1 hi)),
        fun i hi => thickening_mono (min_le_left _ _) _
          (mem_thickening_of_coverMap_neg hne (mem_negSupp.1 hi))⟩)
  refine ⟨T, S, hT, hS, hST.symm, by rwa [Set.inter_comm], v, fun i hi => ?_, hv⟩
  have := hv' i hi
  simpa [B', B] using this

theorem two_pow_add_two_pow_sub_one (t : ℕ) : 2 ^ t + (2 ^ t - 1) = 2 ^ (t + 1) - 1 := by
  have := Nat.one_le_two_pow (n := t)
  rw [pow_succ]
  omega

theorem disjointBits_two_pow (t : ℕ) : DisjointBits (2 ^ t) (2 ^ t - 1) :=
  disjointBits_of_sum_two_pow_sub_one (two_pow_add_two_pow_sub_one t)

theorem two_mul_two_pow_sub_two_add_one (t : ℕ) : 2 * 2 ^ t - 2 + 1 = 2 ^ t + (2 ^ t - 1) := by
  have := Nat.one_le_two_pow (n := t)
  omega

/-- **Theorem 6.1** (Ramos), zero form: for `d = 2ᵗ`, every continuous map
`Sᵈ × S^{d−1} → ℝ^{2d−1}` that is odd in each variable has a zero. Theorem 6.1 of
arXiv:2509.07247, in the equivalent form stated after it. -/
theorem theorem_6_1_zero (t : ℕ)
    (F : Sphere (2 ^ t) × Sphere (2 ^ t - 1) → EuclideanSpace ℝ (Fin (2 ^ t + (2 ^ t - 1))))
    (hF : Continuous F) (h₁ : ∀ x y, F (-x, y) = -F (x, y)) (h₂ : ∀ x y, F (x, -y) = -F (x, y)) :
    ∃ z, F z = 0 :=
  hopf (disjointBits_two_pow t) F hF h₁ h₂

/-- **Theorem 6.1** (Ramos): for `d = 2ᵗ` there is no `(ℤ/2)²`-equivariant map
`Sᵈ × S^{d−1} → S^{2d−2}`, where `g₁` and `g₂` act antipodally on the target.
Theorem 6.1 of arXiv:2509.07247. -/
theorem theorem_6_1 (t : ℕ) :
    ¬ ∃ F : Sphere (2 ^ t) × Sphere (2 ^ t - 1) → Sphere (2 * 2 ^ t - 2), Continuous F ∧
      (∀ x y, F (-x, y) = -F (x, y)) ∧ ∀ x y, F (x, -y) = -F (x, y) := by
  rintro ⟨F, hF, h₁, h₂⟩
  have he := two_mul_two_pow_sub_two_add_one t
  let G : Sphere (2 ^ t) × Sphere (2 ^ t - 1) → EuclideanSpace ℝ (Fin (2 ^ t + (2 ^ t - 1))) :=
    fun z => (EuclideanSpace.equiv _ ℝ).symm (castVec he (EuclideanSpace.equiv _ ℝ (F z : _)))
  have hG : Continuous G := (EuclideanSpace.equiv _ ℝ).symm.continuous.comp
    (continuous_pi fun j => (continuous_apply _).comp
      ((EuclideanSpace.equiv _ ℝ).continuous.comp (continuous_subtype_val.comp hF)))
  have hGneg : ∀ z w, (F w : EuclideanSpace ℝ (Fin (2 * 2 ^ t - 2 + 1))) =
      -(F z : EuclideanSpace ℝ (Fin (2 * 2 ^ t - 2 + 1))) → G w = -G z := fun z w hw => by
    simp only [G, hw, map_neg]
    rw [← map_neg]
    rfl
  obtain ⟨z, hz⟩ := theorem_6_1_zero t G hG
    (fun x y => hGneg (x, y) (-x, y) (by rw [h₁]; simp))
    (fun x y => hGneg (x, y) (x, -y) (by rw [h₂]; simp))
  have h0 : (F z : EuclideanSpace ℝ (Fin (2 * 2 ^ t - 2 + 1))) = 0 := by
    apply (EuclideanSpace.equiv _ ℝ).injective
    funext k
    have := congrFun ((EuclideanSpace.equiv _ ℝ).symm.map_eq_zero_iff.1 hz) (Fin.cast he k)
    simpa [castVec] using this
  have := (F z).2
  rw [h0, mem_sphere_iff_norm, sub_zero, norm_zero] at this
  exact zero_ne_one this

/-- **Theorem 6.2.** Let `d = 2ᵗ`, `x₀, …, x_M ∈ ℝ^{2d−2}`, and let `A₀, …, A_M ⊆ Sᵈ × S^{d−1}` be
closed with `Aᵢ ∩ g₁Aᵢ = ∅`, `Aᵢ ∩ g₂Aᵢ = ∅`, whose orbits `G · Aᵢ` cover. Then there are
disjoint `S`, `T` with `conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅`, and choices
`α(i) ∈ {g₁, g₂}` (`true`, `false`) for `i ∈ S` and `β(i) ∈ {g₁g₂, 1}` (`true`, `false`) for
`i ∈ T`, such that `⋂_{i ∈ S} α(i)Aᵢ ∩ ⋂_{i ∈ T} β(i)Aᵢ ≠ ∅`. Theorem 6.2 of arXiv:2509.07247. -/
theorem theorem_6_2 (t M : ℕ) (C : ProductCover (2 ^ t) M)
    (x : Fin (M + 1) → Fin (2 * 2 ^ t - 2) → ℝ) :
    ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      ∃ (α β : Fin (M + 1) → Bool) (v : Sphere (2 ^ t) × Sphere (2 ^ t - 1)),
        (∀ i ∈ S, act₁₂ (α i) v ∈ C.A i) ∧ ∀ i ∈ T, act₀₃ (β i) v ∈ C.A i := by
  classical
  obtain ⟨S, T, -, -, hST, hmeet, v, hS, hT⟩ := exists_pattern_product (disjointBits_two_pow t)
    (two_mul_two_pow_sub_two_add_one t) C.A C.closed C.disj₁ C.disj₂ C.cover (affMap x)
    (continuous_affMap x).continuousOn
  rw [affMap_image_face, affMap_image_face] at hmeet
  refine ⟨S, T, hST, hmeet, fun i => decide (g₁ v ∈ C.A i), fun i => decide (g₁ (g₂ v) ∈ C.A i),
    v, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h : g₁ v ∈ C.A i
    · simp [act₁₂, h]
    · simpa [act₁₂, h] using (hS i hi).resolve_left h
  · by_cases h : g₁ (g₂ v) ∈ C.A i
    · simp [act₀₃, h]
    · simpa [act₀₃, h] using (hT i hi).resolve_right h

end FanCovering
