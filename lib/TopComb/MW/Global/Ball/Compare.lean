module

public import TopComb.RegNbhd.Compare

@[expose] public section

/-!
# Comparison of small sublevel sets, fixing the boundary (Ball package, B4)

`RegNbhd.eventually_exists_sublevel_equiv` (2612.02152) compares the small sublevel sets of two
PL functions `ψ₁, ψ₂ ≥ 0` on a compact convex polyhedron `P` with the same zero set by a PL
self-bijection `Φ` of `P`, the derived map between their level points. This file proves the same
statement with one more clause (`eventually_exists_sublevel_equiv_fix`): `Φ` is the identity on
every face `{ℓ = 0}` of `P` (`ℓ` affine, `ℓ ≥ 0` on `P`) on which `ψ₁` does not vanish.

Route: if `ℓ x = 0`, every face `s` carrying the derived representation of `x` has `ℓ = 0` at its
level point, hence at all its vertices (the level point has positive barycentric weights). So
`ψ₁, ψ₂ ≠ 0` at all vertices of `s`: `s` is not mixed, and both level points of `s` are its
centroid. The derived map moves nothing.
-/

noncomputable section

open Set Finset Geometry Filter Topology TopComb TopComb.RegNbhd

namespace TopComb.MW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- On a non-mixed face the level point does not depend on the function. -/
theorem levelPt_eq_of_not_mixed {ψ₁ ψ₂ : E → ℝ} {ε : ℝ} {s : Finset E}
    (h₁ : ¬ IsMixed ψ₁ s) (h₂ : ¬ IsMixed ψ₂ s) : levelPt ψ₁ ε s = levelPt ψ₂ ε s := by
  classical
  simp only [levelPt, levelWeights, h₁, h₂, ite_false]

/-- **Comparison of small sublevel sets, fixing the boundary.** -/
theorem eventually_exists_sublevel_equiv_fix [DecidableEq E] {P : Set E} (hPc : IsCompact P)
    (hP : TauCeti.IsConvexPolyhedron P) {ψ₁ ψ₂ : E → ℝ}
    (h₁ : TauCeti.IsPiecewiseAffineOn ψ₁ P) (h₂ : TauCeti.IsPiecewiseAffineOn ψ₂ P)
    (hn₁ : ∀ x ∈ P, 0 ≤ ψ₁ x) (hn₂ : ∀ x ∈ P, 0 ≤ ψ₂ x) (hZ : ∀ x ∈ P, ψ₁ x = 0 ↔ ψ₂ x = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ Ψ : E → E, TauCeti.IsPiecewiseAffineOn Φ P ∧
      TauCeti.IsPiecewiseAffineOn Ψ P ∧ MapsTo Φ P P ∧ MapsTo Ψ P P ∧ LeftInvOn Ψ Φ P ∧
      LeftInvOn Φ Ψ P ∧ (∀ x ∈ P, (ψ₁ x ≤ ε ↔ ψ₂ (Φ x) ≤ ε) ∧ (ψ₁ x < ε ↔ ψ₂ (Φ x) < ε)) ∧
      ∀ ℓ : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, 0 ≤ ℓ x) → (∀ x ∈ P, ℓ x = 0 → ψ₁ x ≠ 0) →
        ∀ x ∈ P, ℓ x = 0 → Φ x = x ∧ Ψ x = x := by
  set ψ : Bool → E → ℝ := fun i => if i then ψ₁ else ψ₂
  obtain ⟨K, hKf, hKP, hKA⟩ := exists_triangulation hPc hP ψ fun i => by
    cases i
    exacts [h₂, h₁]
  set Fs := hKf.toFinset
  have hFs : ∀ s ∈ Fs, s ∈ K.faces := fun s hs => hKf.mem_toFinset.1 hs
  have hFs' : ∀ s ∈ K.faces, s ∈ Fs := fun s hs => hKf.mem_toFinset.2 hs
  have hvP : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ P := fun s hs v hv =>
    hKP ▸ K.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
  set T : Finset E := Fs.biUnion id
  have hT : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ T := fun s hs v hv =>
    Finset.mem_biUnion.2 ⟨s, hFs' s hs, hv⟩
  have hTP : ∀ v ∈ T, v ∈ P := fun v hv => by
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
    exact hvP s (hFs s hs) v hvs
  filter_upwards [self_mem_nhdsWithin, eventually_lt_of_finite T ψ fun i v hv => by
    cases i
    exacts [hn₂ v (hTP v hv), hn₁ v (hTP v hv)]] with ε (hε : 0 < ε) hthr
  have hA₁ : ∀ s ∈ K.faces, ∃ A : E →ᴬ[ℝ] ℝ, EqOn ψ₁ A (convexHull ℝ (s : Set E)) :=
    fun s hs => hKA s hs true
  have hA₂ : ∀ s ∈ K.faces, ∃ A : E →ᴬ[ℝ] ℝ, EqOn ψ₂ A (convexHull ℝ (s : Set E)) :=
    fun s hs => hKA s hs false
  have ht₁ : ∀ s ∈ K.faces, ∀ v ∈ s, ψ₁ v ≠ 0 → ε < ψ₁ v := fun s hs v hv =>
    hthr true v (hT s hs v hv)
  have ht₂ : ∀ s ∈ K.faces, ∀ v ∈ s, ψ₂ v ≠ 0 → ε < ψ₂ v := fun s hs v hv =>
    hthr false v (hT s hs v hv)
  have hb₁ := levelPt_mem_intrinsicInterior hA₁ hε ht₁
  have hb₂ := levelPt_mem_intrinsicInterior hA₂ hε ht₂
  -- the fixing clause, for either direction of the derived map
  have hfix : ∀ (b b' : Finset E → E), (∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ
      (convexHull ℝ (s : Set E))) →
      (∀ s ∈ K.faces, ∀ ℓ : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, 0 ≤ ℓ x) → (∀ x ∈ P, ℓ x = 0 → ψ₁ x ≠ 0) →
        ℓ (b s) = 0 → b' s = b s) →
      ∀ ℓ : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, 0 ≤ ℓ x) → (∀ x ∈ P, ℓ x = 0 → ψ₁ x ≠ 0) →
        ∀ x ∈ P, ℓ x = 0 → derivedMap Fs b b' x = x := by
    intro b b' hb hbb' ℓ hℓ0 hℓψ x hx hℓx
    have hx' : x ∈ K.space := hKP ▸ hx
    have hr := isRep_repOf hFs' hb hx'
    set w := repOf Fs b x
    -- `ℓ` vanishes at the level points carrying `x`
    have hbP : ∀ s ∈ Fs, b s ∈ P := fun s hs => hKP ▸
      K.convexHull_subset_space (hFs s hs) (intrinsicInterior_subset (hb s (hFs s hs)))
    have hsum : ∑ s ∈ Fs, w s * ℓ (b s) = 0 := by
      have h1 : ℓ (∑ s ∈ Fs, w s • b s) = ∑ s ∈ Fs, w s * ℓ (b s) := by
        have := Finset.map_affineCombination (s := Fs) (p := b) (w := w) hr.sum_one ℓ
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hr.sum_one,
          Finset.affineCombination_eq_linear_combination _ _ _ hr.sum_one] at this
        simpa [smul_eq_mul] using this
      rw [← h1, hr.sum_eq, hℓx]
    have hzero : ∀ s ∈ Fs, w s ≠ 0 → ℓ (b s) = 0 := by
      intro s hs hws
      have hnn : ∀ t ∈ Fs, 0 ≤ w t * ℓ (b t) := fun t ht =>
        mul_nonneg (hr.nonneg t) (hℓ0 _ (hbP t ht))
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum s hs
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hws
      · exact h
    unfold derivedMap
    conv_rhs => rw [← hr.sum_eq]
    refine Finset.sum_congr rfl fun s hs => ?_
    by_cases hws : w s = 0
    · have h0 : repOf Fs b x s = 0 := hws
      simp [w, h0]
    · rw [hbb' s (hFs s hs) ℓ hℓ0 hℓψ (hzero s hs hws)]
  -- at a level point where `ℓ` vanishes, the face is not mixed
  have hnomix : ∀ s ∈ K.faces, ∀ ℓ : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, 0 ≤ ℓ x) →
      (∀ x ∈ P, ℓ x = 0 → ψ₁ x ≠ 0) → ∀ ψ' : E → ℝ, (∀ s ∈ K.faces, ∀ v ∈ s, ψ' v ≠ 0 →
        ε < ψ' v) → ℓ (levelPt ψ' ε s) = 0 → ¬ IsMixed ψ₁ s ∧ ¬ IsMixed ψ₂ s := by
    intro s hs ℓ hℓ0 hℓψ ψ' htψ' hℓb
    obtain ⟨hpos, h1, -⟩ := levelWeights_spec (K.nonempty_of_mem_faces hs) hε (htψ' s hs)
    have hval : ℓ (levelPt ψ' ε s) = ∑ v : s, levelWeights ψ' ε s v * ℓ v := by
      unfold levelPt
      rw [Finset.map_affineCombination _ _ _ h1 ℓ,
        Finset.affineCombination_eq_linear_combination _ _ _ h1]
      simp [smul_eq_mul]
    have hv0 : ∀ v : s, ℓ v = 0 := by
      have hnn : ∀ v ∈ (Finset.univ : Finset s), 0 ≤ levelWeights ψ' ε s v * ℓ v := fun v _ =>
        mul_nonneg (hpos v).le (hℓ0 _ (hvP s hs v v.2))
      intro v
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (hval ▸ hℓb) v (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (hpos v).ne'
      · exact h
    have hne : ∀ v ∈ s, ψ₁ v ≠ 0 := fun v hv => hℓψ v (hvP s hs v hv) (hv0 ⟨v, hv⟩)
    refine ⟨fun ⟨⟨v, hv, hv0'⟩, _⟩ => hne v hv hv0', fun ⟨⟨v, hv, hv0'⟩, _⟩ => ?_⟩
    exact hne v hv ((hZ v (hvP s hs v hv)).2 hv0')
  refine ⟨derivedMap Fs (levelPt ψ₁ ε) (levelPt ψ₂ ε),
    derivedMap Fs (levelPt ψ₂ ε) (levelPt ψ₁ ε), hKP ▸ isPiecewiseAffineOn_derivedMap hFs hFs' hb₁,
    hKP ▸ isPiecewiseAffineOn_derivedMap hFs hFs' hb₂,
    fun x hx => hKP ▸ derivedMap_mem_space hFs hFs' hb₁ hb₂ (hKP ▸ hx),
    fun x hx => hKP ▸ derivedMap_mem_space hFs hFs' hb₂ hb₁ (hKP ▸ hx),
    fun x hx => derivedMap_derivedMap hFs hFs' hb₁ hb₂ (hKP ▸ hx),
    fun x hx => derivedMap_derivedMap hFs hFs' hb₂ hb₁ (hKP ▸ hx), fun x hx => ?_,
    fun ℓ hℓ0 hℓψ x hx hℓx => ⟨?_, ?_⟩⟩
  · -- the sublevel clauses: the proof of `RegNbhd.eventually_exists_sublevel_equiv`
    have hx' : x ∈ K.space := hKP ▸ hx
    have hr₁ := isRep_repOf hFs' hb₁ hx'
    have hr₂ := isRep_derivedMap (b' := levelPt ψ₂ ε) hFs' hb₁ hx'
    have hsame : ∀ t, repOf Fs (levelPt ψ₁ ε) x t ≠ 0 → ∀ v ∈ t, (ψ₁ v = 0 ↔ ψ₂ v = 0) :=
      fun t ht v hv => hZ v (hvP t (hFs t (hr₁.supp t ht)) v hv)
    rw [le_iff_of_isRep hFs hA₁ hε ht₁ hr₁, le_iff_of_isRep hFs hA₂ hε ht₂ hr₂,
      lt_iff_of_isRep hFs hA₁ hε ht₁ hr₁, lt_iff_of_isRep hFs hA₂ hε ht₂ hr₂]
    constructor
    · constructor
      · intro h t ht
        obtain ⟨v, hv, hv0⟩ := h t ht
        exact ⟨v, hv, (hsame t ht v hv).1 hv0⟩
      · intro h t ht
        obtain ⟨v, hv, hv0⟩ := h t ht
        exact ⟨v, hv, (hsame t ht v hv).2 hv0⟩
    · constructor
      · rintro ⟨h, t, ht, hz⟩
        exact ⟨fun t' ht' => by
          obtain ⟨v, hv, hv0⟩ := h t' ht'
          exact ⟨v, hv, (hsame t' ht' v hv).1 hv0⟩, t, ht,
          fun v hv => (hsame t ht v hv).1 (hz v hv)⟩
      · rintro ⟨h, t, ht, hz⟩
        exact ⟨fun t' ht' => by
          obtain ⟨v, hv, hv0⟩ := h t' ht'
          exact ⟨v, hv, (hsame t' ht' v hv).2 hv0⟩, t, ht,
          fun v hv => (hsame t ht v hv).2 (hz v hv)⟩
  · refine hfix _ _ hb₁ (fun s hs ℓ' hℓ0' hℓψ' hℓb => ?_) ℓ hℓ0 hℓψ x hx hℓx
    obtain ⟨h1, h2⟩ := hnomix s hs ℓ' hℓ0' hℓψ' ψ₁ ht₁ hℓb
    exact (levelPt_eq_of_not_mixed h1 h2).symm
  · refine hfix _ _ hb₂ (fun s hs ℓ' hℓ0' hℓψ' hℓb => ?_) ℓ hℓ0 hℓψ x hx hℓx
    obtain ⟨h1, h2⟩ := hnomix s hs ℓ' hℓ0' hℓψ' ψ₂ ht₂ hℓb
    exact levelPt_eq_of_not_mixed h1 h2

end TopComb.MW
