module

public import AdmissiblePrescribable.RegNbhd.DerivedMap

@[expose] public section

/-!
# Sublevel sets are derived neighbourhoods (C3(b))

Let `ψ ≥ 0` be affine on the simplices of a finite complex `K`, and `0 < ε` below every positive
value of `ψ` at a vertex. In each simplex `s` choose the *level point* `levelPt ψ ε s`: on the
level `ψ = ε` if `s` has vertices of both kinds (`IsMixed`), the centroid otherwise. Along a chain
the values of `ψ` at the level points are `0, …, 0, ε, …, ε` or `> ε, …, > ε, ε, …, ε`, so whether
`ψ x ≤ ε` (resp. `< ε`) depends only on which faces carry the derived representation of `x` and
on the vertices where `ψ` vanishes (`le_iff_of_isRep`, `lt_iff_of_isRep`). Hence for two such
functions with the same zero vertices the derived map between their level points carries one
sublevel set onto the other (`exists_sublevel_equiv`).
-/

noncomputable section

open Set Finset Geometry

namespace AdmissiblePrescribable.RegNbhd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Level

variable (ψ : E → ℝ) (ε : ℝ)

/-- A face with vertices where `ψ` vanishes and vertices where it does not. -/
def IsMixed (s : Finset E) : Prop :=
  (∃ v ∈ s, ψ v = 0) ∧ ∃ v ∈ s, ψ v ≠ 0

/-- The sum of the nonzero vertex values of `ψ` on `s`. -/
def posSum (s : Finset E) : ℝ := ∑ u : s, if ψ u = 0 then 0 else ψ u

open Classical in
/-- The barycentric weights of the level point of `s`. -/
def levelWeights (s : Finset E) : s → ℝ :=
  if IsMixed ψ s then fun v => if ψ v = 0 then
      (1 - (#(Finset.univ.filter fun u : s => ¬ψ u = 0) : ℝ) * (ε / posSum ψ s)) /
        #(Finset.univ.filter fun u : s => ψ u = 0)
    else ε / posSum ψ s
  else fun _ => 1 / (#s : ℝ)

/-- The level point of `s`. -/
def levelPt (s : Finset E) : E :=
  Finset.univ.affineCombination ℝ ((↑) : s → E) (levelWeights ψ ε s)

variable {ψ ε}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The weights of the level point are positive with sum one, and give the right value. -/
theorem levelWeights_spec {s : Finset E} (hsne : s.Nonempty) (hε : 0 < ε)
    (hthr : ∀ v ∈ s, ψ v ≠ 0 → ε < ψ v) :
    (∀ v, 0 < levelWeights ψ ε s v) ∧ ∑ v, levelWeights ψ ε s v = 1 ∧
      (IsMixed ψ s → ∑ v : s, levelWeights ψ ε s v * ψ v = ε) ∧
      ((∀ v ∈ s, ψ v = 0) → ∑ v : s, levelWeights ψ ε s v * ψ v = 0) ∧
      ((∀ v ∈ s, ψ v ≠ 0) → ε < ∑ v : s, levelWeights ψ ε s v * ψ v) := by
  classical
  have hcard : (0 : ℝ) < #s := by exact_mod_cast hsne.card_pos
  have hunivcard : #(Finset.univ : Finset s) = #s := by simp
  by_cases hmix : IsMixed ψ s
  · obtain ⟨⟨v0, hv0, hv00⟩, ⟨v1, hv1, hv10⟩⟩ := hmix
    set np := #(Finset.univ.filter fun u : s => ¬ψ u = 0)
    set n0 := #(Finset.univ.filter fun u : s => ψ u = 0)
    have hS : posSum ψ s = ∑ u ∈ Finset.univ.filter (fun u : s => ¬ψ u = 0), ψ u := by
      rw [posSum, Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hnp : 0 < np := Finset.card_pos.2 ⟨⟨v1, hv1⟩, by simp [hv10]⟩
    have hn0' : 0 < n0 := Finset.card_pos.2 ⟨⟨v0, hv0⟩, by simp [hv00]⟩
    have hn0 : (0 : ℝ) < n0 := by exact_mod_cast hn0'
    have hSgt : (np : ℝ) * ε < posSum ψ s := by
      rw [hS]
      have := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 hnp)
        (f := fun _ => ε) (g := fun u : s => ψ u) fun u hu =>
          hthr u u.2 (Finset.mem_filter.1 hu).2
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have hSpos : 0 < posSum ψ s := lt_trans (by positivity) hSgt
    have hlam : 0 < ε / posSum ψ s := div_pos hε hSpos
    have hmu : 0 < 1 - (np : ℝ) * (ε / posSum ψ s) := by
      rw [← mul_div_assoc, sub_pos, div_lt_one hSpos]
      exact hSgt
    have hw : levelWeights ψ ε s = fun v : s => if ψ v = 0 then
        (1 - (np : ℝ) * (ε / posSum ψ s)) / n0 else ε / posSum ψ s := by
      unfold levelWeights
      rw [ite_eq_left ⟨⟨v0, hv0, hv00⟩, ⟨v1, hv1, hv10⟩⟩]
    rw [hw]
    refine ⟨fun v => ?_, ?_, fun _ => ?_, fun h => absurd (h v1 hv1) hv10,
      fun h => absurd hv00 (h v0 hv0)⟩
    · beta_reduce
      split_ifs
      exacts [div_pos hmu hn0, hlam]
    · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      field_simp
      ring
    · have : ∀ v : s, (if ψ v = 0 then (1 - (np : ℝ) * (ε / posSum ψ s)) / n0
          else ε / posSum ψ s) * ψ v = ε / posSum ψ s * (if ψ v = 0 then 0 else ψ v) :=
        fun v => by split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl fun v _ => this v, ← Finset.mul_sum, ← posSum,
        div_mul_cancel₀ _ hSpos.ne']
  · have hw : levelWeights ψ ε s = fun _ => 1 / (#s : ℝ) := by
      rw [levelWeights, ite_eq_right hmix]
    rw [hw]
    refine ⟨fun _ => by positivity, ?_, fun h => absurd h hmix, fun h => ?_, fun h => ?_⟩
    · rw [Finset.sum_const, nsmul_eq_mul, hunivcard]
      field_simp
    · exact Finset.sum_eq_zero fun v _ => by rw [h v v.2, mul_zero]
    · have := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset s))
        (Finset.univ_nonempty_iff.2 ⟨⟨_, hsne.choose_spec⟩⟩)
        (f := fun _ => 1 / (#s : ℝ) * ε) (g := fun v : s => 1 / (#s : ℝ) * ψ v) fun v _ =>
          mul_lt_mul_of_pos_left (hthr v v.2 (h v v.2)) (by positivity)
      rw [Finset.sum_const, nsmul_eq_mul, hunivcard] at this
      rw [show (#s : ℝ) * (1 / #s * ε) = ε by field_simp] at this
      exact this

/-- The level point lies in the open simplex, and `ψ` takes the prescribed value there. -/
theorem levelPt_spec {s : Finset E} (hind : AffineIndependent ℝ ((↑) : s → E))
    (hsne : s.Nonempty) (hε : 0 < ε) (hthr : ∀ v ∈ s, ψ v ≠ 0 → ε < ψ v) {A : E →ᴬ[ℝ] ℝ}
    (hA : EqOn ψ A (convexHull ℝ (s : Set E))) :
    levelPt ψ ε s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∧
      (IsMixed ψ s → ψ (levelPt ψ ε s) = ε) ∧
      ((∀ v ∈ s, ψ v = 0) → ψ (levelPt ψ ε s) = 0) ∧
      ((∀ v ∈ s, ψ v ≠ 0) → ε < ψ (levelPt ψ ε s)) := by
  obtain ⟨hpos, h1, hmix, hzero, hposv⟩ := levelWeights_spec hsne hε hthr
  have hval : ψ (levelPt ψ ε s) = ∑ v : s, levelWeights ψ ε s v * ψ v := by
    have hmem : levelPt ψ ε s ∈ convexHull ℝ (s : Set E) := by
      have := affineCombination_mem_convexHull (s := Finset.univ) (v := ((↑) : s → E))
        (fun i _ => (hpos i).le) h1
      rwa [range_coe_finset s] at this
    rw [hA hmem, levelPt, Finset.affineCombination_eq_linear_combination _ _ _ h1,
      affine_sum_smul _ _ _ _ h1]
    exact Finset.sum_congr rfl fun v _ => by
      rw [smul_eq_mul, ← hA (subset_convexHull ℝ _ v.2)]
  refine ⟨?_, fun h => hval ▸ hmix h, fun h => hval ▸ hzero h, fun h => hval ▸ hposv h⟩
  have := hind.mem_intrinsicInterior_convexHull_iff.2 ⟨_, hpos, h1, rfl⟩
  rwa [range_coe_finset s] at this

end Level

variable {K : SimplicialComplex ℝ E} {Fs : Finset (Finset E)}
  (hFs : ∀ s ∈ Fs, s ∈ K.faces) {ψ : E → ℝ} {ε : ℝ}
  (hψA : ∀ s ∈ K.faces, ∃ A : E →ᴬ[ℝ] ℝ, EqOn ψ A (convexHull ℝ (s : Set E)))
  (hε : 0 < ε) (hthr : ∀ s ∈ K.faces, ∀ v ∈ s, ψ v ≠ 0 → ε < ψ v)

include hψA hε hthr in
theorem levelPt_mem_intrinsicInterior :
    ∀ s ∈ K.faces, levelPt ψ ε s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  intro s hs
  obtain ⟨A, hA⟩ := hψA s hs
  exact (levelPt_spec (K.indep hs) (K.nonempty_of_mem_faces hs) hε (hthr s hs) hA).1

include hFs hψA hε hthr in
/-- The value at a point is the weighted sum of the values at the level points. -/
theorem eq_sum_of_isRep {x : E} {w : Finset E → ℝ} (h : IsRep Fs (levelPt ψ ε) x w) :
    ψ x = ∑ s ∈ Fs, w s * ψ (levelPt ψ ε s) := by
  have hb := levelPt_mem_intrinsicInterior hψA hε hthr
  obtain ⟨s, hs0, hs⟩ := h.exists_top
  obtain ⟨A, hA⟩ := hψA s (hFs s (h.supp s hs0))
  rw [hA (h.mem_convexHull hFs hb hs), ← h.sum_smul_filter, affine_sum_smul _ _ _ _ h.sum_filter,
    ← Finset.sum_filter_of_ne (s := Fs) (f := fun t => w t * ψ (levelPt ψ ε t))
      (p := fun s => w s ≠ 0) fun t _ ht h0 => ht (by rw [h0, zero_mul])]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨htF, ht0⟩ := Finset.mem_filter.1 ht
  rw [smul_eq_mul, hA (convexHull_mono (by exact_mod_cast hs t ht0)
    (mem_convexHull_self_of_face hb (hFs t htF)))]

include hFs hψA hε hthr in
/-- The values at the level points of the faces carrying a derived representation. -/
theorem levelPt_values {x : E} {w : Finset E → ℝ} (h : IsRep Fs (levelPt ψ ε) x w) {t : Finset E}
    (ht : w t ≠ 0) :
    ((∀ v ∈ t, ψ v = 0) → ψ (levelPt ψ ε t) = 0) ∧ (IsMixed ψ t → ψ (levelPt ψ ε t) = ε) ∧
      ((∀ v ∈ t, ψ v ≠ 0) → ε < ψ (levelPt ψ ε t)) := by
  have htK := hFs t (h.supp t ht)
  obtain ⟨A, hA⟩ := hψA t htK
  obtain ⟨-, hmix, hzero, hpos⟩ :=
    levelPt_spec (K.indep htK) (K.nonempty_of_mem_faces htK) hε (hthr t htK) hA
  exact ⟨hzero, hmix, hpos⟩

include hFs hψA hε hthr in
/-- **Which points are in the sublevel set** `ψ ≤ ε`: those whose derived representation lives on
faces meeting the zero set. -/
theorem le_iff_of_isRep {x : E} {w : Finset E → ℝ} (h : IsRep Fs (levelPt ψ ε) x w) :
    ψ x ≤ ε ↔ ∀ t, w t ≠ 0 → ∃ v ∈ t, ψ v = 0 := by
  rw [eq_sum_of_isRep hFs hψA hε hthr h]
  have hval := fun t (ht : w t ≠ 0) => levelPt_values hFs hψA hε hthr h ht
  constructor
  · intro hle t0 ht0
    by_contra hno
    push Not at hno
    -- every face of the chain has value `≥ ε`, and `t0` has value `> ε`
    have hge : ∀ t ∈ Fs, w t * ε ≤ w t * ψ (levelPt ψ ε t) := by
      intro t _
      by_cases ht : w t = 0
      · rw [ht, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (h.nonneg t)
      have hnz : ∃ v ∈ t, ψ v ≠ 0 := by
        rcases h.chain t t0 ht ht0 with htt | htt
        · obtain ⟨v, hv⟩ := (K.nonempty_of_mem_faces (hFs t (h.supp t ht)))
          exact ⟨v, hv, hno v (htt hv)⟩
        · obtain ⟨v, hv⟩ := (K.nonempty_of_mem_faces (hFs t0 (h.supp t0 ht0)))
          exact ⟨v, htt hv, hno v hv⟩
      by_cases hz : ∃ v ∈ t, ψ v = 0
      · exact ((hval t ht).2.1 ⟨hz, hnz⟩).ge
      · push Not at hz
        exact ((hval t ht).2.2 hz).le
    have hlt : w t0 * ε < w t0 * ψ (levelPt ψ ε t0) :=
      mul_lt_mul_of_pos_left ((hval t0 ht0).2.2 hno) ((h.nonneg t0).lt_of_ne' ht0)
    have := Finset.sum_lt_sum hge ⟨t0, h.supp t0 ht0, hlt⟩
    rw [← Finset.sum_mul, h.sum_one, one_mul] at this
    linarith
  · intro hall
    calc ∑ t ∈ Fs, w t * ψ (levelPt ψ ε t) ≤ ∑ t ∈ Fs, w t * ε := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases ht : w t = 0
          · rw [ht, zero_mul, zero_mul]
          refine mul_le_mul_of_nonneg_left ?_ (h.nonneg t)
          by_cases hz : ∀ v ∈ t, ψ v = 0
          · rw [(hval t ht).1 hz]
            exact hε.le
          · push Not at hz
            exact ((hval t ht).2.1 ⟨hall t ht, hz⟩).le
      _ = ε := by rw [← Finset.sum_mul, h.sum_one, one_mul]

include hFs hψA hε hthr in
/-- **Which points are in** `ψ < ε`: in addition, a face of the zero set carries weight. -/
theorem lt_iff_of_isRep {x : E} {w : Finset E → ℝ} (h : IsRep Fs (levelPt ψ ε) x w) :
    ψ x < ε ↔ (∀ t, w t ≠ 0 → ∃ v ∈ t, ψ v = 0) ∧ ∃ t, w t ≠ 0 ∧ ∀ v ∈ t, ψ v = 0 := by
  have hle := le_iff_of_isRep hFs hψA hε hthr h
  have hval := fun t (ht : w t ≠ 0) => levelPt_values hFs hψA hε hthr h ht
  rw [eq_sum_of_isRep hFs hψA hε hthr h] at hle ⊢
  constructor
  · intro hlt
    refine ⟨hle.1 hlt.le, ?_⟩
    by_contra hno
    push Not at hno
    have : ∑ t ∈ Fs, w t * ψ (levelPt ψ ε t) = ∑ t ∈ Fs, w t * ε := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : w t = 0
      · rw [ht, zero_mul, zero_mul]
      obtain ⟨v, hv, hv0⟩ := hno t ht
      rw [(hval t ht).2.1 ⟨hle.1 hlt.le t ht, v, hv, hv0⟩]
    rw [this, ← Finset.sum_mul, h.sum_one, one_mul] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hall, t0, ht0, hz0⟩
    have hle' : ∀ t ∈ Fs, w t * ψ (levelPt ψ ε t) ≤ w t * ε := by
      intro t _
      by_cases ht : w t = 0
      · rw [ht, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (h.nonneg t)
      by_cases hz : ∀ v ∈ t, ψ v = 0
      · rw [(hval t ht).1 hz]
        exact hε.le
      · push Not at hz
        exact ((hval t ht).2.1 ⟨hall t ht, hz⟩).le
    have hlt : w t0 * ψ (levelPt ψ ε t0) < w t0 * ε := by
      rw [(hval t0 ht0).1 hz0, mul_zero]
      exact mul_pos ((h.nonneg t0).lt_of_ne' ht0) hε
    have := Finset.sum_lt_sum hle' ⟨t0, h.supp t0 ht0, hlt⟩
    rwa [← Finset.sum_mul, h.sum_one, one_mul] at this

end AdmissiblePrescribable.RegNbhd
