module

public import TopComb.HW.FKTL6Move
public import TopComb.PLMfd.ConeGauge
public import TopComb.PLMfd.Absorb

@[expose] public section

/-!
# The conical extension of the move (input of Weber's Lemma 6, step 5)

Weber's isotopy in Lemma 6 ([We67, §6]) is fixed outside `W = J ∪ (J' * c)`, where
`J' = J ∩ ∂N` and `c = f₁(η̂^r)` is the centre of `N`: on the cone `J' * c` it is the conical
extension of its restriction to `J'`. This file extends a PL self-homeomorphism `Ψ` of `J` that
maps `J'` onto itself in this way, and by the identity outside `W`.

* `isPLOn_union_of_eq_id`: a map PL on a compact polyhedron `W`, the identity outside `W` and on
  `W ∩ closure (Y ∖ W)`, is PL on `W ∪ Y` for every compact polyhedron `Y`.
* `exists_coneMove`: **the conical extension of the move**: `Ψ` on `J`, its conical extension
  from `c` on `coneSet c J'`, the identity elsewhere; a bijection of `ℝ^d`, PL on `W`, mapping
  `W` onto itself, with an inverse of the same form.
* `IsGaugeAt.cone_conditions`, `exists_weberMove`: the move of `exists_relMove` extended in this
  way in Weber's situation `J ⊆ {G ≥ 1}`, `J' = J ∩ {G = 1} ⊆ ∂J` (`G` a gauge about `c`).
-/

noncomputable section

open Set

namespace TopComb.HW

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A map that is the identity near the frontier of `W` is PL beyond `W`.** If `f` is PL on the
compact polyhedron `W`, the identity outside `W` and on `W ∩ closure (Y ∖ W)`, then `f` is PL on
`W ∪ Y` for every compact polyhedron `Y`. -/
theorem isPLOn_union_of_eq_id {W Y : Set E} (hW : IsCompactPolyhedron W)
    (hY : IsCompactPolyhedron Y) {f : E → E} (hf : TauCeti.IsPLOn f W)
    (hout : ∀ y ∉ W, f y = y) (hfr : ∀ y ∈ W ∩ closure (Y \ W), f y = y) :
    TauCeti.IsPLOn f (W ∪ Y) := by
  have hYc : IsClosed Y := hY.isCompact.isClosed
  have hWY : W ∪ Y = W ∪ closure (Y \ W) := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset_union_right _
      (closure_minimal sdiff_subset hYc))
    by_cases hyW : y ∈ W
    · exact Or.inl hyW
    · exact Or.inr (subset_closure ⟨hy.resolve_left hyW, hyW⟩)
  rw [hWY]
  refine isPLOn_union hW (hY.closure_sdiff hW) hf ((TauCeti.isPLOn_id _).congr fun y hy => ?_)
  by_cases hyW : y ∈ W
  · exact hfr y ⟨hyW, hy⟩
  · exact hout y hyW

open Classical in
/-- **The conical extension of the move.** Let `Ψ` be a PL self-homeomorphism of the compact
polyhedron `J` (with inverse `Ψ'`) mapping `J' ⊆ J` onto itself, `c ∉ J'` an apex seeing `J'`
injectively, and let the cone `coneSet c J'` meet `J` only in `J'`. Then the map `Ψ̂` equal to `Ψ`
on `J`, to the conical extension `t y + (1 - t) c ↦ t Ψ(y) + (1 - t) c` on the cone, and to the
identity elsewhere is injective, PL on `W = J ∪ coneSet c J'`, maps `W` onto itself, and has an
inverse of the same form. -/
theorem exists_coneMove {J J' : Set E} {c : E} (hJ : IsCompactPolyhedron J)
    (hJ' : IsCompactPolyhedron J') (hJ'J : J' ⊆ J) (hc : c ∉ J') (hci : IsConeInjective c J')
    (hJC : J ∩ coneSet c J' ⊆ J') {Ψ Ψ' : E → E} (hΨ : TauCeti.IsPLOn Ψ J)
    (hΨ' : TauCeti.IsPLOn Ψ' J) (hΨm : MapsTo Ψ J J) (hΨ'm : MapsTo Ψ' J J)
    (hΨi : LeftInvOn Ψ' Ψ J) (hΨi' : LeftInvOn Ψ Ψ' J) (hΨJ' : MapsTo Ψ J' J')
    (hΨ'J' : MapsTo Ψ' J' J') :
    ∃ Ψh Ψh' : E → E, TauCeti.IsPLOn Ψh (J ∪ coneSet c J') ∧
      TauCeti.IsPLOn Ψh' (J ∪ coneSet c J') ∧
      MapsTo Ψh (J ∪ coneSet c J') (J ∪ coneSet c J') ∧
      MapsTo Ψh' (J ∪ coneSet c J') (J ∪ coneSet c J') ∧
      LeftInvOn Ψh' Ψh (J ∪ coneSet c J') ∧ LeftInvOn Ψh Ψh' (J ∪ coneSet c J') ∧
      Function.Injective Ψh ∧ (∀ y ∈ J, Ψh y = Ψ y) ∧
      (∀ y ∈ J', ∀ t ∈ Icc (0 : ℝ) 1, Ψh (t • y + (1 - t) • c) = t • Ψ y + (1 - t) • c) ∧
      (∀ y, y ∉ J ∪ coneSet c J' → Ψh y = y) := by
  set C := coneSet c J'
  have hC : IsCompactPolyhedron C := isCompactPolyhedron_coneSet hJ'
  have hΨi₁ : LeftInvOn Ψ' Ψ J' := fun y hy => hΨi (hJ'J hy)
  have hΨi₁' : LeftInvOn Ψ Ψ' J' := fun y hy => hΨi' (hJ'J hy)
  obtain ⟨Φ, hΦ⟩ := PLEquiv.exists_coneExtension_of_isCompactPolyhedron hJ'
    (PLEquiv.ofInverse Ψ Ψ' (hΨ.mono hJ'J) (hΨ'.mono hJ'J) hΨJ' hΨ'J' hΨi₁ hΨi₁') hc hci hci
  obtain ⟨Fc, Fc', hFc, hFc', hFcm, hFc'm, hFci, hFci', hFce, -⟩ := UKCollar.exists_maps' Φ
  have hpt : ∀ y : E, (1 : ℝ) • y + ((1 : ℝ) - 1) • c = y := fun y => by simp
  have hJ'C : J' ⊆ C := fun y hy => ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, (hpt y).symm⟩
  have hform : ∀ y ∈ J', ∀ t ∈ Icc (0 : ℝ) 1, Fc (t • y + (1 - t) • c) = t • Ψ y + (1 - t) • c :=
    fun y hy t ht => by
      have hx : t • y + (1 - t) • c ∈ C := ⟨y, hy, t, ht, rfl⟩
      rw [hFce _ hx, hΦ y hy t ht hx]
      rfl
  have hFcJ' : ∀ y ∈ J', Fc y = Ψ y := fun y hy => by
    have := hform y hy 1 ⟨zero_le_one, le_rfl⟩
    rwa [hpt, hpt] at this
  have hFc'J' : ∀ z ∈ J', Fc' z = Ψ' z := fun z hz => by
    have h1 : Fc (Ψ' z) = z := by rw [hFcJ' _ (hΨ'J' hz), hΨi₁' hz]
    calc Fc' z = Fc' (Fc (Ψ' z)) := by rw [h1]
      _ = Ψ' z := hFci _ (hJ'C (hΨ'J' hz))
  set Ψh : E → E := J.piecewise Ψ (C.piecewise Fc id) with hΨhdef
  set Ψh' : E → E := J.piecewise Ψ' (C.piecewise Fc' id) with hΨh'def
  have hΨhJ : ∀ y ∈ J, Ψh y = Ψ y := fun y hy => by simp [Ψh, hy]
  have hΨhC : ∀ y ∈ C, Ψh y = Fc y := fun y hy => by
    by_cases hyJ : y ∈ J
    · rw [hΨhJ y hyJ, hFcJ' y (hJC ⟨hyJ, hy⟩)]
    · simp [Ψh, hyJ, hy]
  have hΨh'J : ∀ y ∈ J, Ψh' y = Ψ' y := fun y hy => by simp [Ψh', hy]
  have hΨh'C : ∀ y ∈ C, Ψh' y = Fc' y := fun y hy => by
    by_cases hyJ : y ∈ J
    · rw [hΨh'J y hyJ, hFc'J' y (hJC ⟨hyJ, hy⟩)]
    · simp [Ψh', hyJ, hy]
  have hout : ∀ y, y ∉ J ∪ C → Ψh y = y := fun y hy => by
    simp [Ψh, (not_or.1 hy).1, (not_or.1 hy).2]
  have hout' : ∀ y, y ∉ J ∪ C → Ψh' y = y := fun y hy => by
    simp [Ψh', (not_or.1 hy).1, (not_or.1 hy).2]
  have hmaps : MapsTo Ψh (J ∪ C) (J ∪ C) := by
    rintro y (hy | hy)
    · rw [hΨhJ y hy]; exact Or.inl (hΨm hy)
    · rw [hΨhC y hy]; exact Or.inr (hFcm hy)
  have hmaps' : MapsTo Ψh' (J ∪ C) (J ∪ C) := by
    rintro y (hy | hy)
    · rw [hΨh'J y hy]; exact Or.inl (hΨ'm hy)
    · rw [hΨh'C y hy]; exact Or.inr (hFc'm hy)
  -- the inverse on the cone part: a point of `C` whose image lies in `J`
  have hinv : LeftInvOn Ψh' Ψh (J ∪ C) := by
    rintro y (hy | hy)
    · rw [hΨhJ y hy, hΨh'J _ (hΨm hy), hΨi hy]
    · rw [hΨhC y hy, hΨh'C _ (hFcm hy), hFci y hy]
  have hinv' : LeftInvOn Ψh Ψh' (J ∪ C) := by
    rintro y (hy | hy)
    · rw [hΨh'J y hy, hΨhJ _ (hΨ'm hy), hΨi' hy]
    · rw [hΨh'C y hy, hΨhC _ (hFc'm hy), hFci' y hy]
  refine ⟨Ψh, Ψh', isPLOn_union hJ hC (hΨ.congr hΨhJ) (hFc.congr hΨhC),
    isPLOn_union hJ hC (hΨ'.congr hΨh'J) (hFc'.congr hΨh'C), hmaps, hmaps', hinv, hinv', ?_,
    hΨhJ, fun y hy t ht => by rw [hΨhC _ ⟨y, hy, t, ht, rfl⟩, hform y hy t ht], hout⟩
  intro x x' hxx
  by_cases hx : x ∈ J ∪ C <;> by_cases hx' : x' ∈ J ∪ C
  · rw [← hinv hx, ← hinv hx', hxx]
  · rw [hout x' hx'] at hxx
    exact absurd (hxx ▸ hmaps hx) hx'
  · rw [hout x hx] at hxx
    exact absurd (hxx.symm ▸ hmaps hx') hx
  · rwa [hout x hx, hout x' hx'] at hxx

/-! ### Weber's situation: `J ⊆ {G ≥ 1}`, `J' = J ∩ {G = 1}` -/

section Weber

variable {d : ℕ}

theorem smul_add_eq_lineMap (c z : Fin d → ℝ) (t : ℝ) :
    t • z + (1 - t) • c = AffineMap.lineMap c z t := by
  rw [AffineMap.lineMap_apply_module]; module

/-- The cone conditions of `exists_coneMove` for a gauge: the centre is not on the unit level set,
sees it injectively, and the cone over `J' = J ∩ {G = 1}` meets `J ⊆ {G ≥ 1}` only in `J'`. -/
theorem IsGaugeAt.cone_conditions {c : Fin d → ℝ} {G : (Fin d → ℝ) → ℝ} (hG : IsGaugeAt c G)
    {J J' : Set (Fin d → ℝ)} (hJG : J ⊆ {y | 1 ≤ G y}) (hJ' : J' = J ∩ {y | G y = 1}) :
    c ∉ J' ∧ IsConeInjective c J' ∧ J ∩ coneSet c J' ⊆ J' := by
  subst hJ'
  have hGt : ∀ y ∈ J ∩ {y | G y = 1}, ∀ t ∈ Icc (0 : ℝ) 1, G (t • y + (1 - t) • c) = t :=
    fun y hy t ht => by
      rw [smul_add_eq_lineMap, hG.lineMap y t ht.1, show G y = 1 from hy.2, mul_one]
  refine ⟨fun hc => ?_, fun y hy y' hy' t ht t' ht' he => ?_, ?_⟩
  · have h0 := hG.lineMap c 0 le_rfl
    rw [AffineMap.lineMap_apply_zero, zero_mul] at h0
    have h1 : G c = 1 := hc.2
    rw [h0] at h1
    exact zero_ne_one h1
  · have htt : t = t' := by rw [← hGt y hy t ht, ← hGt y' hy' t' ht', he]
    subst htt
    rcases eq_or_ne t 0 with h0 | h0
    · exact Or.inl ⟨h0, h0⟩
    · refine Or.inr ⟨rfl, smul_right_injective _ h0 ?_⟩
      simpa using congrArg (· - (1 - t) • c) he
  · rintro x ⟨hxJ, y, hy, t, ht, rfl⟩
    have h1 : 1 ≤ G (t • y + (1 - t) • c) := hJG hxJ
    rw [hGt y hy t ht] at h1
    have ht1 : t = 1 := le_antisymm ht.2 h1
    subst ht1
    simpa using hy

/-- **The move of Weber's Lemma 6 on `W = J ∪ (J' * c)`** (step 5 of the disjoining move with
the conical extension). In the situation of `exists_relMove`, with a gauge `G` about `c`,
`J ⊆ {G ≥ 1}`, `J' = J ∩ {G = 1} ⊆ ∂J` and `Bd ⊆ J'`, there is an injective map `Ψh`, PL on
`W`, mapping `W` onto itself (with an inverse of the same form), the identity outside `W` and on
`∂J ∖ Bd`, conical on `J' * c`, and carrying `Bd`, `Q`, `P₀` onto `Bd`, `Q'`, `P₁`. -/
theorem exists_weberMove {M P : ℕ} (hP : 1 ≤ P) (hPM : P + 3 ≤ M) {c : Fin d → ℝ}
    {G : (Fin d → ℝ) → ℝ} (hG : IsGaugeAt c G) {J J' Bd Q Q' P₀ P₁ : Set (Fin d → ℝ)}
    (hJ : IsPLBallE (M + 1) J) (hJG : J ⊆ {y | 1 ≤ G y}) (hJ'def : J' = J ∩ {y | G y = 1})
    (hJ'poly : IsCompactPolyhedron J') (hJ'bd : J' ⊆ plBoundary (M + 1) J) (hBdJ' : Bd ⊆ J')
    (hQ : IsProperBallPair M P Bd Q) (hQ' : IsProperBallPair M P Bd Q')
    (hQQ' : plBoundary P Q = plBoundary P Q')
    (hP₀ : IsProperBallPair (M + 1) (P + 1) J P₀) (hP₁ : IsProperBallPair (M + 1) (P + 1) J P₁)
    (hP₀Bd : plBoundary (P + 1) P₀ ∩ Bd = Q)
    (hbd : plBoundary (P + 1) P₁ = (plBoundary (P + 1) P₀ \ Bd) ∪ Q') :
    ∃ Ψh Ψh' : (Fin d → ℝ) → Fin d → ℝ, TauCeti.IsPLOn Ψh (J ∪ coneSet c J') ∧
      TauCeti.IsPLOn Ψh' (J ∪ coneSet c J') ∧
      MapsTo Ψh (J ∪ coneSet c J') (J ∪ coneSet c J') ∧
      MapsTo Ψh' (J ∪ coneSet c J') (J ∪ coneSet c J') ∧
      LeftInvOn Ψh' Ψh (J ∪ coneSet c J') ∧ LeftInvOn Ψh Ψh' (J ∪ coneSet c J') ∧
      Function.Injective Ψh ∧ (∀ y, y ∉ J ∪ coneSet c J' → Ψh y = y) ∧
      (∀ y ∈ plBoundary (M + 1) J, y ∉ Bd → Ψh y = y) ∧
      (∀ y ∈ J', ∀ t ∈ Icc (0 : ℝ) 1, Ψh (t • y + (1 - t) • c) = t • Ψh y + (1 - t) • c) ∧
      Ψh '' Bd = Bd ∧ Ψh '' Q = Q' ∧ Ψh '' P₀ = P₁ := by
  obtain ⟨Ψ, Ψ', hΨ, hΨ', hΨm, hΨ'm, hΨi, hΨi', hΨout, hΨBd, hΨQ, hΨP⟩ :=
    exists_relMove hP hPM hJ (hBdJ'.trans hJ'bd) hQ hQ' hQQ' hP₀ hP₁ hP₀Bd hbd
  have hJ'J : J' ⊆ J := fun y hy => (hJ'def ▸ hy).1
  have hΨJ' : MapsTo Ψ J' J' := fun y hy => by
    by_cases hyB : y ∈ Bd
    · exact hBdJ' (hΨBd ▸ mem_image_of_mem Ψ hyB)
    · rw [hΨout y (hJ'bd hy) hyB]; exact hy
  have hΨ'J' : MapsTo Ψ' J' J' := fun y hy => by
    by_cases hyB : y ∈ Bd
    · rw [← hΨBd] at hyB
      obtain ⟨b, hb, rfl⟩ := hyB
      rw [hΨi (hJ'J (hBdJ' hb))]
      exact hBdJ' hb
    · have h := hΨi (hJ'J hy)
      rw [hΨout y (hJ'bd hy) hyB] at h
      rw [h]; exact hy
  obtain ⟨hc, hci, hJC⟩ := hG.cone_conditions hJG hJ'def
  obtain ⟨Ψh, Ψh', hPL, hPL', hm, hm', hi, hi', hinj, hΨhJ, hcone, hout⟩ :=
    exists_coneMove hJ.isCompactPolyhedron' hJ'poly hJ'J hc hci hJC hΨ hΨ' hΨm hΨ'm hΨi hΨi'
      hΨJ' hΨ'J'
  have hBdJ : Bd ⊆ J := hBdJ'.trans hJ'J
  refine ⟨Ψh, Ψh', hPL, hPL', hm, hm', hi, hi', hinj, hout, fun y hy hyB => ?_,
    fun y hy t ht => ?_, ?_, ?_, ?_⟩
  · rw [hΨhJ y (plBoundary_subset _ _ hy), hΨout y hy hyB]
  · rw [hcone y hy t ht, hΨhJ y (hJ'J hy)]
  · exact (image_congr fun y hy => hΨhJ y (hBdJ hy)).trans hΨBd
  · exact (image_congr fun y hy => hΨhJ y (hBdJ (hQ.1.2.2 hy))).trans hΨQ
  · exact (image_congr fun y hy => hΨhJ y (hP₀.1.2.2 hy)).trans hΨP

end Weber

end TopComb.HW
