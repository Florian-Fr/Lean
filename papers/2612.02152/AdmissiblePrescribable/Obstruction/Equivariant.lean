module

public import AdmissiblePrescribable.Obstruction.Collar

@[expose] public section

/-!
# Equivariance of the facet zero counts

For an equivariant `H` (`H t (π • y) = actE π (H t y)`), the zero count `cz H τ` of `H` on
`(0,1) × relint τ` satisfies `cz H (π • τ) = twist d π τ * cz H τ` (`cz_tupAct`).

* `zc_of_comp_equiv`: a zero count is multiplied by the signs of the determinants under linear
  changes of coordinates in the source and the target.
* The time chart of `π • τ` is the time chart of `τ` composed with the coordinate permutation
  `liftPerm` of the edge relabelling `edgePerm π τ` (`chart_tupAct`). Its sign is the block sign
  `blockSign (dims τ) π` (`sign_edgePerm`), by the inversion count of `PL/Intersection.lean`.
* `det (actE π) = (sign π)^d` (`det_actE`).
-/

noncomputable section

open Finset Topology

namespace AdmissiblePrescribable

namespace Obstruction

variable {N m n : ℕ}

/-! ### Zero counts under linear changes of coordinates -/

/-- **Zero counts under linear isomorphisms.** If `G' ∘ P = A ∘ G` and `P` maps `Ω` onto `Ω'`,
the zero counts differ by the signs of `det A` and `det P`. -/
theorem zc_of_comp_equiv {G G' : (Fin n → ℝ) → Fin n → ℝ} {Ω Ω' : Set (Fin n → ℝ)}
    (P A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (hG : ∀ s, G' (P s) = A (G s))
    (hΩ : ∀ s, P s ∈ Ω' ↔ s ∈ Ω) :
    zc G' Ω' = ((SignType.sign (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det : SignType) : ℤ) *
      ((SignType.sign (P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det : SignType) : ℤ) * zc G Ω := by
  have hG' : G' = ⇑A ∘ (G ∘ ⇑P.symm) := by
    funext z
    simp only [Function.comp_apply]
    rw [← hG, P.apply_symm_apply]
  have hS : {z ∈ Ω' | G' z = 0} = P '' {s ∈ Ω | G s = 0} := by
    ext z
    constructor
    · rintro ⟨hz, h0⟩
      refine ⟨P.symm z, ⟨(hΩ _).1 (by rwa [P.apply_symm_apply]), ?_⟩, P.apply_symm_apply z⟩
      have h := hG (P.symm z)
      rw [P.apply_symm_apply, h0] at h
      exact A.map_eq_zero_iff.1 h.symm
    · rintro ⟨s, ⟨hs, h0⟩, rfl⟩
      exact ⟨(hΩ s).2 hs, by rw [hG, h0, map_zero]⟩
  have hD : ∀ s, (fderiv ℝ G' (P s)).det = (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det *
      ((fderiv ℝ G s).det * (P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det⁻¹) := by
    intro s
    rw [hG', A.comp_fderiv, P.symm.comp_right_fderiv, P.symm_apply_apply, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    have h1 := ContinuousLinearEquiv.det_coe_symm P
    rw [ContinuousLinearMap.det] at h1
    rw [h1]
  unfold zc
  rw [hS, finsum_mem_image P.injective.injOn, mul_finsum_mem]
  refine finsum_mem_congr rfl fun s _ => ?_
  rw [hD, sign_mul, sign_mul, sign_inv_eq, SignType.coe_mul, SignType.coe_mul]
  ring

/-! ### Coordinate permutations -/

/-- The coordinate permutation `s ↦ s ∘ σ`. -/
def permCLE (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ σ).toContinuousLinearEquiv

theorem permCLE_apply (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) : permCLE σ s = s ∘ σ := rfl

theorem det_permCLE (σ : Equiv.Perm (Fin n)) :
    (permCLE σ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  have h : ((permCLE σ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      Matrix.toLin' (σ.permMatrix ℝ) := by
    refine LinearMap.ext fun s => ?_
    rw [Matrix.toLin'_apply, Matrix.permMatrix_mulVec]
    rfl
  rw [ContinuousLinearMap.det, h, LinearMap.det_toLin', Matrix.det_permutation]

theorem sign_units (u : ℤˣ) : ((SignType.sign ((u : ℤ) : ℝ) : SignType) : ℤ) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The permutation of `Fin n` fixing the time index and moving the edge coordinates by `e`. -/
def liftPerm {a b : ℕ} (ha : a + 1 = n) (hb : b + 1 = n) (e : Fin a ≃ Fin b) :
    Equiv.Perm (Fin n) :=
  (finCongr ha).symm.trans ((finSuccEquiv a).trans
    (e.optionCongr.trans ((finSuccEquiv b).symm.trans (finCongr hb))))

theorem liftPerm_tz {a b : ℕ} (ha : a + 1 = n) (hb : b + 1 = n) (e : Fin a ≃ Fin b) :
    liftPerm ha hb e (tz ha) = tz hb := by
  simp [liftPerm, tz]

theorem liftPerm_succ {a b : ℕ} (ha : a + 1 = n) (hb : b + 1 = n) (e : Fin a ≃ Fin b)
    (q : Fin a) : liftPerm ha hb e (Fin.cast ha q.succ) = Fin.cast hb (e q).succ := by
  simp [liftPerm]

theorem sign_liftPerm {a b : ℕ} (ha : a + 1 = n) (hb : b + 1 = n) (e : Fin a ≃ Fin b) :
    Equiv.Perm.sign (liftPerm ha hb e) =
      Equiv.Perm.sign (e.trans (finCongr (by omega : b = a))) := by
  subst hb
  obtain rfl : a = b := by omega
  have h : liftPerm ha rfl e = Equiv.Perm.decomposeFin.symm (0, e) := by
    refine Equiv.ext fun x => ?_
    induction x using Fin.cases with
    | zero => simp [liftPerm, Equiv.Perm.decomposeFin_symm_apply_zero]
    | succ q => simp [liftPerm, Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [h, Equiv.Perm.decomposeFin.symm_sign]
  simp

/-! ### The edge relabelling of `π • τ` -/

section Act

variable (π : Equiv.Perm (Fin (m + 1))) (τ : Fin (m + 1) → Finset (Fin (N + 1)))

/-- The edges of `π • τ` are the edges of `τ`: `(i, w) ↦ (π⁻¹ i, w)`. -/
def edgeAct : Edge (tupAct π τ) ≃ Edge τ :=
  Equiv.sigmaCongrLeft (β := fun j => ↥((τ j).erase (minV (τ j)))) π.symm

/-- The relabelling of the edge coordinates of `π • τ`. -/
def edgePerm : Fin #(edgeSet (tupAct π τ)) ≃ Fin #(edgeSet τ) :=
  (edgeEquiv (tupAct π τ) rfl).symm.trans ((edgeAct π τ).trans (edgeEquiv τ rfl))

theorem card_edgeSet_tupAct : #(edgeSet (tupAct π τ)) = #(edgeSet τ) := by
  rw [card_edgeSet, card_edgeSet, prodDim_tupAct]

/-- **The chart of `π • τ`.** -/
theorem chart_tupAct (u : Fin #(edgeSet τ) → ℝ) :
    chart (tupAct π τ) rfl (u ∘ edgePerm π τ) = tupAct π (chart τ rfl u) := by
  funext i
  simp only [chart, disp, Function.comp_apply, edgePerm, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

theorem mem_cellDom_tupAct (u : Fin #(edgeSet τ) → ℝ) :
    u ∘ edgePerm π τ ∈ cellDom (tupAct π τ) rfl ↔ u ∈ cellDom τ rfl := by
  simp only [cellDom, Set.mem_ofPred_eq, chart_tupAct]
  constructor
  · intro h i
    simpa [tupAct] using h (π i)
  · intro h i
    exact h (π.symm i)

theorem colSet_zero (σ : Fin (m + 1) → Finset (Fin (N + 1))) : colSet 0 σ = edgeSet σ := by
  rw [colSet_eq_union]
  simp [diagSet]

theorem blockSign_tupAct_inv (dims' : Fin (m + 1) → ℕ) :
    blockSign (tupAct π dims') π⁻¹ = blockSign dims' π := by
  have h := blockSign_mul dims' π⁻¹ π
  rw [inv_mul_cancel, blockSign_one] at h
  have h2 := blockSign_mul_self dims' π
  calc blockSign (tupAct π dims') π⁻¹
      = blockSign (tupAct π dims') π⁻¹ * (blockSign dims' π * blockSign dims' π) := by
        rw [h2, mul_one]
    _ = blockSign dims' π := by rw [← mul_assoc, ← h, one_mul]

/-- **The sign of the edge relabelling is the block sign.** -/
theorem sign_edgePerm :
    ((Equiv.Perm.sign ((edgePerm π τ).trans (finCongr (card_edgeSet_tupAct π τ).symm)) : ℤˣ) :
      ℤ) = blockSign (dims τ) π := by
  obtain ⟨β, hβ, hβtop⟩ := exists_colPerm π⁻¹
  set τ' := tupAct π τ with hτ'
  have hbs : blockSign (dims τ) π = blockSign (dims τ') π⁻¹ := by
    rw [hτ', dims_tupAct, blockSign_tupAct_inv]
  have hset : edgeSet τ = (edgeSet τ').map β.toEmbedding := by
    rw [← colSet_zero, ← colSet_zero, ← colSet_tupAct π⁻¹ τ' hβ hβtop, hτ', ← tupAct_mul,
      inv_mul_cancel, tupAct_one]
  have he : ∀ c, c ∈ edgeSet τ' ↔ β c ∈ edgeSet τ := by
    intro c
    rw [hset, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have ht : #(edgeSet τ) = #(edgeSet τ') := (card_edgeSet_tupAct π τ).symm
  have hsign := sign_orderIso_trans (s := edgeSet τ') (t := edgeSet τ) rfl ht β he
  have hprod := prod_colSet_eq_blockSign (d := 0) π⁻¹ τ' hβ hβtop
  rw [colSet_zero] at hprod
  rw [hprod] at hsign
  rw [hbs, ← hsign]
  congr 2
  refine Equiv.ext fun q => ?_
  apply ((edgeSet τ).orderEmbOfFin ht).injective
  have key : (edgeSet τ).orderEmbOfFin ht ((((edgeSet τ').orderIsoOfFin rfl).toEquiv.trans
      (β.subtypeEquiv he)).trans ((edgeSet τ).orderIsoOfFin ht).toEquiv.symm q) =
      β ((edgeSet τ').orderEmbOfFin rfl q) := by
    rw [← Finset.coe_orderIsoOfFin_apply, ← Finset.coe_orderIsoOfFin_apply]
    simp
  rw [key]
  obtain ⟨p, rfl⟩ := (edgeEquiv τ' rfl).surjective q
  rw [orderEmbOfFin_edgeEquiv, Equiv.trans_apply, finCongr_apply,
    orderEmbOfFin_congr ht rfl _ _ rfl]
  have hp : (edgeEquiv (tupAct π τ) rfl).symm (edgeEquiv τ' rfl p) = p :=
    Equiv.symm_apply_apply _ _
  simp only [edgePerm, Equiv.trans_apply]
  rw [hp, orderEmbOfFin_edgeEquiv, hβ]
  rfl

end Act

/-! ### The action on the target -/

/-- `actE π` as a continuous linear equivalence. -/
def actCLE {d : ℕ} (π : Equiv.Perm (Fin (m + 1))) : (Fin (m * d) → ℝ) ≃L[ℝ] (Fin (m * d) → ℝ) :=
  (LinearEquiv.ofLinearMap (actE π) (actE π⁻¹)
    (by rw [← actE_mul, mul_inv_cancel, actE_one])
    (by rw [← actE_mul, inv_mul_cancel, actE_one])).toContinuousLinearEquiv

theorem actCLE_apply {d : ℕ} (π : Equiv.Perm (Fin (m + 1))) (z : Fin (m * d) → ℝ) :
    actCLE π z = actE π z := rfl

theorem det_actCLE {d : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (actCLE (d := d) π : (Fin (m * d) → ℝ) →L[ℝ] (Fin (m * d) → ℝ)).det =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) ^ d :=
  det_actE π

/-! ### Equivariance of `cz` -/

/-- **The facet zero counts are equivariant.** -/
theorem cz_tupAct {d : ℕ} {H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ}
    (π : Equiv.Perm (Fin (m + 1))) (hH : ∀ t y, H t (tupAct π y) = actE π (H t y))
    (τ : Fin (m + 1) → Finset (Fin (N + 1))) :
    cz H (tupAct π τ) = twist d π τ * cz H τ := by
  have hcard := card_edgeSet_tupAct π τ
  by_cases h : #(edgeSet τ) + 1 = m * d
  · have h' : #(edgeSet (tupAct π τ)) + 1 = m * d := by rw [hcard]; exact h
    rw [cz_eq H _ h', cz_eq H _ h]
    set σ := liftPerm h' h (edgePerm π τ) with hσ
    have hec : ∀ s, ecoord h' (s ∘ σ) = ecoord h s ∘ edgePerm π τ := by
      intro s
      funext q
      simp only [ecoord, Function.comp_apply, hσ, liftPerm_succ]
    have htz : ∀ s : Fin (m * d) → ℝ, (s ∘ σ) (tz h') = s (tz h) := by
      intro s
      simp only [Function.comp_apply, hσ, liftPerm_tz]
    rw [zc_of_comp_equiv (permCLE σ) (actCLE π)]
    · rw [det_permCLE, det_actCLE, sign_units, sign_pow, SignType.coe_pow, sign_units, hσ,
        sign_liftPerm, sign_edgePerm, twist]
    · intro s
      rw [permCLE_apply, actCLE_apply, Gt, Gt, tchart, tchart, htz, hec, chart_tupAct, hH]
    · intro s
      change (0 < (s ∘ σ) (tz h') ∧ (s ∘ σ) (tz h') < 1 ∧
          ecoord h' (s ∘ σ) ∈ cellDom (tupAct π τ) rfl) ↔
        (0 < s (tz h) ∧ s (tz h) < 1 ∧ ecoord h s ∈ cellDom τ rfl)
      rw [htz, hec, mem_cellDom_tupAct]
  · have h' : ¬ #(edgeSet (tupAct π τ)) + 1 = m * d := by rw [hcard]; exact h
    simp [cz, h, h']

end Obstruction

end AdmissiblePrescribable

end
