module

public import TopComb.AKS.Ozaydin
public import TopComb.NumberTheory.PrimePowSix
public import TopComb.Volovikov.JoinRepresentation

@[expose] public section

/-!
# Representations without the Borsuk–Ulam property

Let `E` be a real representation of dimension `N` of a finite group `G`, and let `E_N(G)` be the
join of `N + 1` copies of `G`. If for every prime `p` a Sylow `p`-subgroup fixes a nonzero vector of
`E`, there is a continuous `G`-map `E_N(G) → E` without zeros
(`not_hasBorsukUlamProperty_of_sylow_fixed`). This is applied to the representation `W_r^{⊕d} = {y :
[r] → ℝ^d | ∑ y_i = 0}` of the symmetric group `𝔖_r` and its restrictions, following K. S. Sarkaria,
*Tverberg partitions and Borsuk–Ulam theorems*, Pacific J. Math. 196 (2000), 231–241.

* `hasBorsukUlamProperty_wsub_iff`: Theorem 5, `W_r^{⊕d}` has the Borsuk–Ulam property as a
  representation of `𝔖_r` if and only if `r` is a prime power.
* `exists_ne_zero_of_not_isPrimePow_card`: 2.9.1, for a group `G` whose order is not a prime power
  there is a `G`-map without zeros from `E_N(G)` to the sum-zero part of `d` copies of the regular
  representation.

Theorem 5 is stated in the paper for the Euler class of the representation; by Theorem 1 of the
paper this class is nonzero exactly for representations with the Borsuk–Ulam property.
-/

noncomputable section

open Finset Module

namespace TopComb

/-- If for every prime `p` a subgroup of `G` of index prime to `p` fixes a nonzero vector of `E`,
`dim E ≥ 2`, then `E` does not have the Borsuk–Ulam property. -/
theorem not_hasBorsukUlamProperty_of_sylow_fixed {G : Type} [Group G] [Fintype G] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ρ : Representation ℝ G E)
    (hE : 2 ≤ finrank ℝ E)
    (hsyl : ∀ p : ℕ, p.Prime → ∃ P : Subgroup G, ¬ p ∣ P.index ∧
      ∃ w : E, w ≠ 0 ∧ ∀ g ∈ P, ρ g w = w) : ¬ HasBorsukUlamProperty ρ := by
  classical
  set n := finrank ℝ E with hn
  let _ : MulAction G (G × Fin (n + 1)) :=
    { smul := fun g u => (g * u.1, u.2)
      one_smul := fun u => Prod.ext (one_mul _) rfl
      mul_smul := fun g h u => Prod.ext (mul_assoc _ _ _) rfl }
  have hsmul : ∀ (g : G) (u : G × Fin (n + 1)), g • u = (g * u.1, u.2) := fun _ _ => rfl
  let K : Set (Finset (G × Fin (n + 1))) :=
    {c | c.Nonempty ∧ ∀ u ∈ c, ∀ v ∈ c, u.2 = v.2 → u = v}
  have hK : AKS.FreeCx G K := by
    refine ⟨fun c hc => hc.1, fun c hc c' h h' => ⟨h', fun u hu v hv => hc.2 u (h hu) v (h hv)⟩,
      fun g c hc => ⟨hc.1.map, fun u' hu' v' hv' huv => ?_⟩, fun g c hc hgc => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hu'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hv'
      exact congrArg (g • ·) (hc.2 u hu v hv huv)
    · obtain ⟨u, hu⟩ := hc.1
      have h : g • u ∈ c := by
        have h1 : g • u ∈ AKS.fAct g c := Finset.mem_map.2 ⟨u, hu, rfl⟩
        rwa [hgc] at h1
      exact mul_eq_right.1 (congrArg Prod.fst (hc.2 _ h u hu rfl))
  let ρ' : G →* (E ≃L[ℝ] E) :=
    { toFun := fun g => (LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
        (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
        (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
          ).toContinuousLinearEquiv
      map_one' := ContinuousLinearEquiv.ext (funext fun v => by
        change ρ 1 v = v
        rw [map_one]; rfl)
      map_mul' := fun g h => ContinuousLinearEquiv.ext (funext fun v => by
        change ρ (g * h) v = ρ g (ρ h v)
        rw [map_mul]; rfl) }
  have hρ' : ∀ g v, ρ' g v = ρ g v := fun _ _ => rfl
  obtain ⟨f, hfc, hf0, hfe⟩ := TopObstruction.exists_equivariant_ne_zero_of_sylow_fixed hE ρ' hK
    (fun c hc u hu g hg => hc.2 _ hg u hu rfl)
    (fun c hc => by
      have h := Finset.card_le_card_of_injOn (t := univ) Prod.snd (fun _ _ => mem_univ _)
        fun u hu v hv h => hc.2 u hu v hv h
      rwa [Finset.card_univ, Fintype.card_fin] at h) hsyl
  let Z : (G → Fin (n + 1) → ℝ) → G × Fin (n + 1) → ℝ := fun x u => x u.1 u.2
  have hZc : Continuous Z := by fun_prop
  have hZ : ∀ x ∈ groupDeletedJoin G (Fin (n + 1)), Z x ∈ Realization K := by
    rintro x ⟨h0, h1, h2⟩
    have hs : ∑ u, Z x u = 1 := by rw [Fintype.sum_prod_type]; exact h1
    refine ⟨fun u => h0 _ _, hs, ?_, fun u hu v hv huv => ?_⟩
    · rw [Finset.nonempty_iff_ne_empty]
      intro he
      have : ∀ u, Z x u = 0 := fun u => by
        by_contra h
        have : u ∈ supp (Z x) := by simp [supp, h]
        simp [he] at this
      simp [this] at hs
    · by_contra hne
      have h3 : u.1 ≠ v.1 := fun h => hne (Prod.ext h huv)
      have hu' : u.2 ∈ supp (x u.1) := by simpa [supp, Z] using hu
      have hv' : u.2 ∈ supp (x v.1) := by rw [huv]; simpa [supp, Z] using hv
      exact Finset.disjoint_left.1 (h2 _ _ h3) hu' hv'
  intro H
  obtain ⟨x, hx, h0⟩ := H (fun x => f (Z x)) (hfc.comp hZc.continuousOn hZ) fun g x hx => by
    have : Z (partShift g x) = AKS.pAct g (Z x) := rfl
    simp only [this, hfe g _ (hZ x hx), hρ']
  exact hf0 _ (hZ x hx) h0

/-- The representation of a group `G` on `W_r^{⊕d}` given by a homomorphism `G → 𝔖_r`. -/
def wsubRepOf {G : Type} [Group G] {r : ℕ} (ψ : G →* Equiv.Perm (Fin r)) (d : ℕ) :
    Representation ℝ G (Wsub r d) where
  toFun g := (AKS.wsubRep (d := d) (ψ g)).toLinearEquiv.toLinearMap
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' g h := by rw [map_mul, map_mul]; rfl

theorem coe_wsubRepOf_apply {G : Type} [Group G] {r d : ℕ} (ψ : G →* Equiv.Perm (Fin r)) (g : G)
    (y : Wsub r d) : ((wsubRepOf ψ d g y : Wsub r d) : Fin r → Fin d → ℝ) =
      tupAct (ψ g) (y : Fin r → Fin d → ℝ) := rfl

/-- If `r ≥ 2` is not a prime power and `d ≥ 1`, then `W_r^{⊕d}` does not have the Borsuk–Ulam
property as a representation of any finite group `G` acting through a homomorphism `G → 𝔖_r`. -/
theorem not_hasBorsukUlamProperty_wsub {G : Type} [Group G] [Fintype G] {r d : ℕ} (hr : 2 ≤ r)
    (hnp : ¬ IsPrimePow r) (hd : 1 ≤ d) (ψ : G →* Equiv.Perm (Fin r)) :
    ¬ HasBorsukUlamProperty (wsubRepOf ψ d) := by
  have hr6 := six_le_of_not_isPrimePow hr hnp
  refine not_hasBorsukUlamProperty_of_sylow_fixed _ ?_ fun p hp => ?_
  · rw [finrank_Wsub (by omega)]
    have : 2 ≤ r - 1 := by omega
    nlinarith
  · have := Fact.mk hp
    let P : Sylow p G := default
    obtain ⟨y, hy, hfix⟩ := exists_fixed_mem_SW_of_isPGroup hr hnp hd
      ((P : Subgroup G).map ψ) (P.isPGroup.map ψ)
    refine ⟨P, P.not_dvd_index, ⟨y, mem_Wsub.2 hy.1⟩, fun h => ?_,
      fun g hg => Subtype.ext (hfix _ (Subgroup.mem_map_of_mem ψ hg))⟩
    have h1 := hy.2
    have h0 : y = 0 := congrArg Subtype.val h
    simp [h0] at h1

/-- **Theorem 5** of K. S. Sarkaria, *Tverberg partitions and Borsuk–Ulam theorems*, Pacific J.
Math. 196 (2000), in terms of equivariant maps: for `r ≥ 2` and `d ≥ 1`, the representation
`W_r^{⊕d}` of the symmetric group `𝔖_r` has the Borsuk–Ulam property if and only if `r` is a prime
power. -/
theorem hasBorsukUlamProperty_wsub_iff {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    HasBorsukUlamProperty (wsubRepOf (MonoidHom.id (Equiv.Perm (Fin r))) d) ↔ IsPrimePow r := by
  constructor
  · intro h
    by_contra hnp
    exact not_hasBorsukUlamProperty_wsub hr hnp hd _ h
  · intro hpp
    refine hasBorsukUlamProperty_of_connected _ fun _ X _ _ _ hX Φ hΦ hΦe => ?_
    by_contra! h0
    refine not_isNConnected_of_map_Wne hpp (Volovikov.not_equivariant_of_isNConnected r d)
      (g := fun x => (Φ x : Fin r → Fin d → ℝ)) (continuous_subtype_val.comp hΦ)
      (fun x => ⟨mem_Wsub.1 (Φ x).2, fun h => h0 x (Subtype.ext h)⟩) (fun π x => ?_)
      (by rwa [finrank_Wsub (by omega)] at hX)
    rw [hΦe]
    rfl

/-- **Groups whose order is not a prime power** (2.9.1 of K. S. Sarkaria, Pacific J. Math. 196
(2000)). Let `|G| ≥ 2` be not a prime power, `d ≥ 1` and `N = (|G| - 1) d`. There is a continuous
`G`-map without zeros from the join `E_N(G)` of `N + 1` copies of `G` to the space `{y : G → ℝ^d | ∑
y_g = 0}` of dimension `N`. -/
theorem exists_ne_zero_of_not_isPrimePow_card {G : Type} [Group G] [Fintype G] {d : ℕ}
    (hG : 2 ≤ Fintype.card G) (hnp : ¬ IsPrimePow (Fintype.card G)) (hd : 1 ≤ d) :
    ∃ f : (G → Fin ((Fintype.card G - 1) * d + 1) → ℝ) → G → Fin d → ℝ,
      ContinuousOn f (groupDeletedJoin G (Fin ((Fintype.card G - 1) * d + 1))) ∧
      ∀ x ∈ groupDeletedJoin G (Fin ((Fintype.card G - 1) * d + 1)),
        ∑ g, f x g = 0 ∧ f x ≠ 0 ∧ ∀ g, f (partShift g x) = partShift g (f x) := by
  classical
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let ψ : G →* Equiv.Perm (Fin (Fintype.card G)) :=
    { toFun := fun g => (e.symm.trans (Equiv.mulLeft g)).trans e
      map_one' := by ext i; simp
      map_mul' := fun g h => by ext i; simp }
  have h := not_hasBorsukUlamProperty_wsub hG hnp hd ψ
  unfold HasBorsukUlamProperty at h
  rw [finrank_Wsub (by omega)] at h
  push Not at h
  obtain ⟨f, hfc, hfe, hf0⟩ := h
  refine ⟨fun x g => (f x : Fin (Fintype.card G) → Fin d → ℝ) (e g),
    continuousOn_pi.2 fun g => ((continuous_apply (e g)).comp
      continuous_subtype_val).comp_continuousOn hfc, fun x hx => ⟨?_, fun h => ?_, fun g => ?_⟩⟩
  · rw [← mem_Wsub.1 (f x).2]
    exact Fintype.sum_equiv e _ _ fun g => rfl
  · refine hf0 x hx (Subtype.ext (funext fun i => ?_))
    simpa using congrFun h (e.symm i)
  · funext h
    simp only [partShift_apply]
    rw [hfe g x hx, coe_wsubRepOf_apply, tupAct_apply]
    refine congrArg _ ((Equiv.symm_apply_eq _).2 ?_)
    change e h = e (g * e.symm (e (g⁻¹ * h)))
    rw [e.symm_apply_apply, mul_inv_cancel_left]

end TopComb
