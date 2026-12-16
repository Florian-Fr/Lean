module

public import TopComb.AKS.DeletedProduct
public import TopComb.TopObstruction.Ozaydin
public import TopComb.Basic.PGroupFixed
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# Özaydin's existence theorem for `𝔖_r` and `W_r^{⊕d}`

**Özaydin's existence theorem, in the form of Theorem 3.3 of arXiv:1605.05141**, for the
symmetric group: if `r ≥ 2` is not a prime power and `d ≥ 1`, every finite simplicial complex
with a free `𝔖_r`-action, faces of at most `(r - 1) d + 1` vertices and no face containing two
vertices of one orbit admits an `𝔖_r`-map to `W_r^{⊕d} ∖ 0` (`exists_srMap_Wne_of_card_le`).
The hypothesis of `TopObstruction.exists_equivariant_ne_zero_of_sylow_fixed` is Özaydin's
Lemma 2.1 (`exists_fixed_mem_SW_of_isPGroup`) for Sylow subgroups.

The deleted staircase complex of `(Δ_N)^r` has faces of at most `N + 2 - r` vertices
(`Staircase.IsFace.card_add_le`) and meets each orbit at most once (`Staircase.IsFace.tupAct_eq`),
so for `N ≤ (r - 1)(d + 1)` the deleted product `X r N k` maps to `W_r^{⊕d} ∖ 0` and to
`S(W_r^{⊕d})` (`exists_srMap_X_Wne_of_not_isPrimePow_of_one_le`,
`exists_srMap_X_SW_of_not_isPrimePow_of_one_le`); for `d = 1` this is the top-dimensional case
that `exists_srMap_X_SW_of_not_isPrimePow` (`d ≥ 2`) leaves out.

* `wsubRep`: the permutation representation on `W_r^{⊕d}` by continuous linear equivalences.
-/

noncomputable section

open Finset

namespace TopComb.AKS

variable {r d : ℕ}

/-- A permutation acting on `W_r^{⊕d}`. -/
def wsubAct (π : Equiv.Perm (Fin r)) : Wsub r d ≃L[ℝ] Wsub r d where
  toFun y := ⟨tupAct π y, mem_Wsub.2 (tupAct_mem_W π (mem_Wsub.1 y.property))⟩
  invFun y := ⟨tupAct π⁻¹ y, mem_Wsub.2 (tupAct_mem_W π⁻¹ (mem_Wsub.1 y.property))⟩
  left_inv y := Subtype.ext (tupAct_inv_tupAct π (y : Fin r → Fin d → ℝ))
  right_inv y := Subtype.ext (tupAct_tupAct_inv π (y : Fin r → Fin d → ℝ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := ((continuous_tupAct π).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_tupAct π⁻¹).comp continuous_subtype_val).subtype_mk _

/-- The permutation representation on `W_r^{⊕d}`. -/
def wsubRep : Equiv.Perm (Fin r) →* (Wsub r d ≃L[ℝ] Wsub r d) where
  toFun := wsubAct
  map_one' := ContinuousLinearEquiv.ext (funext fun y =>
    Subtype.ext (tupAct_one (y : Fin r → Fin d → ℝ)))
  map_mul' π σ := ContinuousLinearEquiv.ext (funext fun y =>
    Subtype.ext (tupAct_mul π σ (y : Fin r → Fin d → ℝ)))

theorem coe_wsubRep_apply (π : Equiv.Perm (Fin r)) (y : Wsub r d) :
    ((wsubRep π y : Wsub r d) : Fin r → Fin d → ℝ) = tupAct π (y : Fin r → Fin d → ℝ) := rfl

/-- **Özaydin's existence theorem for `𝔖_r`** (top dimension; arXiv:1605.05141, Theorem 3.3):
`r ≥ 2` not a prime power, `d ≥ 1`, `K` free with faces of at most `(r - 1) d + 1` vertices, no
face containing two vertices of one orbit. -/
theorem exists_srMap_Wne_of_card_le (hr : 2 ≤ r) (hnp : ¬ IsPrimePow r) (hd : 1 ≤ d)
    {U : Type*} [Fintype U] [DecidableEq U] [MulAction (Equiv.Perm (Fin r)) U]
    {K : Set (Finset U)} (hK : FreeCx (Equiv.Perm (Fin r)) K)
    (htr : ∀ c ∈ K, ∀ u ∈ c, ∀ π : Equiv.Perm (Fin r), π • u ∈ c → π • u = u)
    (hdim : ∀ c ∈ K, c.card ≤ (r - 1) * d + 1) :
    ∃ f : (U → ℝ) → Fin r → Fin d → ℝ, ContinuousOn f (Realization K) ∧
      (∀ p ∈ Realization K, f p ∈ Wne r d) ∧
      ∀ (π : Equiv.Perm (Fin r)), ∀ p ∈ Realization K, f (pAct π p) = tupAct π (f p) := by
  classical
  have hr3 : 3 ≤ r := by
    by_contra h
    have h2 : r = 2 := by omega
    exact hnp (h2 ▸ Nat.prime_two.isPrimePow)
  have hfin : Module.finrank ℝ (Wsub r d) = (r - 1) * d := finrank_Wsub (by omega)
  have hV : 2 ≤ Module.finrank ℝ (Wsub r d) := by
    rw [hfin]
    have : 2 ≤ r - 1 := by omega
    nlinarith
  obtain ⟨f, hfc, hf0, hfe⟩ := TopObstruction.exists_equivariant_ne_zero_of_sylow_fixed hV
    wsubRep hK htr (by rw [hfin]; exact hdim) fun p hp => by
      have := Fact.mk hp
      let P : Sylow p (Equiv.Perm (Fin r)) := default
      obtain ⟨y, hy, hfix⟩ := exists_fixed_mem_SW_of_isPGroup hr hnp hd
        (P : Subgroup (Equiv.Perm (Fin r))) P.isPGroup
      refine ⟨P, P.not_dvd_index, ⟨y, mem_Wsub.2 hy.1⟩, fun h => ?_,
        fun π hπ => Subtype.ext (hfix π hπ)⟩
      have h1 := hy.2
      have h0 : y = 0 := congrArg Subtype.val h
      simp [h0] at h1
  refine ⟨fun p => (f p : Fin r → Fin d → ℝ), continuous_subtype_val.comp_continuousOn hfc,
    fun p hp => ⟨mem_Wsub.1 (f p).2, fun h => hf0 p hp (Subtype.ext h)⟩, fun π p hp => ?_⟩
  simp only
  rw [hfe π p hp, coe_wsubRep_apply]

/-- **Özaydin's existence theorem for deleted products**: if `r ≥ 2` is not a prime power,
`d ≥ 1` and `N ≤ (r - 1)(d + 1)`, there is an `𝔖_r`-map from `X r N k` to `W_r^{⊕d} ∖ 0`. -/
theorem exists_srMap_X_Wne_of_not_isPrimePow_of_one_le {N : ℕ} (hr : 2 ≤ r)
    (hnp : ¬ IsPrimePow r) (hd : 1 ≤ d) (hN : N ≤ (r - 1) * (d + 1)) (k : ℕ) :
    ∃ f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (X r N k) (Wne r d) f := by
  classical
  let _ : MulAction (Equiv.Perm (Fin r)) (Fin r → Fin (N + 1)) := tupMulAction
  have hK : FreeCx (Equiv.Perm (Fin r)) (Staircase.faces r N) :=
    ⟨fun c hc => hc.1, fun c hc c' h hne => Staircase.IsFace.mono hc h hne,
      fun π c hc => Staircase.IsFace.map hc π,
      fun π c hc h => Staircase.IsFace.eq_one_of_map_eq hc h⟩
  obtain ⟨a, hac, haW, hae⟩ := exists_srMap_Wne_of_card_le hr hnp hd hK
    (fun c hc w hw π hπw => Staircase.IsFace.tupAct_eq hc hw hπw) fun c hc => by
      have h1 := Staircase.IsFace.card_add_le hc
      have h2 : (r - 1) * (d + 1) = (r - 1) * d + (r - 1) := by ring
      omega
  exact exists_srMap_X_of_staircase (by omega) k hac haW fun π p hp => hae π p hp

/-- **Özaydin's existence theorem for deleted products**, sphere form: if `r ≥ 2` is not a
prime power, `d ≥ 1` and `N ≤ (r - 1)(d + 1)`, there is an `𝔖_r`-map from `X r N k` to
`S(W_r^{⊕d})`. -/
theorem exists_srMap_X_SW_of_not_isPrimePow_of_one_le {N : ℕ} (hr : 2 ≤ r)
    (hnp : ¬ IsPrimePow r) (hd : 1 ≤ d) (hN : N ≤ (r - 1) * (d + 1)) (k : ℕ) :
    ∃ f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (X r N k) (SW r d) f :=
  exists_srMap_SW_iff.2 (exists_srMap_X_Wne_of_not_isPrimePow_of_one_le hr hnp hd hN k)

end TopComb.AKS
