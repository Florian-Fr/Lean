module

public import ZeroSumRamsey.Defs
public import TopComb.TopObstruction.Ozaydin
public import Mathlib.GroupTheory.Sylow

/-!
# Remark 3.4 for groups whose order is not a prime power

Let `G` be a group of order `n`, and `H` the complete `n`-uniform hypergraph on `[2n − 1]`, so
that `B(H) = (Δ_{2n−2})^{*n}_Δ`. Remark 3.4 states that there is a continuous `G`-equivariant map
`B(H) → ℂ^⊥[G] ∖ 0` whenever `G` is neither elementary abelian nor `ℤ/4` (Sarkaria, Remark 2.9 of
the cited paper), while every linear one has a zero (Theorem 2.3, `theorem_2_3`).

`remark_3_4` proves the existence for every group whose order `n ≥ 2` is not a prime power, by
Özaydin's existence theorem in the top dimension
(`TopComb.TopObstruction.exists_equivariant_ne_zero_of_sylow_fixed`, Theorem 3.3 of
arXiv:1605.05141). The deleted join is the realization of the complex `djFaces G N` on the vertex
set `G × [N]` whose faces meet each column `G × {v}` at most once; `G` acts freely on it by left
multiplication on the first factor, and its faces have at most `N = 2n − 1 = dim ℂ^⊥[G] + 1`
vertices. For every prime `p`, a Sylow `p`-subgroup `P` is proper, since `n` is not a power of
`p`, and fixes the nonzero vector `n · 1_P − |P|` of `ℂ^⊥[G]`.

* `DJVertex G N`: the vertex set `G × [N]` with the action of `G` on the first factor.
* `cPerpCLE`: the representation `ℂ^⊥[G]` by continuous linear equivalences.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

section Remark34

variable {G : Type}

/-- The vertex set `G × [N]` of the deleted join `(Δ_{N−1})^{*G}_Δ`, with `G` acting by left
multiplication on the first factor. -/
def DJVertex (G : Type) (N : ℕ) : Type := G × Fin N

instance [Fintype G] {N : ℕ} : Fintype (DJVertex G N) := inferInstanceAs (Fintype (G × Fin N))

instance [DecidableEq G] {N : ℕ} : DecidableEq (DJVertex G N) :=
  inferInstanceAs (DecidableEq (G × Fin N))

instance [Group G] {N : ℕ} : MulAction G (DJVertex G N) where
  smul g u := ((g * u.1 : G), (u.2 : Fin N))
  one_smul u := by
    change ((1 * u.1 : G), u.2) = u
    rw [one_mul]
    exact rfl
  mul_smul g h u := by
    change ((g * h * u.1 : G), u.2) = ((g * (h * u.1) : G), u.2)
    rw [mul_assoc]

theorem djVertex_smul_fst [Group G] {N : ℕ} (g : G) (u : DJVertex G N) :
    ((g • u : DJVertex G N) : G × Fin N).1 = g * (u : G × Fin N).1 := rfl

theorem djVertex_smul_snd [Group G] {N : ℕ} (g : G) (u : DJVertex G N) :
    ((g • u : DJVertex G N) : G × Fin N).2 = (u : G × Fin N).2 := rfl

variable (G) in
/-- The faces of the deleted join: the nonempty sets of vertices with distinct second
coordinates. -/
def djFaces (N : ℕ) : Set (Finset (DJVertex G N)) :=
  {c | c.Nonempty ∧ ∀ a ∈ c, ∀ b ∈ c, (a : G × Fin N).2 = (b : G × Fin N).2 → a = b}

theorem freeCx_djFaces [Group G] (N : ℕ) : AKS.FreeCx G (djFaces G N) := by
  refine ⟨fun c hc => hc.1, fun c hc c' hsub hne => ⟨hne, fun a ha b hb h =>
    hc.2 a (hsub ha) b (hsub hb) h⟩, fun π c hc => ⟨?_, fun a ha b hb h => ?_⟩,
    fun π c hc h => ?_⟩
  · obtain ⟨u, hu⟩ := hc.1
    exact ⟨π • u, AKS.mem_fAct.mpr (by simpa using hu)⟩
  · have := hc.2 _ (AKS.mem_fAct.mp ha) _ (AKS.mem_fAct.mp hb) h
    simpa using congrArg (π • ·) this
  · obtain ⟨u, hu⟩ := hc.1
    have hπu : π • u ∈ c := by
      rw [← h]
      exact AKS.mem_fAct.mpr (by simpa using hu)
    have heq := hc.2 _ hπu _ hu rfl
    have h1 := congrArg (fun w : DJVertex G N => (w : G × Fin N).1) heq
    simpa [djVertex_smul_fst] using h1

theorem djFaces_transversal [Group G] (N : ℕ) :
    ∀ c ∈ djFaces G N, ∀ u ∈ c, ∀ g : G, g • u ∈ c → g • u = u :=
  fun _ hc _ hu _ hgu => hc.2 _ hgu _ hu rfl

theorem card_le_of_mem_djFaces {N : ℕ} {c : Finset (DJVertex G N)} (hc : c ∈ djFaces G N) :
    c.card ≤ N := by
  have := Finset.card_le_card_of_injOn (fun u : DJVertex G N => (u : G × Fin N).2)
    (t := (univ : Finset (Fin N))) (fun _ _ => mem_coe.mpr (mem_univ _))
    (fun a ha b hb h => hc.2 a ha b hb h)
  simpa using this

variable [Group G] [Fintype G]

variable (G) in
/-- `ℂ^⊥[G]` as a representation by continuous linear equivalences. -/
def cPerpCLE : G →* (cPerp G ≃L[ℝ] cPerp G) where
  toFun g :=
    { toLinearEquiv :=
        { toFun := cPerpRep G g
          invFun := cPerpRep G g⁻¹
          left_inv := fun z => by
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
          right_inv := fun z => by
            rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
          map_add' := map_add _
          map_smul' := map_smul _ }
      continuous_toFun := (cPerpRep G g).continuous_of_finiteDimensional
      continuous_invFun := (cPerpRep G g⁻¹).continuous_of_finiteDimensional }
  map_one' := ContinuousLinearEquiv.ext <| funext fun z => Subtype.ext <| funext fun h => by
    change partShift (1 : G) (z : G → ℂ) h = (z : G → ℂ) h
    simp
  map_mul' g g' := ContinuousLinearEquiv.ext <| funext fun z => Subtype.ext <| funext fun h => by
    change partShift (g * g') (z : G → ℂ) h = partShift g (partShift g' (z : G → ℂ)) h
    simp [mul_assoc]

@[simp] theorem cPerpCLE_apply (g : G) (z : cPerp G) : cPerpCLE G g z = cPerpRep G g z := rfl

/-- A proper subgroup `P` of `G` fixes the nonzero vector `|G| · 1_P − |P|` of `ℂ^⊥[G]`. -/
theorem exists_fixed_cPerp_of_ne_top {P : Subgroup G} [DecidablePred (· ∈ P)] (hP : P ≠ ⊤) :
    ∃ w : cPerp G, w ≠ 0 ∧ ∀ g ∈ P, cPerpCLE G g w = w := by
  obtain ⟨h₀, hh₀⟩ : ∃ h, h ∉ P := by
    by_contra hall
    push Not at hall
    exact hP (eq_top_iff.mpr fun h _ => hall h)
  let w : G → ℂ := fun h => (Fintype.card G : ℂ) * (if h ∈ P then 1 else 0) -
    ((univ.filter (· ∈ P)).card : ℂ)
  have hw : w ∈ cPerp G := by
    rw [mem_cPerp]
    simp only [w, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul]
    ring
  refine ⟨⟨w, hw⟩, fun h0 => ?_, fun g hg => Subtype.ext (funext fun h => ?_)⟩
  · have := congrFun (congrArg Subtype.val h0) h₀
    simp only [w, hh₀, ite_false, mul_zero, zero_sub, ZeroMemClass.coe_zero, Pi.zero_apply,
      neg_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at this
    exact Finset.eq_empty_iff_forall_notMem.mp this 1 (by simp [P.one_mem])
  · simp only [cPerpCLE_apply, cPerpRep_apply, partShift_apply, w]
    congr 2
    exact if_congr ⟨fun h1 => by simpa using P.mul_mem hg h1,
      fun h1 => P.mul_mem (P.inv_mem hg) h1⟩ rfl rfl

/-- In a group whose order is not a prime power, every Sylow subgroup is proper. -/
theorem sylow_ne_top_of_not_isPrimePow [Nontrivial G] (hG : ¬ IsPrimePow (Fintype.card G))
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) : (P : Subgroup G) ≠ ⊤ := by
  intro htop
  obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
  have hcard : Fintype.card G = p ^ k := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top (G := G), ← htop, hk]
  apply hG
  rw [hcard]
  refine (Fact.out : p.Prime).isPrimePow.pow (fun hk0 => ?_)
  rw [hk0, pow_zero, Fintype.card_eq_one_iff] at hcard
  obtain ⟨x, hx⟩ := hcard
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact hab ((hx a).trans (hx b).symm)

/-- **Remark 3.4** for the groups whose order is not a prime power. Let `G` be a group of order
`n ≥ 2`, `n` not a prime power. Then there is a continuous `G`-equivariant map
`(Δ_{2n−2})^{*n}_Δ → ℂ^⊥[G]` without zeros, the printed `B(H) → ℂ^⊥[G]` for the complete
`n`-uniform hypergraph `H` on `[2n − 1]`; radial projection gives a `G`-map to
`S(ℂ^⊥[G]) ≅ S^{2n−3}`. By Theorem 2.3 (`theorem_2_3`) every linear such map has a zero. -/
theorem remark_3_4 [Nontrivial G] (hG : ¬ IsPrimePow (Fintype.card G)) :
    ∃ f : (G → Fin (2 * Fintype.card G - 1) → ℝ) → cPerp G,
      ContinuousOn f (groupDeletedJoin G (Fin (2 * Fintype.card G - 1))) ∧
      (∀ x ∈ groupDeletedJoin G (Fin (2 * Fintype.card G - 1)), f x ≠ 0) ∧
      ∀ g, ∀ x ∈ groupDeletedJoin G (Fin (2 * Fintype.card G - 1)),
        f (partShift g x) = cPerpRep G g (f x) := by
  classical
  set N := 2 * Fintype.card G - 1 with hN
  have hn : 2 ≤ Fintype.card G := Fintype.one_lt_card
  have hfin : Module.finrank ℝ (cPerp G) = 2 * Fintype.card G - 2 := finrank_cPerp
  obtain ⟨f, hfc, hf0, hfe⟩ := TopObstruction.exists_equivariant_ne_zero_of_sylow_fixed
    (U := DJVertex G N) (V := cPerp G) (by omega) (cPerpCLE G) (freeCx_djFaces N)
    (djFaces_transversal N) (fun c hc => by have := card_le_of_mem_djFaces hc; omega)
    fun p hp => by
      have := Fact.mk hp
      let P : Sylow p G := default
      obtain ⟨w, hw0, hw⟩ := exists_fixed_cPerp_of_ne_top (sylow_ne_top_of_not_isPrimePow hG P)
      exact ⟨P, P.not_dvd_index, w, hw0, hw⟩
  -- the deleted join in join coordinates is the realization of `djFaces G N`
  let Φ : (G → Fin N → ℝ) →L[ℝ] (DJVertex G N → ℝ) :=
    { toFun := fun x u => x (u : G × Fin N).1 (u : G × Fin N).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_pi fun u => (continuous_apply _).comp (continuous_apply _) }
  have hΦ : ∀ x ∈ groupDeletedJoin G (Fin N), Φ x ∈ Realization (djFaces G N) := by
    intro x hx
    have hsum : ∑ u : DJVertex G N, Φ x u = 1 := by
      rw [← hx.2.1]
      exact Fintype.sum_prod_type (fun u : G × Fin N => x u.1 u.2)
    refine ⟨fun u => hx.1 _ _, hsum, ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ one_ne_zero)
      exact ⟨u, by simpa [supp] using hu⟩
    · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      change a2 = b2 at hab
      subst hab
      by_cases h12 : a1 = b1
      · rw [h12]
      · have ha' : a2 ∈ supp (x a1) := by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ha
        have hb' : a2 ∈ supp (x b1) := by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hb
        exact absurd hb' (Finset.disjoint_left.mp (hx.2.2 a1 b1 h12) ha')
  refine ⟨fun x => f (Φ x), hfc.comp Φ.continuous.continuousOn hΦ,
    fun x hx => hf0 _ (hΦ x hx), fun g x hx => ?_⟩
  have := hfe g (Φ x) (hΦ x hx)
  rw [cPerpCLE_apply] at this
  rw [← this]
  rfl

end Remark34

end ZeroSumRamsey
