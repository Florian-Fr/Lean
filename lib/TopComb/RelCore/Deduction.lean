module

public import TopComb.RelCore.Main
public import TopComb.CoreLemma.Deduction
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-!
# The relative Core Lemma (RCL), linear form

A relative form of the Core Lemma (`CoreLemma/Main.lean`): some vertex images are fixed instead
of generic. C5 and C4′ (`PLGen/`) need it, since there the map is fixed on a subpolyhedron.

Fixed vertices `i ∈ α` have lifted images `y i ∈ ℝ^{d+1}`; free vertices `u ∈ σ` have lifted
images `(p u, 1)`. Carrier `j ∈ κ` has a head `H j ⊆ α` and a tail `G j ⊆ σ`; `V j = span y(H j)`
and `φ j = #H j - dim V j` (the fibre dimension of a degenerate fixed carrier). A common point `v`
of the carriers at `p` (`PosPt`) has positive coordinates on every carrier.

`relCore`: under the hypotheses
* (Disj) distinct heads with the same nonempty tail have disjoint open cones,
* (GP-fix) a block of at least two fixed carriers (empty tails) with a common positive point has
  `dim ⋂ V j + ∑ φ j + #B · d ≤ ∑ n j + 1 + d`,
* heads of carriers with a nonempty tail are independent, carriers are distinct, and
  `#H j + #G j ≤ n j + 1`, `#H j + #G j ≤ d + 1`,

for an open dense set of `p` every common positive point gives
`dim ⋂ⱼ (V j ⊔ span (p(G j), 1)) + ∑ φ j + #κ · d ≤ ∑ n j + 1 + d`.

Proof: the relative bound (`relBound`) gives the partition `𝓑`; the blocks recover `W`
(`U_𝓑 = W`), positivity forces equal tails in a block, (Disj) makes blocks with a nonempty tail
singletons, (GP-fix) bounds the blocks of fixed carriers, and the bounds add up.
-/

noncomputable section

open Finset Module Submodule

namespace TopComb

namespace RelCore

/-! ### Linear algebra -/

section Helpers

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] {α σ : Type*}

/-- Sub-blocks of an independent block are independent. -/
theorem finrank_sub_block [DecidableEq M] {X V : Submodule ℝ M} (hXV : X ≤ V) (x : σ → M)
    {A G : Finset σ} (hAG : A ⊆ G)
    (h : finrank ℝ ↥(V ⊔ span ℝ (x '' (G : Set σ))) = finrank ℝ V + #G) :
    finrank ℝ ↥(X ⊔ span ℝ (x '' (A : Set σ))) = finrank ℝ X + #A := by
  classical
  refine le_antisymm (finrank_sup_span_le _ _ _) ?_
  set P := X ⊔ span ℝ (x '' (A : Set σ))
  set Q := V ⊔ span ℝ (x '' ((G \ A : Finset σ) : Set σ))
  have hPQ : V ⊔ span ℝ (x '' (G : Set σ)) ≤ P ⊔ Q := by
    refine sup_le (le_sup_of_le_right le_sup_left) ?_
    rw [span_le]
    rintro _ ⟨u, hu, rfl⟩
    by_cases huA : u ∈ A
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (subset_span ⟨u, huA, rfl⟩))
    · exact Submodule.mem_sup_right (Submodule.mem_sup_right
        (subset_span ⟨u, by simp [mem_coe.1 hu, huA], rfl⟩))
  have h1 := Submodule.finrank_mono hPQ
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have h3 : X ≤ P ⊓ Q := le_inf le_sup_left (hXV.trans le_sup_left)
  have h4 := Submodule.finrank_mono h3
  have h5 : finrank ℝ Q ≤ finrank ℝ V + #(G \ A) := finrank_sup_span_le V x (G \ A)
  have h6 := card_sdiff_add_card_eq_card hAG
  omega

omit [FiniteDimensional ℝ M] in
/-- Coefficients in an independent block are unique. -/
theorem coeff_unique [DecidableEq α] [DecidableEq σ] (y : α → M) (x : σ → M) (H : Finset α)
    (G : Finset σ)
    (hli : LinearIndependent ℝ (Sum.elim (fun i : ↥H => y i) (fun u : ↥G => x u)))
    {a a' : α → ℝ} {b b' : σ → ℝ}
    (h : ∑ i ∈ H, a i • y i + ∑ u ∈ G, b u • x u = ∑ i ∈ H, a' i • y i + ∑ u ∈ G, b' u • x u) :
    (∀ i ∈ H, a i = a' i) ∧ ∀ u ∈ G, b u = b' u := by
  have h0 := Fintype.linearIndependent_iff.1 hli
    (Sum.elim (fun i : ↥H => a i - a' i) (fun u : ↥G => b u - b' u)) (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, sub_smul]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_coe_sort H fun i => a i • y i, Finset.sum_coe_sort H fun i => a' i • y i,
        Finset.sum_coe_sort G fun u => b u • x u, Finset.sum_coe_sort G fun u => b' u • x u]
      rw [sub_add_sub_comm, h, sub_self])
  exact ⟨fun i hi => sub_eq_zero.1 (h0 (Sum.inl ⟨i, hi⟩)),
    fun u hu => sub_eq_zero.1 (h0 (Sum.inr ⟨u, hu⟩))⟩

omit [FiniteDimensional ℝ M] in
/-- An independent head and an independent block give an independent carrier. -/
theorem linearIndependent_block [DecidableEq M] (y : α → M) (x : σ → M) (H : Finset α)
    (G : Finset σ) (hH : LinearIndependent ℝ fun i : ↥H => y i)
    (hblk : finrank ℝ ↥(span ℝ (y '' (H : Set α)) ⊔ span ℝ (x '' (G : Set σ))) =
      finrank ℝ (span ℝ (y '' (H : Set α))) + #G) :
    LinearIndependent ℝ (Sum.elim (fun i : ↥H => y i) (fun u : ↥G => x u)) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Set.Sum.elim_range, span_union,
    Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hy : Set.range (fun i : ↥H => y i) = y '' (H : Set α) := by
    ext z; simp
  have hx : Set.range (fun u : ↥G => x u) = x '' (G : Set σ) := by
    ext z; simp
  rw [hy, hx, hblk]
  have := finrank_span_eq_card hH
  rw [hy, Fintype.card_coe] at this
  omega

end Helpers

/-! ### The relative Core Lemma -/

section Thm2

variable {d : ℕ} {α σ κ : Type*} [DecidableEq α] [Fintype σ] [DecidableEq σ] [Fintype κ]
  [DecidableEq κ]

/-- `V j = span y(H j)`. -/
abbrev headSp (y : α → Fin (d + 1) → ℝ) (H : κ → Finset α) (j : κ) :
    Submodule ℝ (Fin (d + 1) → ℝ) :=
  span ℝ (y '' (H j : Set α))

/-- The open cone `{∑_{i ∈ H} a i y i | a > 0}` (`{0}` for `H = ∅`). -/
def openCone (y : α → Fin (d + 1) → ℝ) (H : Finset α) : Set (Fin (d + 1) → ℝ) :=
  {w | ∃ a : α → ℝ, (∀ i ∈ H, 0 < a i) ∧ w = ∑ i ∈ H, a i • y i}

/-- The fibre dimension `#H j - dim V j` of a carrier. -/
def fib (y : α → Fin (d + 1) → ℝ) (H : κ → Finset α) (j : κ) : ℕ :=
  #(H j) - finrank ℝ (headSp y H j)

/-- `v` has positive coordinates on every carrier at `p`. -/
def PosPt (y : α → Fin (d + 1) → ℝ) (H : κ → Finset α) (G : κ → Finset σ)
    (p : σ → Fin d → ℝ) (v : Fin (d + 1) → ℝ) : Prop :=
  ∀ j, ∃ a : α → ℝ, ∃ b : σ → ℝ, (∀ i ∈ H j, 0 < a i) ∧ (∀ u ∈ G j, 0 < b u) ∧
    v = ∑ i ∈ H j, a i • y i + ∑ u ∈ G j, b u • liftP p u

omit [DecidableEq α] [Fintype κ] [DecidableEq κ] in
theorem finrank_headSp_le (y : α → Fin (d + 1) → ℝ) (H : κ → Finset α) (j : κ) :
    finrank ℝ (headSp y H j) ≤ #(H j) := by
  classical
  exact finrank_span_image_le y (H j)

/-- **RCL, linear form, at a minimal point**, general form: the head spans need only
satisfy `dim V j + #G j ≤ d + 1`, and (GP-fix) is needed only at the given common point `v`. -/
theorem relCore_at_gen [Nonempty κ] (y : α → Fin (d + 1) → ℝ) (H : κ → Finset α)
    (G : κ → Finset σ) (hdim : ∀ j, finrank ℝ (headSp y H j) + #(G j) ≤ d + 1)
    (p : σ → Fin d → ℝ) (hp : IsMinPt (headSp y H) G p) (n : κ → ℕ)
    (hcell : ∀ j, #(H j) + #(G j) ≤ n j + 1)
    (hind : ∀ j, (G j).Nonempty → LinearIndependent ℝ fun i : ↥(H j) => y i)
    (hinj : ∀ j j', H j = H j' → G j = G j' → j = j')
    (hdisj : ∀ j j', G j = G j' → (G j).Nonempty → H j ≠ H j' →
      Disjoint (openCone y (H j)) (openCone y (H j')))
    (v : Fin (d + 1) → ℝ) (hv : PosPt y H G p v)
    (hfix : ∀ B : Finset κ, 2 ≤ #B → (∀ j ∈ B, G j = ∅) → (∀ j ∈ B, v ∈ openCone y (H j)) →
      finrank ℝ ↥(capV (headSp y H) B) + ∑ j ∈ B, fib y H j + #B * d ≤ ∑ j ∈ B, n j + 1 + d) :
    finrank ℝ ↥(relW (headSp y H) G p) + ∑ j, fib y H j + Fintype.card κ * d ≤
      ∑ j, n j + 1 + d := by
  classical
  obtain ⟨𝓑, hne, hpd, hcov, hmin⟩ := relBound_of_isMinPt (headSp y H) G hdim
  have hblk := hp.1
  have hbound := hmin p hp
  set V := headSp y H with hVdef
  set x : σ → Fin (d + 1) → ℝ := liftP p with hxdef
  -- the blocks of the partition recover `W`
  let U : Finset κ → Submodule ℝ (Fin (d + 1) → ℝ) := fun B =>
    capV V B ⊔ span ℝ (x '' (capG G B : Set σ))
  have hU : ∀ B ∈ 𝓑, finrank ℝ (U B) = cfun V G B := fun B hB => by
    obtain ⟨j, hj⟩ := hne B hB
    exact finrank_sub_block (capV_le V hj) x (capG_le G hj) (hblk j)
  have hUW : (⨅ B ∈ 𝓑, U B) ≤ relW V G p := by
    refine le_iInf fun j => ?_
    obtain ⟨B, hB, hjB⟩ := hcov j
    exact (biInf_le _ hB).trans (sup_le_sup (capV_le V hjB)
      (span_mono (Set.image_mono (coe_subset.2 (capG_le G hjB)))))
  have hlow : ∑ B ∈ 𝓑, cfun V G B + (d + 1) ≤ finrank ℝ ↥(⨅ B ∈ 𝓑, U B) + #𝓑 * (d + 1) := by
    have := CoreLemma.sum_finrank_le_finrank_iInf (D := d + 1) 𝓑 U
    rwa [sum_congr rfl hU] at this
  have hWU : relW V G p ≤ ⨅ B ∈ 𝓑, U B :=
    (Submodule.eq_of_le_of_finrank_le hUW (by omega)).ge
  -- `v ∈ W`
  have hvW : v ∈ relW V G p := by
    refine (mem_iInf _).2 fun j => ?_
    obtain ⟨a, b, -, -, rfl⟩ := hv j
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)
    · exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (subset_span ⟨u, hu, rfl⟩)
  -- in a block, tails are equal and the head part is a common positive point
  have hclaim : ∀ B ∈ 𝓑, ∃ w, (capG G B = ∅ → w = v) ∧
      ∀ j ∈ B, G j = capG G B ∧ w ∈ openCone y (H j) := by
    intro B hB
    have hvU : v ∈ U B := (mem_iInf _).1 ((mem_iInf _).1 (hWU hvW) B) hB
    obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.1 hvU
    obtain ⟨γ, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 hz
    subst hwz
    refine ⟨w, fun h0 => by rw [h0, sum_empty, add_zero], fun j hj => ?_⟩
    have hcj := capG_le G hj
    rcases (G j).eq_empty_or_nonempty with hG0 | hGne
    · have hc0 : capG G B = ∅ := Finset.subset_empty.1 (hG0 ▸ hcj)
      refine ⟨by rw [hG0, hc0], ?_⟩
      obtain ⟨a, b, ha, -, hvab⟩ := hv j
      rw [hc0, sum_empty, add_zero, hG0, sum_empty, add_zero] at hvab
      exact ⟨a, ha, hvab⟩
    · have hli := linearIndependent_block y x (H j) (G j) (hind j hGne) (hblk j)
      obtain ⟨α', hα'⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1
        (capV_le V hj hw)
      obtain ⟨a, b, ha, hb, hvab⟩ := hv j
      have hz' : ∑ u ∈ capG G B, γ u • x u =
          ∑ u ∈ G j, (if u ∈ capG G B then γ u else 0) • x u := by
        have hfilt : (G j).filter (· ∈ capG G B) = capG G B := by
          ext u
          simp only [mem_filter]
          exact ⟨fun hu => hu.2, fun hu => ⟨hcj hu, hu⟩⟩
        simp_rw [ite_smul, zero_smul]
        rw [← sum_filter, hfilt]
      rw [← hα', hz'] at hvab
      obtain ⟨hca, hcb⟩ := coeff_unique y x (H j) (G j) hli hvab.symm
      have hsub : G j ⊆ capG G B := by
        intro u hu
        by_contra hnot
        have := hcb u hu
        simp only [hnot, ↓reduceIte] at this
        exact (hb u hu).ne' this
      refine ⟨le_antisymm hsub hcj, α', fun i hi => (hca i hi) ▸ ha i hi, ?_⟩
      exact hα'.symm
  -- the bound on each block
  have hblock : ∀ B ∈ 𝓑,
      cfun V G B + ∑ j ∈ B, fib y H j + #B * d ≤ ∑ j ∈ B, n j + 1 + d := by
    intro B hB
    obtain ⟨w, hwv, hw⟩ := hclaim B hB
    by_cases hcard : #B ≤ 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hcard (hne B hB).card_pos)
      have hcV : capV V {j} = V j := by simp [capV]
      have hcG : capG G {j} = G j := by simp [capG]
      have hc : cfun V G {j} = finrank ℝ (V j) + #(G j) := by unfold cfun; rw [hcV, hcG]
      have hf : fib y H j = #(H j) - finrank ℝ (V j) := rfl
      rw [hc, sum_singleton, sum_singleton, card_singleton, one_mul, hf]
      have h1 : finrank ℝ (V j) ≤ #(H j) := finrank_headSp_le y H j
      have := hcell j
      omega
    · have hcard2 : 2 ≤ #B := by omega
      have hc0 : capG G B = ∅ := by
        by_contra hc
        obtain ⟨j, hj, j', hj', hjj'⟩ := Finset.one_lt_card.1 (by omega : 1 < #B)
        have hGj := (hw j hj).1
        have hGj' := (hw j' hj').1
        have hH : H j ≠ H j' := fun h => hjj' (hinj j j' h (hGj.trans hGj'.symm))
        exact Set.disjoint_left.1 (hdisj j j' (hGj.trans hGj'.symm)
          (hGj ▸ Finset.nonempty_iff_ne_empty.2 hc) hH) (hw j hj).2 (hw j' hj').2
      have hG0 : ∀ j ∈ B, G j = ∅ := fun j hj => (hw j hj).1.trans hc0
      have := hfix B hcard2 hG0 fun j hj => hwv hc0 ▸ (hw j hj).2
      simp only [cfun, hc0, card_empty, add_zero]
      exact this
  -- summing over the partition
  have hsum := Finset.sum_le_sum hblock
  have hcardκ : Fintype.card κ = ∑ B ∈ 𝓑, #B := by
    have := CoreLemma.sum_partition 𝓑 hpd hcov fun _ => 1
    simpa using this
  have e1 : ∑ B ∈ 𝓑, (∑ j ∈ B, n j + 1 + d) = ∑ j, n j + #𝓑 * (d + 1) := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      ← CoreLemma.sum_partition 𝓑 hpd hcov n]
    ring
  have e2 : ∑ B ∈ 𝓑, (cfun V G B + ∑ j ∈ B, fib y H j + #B * d) =
      ∑ B ∈ 𝓑, cfun V G B + ∑ j, fib y H j + Fintype.card κ * d := by
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← CoreLemma.sum_partition 𝓑 hpd hcov,
      hcardκ]
  rw [e1, e2] at hsum
  linarith [hsum, hbound]

/-- **RCL, linear form, at a minimal point.** -/
theorem relCore_at [Nonempty κ] (y : α → Fin (d + 1) → ℝ) (H : κ → Finset α) (G : κ → Finset σ)
    (hsmall : ∀ j, #(H j) + #(G j) ≤ d + 1) :
    ∀ p, IsMinPt (headSp y H) G p → ∀ n : κ → ℕ,
      (∀ j, #(H j) + #(G j) ≤ n j + 1) →
      (∀ j, (G j).Nonempty → LinearIndependent ℝ fun i : ↥(H j) => y i) →
      (∀ j j', H j = H j' → G j = G j' → j = j') →
      (∀ j j', G j = G j' → (G j).Nonempty → H j ≠ H j' →
        Disjoint (openCone y (H j)) (openCone y (H j'))) →
      (∀ B : Finset κ, 2 ≤ #B → (∀ j ∈ B, G j = ∅) →
        (∃ w, ∀ j ∈ B, w ∈ openCone y (H j)) →
        finrank ℝ ↥(capV (headSp y H) B) + ∑ j ∈ B, fib y H j + #B * d ≤
          ∑ j ∈ B, n j + 1 + d) →
      ∀ v, PosPt y H G p v →
        finrank ℝ ↥(relW (headSp y H) G p) + ∑ j, fib y H j + Fintype.card κ * d ≤
          ∑ j, n j + 1 + d := by
  intro p hp n hcell hind hinj hdisj hfix v hv
  have hdim : ∀ j, finrank ℝ (headSp y H j) + #(G j) ≤ d + 1 := fun j => by
    have := finrank_headSp_le y H j; have := hsmall j; omega
  exact relCore_at_gen y H G hdim p hp n hcell hind hinj hdisj v hv
    fun B hB hG0 hv' => hfix B hB hG0 ⟨v, hv'⟩

/-- **RCL, linear form.** -/
theorem relCore [Nonempty κ] (y : α → Fin (d + 1) → ℝ) (H : κ → Finset α) (G : κ → Finset σ)
    (hsmall : ∀ j, #(H j) + #(G j) ≤ d + 1) :
    ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧ ∀ p ∈ O, ∀ n : κ → ℕ,
      (∀ j, #(H j) + #(G j) ≤ n j + 1) →
      (∀ j, (G j).Nonempty → LinearIndependent ℝ fun i : ↥(H j) => y i) →
      (∀ j j', H j = H j' → G j = G j' → j = j') →
      (∀ j j', G j = G j' → (G j).Nonempty → H j ≠ H j' →
        Disjoint (openCone y (H j)) (openCone y (H j'))) →
      (∀ B : Finset κ, 2 ≤ #B → (∀ j ∈ B, G j = ∅) →
        (∃ w, ∀ j ∈ B, w ∈ openCone y (H j)) →
        finrank ℝ ↥(capV (headSp y H) B) + ∑ j ∈ B, fib y H j + #B * d ≤
          ∑ j ∈ B, n j + 1 + d) →
      ∀ v, PosPt y H G p v →
        finrank ℝ ↥(relW (headSp y H) G p) + ∑ j, fib y H j + Fintype.card κ * d ≤
          ∑ j, n j + 1 + d := by
  have hdim : ∀ j, finrank ℝ (headSp y H j) + #(G j) ≤ d + 1 := fun j => by
    have := finrank_headSp_le y H j; have := hsmall j; omega
  obtain ⟨O, hO, hOd, hmin⟩ := exists_open_dense_isMinPt (headSp y H) G hdim
  exact ⟨O, hO, hOd, fun p hp => relCore_at y H G hsmall p (hmin p hp)⟩

end Thm2

end RelCore

end TopComb
