module

public import TopComb.TopObstruction.BubbleDegree

@[expose] public section

/-!
# Cancelling the obstruction cochain with bubbles

Step 3 of the proof of Özaydin's theorem in arXiv:1605.05141, §3.2, completed. Let `y` be generic
equivariant vertex values (`exists_generic`) and `e` an equivariant alternating cochain on ordered
faces with `m + 1` vertices whose coboundary is the obstruction cochain of `linMap y` on the ordered
top faces. On every face `τ` with `m + 1` vertices put `|e (enum τ)|` bubbles, with the
transposition if `e (enum τ)` and `det_b (y ∘ enum τ)` have opposite signs; the vertices of the
transposition and the direction of the centres are transported from orbit representatives, so the
family is invariant. Then the map with bubbles is continuous, equivariant, has no zeros on faces
with at most `m + 1` vertices, and its obstruction cochain vanishes on every ordered top face
(`exists_map_obs_eq_zero`).
-/

noncomputable section

open Finset Filter Topology TauCeti

namespace TopComb.TopObstruction

private theorem exists_pos_le_of_fintype {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ > 0, ∀ i, δ ≤ f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · exact ⟨univ.inf' univ_nonempty f, (Finset.lt_inf'_iff _).2 fun i _ => hf i,
      fun i => Finset.inf'_le _ (mem_univ i)⟩

private theorem exists_perm_of_forall_exists {U : Type*} {k : ℕ} {z z' : Fin k → U}
    (hz' : Function.Injective z') (h : ∀ i, ∃ j, z j = z' i) :
    ∃ π : Equiv.Perm (Fin k), z' = z ∘ π := by
  choose f hf using h
  have hinj : Function.Injective f := fun i i' hii => hz' (by rw [← hf i, ← hf i', hii])
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), ?_⟩
  funext i
  simp [hf]

private theorem natAbs_mul_flip (E S : ℤ) (hS : S = 1 ∨ S = -1) :
    (E.natAbs : ℤ) * ((if decide (E * S < 0) then -1 else 1) * S) = E := by
  simp only [decide_eq_true_eq]
  rcases le_or_gt 0 E with hE | hE
  · rw [Int.natAbs_of_nonneg hE]
    rcases hS with rfl | rfl <;> split_ifs <;> nlinarith
  · rw [Int.ofNat_natAbs_of_nonpos hE.le]
    rcases hS with rfl | rfl <;> split_ifs <;> nlinarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V) {U : Type*} [Fintype U] [DecidableEq U]

/-- A combination with nonnegative weights summing to `1` of linearly independent vectors is
not zero. -/
theorem linMap_ne_zero {y : U → V} {p : U → ℝ} (hp1 : ∑ u, p u = 1)
    (hli : ∀ w : Fin (supp p).card → U, Function.Injective w → (∀ i, w i ∈ supp p) →
      LinearIndependent ℝ fun i => y (w i)) :
    linMap y p ≠ 0 := by
  intro h0
  set s := supp p with hs
  let w : Fin s.card → U := fun i => s.equivFin.symm i
  have hw : Function.Injective w := fun i i' h => s.equivFin.symm.injective (Subtype.ext h)
  have hli' := hli w hw fun i => (s.equivFin.symm i).2
  have hoff : ∀ u ∈ univ, u ∉ s → p u = 0 := fun u _ hu => by
    simpa [hs, supp] using hu
  have hsum : ∀ f : U → V, ∑ i, f (w i) = ∑ u, (if u ∈ s then f u else 0) := by
    intro f
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, univ_inter, ← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv s.equivFin.symm _ _ fun i => rfl
  have h0' : ∑ u, p u • y u = 0 := h0
  have hcomb : ∑ i, p (w i) • y (w i) = 0 := by
    rw [hsum (fun u => p u • y u)]
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) h0'
    split_ifs with hu
    · rfl
    · rw [hoff u (mem_univ u) hu, zero_smul]
  have hz := Fintype.linearIndependent_iff.1 hli' _ hcomb
  have : ∑ u, p u = 0 := by
    rw [← Finset.sum_subset (subset_univ s) hoff]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := hz (s.equivFin ⟨u, hu⟩)
    simpa [w] using this
  rw [hp1] at this
  exact one_ne_zero this

variable [FiniteDimensional ℝ V] {G : Type*} [Group G] [MulAction G U]

/-- **Cancelling the obstruction cochain.** -/
theorem exists_map_obs_eq_zero (hm : 1 ≤ m) (ρ : G →* (V ≃L[ℝ] V)) {K : Set (Finset U)}
    (hK : AKS.FreeCx G K) {y : U → V} (hy : ∀ (g : G) u, y (g • u) = ρ g (y u))
    (hlin : ∀ c ∈ K, ∀ (k : ℕ) (x : Fin k → U), k ≤ m + 1 → Function.Injective x →
      (∀ i, x i ∈ c) → LinearIndependent ℝ fun i => y (x i))
    (haff : ∀ c ∈ K, ∀ x : Fin (m + 2) → U, Function.Injective x → (∀ i, x i ∈ c) →
      hdet b (fun i => y (x i)) ≠ 0)
    {e : (Fin (m + 1) → U) → ℤ} (he : IsEqv ⊤ (chiDet ρ) e) (hea : IsAlt e)
    (hce : ∀ x : Fin (m + 2) → U, FaceTuple K x → cobdry e x = obsTerm b K y x) :
    ∃ Φ : (U → ℝ) → V, Continuous Φ ∧
      (∀ p ∈ Realization K, (supp p).card ≤ m + 1 → Φ p ≠ 0) ∧
      (∀ (g : G) p, Φ (AKS.pAct g p) = ρ g (Φ p)) ∧
      ∀ x : Fin (m + 2) → U, FaceTuple K x → obs b Φ x = 0 := by
  classical
  rcases isEmpty_or_nonempty U with hU | hU
  · refine ⟨linMap y, continuous_linMap y, fun p hp _ => ?_, fun g p => linMap_pAct ρ hy g p,
      fun x _ => isEmptyElim (x 0)⟩
    have := hp.2.1
    simp at this
  -- the faces with `m + 1` vertices and their enumerations
  set T : Finset (Finset U) := univ.filter fun τ => τ ∈ K ∧ τ.card = m + 1 with hTdef
  have hTmem : ∀ τ, τ ∈ T ↔ τ ∈ K ∧ τ.card = m + 1 := fun τ => by simp [hTdef]
  have henum : ∀ τ : Finset U, ∃ z : Fin (m + 1) → U, τ.card = m + 1 →
      Function.Injective z ∧ ∀ u, u ∈ τ ↔ ∃ i, z i = u := by
    intro τ
    by_cases hc : τ.card = m + 1
    · refine ⟨fun i => (τ.equivFin.symm (Fin.cast hc.symm i) : U), fun _ => ⟨?_, ?_⟩⟩
      · intro i j h
        have h' := Subtype.ext h
        simpa using h'
      · intro u
        constructor
        · intro hu
          exact ⟨Fin.cast hc (τ.equivFin ⟨u, hu⟩), by simp⟩
        · rintro ⟨i, rfl⟩
          exact (τ.equivFin.symm _).2
    · exact ⟨fun _ => hU.some, fun h => absurd h hc⟩
  choose enum henum using henum
  have henum_inj : ∀ τ ∈ T, Function.Injective (enum τ) := fun τ hτ =>
    (henum τ ((hTmem τ).1 hτ).2).1
  have henum_mem : ∀ τ ∈ T, ∀ u, u ∈ τ ↔ ∃ i, enum τ i = u := fun τ hτ =>
    (henum τ ((hTmem τ).1 hτ).2).2
  -- linear independence on faces of `T`
  have hliT : ∀ τ ∈ T, ∀ z : Fin (m + 1) → U, Function.Injective z → (∀ i, z i ∈ τ) →
      LinearIndependent ℝ fun i => y (z i) := fun τ hτ z hz hzτ =>
    hlin τ ((hTmem τ).1 hτ).1 (m + 1) z le_rfl hz hzτ
  have hdetT : ∀ τ ∈ T, b.det (fun i => y (enum τ i)) ≠ 0 := fun τ hτ =>
    det_ne_zero_of_linearIndependent b (hliT τ hτ _ (henum_inj τ hτ)
      fun i => (henum_mem τ hτ _).2 ⟨i, rfl⟩)
  have hind : ∀ τ ∈ T, ∀ q : U → ℝ, (∀ u, u ∉ τ → q u = 0) → linMap y q = 0 → q = 0 := by
    intro τ hτ q hq h0
    have himg : τ = Finset.univ.image (enum τ) := by
      ext u
      rw [henum_mem τ hτ u]
      simp
    have hs : ∑ u ∈ τ, q u • y u = ∑ i, q (enum τ i) • y (enum τ i) := by
      conv_lhs => rw [himg]
      exact Finset.sum_image fun i _ j _ h => henum_inj τ hτ h
    have hcomb : ∑ i, q (enum τ i) • y (enum τ i) = 0 := by
      rw [← hs, Finset.sum_subset (subset_univ τ) fun u _ hu => by rw [hq u hu, zero_smul]]
      exact h0
    have hz := Fintype.linearIndependent_iff.1 (hliT τ hτ _ (henum_inj τ hτ)
      fun i => (henum_mem τ hτ _).2 ⟨i, rfl⟩) _ hcomb
    funext u
    by_cases hu : u ∈ τ
    · obtain ⟨i, rfl⟩ := (henum_mem τ hτ u).1 hu
      exact hz i
    · exact hq u hu
  -- the functionals `ℓ`
  have hℓex : ∀ τ, ∃ ℓ : V →ₗ[ℝ] ℝ, τ ∈ T → ∀ u ∈ τ, ℓ (y u) = 1 := by
    intro τ
    by_cases hτ : τ ∈ T
    · have hli := hliT τ hτ _ (henum_inj τ hτ) fun i => (henum_mem τ hτ _).2 ⟨i, rfl⟩
      let Bτ := basisOfLinearIndependentOfCardEqFinrank hli
        (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b, Fintype.card_fin])
      refine ⟨∑ i, Bτ.coord i, fun _ u hu => ?_⟩
      obtain ⟨i, rfl⟩ := (henum_mem τ hτ u).1 hu
      have : y (enum τ i) = Bτ i := by simp [Bτ]
      rw [this, LinearMap.sum_apply]
      simp [Finsupp.single_apply]
    · exact ⟨0, fun h => absurd h hτ⟩
  choose ℓ hℓ using hℓex
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ := exists_pos_le_of_fintype
    (fun τ : Finset U => 1 / (1 + ∑ u, |ℓ τ (y u)|))
    (fun τ => by have := Finset.sum_nonneg fun u (_ : u ∈ univ) => abs_nonneg (ℓ τ (y u))
                 positivity)
  -- the zero of `linMap y` in a top face
  have huniq : ∀ x : Fin (m + 2) → U, FaceTuple K x → ∀ z ∈ simplexInt b,
      linMap y (chart b x z) = 0 → ∀ z' ∈ simplexInt b, linMap y (chart b x z') = 0 → z = z' := by
    intro x hx z _ hz z' _ hz'
    obtain ⟨hinj, c, hc, hxc⟩ := hx
    have hY := haff c hc x hinj hxc
    rw [linMap_chart] at hz hz'
    apply bary_injective b
    exact (existsUnique_hcoord_comb b hY (hcoord b 0)).unique
      (hcoord_eq_sum b (sum_bary b z) hz).symm (hcoord_eq_sum b (sum_bary b z') hz').symm
  set δx : (Fin (m + 2) → U) → ℝ := fun x =>
    if h : FaceTuple K x ∧ ∃ z ∈ simplexInt b, linMap y (chart b x z) = 0 then
      univ.inf' univ_nonempty fun i => bary b (Classical.choose h.2) i
    else 1 with hδxdef
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ := exists_pos_le_of_fintype δx (by
    intro x
    simp only [hδxdef]
    split_ifs with h
    · exact (Finset.lt_inf'_iff _).2 fun i _ => (Classical.choose_spec h.2).1 i
    · exact one_pos)
  -- the bubbles
  obtain ⟨n, hn⟩ : ∃ n : Finset U → ℕ, ∀ τ, n τ = (e (enum τ)).natAbs := ⟨_, fun _ => rfl⟩
  obtain ⟨fl, hfl⟩ : ∃ fl : Finset U → Bool, ∀ τ, fl τ =
      decide (e (enum τ) * (SignType.sign (b.det fun i => y (enum τ i)) : ℤ) < 0) :=
    ⟨_, fun _ => rfl⟩
  have hpair : ∀ r : Finset U, ∃ a : U, ∃ a' : U, 2 ≤ r.card → a ∈ r ∧ a' ∈ r ∧ a ≠ a' := by
    intro r
    by_cases hr : 2 ≤ r.card
    · obtain ⟨a, ha, a', ha', hne⟩ := Finset.one_lt_card.1 hr
      exact ⟨a, a', fun _ => ⟨ha, ha', hne⟩⟩
    · exact ⟨hU.some, hU.some, fun h => absurd h hr⟩
  choose a₀ a₀' ha₀ using hpair
  set v₁ : Finset U → U := fun τ => AKS.sig G τ • a₀ (AKS.rep G τ) with hv₁
  set v₂ : Finset U → U := fun τ => AKS.sig G τ • a₀' (AKS.rep G τ) with hv₂
  set L : ℕ := ∑ τ ∈ T, n τ with hL
  set h : ℝ := 1 / (2 * ((L : ℝ) + 1)) with hh
  set r : ℝ := min (1 / (8 * ((m : ℝ) + 1))) (h / 16) with hr
  set ε : ℝ := min (min δ₁ δ₂) (1 / (8 * ((m : ℝ) + 1))) / 2 with hε
  set B : Bubbles U := ⟨T, n, fl, v₁, v₂, h, ε, r⟩ with hBdef
  have hrep : ∀ τ ∈ T, AKS.rep G τ ∈ K ∧ (AKS.rep G τ).card = m + 1 := by
    intro τ hτ
    rw [← fAct_sig_inv_eq_rep, AKS.card_fAct]
    exact ⟨hK.inv _ τ ((hTmem τ).1 hτ).1, ((hTmem τ).1 hτ).2⟩
  have hv_mem : ∀ τ ∈ T, v₁ τ ∈ τ ∧ v₂ τ ∈ τ ∧ v₁ τ ≠ v₂ τ := by
    intro τ hτ
    obtain ⟨h1, h2, h3⟩ := ha₀ (AKS.rep G τ) (by rw [(hrep τ hτ).2]; omega)
    have hmem : ∀ a ∈ AKS.rep G τ, AKS.sig G τ • a ∈ τ := fun a ha => by
      have := (AKS.mem_fAct (π := AKS.sig G τ) (c := AKS.rep G τ) (u := AKS.sig G τ • a)).2
        (by rwa [inv_smul_smul])
      rwa [AKS.fAct_sig_rep] at this
    exact ⟨hmem _ h1, hmem _ h2, fun h => h3 (smul_left_cancel _ h)⟩
  have hε_pos : 0 < ε := by
    have : 0 < 1 / (8 * ((m : ℝ) + 1)) := by positivity
    simp only [hε]
    positivity
  have hεδ₁ : ε < δ₁ := by
    have : min (min δ₁ δ₂) (1 / (8 * ((m : ℝ) + 1))) ≤ δ₁ :=
      (min_le_left _ _).trans (min_le_left _ _)
    simp only [hε]
    linarith
  have hεδ₂ : ε < δ₂ := by
    have : min (min δ₁ δ₂) (1 / (8 * ((m : ℝ) + 1))) ≤ δ₂ :=
      (min_le_left _ _).trans (min_le_right _ _)
    simp only [hε]
    linarith
  have hB : B.Good m := by
    refine ⟨hm, fun τ hτ => ((hTmem τ).1 hτ).2, fun τ hτ => (hv_mem τ hτ).1,
      fun τ hτ => (hv_mem τ hτ).2.1, fun τ hτ => (hv_mem τ hτ).2.2, by positivity, ?_,
      ?_, min_le_left _ _, min_le_right _ _, hε_pos, ?_⟩
    · intro τ hτ
      have hnL : (n τ : ℝ) ≤ L := by
        exact_mod_cast Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hτ
      show h * n τ ≤ 1 / 2
      rw [hh, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · show 0 < r
      have : 0 < h / 16 := by positivity
      have : 0 < 1 / (8 * ((m : ℝ) + 1)) := by positivity
      exact lt_min (by assumption) (by assumption)
    · show ε ≤ 1 / (8 * ((m : ℝ) + 1))
      have : min (min δ₁ δ₂) (1 / (8 * ((m : ℝ) + 1))) ≤ 1 / (8 * ((m : ℝ) + 1)) :=
        min_le_right _ _
      have : 0 < 1 / (8 * ((m : ℝ) + 1)) := by positivity
      simp only [hε]
      linarith
  have hℓB : ∀ τ ∈ B.T, ∃ ℓ : V →ₗ[ℝ] ℝ, (∀ u ∈ τ, ℓ (y u) = 1) ∧
      B.ε * (1 + ∑ u, |ℓ (y u)|) < 1 := by
    intro τ hτ
    refine ⟨ℓ τ, hℓ τ hτ, ?_⟩
    have hM : 0 < 1 + ∑ u, |ℓ τ (y u)| := by
      have := Finset.sum_nonneg fun u (_ : u ∈ univ) => abs_nonneg (ℓ τ (y u))
      linarith
    have h1 := hδ₂le τ
    rw [le_div_iff₀ hM] at h1
    have : B.ε * (1 + ∑ u, |ℓ τ (y u)|) < δ₂ * (1 + ∑ u, |ℓ τ (y u)|) :=
      mul_lt_mul_of_pos_right hεδ₂ hM
    linarith
  -- comparing enumerations
  have hcmp : ∀ τ ∈ T, ∀ z : Fin (m + 1) → U, Function.Injective z → (∀ i, z i ∈ τ) →
      (n τ : ℤ) * ((if fl τ then -1 else 1) * (SignType.sign (b.det fun i => y (z i)) : ℤ)) =
        e z := by
    intro τ hτ z hz hzτ
    obtain ⟨π, hπ⟩ := exists_perm_of_forall_exists hz
      fun i => (henum_mem τ hτ (z i)).1 (hzτ i)
    have hdz : b.det (fun i => y (z i)) =
        (Equiv.Perm.sign π : ℝ) * b.det fun i => y (enum τ i) := by
      rw [hπ]
      have := (b.det).map_perm (fun i => y (enum τ i)) π
      rw [Units.smul_def, zsmul_eq_mul] at this
      simpa [Function.comp_def] using this
    have hS : (SignType.sign (b.det fun i => y (enum τ i)) : ℤ) = 1 ∨
        (SignType.sign (b.det fun i => y (enum τ i)) : ℤ) = -1 := by
      rcases lt_or_gt_of_ne (hdetT τ hτ) with h | h
      · right
        rw [sign_neg h]
        rfl
      · left
        rw [sign_pos h]
        rfl
    have key := natAbs_mul_flip (e (enum τ)) _ hS
    rw [hn, hfl, hdz, show ((Equiv.Perm.sign π : ℤˣ) : ℝ) =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) from rfl, sign_units_mul, hπ, hea]
    linear_combination ((Equiv.Perm.sign π : ℤˣ) : ℤ) * key
  -- equivariance of the data
  have hTinv : ∀ (g : G) τ, AKS.fAct g τ ∈ B.T ↔ τ ∈ B.T := by
    intro g τ
    show AKS.fAct g τ ∈ T ↔ τ ∈ T
    rw [hTmem, hTmem, AKS.card_fAct]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have := hK.inv g⁻¹ _ h1
      rwa [AKS.fAct_inv_fAct] at this
    · rintro ⟨h1, h2⟩
      exact ⟨hK.inv g τ h1, h2⟩
  have hgτ : ∀ (g : G), ∀ τ ∈ T, ∃ π : Equiv.Perm (Fin (m + 1)),
      enum (AKS.fAct g τ) = (fun i => g • enum τ i) ∘ π := by
    intro g τ hτ
    have hgτT : AKS.fAct g τ ∈ T := (hTinv g τ).2 hτ
    refine exists_perm_of_forall_exists (henum_inj _ hgτT) fun i => ?_
    have hmem : enum (AKS.fAct g τ) i ∈ AKS.fAct g τ := (henum_mem _ hgτT _).2 ⟨i, rfl⟩
    rw [AKS.mem_fAct] at hmem
    obtain ⟨j, hj⟩ := (henum_mem τ hτ _).1 hmem
    exact ⟨j, by rw [hj, smul_inv_smul]⟩
  have hdetg : ∀ (g : G), ∀ τ ∈ T, ∃ π : Equiv.Perm (Fin (m + 1)),
      e (enum (AKS.fAct g τ)) = (Equiv.Perm.sign π : ℤ) * ((chiDet ρ g : ℤ) * e (enum τ)) ∧
      (SignType.sign (b.det fun i => y (enum (AKS.fAct g τ) i)) : ℤ) =
        (Equiv.Perm.sign π : ℤ) * ((chiDet ρ g : ℤ) *
          (SignType.sign (b.det fun i => y (enum τ i)) : ℤ)) := by
    intro g τ hτ
    obtain ⟨π, hπ⟩ := hgτ g τ hτ
    refine ⟨π, ?_, ?_⟩
    · rw [hπ, hea, he g (Subgroup.mem_top g)]
    · rw [hπ]
      have h1 := (b.det).map_perm (fun i => y (g • enum τ i)) π
      rw [Units.smul_def, zsmul_eq_mul] at h1
      have h2 : b.det (fun i => y (g • enum τ i)) =
          LinearMap.det ((ρ g : V →L[ℝ] V) : V →ₗ[ℝ] V) * b.det fun i => y (enum τ i) := by
        rw [← Module.Basis.det_comp]
        congr 1
        funext i
        simp [hy]
      simp only [Function.comp_def] at h1 ⊢
      rw [h1, h2, show ((Equiv.Perm.sign π : ℤˣ) : ℝ) =
        (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) from rfl, sign_units_mul, sign_mul,
        SignType.coe_mul, coe_chiDet]
  have hnB : ∀ (g : G), ∀ τ ∈ B.T, B.n (AKS.fAct g τ) = B.n τ := by
    intro g τ hτ
    obtain ⟨π, he', -⟩ := hdetg g τ hτ
    show n (AKS.fAct g τ) = n τ
    rw [hn, hn, he', Int.natAbs_mul, Int.natAbs_mul, Int.units_natAbs, Int.units_natAbs, one_mul,
      one_mul]
  have hflB : ∀ (g : G), ∀ τ ∈ B.T, B.flip (AKS.fAct g τ) = B.flip τ := by
    intro g τ hτ
    obtain ⟨π, he', hsd'⟩ := hdetg g τ hτ
    show fl (AKS.fAct g τ) = fl τ
    rw [hfl, hfl, he', hsd']
    set S := (SignType.sign (b.det fun i => y (enum τ i)) : ℤ)
    have : (Equiv.Perm.sign π : ℤ) * ((chiDet ρ g : ℤ) * e (enum τ)) *
        ((Equiv.Perm.sign π : ℤ) * ((chiDet ρ g : ℤ) * S)) = e (enum τ) * S := by
      have h1 := Int.units_coe_mul_self (Equiv.Perm.sign π)
      have h2 := Int.units_coe_mul_self (chiDet ρ g)
      linear_combination (e (enum τ) * S * (chiDet ρ g : ℤ) ^ 2) * h1 + (e (enum τ) * S) * h2
    rw [this]
  have hvB : ∀ (g : G), ∀ τ ∈ B.T, B.v₁ (AKS.fAct g τ) = g • B.v₁ τ ∧
      B.v₂ (AKS.fAct g τ) = g • B.v₂ τ := by
    intro g τ hτ
    have hτK := ((hTmem τ).1 hτ).1
    show v₁ (AKS.fAct g τ) = g • v₁ τ ∧ v₂ (AKS.fAct g τ) = g • v₂ τ
    simp only [hv₁, hv₂]
    rw [AKS.sig_fAct hK g hτK, AKS.rep_fAct, mul_smul, mul_smul]
    exact ⟨rfl, rfl⟩
  refine ⟨B.map y, B.continuous_map y, ?_, ?_, ?_⟩
  · -- no zeros on the faces with at most `m + 1` vertices
    intro p hp hcard
    refine hB.map_ne_zero hp.1 hp.2.1 hcard ?_ hind hℓB
    exact linMap_ne_zero hp.2.1 fun w hw hws =>
      hlin _ hp.2.2 _ w (by simpa using hcard) hw hws
  · intro g p
    exact B.map_pAct ρ hy hTinv hnB hflB (fun g τ hτ => (hvB g τ hτ).1)
      (fun g τ hτ => (hvB g τ hτ).2) g p
  · -- the obstruction cochain vanishes
    intro x hx
    obtain ⟨hinj, c, hc, hxc⟩ := hx
    have hY := haff c hc x hinj hxc
    have hfacet : ∀ j, facet x j ∈ B.T := fun j => by
      show facet x j ∈ T
      rw [hTmem]
      refine ⟨hK.down c hc _ (fun u hu => ?_) ⟨x (j.succAbove 0), mem_facet.2 ⟨0, rfl⟩⟩,
        card_facet hinj j⟩
      obtain ⟨l, rfl⟩ := mem_facet.1 hu
      exact hxc _
    have hzero : ∀ z ∈ simplexInt b, linMap y (chart b x z) = 0 → ∀ i, B.ε < bary b z i := by
      intro z hz hgz i
      have hh : FaceTuple K x ∧ ∃ z ∈ simplexInt b, linMap y (chart b x z) = 0 :=
        ⟨⟨hinj, c, hc, hxc⟩, z, hz, hgz⟩
      have hz' := Classical.choose_spec hh.2
      have heqz : Classical.choose hh.2 = z :=
        huniq x hh.1 _ hz'.1 hz'.2 z hz hgz
      have h1 := hδ₁le x
      simp only [hδxdef, dite_eq_left hh] at h1
      have h2 : univ.inf' univ_nonempty (fun i => bary b (Classical.choose hh.2) i) ≤
          bary b z i := by
        rw [← heqz]
        exact Finset.inf'_le _ (mem_univ i)
      show ε < bary b z i
      linarith
    have hfr : ∀ z ∈ frontier (simplexInt b), linMap y (chart b x z) ≠ 0 := by
      intro z hz
      have hzc : z ∈ closure (simplexInt b) := frontier_subset_closure hz
      obtain ⟨-, i, hi⟩ := frontier_simplexInt_subset b hz
      have hsub : supp (chart b x z) ⊆ (Finset.univ.image x).erase (x i) := by
        intro u hu
        rw [mem_supp] at hu
        by_cases h : ∃ i', x i' = u
        · obtain ⟨i', rfl⟩ := h
          refine mem_erase.2 ⟨fun h' => hu ?_, mem_image_of_mem _ (mem_univ _)⟩
          rw [h', chart_apply_of_injective b hinj, hi]
        · push Not at h
          exact absurd (chart_apply_of_forall_ne b h z) hu
      have hcard : (supp (chart b x z)).card ≤ m + 1 := by
        have := Finset.card_le_card hsub
        rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _)),
          Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this
        omega
      have hsK : supp (chart b x z) ∈ K := by
        refine hK.down c hc _ (fun u hu => ?_) (AKS.supp_nonempty_of_sum (sum_chart b x z))
        have := hsub hu
        obtain ⟨i', _, rfl⟩ := Finset.mem_image.1 (mem_of_mem_erase this)
        exact hxc i'
      exact linMap_ne_zero (sum_chart b x z) fun w hw hws => hlin _ hsK _ w hcard hw hws
    rw [obs_map_eq b hB y hinj hfacet hliT hind hℓB hY hzero hfr,
      obs_linMap b y x hY]
    have hsum : ∑ j : Fin (m + 2), (-1) ^ (j : ℕ) * ((B.n (facet x j) : ℤ) *
        ((if B.flip (facet x j) then -1 else 1) *
          (SignType.sign (b.det fun l => y (x (j.succAbove l))) : ℤ))) =
        cobdry e x := by
      unfold cobdry
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact hcmp _ (hfacet j) _ (hinj.comp Fin.succAbove_right_injective)
        fun l => mem_facet.2 ⟨l, rfl⟩
    have hft : FaceTuple K x := ⟨hinj, c, hc, hxc⟩
    rw [hsum, hce x hft, obsTerm, ite_eq_left hft, sub_self]

end TopComb.TopObstruction
