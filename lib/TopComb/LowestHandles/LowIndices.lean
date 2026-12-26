/-
The proof of `exists_cancellation` follows in part the theorem `middle_target` of
qinz1yang/differential-geometry at revision 260d78bde1734eea2c25ed8b015c254d680f481f, file
`Topology/Morse/Handle/Middle/Cancellation.lean`.
Copyright 2026 The DifferentialGeometry contributors. Released under the Apache License 2.0; see
`lib/Vendor/DifferentialGeometry/LICENSE` and `NOTICE`. The change: only one homology group of the
strip relative to its lower end is assumed to vanish.
-/
module

public import TopComb.LowestHandles.Separation

/-!
# Elimination of the critical points of low index

Let the strip `W = f⁻¹[a, b]` of dimension `n ≥ 6` and both its ends be simply connected, and let
`H_j(W, f⁻¹(a)) = 0` for all `j < ℓ`. Then `f` can be modified inside the strip so that all its
critical points have an index `≥ ℓ`.

* `TopComb.LowestHandles.exists_count_eq`: the matrix of the intersection numbers of the points of
  the indices `j` and `j + 1` is surjective, if `j` is the lowest index and the group in degree `j`
  vanishes;
* `TopComb.LowestHandles.exists_cancellation`: a point of the lowest index can be cancelled;
* `TopComb.LowestHandles.exists_index_ge`: all points of index `< ℓ` can be cancelled.
-/

@[expose] public section

noncomputable section

open Set Filter CategoryTheory Limits DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Homology DifferentialGeometry.Topology.Morse
  DifferentialGeometry.Topology.Morse.Handle.Middle.Homology

open scoped Manifold ContDiff

namespace TopComb.LowestHandles

/-- A difference of two integral combinations. -/
theorem sum_sub_sum_zsmul {G : Type*} [AddCommGroup G] {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (c : κ → ι → ℤ) (u : ι → ℤ) (x : ι → G) :
    ∑ i ∈ s, (∑ j ∈ t, c j i - u i) • x i =
      ∑ i ∈ s, ∑ j ∈ t, c j i • x i - ∑ i ∈ s, u i • x i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, Finset.sum_smul]

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M] {f g : M → ℝ} {a b d : ℝ} {ℓ : ℕ}

/-- **Surjectivity of the intersection matrix** at the lowest index `ℓ`, if the homology of the
strip relative to the lower end vanishes in the single degree `ℓ`. -/
theorem exists_count_eq (hf : MorseStrip I f a b) (B₀ : BlockConfig I f a b ℓ)
    (htr₀ : B₀.transverse) (hℓ : 2 ≤ ℓ)
    (hH : IsZero (relativeHomologyPair (f ⁻¹' Icc a b) (f ⁻¹' {a}) ℓ)) (u : M → ℤ) :
    ∃ v : M → ℤ, ∀ p ∈ B₀.lowerIndexCriticalPoints,
      ∑ q ∈ B₀.upperIndexCriticalPoints, B₀.count p q * v q = u p := by
  obtain ⟨B, t, -, -, haα, ht, htb, hhigh, htop, hP, hQ, hdat⟩ := exists_top_level hf B₀ (by omega)
  have htr : B.transverse := by
    intro p hp q hq
    rw [hP] at hp
    rw [hQ] at hq
    exact (hdat p hp q hq).1.2 (htr₀ p hp q hq)
  suffices h : ∃ v : M → ℤ, ∀ p ∈ B.lowerIndexCriticalPoints,
      ∑ q ∈ B.upperIndexCriticalPoints, B.count p q * v q = u p by
    obtain ⟨v, hv⟩ := h
    refine ⟨v, fun p hp => ?_⟩
    rw [← hv p (hP ▸ hp), hQ]
    exact Finset.sum_congr rfl fun q hq => by rw [(hdat p hp q hq).2]
  have hB1 := B.hαc
  have hB2 := B.hcβ
  have hB3 := B.hε
  have hac : a < B.c := by linarith
  have hAc : f ⁻¹' {a} ⊆ f ⁻¹' Icc a B.c := by
    rintro y rfl; exact ⟨le_rfl, hac.le⟩
  have hct : f ⁻¹' Icc a B.c ⊆ f ⁻¹' Icc a t := preimage_mono (Icc_subset_Icc_right (by linarith))
  have htW : f ⁻¹' Icc a t ⊆ f ⁻¹' Icc a b := preimage_mono (Icc_subset_Icc_right htb.le)
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨gP, hgP, -⟩ := exists_disc_generator k (by omega)
  obtain ⟨gQ, hgQ, hgS⟩ := exists_disc_generator (k + 1) (by omega)
  obtain ⟨s, -, hsum⟩ := B.sphereClass_eq_sum hf htr (by omega) haα (boundaryGen gQ) hgS gP hgP
  -- The combination of the discs with the coefficients `u` is a boundary.
  obtain ⟨z, hz⟩ := tripleBoundary_exact hAc (hct.trans htW) (k + 1)
    (∑ p ∈ B.lowerIndexCriticalPoints, u p • discClass (f ⁻¹' Icc a B.c) (f ⁻¹' {a})
      (B.D.leftDiscMap p (k + 1) B.ε a) gP) ((ModuleCat.subsingleton_of_isZero hH).elim _ _)
  obtain ⟨z₁, rfl⟩ := exists_inclPair_of_isZero hct htW htop z
  rw [← inclPair_tripleBoundary_eq (subset_refl _) (subset_refl _) htW, inclPair_self] at hz
  obtain ⟨v, rfl⟩ := (upper_basis hf B ht htb.le hhigh gQ hgQ).1 z₁
  refine ⟨fun q => s * v q, fun p hp => ?_⟩
  have hbd : ∀ q ∈ B.upperIndexCriticalPoints, tripleBoundary (f ⁻¹' {a}) (f ⁻¹' Icc a B.c)
      (f ⁻¹' Icc a t) (k + 1) (v q • discClass (f ⁻¹' Icc a t) (f ⁻¹' Icc a B.c)
        (B.D.leftDiscMap q (k + 1 + 1) B.ε B.c) gQ) =
      ∑ p ∈ B.lowerIndexCriticalPoints, (v q * (s * B.count p q)) •
        discClass (f ⁻¹' Icc a B.c) (f ⁻¹' {a}) (B.D.leftDiscMap p (k + 1) B.ε a) gP := by
    intro q hq
    rw [map_zsmul, tripleBoundary_upper hf B _ (by omega) ht htb.le hhigh hq gQ, hsum q hq,
      zsmul_sum_zsmul]
  rw [map_sum, Finset.sum_congr rfl hbd, Finset.sum_comm] at hz
  have hdiff := (lower_basis hf B haα (by omega) gP hgP).2
    (fun p => ∑ q ∈ B.upperIndexCriticalPoints, v q * (s * B.count p q) - u p) (by
      rw [sum_sub_sum_zsmul _ _ (fun q p => v q * (s * B.count p q)), hz, sub_self]) p hp
  rw [← sub_eq_zero, ← hdiff]
  congr 1
  exact Finset.sum_congr rfl fun q _ => by ring

/-- **Cancellation of a point of the lowest index.** Let `ℓ` be the lowest index of the critical
points of the strip, `x₀` a critical point of index `ℓ`, and let the homology of the strip relative
to the lower end vanish in degree `ℓ`. If all indices lie between `2` and `n - 2`, then `f` can be
modified inside the strip to a function whose critical points are critical points of `f` of the same
index and do not contain `x₀`. -/
theorem exists_cancellation (h6 : 6 ≤ n) (hf : MorseStrip I f a b)
    (hidx : ∀ x, f x ∈ Ioo a b → IsCriticalPointAt I f x →
      2 ≤ morseIndex I f x ∧ morseIndex I f x + 2 ≤ n)
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    (hmin : ∀ x, f x ∈ Ioo a b → IsCriticalPointAt I f x → ℓ ≤ morseIndex I f x)
    (hH : IsZero (relativeHomologyPair (f ⁻¹' Icc a b) (f ⁻¹' {a}) ℓ))
    {x₀ : M} (hx₀ : f x₀ ∈ Ioo a b) (hcx₀ : IsCriticalPointAt I f x₀)
    (hx₀ℓ : morseIndex I f x₀ = ℓ) :
    ∃ g : M → ℝ, ModifiedWithin f a b g ∧ MorseStrip I g a b ∧
      (∀ x, g x ∈ Ioo a b → IsCriticalPointAt I g x →
        x ≠ x₀ ∧ IsCriticalPointAt I f x ∧ morseIndex I g x = morseIndex I f x) := by
  classical
  have hℓ : 2 ≤ ℓ := by rw [← hx₀ℓ]; exact (hidx x₀ hx₀ hcx₀).1
  obtain ⟨f₁, hmod₁, hf₁, hsame₁, ⟨B₀⟩⟩ := exists_blockConfig I hf hmin
  obtain ⟨B₁, -, hB₁tr, -⟩ := B₀.exists_transverse hf₁
  have hx₀P : x₀ ∈ B₁.lowerIndexCriticalPoints := by
    rw [B₁.mem_lowerIndexCriticalPoints, B₁.hcrit]
    exact ⟨(crit_iff_of_modified hmod₁ hsame₁ x₀).2 ⟨hx₀, hcx₀⟩,
      (hsame₁.2 x₀ hx₀ hcx₀).trans hx₀ℓ⟩
  obtain ⟨v, hv⟩ := exists_count_eq hf₁ B₁ hB₁tr hℓ
    (by rw [hmod₁.preimage_singleton_left, hmod₁.preimage_Icc]; exact hH)
    (fun p => if p = x₀ then 1 else 0)
  have hgcd : ∑ q ∈ B₁.upperIndexCriticalPoints, B₁.count x₀ q * v q = 1 := by
    simpa using hv x₀ hx₀P
  have hidx' : ∀ {h : M → ℝ}, ModifiedWithin f a b h → sameCritIn I f h a b →
      ∀ B : BlockConfig I h a b ℓ, ∀ x ∈ B.crit, morseIndex I h x + 2 ≤ n := by
    intro h hmod hsame B x hx
    obtain ⟨hx1, hc1⟩ := (B.hcrit x).1 hx
    obtain ⟨hxf, hcf, heq⟩ := hsame.crit_of hmod hx1 hc1
    rw [heq]
    exact (hidx x hxf hcf).2
  obtain ⟨q', hq'⟩ : B₁.upperIndexCriticalPoints.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hgcd
    exact zero_ne_one hgcd
  have hℓn : ℓ + 3 ≤ n := by
    obtain ⟨hq'c, hq'i⟩ := B₁.mem_upperIndexCriticalPoints.1 hq'
    have := hidx' hmod₁ hsame₁ B₁ q' hq'c
    omega
  obtain ⟨f₂, hmod₂, hf₂, hsame₂, B₂, -, hB₂P, hB₂Q, hB₂tr, q, hqQ, hcount₂⟩ :=
    B₁.exists_unit_count hf₁ hB₁tr hℓ hℓn
      (by rw [hmod₁.preimage_singleton_left]; infer_instance) hx₀P ⟨v, hgcd⟩
  have hmod₁₂ := hmod₁.trans hmod₂
  have hsame₁₂ := hsame₁.trans hmod₁ hsame₂
  have hx₀P₂ : x₀ ∈ B₂.lowerIndexCriticalPoints := hB₂P ▸ hx₀P
  have hqQ₂ : q ∈ B₂.upperIndexCriticalPoints := hB₂Q ▸ hqQ
  obtain ⟨B₃, hB₃c, hB₃tr, hB₃one⟩ := B₂.exists_single_zero h6 hf₂ hℓ hℓn
    (hidx' hmod₁₂ hsame₁₂ B₂) (by rw [hmod₁₂.preimage_singleton_left]; exact hV₀)
    (by rw [hmod₁₂.preimage_singleton_right]; exact hV₁) hx₀P₂ hqQ₂
    (hB₂tr x₀ hx₀P₂ q hqQ₂) hcount₂
  obtain ⟨f₄, hmod₄, hf₄, hsame₄, a', b', ha', hb', hreg, hpair⟩ := B₃.exists_isolated hf₂
    (by rw [B₂.lowerIndexCriticalPoints_eq_of_crit_eq hB₃c]; exact hx₀P₂)
    (by rw [B₂.upperIndexCriticalPoints_eq_of_crit_eq hB₃c]; exact hqQ₂) hB₃tr hB₃one
  obtain ⟨g, hmodg', hmodg, hg, hoff, hno⟩ :=
    exists_cancel_pair_strip_of_isCancellingPair I hf₄ ha'.le hb'.le hreg hpair
  have hmod₁₂₄ := hmod₁₂.trans hmod₄
  have hsame₁₂₄ := hsame₁₂.trans hmod₁₂ hsame₄
  refine ⟨g, hmod₁₂₄.trans hmodg, hg, fun x hx hc => ?_⟩
  have hx₄ : f₄ x ∈ Ioo a b := (Set.ext_iff.1 hmodg.preimage_Ioo x).1 hx
  have hx₄' : f₄ x ∉ Ioo a' b' := fun h => hno x (hmodg'.mapsTo h) hc
  obtain ⟨-, hiff, hidxeq⟩ := hoff x hx₄'
  have hc₄ : IsCriticalPointAt I f₄ x := hiff.1 hc
  obtain ⟨-, hcf, heq⟩ := hsame₁₂₄.crit_of hmod₁₂₄ hx₄ hc₄
  refine ⟨?_, hcf, (hidxeq hc₄).trans heq⟩
  rintro rfl
  exact hx₄' ((hpair.2.1 x).1 (mem_pair_left x q)).1

/-- **Elimination of the low indices.** Let the strip `f⁻¹[a, b]` of dimension `n ≥ 6` and both its
ends be simply connected, and let the homology of the strip relative to the lower end vanish in all
degrees `< ℓ`. Then `f` can be modified inside the strip to a Morse function on the strip whose
critical points have an index `≥ ℓ`. -/
theorem exists_index_ge (h6 : 6 ≤ n) (hf : MorseStrip I f a b)
    (hW : SimplyConnectedSpace (f ⁻¹' Icc a b))
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    (hH : ∀ j < ℓ, IsZero (relativeHomologyPair (f ⁻¹' Icc a b) (f ⁻¹' {a}) j)) :
    ∃ g : M → ℝ, ModifiedWithin f a b g ∧ MorseStrip I g a b ∧
      ∀ x, g x ∈ Ioo a b → IsCriticalPointAt I g x → ℓ ≤ morseIndex I g x := by
  classical
  -- First all indices are moved between `2` and `n - 2`.
  obtain ⟨g₂, hg₂, hM₂, hsi₂, -, -⟩ := exists_selfIndexing I hf
  obtain ⟨g₃, hg₃, hM₃, hsi₃, hidx₃⟩ := exists_no_extremal_index I hM₂ hsi₂
    (by rw [hg₂.preimage_Icc]; infer_instance)
    (by rw [hg₂.preimage_singleton_left]; exact IsSimplyConnected.nonempty hV₀)
    (by rw [hg₂.preimage_singleton_right]; exact IsSimplyConnected.nonempty hV₁)
  have h₃ := hg₂.trans hg₃
  obtain ⟨g₄, hg₄, hM₄, -, hidx₄⟩ := exists_index_in_middle I (by omega) hM₃ hsi₃ hidx₃
    (by rw [h₃.preimage_Icc]; exact hW) (by rw [h₃.preimage_singleton_left]; exact hV₀)
    (by rw [h₃.preimage_singleton_right]; exact hV₁)
  have h₄ := h₃.trans hg₄
  suffices key : ∀ N : ℕ, ∀ h : M → ℝ, ModifiedWithin f a b h → MorseStrip I h a b →
      (∀ x, h x ∈ Ioo a b → IsCriticalPointAt I h x →
        2 ≤ morseIndex I h x ∧ morseIndex I h x + 2 ≤ n) →
      {x | (h x ∈ Ioo a b ∧ IsCriticalPointAt I h x) ∧ morseIndex I h x < ℓ}.ncard = N →
      ∃ g : M → ℝ, ModifiedWithin h a b g ∧ MorseStrip I g a b ∧
        ∀ x, g x ∈ Ioo a b → IsCriticalPointAt I g x → ℓ ≤ morseIndex I g x by
    obtain ⟨g, k1, k2, k3⟩ := key _ g₄ h₄ hM₄ hidx₄ rfl
    exact ⟨g, h₄.trans k1, k2, k3⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro h hmod hh hidx hN
  by_cases hlow : ∃ j, ∃ x, (h x ∈ Ioo a b ∧ IsCriticalPointAt I h x) ∧ morseIndex I h x = j ∧ j < ℓ
  swap
  · refine ⟨h, ModifiedWithin.refl h a b, hh, fun x hx hxc => ?_⟩
    by_contra hcon
    exact hlow ⟨_, x, ⟨hx, hxc⟩, rfl, not_le.1 hcon⟩
  obtain ⟨x₀, ⟨hx₀, hcx₀⟩, hx₀j, hjℓ⟩ := Nat.find_spec hlow
  have hmin : ∀ x, h x ∈ Ioo a b → IsCriticalPointAt I h x → Nat.find hlow ≤ morseIndex I h x := by
    intro x hx hxc
    by_contra hcon
    exact Nat.find_min hlow (not_le.1 hcon) ⟨x, ⟨hx, hxc⟩, rfl, (not_le.1 hcon).trans hjℓ⟩
  obtain ⟨h₁, k1, k2, k3⟩ := exists_cancellation h6 hh hidx
    (by rw [hmod.preimage_singleton_left]; exact hV₀)
    (by rw [hmod.preimage_singleton_right]; exact hV₁) hmin
    (by rw [hmod.preimage_singleton_left, hmod.preimage_Icc]; exact hH _ hjℓ) hx₀ hcx₀ hx₀j
  have hIoo : ∀ x, h₁ x ∈ Ioo a b ↔ h x ∈ Ioo a b := fun x => Set.ext_iff.1 k1.preimage_Ioo x
  obtain ⟨g, j1, j2, j3⟩ := ih _ (by
      rw [← hN]
      refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun hsub => ?_⟩ ?_
      · obtain ⟨-, h2, h3⟩ := k3 x hx.1.1 hx.1.2
        exact ⟨⟨(hIoo x).1 hx.1.1, h2⟩, h3 ▸ hx.2⟩
      · have := hsub (show x₀ ∈ _ from ⟨⟨hx₀, hcx₀⟩, hx₀j ▸ hjℓ⟩)
        exact (k3 x₀ this.1.1 this.1.2).1 rfl
      · exact hh.finite_critical.subset fun x hx => ⟨Ioo_subset_Icc_self hx.1.1, hx.1.2⟩)
    h₁ (hmod.trans k1) k2 (fun x hx hxc => by
      obtain ⟨-, h2, h3⟩ := k3 x hx hxc
      rw [h3]
      exact hidx x ((hIoo x).1 hx) h2) rfl
  exact ⟨g, k1.trans j1, j2, j3⟩

end TopComb.LowestHandles
