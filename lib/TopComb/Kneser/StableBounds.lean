module

public import TopComb.Kneser.AlmostDefect
public import TopComb.Kneser.Product
public import TopComb.Kneser.UniformDefect
public import TopComb.Kneser.Schrijver
public import TopComb.Tverberg.HellMatching

/-!
# Stable-family colorability bounds

Theorem 4.2 of arXiv:1710.09434 bounds the chromatic number of the cyclically `2`-stable
members by the ordinary defect of the original family. For prime powers, the proof uses the
stretched moment curve and the matching-constrained Tverberg theorem with the single forbidden
edge joining the endpoints of the linear order.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- The prime-power case of Theorem 4.2 of arXiv:1710.09434, using Hell's theorem with one
forbidden edge and the almost stable topological-defect witness. -/
theorem not_familyColorable_stable_of_colorabilityDefect_primePow {r n c : ℕ}
    (hpp : IsPrimePow r) (hr : 3 ≤ r) {F : Set (Finset (Fin n))} (hF : ∅ ∉ F)
    (hc : (r - 1) * c < colorabilityDefect r F) :
    ¬ FamilyColorable r c {σ | σ ∈ F ∧ IsStable 2 σ} := by
  classical
  intro hcolor
  by_cases hn2 : 2 ≤ n
  · obtain ⟨N, d, hn, f, hw, hf, hno⟩ :=
      tcdWitness_almost_colorabilityDefect (r := r) (by omega) hF
    let e := Fin.castLEEmb hn
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have h' := congrArg Fin.val h
      dsimp [a, b] at h'
      omega
    let P : Finset (Fin (N + 1)) := {e a, e b}
    have hP : P.card = 2 := by simp [P, e.injective.ne hab]
    let L : Cx N := (Cx.full N).avoid {P}
    let G := liftFamily hn {σ | σ ∈ F ∧ IsAlmostStable σ}
    have hN : (r - 1) * ((d + c) + 1) ≤ N := by
      have heq : (r - 1) * ((d + c) + 1) =
          (r - 1) * c + (r - 1) * (d + 1) := by ring
      omega
    have hTv : TverbergCx r (d + c) L := tverbergCx_avoidEdge hpp hr hN P hP
    have hkg : KGColorable r c (L.avoid G) L := by
      refine familyColorable_minNonfaces_avoid (hcolor.map e) ?_
      rintro σ ⟨-, hσ⟩ τ ⟨υ, ⟨hυ, hυa⟩, rfl⟩ hυσ
      refine ⟨υ.map e, ⟨υ, ⟨hυ, ?_⟩, rfl⟩, hυσ⟩
      apply hυa.isStable_two
      intro i hi j hj hi0 hjlast
      have hia : i = a := Fin.ext (by simpa [a] using hi0)
      have hjb : j = b := Fin.ext (by dsimp [b]; omega)
      apply hσ P (Set.mem_singleton P)
      exact insert_subset_iff.mpr ⟨hυσ (mem_map_of_mem e (hia ▸ hi)),
        singleton_subset_iff.mpr (hυσ (mem_map_of_mem e (hjb ▸ hj)))⟩
    have hsub : (L.avoid G).faces ⊆ (Cx.ofMissing G).faces :=
      Cx.avoid_mono (Cx.faces_subset_full L)
    obtain ⟨σ, hσ, hd, hm⟩ := exists_tverberg_of_kgColorable (Cx.avoid_faces_subset L G)
      hTv hkg f (hf.mono (Cx.space_mono hsub))
    exact hno σ (fun i => hsub (hσ i)) hd hm
  · apply not_familyColorable_of_colorabilityDefect_primePow hpp hF hc
    refine hcolor.mono fun σ hσ => ⟨hσ, ?_⟩
    intro i _ j _ hij
    have hi := i.isLt
    have hj := j.isLt
    exact False.elim (hij (Fin.ext (by omega)))

/-- Theorem 4.2 of arXiv:1710.09434: the stable-family colorability-defect bound for every
`r ≥ 3`, by the product reduction from prime powers. -/
theorem not_familyColorable_stable_of_colorabilityDefect {r n c : ℕ} (hr : 3 ≤ r)
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F)
    (hc : (r - 1) * c < colorabilityDefect r F) :
    ¬ FamilyColorable r c {σ | σ ∈ F ∧ IsStable 2 σ} := by
  induction r using Nat.strong_induction_on generalizing n c with
  | ind r ih =>
    by_cases hpp : IsPrimePow r
    · exact not_familyColorable_stable_of_colorabilityDefect_primePow hpp hr hF hc
    obtain ⟨p, hpr, hp, hplt⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ r)
      (fun hprime => hpp hprime.isPrimePow)
    obtain ⟨q, hpq⟩ := hpr
    have hq : 2 ≤ q := by
      have hq0 : q ≠ 0 := by intro h; simp [h] at hpq; omega
      have hq1 : q ≠ 1 := by intro h; simp [h] at hpq; omega
      omega
    have hqlt : q < r := by nlinarith
    by_cases hq3 : 3 ≤ q
    · rw [hpq] at hc ⊢
      exact not_familyColorable_stable_mul hp hq hF
        (fun m G hG hGc => ih q hqlt hq3 hG hGc) hc
    · have hp3 : 3 ≤ p := by
        by_contra h
        have hp2 : p = 2 := by omega
        have hq2 : q = 2 := by omega
        have hr4 : r = 4 := by simpa [hp2, hq2] using hpq
        apply hpp
        rw [hr4]
        simpa using Nat.prime_two.isPrimePow.pow (k := 2) (by decide)
      have hqp : r = q * p := hpq.trans (Nat.mul_comm p q)
      rw [hqp] at hc ⊢
      exact not_familyColorable_stable_mul hq hp hF
        (fun m G hG hGc => ih p hplt hp3 hG hGc) hc

/-- The chromatic-number form of Theorem 4.2 of arXiv:1710.09434. -/
theorem colorabilityDefect_le_familyChromatic_stable {r n : ℕ} (hr : 3 ≤ r)
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F) :
    colorabilityDefect r F ≤ (r - 1) * familyChromatic r {σ | σ ∈ F ∧ IsStable 2 σ} := by
  by_contra h
  exact not_familyColorable_stable_of_colorabilityDefect hr hF (Nat.lt_of_not_ge h)
    (familyColorable_familyChromatic (by omega) (fun h => hF h.1))

/-- Theorem 3.6 of arXiv:1710.09434: cyclically `2`-stable Kneser hypergraphs have the
Alon–Frankl–Lovász chromatic number for every `r ≥ 2`. -/
theorem familyChromatic_two_stable_kSets {r n k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hn : r * k ≤ n) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsStable 2 σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) := by
  refine familyChromatic_eq_of_subset_kSets hr hk hn (fun _ h => h.1) ?_
  intro c hc hcolor
  by_cases hr2 : r = 2
  · subst r
    apply not_familyColorable_two_stable hk hn
    exact hcolor.mono_colors (by omega)
  · have hF : ∅ ∉ kSets n k := by simp only [mem_kSets, card_empty]; omega
    exact not_familyColorable_stable_of_colorabilityDefect (by omega) hF
      (by rwa [colorabilityDefect_kSets r n hk]) hcolor

end TopComb
