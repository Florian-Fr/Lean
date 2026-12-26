module

public import TopComb.Leray.Intersection
public import TopComb.MonomialIdeals.Squarefree

/-!
# Regularity and projective dimension of monomial ideals

The Castelnuovo–Mumford regularity of a multigraded module over the polynomial ring `S = k[x_v]` is
the largest `|a| - i` with `β_{i,a} ≠ 0`, and the projective dimension is the largest `i` with
`β_{i,a} ≠ 0` for some `a`. Both are defined here through the Betti numbers, as elements of `ℕ∞`,
and the value for the zero module is `0`.

* `TopComb.MonomialIdeals.regularity`, `TopComb.MonomialIdeals.projDim`.
* `TopComb.MonomialIdeals.regularity_idealPiece`, `TopComb.MonomialIdeals.projDim_ringQuotPiece`:
  `reg I = reg S / I + 1` and `pd S / I = pd I + 1` for a monomial ideal `I ≠ 0, S`.
* `TopComb.MonomialIdeals.regularity_faceRing`: **the regularity of the face ring `k[K]` is the
  Leray number of `K` over `k`**.
* `TopComb.MonomialIdeals.regularity_sup_le`, `TopComb.MonomialIdeals.regularity_inf_le`: **the
  theorem of Kalai and Meshulam**: `reg S / (I + J) ≤ reg S / I + reg S / J` and
  `reg S / (I ∩ J) ≤ reg S / I + reg S / J + 1` for squarefree monomial ideals `I` and `J`.

The last three results are due to G. Kalai and R. Meshulam, *Intersections of Leray complexes and
regularity of monomial ideals*, J. Combin. Theory Ser. A 113 (2006).
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.SetChain TopComb.FaceRing TopComb.Leray

namespace TopComb.MonomialIdeals

variable {ι : Type*} {k : Type*} [Field k] [Fintype ι] [LinearOrder ι]

/-! ### Definitions -/

section Defs

variable {M : Type*} [AddCommGroup M] [Module (MvPolynomial ι k) M] [Module k M]
  [IsScalarTower k (MvPolynomial ι k) M]

/-- The **Castelnuovo–Mumford regularity** of a multigraded module: the supremum of `|a| - i` over
the nonzero Betti numbers `β_{i,a}`. See `le_degree_of_bettiNumber_ne_zero` for the difference of
natural numbers. The value is `0` for the module `0`. -/
def regularity (𝓜 : (ι →₀ ℕ) → Submodule k M) : ℕ∞ :=
  ⨆ (i : ℕ) (a : ι →₀ ℕ) (_ : bettiNumber 𝓜 i a ≠ 0), ((a.degree - i : ℕ) : ℕ∞)

/-- The **projective dimension** of a multigraded module, defined through the Betti numbers: the
supremum of the `i` with a nonzero Betti number `β_{i,a}`. The value is `0` for the module `0`. -/
def projDim (𝓜 : (ι →₀ ℕ) → Submodule k M) : ℕ∞ :=
  ⨆ (i : ℕ) (a : ι →₀ ℕ) (_ : bettiNumber 𝓜 i a ≠ 0), (i : ℕ∞)

variable {𝓜 : (ι →₀ ℕ) → Submodule k M}

theorem regularity_le_iff {r : ℕ∞} :
    regularity 𝓜 ≤ r ↔ ∀ i a, bettiNumber 𝓜 i a ≠ 0 → ((a.degree - i : ℕ) : ℕ∞) ≤ r := by
  simp only [regularity, iSup_le_iff]

theorem projDim_le_iff {r : ℕ∞} :
    projDim 𝓜 ≤ r ↔ ∀ i a, bettiNumber 𝓜 i a ≠ 0 → (i : ℕ∞) ≤ r := by
  simp only [projDim, iSup_le_iff]

theorem le_regularity {i : ℕ} {a : ι →₀ ℕ} (h : bettiNumber 𝓜 i a ≠ 0) :
    ((a.degree - i : ℕ) : ℕ∞) ≤ regularity 𝓜 := regularity_le_iff.mp le_rfl i a h

theorem le_projDim {i : ℕ} {a : ι →₀ ℕ} (h : bettiNumber 𝓜 i a ≠ 0) :
    (i : ℕ∞) ≤ projDim 𝓜 := projDim_le_iff.mp le_rfl i a h

/-- If `β_{i,a} ≠ 0`, then `|a| ≥ i`. -/
theorem le_degree_of_bettiNumber_ne_zero {i : ℕ} {a : ι →₀ ℕ} (h : bettiNumber 𝓜 i a ≠ 0) :
    i ≤ a.degree := by
  by_contra! hlt
  refine h ?_
  suffices h : torPiece 𝓜 i a = ⊥ by rw [bettiNumber, h, finrank_bot]
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz0 : z = 0 := by
    refine Subtype.ext (funext fun τ => ?_)
    by_cases h1 : faceExp τ ≤ a
    · refine z.2.1 τ fun h2 => ?_
      have h3 := Finsupp.degree_mono h1
      rw [degree_faceExp] at h3
      omega
    · exact (hz τ).2 h1
  rw [hz0, map_zero]
  exact Submodule.zero_mem _

theorem bettiNumber_eq_zero_of_subsingleton [Subsingleton M] (i : ℕ) (a : ι →₀ ℕ) :
    bettiNumber 𝓜 i a = 0 := by
  suffices h : torPiece 𝓜 i a = ⊥ by rw [bettiNumber, h, finrank_bot]
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz0 : z = 0 := Subtype.ext (funext fun τ => Subsingleton.elim _ _)
  rw [hz0, map_zero]
  exact Submodule.zero_mem _

theorem regularity_of_subsingleton [Subsingleton M] : regularity 𝓜 = 0 :=
  nonpos_iff_eq_zero.mp (regularity_le_iff.mpr fun i a h =>
    absurd (bettiNumber_eq_zero_of_subsingleton i a) h)

end Defs

/-! ### Ideals and quotients -/

section Ideals

variable {I : Ideal (MvPolynomial ι k)}

/-- A monomial ideal that is not zero has a minimal generator. -/
theorem exists_bettiNumber_zero_ne_zero (hI : IsMonomialIdeal I) (hI0 : I ≠ ⊥) :
    ∃ a, bettiNumber (idealPiece I) 0 a ≠ 0 := by
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  obtain ⟨m, hm⟩ := support_nonempty.mpr hp0
  obtain ⟨a, -, ha⟩ := exists_minimal_le_of_wellFoundedLT
    (fun b : ι →₀ ℕ => monomial b (1 : k) ∈ I) m (hI p hp m hm)
  exact ⟨a, (bettiNumber_idealPiece_zero_ne_zero_iff hI).mpr ha⟩

/-- `reg I = reg S / I + 1` for a monomial ideal `I ≠ 0, S`. -/
theorem regularity_idealPiece (hI : IsMonomialIdeal I) (hI0 : I ≠ ⊥) (hI1 : I ≠ ⊤) :
    regularity (idealPiece I) = regularity (ringQuotPiece I) + 1 := by
  refine le_antisymm (regularity_le_iff.mpr fun i a h => ?_) ?_
  · rw [← bettiNumber_ringQuotPiece_succ hI hI1] at h
    refine le_trans ?_ (add_le_add_left (le_regularity h) 1)
    have := le_degree_of_bettiNumber_ne_zero h
    norm_cast
    omega
  · by_cases htop : regularity (idealPiece I) = ⊤
    · rw [htop]; exact le_top
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
    have h1 : 1 ≤ r := by
      obtain ⟨a, ha⟩ := exists_bettiNumber_zero_ne_zero hI hI0
      have h2 := le_regularity ha
      rw [← hr, Nat.cast_le] at h2
      rcases Nat.eq_zero_or_pos a.degree with h3 | h3
      · rw [Finsupp.degree_eq_zero_iff] at h3
        subst h3
        exact absurd ((Ideal.eq_top_iff_one I).mpr
          ((bettiNumber_idealPiece_zero_ne_zero_iff hI).mp ha).prop) hI1
      · omega
    have h2 : regularity (ringQuotPiece I) ≤ ((r - 1 : ℕ) : ℕ∞) := by
      refine regularity_le_iff.mpr fun i a h => ?_
      rcases i with _ | i
      · have : a = 0 := by_contra fun h0 => h (bettiNumber_ringQuotPiece_zero I h0)
        subst this
        simp
      · rw [bettiNumber_ringQuotPiece_succ hI hI1] at h
        have := le_regularity h
        rw [← hr, Nat.cast_le] at this
        rw [Nat.cast_le]
        omega
    rw [← hr]
    refine (add_le_add_left h2 1).trans ?_
    norm_cast
    omega

/-- `pd S / I = pd I + 1` for a monomial ideal `I ≠ 0, S`. -/
theorem projDim_ringQuotPiece (hI : IsMonomialIdeal I) (hI0 : I ≠ ⊥) (hI1 : I ≠ ⊤) :
    projDim (ringQuotPiece I) = projDim (idealPiece I) + 1 := by
  refine le_antisymm (projDim_le_iff.mpr fun i a h => ?_) ?_
  · rcases i with _ | i
    · exact zero_le
    · rw [bettiNumber_ringQuotPiece_succ hI hI1] at h
      push_cast
      exact add_le_add_left (le_projDim h) 1
  · by_cases htop : projDim (ringQuotPiece I) = ⊤
    · rw [htop]; exact le_top
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
    have h1 : ∀ i a, bettiNumber (idealPiece I) i a ≠ 0 → i + 1 ≤ r := fun i a h => by
      rw [← bettiNumber_ringQuotPiece_succ hI hI1] at h
      have := le_projDim h
      rwa [← hr, Nat.cast_le] at this
    obtain ⟨a, ha⟩ := exists_bettiNumber_zero_ne_zero hI hI0
    have h2 := h1 0 a ha
    have h3 : projDim (idealPiece I) ≤ ((r - 1 : ℕ) : ℕ∞) := projDim_le_iff.mpr fun i a h => by
      have := h1 i a h
      rw [Nat.cast_le]
      omega
    rw [← hr]
    refine (add_le_add_left h3 1).trans ?_
    norm_cast
    omega

end Ideals

/-! ### Face rings -/

omit [Fintype ι] [LinearOrder ι] in
theorem isLowerSet_augFaces (K : PreAbstractSimplicialComplex ι) : IsLowerSet (augFaces K) :=
  fun s t hts hs => augFaces_down s hs t hts

/-- **The regularity of a face ring is a Leray number** (Kalai and Meshulam). The regularity of the
face ring `k[K]` is the Leray number of `K` over `k`. -/
theorem regularity_faceRing (K : PreAbstractSimplicialComplex ι) :
    regularity (ringQuotPiece (stanleyReisnerIdeal k K.faceIdeal)) =
      lerayNumber k (augFaces K) := by
  have hB : ∀ {i : ℕ} {W : Finset ι}, i ≤ W.card →
      (bettiNumber (ringQuotPiece (stanleyReisnerIdeal k K.faceIdeal)) i (faceExp W) = 0 ↔
        Acyc k (induced (augFaces K) W) (W.card - i)) := fun {i W} hW => by
    rw [bettiNumber_faceRing K hW, finrank_homologyOfCard_eq_zero_iff]
    rfl
  refine le_antisymm (regularity_le_iff.mpr fun i a h => ?_) ?_
  · obtain ⟨W, hW, rfl⟩ : ∃ W : Finset ι, i ≤ W.card ∧ faceExp W = a := by
      by_contra! hcon
      exact h (bettiNumber_faceRing_eq_zero K hcon)
    rw [degree_faceExp]
    refine le_iInf₂ fun d hd => ?_
    rw [Nat.cast_le]
    by_contra! hlt
    exact h ((hB hW).mpr (isLeray_iff_acyc.mp hd W _ hlt))
  · by_cases htop : regularity (ringQuotPiece (stanleyReisnerIdeal k K.faceIdeal)) = ⊤
    · rw [htop]; exact le_top
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hr, lerayNumber_le_iff, isLeray_iff_acyc]
    intro W n hn
    by_cases hW : n ≤ W.card
    · have h1 := hB (i := W.card - n) (W := W) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hW] at h1
      refine h1.mp ?_
      by_contra h2
      have h3 := le_regularity h2
      rw [← hr, Nat.cast_le, degree_faceExp] at h3
      omega
    · refine fun z hz _ => ⟨0, Submodule.zero_mem _, ?_⟩
      rw [map_zero]
      ext s
      by_contra hs
      obtain ⟨hs1, hs2⟩ := (supp_iff k).mp hz s (Ne.symm hs)
      have := card_le_card hs1.2
      omega

/-! ### Squarefree monomial ideals -/

omit [Fintype ι] [LinearOrder ι]

/-- An ideal is a **squarefree monomial ideal** if it is a monomial ideal and contains with a
monomial the product of the variables that divide it. -/
def IsSquarefreeMonomialIdeal (I : Ideal (MvPolynomial ι k)) : Prop :=
  IsMonomialIdeal I ∧ ∀ m : ι →₀ ℕ, monomial m (1 : k) ∈ I →
    monomial (faceExp m.support) (1 : k) ∈ I

/-- The complex of a squarefree monomial ideal: the nonempty sets of variables whose product is not
in the ideal. -/
def idealComplex (I : Ideal (MvPolynomial ι k)) : PreAbstractSimplicialComplex ι where
  faces := {τ | τ.Nonempty ∧ monomial (faceExp τ) (1 : k) ∉ I}
  isRelLowerSet_faces := fun τ hτ => ⟨hτ.1, fun σ hσ h0 => ⟨h0, fun h =>
    hτ.2 (monomial_mem_of_le (by classical
      intro v
      rw [faceExp_apply, faceExp_apply]
      split_ifs with h1 h2 <;> first | exact absurd (hσ h1) h2 | omega) h 1)⟩⟩

variable [LinearOrder ι]

theorem isSquarefreeMonomialIdeal_faceIdeal (K : PreAbstractSimplicialComplex ι) :
    IsSquarefreeMonomialIdeal (stanleyReisnerIdeal k K.faceIdeal) :=
  ⟨isMonomialIdeal_faceIdeal K, fun m hm => by
    rwa [monomial_mem_faceIdeal, support_faceExp, ← monomial_mem_faceIdeal (k := k)]⟩

/-- **The correspondence of Stanley and Reisner.** A proper squarefree monomial ideal is the face
ideal of its complex. -/
theorem IsSquarefreeMonomialIdeal.eq_faceIdeal {I : Ideal (MvPolynomial ι k)}
    (hI : IsSquarefreeMonomialIdeal I) (hI1 : I ≠ ⊤) :
    I = stanleyReisnerIdeal k (idealComplex I).faceIdeal := by
  ext p
  rw [hI.1.mem_iff, (isMonomialIdeal_faceIdeal _).mem_iff]
  refine forall₂_congr fun m _ => ?_
  rw [monomial_mem_faceIdeal]
  constructor
  · rintro h (h0 | h0)
    · rw [Finsupp.support_eq_empty] at h0
      subst h0
      exact hI1 ((Ideal.eq_top_iff_one I).mpr h)
    · exact h0.2 (hI.2 m h)
  · intro h
    by_contra hm
    refine h (or_iff_not_imp_left.mpr fun h0 => ⟨nonempty_iff_ne_empty.mpr h0, fun h1 => hm ?_⟩)
    refine monomial_mem_of_le (fun v => ?_) h1 1
    rw [faceExp_apply]
    split_ifs with hv
    · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    · exact Nat.zero_le _

omit [LinearOrder ι] in
theorem IsSquarefreeMonomialIdeal.sup {I J : Ideal (MvPolynomial ι k)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) :
    IsSquarefreeMonomialIdeal (I ⊔ J) :=
  ⟨hI.1.sup hJ.1, fun m hm => by
    rw [monomial_mem_sup_iff hI.1 hJ.1] at hm ⊢
    exact hm.imp (hI.2 m) (hJ.2 m)⟩

omit [LinearOrder ι] in
theorem IsSquarefreeMonomialIdeal.inf {I J : Ideal (MvPolynomial ι k)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) :
    IsSquarefreeMonomialIdeal (I ⊓ J) :=
  ⟨hI.1.inf hJ.1, fun m hm => ⟨hI.2 m hm.1, hJ.2 m hm.2⟩⟩

theorem mem_augFaces_idealComplex {I : Ideal (MvPolynomial ι k)} (hI1 : I ≠ ⊤) {τ : Finset ι} :
    τ ∈ augFaces (idealComplex I) ↔ monomial (faceExp τ) (1 : k) ∉ I := by
  rcases τ.eq_empty_or_nonempty with rfl | h
  · refine iff_of_true empty_mem_augFaces fun h => hI1 ((Ideal.eq_top_iff_one I).mpr ?_)
    have h1 : faceExp (∅ : Finset ι) = 0 := by ext v; simp [faceExp_apply]
    rwa [h1] at h
  · rw [mem_augFaces_of_nonempty h]
    exact and_iff_right h

variable [Fintype ι]

/-- The regularity of the quotient by a proper squarefree monomial ideal is the Leray number of its
complex. -/
theorem IsSquarefreeMonomialIdeal.regularity_eq {I : Ideal (MvPolynomial ι k)}
    (hI : IsSquarefreeMonomialIdeal I) (hI1 : I ≠ ⊤) :
    regularity (ringQuotPiece I) = lerayNumber k (augFaces (idealComplex I)) := by
  conv_lhs => rw [hI.eq_faceIdeal hI1]
  exact regularity_faceRing _

/-- **The theorem of Kalai and Meshulam for sums of ideals.** If `I` and `J` are squarefree monomial
ideals, then `reg S / (I + J) ≤ reg S / I + reg S / J`. -/
theorem regularity_sup_le {I J : Ideal (MvPolynomial ι k)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) : regularity (ringQuotPiece (I ⊔ J)) ≤
      regularity (ringQuotPiece I) + regularity (ringQuotPiece J) := by
  by_cases h : I ⊔ J = ⊤
  · have : Subsingleton (MvPolynomial ι k ⧸ I ⊔ J) := Submodule.Quotient.subsingleton_iff.mpr h
    rw [regularity_of_subsingleton]
    exact zero_le
  have hI1 : I ≠ ⊤ := fun h1 => h (by rw [h1, top_sup_eq])
  have hJ1 : J ≠ ⊤ := fun h1 => h (by rw [h1, sup_top_eq])
  rw [(hI.sup hJ).regularity_eq h, hI.regularity_eq hI1, hJ.regularity_eq hJ1]
  refine le_trans (le_of_eq (congrArg _ (Set.ext fun τ => ?_)))
    (lerayNumber_inter_le (isLowerSet_augFaces (idealComplex I))
      (isLowerSet_augFaces (idealComplex J)))
  rw [Set.mem_inter_iff, mem_augFaces_idealComplex h, mem_augFaces_idealComplex hI1,
    mem_augFaces_idealComplex hJ1, monomial_mem_sup_iff hI.1 hJ.1, not_or]

/-- **The theorem of Kalai and Meshulam for intersections of ideals.** If `I` and `J` are squarefree
monomial ideals, then `reg S / (I ∩ J) ≤ reg S / I + reg S / J + 1`. -/
theorem regularity_inf_le {I J : Ideal (MvPolynomial ι k)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) : regularity (ringQuotPiece (I ⊓ J)) ≤
      regularity (ringQuotPiece I) + regularity (ringQuotPiece J) + 1 := by
  by_cases hI1 : I = ⊤
  · subst hI1
    rw [top_inf_eq]
    exact le_add_left le_rfl |>.trans le_self_add
  by_cases hJ1 : J = ⊤
  · subst hJ1
    rw [inf_top_eq]
    exact le_self_add.trans le_self_add
  have h : I ⊓ J ≠ ⊤ := fun h => hI1 (eq_top_iff.mpr (h ▸ inf_le_left))
  rw [(hI.inf hJ).regularity_eq h, hI.regularity_eq hI1, hJ.regularity_eq hJ1]
  refine le_trans (le_of_eq (congrArg _ (Set.ext fun τ => ?_)))
    (lerayNumber_union_le (isLowerSet_augFaces (idealComplex I))
      (isLowerSet_augFaces (idealComplex J)))
  rw [Set.mem_union, mem_augFaces_idealComplex h, mem_augFaces_idealComplex hI1,
    mem_augFaces_idealComplex hJ1, Submodule.mem_inf, not_and_or]

end TopComb.MonomialIdeals
