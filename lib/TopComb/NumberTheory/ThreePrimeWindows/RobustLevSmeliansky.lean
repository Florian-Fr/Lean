module

public import TopComb.NumberTheory.ThreePrimeWindows.ModularReduction
public import TopComb.AdditiveCombinatorics.KneserAdditionTheorem
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Robust Lev–Smeliansky bound (Shao–Xu, Proposition 2.2)

Let `A, B ⊆ {0, …, ℓ}` with `|A| = |B| = n ≥ 3`, `0, ℓ ∈ A`, `0 ∈ B`, such that `A ∪ B` generates
`ℤ`, and let `A +_Γ B` be `(K, s)`-regular with `K ≥ 2`. Then `|A +_Γ B| ≥ ℓ + n - 2 s` if
`ℓ < 2n - 2K - 2`, and `|A +_Γ B| ≥ (θ + 1) n - 4 s - 2 K - θ` otherwise, with `θ = (1 + √5)/2`
(`TopComb.NumberTheory.ThreePrimeWindows.card_restrictedSum_ge_of_subset_Icc`).

The proof is the one of the source: reduction modulo `ℓ`, Proposition 3.1 when the reduced
restricted sumset is not the full sumset, and Kneser's theorem in `ℤ/ℓℤ` with a case analysis on
the stabilizer `H` otherwise. In Case 3 one coset `C₀` of `H` in `(Ã + B̃) \ (B̃ + H)` is counted
with the bound of the source, and the remaining elements of `(Ã + B̃) \ (B̃ + H)` once each; this
gives the bound `|Ã| + |B̃| - |B̃ + H| - 2 s - 1` of the source without its assumption
`|Ã + B̃| ≤ 2n - 2s - 4`. The hypothesis `gcd (A ∪ B) = 1` of the source is stated as
`AddSubgroup.closure (A ∪ B) = ⊤`.

## References

* X. Shao, M. W. Xu, *A robust version of Freiman's `3k - 4` theorem and applications*,
  arXiv:1711.11060, Proposition 2.2 and Section 4.
* M. Kneser, *Abschätzungen der asymptotischen Dichte von Summenmengen*, Math. Z. 58 (1953).
-/

@[expose] public section

open Finset Pointwise

namespace TopComb.NumberTheory.ThreePrimeWindows

section Kneser

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Kneser's theorem for finite sets in a finite abelian group, with the stabilizer as a finite
set: `|A + H| + |B + H| ≤ |A + B| + |H|`. -/
theorem kneser_finset {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {H : AddSubgroup G}
    [DecidablePred (· ∈ H)] (hH : H = AddAction.stabilizer G ((A + B : Finset G) : Set G)) :
    #(A + univ.filter (· ∈ H)) + #(B + univ.filter (· ∈ H)) ≤
      #(A + B) + #(univ.filter (· ∈ H)) := by
  have hHs : (H : Set G) = ((univ.filter (· ∈ H) : Finset G) : Set G) := by
    ext x; simp
  have hK := ncard_add_stabilizer_add_ncard_add_stabilizer_le (A := (A : Set G))
    (B := (B : Set G)) A.finite_toSet B.finite_toSet (by simpa using hA) (by simpa using hB)
    (K := H) (by rw [hH, coe_add])
  have hcard : Nat.card H = #(univ.filter (· ∈ H)) := by
    rw [← Set.ncard_coe_finset, ← hHs]; exact Nat.card_coe_set_eq _
  rw [hcard, hHs, ← coe_add, ← coe_add, ← coe_add, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Set.ncard_coe_finset] at hK
  exact hK

omit [Fintype G] [DecidableEq G] in
/-- Elements of the stabilizer of `C` translate `C` into itself. -/
theorem add_mem_of_mem_stabilizer {C : Finset G} {h x : G}
    (hh : h ∈ AddAction.stabilizer G (C : Set G)) (hx : x ∈ C) : h + x ∈ C := by
  have h1 := Set.vadd_mem_vadd_set (a := h) (mem_coe.2 hx)
  rw [AddAction.mem_stabilizer_iff.1 hh] at h1
  exact mem_coe.1 h1

end Kneser

variable {ℓ : ℕ}

/-- The part of `D` reducing into the coset `π d₁ + H` has at least `|H| + |D̃| - |D̃ + H|`
elements (Shao–Xu, Case 3 of Proposition 2.2). -/
theorem card_filter_coset_ge [NeZero ℓ] (D : Finset ℤ) {d₁ : ℤ} (hd₁ : d₁ ∈ D)
    (H : AddSubgroup (ZMod ℓ)) [DecidablePred (· ∈ H)] :
    (#(univ.filter (· ∈ H)) : ℝ) + #(D.image (Int.cast : ℤ → ZMod ℓ)) -
        #(D.image (Int.cast : ℤ → ZMod ℓ) + univ.filter (· ∈ H)) ≤
      #(D.filter fun d : ℤ => ((d : ZMod ℓ) - d₁) ∈ H) := by
  set Hf : Finset (ZMod ℓ) := univ.filter (· ∈ H)
  set D' := D.image (Int.cast : ℤ → ZMod ℓ)
  set Ca := Hf.image (((d₁ : ℤ) : ZMod ℓ) + ·)
  have hCa : #Ca = #Hf := card_image_of_injective _ (add_right_injective _)
  have h1 : D' ∩ Ca ⊆ (D.filter fun d : ℤ => ((d : ZMod ℓ) - d₁) ∈ H).image Int.cast := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := mem_image.1 (mem_inter.1 hy).1
    obtain ⟨h, hh, hdh⟩ := mem_image.1 (mem_inter.1 hy).2
    refine mem_image.2 ⟨d, mem_filter.2 ⟨hd, ?_⟩, rfl⟩
    rw [← hdh, add_sub_cancel_left]
    simpa [Hf] using hh
  have h2 : Ca \ D' ⊆ (D' + Hf) \ D' := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := mem_image.1 (mem_sdiff.1 hy).1
    exact mem_sdiff.2 ⟨add_mem_add (mem_image_of_mem _ hd₁) hh, (mem_sdiff.1 hy).2⟩
  have hsub : D' ⊆ D' + Hf := fun y hy => by
    simpa using add_mem_add hy (show (0 : ZMod ℓ) ∈ Hf by simp [Hf])
  have e1 := card_sdiff_add_card_inter Ca D'
  have e2 := card_le_card h2
  rw [card_sdiff_of_subset hsub] at e2
  have e3 := (card_le_card h1).trans card_image_le
  have e4 := card_le_card hsub
  rw [inter_comm] at e1
  have : #Hf + #D' ≤ #(D' + Hf) + #(D.filter fun d : ℤ => ((d : ZMod ℓ) - d₁) ∈ H) := by omega
  have : (#Hf : ℝ) + #D' ≤ #(D' + Hf) + #(D.filter fun d : ℤ => ((d : ZMod ℓ) - d₁) ∈ H) := by
    exact_mod_cast this
  linarith

/-- **Shao–Xu, Proposition 2.2.** Let `A, B ⊆ {0, …, ℓ}` with `|A| = |B| = n ≥ 3`, `0, ℓ ∈ A`,
`0 ∈ B` and `A ∪ B` generating `ℤ`, and let `A +_Γ B` be `(K, s)`-regular with `K ≥ 2` and
`s ≥ 0`. Then `|A +_Γ B| ≥ ℓ + n - 2 s` if `ℓ < 2n - 2K - 2`, and
`|A +_Γ B| ≥ (θ + 1) n - 4 s - 2 K - θ` if `ℓ ≥ 2n - 2K - 2`, where `θ = (1 + √5) / 2`. -/
theorem card_restrictedSum_ge_of_subset_Icc (hℓ : 0 < ℓ) {A B : Finset ℤ}
    {Γ : Finset (ℤ × ℤ)} {K s : ℝ} (hA : A ⊆ Icc 0 (ℓ : ℤ)) (hB : B ⊆ Icc 0 (ℓ : ℤ))
    (hcard : #A = #B) (h3 : 3 ≤ #A) (h0A : 0 ∈ A) (hℓA : (ℓ : ℤ) ∈ A) (h0B : 0 ∈ B)
    (hgen : AddSubgroup.closure ((A ∪ B : Finset ℤ) : Set ℤ) = ⊤) (h : IsRegular A B Γ K s)
    (hK : 2 ≤ K) (hs : 0 ≤ s) :
    ((ℓ : ℝ) < 2 * #A - 2 * K - 2 → (ℓ : ℝ) + #A - 2 * s ≤ #(restrictedSum Γ)) ∧
    (2 * (#A : ℝ) - 2 * K - 2 ≤ ℓ →
      (Real.goldenRatio + 1) * #A - 4 * s - 2 * K - Real.goldenRatio ≤ #(restrictedSum Γ)) := by
  classical
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  set n : ℝ := (#A : ℝ) with hn
  set At := A.image (Int.cast : ℤ → ZMod ℓ) with hAt
  set Bt := B.image (Int.cast : ℤ → ZMod ℓ) with hBt
  set S := restrictedSum Γ with hS
  set St := restrictedSum (reducePairs ℓ Γ) with hSt
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hAt1 := card_image_intCast_add_one hA h0A hℓA hℓ
  have hBt1 := card_le_card_image_intCast_add_one (ℓ := ℓ) hB
  have hBt2 : #Bt ≤ #B := card_image_le
  have hAtR : (#At : ℝ) = n - 1 := by
    rw [hn, ← hAt1]; push_cast; ring
  have hBtR : n - 1 ≤ (#Bt : ℝ) := by
    rw [hn, hcard]; have := hBt1; rw [← hBt] at this
    have : (#B : ℝ) ≤ #Bt + 1 := by exact_mod_cast this
    linarith
  have hBtR' : (#Bt : ℝ) ≤ n := by rw [hn, hcard]; exact_mod_cast hBt2
  have hn3 : (3 : ℝ) ≤ n := by rw [hn]; exact_mod_cast h3
  have hreg := isRegular_image_intCast hℓ hA hB h hK
  have hred : (#St : ℝ) + n - 2 * s ≤ #S := by
    have := card_restrictedSum_image_add_le hℓ h0A hℓA h
    rw [← hcard] at this
    exact this
  have hStS : St = S.image Int.cast := by
    rw [hSt, reducePairs, restrictedSum_image]; rfl
  -- Elements of `S` over a subset of `St` (the surjectivity used in Cases 2 and 3).
  have hlift : ∀ T : Finset (ZMod ℓ), T ⊆ St → #T ≤ #(S.filter fun x : ℤ => (x : ZMod ℓ) ∈ T) :=
    fun T hT => card_le_card_filter_map_mem _ (hStS ▸ hT)
  -- The full group as reduced sumset.
  have hfull : St = univ → (ℓ : ℝ) + n - 2 * s ≤ #S := by
    intro hu
    rw [hu, card_univ, ZMod.card] at hred
    linarith
  refine ⟨fun hlt => hfull ?_, fun hge => ?_⟩
  · -- `ℓ < 2n - 2K - 2`: every class has more than `2K` representations.
    refine eq_univ_of_forall fun x => hreg.popular x ?_
    rw [repCount_eq_card_filter]
    have hfilt : At.filter (fun a => x - a ∈ Bt) = At ∩ Bt.image (x - ·) := by
      ext a; simp only [mem_filter, mem_inter, mem_image]
      constructor
      · rintro ⟨ha, hb⟩; exact ⟨ha, x - a, hb, sub_sub_cancel x a⟩
      · rintro ⟨ha, b, hb, rfl⟩; exact ⟨ha, by rwa [sub_sub_cancel]⟩
    rw [hfilt]
    have e1 := card_union_add_card_inter At (Bt.image (x - ·))
    have e2 : #(At ∪ Bt.image (x - ·)) ≤ ℓ := (card_le_univ _).trans (ZMod.card ℓ).le
    rw [card_image_of_injective _ (sub_right_injective)] at e1
    have : (#At : ℝ) + #Bt ≤ ℓ + #(At ∩ Bt.image (x - ·)) := by exact_mod_cast (by omega)
    linarith
  by_cases hne : St = At + Bt
  swap
  · -- The reduced restricted sumset is not the full sumset: Proposition 3.1.
    have h31 := goldenRatio_mul_card_sub_lt_card_restrictedSum hreg (by linarith) hs
      (by have : (#At : ℝ) ≤ #Bt := by linarith
          exact_mod_cast this) hne
    rw [hAtR] at h31
    linarith
  -- Kneser's theorem for `Ã + B̃`.
  set H := AddAction.stabilizer (ZMod ℓ) ((At + Bt : Finset (ZMod ℓ)) : Set (ZMod ℓ))
  set Hf : Finset (ZMod ℓ) := univ.filter (· ∈ H) with hHf
  have hAtne : At.Nonempty := ⟨0, mem_image.2 ⟨0, h0A, Int.cast_zero⟩⟩
  have hBtne : Bt.Nonempty := ⟨0, mem_image.2 ⟨0, h0B, Int.cast_zero⟩⟩
  have hkn : #(At + Hf) + #(Bt + Hf) ≤ #(At + Bt) + #Hf := kneser_finset hAtne hBtne (H := H) rfl
  have h0At : (0 : ZMod ℓ) ∈ At := mem_image.2 ⟨0, h0A, Int.cast_zero⟩
  have h0Bt : (0 : ZMod ℓ) ∈ Bt := mem_image.2 ⟨0, h0B, Int.cast_zero⟩
  have h0H : (0 : ZMod ℓ) ∈ Hf := by simp [Hf]
  have hstab : ∀ x ∈ At + Bt, ∀ h ∈ Hf, x + h ∈ At + Bt := by
    intro x hx h' hh
    have hh' : h' ∈ H := by simp only [Hf, mem_filter, mem_univ, true_and] at hh; exact hh
    have := add_mem_of_mem_stabilizer (C := At + Bt) hh' hx
    rwa [add_comm h' x] at this
  have hBH : Bt + Hf ⊆ At + Bt := by
    intro y hy
    obtain ⟨b, hb, h', hh, rfl⟩ := mem_add.1 hy
    exact hstab b (by simpa using add_mem_add h0At hb) h' hh
  have hBsub : Bt ⊆ Bt + Hf := fun y hy => by simpa using add_mem_add hy h0H
  -- Cases 1 and 2.
  set F₁ := S.filter fun x : ℤ => (x : ZMod ℓ) ∈ Bt
  set F₂ := S.filter fun x : ℤ => (x : ZMod ℓ) ∈ (Bt + Hf) \ Bt
  have hc1R : 2 * n - 2 * s - 1 ≤ #F₁ := by
    have := card_filter_restrictedSum_mem_image hB h0A hℓA h
    rw [← hcard] at this
    exact this
  have hBsubc := card_le_card hBsub
  have hc2R : (#(Bt + Hf) : ℝ) - #Bt ≤ #F₂ := by
    have h1 : #((Bt + Hf) \ Bt) ≤ #F₂ := hlift ((Bt + Hf) \ Bt) (hne ▸ sdiff_subset.trans hBH)
    rw [card_sdiff_of_subset hBsub] at h1
    have h2 : #(Bt + Hf) ≤ #F₂ + #Bt := by omega
    have : (#(Bt + Hf) : ℝ) ≤ #F₂ + #Bt := by exact_mod_cast h2
    linarith
  have hdisj12 : Disjoint F₁ F₂ :=
    disjoint_filter.2 fun x _ h1 h2 => (mem_sdiff.1 h2).2 h1
  have hgoal3 : 3 * n - 4 * s - 3 ≤ #S →
      (Real.goldenRatio + 1) * n - 4 * s - 2 * K - Real.goldenRatio ≤ #S := by
    intro h'
    have : 0 ≤ (2 - Real.goldenRatio) * n := mul_nonneg (by linarith) (by linarith)
    linarith
  by_cases hAH : At ⊆ Hf
  · by_cases htop : Hf = univ
    · -- `H` is the whole group, so `Ã + B̃` is the whole group.
      have hfull' := hfull (eq_univ_of_forall fun y => ?_)
      · have : 0 ≤ (2 - Real.goldenRatio) * (n - 1) := mul_nonneg (by linarith) (by linarith)
        linarith
      obtain ⟨x₀, hx₀⟩ := hAtne.add hBtne
      rw [hne]
      have := hstab x₀ hx₀ (y - x₀) (by rw [htop]; exact mem_univ _)
      rwa [add_sub_cancel] at this
    · -- Some element of `B` reduces outside `H`, so `B̃ + H` contains two cosets.
      obtain ⟨b, hb, hbH⟩ : ∃ b ∈ B, (b : ZMod ℓ) ∉ H := by
        by_contra hall
        push Not at hall
        refine htop (eq_univ_of_forall fun y => ?_)
        have hcl : AddSubgroup.closure ((A ∪ B : Finset ℤ) : Set ℤ) ≤
            H.comap (Int.castAddHom (ZMod ℓ)) := by
          rw [AddSubgroup.closure_le]
          intro x hx
          rcases mem_union.1 (mem_coe.1 hx) with hx | hx
          · have := hAH (mem_image_of_mem (Int.cast : ℤ → ZMod ℓ) hx)
            simpa [Hf] using this
          · simpa using hall x hx
        rw [hgen] at hcl
        obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
        simpa [Hf] using hcl (AddSubgroup.mem_top z)
      have htwo : Hf ∪ Hf.image (((b : ℤ) : ZMod ℓ) + ·) ⊆ Bt + Hf := by
        refine union_subset (fun y hy => by simpa using add_mem_add h0Bt hy) fun y hy => ?_
        obtain ⟨h', hh, rfl⟩ := mem_image.1 hy
        exact add_mem_add (mem_image_of_mem _ hb) hh
      have hdisj : Disjoint Hf (Hf.image (((b : ℤ) : ZMod ℓ) + ·)) := by
        refine disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨h', hh, rfl⟩ := mem_image.1 hy'
        refine hbH ?_
        have h1 : ((b : ℤ) : ZMod ℓ) + h' ∈ H := by simpa [Hf] using hy
        have h2 : h' ∈ H := by simpa [Hf] using hh
        simpa using H.sub_mem h1 h2
      have hcard2 := card_le_card htwo
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_right_injective _)]
        at hcard2
      have hAHc := card_le_card hAH
      have h12 := card_le_card (union_subset (filter_subset _ S) (filter_subset _ S) :
        F₁ ∪ F₂ ⊆ S)
      rw [card_union_of_disjoint hdisj12] at h12
      have e1 : (2 * #Hf : ℝ) ≤ #(Bt + Hf) := by exact_mod_cast (by omega)
      have e2 : (#At : ℝ) ≤ #Hf := by exact_mod_cast hAHc
      have e3 : (#F₁ : ℝ) + #F₂ ≤ #S := by exact_mod_cast h12
      apply hgoal3
      linarith
  · -- Case 3: `X = (Ã + B̃) \ (B̃ + H)` is nonempty.
    set X := (At + Bt) \ (Bt + Hf) with hX
    have hXne : X.Nonempty := by
      by_contra hXe
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hXe
      have e1 := card_le_card hXe
      have hHA : Hf ⊆ At + Hf := fun y hy => by simpa using add_mem_add h0At hy
      have hAHeq : At + Hf = Hf := (eq_of_subset_of_card_le hHA (by omega)).symm
      exact hAH fun y hy => hAHeq ▸ (by simpa using add_mem_add hy h0H)
    obtain ⟨x₀, hx₀⟩ := hXne
    obtain ⟨at₁, hat₁, bt₁, hbt₁, hx₀eq⟩ := mem_add.1 (mem_sdiff.1 hx₀).1
    obtain ⟨a₁, ha₁, rfl⟩ := mem_image.1 hat₁
    obtain ⟨b₁, hb₁, rfl⟩ := mem_image.1 hbt₁
    set C₀ := Hf.image (x₀ + ·) with hC₀
    have hC₀X : C₀ ⊆ X := by
      intro y hy
      obtain ⟨h', hh, rfl⟩ := mem_image.1 hy
      refine mem_sdiff.2 ⟨hstab x₀ (mem_sdiff.1 hx₀).1 h' hh, fun hy' => ?_⟩
      refine (mem_sdiff.1 hx₀).2 ?_
      obtain ⟨b, hb, h'', hh'', he⟩ := mem_add.1 hy'
      have hh2 : h'' - h' ∈ Hf := by
        simp only [Hf, mem_filter, mem_univ, true_and] at hh hh'' ⊢
        exact H.sub_mem hh'' hh
      have : x₀ = b + (h'' - h') := by rw [← add_sub_assoc, he]; abel
      rw [this]; exact add_mem_add hb hh2
    have hC₀card : #C₀ = #Hf := card_image_of_injective _ (add_right_injective _)
    set A' := A.filter fun a : ℤ => ((a : ZMod ℓ) - a₁) ∈ H
    set B' := B.filter fun b : ℤ => ((b : ZMod ℓ) - b₁) ∈ H
    have hA'ne : A'.Nonempty := ⟨a₁, mem_filter.2 ⟨ha₁, by simp⟩⟩
    have hB'ne : B'.Nonempty := ⟨b₁, mem_filter.2 ⟨hb₁, by simp⟩⟩
    set F₃ := S.filter fun x : ℤ => (x : ZMod ℓ) ∈ C₀
    set F₄ := S.filter fun x : ℤ => (x : ZMod ℓ) ∈ X \ C₀
    have hc30R : (#A' : ℝ) + #B' - 2 * s - 1 ≤ #F₃ :=
      card_le_card_filter_add_mem h (filter_subset _ A) (filter_subset _ B) hA'ne
        hB'ne (fun x : ℤ => (x : ZMod ℓ) ∈ C₀) (fun a ha b hb => by
          refine mem_image.2 ⟨((a : ZMod ℓ) - a₁) + ((b : ZMod ℓ) - b₁), ?_, ?_⟩
          · simp only [Hf, mem_filter, mem_univ, true_and]
            exact H.add_mem (mem_filter.1 ha).2 (mem_filter.1 hb).2
          · rw [← hx₀eq]; push_cast; abel)
    have hA' := card_filter_coset_ge A ha₁ H
    have hB' := card_filter_coset_ge B hb₁ H
    have hBHc := card_le_card hBH
    have hC₀Xc := card_le_card hC₀X
    rw [hX, card_sdiff_of_subset hBH, hC₀card] at hC₀Xc
    have hc31R : (#(At + Bt) : ℝ) - #(Bt + Hf) - #Hf ≤ #F₄ := by
      have h1 : #(X \ C₀) ≤ #F₄ := hlift (X \ C₀) (hne ▸ sdiff_subset.trans sdiff_subset)
      rw [card_sdiff_of_subset hC₀X, hX, card_sdiff_of_subset hBH, hC₀card] at h1
      have h2 : #(At + Bt) ≤ #F₄ + #(Bt + Hf) + #Hf := by omega
      have : (#(At + Bt) : ℝ) ≤ #F₄ + #(Bt + Hf) + #Hf := by exact_mod_cast h2
      linarith
    -- The four parts of `S` are disjoint.
    have hd3 : Disjoint (F₁ ∪ F₂) F₃ := by
      refine disjoint_union_left.2 ⟨disjoint_filter.2 fun x _ h1 h2 => ?_,
        disjoint_filter.2 fun x _ h1 h2 => ?_⟩
      · exact (mem_sdiff.1 (hC₀X h2)).2 (hBsub h1)
      · exact (mem_sdiff.1 (hC₀X h2)).2 (mem_sdiff.1 h1).1
    have hd4 : Disjoint (F₁ ∪ F₂ ∪ F₃) F₄ := by
      refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_filter.2 fun x _ h1 h2 => ?_,
        disjoint_filter.2 fun x _ h1 h2 => ?_⟩, disjoint_filter.2 fun x _ h1 h2 => ?_⟩
      · exact (mem_sdiff.1 (mem_sdiff.1 h2).1).2 (hBsub h1)
      · exact (mem_sdiff.1 (mem_sdiff.1 h2).1).2 (mem_sdiff.1 h1).1
      · exact (mem_sdiff.1 h2).2 h1
    have hall : F₁ ∪ F₂ ∪ F₃ ∪ F₄ ⊆ S :=
      union_subset (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
        (filter_subset _ _)) (filter_subset _ _)
    have htot := card_le_card hall
    rw [card_union_of_disjoint hd4, card_union_of_disjoint hd3,
      card_union_of_disjoint hdisj12] at htot
    have htotR : (#F₁ : ℝ) + #F₂ + #F₃ + #F₄ ≤ #S := by exact_mod_cast htot
    have hknR : (#(At + Hf) : ℝ) + #(Bt + Hf) ≤ #(At + Bt) + #Hf := by exact_mod_cast hkn
    apply hgoal3
    linarith

end TopComb.NumberTheory.ThreePrimeWindows

end
