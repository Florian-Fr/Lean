module

public import TopComb.ColoredTverberg.Corollaries
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-!
# The factor-two bound for arbitrary multiplicity

Bertrand's postulate supplies a prime `p` with `r < p ≤ 2*r-1`. Selecting `p-1` vertices
of each color gives the successor-prime corollary, and retaining `r` of its parts proves
BMZ Corollary 2.4(i).
-/

noncomputable section

open Finset

namespace TopComb

/-- **BMZ, Corollary 2.4(i)**. For any `r ≥ 2`, `d+1` color classes of size at least
`2*r-2` admit `r` pairwise disjoint rainbow faces whose images meet. -/
theorem colored_tverberg_two_mul {r d N : ℕ} (hr : 2 ≤ r)
    (col : Fin (N + 1) → Fin (d + 1))
    (hcol : ∀ c, 2 * r - 2 ≤ (univ.filter fun v => col v = c).card)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, σ i ∈ (Cx.rainbow col).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  classical
  obtain ⟨p, hp, hrp, hpr⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
  have hpne : p ≠ 2 * r := by
    intro he
    rw [he] at hp
    exact Nat.not_prime_mul (by omega : 2 ≠ 1) (by omega : r ≠ 1) hp
  have hpbound : p - 1 ≤ 2 * r - 2 := by omega
  have hp0 : 0 < p - 1 := by omega
  let M := (d + 1) * (p - 1) - 1
  have hM : M + 1 = (d + 1) * (p - 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (by omega) hp0)
  let B (c : Fin (d + 1)) : Finset (Fin (N + 1)) := univ.filter fun v => col v = c
  let slot (c : Fin (d + 1)) : Fin (p - 1) ↪ B c :=
    (Fin.castLEEmb (hpbound.trans (hcol c))).trans (B c).equivFin.symm.toEmbedding
  have hslot (c : Fin (d + 1)) (k : Fin (p - 1)) : col (slot c k).val = c :=
    (mem_filter.mp (slot c k).property).2
  let pack : Fin (d + 1) × Fin (p - 1) ↪ Fin (N + 1) :=
    { toFun := fun z => (slot z.1 z.2).val
      inj' := by
        rintro ⟨c, k⟩ ⟨c', k'⟩ he
        have hc : c = c' := (hslot c k).symm.trans ((congrArg col he).trans (hslot c' k'))
        subst c'
        have hk : k = k' := (slot c).injective (Subtype.ext he)
        subst k'
        rfl }
  let enum : Fin (M + 1) ≃ Fin (d + 1) × Fin (p - 1) :=
    (finCongr hM).trans finProdFinEquiv.symm
  let e : Fin (M + 1) ↪ Fin (N + 1) := enum.toEmbedding.trans pack
  have hecol (v : Fin (M + 1)) : col (e v) = (enum v).1 := hslot _ _
  have hcolSmall (c : Fin (d + 1)) :
      (univ.filter fun v : Fin (M + 1) => (col ∘ e) v = c).card ≤ p - 1 := by
    calc
      _ ≤ (univ : Finset (Fin (p - 1))).card := by
        apply card_le_card_of_injOn (fun v => (enum v).2) (fun _ _ => mem_univ _)
        intro v hv w hw hsecond
        apply enum.injective
        apply Prod.ext
        · exact (hecol v).symm.trans (((mem_filter.mp hv).2).trans
            (((mem_filter.mp hw).2).symm.trans (hecol w)))
        · exact hsecond
      _ = p - 1 := by simp
  have hfSmall : ContinuousOn (f ∘ pushVert e) (Cx.rainbow (col ∘ e)).space :=
    hf.comp (continuous_pushVert e).continuousOn
      (fun _ hx => ColoredTverberg.rainbow_pushVert_mem_space e col hx)
  obtain ⟨σ, hσ, hdisj, hmeet⟩ := colored_tverberg_of_succ_prime hp
    (hM.trans (Nat.mul_comm _ _)) (col ∘ e) hcolSmall (f ∘ pushVert e) hfSmall
  let part : Fin r ↪ Fin (p - 1) := Fin.castLEEmb (by omega)
  refine ⟨fun i => (σ (part i)).map e,
    fun i => ColoredTverberg.rainbow_map_mem e col (hσ (part i)), ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro v hvi hvj
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hvi
    obtain ⟨b, hb, he⟩ := mem_map.mp hvj
    exact disjoint_left.mp (hdisj (part i) (part j) (part.injective.ne hij)) ha
      (e.injective he ▸ hb)
  · exact ImagesMeet.push e (hmeet.comp_embedding part)

end TopComb
