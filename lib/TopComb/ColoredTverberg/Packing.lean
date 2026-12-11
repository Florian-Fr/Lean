module

public import TopComb.ColoredTverberg.Rainbow
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Embedding an arbitrary bounded coloring into the standard coloring

We allow extra unused ordinary colors. If the original coloring uses `k` colors, dimension
`d + k` gives a convenient standard coloring and exactly `k * (r - 1)` extra vertices at the
Tverberg threshold. This harmless overpadding avoids dimension subtraction in the reduction.
-/

noncomputable section

open Finset

namespace TopComb.ColoredTverberg

theorem exists_standard_embedding {r d N : ℕ} {ι : Type*} [DecidableEq ι]
    (col : Fin (N + 1) → ι)
    (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ r - 1) :
    ∃ k > 0, ∃ e : Fin (N + 1) ↪ Fin ((r - 1) * (d + k + 1) + 1),
      ∀ v w, col v = col w → bmzCol r (d + k) (e v) = bmzCol r (d + k) (e w) := by
  classical
  let I : Finset ι := univ.image col
  let B (c : I) : Finset (Fin (N + 1)) := univ.filter fun v => col v = c.val
  let ci : I ↪ Fin (d + I.card + 1) :=
    ⟨fun c => ⟨(I.equivFin c).val, by have h := (I.equivFin c).isLt; omega⟩,
      by
        intro c c' h
        apply I.equivFin.injective
        apply Fin.ext
        exact congrArg (fun z : Fin (d + I.card + 1) => z.val) h⟩
  let slot (c : I) : B c ↪ Fin (r - 1) :=
    (B c).equivFin.toEmbedding.trans (Fin.castLEEmb (hcol c.val))
  let pack : (Σ c : I, B c) ↪ Fin ((r - 1) * (d + I.card + 1) + 1) :=
    { toFun := fun z => bmzVertex r (d + I.card) (ci z.1) (slot z.1 z.2)
      inj' := by
        rintro ⟨c, u⟩ ⟨c', v⟩ h
        have hc : ci c = ci c' := by
          apply Fin.castSucc_injective
          simpa only [bmzCol_bmzVertex] using congrArg (bmzCol r (d + I.card)) h
        have hcc := ci.injective hc
        subst c'
        have hs : slot c u = slot c v := by
          apply Fin.ext
          have hval := congrArg Fin.val h
          simp only [bmzVertex_val] at hval
          exact Nat.add_left_cancel hval
        have huv := (slot c).injective hs
        exact Sigma.ext rfl (heq_of_eq huv) }
  let fiber : Fin (N + 1) ↪ (Σ c : I, B c) :=
    { toFun := fun v => ⟨⟨col v, mem_image_of_mem col (mem_univ v)⟩,
        ⟨v, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩⟩
      inj' := by
        intro v w h
        exact congrArg (fun z : Σ c : I, B c => z.2.val) h }
  let e := fiber.trans pack
  refine ⟨I.card, ?_, e, ?_⟩
  · exact card_pos.mpr ⟨col 0, mem_image_of_mem col (mem_univ 0)⟩
  · intro v w hvw
    have hecol (u : Fin (N + 1)) :
        bmzCol r (d + I.card) (e u) = (ci (fiber u).1).castSucc :=
      bmzCol_bmzVertex _ _ _ _
    rw [hecol v, hecol w]
    exact congrArg (fun c : I => (ci c).castSucc) (Subtype.ext hvw)

theorem exists_extra_groups {r d k : ℕ}
    (e : Fin ((r - 1) * (d + 1) + 1) ↪ Fin ((r - 1) * (d + k + 1) + 1)) :
    ∃ S : Fin k → Finset (Fin ((r - 1) * (d + k + 1) + 1)),
      (∀ a, (S a).card ≤ r - 1) ∧
      (∀ w, w ∉ Set.range e → ∃ a, w ∈ S a) := by
  classical
  let W : Finset (Fin ((r - 1) * (d + k + 1) + 1)) := univ \ univ.map e
  have hW : W.card = k * (r - 1) := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ, card_map, Fintype.card_fin]
    rw [show (r - 1) * (d + k + 1) + 1 =
      ((r - 1) * (d + 1) + 1) + k * (r - 1) by ring]
    omega
  let enum : Fin k × Fin (r - 1) ≃ W :=
    finProdFinEquiv.trans (W.equivFinOfCardEq hW).symm
  let S : Fin k → Finset (Fin ((r - 1) * (d + k + 1) + 1)) :=
    fun a => univ.image fun b : Fin (r - 1) => (enum (a, b)).val
  refine ⟨S, fun a => ?_, ?_⟩
  · exact (card_image_le).trans_eq (by simp)
  · intro w hw
    have hwW : w ∈ W := by
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro h
      obtain ⟨v, _, hv⟩ := mem_map.mp h
      exact hw ⟨v, hv⟩
    let ab := enum.symm ⟨w, hwW⟩
    refine ⟨ab.1, mem_image.mpr ⟨ab.2, mem_univ _, ?_⟩⟩
    exact congrArg Subtype.val (enum.apply_symm_apply ⟨w, hwW⟩)

end TopComb.ColoredTverberg
