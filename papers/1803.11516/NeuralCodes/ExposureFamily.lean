module

public import NeuralCodes.CellBasis
public import NeuralCodes.CollapseCycles

/-!
# Exposing a finite family of cycles

A boundary representing one cycle continues to represent it under further
expansions. We can therefore expose the cycles one at a time and retain all
their representatives in the final complex.
-/

@[expose] public section

namespace NeuralCodes.Cells

/-- A tetrahedron boundary representing a cycle remains a representative
in every larger complex. -/
theorem Exposes.mono {X Y : Cx} {z : Chains} {s : Finset ℕ}
    (h : Exposes X z s) (hle : X ≤ Y) : Exposes Y z s := by
  obtain ⟨a, u, ha, hu, he⟩ := h.homologous
  exact ⟨h.card, fun t ht => Or.imp_right (fun hm => hle hm) (h.proper t ht),
    a, u, ha, supp_aug_mono hle hu, he⟩

/-- A procedure for exposing one cycle at any stage gives a single expansion
that exposes the whole family. -/
theorem expose_all {X : Cx} {n : ℕ} (b : Fin n → Chains) (h : Small X)
    (step : ∀ (i : Fin n) (B : Cx), Small B → X ≤ B →
      ∃ Y : Cx, Small Y ∧ Y.CollapsesTo B ∧ ∃ m, Exposes Y (b i) m) :
    ∃ Y : Cx, Small Y ∧ Y.CollapsesTo X ∧
      ∃ f : Fin n → Finset ℕ, ∀ i, Exposes Y (b i) (f i) := by
  suffices ∀ S : Finset (Fin n), ∃ Y : Cx, Small Y ∧ Y.CollapsesTo X ∧
      ∀ i ∈ S, ∃ m, Exposes Y (b i) m by
    obtain ⟨Y, hy, hc, he⟩ := this Finset.univ
    choose f hf using fun i => he i (Finset.mem_univ i)
    exact ⟨Y, hy, hc, f, hf⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨X, h, .refl _, by simp⟩
  | insert i S _ ih =>
    obtain ⟨B, hb, hbx, he⟩ := ih
    obtain ⟨Y, hy, hyb, hi⟩ := step i B hb hbx.le
    refine ⟨Y, hy, hyb.trans hbx, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    obtain ⟨m, hm⟩ := he j hj
    exact ⟨m, hm.mono hyb.le⟩

end NeuralCodes.Cells
