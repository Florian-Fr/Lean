module

public import TopComb.WheelPartitions.Balance

/-!
# Rotation of balanced intercepts

Uniqueness and compactness make the balanced intercepts continuous.
A cyclic shift reverses the sign of the alternating sum, giving a zero
on any connected family containing two cyclically related pairs.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.WheelPartitions.Cobweb

variable {P : Type*} [TopologicalSpace P] {T : P → Four → Four} {c ε : ℝ}

/-- Continuous sector masses and their behavior at zero and under rotation. -/
structure Family (T : P → Four → Four) : Prop where
  cont : Continuous (Function.uncurry T)
  zero : ∀ x, ZeroEnd (T x)
  mono : ∀ x, SectorMonotone (T x)
  nonneg : ∀ x r i, 0 ≤ T x r i
  rotate : ∃ x y, ∀ r, T y (shift r) = shift (T x r)

theorem continuous_balance {A : Type*} [TopologicalSpace A]
    {e : A → ℝ} {r t : A → Four} (he : Continuous e) (hr : Continuous r) (ht : Continuous t)
    (c : ℝ) : IsClosed {z | Balanced c (e z) (r z) (t z)} := by
  unfold Balanced
  rw [ofPred_forall]
  refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
  exact (((continuous_apply i).comp ht).add ((continuous_apply _).comp ht)).add
    (he.mul ((continuous_apply _).comp hr))

theorem continuous_alternating : Continuous Alternating := by unfold Alternating; fun_prop

namespace Family

variable (H : Family T)
include H

theorem selection (hc : 0 < c) (he : 0 < ε) :
    ∃ f : P → Four, Continuous f ∧ ∀ x, f x ∈ domain c ε ∧ Balanced c ε (f x) (T x (f x)) := by
  have hall (x : P) : ∃ r ∈ domain c ε, Balanced c ε r (T x r) :=
    solve_regularized hc he (H.nonneg x) (H.zero x)
      (H.cont.comp (Continuous.prodMk_right x))
  choose f hf hb using hall
  refine ⟨f, ?_, fun x => ⟨hf x, hb x⟩⟩
  have hcompact : IsCompact (domain c ε) := isCompact_Icc
  let : CompactSpace (domain c ε) := isCompact_iff_compactSpace.mp hcompact
  rw [continuous_iff_isClosed]
  intro A hA
  let D := domain c ε
  let r (z : P × D) : Four := z.2.val
  have hr : Continuous r := continuous_subtype_val.comp continuous_snd
  let t (z : P × D) := T z.1 (r z)
  have ht : Continuous t := H.cont.comp (continuous_fst.prodMk hr)
  let B := {z : P × D | Balanced c ε (r z) (t z)} ∩ (r ⁻¹' A)
  have hcB : IsClosed B :=
    (continuous_balance continuous_const hr ht c).inter (hA.preimage hr)
  have eq : f ⁻¹' A = Prod.fst '' B := by
    ext x
    constructor
    · exact fun hx => ⟨⟨x,⟨f x,hf x⟩⟩, ⟨hb x, hx⟩, rfl⟩
    · rintro ⟨⟨x,r⟩, ⟨hbr, hrA⟩, rfl⟩
      change f x ∈ A
      rwa [regularized_unique he (H.mono x) (hb x) (s := r.val) hbr]
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ hcB

theorem regularized [ConnectedSpace P] (hc : 0 < c) (he : 0 < ε) :
    ∃ x r, 0 ≤ r ∧ Balanced c ε r (T x r) ∧ Alternating (T x r) = 0 := by
  obtain ⟨f, hf, hb⟩ := H.selection hc he
  let G (x : P) := Alternating (T x (f x))
  have hg : Continuous G :=
    continuous_alternating.comp (H.cont.comp (continuous_id.prodMk hf))
  obtain ⟨x, y, rot⟩ := H.rotate
  have hshift : Balanced c ε (shift (f x)) (T y (shift (f x))) := by
    rw [rot]
    intro i
    simp only [shift, sub_add_cancel]
    simpa only [add_sub_cancel_right] using (hb x).2 (i+1)
  have heq := regularized_unique he (H.mono y) (hb y).2 hshift
  have hflip : G y = -G x := by
    unfold G
    rw [heq, rot]
    have eq (t : Four) : Alternating (shift t) = -Alternating t := by
      change t 1 + t 3 - t 2 - t 0 = -(t 0 + t 2 - t 1 - t 3)
      ring
    exact eq _
  have hz : 0 ∈ Set.range G := by
    rcases le_total (G x) 0 with hx | hx
    · exact intermediate_value_univ x y hg ⟨hx, hflip.symm ▸ neg_nonneg.mpr hx⟩
    · exact intermediate_value_univ y x hg ⟨hflip.symm ▸ neg_nonpos.mpr hx, hx⟩
  obtain ⟨z, hz⟩ := hz
  exact ⟨z, f z, (hb z).1.1, (hb z).2, hz⟩

end Family
end TopComb.WheelPartitions.Cobweb
