module

public import TopComb.WheelPartitions.Bounds

/-!
# Balanced intercepts over connected parameter families

Compactness of the parameter space and a uniform bound on the
intercepts allow passage to zero penalty.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace TopComb.WheelPartitions.Cobweb

variable {P : Type*} [TopologicalSpace P] [ConnectedSpace P] [CompactSpace P]
  {T : P → Four → Four} {c : ℝ}

/-- For a compact connected family of sector masses with a cyclic pair
and sufficiently large triangles, all four masses can be prescribed
to have the same value. -/
theorem Family.prescribe (H : Family T) (hc : 0 < c)
    (ht : ∀ x i, ∃ R : ℝ, c/4 < T x (fun _ => R) i) :
    ∃ x r, (∀ i, 0 < r i) ∧ r 0 + r 2 = r 1 + r 3 ∧ ∀ i, T x r i = c/4 := by
  obtain ⟨R, hR⟩ := H.uniform ht
  let D := Icc (0 : Four) (fun _ => 2*R)
  have hD : IsCompact D := isCompact_Icc
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let Z := ℝ × P × D
  let t (z : Z) := T z.2.1 z.2.2.val
  let r (z : Z) := z.2.2.val
  have hr : Continuous r :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hT : Continuous t := H.cont.comp ((continuous_fst.comp continuous_snd).prodMk hr)
  let S := {z : Z | Balanced c z.1 (r z) (t z)} ∩
    {z | Alternating (t z) = 0} ∩ {z | Alternating (r z) = 0}
  have hs : IsClosed S :=
    ((continuous_balance continuous_fst hr hT c).inter
      (isClosed_eq (continuous_alternating.comp hT) continuous_const)).inter
      (isClosed_eq (continuous_alternating.comp hr) continuous_const)
  have hz : (0 : ℝ) ∈ Prod.fst '' S := by
    apply (isClosedMap_fst_of_compactSpace _ hs).mem_of_tendsto
      (f := id) (b := 𝓝[>] (0 : ℝ)) nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨x, v, hv, hb, ha⟩ := H.regularized hc hε
    have hd : v ∈ D := bound_regularized hε (H.mono x) (hR x) hv hb ha
    refine ⟨(ε, x, ⟨v, hd⟩), ⟨⟨hb, ha⟩, ?_⟩, rfl⟩
    change v 0 + v 2 - v 1 - v 3 = 0
    linarith [normalization hε hb]
  obtain ⟨⟨_, x, v⟩, ⟨⟨hb, ha⟩, hsum⟩, he⟩ := hz
  simp only at he
  subst_vars
  have heq : ∀ i, T x v.val i = c/4 := exact_values hb ha
  refine ⟨x, v.val, fun i => ?_, ?_, heq⟩
  · have hneg : 0 ≤ v.val i := v.property.1 i
    rcases hneg.eq_or_lt with hzero | hp
    · have h0 := (H.zero x v.val i hzero.symm).1
      linarith [heq i]
    · exact hp
  · change v.val 0 + v.val 2 - v.val 1 - v.val 3 = 0 at hsum
    linarith

end TopComb.WheelPartitions.Cobweb
