module

public import TopComb.PersistentVolume.Cycles

/-!
# Persistent volumes and replacement of a persistence cycle

For a finite interval, the volume has coefficient one at the death simplex and all its other
terms strictly between birth and death. Its boundary vanishes on the intermediate simplices
and has nonzero coefficient at the birth simplex. Such volumes exist, and the boundary of any
one of them can replace the persistence cycle for the interval in every homology basis.
See Section 4 of I. Obayashi, arXiv:1712.05103.
-/

@[expose] public section

noncomputable section

open Finsupp Module Set Submodule TauCeti TauCeti.OrderedSimplicialChain

namespace TopComb.PersistentVolume.Filtration

variable {V P : Type*} [LinearOrder V] [LinearOrder P] {K : AbstractSimplicialComplex V}
  {X : Filtration K P} {F : Type*} [Field F] {q : ℕ}
  {b : K.RealizationCell q} {d : K.RealizationCell (q + 1)}
  {z : OrderedSimplicialChain K F (q + 1)}

/-- Equations (10) and (11) of arXiv:1712.05103, with every intermediate row. -/
structure SatisfiesEquations (X : Filtration K P) (b : K.RealizationCell q)
    (d : K.RealizationCell (q + 1)) (z : OrderedSimplicialChain K F (q + 1)) : Prop where
  support : ∃ w ∈ supported F F {a | X.time b < X.time a ∧ X.time a < X.time d},
    z = single d 1 + w
  vanish : ∀ a, X.time b < X.time a → X.time a < X.time d → boundary F q z a = 0

/-- Persistent volume for a pair of simplices, Definition 2 of arXiv:1712.05103. -/
structure IsVolume (X : Filtration K P) (b : K.RealizationCell q)
    (d : K.RealizationCell (q + 1)) (z : OrderedSimplicialChain K F (q + 1)) : Prop
    extends X.SatisfiesEquations b d z where
  birth : boundary F q z b ≠ 0

theorem SatisfiesEquations.bounds (h : X.SatisfiesEquations b d z) :
    boundary F q z ∈ X.boundaries F q (X.time d) := by
  obtain ⟨w, hw, rfl⟩ := h.support
  refine ⟨_, add_mem (single_mem_supported F 1 ?_) (supported_mono ?_ hw), rfl⟩
  · exact le_rfl
  · exact fun a ha ↦ le_of_lt ha.2

theorem SatisfiesEquations.zero_of_later (h : X.SatisfiesEquations b d z)
    (a : K.RealizationCell q) (ha : X.time b < X.time a) : boundary F q z a = 0 := by
  by_cases had : X.time a < X.time d
  · exact h.vanish a ha had
  exact (mem_supported' F _).1 (X.boundaries_le_supported F q _ h.bounds) a had

/-- Theorem 4 of arXiv:1712.05103. Every pair with finite death has a persistent volume. -/
theorem Paired.exists_volume (h : X.Paired F b d) :
    ∃ z : OrderedSimplicialChain K F (q + 1), X.IsVolume b d z := by
  classical
  -- Normalize the death coefficient and separate terms at or before birth.
  obtain ⟨_, ⟨w, hw, rfl⟩, ht⟩ := IsPaired.exists_isTop (X.time_injective _) h
  let w₀ := w.filter fun a ↦ X.time b < X.time a
  let w₁ := w.filter fun a ↦ ¬ X.time b < X.time a
  have he : w₀ + w₁ = w := filter_add_filter_not w (fun a ↦ X.time b < X.time a)
  have h₀ : w₀ ∈ supported F F {a | X.time b < X.time a ∧ X.time a < X.time d} := by
    refine (mem_supported' F _).2 fun a ha ↦ ?_
    by_cases hba : X.time b < X.time a
    · have hwa := (mem_supported' F _).1 hw a (fun had ↦ ha ⟨hba, had⟩)
      simp [w₀, filter_apply, hwa]
    · simp [w₀, hba]
  have h₁ : boundary F q w₁ ∈ X.boundaries F q (X.time b) := by
    refine ⟨w₁, (mem_supported' F _).2 fun a ha ↦ ?_, rfl⟩
    have hba := not_le.1 (show ¬ X.time a ≤ X.time b from ha)
    simp [w₁, hba]
  have hz (a : K.RealizationCell q) (ha : X.time b ≤ X.time a) :
      boundary F q (single d 1 + w₀) a =
        (boundary F q (single d 1) + boundary F q w) a := by
    have hzero := (mem_supported' F _).1 (X.boundaries_le_supported F q _ h₁) a ha.not_gt
    calc
      _ = boundary F q (single d 1 + w₀) a + boundary F q w₁ a := by rw [hzero, add_zero]
      _ = _ := by rw [← Finsupp.add_apply, ← map_add, add_assoc, he, map_add]
  refine ⟨single d 1 + w₀, ⟨⟨w₀, h₀, rfl⟩, fun a ha _ ↦ ?_⟩, ?_⟩
  · exact (hz a ha.le).trans (ht.2 a ha)
  · rw [hz b le_rfl]
    exact ht.1

/-- For a finite pair the birth coefficient is constant on the solutions of (10) and (11)
of arXiv:1712.05103. All rows are imposed over the field used for the pairing. -/
theorem Paired.birth_coeff_eq (h : X.Paired F b d)
    {z' : OrderedSimplicialChain K F (q + 1)}
    (hz : X.SatisfiesEquations b d z) (hz' : X.SatisfiesEquations b d z') :
    boundary F q z b = boundary F q z' b := by
  have hmem : boundary F q z - boundary F q z' ∈
      segmentImage (boundary F q) {a | X.time a < X.time d} := by
    obtain ⟨w, hw, rfl⟩ := hz.support
    obtain ⟨w', hw', rfl⟩ := hz'.support
    refine ⟨w - w', supported_mono ?_ (sub_mem hw hw'), ?_⟩
    · exact fun a ha ↦ ha.2
    · rw [map_sub, map_add, map_add, add_sub_add_left_eq_sub]
  -- A difference with nonzero birth coefficient would give the same pivot before death.
  by_contra hne
  refine h.2 ⟨_, hmem, ?_, fun a ha ↦ ?_⟩
  · exact sub_ne_zero.2 hne
  · rw [Finsupp.sub_apply, hz.zero_of_later a ha, hz'.zero_of_later a ha, sub_self]

/-- Under the pairing hypothesis, (12) of arXiv:1712.05103 follows from (10) and (11)
for the unrestricted equations of Definition 2. -/
theorem Paired.isVolume_iff (h : X.Paired F b d) :
    X.IsVolume b d z ↔ X.SatisfiesEquations b d z := by
  refine ⟨IsVolume.toSatisfiesEquations, fun hz ↦ ⟨hz, ?_⟩⟩
  obtain ⟨w, hw⟩ := h.exists_volume
  rw [h.birth_coeff_eq hz hw.toSatisfiesEquations]
  exact hw.birth

/-- Optimality for the support size in Definition 3 of arXiv:1712.05103. -/
def IsOptimalVolume (X : Filtration K P) (b : K.RealizationCell q)
    (d : K.RealizationCell (q + 1)) (z : OrderedSimplicialChain K F (q + 1)) : Prop :=
  X.IsVolume b d z ∧ ∀ w : OrderedSimplicialChain K F (q + 1),
    X.IsVolume b d w → z.support.card ≤ w.support.card

/-- The optimization in Definition 3 of arXiv:1712.05103 attains a minimum for each finite
interval, over any field. -/
theorem Paired.exists_optimalVolume (h : X.Paired F b d) :
    ∃ z : OrderedSimplicialChain K F (q + 1), X.IsOptimalVolume b d z := by
  classical
  have hex : ∃ n : ℕ, ∃ w : OrderedSimplicialChain K F (q + 1),
      X.IsVolume b d w ∧ w.support.card = n := by
    obtain ⟨w, hw⟩ := h.exists_volume
    exact ⟨_, w, hw, rfl⟩
  obtain ⟨z, hz, he⟩ := Nat.find_spec hex
  exact ⟨z, hz, fun w hw ↦ he ▸ Nat.find_min' hex ⟨w, hw, rfl⟩⟩

variable {i : X.Birth F q} {x : X.Birth F q → OrderedSimplicialChain K F q}

/-- The boundary of a persistent volume is a persistence cycle for its interval. -/
theorem IsVolume.isPersistenceCycle (hz : X.IsVolume i.val d z)
    (hp : X.Paired F i.val d) : IsPersistenceCycle i (boundary F q z) := by
  refine ⟨range_boundary_le K F q ⟨z, rfl⟩, ⟨hz.birth, hz.zero_of_later⟩, fun d' hd' ↦ ?_⟩
  rw [← hp.unique hd']
  exact hz.bounds

open scoped Classical in
/-- Theorem 5 of arXiv:1712.05103. Replacing the representative of one finite interval by
the boundary of any persistent volume preserves the persistence cycle basis. -/
theorem IsPersistenceBasis.replace [Finite V] (hx : IsPersistenceBasis x)
    (hp : X.Paired F i.val d) (hz : X.IsVolume i.val d z) :
    IsPersistenceBasis (Function.update x i (boundary F q z)) := by
  apply isPersistenceBasis_of_forall
  intro j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    exact hz.isPersistenceCycle hp
  · rw [Function.update_of_ne hj]
    exact hx.rep j

/-- There is a persistence basis with a volume optimal cycle at every finite interval
simultaneously, using the objective in Definition 3 of arXiv:1712.05103. -/
theorem exists_optimalPersistenceBasis [Finite V] (X : Filtration K P)
    (F : Type*) [Field F] (q : ℕ) :
    ∃ x : X.Birth F q → OrderedSimplicialChain K F q, IsPersistenceBasis x ∧
      ∀ i d, X.Paired F i.val d → ∃ z, X.IsOptimalVolume i.val d z ∧ x i = boundary F q z := by
  have hex (i : X.Birth F q) :
      ∃ v : OrderedSimplicialChain K F q, IsPersistenceCycle i v ∧
        ∀ d, X.Paired F i.val d → ∃ z, X.IsOptimalVolume i.val d z ∧ v = boundary F q z := by
    by_cases h : ∃ d, X.Paired F i.val d
    · obtain ⟨d, hd⟩ := h
      obtain ⟨z, hz⟩ := hd.exists_optimalVolume
      refine ⟨boundary F q z, hz.1.isPersistenceCycle hd, fun d' hd' ↦ ?_⟩
      rw [← hd.unique hd']
      exact ⟨z, hz, rfl⟩
    · obtain ⟨v, hv⟩ := exists_persistenceCycle i
      exact ⟨v, hv, fun d hd ↦ (h ⟨d, hd⟩).elim⟩
  choose x hx hx' using hex
  exact ⟨x, isPersistenceBasis_of_forall hx, hx'⟩

end TopComb.PersistentVolume.Filtration
