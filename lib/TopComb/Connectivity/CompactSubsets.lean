module

public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead

@[expose] public section

/-!
# Connectivity from compact subsets

* `TopComb.isConnBelow_of_isCompact_subset`: a nonempty space in which every compact subset lies
  in an `(m - 1)`-connected subspace is `(m - 1)`-connected. Spheres and their homotopies have
  compact images, so every element of a homotopy group, and every homotopy between two of them,
  lives in such a subspace.
* `TopComb.contractibleSpace_of_isCompact_subset_nullhomotopic`: a nonempty space of CW type in
  which every compact subset lies in a subset with null-homotopic inclusion is contractible. Its
  homotopy groups vanish, since a null-homotopic map is trivial on homotopy groups, and
  Whitehead's theorem (`TauCeti.contractibleSpace_of_subsingleton_homotopyGroup`) does the rest.
-/

noncomputable section

open Set Topology TopologicalSpace
open scoped Topology.Homotopy unitInterval

namespace TopComb

/-- A generalized loop with image in `Y`, as a generalized loop in `Y`. -/
private def liftLoop {X : Type*} [TopologicalSpace X] {Y : Set X} {k : ℕ} {x : X} (hx : x ∈ Y)
    (p : Ω^ (Fin k) X x) (hp : range p.1 ⊆ Y) : Ω^ (Fin k) Y ⟨x, hx⟩ :=
  ⟨⟨fun z => ⟨p.1 z, hp (mem_range_self z)⟩, p.1.continuous.subtype_mk _⟩,
    fun z hz => Subtype.ext (p.2 z hz)⟩

/-- The inclusion of `Y` maps the class of the lifted loop to the class of the loop. -/
private theorem map_liftLoop {X : Type*} [TopologicalSpace X] {Y : Set X} {k : ℕ} {x : X}
    (hx : x ∈ Y) (p : Ω^ (Fin k) X x) (hp : range p.1 ⊆ Y) :
    HomotopyGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)) rfl
      (⟦liftLoop hx p hp⟧ : HomotopyGroup (Fin k) Y ⟨x, hx⟩) = ⟦p⟧ := by
  rw [HomotopyGroup.map_mk]
  exact congrArg _ (Subtype.ext (ContinuousMap.ext fun t => GenLoop.map_apply _ rfl _ t))

/-- **Connectivity from compact subsets.** If every compact subset of a nonempty space `X` lies in
an `(m - 1)`-connected subspace, `X` is `(m - 1)`-connected. -/
theorem isConnBelow_of_isCompact_subset {X : Type*} [TopologicalSpace X] [Nonempty X] {m : ℕ}
    (h : ∀ s : Set X, IsCompact s → ∃ Y : Set X, s ⊆ Y ∧ IsConnBelow m Y) : IsConnBelow m X := by
  refine ⟨‹_›, fun x k hk => ⟨fun a b => ?_⟩⟩
  induction a using Quotient.inductionOn with | h p₁ =>
  induction b using Quotient.inductionOn with | h p₂ =>
  obtain ⟨Y, hsY, hY⟩ := h ({x} ∪ range p₁.1 ∪ range p₂.1)
    ((isCompact_singleton.union (isCompact_range p₁.1.continuous)).union
      (isCompact_range p₂.1.continuous))
  have hx : x ∈ Y := hsY (Or.inl (Or.inl rfl))
  have h1 : range p₁.1 ⊆ Y := fun y hy => hsY (Or.inl (Or.inr hy))
  have h2 : range p₂.1 ⊆ Y := fun y hy => hsY (Or.inr hy)
  exact (map_liftLoop hx p₁ h1).symm.trans ((congrArg _ ((hY.2 ⟨x, hx⟩ k hk).elim _ _)).trans
    (map_liftLoop hx p₂ h2))

section Nullhomotopic

variable {X : Type*} [TopologicalSpace X]

/-- If every compact subset of a nonempty space lies in a subset whose inclusion is
null-homotopic, the space is path-connected. -/
theorem pathConnectedSpace_of_isCompact_subset_nullhomotopic [Nonempty X]
    (h : ∀ s : Set X, IsCompact s → ∃ Y : Set X, s ⊆ Y ∧
      (ContinuousMap.mk (Subtype.val : Y → X) continuous_subtype_val).Nullhomotopic) :
    PathConnectedSpace X := by
  refine ⟨‹_›, fun x y => ?_⟩
  obtain ⟨Y, hsY, c, ⟨H⟩⟩ := h {x, y} (Set.toFinite _).isCompact
  have hx : x ∈ Y := hsY (Or.inl rfl)
  have hy : y ∈ Y := hsY (Or.inr rfl)
  have jx : Joined x c := ⟨(H.evalAt ⟨x, hx⟩).cast rfl rfl⟩
  have jy : Joined y c := ⟨(H.evalAt ⟨y, hy⟩).cast rfl rfl⟩
  exact jx.trans jy.symm

/-- If every compact subset of a space lies in a subset whose inclusion is null-homotopic, all
homotopy groups of positive dimension vanish. -/
theorem subsingleton_homotopyGroup_of_isCompact_subset_nullhomotopic
    (h : ∀ s : Set X, IsCompact s → ∃ Y : Set X, s ⊆ Y ∧
      (ContinuousMap.mk (Subtype.val : Y → X) continuous_subtype_val).Nullhomotopic)
    (x : X) (n : ℕ) : Subsingleton (π_ (n + 1) X x) := by
  suffices hone : ∀ a : π_ (n + 1) X x, a = 1 from
    ⟨fun a b => (hone a).trans (hone b).symm⟩
  intro a
  induction a using Quotient.inductionOn with | h p =>
  obtain ⟨Y, hsY, hY⟩ := h ({x} ∪ range p.1)
    (isCompact_singleton.union (isCompact_range p.1.continuous))
  have hx : x ∈ Y := hsY (Or.inl rfl)
  have hp : range p.1 ⊆ Y := fun z hz => hsY (Or.inr hz)
  have h1 := HomotopyGroup.map_eq_one_of_nullhomotopic hY (rfl : (⟨x, hx⟩ : Y).1 = x)
    (⟦liftLoop hx p hp⟧ : HomotopyGroup (Fin (n + 1)) Y ⟨x, hx⟩)
  rw [map_liftLoop hx p hp] at h1
  exact h1

/-- **Contractibility from compact subsets.** A nonempty space of CW type in which every compact
subset lies in a subset with null-homotopic inclusion is contractible (by Whitehead's
theorem). -/
theorem contractibleSpace_of_isCompact_subset_nullhomotopic [TauCeti.CWType X] [Nonempty X]
    (h : ∀ s : Set X, IsCompact s → ∃ Y : Set X, s ⊆ Y ∧
      (ContinuousMap.mk (Subtype.val : Y → X) continuous_subtype_val).Nullhomotopic) :
    ContractibleSpace X := by
  have := pathConnectedSpace_of_isCompact_subset_nullhomotopic h
  obtain ⟨x⟩ := ‹Nonempty X›
  exact TauCeti.contractibleSpace_of_subsingleton_homotopyGroup x
    (subsingleton_homotopyGroup_of_isCompact_subset_nullhomotopic h x)

end Nullhomotopic

end TopComb
