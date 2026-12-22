module

public import TopComb.Cech.TorusDimensionSubtori

/-!
# Borel's dimension formula for every connected subgroup

A closed connected subgroup is the image of a torus. Passing to the closure
preserves the fixed space and containment in a weight kernel, so the same
formula works for connected subgroups without a chosen parametrization.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech.TorusDimension

open MulAction BorelFormula Topology
open scoped Classical

variable {k : ℕ}

/-- Finite products of circles are compact Lie groups. -/
theorem torus_lie (k : ℕ) :
    TopologicalGroup.IsFiniteDimRealLieGroup (Fin k → Circle) := by
  apply isFiniteDimRealLieGroup_iff_exists_orthogonal.mpr
  apply hasNoSmallSubgroups_iff_exists_orthogonal.mp
  obtain ⟨U, hU, hu⟩ := exists_nhds_one_circle
  refine ⟨⋂ i : Fin k, (fun t : Fin k → Circle => t i) ⁻¹' U,
    Filter.iInter_mem.mpr fun i => (continuous_apply i).continuousAt hU, ?_⟩
  intro A hA
  refine eq_bot_iff.mpr fun t ht => Subgroup.mem_bot.mpr (funext fun i => ?_)
  let e := Pi.evalMonoidHom (fun _ : Fin k => Circle) i
  have he : A.map e = ⊥ := hu _ (by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_iInter.mp (hA hx) i)
  have ht' : e t ∈ A.map e := ⟨t, ht, rfl⟩
  rw [he] at ht'
  exact Subgroup.mem_bot.mp ht'

/-- A closed connected subgroup of a torus admits a torus parametrization. -/
theorem exists_parametrization (A : Subgroup (Fin k → Circle))
    (hc : IsClosed (A : Set (Fin k → Circle)))
    (hn : IsConnected (A : Set (Fin k → Circle))) :
    ∃ (l : ℕ) (ρ : (Fin l → Circle) →* (Fin k → Circle)), Continuous ρ ∧ ρ.range = A := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hc.isCompact
  have : ConnectedSpace A := isConnected_iff_connectedSpace.mp hn
  obtain ⟨l, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle
    (isFiniteDimRealLieGroup_subgroup_of_isClosed (torus_lie k) A hc)
  refine ⟨l, A.subtype.comp e.symm.toMulEquiv.toMonoidHom,
    continuous_subtype_val.comp e.symm.continuous, ?_⟩
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    exact (e.symm x).property
  intro ht
  exact ⟨e ⟨t, ht⟩, congrArg Subtype.val (e.symm_apply_apply ⟨t, ht⟩)⟩

variable {X : Type*} [TopologicalSpace X] [MulAction (Fin k → Circle) X]
  [T2Space X] [ContinuousSMul (Fin k → Circle) X] {n r : ℕ} {m : Subtorus k →₀ ℕ}

/-- Closure has no effect on fixed spaces of a continuous action. -/
theorem fixed_closure (A : Subgroup (Fin k → Circle)) :
    fixedPoints A.topologicalClosure X = fixedPoints A X := by
  refine Set.Subset.antisymm (fixedPoints_subgroup_antitone A.le_topologicalClosure) ?_
  intro x hx t
  have h : A.topologicalClosure ≤ stabilizer (Fin k → Circle) x :=
    A.topologicalClosure_minimal (fun a ha => hx ⟨a, ha⟩)
      (isClosed_stabilizer_of_continuousSMul x)
  exact h t.property

/-- Subgroups and their closures select the same weights. -/
theorem closure_le (A : Subgroup (Fin k → Circle)) (H : Subtorus k) :
    A.topologicalClosure ≤ H.val ↔ A ≤ H.val := by
  refine ⟨fun h => A.le_topologicalClosure.trans h, fun h => A.topologicalClosure_minimal h ?_⟩
  rw [← weight_ker H]
  exact isClosed_eq (continuous_torusChar _) continuous_const

variable [ParacompactSpace X]

/-- Borel's formula simultaneously on all connected subgroups. -/
theorem Table.connected (h : Table X n r m) (hX : TorusFinitistic k X)
    (hfin : (Set.range fun x : X => stabilizer (Fin k → Circle) x).Finite)
    (hS : IsRatCohomologySphere X n)
    (A : Subgroup (Fin k → Circle)) (hn : IsConnected (A : Set (Fin k → Circle))) :
    ShiftedSphere (fixedPoints A X)
      (r + ∑ H ∈ m.support with A ≤ H.val, 2 * m H) := by
  obtain ⟨_, ρ, hρ, he⟩ := exists_parametrization A.topologicalClosure
    A.isClosed_topologicalClosure hn.closure
  have ht := h.on_fixed hX hfin hS ρ hρ
  rw [he, fixed_closure] at ht
  simpa only [closure_le] using ht

omit [T2Space X] [ParacompactSpace X] [ContinuousSMul (Fin k → Circle) X] in
/-- A fixed dimension increases precisely at the principal ideals of the
linear factors of the weight polynomial. -/
theorem Table.factor_iff (h : Table X n r m) (H : Subtorus k) {d : ℕ}
    (hd : ShiftedSphere (fixedPoints H.val X) d) :
    r < d ↔ ∃ J ∈ m.support,
      Ideal.span {(torusForms k).s H} = Ideal.span {(torusForms k).s J} := by
  have he := hd.eq (h.piece H)
  constructor
  · intro hlt
    exact ⟨H, Finsupp.mem_support_iff.mpr (by omega), rfl⟩
  rintro ⟨J, hJ, heq⟩
  have : H = J := (torusForms k).distinct (Ideal.span_singleton_eq_span_singleton.mp heq)
  subst J
  rw [Finsupp.mem_support_iff] at hJ
  omega

/-- The simultaneous dimension formula for a rational Čech sphere. -/
theorem all_connected (hX : TorusFinitistic k X)
    (hfin : (Set.range fun x : X => stabilizer (Fin k → Circle) x).Finite)
    (hS : IsRatCohomologySphere X n) :
    ∃ (r : ℕ) (m : Subtorus k →₀ ℕ), Table X n r m ∧
      ∀ A : Subgroup (Fin k → Circle), IsConnected (A : Set (Fin k → Circle)) →
        ShiftedSphere (fixedPoints A X)
          (r + ∑ H ∈ m.support with A ≤ H.val, 2 * m H) := by
  obtain ⟨t, b, h⟩ := exists_table hX hfin hS
  exact ⟨t, b, h, h.connected hX hfin hS⟩

end TopComb.Cech.TorusDimension
