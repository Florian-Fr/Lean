module

public import TopComb.PLTop.GenericCone
public import TopComb.PL.StrongGP
public import TauCeti.Topology.PL.Map

@[expose] public section

/-!
# Dimension bounds transported by PL maps and slicing (the surgery-step bridge)

Two helpers for building `SurgeryData` from a `SlicedConfig`:

* `TopComb.MW.LinearFrame.DimLE.image_of_pl`: a PL map does not raise `DimLE` (the image of an affine
  cover piece under an affine piece of the map is an affine subspace of no larger dimension).
* `TopComb.MW.LinearFrame.dimLE_slice`: if `σ ⊆ ℝ^s × ℝ^c` has `DimLE σ n` and `M × ball b δ ⊆ σ`,
  then `DimLE M (n − c)`: a vertical disc `{x} × ball b δ` covered by finitely many affine subspaces
  lies in one of them (`genericFilter`), whose direction then contains `0 × ℝ^c`; its projection
  to `ℝ^s` has dimension `≤ n − c`.
-/

noncomputable section

open Set Metric Module TopComb

namespace TopComb.MW.LinearFrame

/-- **PL maps do not raise `DimLE`.** -/
theorem DimLE.image_of_pl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    {f : E → F} {V S : Set E} {k : ℤ} (hf : TauCeti.IsPiecewiseAffineOn f V) (hSV : S ⊆ V)
    (hS : DimLE S k) : DimLE (f '' S) k := by
  classical
  obtain ⟨n, C, A, -, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  obtain ⟨m, P, hSP, hP⟩ := hS
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin n × Fin m)
  refine ⟨N, fun t => (P (e.symm t).2).map (A (e.symm t).1 : E →ᵃ[ℝ] F), ?_, fun t => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hcov (hSV hx))
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hSP hx)
    refine mem_iUnion.2 ⟨e (l, a), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [heq l ⟨hSV hx, hl⟩]
    exact AffineSubspace.mem_map_of_mem _ ha
  · rw [AffineSubspace.map_direction]
    exact le_trans (by exact_mod_cast Submodule.finrank_map_le _ _) (hP _)

variable {s c : ℕ}

/-- The vertical inclusion `u ↦ (x, u)`. -/
def vertIncl (x : Fin s → ℝ) : (Fin c → ℝ) →ᵃ[ℝ] (Fin s → ℝ) × (Fin c → ℝ) :=
  AffineMap.const ℝ (Fin c → ℝ) (x, 0) + (LinearMap.inr ℝ (Fin s → ℝ) (Fin c → ℝ)).toAffineMap

theorem vertIncl_apply (x : Fin s → ℝ) (u : Fin c → ℝ) : vertIncl x u = (x, u) := by
  simp [vertIncl]

/-- A finite union of affine subspaces containing a nonempty open set has a nonempty member whose
direction is everything. -/
theorem exists_direction_top {c : ℕ} {n : ℕ} (T : Fin n → AffineSubspace ℝ (Fin c → ℝ))
    {O : Set (Fin c → ℝ)} (hO : IsOpen O) (hne : O.Nonempty) (hcov : O ⊆ ⋃ a, (T a : Set _)) :
    ∃ a, (T a).direction = ⊤ ∧ ((T a : Set (Fin c → ℝ))).Nonempty := by
  by_contra h
  push Not at h
  have hev : ∀ᶠ y in genericFilter (Fin c → ℝ), ∀ a, y ∉ T a := by
    refine Filter.eventually_all.2 fun a => ?_
    by_cases ht : (T a).direction = ⊤
    · have := h a ht
      exact Filter.Eventually.of_forall fun y hy => by
        rw [Set.eq_empty_iff_forall_notMem] at this; exact this y hy
    · exact eventually_genericFilter_not_mem _ ht
  obtain ⟨y, hy, hy'⟩ := genericFilter.exists_mem hO hne hev
  obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov hy)
  exact hy' a ha

/-- **Slices have codimension `c`**: if `DimLE σ n` and every vertical disc `{x} × ball b δ` over
`x ∈ M` lies in `σ`, then `DimLE M (n − c)`. -/
theorem dimLE_slice {σ : Set ((Fin s → ℝ) × (Fin c → ℝ))} {M : Set (Fin s → ℝ)} {n : ℤ}
    {b : Fin c → ℝ} {δ : ℝ} (hδ : 0 < δ) (hσ : DimLE σ n)
    (hM : ∀ x ∈ M, ∀ u ∈ ball b δ, (x, u) ∈ σ) : DimLE M (n - c) := by
  classical
  obtain ⟨N, P, hσP, hP⟩ := hσ
  set π₁ := LinearMap.fst ℝ (Fin s → ℝ) (Fin c → ℝ)
  let good : Fin N → Prop := fun a => LinearMap.range (LinearMap.inr ℝ (Fin s → ℝ) (Fin c → ℝ))
    ≤ (P a).direction
  obtain ⟨K, ⟨e⟩⟩ := Finite.exists_equiv_fin {a // good a}
  refine ⟨K, fun t => (P (e.symm t).1).map π₁.toAffineMap, fun x hx => ?_, fun t => ?_⟩
  · have hcov : ball b δ ⊆ ⋃ a, ((P a).comap (vertIncl x) : Set (Fin c → ℝ)) := by
      intro u hu
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hσP (hM x hx u hu))
      exact mem_iUnion.2 ⟨a, by
        rw [SetLike.mem_coe, AffineSubspace.mem_comap, vertIncl_apply]; exact ha⟩
    obtain ⟨a, ha, ⟨u₀, hu₀⟩⟩ := exists_direction_top _ isOpen_ball ⟨b, mem_ball_self hδ⟩ hcov
    have hne : (P a).comap (vertIncl x) ≠ ⊥ := by
      intro hbot; rw [hbot] at hu₀; simp at hu₀
    have hgood : good a := by
      rintro _ ⟨v, rfl⟩
      rw [AffineSubspace.direction_comap hne] at ha
      have : v ∈ (P a).direction.comap (vertIncl x).linear := ha ▸ Submodule.mem_top
      simpa [vertIncl] using this
    have hxb : (x, b) ∈ (P a : Set _) := by
      have hdir : b -ᵥ u₀ ∈ ((P a).comap (vertIncl x)).direction := by
        rw [ha]; exact Submodule.mem_top
      have hb := AffineSubspace.vadd_mem_of_mem_direction hdir hu₀
      rw [vsub_vadd, AffineSubspace.mem_comap, vertIncl_apply] at hb
      exact hb
    refine mem_iUnion.2 ⟨e ⟨a, hgood⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨(x, b), hxb, rfl⟩
  · set a := (e.symm t).1
    have hg : good a := (e.symm t).2
    rw [AffineSubspace.map_direction]
    set D := (P a).direction
    have hlin : π₁.toAffineMap.linear = π₁ := rfl
    rw [hlin, ← LinearMap.range_domRestrict]
    have hrk := LinearMap.finrank_range_add_finrank_ker (π₁.domRestrict D)
    have hk : LinearMap.ker (π₁.domRestrict D) =
        (LinearMap.range (LinearMap.inr ℝ (Fin s → ℝ) (Fin c → ℝ))).comap D.subtype := by
      ext ⟨v, hv⟩
      simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
        Submodule.subtype_apply, LinearMap.mem_range, LinearMap.inr_apply, π₁,
        LinearMap.fst_apply]
      constructor
      · intro h; exact ⟨v.2, Prod.ext h.symm rfl⟩
      · rintro ⟨w, rfl⟩; rfl
    have hker : finrank ℝ (LinearMap.ker (π₁.domRestrict D)) = c := by
      rw [hk, (Submodule.comapSubtypeEquivOfLe hg).finrank_eq,
        LinearMap.finrank_range_of_inj LinearMap.inr_injective]
      simp
    have hD := hP a
    have : finrank ℝ (LinearMap.range (π₁.domRestrict D)) + c = finrank ℝ D := by
      rw [hker] at hrk; exact hrk
    have : (finrank ℝ (LinearMap.range (π₁.domRestrict D)) : ℤ) + c = finrank ℝ D := by
      exact_mod_cast this
    linarith

end TopComb.MW.LinearFrame
