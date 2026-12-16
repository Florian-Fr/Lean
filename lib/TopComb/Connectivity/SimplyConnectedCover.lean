module

public import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Simple connectivity from an open cover with a disconnected piece

`TopComb.simplyConnectedSpace_of_cover`: let `Z = A ∪ B` with `A`, `B` open and a base point
`z₀ ∈ A`. Suppose that
* every point of `A` is joined to `z₀` by a path in `A`, and any two paths in `A` with the same
  endpoints are homotopic in `Z`;
* every point of `B` is joined by a path in `B` to a point of `A ∩ B`;
* every path in `B` between two points of `A` is homotopic in `Z` to a path in `A`.

Then `Z` is simply connected. Neither `B` nor `A ∩ B` needs to be path-connected, so the two-set
van Kampen theorem does not apply; this is the case of the join `X ∗ Y` of a path-connected space
`X` with an arbitrary nonempty space `Y`.

The proof chooses, for every point `z`, a path class `σ z` from `z₀` to `z`, through `A`, and
shows that every path class `f : z ⟶ z'` satisfies `σ z ≫ f = σ z'`: these classes form a
subgroupoid, which contains the classes of paths in `A` and in `B`, and these generate the
fundamental groupoid (`TauCeti.FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

namespace TopComb

variable {Z : Type*} [TopologicalSpace Z]

/-- **Simple connectivity from an open cover.** See the module docstring. -/
theorem simplyConnectedSpace_of_cover {A B : Set Z} (hA : IsOpen A) (hB : IsOpen B)
    (hcov : A ∪ B = univ) {z₀ : Z}
    (hApath : ∀ z ∈ A, ∃ γ : Path z₀ z, ∀ t, γ t ∈ A)
    (hAloop : ∀ {z z' : Z} (p q : Path z z'), (∀ t, p t ∈ A) → (∀ t, q t ∈ A) → p.Homotopic q)
    (hBpath : ∀ z ∈ B, ∃ w ∈ A, ∃ γ : Path w z, ∀ t, γ t ∈ B)
    (hBpush : ∀ {w w' : Z}, w ∈ A → w' ∈ A → ∀ p : Path w w', (∀ t, p t ∈ B) →
      ∃ q : Path w w', (∀ t, q t ∈ A) ∧ p.Homotopic q) :
    SimplyConnectedSpace Z := by
  classical
  -- The chosen classes `σ z`.
  have hB' : ∀ z, z ∉ A → z ∈ B := fun z hz => by
    have := hcov ▸ mem_univ z
    exact this.resolve_left hz
  let γA : ∀ z, z ∈ A → Path z₀ z := fun z hz => Classical.choose (hApath z hz)
  have hγA : ∀ z hz t, γA z hz t ∈ A := fun z hz => Classical.choose_spec (hApath z hz)
  let σ : ∀ z : Z, Path.Homotopic.Quotient z₀ z := fun z =>
    if hz : z ∈ A then Path.Homotopic.Quotient.mk (γA z hz) else
      let w := Classical.choose (hBpath z (hB' z hz))
      let hw := Classical.choose_spec (hBpath z (hB' z hz))
      (Path.Homotopic.Quotient.mk (γA w hw.1)).trans
        (Path.Homotopic.Quotient.mk (Classical.choose hw.2))
  have hσA : ∀ z (hz : z ∈ A), σ z = Path.Homotopic.Quotient.mk (γA z hz) := fun z hz => by
    simp only [σ, hz, dite_true]
  -- (F1) paths in `A`
  have F1 : ∀ {z z' : Z} (p : Path z z'), (∀ t, p t ∈ A) →
      (σ z).trans (Path.Homotopic.Quotient.mk p) = σ z' := by
    intro z z' p hp
    have hz : z ∈ A := p.source ▸ hp 0
    have hz' : z' ∈ A := p.target ▸ hp 1
    rw [hσA z hz, hσA z' hz', ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
    refine hAloop _ _ (fun t => ?_) (hγA z' hz')
    rw [Path.trans_apply]
    split_ifs
    exacts [hγA z hz _, hp _]
  -- (F2) the class at a point of `B` passes through a point of `A` along a path in `B`
  have F2 : ∀ z ∈ B, ∃ w, ∃ (_ : w ∈ A) (β : Path w z), (∀ t, β t ∈ B) ∧
      σ z = (σ w).trans (Path.Homotopic.Quotient.mk β) := by
    intro z hzB
    by_cases hz : z ∈ A
    · refine ⟨z, hz, Path.refl z, fun _ => hzB, ?_⟩
      rw [← Path.Homotopic.Quotient.refl, Path.Homotopic.Quotient.trans_refl]
    · set w := Classical.choose (hBpath z (hB' z hz))
      have hw := Classical.choose_spec (hBpath z (hB' z hz))
      refine ⟨w, hw.1, Classical.choose hw.2, Classical.choose_spec hw.2, ?_⟩
      rw [hσA w hw.1]
      simp only [σ, hz, dite_false]
      rfl
  -- (F3) paths in `B`
  have F3 : ∀ {z z' : Z} (p : Path z z'), (∀ t, p t ∈ B) →
      (σ z).trans (Path.Homotopic.Quotient.mk p) = σ z' := by
    intro z z' p hp
    obtain ⟨w, hw, β, hβ, hσ⟩ := F2 z (p.source ▸ hp 0)
    obtain ⟨w', hw', β', hβ', hσ'⟩ := F2 z' (p.target ▸ hp 1)
    let r : Path w w' := (β.trans p).trans β'.symm
    have hr : ∀ t, r t ∈ B := fun t => by
      simp only [r, Path.trans_apply, Path.symm_apply]
      split_ifs
      exacts [hβ _, hp _, hβ' _]
    obtain ⟨q, hq, hrq⟩ := hBpush hw hw' r hr
    have key := F1 q hq
    rw [← Path.Homotopic.Quotient.eq.2 hrq] at key
    rw [hσ, hσ', ← key]
    simp only [r, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  -- The subgroupoid of classes compatible with `σ`.
  let S : Subgroupoid (FundamentalGroupoid Z) :=
    { arrows := fun c d => {f | (σ c.as).trans f = σ d.as}
      inv := fun {c d f} hf => by
        simp only [mem_ofPred_eq] at hf ⊢
        change (σ d.as).trans f.symm = σ c.as
        rw [← hf, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.trans_refl]
      mul := fun {c d e f} hf {g} hg => by
        simp only [mem_ofPred_eq] at hf hg ⊢
        change (σ c.as).trans (f.trans g) = σ e.as
        rw [← Path.Homotopic.Quotient.trans_assoc, hf, hg] }
  let U : Bool → Set Z := fun b => if b then A else B
  have hU : ∀ z, ∃ i, U i ∈ 𝓝 z := fun z => by
    rcases (hcov ▸ mem_univ z : z ∈ A ∪ B) with h | h
    · exact ⟨true, hA.mem_nhds h⟩
    · exact ⟨false, hB.mem_nhds h⟩
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← TauCeti.FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top hU]
    refine iSup_le fun i => ?_
    rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
    rintro ⟨⟨a⟩, ⟨b⟩, g⟩ -
    induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
    change (σ a.1).trans (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)) = σ b.1
    cases i
    · exact F3 _ fun t => (γ t).2
    · exact F1 _ fun t => (γ t).2
  have hall : ∀ {z z' : Z} (f : Path.Homotopic.Quotient z z'), (σ z).trans f = σ z' := by
    intro z z' f
    have : f ∈ S.arrows (FundamentalGroupoid.mk z) (FundamentalGroupoid.mk z') := by
      rw [hS]
      trivial
    exact this
  have : PathConnectedSpace Z :=
    ⟨⟨z₀⟩, fun x y => ⟨(Quotient.out (σ x)).symm.trans (Quotient.out (σ y))⟩⟩
  refine simply_connected_iff_paths_homotopic'.2 ⟨inferInstance, fun {x y} p₁ p₂ => ?_⟩
  have h : (σ x).trans (Path.Homotopic.Quotient.mk p₁) =
      (σ x).trans (Path.Homotopic.Quotient.mk p₂) := (hall _).trans (hall _).symm
  have h' := congrArg ((σ x).symm.trans ·) h
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h'
  exact Path.Homotopic.Quotient.eq.1 h'

end TopComb
