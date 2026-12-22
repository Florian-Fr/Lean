module

public import TopComb.EquivariantHomotopy.TorusKernels
public import TopComb.EquivariantHomotopy.UpperCounts
public import TopComb.EquivariantHomotopy.WeightFixed
import TauCeti.RepresentationTheory.Semisimple

/-!
# Fixed dimensions determine real torus representations

For tom Dieck, *Transformation Groups*, II(5.16), p. 137. The argument
applies to any compact connected abelian group. It suffices to test the
kernels of the characters occurring in the two representations.
-/

@[expose] public section

namespace TopComb.TorusWeights

open scoped Classical

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (π : ContRepresentation ℝ G V) (ρ : ContRepresentation ℝ G W)
  (hπ : Continuous π) (hρ : Continuous ρ)

include hπ hρ in
/-- Fixed dimensions recover all the weight kernels with multiplicity.
This step also works for disconnected compact abelian groups. -/
theorem match_kernels {ι κ : Type*} [Fintype ι] [Fintype κ]
    (χ : ι → G →ₜ* Circle) (ψ : κ → G →ₜ* Circle)
    (hχ : ∀ g, (π.toRepresentation.character g : ℂ) = ∑ i, (χ i g : ℂ))
    (hψ : ∀ g, (ρ.toRepresentation.character g : ℂ) = ∑ j, (ψ j g : ℂ))
    (hd : ∀ H ∈ Set.range (fun i => (χ i).toMonoidHom.ker) ∪
        Set.range (fun j => (ψ j).toMonoidHom.ker), fixedDim π H = fixedDim ρ H) :
    ∃ e : ι ≃ κ, ∀ i, (χ i).toMonoidHom.ker = (ψ (e i)).toMonoidHom.ker := by
  apply exists_equiv_of_card_above_eq (fun i => (χ i).toMonoidHom.ker)
    (fun j => (ψ j).toMonoidHom.ker)
  intro H hH
  have hc : IsClosed (H : Set G) := by
    rcases hH with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact (χ i).isClosed_ker
    · exact (ψ j).isClosed_ker
  exact (fixedDim_eq_card π hπ χ hχ H hc).symm.trans
    ((hd H hH).trans (fixedDim_eq_card ρ hρ ψ hψ H hc))

private theorem semisimple (π : ContRepresentation ℝ G V) (hπ : Continuous π) :
    π.toRepresentation.IsSemisimpleRepresentation :=
  Representation.isSemisimpleRepresentation_of_continuous π.toRepresentation fun f v =>
    (LinearMap.continuous_of_finiteDimensional f).comp
      ((ContinuousLinearMap.apply ℝ V v).continuous.comp hπ)

variable [PreconnectedSpace G]

include hπ hρ in
/-- Real traces agree as soon as the fixed-space dimensions agree on all circle
character kernels, including the kernel of the trivial character. -/
theorem character_eq_of_fixedDim (hd : ∀ χ : G →ₜ* Circle,
    fixedDim π χ.toMonoidHom.ker = fixedDim ρ χ.toMonoidHom.ker) :
    π.toRepresentation.character = ρ.toRepresentation.character := by
  obtain ⟨χ, hχ⟩ := exists_weights π hπ
  obtain ⟨ψ, hψ⟩ := exists_weights ρ hρ
  obtain ⟨e, he⟩ := match_kernels π ρ hπ hρ χ ψ hχ hψ (by
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact hd (χ i)
    · exact hd (ψ j))
  funext g
  have h1 := congrArg Complex.re (hχ g)
  have h2 := congrArg Complex.re (hψ g)
  rw [Complex.ofReal_re, Complex.re_sum] at h1 h2
  rw [h1, h2]
  exact Fintype.sum_equiv e _ _ fun i => re_eq_of_ker_eq (χ := χ i) (ψ := ψ (e i)) (he i) g

include hπ hρ in
/-- **Rigidity for compact connected abelian groups.** Testing all character
kernels suffices for an equivariant continuous linear isomorphism. -/
theorem equiv_of_fixedDim (hd : ∀ χ : G →ₜ* Circle,
    fixedDim π χ.toMonoidHom.ker = fixedDim ρ χ.toMonoidHom.ker) :
    ∃ e : V ≃L[ℝ] W, ∀ g v, e (π g v) = ρ g (e v) := by
  have := semisimple π hπ
  have := semisimple ρ hρ
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation
    π.toRepresentation ρ.toRepresentation (character_eq_of_fixedDim π ρ hπ hρ hd)
  exact ⟨e.toLinearEquiv.toContinuousLinearEquiv, fun g v =>
    LinearMap.congr_fun (e.isIntertwining' g) v⟩

end TopComb.TorusWeights
