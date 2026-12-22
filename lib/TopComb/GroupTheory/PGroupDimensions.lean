module

public import TopComb.GroupTheory.ExceptionalTest
public import TopComb.GroupTheory.DihedralTest
public import TopComb.GroupTheory.AdamsComplexRank

/-!
# Integral realization of Borel–Smith functions on finite p-groups

For tom Dieck III(5.4), (5.13) and (5.14), the Adams orbit basis and the
rank computation reduce realization to integrality of individual coefficients.
Each coefficient is recovered by a fixed dimension difference on a section
of order p, except for the trivial representation, which uses evaluation at G.
The required divisibilities come from the Borel–Smith conditions on these
sections and their cyclic or quaternion extensions.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Subgroup CategoryTheory TopComb.NormalPlane
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ} [hp : Fact p.Prime]

/-- A detecting section for each nontrivial real irreducible. -/
theorem test_real_pgroup (hG : IsPGroup p G) (V : FDRep ℝ G) [Simple V]
    (hn : V.ρ.ker ≠ ⊤) : TestWith p V (DividesDrop 1) := by
  refine testWith_of_pgroup hG ?_ V hn
  intro A _ _ _ ha h U _ hu
  by_cases hodd : p ≠ 2
  · have : IsCyclic A := cyclic_of_no_normal_plane ha hodd h
    have hdeg : ∀ (W : FDRep ℝ A) [Simple W], Function.Injective W.ρ → Module.finrank ℝ W = 2 :=
      fun W _ hw => finrank_real_of_simple_cyclic ha hodd W hw
    obtain ⟨H, K, hker, hle, hi, he⟩ := hasTest_of_cyclic ha hdeg U hu
    exact ⟨2, H, K, by decide, dividesDrop_odd ha hodd hle hi, hker, hle, hi, he⟩
  push Not at hodd
  subst p
  by_cases hc : IsCyclic A
  · exact testWith_two_cyclic ha U hu
  by_cases hd : ∃ a : ℕ, Nonempty (DihedralGroup (4 * 2 ^ a) ≃* A)
  · obtain ⟨a, ⟨e⟩⟩ := hd
    exact testWith_of_one (dihedral_hasTest ha hc h ⟨_, ⟨e.symm⟩⟩ U hu)
  exact testWith_exceptional (d := 4) ha h hc hd rfl
    (fun W _ hw => finrank_real_exceptional ha h hc hd W hw) U hu

/-- The complex degree may be two for an exceptional 2-group. In that case
the real dimension difference must be divisible by four. -/
theorem test_complex_pgroup (hG : IsPGroup p G) (V : FDRep ℂ G) [Simple V]
    (hn : V.ρ.ker ≠ ⊤) : TestWith p V (DividesDrop 2) := by
  refine testWith_of_pgroup hG ?_ V hn
  intro A _ _ _ ha h U _ hu
  by_cases hc : IsCyclic A
  · exact testWith_of_one (hasTest_of_cyclic ha
      (fun W _ _ => finrank_complex_of_simple_cyclic W) U hu)
  have he : p = 2 := by_contra fun hodd => hc (cyclic_of_no_normal_plane ha hodd h)
  subst p
  by_cases hd : ∃ a : ℕ, Nonempty (DihedralGroup (4 * 2 ^ a) ≃* A)
  · obtain ⟨a, ⟨e⟩⟩ := hd
    exact testWith_of_one (dihedral_hasTest ha hc h ⟨_, ⟨e.symm⟩⟩ U hu)
  exact testWith_exceptional (d := 2) ha h hc hd rfl
    (fun W _ hw => finrank_complex_exceptional ha h hc hd W hw) U hu

/-- Integral realization with the additional positivity conclusion in the
monotone case. -/
theorem real_pgroup (hG : IsPGroup p G) {f : Subgroup G → ℤ} (hf : IsBorelSmith f) :
    f ∈ dimensions ℝ G ∧ (IsMonotone f → f ∈ effectiveDimensions ℝ G) := by
  have := hG.isNilpotent
  obtain ⟨n, hn, h⟩ := common_multiple G
  exact dimensions_of_testWith hG (q := 1) (by decide) hf (by simp)
    ⟨n, hn, h f hf⟩ (fun V _ hv => test_real_pgroup hG V hv)

/-- Integral realization of an even-valued table by complex representations.
The input is measured in real dimensions. -/
theorem complex_pgroup (hG : IsPGroup p G) {f : Subgroup G → ℤ} (hf : IsBorelSmith f)
    (he : ∀ H, 2 ∣ f H) :
    (∃ x : repRing ℂ G, (2 : ℤ) • dim ℂ G x = f) ∧
    (IsMonotone f → ∃ V : FDRep ℂ G, (2 : ℤ) • table V = f) := by
  have := hG.isNilpotent
  obtain ⟨n, hn, h⟩ := common_multiple_complex G
  choose t ht using he
  have hft : f = ((2 : ℕ) : ℤ) • t := funext fun H => ht H
  obtain ⟨⟨x, hx⟩, heff⟩ := dimensions_of_testWith hG (q := 2) (by decide) hf hft
    ⟨n, hn, h f hf⟩ (fun V _ hv => test_complex_pgroup hG V hv)
  refine ⟨⟨x, by rw [hx]; exact hft.symm⟩, fun hm => ?_⟩
  obtain ⟨V, hv⟩ := heff hm
  exact ⟨V, by rw [table, hv]; exact hft.symm⟩

/-- **III(5.4)** integrally for all finite p-groups. -/
theorem functions_eq_dimensions_pgroup (hG : IsPGroup p G) : functions G = dimensions ℝ G :=
  le_antisymm (fun _ hf => (real_pgroup hG hf).1) dimensions_le_functions

/-- **III(5.13)**. Exact characterization by the Borel–Smith conditions
and monotonicity for a finite p-group. -/
theorem effective_iff_monotone_pgroup (hG : IsPGroup p G) (f : Subgroup G → ℤ) :
    f ∈ effectiveDimensions ℝ G ↔ IsBorelSmith f ∧ IsMonotone f :=
  ⟨fun h => ⟨dimensions_le_functions (effectiveDimensions_le ℝ G h), effective_monotone h⟩,
    fun ⟨hf, hm⟩ => (real_pgroup hG hf).2 hm⟩

/-- **III(5.14)(ii)**. Complex realization for every finite p-group. -/
theorem effective_complex_iff_pgroup (hG : IsPGroup p G) (f : Subgroup G → ℤ) :
    (∃ V : FDRep ℂ G, (2 : ℤ) • table V = f) ↔
      IsBorelSmith f ∧ (∀ H, 2 ∣ f H) ∧ IsMonotone f := by
  constructor
  · rintro ⟨V, rfl⟩
    exact ⟨complex_virtual_realification _, fun H => ⟨table V H, rfl⟩,
      effective_monotone (complex_realification V)⟩
  rintro ⟨hf, hd, hm⟩
  exact (complex_pgroup hG hf hd).2 hm

end TopComb.BorelSmith
