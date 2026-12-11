module

public import TopComb.Index.DoubleCover
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TopComb.Index.Basic

@[expose] public section

/-!
# The index bound over a compact regular sublevel of a Morse function

This gives the Morse-to-sphere step of [2609.10402, Lemma 10] once the Morse potential
and its critical index estimate have been constructed on the quotient.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/MorseCover.lean`.
-/

noncomputable section
open Set Topology TauCeti
open scoped Manifold ContDiff
namespace TopComb

universe u
variable {V H : Type*} {Q : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [I.Boundaryless] [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I ∞ Q] [T2Space Q]

/-- A compact regular sublevel of a Morse function with critical indices
bounded by d has a finite CW model with no cells above d. -/
theorem boundedCWModel_of_morse {g : Q → ℝ} (hg : IsMorse I g)
    {b : ℝ} (hc : IsCompact {x | g x ≤ b}) (hb : IsRegularValue I 𝓘(ℝ) g b)
    {d : ℕ} (hd : ∀ x ∈ criticalPoints I g, g x ≤ b → manifoldMorseIndex I g x ≤ d) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧
        Nonempty (ContinuousMap.HomotopyEquiv W {x | g x ≤ b}) ∧
        ∀ n, d < n → IsEmpty (RelCWComplex.cell (univ : Set W) n) := by
  obtain ⟨l, hl⟩ := (hc.image hg.contMDiff.continuous).bddBelow
  let a := min (l - 1) b
  have ha (x : Q) : a < g x := by
    by_cases hx : g x ≤ b
    · exact (min_le_left _ _).trans_lt ((sub_one_lt _).trans_le (hl ⟨x, hx, rfl⟩))
    · exact (min_le_right _ _).trans_lt (lt_of_not_ge hx)
  have hband : g ⁻¹' Icc a b = {x | g x ≤ b} := by ext x; simp [(ha x).le]
  have ha' : IsRegularValue I 𝓘(ℝ) g a :=
    isRegularValue_of_notMem_range fun ⟨x, hx⟩ => (ha x).ne' hx
  have : IsEmpty {x | g x ≤ a} := ⟨fun x => (ha x).not_ge x.property⟩
  obtain ⟨W, _, _, _, hfin, e, hn⟩ := hg.exists_cwComplex_homotopyEquiv_sublevel
    (min_le_right (l - 1) b) (show IsCompact (g ⁻¹' Icc a b) from hband.symm ▸ hc)
    ha' hb PEmpty.{u + 1} Homeomorph.empty.toHomotopyEquiv
  refine ⟨W, inferInstance, inferInstance, inferInstance, hfin, e, ?_⟩
  intro n hdn
  have he : {x ∈ criticalPoints I g ∩ g ⁻¹' Ioc a b | manifoldMorseIndex I g x = n} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨hx, _, hxb⟩, hxn⟩
    exact hdn.not_ge (hxn ▸ hd x hx hxb)
  have : IsEmpty (RelCWComplex.cell (univ : Set PEmpty.{u + 1}) n) :=
    ⟨fun j => isEmptyElim (Topology.CWComplex.map n j 0)⟩
  apply (ENat.card_eq_zero_iff_empty _).mp
  rw [hn, he, encard_empty, (ENat.card_eq_zero_iff_empty _).mpr inferInstance, zero_add]

/-- The metric total space of any double cover of this sublevel admits an
odd map into the Euclidean d-sphere. -/
theorem indexLE_morse_sublevel {g : Q → ℝ} (hg : IsMorse I g)
    {b : ℝ} (hc : IsCompact {x | g x ≤ b}) (hb : IsRegularValue I 𝓘(ℝ) g b)
    {d : ℕ} (hd : ∀ x ∈ criticalPoints I g, g x ≤ b → manifoldMorseIndex I g x ≤ d)
    {E : Type*} [MetricSpace E] {p : C(E, {x | g x ≤ b})} {τ : C(E, E)}
    (hp : IsDoubleCover p τ) : IndexLE τ d := by
  obtain ⟨W, _, _, _, _, ⟨e⟩, hd'⟩ := boundedCWModel_of_morse hg hc hb hd
  exact hp.indexLE_of_cwModel hd' e

end TopComb
