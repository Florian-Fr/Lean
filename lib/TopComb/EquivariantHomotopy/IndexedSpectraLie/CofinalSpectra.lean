module

public import TopComb.EquivariantHomotopy.AdmissibleStable.Cofinal
public import TopComb.EquivariantHomotopy.IndexedSpectraLie.SpectrumClassesOver

/-!
# The groups of a spectrum and cofinal sequences of representations

Let `𝒜` be a class of complex representations of a group `G` with a cofinal sequence
`V_0 ⊂ V_1 ⊂ …`; the class of the continuous representations of a compact Lie group has such a
sequence (`TopComb.AdmissibleReps.nonempty_cofinalSequence_of_chartedSpace`). For a spectrum `E`
indexed by `𝒜` each element of the group `χ₀ᴳ(X; Y)` is represented over some `V_i`
(`TopComb.IndexedSpectrumOver.exists_cofinal_rep_eq`), and two classes with the same image in the
group become equal over some `V_j` (`TopComb.IndexedSpectrumOver.exists_cofinal_bond_eq`). This is
the description of the direct limit of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
pp. 140 and 142, by a directed set.
-/

@[expose] public section

noncomputable section

universe v u u₁ u₂

namespace TopComb.IndexedSpectrumOver

open ComplexRep AdmissibleReps PointedGSpace StableSystem HomotopySpectrum

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {E : IndexedSpectrumOver.{v, u} 𝒜}
  {X : PointedGSpace.{u₁} G} {Y : PointedGSpace.{u₂} G} (s : CofinalSequence 𝒜.toAddSubmonoid)

/-- **Each element of `χ₀ᴳ(X; Y)` is represented over a representation of a cofinal sequence.** -/
theorem exists_cofinal_rep_eq (z : E.Classes X Y) :
    ∃ (i : ℕ) (c : HoMap (susp (s.V i) X) ((E.space (s.V i) (s.mem_class i)).smash Y)),
      E.rep (s.mem_class i) c = z := by
  induction z using rep_induction with | _ V hV c
  obtain ⟨i, R, ⟨e⟩⟩ := s.exists_iso hV
  exact ⟨i, E.bond hV (s.mem_class i) e c, rep_bond hV _ e c⟩

/-- **Two classes which represent the same element of `χ₀ᴳ(X; Y)` become equal over a representation
of a cofinal sequence.** -/
theorem exists_cofinal_bond_eq {V : ComplexRep G} {hV : V ∈ 𝒜}
    {c d : HoMap (susp V X) ((E.space V hV).smash Y)} (h : E.rep hV c = E.rep hV d) :
    ∃ (j : ℕ) (U : ComplexRep G) (e : (U.prod V).Iso (s.V j)),
      E.bond hV (s.mem_class j) e c = E.bond hV (s.mem_class j) e d := by
  obtain ⟨j, U, e, h⟩ := StableSystem.exists_cofinal_map_eq
    (T := ((E.toHomotopySpectrum.smash Y).system X).toStableSystem) s (hV := hV) h
  refine ⟨j, U, e, (extendClasses (s.mem_class j)).injective ?_⟩
  rw [← bond_extendClasses, ← bond_extendClasses, ← str_comp_stabHo, ← str_comp_stabHo]
  exact h

end TopComb.IndexedSpectrumOver
