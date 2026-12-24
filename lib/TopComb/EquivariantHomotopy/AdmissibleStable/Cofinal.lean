module

public import TopComb.EquivariantHomotopy.AdmissibleStable.CountableClasses
public import TopComb.EquivariantHomotopy.AdmissibleStable.StableGroups
public import TopComb.EquivariantHomotopy.LocalizationFamilies.CofinalExistence
import TauCeti.RepresentationTheory.Compact.Semisimple

/-!
# Cofinal sequences of continuous representations

Let `G` be a compact Lie group, or more generally a compact topological group with a countable
basis.

* `TopComb.CofinalSequence.nonempty_of_countable`: a class of representations which is closed under
  direct sums and has only countably many isomorphism classes has a cofinal sequence
  `V_0 ⊂ V_1 ⊂ …`.
* `TopComb.AdmissibleReps.nonempty_cofinalSequence_continuous`: the class of the continuous
  representations of `G` has a cofinal sequence.
* `TopComb.ComplexRep.exists_isIsomorphic_prod_of_continuous`: a subrepresentation of a continuous
  representation is a direct summand.
* `TopComb.StableClassesOver.exists_cofinal_eq` and
  `TopComb.StableClassesOver.exists_cofinal_stab_eq`: the group `ω₀ᴳ(X; Y)` is the union of the
  images of the sets `[S^{V_i} ∧ X, S^{V_i} ∧ Y]⁰_G` of a cofinal sequence, and two elements with
  the same image agree after stabilization in some `V_j`.

The indices `i` and `j` depend on the elements; it is not claimed that the group is given by the
maps for a single representation.
-/

@[expose] public section

noncomputable section

universe v

namespace TopComb

open ComplexRep ComplexRepClass

/-! ### Cofinal sequences exist -/

/-- **Cofinal sequences exist** for each class of representations which is closed under direct sums
and has only countably many isomorphism classes. -/
theorem CofinalSequence.nonempty_of_countable {G : Type v} [Group G]
    {S : AddSubmonoid (ComplexRepClass G)} (hS : (S : Set (ComplexRepClass G)).Countable) :
    Nonempty (CofinalSequence S) := by
  have : Countable S := hS.to_subtype
  obtain ⟨s, hs⟩ := exists_surjective_nat S
  let R : ℕ → ComplexRep G := fun i ↦ (s i : ComplexRepClass G).out
  have hR : ∀ i, ComplexRepClass.mk (R i) = s i := fun i ↦ Quotient.out_eq _
  let V : ℕ → ComplexRep G := fun i ↦ i.rec (R 0) fun i U ↦ U.prod (R (i + 1))
  refine ⟨⟨V, fun i ↦ R (i + 1), fun i ↦ .refl ℂ _, fun _ _ _ ↦ rfl, fun i ↦ ?_, fun U hU ↦ ?_⟩⟩
  · induction i with
    | zero => exact (hR 0).symm ▸ (s 0).2
    | succ i ih => exact S.add_mem ih ((hR (i + 1)).symm ▸ (s (i + 1)).2)
  · obtain ⟨i, hi⟩ := hs ⟨ComplexRepClass.mk U, hU⟩
    have hi' : IsIsomorphic (R i) U := mk_eq_mk_iff.1 ((hR i).trans (congrArg Subtype.val hi))
    refine ⟨i, ?_⟩
    cases i with
    | zero =>
      exact ⟨.zero G,
        hi'.trans ((isIsomorphic_zero_prod U).symm.trans (isIsomorphic_prod_comm _ _))⟩
    | succ i => exact ⟨V i, (isIsomorphic_prod_comm _ _).trans (hi'.prod (.refl _))⟩

namespace AdmissibleReps

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The continuous representations of a compact group with a countable basis have a cofinal
sequence.** -/
theorem nonempty_cofinalSequence_continuous [SecondCountableTopology G] :
    Nonempty (CofinalSequence (continuous G).toAddSubmonoid) :=
  CofinalSequence.nonempty_of_countable (countable_continuous G)

/-- **The continuous representations of a compact Lie group have a cofinal sequence.** Only the
charts of the Lie group are used. -/
theorem nonempty_cofinalSequence_of_chartedSpace (M : Type*) [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace M G] :
    Nonempty (CofinalSequence (continuous G).toAddSubmonoid) :=
  CofinalSequence.nonempty_of_countable (countable_continuous_of_chartedSpace G M)

end AdmissibleReps

/-! ### Subrepresentations are direct summands -/

/-- **A subrepresentation of a continuous representation of a compact group is a direct summand**:
if there is an injective homomorphism `U → V`, then `V ≅ U ⊕ R`, such that the given homomorphism
corresponds to the inclusion of `U`. -/
theorem ComplexRep.exists_isIsomorphic_prod_of_continuous {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {U V : ComplexRep G}
    [ContinuousSMul G V] (f : U →ₗ[ℂ] V) (hf : Function.Injective f)
    (hfG : ∀ (g : G) u, f (g • u) = g • f u) :
    ∃ (R : ComplexRep G) (e : U.prod R ≃ₗ[ℂ] V), (∀ (g : G) p, e (g • p) = g • e p) ∧
      ∀ u, e ((u, 0) : U × R) = f u := by
  have hss := Representation.isSemisimpleRepresentation_of_continuous
    (Representation.ofDistribMulAction ℂ G V) fun k v ↦
      (LinearMap.continuous_of_finiteDimensional k).comp (continuous_id.smul continuous_const)
  let A : Subrepresentation (Representation.ofDistribMulAction ℂ G V) :=
    ⟨LinearMap.range f, by
      rintro g _ ⟨u, rfl⟩
      exact ⟨g • u, hfG g u⟩⟩
  obtain ⟨B, hB⟩ := exists_isCompl A
  have hB' : IsCompl (LinearMap.range f) B.toSubmodule := by
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · have h := congrArg Subrepresentation.toSubmodule (disjoint_iff.1 hB.1)
      rwa [Subrepresentation.toSubmodule_inf] at h
    · have h := congrArg Subrepresentation.toSubmodule (codisjoint_iff.1 hB.2)
      rwa [Subrepresentation.toSubmodule_sup] at h
  refine ⟨V.ofSubrepresentation B, ((LinearEquiv.ofInjective f hf).prodCongr (.refl ℂ _)).trans
    (Submodule.prodEquivOfIsCompl _ _ hB'), fun g p ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨u, b, hb⟩ := p
    change f (g • u) + (g • b : V) = g • (f u + b)
    rw [hfG, smul_add]
  · exact add_zero (f u)

/-! ### Direct limits over a cofinal sequence -/

namespace StableSystem

variable {G : Type v} [Group G] {T : StableSystem G} {𝒜 : AdmissibleReps G}
  (c : CofinalSequence 𝒜.toAddSubmonoid)

theorem _root_.TopComb.CofinalSequence.mem_class (i : ℕ) : c.V i ∈ 𝒜 :=
  AdmissibleReps.mem_iff_mk_mem.2 (c.mem i)

/-- Each representation of the class is a direct summand of a representation of the sequence. -/
theorem _root_.TopComb.CofinalSequence.exists_iso {V : ComplexRep G} (hV : V ∈ 𝒜) :
    ∃ (i : ℕ) (R : ComplexRep G), Nonempty ((R.prod V).Iso (c.V i)) := by
  obtain ⟨i, R, hR⟩ := c.cofinal V (AdmissibleReps.mem_iff_mk_mem.1 hV)
  obtain ⟨e, he⟩ := ((isIsomorphic_prod_comm R V).trans hR.symm)
  exact ⟨i, R, ⟨⟨e, he⟩⟩⟩

/-- Each element of the direct limit is represented over a representation of the sequence. -/
theorem exists_cofinal_clsOver_eq (z : T.LimitOver 𝒜) :
    ∃ (i : ℕ) (d : T.obj (c.V i)), clsOver (c.mem_class i) d = z := by
  induction z using limitOver_induction with | _ V hV d
  obtain ⟨i, R, ⟨e⟩⟩ := c.exists_iso hV
  exact ⟨i, T.map e d, clsOver_map _ e d⟩

/-- Two elements over a representation of the class with the same image in the direct limit become
equal over a representation of the sequence. -/
theorem exists_cofinal_map_eq {V : ComplexRep G} {hV : V ∈ 𝒜} {d d' : T.obj V}
    (h : clsOver hV d = clsOver hV d') :
    ∃ (j : ℕ) (U : ComplexRep G) (e : (U.prod V).Iso (c.V j)), T.map e d = T.map e d' := by
  obtain ⟨U, W, hW, e, hU⟩ := exists_map_eq_of_clsOver_eq h
  obtain ⟨j, R, ⟨k⟩⟩ := c.exists_iso hW
  exact ⟨j, R.prod U, k.sum e, by rw [← T.map_map, hU, T.map_map]⟩

end StableSystem

namespace StableClassesOver

variable {G : Type v} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} {hx₀ : ∀ g : G, g • x₀ = x₀}
  {hy₀ : ∀ g : G, g • y₀ = y₀} {𝒜 : AdmissibleReps G} (c : CofinalSequence 𝒜.toAddSubmonoid)

/-- **Each element of `ω₀ᴳ(X; Y)` is represented over a representation of a cofinal sequence.** -/
theorem exists_cofinal_eq (z : StableClassesOver 𝒜 hx₀ hy₀) :
    ∃ (i : ℕ) (d : RepClasses hx₀ hy₀ (c.V i)), stableClassOver (c.mem_class i) d = z :=
  StableSystem.exists_cofinal_clsOver_eq (T := (stableMapSystem hx₀ hy₀).toStableSystem) c z

/-- **Two classes which represent the same element of `ω₀ᴳ(X; Y)` agree after stabilization in a
representation of a cofinal sequence.** -/
theorem exists_cofinal_stab_eq {V : ComplexRep G} {hV : V ∈ 𝒜} {d d' : RepClasses hx₀ hy₀ V}
    (h : stableClassOver hV d = stableClassOver hV d') :
    ∃ (j : ℕ) (U : ComplexRep G) (e : (U.prod V).Iso (c.V j)),
      stab e.toEquiv e.map_smul d = stab e.toEquiv e.map_smul d' :=
  StableSystem.exists_cofinal_map_eq (T := (stableMapSystem hx₀ hy₀).toStableSystem) c h

end StableClassesOver

end TopComb
