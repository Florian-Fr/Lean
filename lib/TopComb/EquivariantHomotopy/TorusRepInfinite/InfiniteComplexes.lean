module

public import TopComb.EquivariantHomotopy.TorusRep.RepresentationGroups
public import TopComb.EquivariantHomotopy.TorusRepInfinite.BorelFormula

/-!
# Homotopy representations of a torus with infinitely many cells are stably linear

Let `T` be a torus. A homotopy representation in the sense of T. tom Dieck, *Transformation Groups*,
II (10.1), is a finite-dimensional `T`-complex which may have infinitely many cells. Its dimension
function is that of a virtual representation, and its join with a suitable linear sphere is
`T`-homotopy equivalent to a linear sphere. Hence `V(T) → V^∞(T)` is an isomorphism, a part of
III (5.16).

* `TopComb.TorusRep.exists_characters_of_generalized`: dimension functions of generalized homotopy
  representations are stably linear;
* `TopComb.TorusRep.exists_stable_linear_of_geometric`: homotopy representations are stably linear;
* `TopComb.TorusRep.map_linear_repTypes_bijective`: `J(T, 𝔏) ≅ V^∞(T)`;
* `TopComb.TorusRep.map_finiteRepTypes_bijective`: `V(T) ≅ V^∞(T)`.
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb.TorusRep

universe u

open HomotopyRep GHType

variable {T : Type u} [CommGroup T] [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]
  (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)

include hT

/-- **The dimension function of a generalized homotopy representation of a torus** is that of a
virtual representation (T. tom Dieck, *Transformation Groups*, III (5.16), part (ii) of the
proof). -/
theorem exists_characters_of_generalized {X : Type u} [TopologicalSpace X] [MulAction T X]
    {d : Subgroup T → ℕ} (hX : Generalized X d) :
    ∃ (m m' : ℕ) (χ : Fin m → T →ₜ* Circle) (χ' : Fin m' → T →ₜ* Circle),
      (∀ i, Function.Surjective (χ i)) ∧ (∀ i, Function.Surjective (χ' i)) ∧
        ∀ L : Subgroup T, IsClosed (L : Set T) →
          d L + 2 * count χ' L = d ⊤ + 2 * count χ L := by
  have := hT.isTopologicalGroup
  have := hX.continuous
  have : T2Space X := t2Space_of_generalized hX
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hT
  obtain ⟨K, n, hn⟩ := hX.bounded
  have := Lashof.paracompact_of_complex K
  exact exists_characters_of_paracompact hT
    (fun _ hS => finitistic_orbitQuotient e K hn hS) (finite_stabilizers hX.orbitTypes) hX.spheres

omit [CompactSpace T] [ConnectedSpace T] hT in
/-- The unit sphere of a sum of characters has the type of a linear sphere. -/
theorem mk_charRep_mem_linearTypes {m : ℕ} (χ : Fin m → T →ₜ* Circle) :
    mk (G := T) (RepSphere (charRep.{u} χ)) ∈ linearTypes T :=
  ⟨_, _, _, inferInstance, charRep.{u} χ, inferInstance, rfl⟩

/-- **Homotopy representations of a torus are stably linear**: after the join with a linear sphere
they are equivalent to a linear sphere. The number of cells is arbitrary (T. tom Dieck,
*Transformation Groups*, III (5.16)). -/
theorem exists_stable_linear_of_geometric {X : GSpaceCat T} {d : Subgroup T → ℕ}
    (hX : Geometric X d) :
    ∃ a ∈ linearTypes T, ∃ b ∈ linearTypes T, mk (G := T) X + a = b := by
  have := hT.isTopologicalGroup
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hT
  obtain ⟨m, m', χ, χ', hχ, hχ', h⟩ := exists_characters_of_generalized hT hX.toGeneralized
  let S := RepSphere (trivialSphereRep T (d ⊤))
  have hS : Geometric S (RepSphere.dim (trivialSphereRep T (d ⊤))) :=
    (ordinary_repSphere_of_finite _ hT (finiteComplex_trivialSphere T _)).toGeometric
  have he := gHomotopyEquivalent_join e hχ' hχ hX hS fun L hL => by
    rw [dim_trivialSphereRep, h L hL]
  have hp {m : ℕ} (χ : Fin m → T →ₜ* Circle) :
      GHomotopyEquivalent T (PolySphere χ) (RepSphere (charRep.{u} χ)) := by
    obtain ⟨e, he⟩ := exists_homeomorph_repSphere χ
    exact .of_homeomorph e he
  refine ⟨mk (RepSphere (charRep.{u} χ')), mk_charRep_mem_linearTypes χ',
    mk S + mk (RepSphere (charRep.{u} χ)),
    add_mem ⟨_, _, _, inferInstance, trivialSphereRep T (d ⊤), inferInstance, rfl⟩
      (mk_charRep_mem_linearTypes χ), ?_⟩
  rw [mk_add_mk, mk_add_mk]
  refine mk_eq_mk.mpr ?_
  exact ((PairJoin.gHomotopyEquivalent (.refl _ _) (hp χ')).symm.trans he).trans
    (PairJoin.gHomotopyEquivalent (.refl _ _) (hp χ))

omit [CompactSpace T] [ConnectedSpace T] hT in
/-- If the spaces with the property `P` are stably linear, then every element of the group of the
monoid they generate is a difference of linear spheres. -/
theorem map_linear_surjective_of_stable
    {P : GSpaceCat T → (Subgroup T → ℕ) → Prop} (hle : linearTypes T ≤ generatedTypes T P)
    (h : ∀ X d, P X d → ∃ a ∈ linearTypes T, ∃ b ∈ linearTypes T, mk (G := T) X + a = b) :
    Function.Surjective (RepGroup.map hle) := by
  let F := RepGroup.map hle
  have key (a : GHType T) (ha : a ∈ generatedTypes T P) : RepGroup.of ⟨a, ha⟩ ∈ F.range := by
    induction ha using AddSubmonoid.closure_induction with
    | mem a ha =>
      obtain ⟨X, d, rfl, hX⟩ := ha
      obtain ⟨a, ha, b, hb, h⟩ := h X d hX
      refine ⟨RepGroup.of ⟨b, hb⟩ - RepGroup.of ⟨a, ha⟩, ?_⟩
      rw [map_sub, RepGroup.map_of, RepGroup.map_of, sub_eq_iff_eq_add, ← map_add]
      exact congrArg _ (Subtype.ext h.symm)
    | zero => exact (map_zero (RepGroup.of (A := generatedTypes T P))).symm ▸ zero_mem _
    | add a b ha hb iha ihb =>
      have h1 := add_mem iha ihb
      rw [← map_add] at h1
      exact h1
  intro x
  induction x using AddLocalization.ind with | H q =>
  rw [mk_eq_of_sub_of]
  exact sub_mem (key _ q.1.2) (key _ q.2.1.2)

/-- **The group `V^∞(T)` of a torus** (T. tom Dieck, *Transformation Groups*, III (5.16)):
`J(T, 𝔏) → V^∞(T)` is an isomorphism. -/
theorem map_linear_repTypes_bijective :
    Function.Bijective
      (RepGroup.map ((linearTypes_le_finiteRepTypes hT).trans (finiteRepTypes_le T))) :=
  have := hT.isTopologicalGroup
  ⟨map_linear_injective _ ((repTypes_le T).trans (generalizedRepTypes_le T)),
    map_linear_surjective_of_stable _ fun _ _ h =>
      exists_stable_linear_of_geometric hT h.toGeometric⟩

/-- **`V(T) → V^∞(T)` is an isomorphism for a torus `T`** (T. tom Dieck, *Transformation Groups*,
III (5.16)). -/
theorem map_finiteRepTypes_bijective :
    Function.Bijective (RepGroup.map (finiteRepTypes_le T)) := by
  have h := map_linear_repTypes_bijective hT
  rw [← RepGroup.map_comp (linearTypes_le_finiteRepTypes hT) (finiteRepTypes_le T)] at h
  exact (Function.Bijective.of_comp_iff _ (map_linear_bijective hT)).mp h

end TopComb.TorusRep
