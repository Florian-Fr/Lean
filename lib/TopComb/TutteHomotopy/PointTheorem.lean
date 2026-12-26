module

public import TopComb.TutteHomotopy.FanoMinors
public import TopComb.PolygonComplexes.SimplyConnected
public import TopComb.MatroidGeometry.UniformMatroid

/-!
# Tutte's homotopy theorem for a geometric lattice and a point

* `TopComb.TutteHomotopy.connected_pointGraph`: **the path theorem**: the Tutte graph of `L` and `a`
  is connected if the points different from `a` have no separation.
* `TopComb.TutteHomotopy.connected_pointGraph_of_forall`: the graph is also connected if no two
  copoints that intersect in a coline cover all points different from `a`.
* `TopComb.TutteHomotopy.homotopic_pointGraph`, `TopComb.TutteHomotopy.isConnBelow_iff`: **the
  homotopy theorem**: any two walks with the same ends are homotopic, and the Tutte complex is
  1-connected if and only if the Tutte graph is connected.
* `TopComb.TutteHomotopy.homotopic_pointGraph_of_not_hasFanoDualMinor`,
  `TopComb.TutteHomotopy.tutteCycles_eq_planarCycles`: squares of corank four do not occur if there
  is no minor isomorphic to the dual of the Fano matroid.
* `TopComb.TutteHomotopy.homotopic_pointGraph_of_forall`: the special case without covering pairs.
* `TopComb.TutteHomotopy.not_connected_pointGraph_uniform`: the Tutte graph of the line with three
  points is not connected.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6.
* W. T. Tutte, *A homotopy theorem for matroids. I, II*, Trans. Amer. Math. Soc. 88 (1958).
* M. Baker, T. Jin, O. Lorscheid, *A modern perspective on Tutte's homotopy theorem*,
  arXiv:2601.02582.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex SimpleGraph Matroid TopologicalSpace
  TopComb.PolygonComplexes TopComb.MatroidGeometry

namespace TopComb.TutteHomotopy

section Definitions

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- **The boundaries of the 2-cells of the Tutte complex**: the triangles whose intersection has
corank at most three, the squares that satisfy `IsPlanarSquare`, and the squares of corank four that
satisfy `IsCorankFourSquare`. -/
def tutteCycles (a : L) : Set (pointGraph a).Subgraph :=
  planarCycles a ∪ squareCycles a (IsCorankFourSquare a)

/-- **A separation of the points different from `a`**: two flats that contain all points different
from `a`, both of which contain such a point, and whose ranks have at most the sum `rk ⊤`. -/
def IsSeparableOff (a : L) : Prop :=
  ∃ X Y : L, (∃ p, IsAtom p ∧ p ≠ a ∧ p ≤ X) ∧ (∃ p, IsAtom p ∧ p ≠ a ∧ p ≤ Y) ∧
    (∀ p, IsAtom p → p ≠ a → p ≤ X ∨ p ≤ Y) ∧ rk X + rk Y ≤ rk (⊤ : L)

theorem isCycleFamily_tutteCycles (a : L) : IsCycleFamily (tutteCycles a) :=
  (isCycleFamily_planarCycles a).union (isCycleFamily_squareCycles a _)

end Definitions

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] [IsUpperModularLattice L]
  [IsAtomistic L] {a : L} {𝒞 : Set (pointGraph a).Subgraph}

/-! ### Connectivity of the Tutte graph -/

theorem nonempty_pointCopoint (ha : IsAtom a) : Nonempty (PointCopoint a) :=
  let ⟨H, hH, _, haH⟩ := exists_coatom_not_le (x := ⊥) ha fun h => ha.1 (le_bot_iff.1 h)
  ⟨⟨H, hH, haH⟩⟩

omit [IsUpperModularLattice L] in
theorem subsingleton_pointCopoint (htop : ¬ IsOff a (⊤ : L)) : Subsingleton (PointCopoint a) :=
  ⟨fun X Y => Subtype.ext (eq_of_not_isOff_top htop X.2.1 Y.2.1 X.2.2 Y.2.2)⟩

theorem preconnected_of_pointCut
    (h : IsOff a (⊤ : L) → (tutteGraph (pointCut a)).Preconnected) :
    (pointGraph a).Preconnected := by
  intro X Y
  by_cases htop : IsOff a (⊤ : L)
  · exact (h htop (ofCopoint htop X) (ofCopoint htop Y)).map (toCopointHom htop)
  · have := subsingleton_pointCopoint htop
    exact Subsingleton.elim X Y ▸ .rfl

omit [IsAtomistic L] in
theorem indecomposable_bot_of_not_isSeparableOff (htop : IsOff a (⊤ : L))
    (h : ¬ IsSeparableOff a) : Indecomposable (⊥ : PointDeletion a) := by
  rintro ⟨X, Y, hX, hY, hc, hr⟩
  obtain ⟨p, hp, hpa, hpX, -⟩ := PointDeletion.exists_atom_of_lt hX
  obtain ⟨q, hq, hqa, hqY, -⟩ := PointDeletion.exists_atom_of_lt hY
  refine h ⟨X.1, Y.1, ⟨p, hp, hpa, hpX⟩, ⟨q, hq, hqa, hqY⟩, PointDeletion.covering_iff.1 hc, ?_⟩
  rw [rk_pointDeletion, rk_pointDeletion, rk_top_pointDeletion htop] at hr
  have : rk (⊥ : PointDeletion a) = 0 := by simp [rk]
  omega

/-- **Tutte's path theorem** for the Tutte graph of a geometric lattice `L` and a point `a`: the
graph is connected if there is no separation of the points different from `a`. -/
theorem connected_pointGraph (ha : IsAtom a) (h : ¬ IsSeparableOff a) :
    (pointGraph a).Connected :=
  { preconnected := preconnected_of_pointCut fun htop => tutteGraph_preconnected
      (isModularCut_pointCut a) (indecomposable_bot_of_not_isSeparableOff htop h)
    nonempty := nonempty_pointCopoint ha }

/-- If no two copoints without `a` that intersect in a coline cover all points different from `a`,
the same holds for the coatoms outside of the modular cut. -/
theorem not_covering_of_forall (htop : IsOff a (⊤ : L))
    (h : ∀ X Y : PointCopoint a, rk (X.1 ⊓ Y.1) + 2 = rk (⊤ : L) →
      ∃ p, IsAtom p ∧ p ≠ a ∧ ¬ p ≤ X.1 ∧ ¬ p ≤ Y.1) (X Y : OffCoatom (pointCut a))
    (hne : X ≠ Y) (hr : rk (X.1 ⊓ Y.1) + 2 = rk (⊤ : PointDeletion a)) :
    ¬ Covering X.1 Y.1 := by
  rw [rk_pointDeletion, rk_top_pointDeletion htop, PointDeletion.coe_inf_of_not_le X.2.2] at hr
  exact ((adj_toCopoint_iff htop).1 ⟨(toCopoint_injective htop).ne hne, hr,
    h (toCopoint htop X) (toCopoint htop Y) hr⟩).2.2

/-- The Tutte graph is connected if no two copoints without `a` that intersect in a coline cover all
points different from `a`. -/
theorem connected_pointGraph_of_forall (ha : IsAtom a)
    (h : ∀ X Y : PointCopoint a, rk (X.1 ⊓ Y.1) + 2 = rk (⊤ : L) →
      ∃ p, IsAtom p ∧ p ≠ a ∧ ¬ p ≤ X.1 ∧ ¬ p ≤ Y.1) : (pointGraph a).Connected :=
  { preconnected := preconnected_of_pointCut fun htop => tutteGraph_preconnected_of_forall
      (isModularCut_pointCut a) (not_covering_of_forall htop h)
    nonempty := nonempty_pointCopoint ha }

/-! ### The homotopy theorem -/

theorem homotopic_of_pointCut_or
    (h : ∀ htop : IsOff a (⊤ : L), ∀ {X Y : OffCoatom (pointCut a)}
      (p q : (tutteGraph (pointCut a)).Walk X Y),
      WalkHomotopic (CellLoop {C | C.map (toCopointHom htop) ∈ 𝒞}) p q)
    {X Y : PointCopoint a} (p q : (pointGraph a).Walk X Y) :
    WalkHomotopic (CellLoop 𝒞) p q := by
  by_cases htop : IsOff a (⊤ : L)
  · exact homotopic_of_pointCut htop (h htop) p q
  · have hs := subsingleton_pointCopoint htop
    cases p with
    | nil =>
      cases q with
      | nil => exact .refl _
      | cons h' _ => exact absurd (hs.elim _ _) h'.1
    | cons h' _ => exact absurd (hs.elim _ _) h'.1

omit [IsAtomistic L] in
theorem isCorankFourSquare_of_isFourthKind (htop : IsOff a (⊤ : L))
    {X Y Z T : PointDeletion a} (h : IsFourthKind (pointCut a) X Y Z T) :
    IsCorankFourSquare a X.1 Y.1 Z.1 T.1 := by
  obtain ⟨P, b, hb, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨h₁, h₂⟩ := pointThetaFrame_of_thetaFrame htop hb
  exact ⟨P.1, fun e => (b e).1, h₁, h₂ _, h₂ _, h₂ _, h₂ _⟩

/-- **Tutte's homotopy theorem**: any two walks with the same ends in the Tutte graph of a geometric
lattice `L` and a point `a` are homotopic, where the elementary homotopies are the insertions of
closed walks `X Y X` and of the boundaries of the 2-cells of the Tutte complex. -/
theorem homotopic_pointGraph {X Y : PointCopoint a} (p q : (pointGraph a).Walk X Y) :
    WalkHomotopic (CellLoop (tutteCycles a)) p q :=
  homotopic_of_pointCut_or (fun htop _ _ p q => homotopic_of_elementary (isModularCut_pointCut a)
    { containsPlanarCycles htop (𝒞 := tutteCycles a) Set.subset_union_left with
      square_four := fun X Y Z T h₁ h₂ h₃ h₄ hXZ hYT h =>
        show _ ∈ tutteCycles a from Or.inr ⟨toCopoint htop X, toCopoint htop Y, toCopoint htop Z,
          toCopoint htop T, (toCopointHom htop).map_adj h₁, (toCopointHom htop).map_adj h₂,
          (toCopointHom htop).map_adj h₃, (toCopointHom htop).map_adj h₄,
          (toCopoint_injective htop).ne hXZ, (toCopoint_injective htop).ne hYT,
          isCorankFourSquare_of_isFourthKind htop h, (Walk.toSubgraph_map _ _).symm⟩ } p q) p q

/-- **The homotopy theorem without squares of corank four**: if there is no minor isomorphic to the
dual of the Fano matroid, the triangles and the squares that satisfy `IsPlanarSquare` suffice. -/
theorem homotopic_pointGraph_of_not_hasFanoDualMinor (ha : IsAtom a) (h : ¬ HasFanoDualMinor L)
    (h𝒞 : planarCycles a ⊆ 𝒞) {X Y : PointCopoint a} (p q : (pointGraph a).Walk X Y) :
    WalkHomotopic (CellLoop 𝒞) p q :=
  homotopic_of_pointCut_or (fun htop _ _ p q => homotopic_of_planar (isModularCut_pointCut a)
    (containsPlanarCycles htop h𝒞)
    (fun _ _ hb => h ((pointThetaFrame_of_thetaFrame htop hb).1.hasFanoDualMinor ha)) p q) p q

/-- **The special case without covering pairs**: if no two copoints without `a` that intersect in a
coline cover all points different from `a`, the triangles and the squares that satisfy
`IsPlanarSquare` suffice. -/
theorem homotopic_pointGraph_of_forall
    (h : ∀ X Y : PointCopoint a, rk (X.1 ⊓ Y.1) + 2 = rk (⊤ : L) →
      ∃ p, IsAtom p ∧ p ≠ a ∧ ¬ p ≤ X.1 ∧ ¬ p ≤ Y.1)
    (h𝒞 : planarCycles a ⊆ 𝒞) {X Y : PointCopoint a} (p q : (pointGraph a).Walk X Y) :
    WalkHomotopic (CellLoop 𝒞) p q :=
  homotopic_of_pointCut_or (fun htop _ _ p q => homotopic_of_forall_adj_coatom
    (isModularCut_pointCut a) (containsPlanarCycles htop h𝒞) (not_covering_of_forall htop h) p q)
    p q

/-- Without a minor isomorphic to the dual of the Fano matroid the triangles and the squares that
satisfy `IsPlanarSquare` are all cells of the Tutte complex. -/
theorem tutteCycles_eq_planarCycles (ha : IsAtom a) (h : ¬ HasFanoDualMinor L) :
    tutteCycles a = planarCycles a := by
  refine Set.union_eq_left.2 ?_
  rintro C ⟨X, Y, Z, T, h₁, h₂, h₃, h₄, -, -, ⟨P, b, hb, -⟩, -⟩
  exact absurd (hb.hasFanoDualMinor ha) h

/-- **The Tutte complex is 1-connected if and only if the Tutte graph is connected.** -/
theorem isConnBelow_iff : IsConnBelow 2 (orderComplex (Cell (tutteCycles a))).Realization ↔
    (pointGraph a).Connected :=
  (isConnBelow_two_cell_iff (isCycleFamily_tutteCycles a)).trans
    ⟨fun h => h.1, fun h => ⟨h, fun p q => homotopic_pointGraph p q⟩⟩

/-! ### The line with three points -/

omit [IsAtomistic L] in
/-- **The Tutte graph of a line with three points is not connected.** -/
theorem not_connected_pointGraph_of_three_points (hr : rk (⊤ : L) = 2) {x y : L} (hx : IsAtom x)
    (hy : IsAtom y) (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y)
    (h : ∀ p, IsAtom p → p = a ∨ p = x ∨ p = y) (ha : IsAtom a) :
    ¬ (pointGraph a).Connected := by
  have hc : ∀ p : L, IsAtom p ↔ IsCoatom p := by
    intro p
    have h₀ : rk (⊥ : L) = 0 := by simp [rk]
    rw [← bot_covBy_iff, covBy_iff_rk, isCoatom_iff_rk, hr, h₀]
    exact ⟨fun h => by have := h.2; omega, fun h => ⟨bot_le, by omega⟩⟩
  have hle : ∀ {p q : L}, IsAtom p → IsAtom q → p ≤ q → p = q := fun hp hq h =>
    (hq.le_iff.1 h).resolve_left hp.1
  intro hG
  obtain ⟨w⟩ := hG.preconnected ⟨x, (hc x).1 hx, fun h => hxa (hle ha hx h).symm⟩
    ⟨y, (hc y).1 hy, fun h => hya (hle ha hy h).symm⟩
  cases w with
  | nil => exact hxy rfl
  | @cons _ Z _ e _ =>
    obtain ⟨hne, -, p, hp, hpa, hpx, hpZ⟩ := e
    rcases h _ ((hc _).2 Z.2.1) with hZ | hZ | hZ
    · exact Z.2.2 hZ.ge
    · exact hne (Subtype.ext hZ.symm)
    · rcases h p hp with rfl | rfl | rfl
      exacts [hpa rfl, hpx le_rfl, hpZ hZ.ge]

/-- **The condition on the points different from `a`**: for the uniform matroid of rank two on three
elements the Tutte graph is not connected, for every point `a`. -/
theorem not_connected_pointGraph_uniform
    {a : Flats (uniformMatroid (Fin 3) 2 (by simp))} (ha : IsAtom a) :
    ¬ (pointGraph a).Connected := by
  obtain ⟨M, hM⟩ : ∃ M, M = uniformMatroid (Fin 3) 2 (by simp) := ⟨_, rfl⟩
  revert a
  rw [← hM]
  intro a ha
  have hind : ∀ I, M.Indep I ↔ I.ncard ≤ 2 := fun I => hM ▸ indep_uniformMatroid
  have hE : M.E = Set.univ := hM ▸ uniformMatroid_ground
  have hnl : ∀ e, M.IsNonloop e := fun e => by
    rw [← indep_singleton, hind, Set.ncard_singleton]
    omega
  let pt : Fin 3 → Flats M := fun e => ⟨M.closure {e}, M.isFlat_closure _⟩
  have hpt : ∀ e, IsAtom (pt e) := fun e => isAtom_closure_singleton (hnl e)
  have hinj : ∀ e f, pt e = pt f → e = f := by
    intro e f h
    by_contra hne
    have h₁ : M.Indep {e, f} := by rw [hind, Set.ncard_pair hne]
    have h₂ : e ∈ M.closure {f} := by
      have : M.closure {e} = M.closure {f} := congrArg Subtype.val h
      exact this ▸ M.mem_closure_self e (hE ▸ Set.mem_univ e)
    exact h₁.notMem_closure_sdiff_of_mem (Set.mem_insert e {f})
      (by rwa [Set.insert_sdiff_of_mem _ (Set.mem_singleton e), Set.sdiff_singleton_eq_self
        (by simpa using hne)])
  have hall : ∀ p : Flats M, IsAtom p → ∃ e, p = pt e := by
    intro p hp
    obtain ⟨x, hxp, hxb⟩ := Set.exists_of_ssubset (show ((⊥ : Flats M) : Set (Fin 3)) ⊂ p from
      hp.bot_lt)
    exact ⟨x, ((hp.le_iff.1 (show pt x ≤ p from closure_subset_of_subset_flat p.2
      (Set.singleton_subset_iff.2 hxp))).resolve_left (hpt x).1).symm⟩
  have hr : rk (⊤ : Flats M) = 2 := by
    rw [rk, height_top_flats, hM, eRank_uniformMatroid]
    rfl
  obtain ⟨e, rfl⟩ := hall a ha
  obtain ⟨f, g, hf, hg, hfg, h⟩ : ∃ f g : Fin 3, f ≠ e ∧ g ≠ e ∧ f ≠ g ∧
      ∀ i, i = e ∨ i = f ∨ i = g := by clear * -; revert e; decide
  refine not_connected_pointGraph_of_three_points hr (hpt f) (hpt g) (fun h => hf (hinj _ _ h))
    (fun h => hg (hinj _ _ h)) (fun h => hfg (hinj _ _ h)) (fun p hp => ?_) ha
  obtain ⟨i, rfl⟩ := hall p hp
  exact (h i).imp (congrArg pt) (Or.imp (congrArg pt) (congrArg pt))

end TopComb.TutteHomotopy
