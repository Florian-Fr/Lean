module

public import TopologicalFLM.CyclicObstruction
public import TopologicalFLM.CellObstructions
public import TauCeti.Topology.CWComplex.Classical.OrbitSpace
public import TauCeti.Topology.Covering.Equivariant

@[expose] public section
noncomputable section

namespace TopologicalFLM.ConnectedCover

open Set Topology TauCeti EquivariantMorse ContinuousMap Postnikov Examples
open Topology.RelCWComplex
open scoped Pointwise

/-- Dold's dimension obstruction for arbitrary nontrivial finite groups and the
finite free CW targets used in the equivariant sampling argument. -/
theorem finite_cell_dold : CellDold := by
  classical
  intro G _ _ _ E _ _ _ _ d hd m Y _ _ hY f hf
  obtain ⟨_, _, _, _, hfin, hdim, hact⟩ := hY
  choose a hfree hmap using hact
  let _ (n : ℕ) := a n
  let _ (n : ℕ) := hfree n
  obtain ⟨t,ht⟩ := exists_ne (1 : G)
  let H := Subgroup.zpowers t
  have : Nontrivial H := ⟨⟨⟨t,Subgroup.mem_zpowers t⟩,1,fun h => ht (congrArg Subtype.val h)⟩⟩
  have : CompactSpace Y := isCompact_univ_iff.mp (CWComplex.isCompact_of_finite (C := (univ : Set Y)))
  let Q := MulAction.orbitRel.Quotient H Y
  let q : C(Y,Q) := ⟨Quotient.mk _,continuous_quot_mk⟩
  have hq : IsQuotientCoveringMap q H := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have moved (g : H) (n : ℕ) (i : cell (univ : Set Y) n) :
      g • openCell n i = openCell n ((g : G) • i) := by
    change (fun y => (g : G) • y) '' (RelCWComplex.map n i '' Metric.ball 0 1) = _
    rw [Set.image_image]
    exact congrArg (fun v : (Fin n → ℝ) → Y => v '' Metric.ball 0 1) (funext (fun x => (hmap n g i x).symm))
  have hc (g : H) (n : ℕ) (i : cell (univ : Set Y) n) :
      ∃ j : cell (univ : Set Y) n, g • openCell n i = openCell n j := ⟨_,moved g n i⟩
  have hfr (g : H) (n : ℕ) (i : cell (univ : Set Y) n) (h : g • openCell n i = openCell n i) : g = 1 := by
    have e := openCell_congr n ((moved g n i).symm.trans h)
    exact Subtype.ext (IsCancelSMul.right_cancel (g : G) 1 i (e.trans (one_smul G i).symm))
  let _ := hq.cwComplexQuotient hc hfr
  have : T2Space Q := hq.t2Space_of_cwComplex hc hfr
  have : CompactSpace Q := inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel H Y)))
  have bound (n : ℕ) (hn : m < n) : IsEmpty (cell (univ : Set Q) n) := by
    have := hdim n hn
    exact ⟨fun i => isEmptyElim (hq.cellQuotientEquiv hc hfr n i)⟩
  let v : E →[H] Y := ⟨f,fun g x => hf g x⟩
  let p : C(E,MulAction.orbitRel.Quotient H E) := ⟨Quotient.mk _,continuous_quot_mk⟩
  have hp : IsQuotientCoveringMap p H := v.isQuotientCoveringMap_orbitRelQuotientMk q f.continuous hq
  exact cyclic_cover_dimension bound hp hd hq f (fun g x => hf g x)

/-- The principal-cover formulation of Dold's obstruction in the paper. -/
theorem finite_dold : DoldInput := finite_cell_dold.toDold

variable {G E B V : Type} [Group G] [Fintype G] [Nontrivial G] [Fintype V]
  [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] (K : AbstractSimplicialComplex V)

/-- The group-independent bound in Corollary 25 with homotopy domination of the base. -/
theorem uniform_dominated_unconditional {p : C(E,B)} (hp : IsQuotientCoveringMap p G)
    {d : ℕ} (hd : ConnectedBelow E d) (hpos : 0 < d) (a : C(B,K.Realization)) (b : C(K.Realization,B))
    (hab : (ContinuousMap.id B).Homotopic (b.comp a)) : Estimates 1 d (Fintype.card V) :=
  uniform_dominated K principal_classification finite_dold hp hd hpos a b hab

/-- Corollary 25 for every nontrivial finite group. -/
theorem principal_uniform_unconditional {p : C(E,K.Realization)} (hp : IsQuotientCoveringMap p G)
    {d : ℕ} (hd : ConnectedBelow E d) (hpos : 0 < d) : Estimates 1 d (Fintype.card V) :=
  principal_uniform K principal_classification finite_dold hp hd hpos

/-- The numerical form of Corollary 25 with the constant from the Postnikov construction. -/
theorem principal_uniform_numeric {p : C(E,K.Realization)} (hp : IsQuotientCoveringMap p G)
    {d : ℕ} (hd : ConnectedBelow E d) (hpos : 0 < d) :
    (d : ℝ) ≤ 110592 * Real.log (Fintype.card V : ℝ)^2 ∧
      Real.exp (Real.sqrt ((d : ℝ) / 110592)) ≤ (Fintype.card V : ℝ) := by
  have hc : Postnikov.constant 1 = 110592 := by norm_num [constant_eq, Nat.factorial]
  simpa only [Estimates,hc] using principal_uniform_unconditional K hp hd hpos

/-- The same order-independent estimate for homotopy triangulations of spherical quotients. -/
theorem spherical_uniform_unconditional (d : ℕ) [MulAction G (Sphere d)] [ContinuousConstSMul G (Sphere d)]
    (free : ∀ (g : G) (x : Sphere d), g • x = x → g = 1)
    (e : HomotopyEquiv K.Realization (Quotient (MulAction.orbitRel G (Sphere d)))) :
    Estimates 1 d (Fintype.card V) :=
  spherical_uniform K principal_classification finite_dold d free e

/-- In the order-dependent spherical bound the remaining external input is Morse density. -/
theorem spherical_explicit_of_density (density : DensityInput) (d : ℕ)
    [MulAction G (Sphere d)] [ContinuousConstSMul G (Sphere d)]
    (free : ∀ (g : G) (x : Sphere d), g • x = x → g = 1)
    (e : HomotopyEquiv K.Realization (Quotient (MulAction.orbitRel G (Sphere d)))) :
    Bound d (Fintype.card G) (Fintype.card V) :=
  spherical_dold_explicit K density finite_cell_dold d free e

end TopologicalFLM.ConnectedCover
