module

public import TopologicalFLM.FlagBlocks
public import TopologicalFLM.FlagPresentation
public import TopologicalFLM.GrassmannDegreeTwo
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct

/-! Independent two-dimensional blocks give a product of integral degree-two
classes on the full flag manifold that evaluates to one on an integral cycle. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear

/-- Products beginning with the integral unit and using only degree-two classes
pulled back from individual planes of the flag. -/
inductive FlagCup (n : ℕ) : (d : ℕ) → H (Flags n) integers d → Prop
  | one : FlagCup n 0 ((_root_.TopCat.of (Flags n)).singularCohomologyZeroOne (k := ℤ))
  | plane {d z} (i : Fin n) (a : H (CGr i.val n) integers 2) : FlagCup n d z →
      FlagCup n (d+2) (cup (λ_ integers).hom rfl z (pull (flagPlane i) integers 2 a))

private theorem FlagCup.generated {n d : ℕ} {z : H (Flags n) integers d} (p : FlagCup n d z) :
    Generated (Flags n) 2 integers d z := by
  induction p with
  | one => exact .input _ (by decide)
  | plane i a _ ih => exact .mul _ _ ih (.input _ le_rfl)

private def pairsToOne {X : Type} [TopologicalSpace X] {d : ℕ} (z : H X integers d) : Prop :=
  ∃ c, (_root_.TopCat.of X).singularKronecker ℤ d z c = (1 : ℤ)

private theorem push_pair {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}
    (f : C(X,Y)) (a : H Y integers d) (h : pairsToOne (pull f integers d a)) : pairsToOne a := by
  obtain ⟨c,hc⟩ := h
  refine ⟨((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj integers |>.map (_root_.TopCat.ofHom f)) c, ?_⟩
  change (_root_.TopCat.of X).singularKronecker ℤ d (_root_.TopCat.singularCohomologyMap (_root_.TopCat.ofHom f) d a) c = _ at hc
  rw [_root_.TopCat.singularKronecker_naturality] at hc
  exact hc

private theorem unit_pairs (n : ℕ) :
    pairsToOne ((_root_.TopCat.of (Flags n)).singularCohomologyZeroOne (k := ℤ)) := by
  let x := (flags_nonempty n).some
  have he := singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℤ) (X := _root_.TopCat.of (Flags n)) x
  rw [singularCohomologyZeroEval_apply, ModuleCat.comp_apply] at he
  exact ⟨_, he⟩

private theorem line_pairs : ∃ a : H (CGr 1 2) integers 2, pairsToOne a := by
  let b : CGr 1 2 := (finiteGrassmannian.nonempty_iff_le (𝕜 := ℂ)).mpr (by decide : 1 ≤ 2) |>.some
  let h := complexGrassmannHomologyTwo (by decide : 0 < 1) (by decide : 1 < 2) b
  obtain ⟨a,ha⟩ := (_root_.TopCat.of (CGr 1 2)).singularKronecker_surjective integers integers 2
    (ModuleCat.ofHom h.toLinearMap)
  refine ⟨a, h.symm 1, ?_⟩
  rw [ha]
  exact h.apply_symm_apply _

private theorem product_pairs {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}
    {x : H X integers d} {y : H Y integers 2} (hx : pairsToOne x) (hy : pairsToOne y) :
    pairsToOne (cup (λ_ integers).hom rfl (pull (ContinuousMap.fst : C(X×Y,X)) integers d x)
      (pull (ContinuousMap.snd : C(X×Y,Y)) integers 2 y)) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := _root_.TopCat.exists_singularKronecker_singularCup_fst_snd_eq_mul (k := ℤ)
    (_root_.TopCat.of X) (_root_.TopCat.of Y) rfl x y a b
  exact ⟨c, hc.trans (by rw [ha,hb,one_mul])⟩

variable {n : ℕ}
variable (L : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+2)))
variable (J : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+2)))
open scoped InnerProductSpace
variable (hL : L.toLinearMap.range ≤ J.toLinearMap.rangeᗮ)

private theorem FlagCup.extend {d : ℕ} {z : H (Flags n) integers d} (p : FlagCup n d z) :
    ∃ a : H (Flags (n+2)) integers d, FlagCup (n+2) d a ∧
      pull (flagBlockMap L J hL) integers d a = pull ContinuousMap.fst integers d z := by
  induction p with
  | one =>
    refine ⟨_, .one, ?_⟩
    exact (singularCohomologyMap_singularCohomologyZeroOne (k := ℤ) (_root_.TopCat.ofHom (flagBlockMap L J hL))).trans
      (singularCohomologyMap_singularCohomologyZeroOne (k := ℤ)
        (_root_.TopCat.ofHom (ContinuousMap.fst : C(Flags n × CGr 1 2, Flags n)))).symm
  | @plane d z i x _ ih =>
    obtain ⟨a,pa,ha⟩ := ih
    let g := grassmannIsometricMap L i.val
    have : IsIso (pull g integers 2) :=
      (complex_grassmannian_inclusion_connected L i.isLt (by omega)).isIso_singularCohomologyMap
        ℤ ℤ integers (by have := i.isLt; omega : 2 < 2*(n-i.val)+1)
    obtain ⟨y,hy⟩ := (asIso (pull g integers 2)).toLinearEquiv.surjective x
    change pull g integers 2 y = x at hy
    refine ⟨_, .plane i.castSucc.castSucc y pa, ?_⟩
    rw [natural_cup (M := integers), natural_cup (M := integers), ha, ← pull_comp (flagBlockMap L J hL), flagBlock_old_plane,
      pull_comp, pull_comp, hy]

private theorem flag_pair_step (hn : 0 < n) {d : ℕ} {z : H (Flags n) integers d}
    (p : FlagCup n d z) (hz : pairsToOne z) :
    ∃ a : H (Flags (n+2)) integers (d+2), FlagCup (n+2) (d+2) a ∧ pairsToOne a := by
  obtain ⟨L,J,hL⟩ := exists_flag_blocks n
  obtain ⟨a,pa,ha⟩ := p.extend L J hL
  obtain ⟨x,hx⟩ := line_pairs
  have hg := flagBlockHyperplane_connected J hn
  have : IsIso (pull (flagBlockHyperplane J) integers 2) := hg.isIso_singularCohomologyMap ℤ ℤ integers (by decide : 2 < 3)
  obtain ⟨y,hy⟩ := (asIso (pull (flagBlockHyperplane J) integers 2)).toLinearEquiv.surjective x
  change pull _ integers 2 y = x at hy
  refine ⟨_, .plane (Fin.last (n+1)) y pa, push_pair (flagBlockMap L J hL) _ ?_⟩
  rw [natural_cup (M := integers), ha, ← pull_comp (flagBlockMap L J hL), flagBlock_last_plane, pull_comp, hy]
  exact product_pairs hz hx

/-- A product of `⌊n/2⌋` integral degree-two classes on the full complex flag manifold
pairs to one with an integral homology class. -/
theorem flags_integral_cup_length (n : ℕ) :
    ∃ a : H (Flags n) integers (2*(n/2)), FlagCup n (2*(n/2)) a ∧
      ∃ c, (_root_.TopCat.of (Flags n)).singularKronecker ℤ (2*(n/2)) a c = (1 : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => exact ⟨_, .one, unit_pairs _⟩
    | 2 =>
      obtain ⟨x,hx⟩ := line_pairs
      let e := flagsTwoHomeomorph
      let a := pull (flagPlane (1 : Fin 2)) integers 2 x
      have he : (flagPlane (1 : Fin 2)).comp e.symm.toHomotopyEquiv.toFun = ContinuousMap.id _ := by
        ext v : 1
        exact e.apply_symm_apply v
      have ha : pairsToOne a := by
        apply push_pair e.symm.toHomotopyEquiv.toFun
        rw [show pull e.symm.toHomotopyEquiv.toFun integers 2 a = x by
          dsimp only [a]; rw [← pull_comp, he]; simp [pull]]
        exact hx
      refine ⟨_, .plane (1 : Fin 2) x .one, ?_⟩
      have hu : cup (λ_ integers).hom (Nat.zero_add 2) (_root_.TopCat.of (Flags 2)).singularCohomologyZeroOne a = a :=
        (_root_.TopCat.of (Flags 2)).singularCup_singularCohomologyZeroOne_left (Nat.zero_add 2) a
      change pairsToOne (cup (λ_ integers).hom (Nat.zero_add 2) (_root_.TopCat.of (Flags 2)).singularCohomologyZeroOne a)
      rw [hu]
      exact ha
    | k+3 =>
      have ⟨z,p,hz⟩ := ih (k+1) (by omega)
      rw [show 2*((k+3)/2) = 2*((k+1)/2)+2 by omega]
      exact flag_pair_step (by omega : 0 < k+1) p hz

/-- Every finite simplicial model of the full flag manifold satisfies the degree-two
vertex estimate in degree `2⌊n/2⌋`. -/
theorem flags_cup_length_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) (n : ℕ)
    (e : HomotopyEquiv K.Realization (Flags n)) : Estimates 2 (2*(n/2)) (Fintype.card V) := by
  by_cases h : 2*(n/2) = 0
  · rw [h]
    have := flags_nonempty n
    exact estimate_zero K 2 e
  obtain ⟨a,p,c,hc⟩ := flags_integral_cup_length n
  have ha : a ≠ 0 := by intro hz; simp [hz] at hc
  exact homotopy_generated_bound K (nodes K (Nat.pos_of_ne_zero h) (pull_ne e ha)) e p.generated ha

end TopologicalFLM.Geometry
