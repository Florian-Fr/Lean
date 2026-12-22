module

public import TopComb.Index.EquivHopf.ConeExtension

/-!
# Invariant neighbourhoods and the zeros of a radial extension

The prescribed set and the frontiers of a finite cover must be disjoint
from the zero set. Shrinking the initial neighbourhood leaves room to
choose the cover, then radial extension keeps all prescribed norms equal
to one.
-/

@[expose] public section

open Set Topology TopologicalSpace Metric TopComb.EquivHopf

namespace KushkuleyBalanov

variable {G X : Type*} [Group G] [Finite G] [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- A closed invariant neighbourhood inside a given invariant open set. -/
theorem exists_invariant_closed_neighbourhood [NormalSpace X] {A R : Set X} (ha : IsClosed A)
    (hr : IsOpen R) (har : A ⊆ R) (hir : ∀ g : G, ∀ x ∈ R, g • x ∈ R) :
    ∃ W : Set X, IsClosed W ∧ A ⊆ interior W ∧ W ⊆ R ∧ ∀ g : G, ∀ x ∈ W, g • x ∈ W := by
  obtain ⟨O, ho, hao, hor⟩ := normal_exists_closure_subset ha hr har
  let W := ⋃ g : G, (fun x => g • x) ⁻¹' closure O
  have hw : IsClosed W := isClosed_iUnion_of_finite fun g =>
    isClosed_closure.preimage (continuous_const_smul g)
  have how : O ⊆ interior W :=
    interior_maximal (fun x hx => mem_iUnion.mpr ⟨1, by simpa using subset_closure hx⟩) ho
  have hwr : W ⊆ R := by
    intro x hx
    obtain ⟨g, hg⟩ := mem_iUnion.mp hx
    simpa using hir g⁻¹ _ (hor hg)
  have hwi (g : G) (x : X) (hx : x ∈ W) : g • x ∈ W := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨k * g⁻¹, ?_⟩
    change (k * g⁻¹) • (g • x) ∈ closure O
    rw [mul_smul, inv_smul_smul]
    exact hk
  exact ⟨W, hw, hao.trans how, hwr, hwi⟩

/-- An equivariant sphere map with a neighbourhood extension has a radial
extension whose invariant zero set avoids the entire prescribed domain. -/
theorem exists_ball_map_of_near [MetrizableSpace X] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
    {S T : Set X} (hS : IsClosed S) (hiS : ∀ g : G, ∀ x ∈ S, g • x ∈ S)
    (ht : IsOpen T) (hst : S ⊆ T) (hit : ∀ g : G, ∀ x ∈ T, g • x ∈ T)
    (t : C(T, sphere (0 : V) 1)) (htG : ∀ g : G, ∀ x : T, t ⟨g • (x : X), hit g x x.2⟩ = g • t x)
    (s : C(S, sphere (0 : V) 1)) (hts : ∀ x, t (inclusion hst x) = s x) :
    ∃ P : C(X, V), (∀ (g : G) x, P (g • x) = radialHomeomorph (Homeomorph.smul g) (P x)) ∧
      (∀ x, ‖P x‖ ≤ 1) ∧ (∀ x : S, P x = (s x : V)) ∧
      (∀ x : X, P x = 0 → x ∈ S → False) ∧ ∀ (g : G) x, x ∈ P ⁻¹' {0} → g • x ∈ P ⁻¹' {0} := by
  obtain ⟨P, hP, hp, hpt, -⟩ := exists_equivariant_cone_extension hS hiS ht hit hst t htG
  have hps (x : ↥S) : P x = (s x : V) := (hpt x).trans (congrArg Subtype.val (hts x))
  have hnz (x : X) (hx : P x = 0) (hx' : x ∈ S) : False := by
    have hh : ‖P x‖ = 1 := (congrArg norm (hps ⟨x, hx'⟩)).trans
      (mem_sphere_zero_iff_norm.mp (s _).2)
    simp [hx] at hh
  have hiZ (g : G) (x : X) (hx : x ∈ P ⁻¹' {0}) : g • x ∈ P ⁻¹' {0} := by
    change P (g • x) = 0
    rw [hP, show P x = 0 from hx, radialHomeomorph_zero]
  exact ⟨P, hP, hp, hps, hnz, hiZ⟩

end KushkuleyBalanov
