module

public import TopComb.Index.Connectivity
public import TopComb.Covering.Pullback
public import TopComb.Covering.SphericalQuotient
public import TopologicalFLM.PrincipalCover
public import TopologicalFLM.Projective

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.ConnectedCover
open TopComb TopComb.ConnectedCover

open Set Topology Examples
variable {E B V G : Type*} [TopologicalSpace B] [MetricSpace E] [Group G] [Fintype G]
variable {d : ℕ}

theorem principal_dominated [MulAction G E] {p : C(E,B)} (hp : IsQuotientCoveringMap p G)
    (t : G) (ht : t*t=1) (ht' : t ≠ 1) (hd : CoindexGE (action hp t) d)
    [Fintype V] (K : AbstractSimplicialComplex V) (f : C(B,K.Realization)) (g : C(K.Realization,B))
    (hh : (ContinuousMap.id _).Homotopic (g.comp f)) : Bound d (Fintype.card G) (Fintype.card V) := by
  classical
  have := (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric K.Realization
  have : NormalSpace (Pull hp g) := inferInstanceAs (NormalSpace {w : K.Realization × E // g w.1 = p w.2})
  have hv : Nonempty V := by
    obtain ⟨u,_⟩ := hd
    obtain ⟨x⟩ := sphere_nonempty d
    obtain ⟨i,_⟩ := Stars.covered K (f (p (u x)))
    exact ⟨i⟩
  have h := (Pull.coindex hp g t ht hd f hh).le_index.trans
    (principal (Pull.quotient hp g) t ht ht' (Stars.star K) (Stars.open_star K)
      (Stars.covered K) (Stars.single K) (Stars.overlap K))
  exact bound Fintype.card_pos Fintype.card_pos (WithTop.coe_le_coe.mp h)

/-- An even-order principal cover with a (d-1)-connected total space. -/
theorem principal_even [MulAction G E] {p : C(E,B)} (hp : IsQuotientCoveringMap p G)
    (heven : 2 ∣ Fintype.card G) (hd : ConnectedBelow E d)
    [Fintype V] (K : AbstractSimplicialComplex V) (e : ContinuousMap.HomotopyEquiv K.Realization B) :
    Bound d (Fintype.card G) (Fintype.card V) := by
  obtain ⟨t,ht,ht'⟩ := involution heven
  exact principal_dominated hp t ht ht' (coindex (by intro x; simp [action,←mul_smul,ht]) hd)
    K e.invFun e.toFun e.right_inv.symm

/-- Remark 15 for any free continuous action of a finite group of even order.
The quotient can be replaced by any space homotopy equivalent to it. -/
theorem spherical_even (d : ℕ) [MulAction G (Sphere d)] [ContinuousConstSMul G (Sphere d)]
    (free : ∀ (t : G) (x : Sphere d), t • x = x → t = 1) (heven : 2 ∣ Fintype.card G)
    [Fintype V] (K : AbstractSimplicialComplex V)
    (e : ContinuousMap.HomotopyEquiv K.Realization (Quotient (MulAction.orbitRel G (Sphere d)))) :
    Bound d (Fintype.card G) (Fintype.card V) := by
  have : IsCancelSMul G (Sphere d) := isCancelSMul_iff_eq_one_of_smul_eq.mpr free
  let p : C(Sphere d,Quotient (MulAction.orbitRel G (Sphere d))) := ⟨Quotient.mk _,continuous_quot_mk⟩
  have hp : IsQuotientCoveringMap p G := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  obtain ⟨t,ht,ht'⟩ := involution heven
  exact principal_dominated hp t ht ht' (sphere_coindex _ (by intro x; simp [action,←mul_smul,ht]))
    K e.invFun e.toFun e.right_inv.symm

/-- Corollary 25 for double covers, with C₁ = 16. -/
theorem double_cover [Fintype V] (K : AbstractSimplicialComplex V) (hn : 2 ≤ Fintype.card V)
    {p : C(E,K.Realization)} {τ : C(E,E)} (hp : IsDoubleCover p τ) (hd : ConnectedBelow E d) :
    (d : ℝ) ≤ 16*Real.log (Fintype.card V : ℝ)^2 ∧
      Real.exp (Real.sqrt ((d : ℝ)/16)) ≤ (Fintype.card V : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h := (coindex hp.involutive hd).le_index.trans (IsDoubleCover.index_of_triangulation hp K (Homeomorph.refl _))
  exact ConnectedCover.uniform hn (bound (by decide) Fintype.card_pos (by simpa using WithTop.coe_le_coe.mp h))
end TopologicalFLM.ConnectedCover
