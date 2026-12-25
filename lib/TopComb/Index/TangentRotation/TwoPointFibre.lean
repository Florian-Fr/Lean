module

public import TopComb.Index.EquivHopf.OrbitIndex
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# The degree of a map with a symmetric fibre of two points

Let `f : X → Y` be a map between closed connected oriented manifolds of the same dimension, and let
`A` and `B` be homeomorphisms of `X` and `Y` with `f ∘ A² = B² ∘ f`. The squares `A²` and `B²` have
degree `1`, so `f` has the same local index at `p` and at `A² p` if `B²` fixes `f(p)`. If the fibre
of `f(p)` consists of the two points `p` and `A² p`, and if `f` is injective near `p`, the degree of
`f` is `2` or `-2` (`degree_eq_two_or_eq_neg_two`).
-/

@[expose] public section

noncomputable section


namespace TopComb.TangentRotation

open Module Set Topology TauCeti TauCeti.HomologicalOrientation OrientationCalculus

variable {X Y E F : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F Y]
  {n : ℕ} (oX : HomologicalOrientation X E n) (oY : HomologicalOrientation Y F n)
  (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

include hE in
/-- The square of a homeomorphism has local index `1` at every point. -/
theorem localIndex_trans_self (A : X ≃ₜ X) (x : X) :
    oX.localIndex oX (A.trans A : C(X, X)) x = 1 := by
  rw [← EquivHopf.degree_eq_localIndex_homeomorph oX hE (A.trans A) x]
  have h : (A.trans A : C(X, X)) = (A : C(X, X)).comp A := ContinuousMap.ext fun _ => rfl
  rw [h, oX.degree_comp oX oX hE hE hE A.isProperMap A.isProperMap]
  rcases EquivHopf.degree_homeomorph oX oX hE hE A with h | h <;> rw [h] <;> norm_num

include hE hF in
/-- The local index is unchanged by squares of homeomorphisms. -/
theorem localIndex_apply_apply (f : C(X, Y)) (A : X ≃ₜ X) (B : Y ≃ₜ Y)
    (h : ∀ x, f (A (A x)) = B (B (f x))) (x : X) :
    oX.localIndex oY f (A (A x)) = oX.localIndex oY f x := by
  have hk : (oX.comap (A.trans A).isOpenEmbedding).localIndex
      (oY.comap (B.trans B).isOpenEmbedding) f x = oX.localIndex oY f (A (A x)) :=
    localIndex_comap hF oX oY (A.trans A).isOpenEmbedding (B.trans B).isOpenEmbedding
      (Filter.Eventually.of_forall h)
  rw [← hk, comap_eq_self_of_localIndex oX hE (A.trans A).isOpenEmbedding x
      (localIndex_trans_self oX hE A x),
    comap_eq_self_of_localIndex oY hF (B.trans B).isOpenEmbedding (f x)
      (localIndex_trans_self oY hF B (f x))]

include hF in
/-- **The degree of a map with a symmetric fibre of two points.** Let `f ∘ A² = B² ∘ f` for
homeomorphisms `A` and `B`. If the fibre of `f` through `p` consists of the two points `p` and
`A² p`, and if `f` is injective on a neighbourhood of `p`, the degree of `f` is `2` or `-2`. -/
theorem degree_eq_two_or_eq_neg_two [CompactSpace X] (f : C(X, Y)) (A : X ≃ₜ X) (B : Y ≃ₜ Y)
    (h : ∀ x, f (A (A x)) = B (B (f x))) {p : X} (hp : A (A p) ≠ p)
    (hfib : f ⁻¹' {f p} = {p, A (A p)}) {U : Set X} (hU : IsOpen U) (hpU : p ∈ U)
    (hinj : InjOn f U) : oX.degree oY hE f = 2 ∨ oX.degree oY hE f = -2 := by
  classical
  have hfin : (f ⁻¹' {f p}).Finite := hfib ▸ (finite_singleton _).insert _
  have hs : hfin.toFinset = {p, A (A p)} := by
    ext x
    rw [Finite.mem_toFinset, hfib]
    simp
  rw [oX.degree_eq_sum_localIndex oY hE hF f.continuous.isProperMap hfin, hs,
    Finset.sum_pair hp.symm,
    localIndex_apply_apply oX oY hE hF f A B h p]
  have hloc : IsLocalHomeomorphOn f U :=
    (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict U).2 fun x hx =>
      ⟨U, hU.mem_nhds hx, hU.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
        f.continuous.continuousOn hinj (hE.trans hF.symm)⟩
  rcases oX.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oY hF hloc hpU with h | h <;>
    rw [h] <;> norm_num

end TopComb.TangentRotation
