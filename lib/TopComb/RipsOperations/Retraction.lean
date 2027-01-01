module

public import TopComb.RipsOperations.Lift

/-!
# Recovering projective space from small Rips transitions

Lifting the vertices to coherent unit vectors gives a barycenter map into
projective space on every closed simplex. Two such lifts differ only by a
global sign, so these maps glue. Sampling at any earlier positive scale
gives a right inverse up to homotopy.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric
open TopComb.OperationStability TopComb.Persistence
open Real NormedSpace TauCeti Topology
open TauCeti.RealProjectiveSpace
open scoped Classical RealInnerProductSpace

namespace TopComb.RipsOperations

namespace Projective

variable {n : ℕ} {X : Type} [MetricSpace X] {r s : ℝ} {P : Projective X n}

namespace Coherent

variable {a b : Finset (Vert X r)} {v w : Vert X r → Surface n}

theorem mono (h : P.Coherent a v) (hba : b ⊆ a) : P.Coherent b v :=
  ⟨h.projects, fun i hi j hj => h.positive i (hba hi) j (hba hj)⟩

theorem avg_ne {z : VR X r} (h : P.Coherent z.val.support v) : avg v z ≠ 0 := by
  obtain ⟨i, hi⟩ := support_nonempty z
  exact TopComb.RipsOperations.avg_ne v z (v i) (h.positive i hi)

theorem unique_sign (hv : P.Coherent a v) (hw : P.Coherent a w) (ha : a.Nonempty) :
    (∀ i ∈ a, v i = w i) ∨ (∀ i ∈ a, v i = -w i) := by
  have he (i) := (mk_eq_mk_iff n _ _).mp ((hv.projects i).trans (hw.projects i).symm)
  obtain ⟨i, hi⟩ := ha
  rcases he i with h | h
  · left
    intro j hj
    refine (he j).resolve_right (fun hj' => ?_)
    have hh := hv.positive i hi j hj
    rw [h, hj', neg_val, inner_neg_right] at hh
    linarith [hw.positive i hi j hj]
  · right
    intro j hj
    refine (he j).resolve_left (fun hj' => ?_)
    have hh := hv.positive i hi j hj
    rw [h, hj', neg_val, inner_neg_left] at hh
    linarith [hw.positive i hi j hj]

theorem agree {z : VR X r} (hv : P.Coherent z.val.support v)
    (hw : P.Coherent z.val.support w) :
    RealProjectiveSpace.mk n (radial _ hv.avg_ne) =
      RealProjectiveSpace.mk n (radial _ hw.avg_ne) := by
  apply (mk_eq_mk_iff n _ _).mpr
  rcases hv.unique_sign hw (support_nonempty z) with he | he
  · left
    apply Subtype.ext
    change normalize (avg v z) = normalize (avg w z)
    congr 1
    rw [avg, avg]
    exact Finset.sum_congr rfl (fun i hi => by rw [he i hi])
  · right
    apply Subtype.ext
    change normalize (avg v z) = -normalize (avg w z)
    rw [← normalize_neg]
    congr 1
    rw [avg, avg, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi => by rw [he i hi, neg_val, smul_neg])

end Coherent

variable (P) (hr : r ≤ 2 * π / 3)

/-- The projective class of the radial projection in a coherent lift. -/
def centerFun (z : VR X r) : RealProjectiveSpace n :=
  RealProjectiveSpace.mk n (radial _
    ((P.exists_coherent hr (support_mem (K X r) z)).choose_spec.avg_ne))

theorem center_eq (z : VR X r) {v} (h : P.Coherent z.val.support v) :
    P.centerFun hr z = RealProjectiveSpace.mk n (radial _ h.avg_ne) :=
  (P.exists_coherent hr (support_mem (K X r) z)).choose_spec.agree h

/-- The projective barycenter is continuous for the weak topology. -/
def center : C(VR X r, RealProjectiveSpace n) :=
  ⟨P.centerFun hr, by
    apply continuous_iff_faceInclusion.mpr
    intro σ
    obtain ⟨v, hv⟩ := P.exists_coherent hr σ.property
    have h (z) : P.Coherent (((K X r).faceInclusion σ z).val.support) v := by
      apply hv.mono
      rw [faceInclusion_val]
      exact StandardSimplex.support_subset z
    exact ((continuous_mk n).comp (continuous_radial
      ((continuous_avg v).comp ((K X r).continuous_faceInclusion σ))
      (fun z => (h z).avg_ne))).congr (fun z => (P.center_eq hr _ (h z)).symm)⟩

theorem center_acute (z : VR X r) (u : Surface n)
    (hu : ∀ i ∈ z.val.support,
      dist (P.coord.symm (RealProjectiveSpace.mk n u)) i.val < 2 * π / 3) :
    ⟪u.val, (rep (P.center hr z)).val⟫ ≠ 0 := by
  have h := P.coherent_orient hr (support_mem (K X r) z) u hu
  have hp := radial_inner (P.orient u) z u h.avg_ne (le_refl (0 : ℝ))
    (fun i hi => lt_trans (by norm_num) (P.close_orient (hu i hi)))
  change ⟪u.val, (rep (P.centerFun hr z)).val⟫ ≠ 0
  rw [P.center_eq hr z h]
  rcases rep_mk (radial _ h.avg_ne) with he | he
  · rw [he]
    exact hp.ne'
  · rw [he, neg_val, inner_neg_right]
    exact neg_ne_zero.mpr hp.ne'

include P hr in
/-- For all positive scales through `2π/3` the identity on real projective
space factors up to homotopy through the Rips transition. -/
theorem retract (hs : 0 < s) (hsr : s ≤ r) :
    ∃ f : C(RealProjectiveSpace n, VR X s), ∃ g : C(VR X r, RealProjectiveSpace n),
      (ContinuousMap.id _).Homotopic (g.comp ((inc X hsr).comp f)) := by
  have : CompactSpace X := P.coord.symm.compactSpace
  obtain ⟨f, hf⟩ := sample X hs (show 0 < s/2 by linarith) (by linarith)
  refine ⟨f.comp (P.coord.symm : C(_, X)), P.center hr, nonorthogonal_homotopy _ ?_⟩
  intro u
  let x := P.coord.symm (RealProjectiveSpace.mk n u)
  apply P.center_acute hr (inc X hsr (f x)) u
  intro i hi
  obtain ⟨j, hj, he⟩ := mem_inc hsr (f x) hi
  rw [← he]
  exact (hf x j hj).trans_le (by linarith)

end Projective

end TopComb.RipsOperations
