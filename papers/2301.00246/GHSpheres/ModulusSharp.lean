module

public import TopComb.Rips.Critical.ModulusBounds
public import GHSpheres.RipsSelector

@[expose] public section

/-! # Sharpness of the geodesic modulus bound -/

noncomputable section
namespace GHSpheres

open TopComb.Rips
open TopComb Set Metric
open scoped ENNReal

/-- An attained coindex scale gives an odd function with the same modulus bound. -/
theorem exists_odd_modDisc_le_of_coindex {n k : ℕ} {r : ℝ} (h0 : 0 ≤ r) (hr : r < Real.pi)
    (hc : CoindexGE (Rips.action (Rips.whole n) hr h0) k) :
    ∃ f : GeoSphere k → GeoSphere n, (∀ x, f (-x) = -f x) ∧ modDisc f ≤ ENNReal.ofReal r := by
  obtain ⟨g,hg⟩ := hc
  let u := g.comp (⟨GeoSphere.toSphere, (GeoSphere.homeomorph k).continuous⟩ : C(GeoSphere k, Rips.S k))
  apply lemma77_flag (Rips.graph (Rips.whole n) hr) (Rips.refl _ hr h0) GeoSphere.ofSphere
    (fun _ => rfl) (r := ENNReal.ofReal r) _ u (fun x => hg x.toSphere)
  intro x y h
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal h

/-- Every function with values in the geodesic sphere has modulus at most its diameter. -/
private theorem sphereRange_modDisc_le {X : Type*} [TopologicalSpace X] {n : ℕ} (f : X → GeoSphere n) :
    modDisc f ≤ ENNReal.ofReal Real.pi := by
  apply (modDisc_le_ediam_range f).trans
  apply ediam_le_iff.mpr
  intro x _ y _
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (GeoSphere.dist_le_pi x y)

/-- Theorem 7.6. Odd functions approach the critical coindex scale to arbitrary precision. -/
theorem exists_odd_modDisc_le (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : GeoSphere k → GeoSphere n, (∀ x, f (-x) = -f x) ∧
      modDisc f ≤ ENNReal.ofReal (cnk n k + ε) := by
  classical
  by_cases h : cnk n k + ε ≤ Real.pi
  · obtain ⟨r,h0,hr,lt,hc⟩ := exists_coindex_of_cnk_lt (lt_add_of_pos_right _ hε) h
    obtain ⟨f,odd,hf⟩ := exists_odd_modDisc_le_of_coindex h0 hr hc
    exact ⟨f,odd,hf.trans (ENNReal.ofReal_le_ofReal lt.le)⟩
  · have free (x : GeoSphere k) : -x ≠ x := by
      intro hx
      have hh := GeoSphere.dist_self_neg x
      rw [hx, dist_self] at hh
      exact Real.pi_pos.ne hh
    let f : GeoSphere k → GeoSphere n := fun _ => Classical.arbitrary _
    exact ⟨oddify Neg.neg Neg.neg f, oddify_equivariant neg_neg neg_neg free f,
      (sphereRange_modDisc_le _).trans (ENNReal.ofReal_le_ofReal (le_of_not_ge h))⟩

/-- The critical scale equals the infimum of the moduli of all odd functions. -/
theorem odd_modDisc_iInf_eq_cnk (n k : ℕ) :
    (⨅ (f : GeoSphere k → GeoSphere n) (_ : ∀ x, f (-x) = -f x), modDisc f) =
      ENNReal.ofReal (cnk n k) := by
  apply le_antisymm
  · by_contra! small
    obtain ⟨b,lo,hi⟩ := exists_between small
    have fin : b ≠ ⊤ := (hi.trans_le le_top).ne
    have lt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top fin).mpr lo
    rw [ENNReal.toReal_ofReal (cnk_nonneg n k)] at lt
    obtain ⟨f,odd,hf⟩ := exists_odd_modDisc_le n k (sub_pos.mpr lt)
    rw [add_sub_cancel, ENNReal.ofReal_toReal fin] at hf
    exact hi.not_ge (iInf_le_of_le f (iInf_le_of_le odd hf))
  · exact le_iInf fun f => le_iInf fun hf => cnk_le_modDisc f hf

end GHSpheres
