module

public import TopComb.OddMaps.RipsUpper
public import TopComb.Rips.Critical.CriticalScale
public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Convex.LimitCombination

@[expose] public section

/-!
# Zeros in small simplices from the coindex of a Vietoris–Rips complex

If the antipodal action on the Vietoris–Rips complex `VR(M; r)` of a model `M` on `Sᵈ` has
coindex at least `m`, then every odd vertex map `F` to `ℝᵐ` has the origin in the convex hull
of its values on some simplex (`TopComb.Rips.exists_face_zero_mem_convexHull`): the affine
extension of `F` over the realization is odd, so by Borsuk–Ulam it has a zero, and the support of
the zero is a simplex. For a continuous odd map `f : Sᵈ → ℝᵐ` on the geodesic sphere and a scale
`r₀ < π` with `c_{d,m} ≤ r₀` (the critical scale `TopComb.Rips.cnk`), compactness gives a finite
set of diameter at most `r₀` with the origin in the convex hull of its image
(`TopComb.Rips.exists_finset_diam_le_of_cnk_le`).

This is the Borsuk–Ulam step in the proofs of Theorems 1–3 of arXiv:1907.06276 (H. Adams,
J. Bush, F. Frick), with the weak realization of the Vietoris–Rips complex in place of the
metric thickening.
-/

noncomputable section

open Set AbstractSimplicialComplex

namespace TopComb.Rips

/-- **Zeros in simplices.** If the antipodal action on `VR(M; r)` has coindex at least `m`, every
odd vertex map `F : V → ℝᵐ` has the origin in the convex hull of its values on a simplex of
`VR(M; r)`, that is, on a nonempty finite vertex set of pairwise angles at most `r`. -/
theorem exists_face_zero_mem_convexHull {d m : ℕ} {V : Type*} (M : Model d V) {r : ℝ}
    (hr : r < Real.pi) (h0 : 0 ≤ r) (hc : CoindexGE (action M hr h0) m)
    (F : V → EuclideanSpace ℝ (Fin m)) (hF : ∀ v, F (M.s v) = -F v) :
    ∃ A : Finset V, A.Nonempty ∧ (∀ a ∈ A, ∀ b ∈ A, θ (M.v a) (M.v b) ≤ r) ∧
      (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ (F '' A) := by
  classical
  let K := vr M hr h0
  let g := OddMaps.affineExtension K F
  obtain ⟨x, hx⟩ := hc.exists_eq (f := fun x => (g x).ofLp)
    ((PiLp.continuous_ofLp 2 _).comp g.continuous)
  have hodd : g (action M hr h0 x) = -g x :=
    OddMaps.affineExtension_odd (refl M hr h0) F hF x
  have hx' : g x = g (action M hr h0 x) := WithLp.ofLp_injective 2 hx
  have hz : g x = 0 := by
    rw [hodd] at hx'
    have h2 : (2 : ℝ) • g x = 0 := by rw [two_smul]; nth_rewrite 2 [hx']; simp
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hface := support_mem K x
  refine ⟨x.1.support, hface.1, fun a ha b hb => hface.2 a ha b hb, ?_⟩
  have hsum : ∑ v ∈ x.1.support, x.1 v = 1 := Realization.sum_eq_one K x
  have hval : ∑ v ∈ x.1.support, x.1 v • F v = 0 := hz
  rw [← hval]
  refine (convex_convexHull ℝ _).sum_mem (fun v _ => Realization.nonneg K x v) hsum
    fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩

/-- **Zeros in small subsets of the geodesic sphere.** If the antipodal action on
`VR(Sᵈ; r)` has coindex at least `m`, every odd map `f : Sᵈ → ℝᵐ` has the origin in the convex
hull of its values on a finite set of pairwise geodesic distances at most `r`. -/
theorem exists_finset_zero_mem_convexHull_of_coindex {d m : ℕ} {r : ℝ} (hr : r < Real.pi)
    (h0 : 0 ≤ r) (hc : CoindexGE (action (whole d) hr h0) m)
    (f : GeoSphere d → EuclideanSpace ℝ (Fin m)) (hf : ∀ x, f (-x) = -f x) :
    ∃ A : Finset (GeoSphere d), (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ r) ∧
      (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ (f '' A) := by
  obtain ⟨A, -, hA, h⟩ := exists_face_zero_mem_convexHull (whole d) hr h0 hc
    (fun v => f (GeoSphere.ofSphere v)) (fun v => hf (GeoSphere.ofSphere v))
  exact ⟨A, hA, h⟩

/-- **Zeros in sets of small diameter from the critical scale.** If `c_{d,m} ≤ r₀ < π`, every
continuous odd map `f : Sᵈ → ℝᵐ` on the geodesic sphere has the origin in the convex hull of its
values on a finite set of diameter at most `r₀`. -/
theorem exists_finset_diam_le_of_cnk_le {d m : ℕ} {r₀ : ℝ} (hr₀ : r₀ < Real.pi)
    (h : cnk d m ≤ r₀) (f : C(GeoSphere d, EuclideanSpace ℝ (Fin m)))
    (hf : ∀ x, f (-x) = -f x) :
    ∃ A : Finset (GeoSphere d), Metric.diam (A : Set (GeoSphere d)) ≤ r₀ ∧
      (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ (f '' A) := by
  refine exists_finset_diam_le_of_forall_lt f.continuous ((cnk_nonneg d m).trans h)
    fun r hr => ?_
  set s := min r ((r₀ + Real.pi) / 2) with hs
  have hsr : s ≤ r := min_le_left _ _
  have hsπ : s < Real.pi := (min_le_right _ _).trans_lt (by linarith)
  have hcs : cnk d m < s := lt_min (h.trans_lt hr) (by linarith)
  obtain ⟨A, hA, h0⟩ := exists_finset_zero_mem_convexHull_of_coindex hsπ _
    (coindex_of_cnk_lt hcs hsπ) f hf
  exact ⟨A, fun a ha b hb => (hA a ha b hb).trans hsr, h0⟩

end TopComb.Rips
