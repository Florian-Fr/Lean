module

public import TopComb.Index.HomologicalCoindex
public import TopComb.MetricThickening.Realization
public import TopComb.Rips.Critical.CriticalScale
public import TopComb.Rips.Plateau.Threshold
import TopComb.Homology.HomologyConn
import TopComb.Rips.OrthogonalCircles

/-!
# Upper bounds for the scales `c_{m,n}` from finite subsets of the sphere

Corollary 6.1 of S. Lim, F. Mémoli, Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of
Spheres*, arXiv:2612.10355. Let `A ⊆ S^m` be finite with `A = -A` and `0 ≤ r < π`. If the metric
thickening `K = VR^m(A; r)` is simply connected and `H_i(K; 𝔽₂) = 0` for `0 < i < n`, then there is
an odd map `Sⁿ → VR^m(S^m; r)` (`coindexGE_sphereThickening_of_finset`), and `c_{m,n} ≤ r`
(`threshold_le_of_finset`; `cnk_le_of_finset` for the number defined with the Vietoris–Rips
complexes of `S^m`). No condition on `m` and `n` is needed.

The proof uses the Vietoris–Rips complex of `A`, whose realization is homeomorphic to `K`
(`FlagComplex.toThickeningHomeomorph`). `coindexGE_action_of_modTwo_homology` and
`cnk_le_of_modTwo_homology` are the statements with the conditions on the complex.
-/

@[expose] public section

noncomputable section

open TauCeti TopComb.CriticalSphere TopComb.Discontinuity TopComb.AlexandrovSpaces Set
open AbstractSimplicialComplex

namespace TopComb.FlagComplex

variable {V X : Type*} [MetricSpace X] {G : Data V} (hG : Refl G) {δ : ℝ} (v : V ≃ X)
  (hv : ∀ i j, G.R i j ↔ dist (v i) (v j) ≤ δ)

include hv in
/-- If the vertices correspond to the points of `X` and adjacency means distance at most `δ`, every
point of the thickening has unique barycentric coordinates in the flag complex. -/
theorem thickeningPoint_bijective :
    Function.Bijective (thickeningPoint hG v fun i j => (hv i j).1) := by
  classical
  constructor
  · intro p q h
    exact Subtype.ext
      (Finsupp.mapDomain_injective v.injective (congrArg MetricThickening.weights h))
  · intro μ
    let p := FiniteProbability.map v.symm μ.toFiniteProbability
    have hp : p.weights ∈ (standardGeometricComplex (complex G hG)).space := by
      refine mem_realization_iff.mpr ⟨p.weights.support, ⟨p.support_nonempty, ?_⟩, ?_⟩
      · intro x hx y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
        exact (hv _ _).2 (by simpa using μ.dist_le a ha b hb)
      · simpa only [Finset.coe_image] using
          mem_standardSimplex_iff.mpr ⟨p.nonneg, p.total, Finset.Subset.refl _⟩
    refine ⟨⟨p.weights, hp⟩, MetricThickening.ext ?_⟩
    change (μ.weights.mapDomain v.symm).mapDomain v = μ.weights
    rw [← Finsupp.mapDomain_comp, v.self_comp_symm]
    exact Finsupp.mapDomain_id

/-- For a finite vertex set, the realization of the flag complex is homeomorphic to the metric
thickening. -/
def toThickeningHomeomorph [Finite V] : Realization (complex G hG) ≃ₜ MetricThickening X δ :=
  (map_continuous (toThickening hG v fun i j => (hv i j).1)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (thickeningPoint_bijective hG v hv))

end TopComb.FlagComplex

namespace TopComb.Rips.Plateau

variable {m n : ℕ} {r : ℝ}

/-- **Corollary 6.1 of arXiv:2612.10355**, for the complex of a finite point set. Let `M` be a
finite antipodal set of points of `S^m`. If the Vietoris–Rips complex of `M` at scale `r < π` is
simply connected and its homology over `𝔽₂` vanishes in the degrees `0 < i < n`, there is an odd map
from `Sⁿ` to this complex. -/
theorem coindexGE_action_of_modTwo_homology {V : Type} [Finite V] (M : Model m V) (hr : r < Real.pi)
    (h0 : 0 ≤ r) [SimplyConnectedSpace (vr M hr h0).Realization]
    (h : ∀ i, 0 < i → i < n →
      Subsingleton (((singularChains (ZMod 2)).obj
        (TopCat.of (vr M hr h0).Realization)).homology i)) :
    CoindexGE (action M hr h0) n := by
  have hi : Function.Involutive (action M hr h0) := action_involutive' M hr h0
  let : MulAction ℤˣ (vr M hr h0).Realization := Z2.ofInvolution _ hi
  have : ContinuousConstSMul ℤˣ (vr M hr h0).Realization :=
    Z2.continuousConstSMul_ofInvolution hi (map_continuous (action M hr h0))
  have : FiniteCWType (vr M hr h0).Realization :=
    finiteCWType_realization_of_finite_faces (Set.toFinite _)
  exact (Z2.coindexGE_ofInvolution_iff hi).1
    (Z2.coindexGE_of_finiteCWType (X := (vr M hr h0).Realization) h)

/-- **Corollary 6.1 of arXiv:2612.10355**, with the condition on the complex of a finite point
set. -/
theorem cnk_le_of_modTwo_homology {V : Type} [Finite V] (M : Model m V) (hr : r < Real.pi)
    (h0 : 0 ≤ r) [SimplyConnectedSpace (vr M hr h0).Realization]
    (h : ∀ i, 0 < i → i < n →
      Subsingleton (((singularChains (ZMod 2)).obj
        (TopCat.of (vr M hr h0).Realization)).homology i)) :
    cnk m n ≤ r :=
  (criticalScale_mono_model M (whole m) M.v M.equiv (fun _ _ => le_rfl) n).trans
    (criticalScale_le_of_coindex h0 hr (coindexGE_action_of_modTwo_homology M hr h0 h))

/-- A finite subset `A = -A` of the sphere as a point set with an involution. -/
def finsetModel (A : Finset (AngSphere (SphereAmbient m))) (hA : ∀ x ∈ A, -x ∈ A) : Model m A where
  v x := x.1.toSphere
  s := Function.Involutive.toPerm (fun x => ⟨-x.1, hA _ x.2⟩) fun x => Subtype.ext (neg_neg x.1)
  ss x := Subtype.ext (neg_neg x.1)
  equiv _ := rfl

section Finset

variable (A : Finset (AngSphere (SphereAmbient m))) (hA : ∀ x ∈ A, -x ∈ A) (hr : r < Real.pi)
  (h0 : 0 ≤ r)

/-- The Vietoris–Rips complex of a finite set `A = -A` and its metric thickening are
homeomorphic. -/
def finsetHomeomorph :
    (vr (finsetModel A hA) hr h0).Realization ≃ₜ MetricThickening A r :=
  FlagComplex.toThickeningHomeomorph (refl (finsetModel A hA) hr h0) (Equiv.refl A)
    fun _ _ => Iff.rfl

variable [SimplyConnectedSpace (MetricThickening A r)] (h : ∀ i, 0 < i → i < n →
  Subsingleton (((singularChains (ZMod 2)).obj (TopCat.of (MetricThickening A r))).homology i))

include hA hr h0 h

private theorem coindexGE_finsetModel : CoindexGE (action (finsetModel A hA) hr h0) n := by
  let e := (finsetHomeomorph A hA hr h0).toHomotopyEquiv
  have : SimplyConnectedSpace (vr (finsetModel A hA) hr h0).Realization := e.simplyConnectedSpace
  have hK : HomologyConnGE (ZMod 2) (MetricThickening A r) ((n : ℤ) - 1) :=
    homologyConnGE_iff_of_pathConnectedSpace.2 fun i hi hn => h i hi (by omega)
  exact coindexGE_action_of_modTwo_homology _ hr h0 fun i hi hn =>
    homologyConnGE_iff_of_pathConnectedSpace.1 ((homologyConnGE_congr e).2 hK) i hi (by omega)

/-- **Corollary 6.1 of arXiv:2612.10355.** Let `A ⊆ S^m` be finite with `A = -A` and `0 ≤ r < π`. If
the metric thickening `VR^m(A; r)` is simply connected and its homology over `𝔽₂` vanishes in the
degrees `0 < i < n`, there is an odd map `Sⁿ → VR^m(S^m; r)`. -/
theorem coindexGE_sphereThickening_of_finset : Z2.CoindexGE (SphereThickening m r) n := by
  obtain ⟨f, hf⟩ := coindexGE_finsetModel A hA hr h0 h
  let M := finsetModel A hA
  let T := FlagComplex.toThickening (refl M hr h0) (fun x : A => (x : AngSphere (SphereAmbient m)))
    (fun _ _ h => h)
  refine ⟨T.comp f, fun x => (congrArg T (hf x)).trans ?_⟩
  exact FlagComplex.toThickening_action (refl M hr h0) _ (fun _ _ h => h) (fun x => (-1 : ℤˣ) • x)
    (fun x y => (dist_smul _ x y).le) (fun x => (neg_one_units_smul x.1).symm) _

/-- `threshold_le_of_finset` for the number `c_{m,n}` defined with the Vietoris–Rips complexes. -/
theorem cnk_le_of_finset : cnk m n ≤ r :=
  (criticalScale_mono_model (finsetModel A hA) (whole m) (finsetModel A hA).v
    (finsetModel A hA).equiv (fun _ _ => le_rfl) n).trans
      (criticalScale_le_of_coindex h0 hr (coindexGE_finsetModel A hA hr h0 h))

/-- **Corollary 6.1 of arXiv:2612.10355.** Let `A ⊆ S^m` be finite with `A = -A` and `0 ≤ r < π`. If
the metric thickening `VR^m(A; r)` is simply connected and its homology over `𝔽₂` vanishes in the
degrees `0 < i < n`, then `c_{m,n} ≤ r`. -/
theorem threshold_le_of_finset : threshold m n ≤ r :=
  threshold_le h0 (coindexGE_sphereThickening_of_finset A hA hr h0 h)

end Finset

end TopComb.Rips.Plateau
