module

public import RandomInvolution.ZHomology
public import TopComb.Simplicial.Homology.Bridge
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# Singular homology of `|Z(G)|`

The complex `Z(G)` of arXiv:2210.11316 is represented by the abstract simplicial complex
`zCx G`. Its realization is homeomorphic to the space `Zpoints G` of probability vectors whose
support is a face of `Z(G)`. The simplicial–singular comparison identifies the vanishing of
singular homology in positive degrees with `SetChain.HZero` on the family `zFaces G`.

Theorem 1 (4) is stated for singular homology with coefficients in `ℚ` and in `ℤ`:
`H_{2d+1}(|Z(G)|)` is nonzero with high probability for `α > 0` and `α·d < 1 < α·(d + 1)`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open TopComb TopComb.SetChain CategoryTheory TopComb.RandomGraph

variable {V : Type}

/-- The abstract simplicial complex `Z(G)` of arXiv:2210.11316, Section 1. -/
def zCx (G : SimpleGraph V) : AbstractSimplicialComplex V where
  faces := Zfaces G
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
    intro a ha b hb c hc hab hac hbc
    exact hs.2 a (hts ha) b (hts hb) c (hts hc) hab hac hbc
  singleton_mem v := by simp [Zfaces]

/-- Adjoining the empty face to `zCx G` gives the face family used for simplicial chains. -/
theorem cxFaces_zCx (G : SimpleGraph V) : cxFaces (zCx G) = zFaces G := rfl

variable [Fintype V] (G : SimpleGraph V)

/-- The coordinate realization `|Z(G)|` is the image of the abstract realization under its
barycentric-coordinate map. -/
theorem Zpoints_eq_range :
    Zpoints G = Set.range fun x : (zCx G).Realization => (x.1 : V → ℝ) := by
  ext y
  rw [AbstractSimplicialComplex.mem_range_realization_coe_iff]
  have hs : (Finsupp.equivFunOnFinite.symm y).support =
      Finset.univ.filter (fun v => y v ≠ 0) := by
    ext v
    simp
  rw [hs]
  change ((∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1) ∧ _ ↔
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧ _
  exact and_assoc

/-- The coordinate realization `|Z(G)|` of arXiv:2210.11316 is homeomorphic to the abstract
realization of `zCx G`. -/
def zpointsHomeomorphRealization : Zpoints G ≃ₜ (zCx G).Realization :=
  (Homeomorph.setCongr (Zpoints_eq_range G)).trans
    ((zCx G).realizationHomeomorphRange (Set.toFinite _)).symm

variable [LinearOrder V]

/-- In positive degree, singular homology of `|Z(G)|` vanishes exactly when its reduced
simplicial homology does, with coefficients in any commutative ring. This compares the two
homology conventions in Theorem 1 (4) of arXiv:2210.11316. -/
theorem subsingleton_homology_Z_iff_hZero (R : Type) [CommRing R] (m : ℕ) :
    Subsingleton (((TauCeti.singularChains R).obj (TopCat.of (Zpoints G))).homology (m + 1)) ↔
      HZero R (zFaces G) (m + 1) := by
  rw [← cxFaces_zCx, ← isZero_singularHomology_iff_hZero, ← ModuleCat.isZero_iff_subsingleton,
    ← TauCeti.singularHomologyFunctor_obj_obj]
  exact ⟨fun h => h.of_iso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R)
      (m + 1)).obj (ModuleCat.of R R)).mapIso
        (TopCat.isoOfHomeo (zpointsHomeomorphRealization G))).symm,
    fun h => h.of_iso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R)
      (m + 1)).obj (ModuleCat.of R R)).mapIso
        (TopCat.isoOfHomeo (zpointsHomeomorphRealization G)))⟩

/-- The simplicial–singular comparison for `|Z(G)|` at an arbitrary positive degree, used for
Theorem 1 (4) of arXiv:2210.11316. -/
theorem subsingleton_homology_Z_iff_hZero_of_pos (R : Type) [CommRing R] {k : ℕ}
    (hk : 1 ≤ k) :
    Subsingleton (((TauCeti.singularChains R).obj (TopCat.of (Zpoints G))).homology k) ↔
      HZero R (zFaces G) k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact subsingleton_homology_Z_iff_hZero G R m

/-- Theorem 1 (4) of arXiv:2210.11316 for singular homology: for `α > 0` and
`α·d < 1 < α·(d + 1)`, the homology `H_{2d+1}(|Z(G)|)` of `G ∼ G(n, n^{-α})` is nonzero
with high probability, with coefficients in `ℚ` and in `ℤ`. -/
theorem theorem_1_4_singular {α : ℝ} {d : ℕ} (hα0 : 0 < α) (hα : α * d < 1)
    (hα1 : 1 < α * (d + 1)) :
    WHP (pw α) fun _ G =>
      ¬ Subsingleton
          (((TauCeti.singularChains ℚ).obj (TopCat.of (Zpoints G))).homology (2 * d + 1)) ∧
      ¬ Subsingleton
          (((TauCeti.singularChains ℤ).obj (TopCat.of (Zpoints G))).homology (2 * d + 1)) :=
  (theorem_1_4 hα0 hα hα1).mono fun _ G h =>
    ⟨fun hs => h.1 ((subsingleton_homology_Z_iff_hZero G ℚ (2 * d)).1 hs),
      fun hs => h.2 ((subsingleton_homology_Z_iff_hZero G ℤ (2 * d)).1 hs)⟩

end RandomInvolution
