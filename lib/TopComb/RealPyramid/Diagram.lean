module

public import TopComb.RealPyramid.Metric
public import TopComb.RealPyramid.Relabel

/-!
# Real points of the degree-zero level-set diagram

Both colors are defined directly on the degree-zero level-set labels.
Folding the extended intervals yields these points with the same
multiplicities before or after restriction to a window.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

open TopComb.GraphDiagrams
namespace Graph

variable {G : Network.{u}} {v : G.Space} (T : RegularSweep G v) (k : Type u) [Field k]

/-- The degree of the extended interval gives the color of a level-set label. -/
abbrev Label (p : ℕ) :=
  {z : (sweepBars T k 0).Label // p = (parse (sweepBars T k) ⟨0,z⟩).shifted}

/-- No occurrence was gained by indexing the sweep by all homology degrees. -/
def colorEquiv (p : ℕ) : Label T k p ≃ Color (sweepBars T k) p :=
  Equiv.subtypeEquivOfSubtype
    (p := fun z => p = (parse (sweepBars T k) z).shifted)
    (Equiv.ofBijective (fun z => (⟨0,z⟩ : Occ (sweepBars T k)))
      (by
        refine ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj h).2,?_⟩
        rintro ⟨j,z⟩
        have hz : j = 0 :=
          zero_degree T.sampling G v T.covers (sweepBars T k) ⟨j,z⟩
        subst j
        exact ⟨z,rfl⟩))

theorem bounded (z : (sweepBars T k 0).Label) :
    (parse (sweepBars T k) ⟨0,z⟩).Interior T.count := by
  have h : ∀ x, dist x v < T.sampling.s T.count := by
    rw [T.top]
    exact strict G v
  let f : Height G.Space (T.sampling.s T.count) := ⟨fun x => dist x v,fun x => (h x).le⟩
  exact Pyramid.interior (f := f) (sweepBars T k)
    (fun x => (T.sampling.before T.covers.zero).trans_le dist_nonneg) h _

/-- Direct endpoint formula using the critical heights and the level-set labels. -/
def diagram (p : ℕ) (a : Label T k p) : Point :=
  point T.sampling (parse (sweepBars T k) ⟨0,a.val⟩) (bounded T k a.val)

theorem identifies (p : ℕ) :
    let _ := G.radial_finite k v p
    ∃ e : Label T k p ≃ BarIndex ((radial G.bound v).extended k p), ∀ a,
      barcode ((radial G.bound v).extended k p) (e a) =
        lifetime T.sampling (parse (sweepBars T k) ⟨0,a.val⟩) ∧
      diagram T k p a = G.diagram k v p (e a) := by
  intro
  obtain ⟨e,he⟩ := canonical T k p
  refine ⟨(colorEquiv T k p).trans e,fun a => ⟨(he (colorEquiv T k p a)).1,?_⟩⟩
  have hu : (diagram T k p a).birth =
      (G.diagram k v p (e (colorEquiv T k p a))).birth := (he (colorEquiv T k p a)).2.1.symm
  have hd : (diagram T k p a).death =
      (G.diagram k v p (e (colorEquiv T k p a))).death := (he (colorEquiv T k p a)).2.2.symm
  exact (show ∀ x y : Point, x.birth = y.birth → x.death = y.death → x = y by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl
    rfl) _ _ hu hd

end Graph

end TopComb.RealPyramid
