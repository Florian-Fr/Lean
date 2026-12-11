module

public import TopComb.Rips.Basic
public import TopComb.Index.Antipodal
public import TopComb.Index.Basic
public import TopComb.Index.DoubleCover
public import TopComb.Index.FlagComplex
public import TopComb.Index.Signed
public import TopComb.Rips.Angular

@[expose] public section

/-!
# Covering bounds for the index of Vietoris–Rips complexes

A cover of `ℝPᵈ` by `N` balls of radius `(π - r)/2` gives an equivariant map from the Vietoris–Rips
complex of `Sᵈ` at scale `r` to the sphere of dimension `N - 1` (`Rips.index_le_covering`,
Adams–Bush–Frick).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/RipsCoverIndex.lean`.
-/

noncomputable section

namespace TopComb

open TauCeti.SetLike PreAbstractSimplicialComplex AbstractSimplicialComplex

namespace FlagComplex

/-- The flag complex on signed labels in which only complementary labels fail to span an edge. -/
private def crossGraph (I : Type*) : Data (Signed.Label I) where
  R a b := a ≠ Signed.flip I b
  s := Signed.flip I
  ss := Signed.twice
  symm a b h e := h (by rw [e, Signed.twice])
  swap a b := by
    change (Signed.flip I a ≠ Signed.flip I b) ↔ a ≠ Signed.flip I (Signed.flip I b)
    rw [Signed.twice]
    exact (Signed.flip I).injective.ne_iff
  noPair a h := h (Signed.twice a).symm

private theorem cross_refl (I : Type*) : Refl (crossGraph I) := by
  rintro (i | i) <;> simp [crossGraph, Signed.flip]

/-- A labeling by `m + 1` pairs of signs that reverses signs under the
involution and has no complementary edge gives an odd map to the `m`-sphere. -/
theorem indexLE_of_signed_labels {V I : Type*} [Fintype I] {G : Data V}
    (h : Refl G) {m : ℕ} (labels : Fin (m + 1) ≃ I) (f : V → Signed.Label I)
    (hedge : ∀ a b, G.R a b → f a ≠ Signed.flip I (f b))
    (hodd : ∀ a, f (G.s a) = Signed.flip I (f a)) : IndexLE (action h) m := by
  classical
  let : DecidableEq (Signed.Label I) := Classical.decEq _
  let hL := cross_refl I
  let L := complex (crossGraph I) hL
  let mapF := map (h := h) (l := hL) f hedge
  have commutes : mapF.comp (deck h) = (deck hL).comp mapF := by
    ext i
    change (mapF.comp (deck h)) i = ((deck hL).comp mapF) i
    rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply]
    exact hodd i
  apply IndexLE.pullback (σ := action hL) _ mapF.realizationMap
  · intro x
    have he := congrArg (fun q => q.realizationMap x) commutes
    rw [SimplicialMap.realizationMap_comp, SimplicialMap.realizationMap_comp] at he
    exact he
  · let u (i : I) (x : L.Realization) := x.val (Sum.inl i) - x.val (Sum.inr i)
    apply indexLE_of_coordinates (fun j => u (labels j))
    · intro j
      exact ((continuous_apply (Sum.inl (labels j))).comp L.continuous_realization_coe).sub
        ((continuous_apply (Sum.inr (labels j))).comp L.continuous_realization_coe)
    · intro j x
      have flip_coord (a : Signed.Label I) : ((action hL) x).val a = x.val (Signed.flip I a) := by
        change ((deck hL).realizationMap x).val a = _
        rw [SimplicialMap.realizationMap_val]
        have he := Finsupp.mapDomain_apply_of_injective (Signed.flip I).injective x.val (Signed.flip I a)
        rw [Signed.twice] at he
        exact he
      dsimp only [u]
      rw [flip_coord, flip_coord]
      change x.val (Sum.inr _) - x.val (Sum.inl _) = -(x.val (Sum.inl _) - x.val (Sum.inr _))
      ring
    · intro x
      have hface := L.support_mem x
      obtain ⟨a, ha⟩ := hface.1
      have opposite (i : I) (hl : Sum.inl i ∈ x.val.support) (hr : Sum.inr i ∈ x.val.support) :
          False := hface.2 _ hl _ hr rfl
      rcases a with i | i
      · refine ⟨labels.symm i, ?_⟩
        rw [labels.apply_symm_apply]
        have hr := Finsupp.notMem_support_iff.mp (opposite i ha)
        simpa [u, hr] using Finsupp.mem_support_iff.mp ha
      · refine ⟨labels.symm i, ?_⟩
        rw [labels.apply_symm_apply]
        have hl := Finsupp.notMem_support_iff.mp (fun hx => opposite i hx ha)
        simpa [u, hl] using Finsupp.mem_support_iff.mp ha

end FlagComplex

namespace Rips

open Examples Real

/-- A cover of projective space by `N` open balls of radius `(π-r)/2`
labels the full Rips complex equivariantly by the vertices of the
`N`-dimensional cross-polytope, giving index at most `N-1`. -/
theorem index_le_covering (d : ℕ) {r : ℝ} (hr₀ : 0 < r) (hr : r < π) :
    index (action (whole d) hr hr₀.le) ≤ ↑((covering d ((π - r) / 2) : ℝ) - 1) := by
  classical
  let ε := (π - r) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hr)
  obtain ⟨T, hT, hcard⟩ := covering_attained d hε
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨y, hy, _⟩ := hT (projection d x)
  have hpos := Finset.card_pos.mpr (show T.Nonempty from ⟨y, hy⟩)
  obtain ⟨f, near, odd⟩ := net T hT (by dsimp [ε]; linarith)
  let labels := (Fintype.equivFinOfCardEq (α := ↥T)
    (show Fintype.card ↥T = T.card - 1 + 1 by simp; omega)).symm
  have edge (a b : S d) (hab : (graph (whole d) hr).R a b) : f a ≠ Signed.flip _ (f b) := by
    intro hop
    let center := (lifted T).v (f b)
    have ha : θ a (-center) < ε := by
      have he := near a
      rw [hop, show (lifted T).v (Signed.flip _ (f b)) = -center from (lifted T).equiv (f b)] at he
      exact he
    have hb : θ b center < ε := near b
    change θ a b ≤ r at hab
    rw [neg_right] at ha
    have tri := triangle a b center
    dsimp [ε] at ha hb
    linarith
  have hindex := FlagComplex.indexLE_of_signed_labels (refl (whole d) hr hr₀.le) labels f edge odd
  apply hindex.index_le
  rw [← hcard]
  rw [Nat.cast_sub (show 1 ≤ T.card from hpos), Nat.cast_one]

end Rips

end TopComb
