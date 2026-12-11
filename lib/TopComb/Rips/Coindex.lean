module

public import TopComb.Rips.CoverIndex
public import TopComb.Index.BoxComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TopComb.Index.Basic
public import TopComb.Index.FlagComplex
public import TopComb.Index.Signed
public import TopComb.Index.Sphere
public import TopComb.Rips.Angular
public import TopComb.Rips.Basic

@[expose] public section

/-!
# The Adams–Bush–Frick lower bound

The Adams–Bush–Frick lower bound P_d(π-r) - 1 ≤ coind |VR(S^d,r)|, cited in [2609.10402, §5.6].
Lifts of a projective packing at separation π-r are pairwise sign-compatibly within
distance r, so the boundary of a cross-polytope maps equivariantly into the Rips complex.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/RipsCoindex.lean`.
-/

noncomputable section
open Set Topology
namespace TopComb

namespace FlagComplex
open AbstractSimplicialComplex
variable {V W : Type*} {G : Data W} {H : Data V}

/-- A point of the coordinate model `points G` is a point of the realization of the flag
complex, written in barycentric coordinates. -/
theorem points_mem_range [Fintype W] (hG : Refl G) (p : points G) :
    p.val ∈ range fun x : (complex G hG).Realization => (x.1 : W → ℝ) := by
  classical
  let σ : Finset W := Finset.univ.filter (fun i => p.val i ≠ 0)
  have hne : σ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have hs := p.property.1.2
    simp only [ne_eq, Finset.mem_univ, true_implies, not_not] at h
    simp [h] at hs
  have hσ : σ ∈ complex G hG := ⟨hne, fun i hi j hj =>
    p.property.2 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2⟩
  let y : W →₀ ℝ := Finsupp.equivFunOnFinite.symm p.val
  have hy : y ∈ convexHull ℝ ((σ.image fun v => Finsupp.single v (1 : ℝ) : Finset (W →₀ ℝ)) :
      Set (W →₀ ℝ)) := by
    rw [Finset.coe_image, mem_standardSimplex_iff]
    refine ⟨fun v => p.property.1.1 v, ?_, fun v hv => ?_⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact p.property.1.2
    · simpa [σ, y] using hv
  refine ⟨faceInclusion _ ⟨σ, hσ⟩ ⟨y, hy⟩, ?_⟩
  ext i
  simp [y]

/-- An equivariant simplicial map from a finite flag complex in coordinates transports a
lower bound on the coindex. -/
theorem coindex_of_map [Fintype W] (hG : Refl G) (hH : Refl H) (f : W → V)
    (hf : ∀ i j, G.R i j → H.R (f i) (f j)) (he : ∀ i, f (G.s i) = H.s (f i)) {d : ℕ}
    (hc : CoindexGE (flip G) d) : CoindexGE (action hH) d := by
  classical
  obtain ⟨g, hg⟩ := hc
  let K := complex G hG
  have hfin : K.faces.Finite := Set.toFinite _
  let ρ : C(points G, K.Realization) :=
    ⟨fun p => (K.realizationHomeomorphRange hfin).symm ⟨p.val, points_mem_range hG p⟩,
      (K.realizationHomeomorphRange hfin).symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)⟩
  have hρ (p : points G) : ((ρ p).1 : W → ℝ) = p.val :=
    coe_realizationHomeomorphRange_symm_apply K hfin _
  have e1 (p : points G) : (ρ (flip G p)).1 = Finsupp.mapDomain G.s (ρ p).1 := by
    ext i
    have h1 := congrFun (hρ (flip G p)) i
    have h2 := congrFun (hρ p) (G.s i)
    conv_rhs => rw [← G.ss i]
    rw [Finsupp.mapDomain_apply_of_injective G.s.injective]
    exact h1.trans h2.symm
  let m := map (h := hG) (l := hH) f hf
  refine ⟨m.realizationMap.comp (ρ.comp g), fun x => Subtype.ext ?_⟩
  change (m.realizationMap (ρ (g (-x)))).1 =
    ((deck hH).realizationMap (m.realizationMap (ρ (g x)))).1
  rw [hg x, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, e1, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext i
  exact he i

end FlagComplex

namespace Rips
open Examples

/-- The Adams–Bush–Frick lower bound cited in [2609.10402, §5.6]: the projective packing number at
separation π-r bounds the coindex of the Rips complex of the whole sphere, here for every
0 ≤ r < π. -/
theorem packing_coindex (d : ℕ) {r : ℝ} (hr : r < Real.pi) (h : 0 ≤ r) :
    CoindexGE (action (whole d) hr h) (packing d (Real.pi - r) - 1) := by
  classical
  obtain ⟨C, hC, hcard⟩ := packing_attained d (sub_pos.mpr hr)
  have hpos := packing_pos d (sub_pos.mpr hr)
  set k := packing d (Real.pi - r) - 1
  have hk : k + 1 = C.card := by omega
  let e := C.equivFin
  let x (i : Fin (k+1)) : S d := rep (e.symm (Fin.cast hk i)).val
  have sepx (i j : Fin (k+1)) (hij : i ≠ j) :
      Real.pi - r ≤ θ (x i) (x j) ∧ Real.pi - r ≤ θ (x i) (-x j) := by
    have hne : (e.symm (Fin.cast hk i)).val ≠ (e.symm (Fin.cast hk j)).val := fun h' =>
      hij (Fin.cast_injective hk (e.symm.injective (Subtype.ext h')))
    exact le_min_iff.mp (hC _ (e.symm _).property _ (e.symm _).property hne)
  have close (i j : Fin (k+1)) : θ (x i) (x j) ≤ r := by
    rcases eq_or_ne i j with rfl|hij
    · rw [self]; exact h
    · have := (sepx i j hij).2
      rw [neg_right] at this
      linarith
  let G := BoxComplex.graph (⊤ : SimpleGraph (Fin (k+1)))
  let f : Signed.Label (Fin (k+1)) → S d := Sum.elim x (fun i => -x i)
  have hG : FlagComplex.Refl G := by rintro (a|a) <;> exact trivial
  refine FlagComplex.coindex_of_map hG (refl (whole d) hr h) f ?_ ?_
    (BoxComplex.clique_coindex (⊤ : SimpleGraph (Fin (k+1))) id fun i j hij => hij)
  · rintro (a|a) (b|b) hab
    · exact close a b
    · change θ (x a) (-x b) ≤ r
      have := (sepx a b hab).1
      rw [neg_right]; linarith
    · change θ (-x a) (x b) ≤ r
      have := (sepx a b hab).1
      rw [neg_left]; linarith
    · change θ (-x a) (-x b) ≤ r
      rw [neg_both]; exact close a b
  · rintro (a|a)
    · rfl
    · exact (neg_neg (x a)).symm

/-- P_d(π-r) - 1 ≤ coind |VR(S^d,r)| ≤ ind |VR(S^d,r)| ≤ C_d((π-r)/2) - 1, the sandwich
in [2609.10402, §5.6]. -/
theorem packing_covering_sandwich (d : ℕ) {r : ℝ} (hr₀ : 0 < r) (hr : r < Real.pi) :
    ↑((packing d (Real.pi - r) : ℝ) - 1) ≤ index (action (whole d) hr hr₀.le) ∧
      index (action (whole d) hr hr₀.le) ≤ ↑((covering d ((Real.pi - r) / 2) : ℝ) - 1) := by
  refine ⟨?_, index_le_covering d hr₀ hr⟩
  have h1 := (packing_coindex d hr hr₀.le).le_index
  have hpos := packing_pos d (sub_pos.mpr hr)
  rwa [Nat.cast_sub hpos, Nat.cast_one] at h1

end Rips

end TopComb
