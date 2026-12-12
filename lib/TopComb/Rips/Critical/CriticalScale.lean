module

public import TopComb.Rips.Coindex
import TauCeti.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! # The critical angular scale

Below π the antipodal action on the Vietoris–Rips complex is free. At π a
pair of antipodal vertices spans an edge with a fixed midpoint, so π is
included in the set defining the critical scale.
-/

noncomputable section
namespace TopComb.Rips

open Set Topology TopComb TopComb.Examples

/-- The radii with sufficient coindex, capped at the angular diameter π. -/
def modelScales {n : ℕ} {V : Type*} (M : Rips.Model n V) (k : ℕ) : Set ℝ :=
  {r | ∃ (h0 : 0 ≤ r) (hr : r < Real.pi), CoindexGE (Rips.action M hr h0) k} ∪ {Real.pi}

/-- The critical scale for an antipodally invariant set of vertices. -/
def criticalScale {n : ℕ} {V : Type*} (M : Rips.Model n V) (k : ℕ) : ℝ := sInf (modelScales M k)

/-- Definition 1.1 of arXiv:2301.00246, the infimum of scales admitting an odd map from the
k-sphere. -/
def cnk (n k : ℕ) : ℝ := criticalScale (Rips.whole n) k

variable {n : ℕ} {V : Type*}

private theorem pi_mem_modelScales (M : Rips.Model n V) (k : ℕ) : Real.pi ∈ modelScales M k :=
  Or.inr rfl

private theorem modelScales_nonneg {M : Rips.Model n V} {k : ℕ} {r : ℝ}
    (hr : r ∈ modelScales M k) : 0 ≤ r := by
  rcases hr with ⟨h0,_,_⟩ | rfl
  · exact h0
  · exact Real.pi_pos.le

theorem criticalScale_nonneg (M : Rips.Model n V) (k : ℕ) : 0 ≤ criticalScale M k :=
  le_csInf ⟨_, pi_mem_modelScales M k⟩ fun _ h => modelScales_nonneg h

theorem criticalScale_le_pi (M : Rips.Model n V) (k : ℕ) : criticalScale M k ≤ Real.pi :=
  csInf_le ⟨0, fun _ h => modelScales_nonneg h⟩ (pi_mem_modelScales M k)

theorem criticalScale_le_of_coindex {M : Rips.Model n V} {k : ℕ} {r : ℝ}
    (h0 : 0 ≤ r) (hr : r < Real.pi) (hc : CoindexGE (Rips.action M hr h0) k) :
    criticalScale M k ≤ r :=
  csInf_le ⟨0, fun _ h => modelScales_nonneg h⟩ (Or.inl ⟨h0, hr, hc⟩ : r ∈ modelScales M k)

theorem le_criticalScale {M : Rips.Model n V} {k : ℕ} {a : ℝ} (hπ : a ≤ Real.pi)
    (h : ∀ r (h0 : 0 ≤ r) (hr : r < Real.pi), CoindexGE (Rips.action M hr h0) k → a ≤ r) :
    a ≤ criticalScale M k := by
  apply le_csInf ⟨_, pi_mem_modelScales M k⟩
  rintro r (⟨h0, hr, hc⟩ | rfl)
  · exact h r h0 hr hc
  · exact hπ

theorem cnk_nonneg (n k : ℕ) : 0 ≤ cnk n k := criticalScale_nonneg _ k

theorem cnk_le_pi (n k : ℕ) : cnk n k ≤ Real.pi := criticalScale_le_pi _ k

theorem cnk_le_of_coindex {n k : ℕ} {r : ℝ} (h0 : 0 ≤ r) (hr : r < Real.pi)
    (hc : CoindexGE (Rips.action (Rips.whole n) hr h0) k) : cnk n k ≤ r :=
  criticalScale_le_of_coindex h0 hr hc

theorem le_cnk {n k : ℕ} {a : ℝ} (hπ : a ≤ Real.pi)
    (h : ∀ r (h0 : 0 ≤ r) (hr : r < Real.pi), CoindexGE (Rips.action (Rips.whole n) hr h0) k → a ≤ r) :
    a ≤ cnk n k := le_criticalScale hπ h

theorem exists_coindex_of_cnk_lt {n k : ℕ} {s : ℝ} (h : cnk n k < s) (hs : s ≤ Real.pi) :
    ∃ r, ∃ h0 : 0 ≤ r, ∃ hr : r < Real.pi, r < s ∧ CoindexGE (Rips.action (Rips.whole n) hr h0) k := by
  by_contra! he
  apply h.not_ge
  exact le_cnk hs fun r h0 hr hc => le_of_not_gt fun lt => he r h0 hr lt hc

/-- Transport coindex along any equivariant map of reflexive flag graphs, including
infinite vertex sets. The map on the weak realizations sums coordinates in each fiber. -/
theorem flag_coindex_map {V W : Type*} {G : FlagComplex.Data V} {H : FlagComplex.Data W}
    (hG : FlagComplex.Refl G) (hH : FlagComplex.Refl H) (f : V → W)
    (adj : ∀ i j, G.R i j → H.R (f i) (f j)) (odd : ∀ i, f (G.s i) = H.s (f i))
    {k : ℕ} (hc : CoindexGE (FlagComplex.action hG) k) : CoindexGE (FlagComplex.action hH) k := by
  classical
  obtain ⟨g, hg⟩ := hc
  let m := FlagComplex.map (h := hG) (l := hH) f adj
  refine ⟨m.realizationMap.comp g, fun x => Subtype.ext ?_⟩
  change (m.realizationMap (g (-x))).1 = ((FlagComplex.deck hH).realizationMap (m.realizationMap (g x))).1
  rw [hg x]
  change (m.realizationMap ((FlagComplex.deck hG).realizationMap (g x))).1 = _
  simp only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]
  congr 1
  funext i
  exact odd i

/-- Contracting angular distances by an equivariant vertex map can only lower the critical scale. -/
theorem criticalScale_mono_model {n m : ℕ} {V W : Type*} (M : Rips.Model n V) (N : Rips.Model m W)
    (g : V → W) (odd : ∀ x, g (M.s x) = N.s (g x))
    (nonexp : ∀ x y, Rips.θ (N.v (g x)) (N.v (g y)) ≤ Rips.θ (M.v x) (M.v y)) (k : ℕ) :
    criticalScale N k ≤ criticalScale M k :=
  le_criticalScale (criticalScale_le_pi N k) fun _ h0 hr hc =>
    criticalScale_le_of_coindex h0 hr
      (flag_coindex_map (Rips.refl M hr h0) (Rips.refl N hr h0) g
        (fun x y h => (nonexp x y).trans h) odd hc)

theorem coindex_mono_scale {n k : ℕ} {r s : ℝ} (h0 : 0 ≤ r) (hle : r ≤ s) (hs : s < Real.pi)
    (hc : CoindexGE (Rips.action (Rips.whole n) (hle.trans_lt hs) h0) k) :
    CoindexGE (Rips.action (Rips.whole n) hs (h0.trans hle)) k :=
  flag_coindex_map (Rips.refl _ _ h0) (Rips.refl _ hs (h0.trans hle)) id
    (fun _ _ h => le_trans h hle) (fun _ => rfl) hc

/-- Restrict the source of an odd map to its lower-dimensional equator. -/
theorem coindexGE_of_le {X : Type*} [TopologicalSpace X] {τ : X → X} {a b : ℕ}
    (hc : CoindexGE τ b) (h : a ≤ b) : CoindexGE τ a := by
  obtain ⟨f, odd⟩ := hc
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin (a+1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (b+1))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using h)
  have lands (x : Sphere a) : L x ∈ Metric.sphere 0 1 := by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometry.norm_map] using x.property
  let e : C(Sphere a, Sphere b) := ⟨fun x => ⟨L x, lands x⟩,
    (L.continuous.comp continuous_subtype_val).subtype_mk lands⟩
  refine ⟨f.comp e, fun x => ?_⟩
  have he : e (-x) = -(e x) := Subtype.ext (L.map_neg x)
  exact (congrArg f he).trans (odd (e x))

theorem cnk_mono_degree {k l : ℕ} (n : ℕ) (h : k ≤ l) : cnk n k ≤ cnk n l :=
  le_cnk (cnk_le_pi n k) fun _ h0 hr hc => cnk_le_of_coindex h0 hr (coindexGE_of_le hc h)

theorem coindex_of_cnk_lt {n k : ℕ} {s : ℝ} (h : cnk n k < s) (hs : s < Real.pi) :
    CoindexGE (Rips.action (Rips.whole n) hs ((cnk_nonneg n k).trans h.le)) k := by
  obtain ⟨r, h0, _, hr, hc⟩ := exists_coindex_of_cnk_lt h hs.le
  exact coindex_mono_scale h0 hr.le hs hc

end TopComb.Rips
