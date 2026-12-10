module

public import AdmissiblePrescribable.RegNbhd.Derived

@[expose] public section

/-!
# The derived map between two derived subdivisions (C3(b))

For two choices `b`, `b'` of points in the open simplices of a finite complex `K`, the derived map
sends a point with derived representation `w` (with respect to `b`) to `∑ w s • b' s`. It is a
PL self-bijection of `|K|` whose inverse is the derived map from `b'` to `b`
(`derivedMap_derivedMap`, `isPiecewiseAffineOn_derivedMap`). On the derived simplex
`conv {b s | s ∈ c}` of a chain `c` it is the affine map `b s ↦ b' s`; these simplices are
nondegenerate (`affineIndependent_chain`).
-/

noncomputable section

open Set Finset Geometry

namespace AdmissiblePrescribable.RegNbhd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

open Classical in
/-- The derived representation of `x`, if there is one. -/
def repOf (Fs : Finset (Finset E)) (b : Finset E → E) (x : E) : Finset E → ℝ :=
  if h : ∃ w, IsRep Fs b x w then h.choose else 0

/-- The derived map: same weights, new points. -/
def derivedMap (Fs : Finset (Finset E)) (b b' : Finset E → E) (x : E) : E :=
  ∑ s ∈ Fs, repOf Fs b x s • b' s

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Sums over the faces of a chain, written as sums over `Fs`. -/
theorem sum_dite_eq {M : Type*} [AddCommMonoid M] {Fs c : Finset (Finset E)} (hc : c ⊆ Fs)
    (g : c → M) : ∑ u ∈ Fs, (if h : u ∈ c then g ⟨u, h⟩ else 0) = ∑ i : c, g i := by
  rw [← Finset.sum_subset hc fun u _ hu => dite_eq_right hu, ← Finset.sum_attach c,
    Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.2

variable {K : SimplicialComplex ℝ E} {Fs : Finset (Finset E)} {b b' : Finset E → E}
  (hFs : ∀ s ∈ Fs, s ∈ K.faces) (hFs' : ∀ s ∈ K.faces, s ∈ Fs)
  (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
  (hb' : ∀ s ∈ K.faces, b' s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))

include hFs' hb in
theorem isRep_repOf {x : E} (hx : x ∈ K.space) : IsRep Fs b x (repOf Fs b x) := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨w, hw, -⟩ := exists_isRep hb hFs' s.card s hs le_rfl x hxs
  have h : ∃ w, IsRep Fs b x w := ⟨w, hw⟩
  rw [repOf, dite_eq_left h]
  exact h.choose_spec

include hFs hb in
theorem repOf_eq {x : E} {w : Finset E → ℝ} (h : IsRep Fs b x w) : repOf Fs b x = w := by
  have hex : ∃ w, IsRep Fs b x w := ⟨w, h⟩
  have hr : IsRep Fs b x (repOf Fs b x) := by
    rw [repOf, dite_eq_left hex]
    exact hex.choose_spec
  exact isRep_unique hFs hb (Fs.sup Finset.card) x _ _ hr h fun u hu =>
    Finset.le_sup (f := Finset.card) (hr.supp u hu)

include hFs' hb in
theorem isRep_derivedMap {x : E} (hx : x ∈ K.space) :
    IsRep Fs b' (derivedMap Fs b b' x) (repOf Fs b x) :=
  (isRep_repOf hFs' hb hx).change b'

include hFs hFs' hb hb' in
/-- The derived map from `b'` back to `b` inverts the derived map from `b` to `b'`. -/
theorem derivedMap_derivedMap {x : E} (hx : x ∈ K.space) :
    derivedMap Fs b' b (derivedMap Fs b b' x) = x := by
  rw [derivedMap, repOf_eq hFs hb' (isRep_derivedMap hFs' hb hx)]
  exact (isRep_repOf hFs' hb hx).sum_eq

include hFs hFs' hb hb' in
theorem derivedMap_mem_space {x : E} (hx : x ∈ K.space) : derivedMap Fs b b' x ∈ K.space := by
  have h := isRep_derivedMap (b' := b') hFs' hb hx
  obtain ⟨s, hs0, hs⟩ := h.exists_top
  exact K.convexHull_subset_space (hFs s (h.supp s hs0)) (h.mem_convexHull hFs hb' hs)

include hFs hb in
/-- Triangularity: a vanishing affine relation among the points of a chain is trivial. -/
theorem chain_relation_trivial : ∀ n : ℕ, ∀ T : Finset (Finset E), T ⊆ Fs →
    (∀ s ∈ T, ∀ t ∈ T, s ⊆ t ∨ t ⊆ s) → T.card ≤ n → ∀ w : Finset E → ℝ,
    ∑ u ∈ T, w u = 0 → ∑ u ∈ T, w u • b u = 0 → ∀ u ∈ T, w u = 0 := by
  intro n
  induction n with
  | zero =>
    intro T _ _ hcard w _ _ u hu
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)] at hu
    simp at hu
  | succ n ih =>
    intro T hT hch hcard w hw hwb
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨s, hsT, hmax⟩ := T.exists_max_image Finset.card hne
    have htop : ∀ u ∈ T, u ⊆ s := fun u hu => by
      rcases hch s hsT u hu with h | h
      · rw [Finset.eq_of_subset_of_card_le h (hmax u hu)]
      · exact h
    have hsK := hFs s (hT hsT)
    have hind := K.indep hsK
    -- `w s = 0`, by a coordinate of `s` that vanishes on the smaller faces of the chain
    have hws : w s = 0 := by
      rcases (T.erase s).eq_empty_or_nonempty with he | hne'
      · have : T = {s} := by
          rw [← Finset.insert_erase hsT, he]
          rfl
        rw [this, Finset.sum_singleton] at hw
        exact hw
      obtain ⟨s2, hs2T, hmax2⟩ := (T.erase s).exists_max_image Finset.card hne'
      have hs2 := Finset.mem_erase.1 hs2T
      have hss : s2 ⊂ s := Finset.ssubset_iff_subset_ne.2 ⟨htop s2 hs2.2, hs2.1⟩
      obtain ⟨v, hvs, hv2⟩ := Finset.exists_of_ssubset hss
      have hzero : ∀ u ∈ T.erase s, simplexCoord hind ⟨v, hvs⟩ (b u) = 0 := by
        intro u hu
        have hu' := Finset.mem_erase.1 hu
        have hus2 : u ⊆ s2 := by
          rcases hch s2 hs2.2 u hu'.2 with h | h
          · rw [Finset.eq_of_subset_of_card_le h (hmax2 u hu)]
          · exact h
        exact simplexCoord_eq_zero_of_mem_affineSpan hind (htop u hu'.2)
          (convexHull_subset_affineSpan _ (mem_convexHull_self_of_face hb (hFs u (hT hu'.2))))
          fun hvu => hv2 (hus2 hvu)
      have h0 := affine_sum_mul_eq_zero (simplexCoord hind ⟨v, hvs⟩) T w b hw hwb
      rw [← Finset.add_sum_erase _ _ hsT, Finset.sum_eq_zero fun u hu => by rw [hzero u hu,
        mul_zero], add_zero] at h0
      have hpos := ((mem_intrinsicInterior_iff_simplexCoord hind).1 (hb s hsK)).2 ⟨v, hvs⟩
      exact (mul_eq_zero.1 h0).resolve_right hpos.ne'
    have hcard' : (T.erase s).card ≤ n := by
      rw [Finset.card_erase_of_mem hsT]
      omega
    have hw' : ∑ u ∈ T.erase s, w u = 0 := by
      rw [← Finset.add_sum_erase _ _ hsT, hws, zero_add] at hw
      exact hw
    have hwb' : ∑ u ∈ T.erase s, w u • b u = 0 := by
      rw [← Finset.add_sum_erase _ _ hsT, hws, zero_smul, zero_add] at hwb
      exact hwb
    intro u hu
    by_cases hus : u = s
    · rw [hus, hws]
    · exact ih (T.erase s) ((Finset.erase_subset _ _).trans hT)
        (fun x hx y hy => hch x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
        hcard' w hw' hwb' u (Finset.mem_erase.2 ⟨hus, hu⟩)

include hFs hb in
/-- The points of a chain are affinely independent. -/
theorem affineIndependent_chain {c : Finset (Finset E)} (hc : c ⊆ Fs)
    (hch : ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s) : AffineIndependent ℝ (fun u : c => b u) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hws i
  set W : Finset E → ℝ := fun u => if h : u ∈ c then w ⟨u, h⟩ else 0
  have hW : ∀ j : c, W j = w j := fun j => by simp [W]
  have h1 : ∑ u ∈ c, W u = 0 := by
    rw [← Finset.sum_coe_sort c W]
    simpa [hW] using hw
  have h2 : ∑ u ∈ c, W u • b u = 0 := by
    rw [← Finset.sum_coe_sort c (fun u => W u • b u)]
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hws
    simpa [hW] using hws
  rw [← hW i]
  exact chain_relation_trivial hFs hb c.card c hc hch le_rfl W h1 h2 i i.2

omit [DecidableEq E] in
/-- Evaluating a finite sum of continuous affine maps. -/
theorem continuousAffineMap_sum_apply {ι : Type*} (S : Finset ι) (A : ι → E →ᴬ[ℝ] E) (x : E) :
    (∑ i ∈ S, A i) x = ∑ i ∈ S, A i x :=
  map_sum (AddMonoidHom.mk' (fun A : E →ᴬ[ℝ] E => A x) (fun _ _ => rfl)) A S

/-- The chains of `Fs`. -/
def chains (Fs : Finset (Finset E)) : Finset (Finset (Finset E)) :=
  Fs.powerset.filter fun c => ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s

include hFs hFs' hb in
/-- **The derived map is PL**: affine on the derived simplex of each chain. -/
theorem isPiecewiseAffineOn_derivedMap [FiniteDimensional ℝ E] :
    TauCeti.IsPiecewiseAffineOn (derivedMap Fs b b') K.space := by
  have hmem : ∀ c ∈ chains Fs, c ⊆ Fs ∧ ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s := fun c hc =>
    ⟨Finset.mem_powerset.1 (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2⟩
  have hind : ∀ c : chains Fs, AffineIndependent ℝ (fun u : (c : Finset (Finset E)) => b u) :=
    fun c => affineIndependent_chain hFs hb (hmem c c.2).1 (hmem c c.2).2
  choose f hf using fun c : chains Fs => (hind c).exists_continuousAffineMap_apply_affineCombination
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := chains Fs)
    (C := fun c => convexHull ℝ (range fun u : (c : Finset (Finset E)) => b u))
    (A := fun c => ∑ u : (c : Finset (Finset E)),
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b' u)).toContinuousAffineMap.comp (f c u))
    (fun c => (hind c).range.isConvexPolyhedron_convexHull) ?_ ?_
  · -- every point lies in the derived simplex of the support of its representation
    intro x hx
    have h := isRep_repOf hFs' hb hx
    set w := repOf Fs b x
    set c := Fs.filter fun s => w s ≠ 0
    have hc : c ∈ chains Fs := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
      fun s hs t ht => h.chain s t (Finset.mem_filter.1 hs).2 (Finset.mem_filter.1 ht).2⟩
    refine mem_iUnion.2 ⟨⟨c, hc⟩, ?_⟩
    rw [← h.sum_smul_filter, ← Finset.sum_coe_sort c (fun u => w u • b u)]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h.nonneg i) ?_ fun i _ =>
      subset_convexHull ℝ _ (mem_range_self i)
    rw [Finset.sum_coe_sort c w]
    exact h.sum_filter
  · rintro ⟨c, hc⟩ x ⟨hx, hxc⟩
    obtain ⟨hcF, hch⟩ := hmem c hc
    rw [convexHull_range_eq_exists_affineCombination] at hxc
    obtain ⟨T, μ, hμ0, hμ1, rfl⟩ := hxc
    set μ' : c → ℝ := Set.indicator (T : Set c) μ
    have hμ'1 : ∑ i, μ' i = 1 := by
      rw [← hμ1, Finset.sum_indicator_subset _ (Finset.subset_univ T)]
    have hμ'0 : ∀ i, 0 ≤ μ' i := fun i => by
      simp only [μ', Set.indicator]
      split_ifs with h
      · exact hμ0 i h
      · exact le_rfl
    rw [Finset.affineCombination_indicator_subset _ _ (Finset.subset_univ T)]
    set W : Finset E → ℝ := fun u => if h : u ∈ c then μ' ⟨u, h⟩ else 0
    have hW : IsRep Fs b (Finset.univ.affineCombination ℝ (fun u : c => b u) μ') W := by
      refine ⟨fun u hu => hcF ?_, fun u => ?_, fun u t hu ht => ?_, ?_, ?_⟩
      · by_contra hn
        exact hu (dite_eq_right hn)
      · simp only [W]
        split_ifs
        · exact hμ'0 _
        · exact le_rfl
      · have hu' : u ∈ c := by by_contra hn; exact hu (dite_eq_right hn)
        have ht' : t ∈ c := by by_contra hn; exact ht (dite_eq_right hn)
        exact hch u hu' t ht'
      · rw [sum_dite_eq hcF μ', hμ'1]
      · have := sum_dite_eq hcF (fun i => μ' i • b i)
        simp only [W]
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ'1, ← this]
        exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    have hrep := repOf_eq hFs hb hW
    have hcoord : ∀ i, f ⟨c, hc⟩ i (Finset.univ.affineCombination ℝ (fun u : c => b u) μ') =
        μ' i := (hf ⟨c, hc⟩).1 μ' hμ'1
    have hcoord' : ∀ i, f ⟨c, hc⟩ i (Finset.univ.affineCombination ℝ (fun u : c => b u)
        ((T : Set c).indicator μ)) = μ' i := hcoord
    show ∑ x ∈ Fs, repOf Fs b _ x • b' x = _
    rw [hrep, continuousAffineMap_sum_apply]
    simp only [ContinuousAffineMap.comp_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, hcoord']
    rw [← sum_dite_eq hcF (fun i => μ' i • b' i)]
    exact Finset.sum_congr rfl fun u _ => by simp only [W]; split_ifs <;> simp

end AdmissiblePrescribable.RegNbhd
