module

public import TopComb.SpacesWithCenters.RealizingSimplices
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy

/-!
# Simplicial maps from the barycentric subdivision into a flag complex

Let `L` be a flag complex and let `f : K → L` and `g : sd K → L` be simplicial maps such that, for
every simplex `σ` of `K`, the vertices of `f(σ)` together with the vertex `g(σ)` span a simplex of
`L`. Then `|f|` and `|g|` are homotopic, where `|sd K|` is identified with `|K|`
(`TopComb.SpacesWithCenters.realizationMap_homotopic_of_barycentricSubdivision`, Lemma 4.1 of
R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces with centers*,
arXiv:2612.46767). The complex `K` is arbitrary.

The homotopy is the simplicial homotopy on the triangulated cylinder of arXiv:2612.46767, written
in barycentric coordinates. A point `q = ∑ q(τ) · τ` of `|sd K|` is supported on a chain of
simplices. At time `t`, mass `t` in total, taken from the largest simplices of the chain, is moved
by `g`, and the remaining mass `r(τ)` of each `τ` is distributed evenly on the vertices of `τ` and
moved by `f`. If mass of `τ` is moved by `f` and mass of `τ'` is moved by `g`, then `τ ⊆ τ'`, so all
vertices of `L` that receive mass are joined in pairs by edges.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Filter Topology TauCeti.SetLike

namespace TopComb.SpacesWithCenters

attribute [local instance] Classical.decEq

/-- A simplicial complex is a **flag complex** if every finite nonempty set of vertices that are
joined in pairs by edges spans a simplex. -/
def IsFlagComplex {W : Type*} (L : AbstractSimplicialComplex W) : Prop :=
  ∀ s : Finset W, s.Nonempty → (∀ v ∈ s, ∀ w ∈ s, ({v, w} : Finset W) ∈ L) → s ∈ L

/-- Closed Vietoris–Rips complexes are flag complexes. -/
theorem isFlagComplex_ripsComplex {X : Type*} [MetricSpace X] {β : ℝ} (hβ : 0 < β) :
    IsFlagComplex (ripsComplex X hβ) := fun _ hs h =>
  ⟨hs, fun x hx y hy => (h x hx y hy).2 x (by simp) y (by simp)⟩

namespace SubdivisionHomotopy

variable {V W : Type*} {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

/-! ### The distribution of the mass -/

/-- The mass of the simplices in `ρ` that are strictly larger than `τ`. -/
def above (ρ : Finset (Face K)) (q : Face K → ℝ) (τ : Face K) : ℝ :=
  ∑ τ' ∈ ρ with τ < τ', q τ'

/-- The part of the mass of `τ` that is moved by `g` at time `t`. -/
def upper (ρ : Finset (Face K)) (q : Face K → ℝ) (t : ℝ) (τ : Face K) : ℝ :=
  min t (above ρ q τ + q τ) - min t (above ρ q τ)

theorem above_eq_of_subset {ρ ρ' : Finset (Face K)} (h : ρ ⊆ ρ') {q : Face K → ℝ}
    (hq : ∀ τ ∉ ρ, q τ = 0) (τ : Face K) : above ρ q τ = above ρ' q τ := by
  refine Finset.sum_subset (Finset.filter_subset_filter _ h) fun τ' hτ' hτ'' => hq τ' fun h' => ?_
  exact hτ'' (Finset.mem_filter.2 ⟨h', (Finset.mem_filter.1 hτ').2⟩)

theorem above_nonneg {ρ : Finset (Face K)} {q : Face K → ℝ} (hq : ∀ τ, 0 ≤ q τ) (τ : Face K) :
    0 ≤ above ρ q τ := Finset.sum_nonneg fun τ' _ => hq τ'

theorem above_add_le {ρ : Finset (Face K)} {q : Face K → ℝ} (hq : ∀ τ, 0 ≤ q τ) {τ : Face K}
    (hτ : τ ∈ ρ) : above ρ q τ + q τ ≤ ∑ τ' ∈ ρ, q τ' := by
  have hn : τ ∉ ρ.filter (τ < ·) := by simp
  rw [above, add_comm, ← Finset.sum_insert hn]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.insert_subset hτ (Finset.filter_subset _ _)) fun τ' _ _ => hq τ'

theorem above_add_le_above {ρ : Finset (Face K)} {q : Face K → ℝ} (hq : ∀ τ, 0 ≤ q τ)
    {τ τ' : Face K} (hτ : τ ∈ ρ) (h : τ' < τ) : above ρ q τ + q τ ≤ above ρ q τ' := by
  have hn : τ ∉ ρ.filter (τ < ·) := by simp
  rw [above, add_comm, ← Finset.sum_insert hn]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ => ?_) fun σ _ _ => hq σ
  rcases Finset.mem_insert.1 hσ with rfl | hσ
  · exact Finset.mem_filter.2 ⟨hτ, h⟩
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hσ).1, h.trans (Finset.mem_filter.1 hσ).2⟩

theorem upper_nonneg {ρ : Finset (Face K)} {q : Face K → ℝ} (hq : ∀ τ, 0 ≤ q τ) (t : ℝ)
    (τ : Face K) : 0 ≤ upper ρ q t τ :=
  sub_nonneg.2 (min_le_min_left _ (le_add_of_nonneg_right (hq τ)))

theorem upper_le {ρ : Finset (Face K)} {q : Face K → ℝ} (hq : ∀ τ, 0 ≤ q τ) (t : ℝ)
    (τ : Face K) : upper ρ q t τ ≤ q τ := by
  have := hq τ
  unfold upper
  rcases le_total t (above ρ q τ) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    linarith
  · rw [min_eq_right h]
    linarith [min_le_right t (above ρ q τ + q τ)]

/-- If part of the mass of `τ'` is moved by `g` and part of the mass of `τ` is moved by `f`, then
`τ'` is not strictly smaller than `τ`. -/
theorem not_lt_of_upper_ne {ρ : Finset (Face K)} {q : Face K → ℝ} (hq : ∀ τ, 0 ≤ q τ) {t : ℝ}
    {τ τ' : Face K} (hτ : τ ∈ ρ) (h : upper ρ q t τ ≠ q τ) (h' : upper ρ q t τ' ≠ 0) :
    ¬ τ' < τ := by
  intro hlt
  have h1 := above_add_le_above hq hτ hlt
  have h2 : above ρ q τ' < t := by
    by_contra hle
    push Not at hle
    refine h' ?_
    rw [upper, min_eq_left hle, min_eq_left (by linarith [hq τ']), sub_self]
  refine h ?_
  rw [upper, min_eq_right (by linarith), min_eq_right (by linarith [hq τ]), add_sub_cancel_left]

/-! ### The homotopy -/

/-- The barycentric coordinates of the homotopy at time `t`, as a sum over a finite set `ρ` of
simplices that contains the chain carrying `q`. -/
def coords (f : V → W) (g : Face K → W) (ρ : Finset (Face K)) (q : Face K → ℝ) (t : ℝ) : W →₀ ℝ :=
  ∑ τ ∈ ρ, (upper ρ q t τ • Finsupp.single (g τ) 1 +
    (q τ - upper ρ q t τ) • Finsupp.mapDomain f (faceBarycenter K τ))

theorem coords_eq_of_subset (f : V → W) (g : Face K → W) {ρ ρ' : Finset (Face K)} (h : ρ ⊆ ρ')
    {q : Face K → ℝ} (hq : ∀ τ ∉ ρ, q τ = 0) (t : ℝ) : coords f g ρ q t = coords f g ρ' q t := by
  have hu : ∀ τ, upper ρ q t τ = upper ρ' q t τ := fun τ => by
    rw [upper, upper, above_eq_of_subset h hq]
  simp only [coords, hu]
  refine Finset.sum_subset h fun τ _ hτ => ?_
  have : upper ρ' q t τ = 0 := by rw [upper, hq τ hτ, add_zero, sub_self]
  rw [this, hq τ hτ, sub_self, zero_smul, zero_smul, add_zero]

/-- The coordinates of the barycenter of `τ` moved by `f`, as a point of a simplex. -/
theorem mapDomain_faceBarycenter_mem (f : V → W) (τ : Face K) :
    Finsupp.mapDomain f (faceBarycenter K τ) ∈
      convexHull ℝ ((fun w => Finsupp.single w (1 : ℝ)) '' (τ.1.image f : Set W)) := by
  have h := (StandardSimplex.map (σ := τ.1) ⟨faceBarycenter K τ, faceBarycenter_mem K τ⟩ f).2
  rwa [StandardSimplex.map_val, Finset.coe_image] at h

theorem coords_mem {f : V → W} {g : Face K → W} {ρ : Finset (Face K)} {q : Face K → ℝ} {t : ℝ}
    (hq : ∀ τ, 0 ≤ q τ) (hsum : ∑ τ ∈ ρ, q τ = 1) {s : Finset W}
    (hg : ∀ τ ∈ ρ, upper ρ q t τ ≠ 0 → g τ ∈ s)
    (hf : ∀ τ ∈ ρ, upper ρ q t τ ≠ q τ → τ.1.image f ⊆ s) :
    coords f g ρ q t ∈ convexHull ℝ ((fun w => Finsupp.single w (1 : ℝ)) '' (s : Set W)) := by
  set C := convexHull ℝ ((fun w => Finsupp.single w (1 : ℝ)) '' (s : Set W)) with hC
  have hconv : Convex ℝ C := convex_convexHull ℝ _
  -- each summand is `q τ` times a point of the simplex
  have hz : ∀ τ ∈ ρ, ∃ z, (q τ ≠ 0 → z ∈ C) ∧ upper ρ q t τ • Finsupp.single (g τ) 1 +
      (q τ - upper ρ q t τ) • Finsupp.mapDomain f (faceBarycenter K τ) = q τ • z := by
    intro τ hτ
    have hu := upper_nonneg (ρ := ρ) hq t τ
    have hl := sub_nonneg.2 (upper_le (ρ := ρ) hq t τ)
    have h1 : upper ρ q t τ ≠ 0 → Finsupp.single (g τ) (1 : ℝ) ∈ C := fun h =>
      subset_convexHull ℝ _ (Set.mem_image_of_mem _ (hg τ hτ h))
    have h2 : upper ρ q t τ ≠ q τ → Finsupp.mapDomain f (faceBarycenter K τ) ∈ C := fun h =>
      convexHull_mono (Set.image_mono (Finset.coe_subset.2 (hf τ hτ h)))
        (mapDomain_faceBarycenter_mem f τ)
    by_cases h0 : q τ = 0
    · refine ⟨0, fun h => absurd h0 h, ?_⟩
      have h3 : upper ρ q t τ = 0 := le_antisymm (h0 ▸ upper_le hq t τ) hu
      simp [h0, h3]
    by_cases h3 : upper ρ q t τ = 0
    · exact ⟨_, fun _ => h2 (by rw [h3]; exact Ne.symm h0), by simp [h3]⟩
    by_cases h4 : upper ρ q t τ = q τ
    · exact ⟨_, fun _ => h1 h3, by simp [h4]⟩
    refine ⟨(upper ρ q t τ / q τ) • Finsupp.single (g τ) 1 +
      ((q τ - upper ρ q t τ) / q τ) • Finsupp.mapDomain f (faceBarycenter K τ),
      fun _ => hconv (h1 h3) (h2 h4) (div_nonneg hu (hq τ)) (div_nonneg hl (hq τ)) ?_, ?_⟩
    · rw [← add_div, add_sub_cancel, div_self h0]
    · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
  choose! z hzC hzq using hz
  have h1 : coords f g ρ q t = ∑ τ ∈ ρ with q τ ≠ 0, q τ • z τ := by
    rw [coords, Finset.sum_congr rfl hzq, Finset.sum_filter_of_ne]
    rintro τ - h h0
    exact h (by rw [h0, zero_smul])
  rw [h1]
  refine hconv.sum_mem (fun τ _ => hq τ) ?_ fun τ hτ =>
    hzC τ (Finset.mem_filter.1 hτ).1 (Finset.mem_filter.1 hτ).2
  rw [← hsum]
  exact Finset.sum_filter_of_ne fun _ _ h => h

open PreAbstractSimplicialComplex (SimplicialMap)

variable (hL : IsFlagComplex L)
  (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
  (g : SimplicialMap (sd K).toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
  (hfg : ∀ σ : Face K, insert (g σ) (σ.1.image f) ∈ L)

theorem sum_support_eq_one (q : Realization (sd K)) : ∑ τ ∈ q.1.support, q.1 τ = 1 :=
  Realization.sum_eq_one _ q

include hL hfg in
/-- The vertices that receive mass at time `t` span a simplex of `L`. -/
theorem exists_mem (q : Realization (sd K)) (t : ℝ) :
    ∃ s ∈ L, (∀ τ ∈ q.1.support, upper q.1.support q.1 t τ ≠ 0 → g τ ∈ s) ∧
      ∀ τ ∈ q.1.support, upper q.1.support q.1 t τ ≠ q.1 τ → τ.1.image f ⊆ s := by
  have hq : ∀ τ, 0 ≤ q.1 τ := Realization.nonneg _ q
  set ρ := q.1.support with hρ
  have hmem : ρ ∈ sd K := support_mem _ q
  have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.1 hmem).2
  let s₁ := (ρ.filter fun τ => upper ρ q.1 t τ ≠ 0).image g
  let s₂ := (ρ.filter fun τ => upper ρ q.1 t τ ≠ q.1 τ).biUnion fun τ => τ.1.image f
  have h1 : ∀ τ ∈ ρ, upper ρ q.1 t τ ≠ 0 → g τ ∈ s₁ ∪ s₂ := fun τ hτ h =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hτ, h⟩))
  have h2 : ∀ τ ∈ ρ, upper ρ q.1 t τ ≠ q.1 τ → τ.1.image f ⊆ s₁ ∪ s₂ := fun τ hτ h =>
    (Finset.subset_biUnion_of_mem (fun τ : Face K => τ.1.image f)
      (Finset.mem_filter.2 ⟨hτ, h⟩)).trans Finset.subset_union_right
  have hsub : ∀ {a b : Finset W}, a ∈ L → b.Nonempty → b ⊆ a → b ∈ L := fun ha hb hba =>
    (L.isRelLowerSet_faces ha).2 hba hb
  have hfg' : ∀ τ ∈ ρ, ∀ v ∈ τ.1, upper ρ q.1 t τ ≠ q.1 τ → ∀ τ' ∈ ρ, upper ρ q.1 t τ' ≠ 0 →
      ({f v, g τ'} : Finset W) ∈ L := by
    intro τ hτ v hv h τ' hτ' h'
    have hle : τ.1 ⊆ τ'.1 := by
      rcases hchain τ hτ τ' hτ' with h3 | h3
      · exact h3
      · by_contra hne
        exact not_lt_of_upper_ne hq hτ h h' (lt_of_le_not_ge h3 hne)
    refine hsub (hfg τ') (by simp) ?_
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hle hv))
    · rw [Finset.mem_singleton.1 hw]
      exact Finset.mem_insert_self _ _
  refine ⟨s₁ ∪ s₂, hL _ ?_ ?_, h1, h2⟩
  · obtain ⟨τ, hτ⟩ := support_nonempty _ q
    by_cases h : upper ρ q.1 t τ = 0
    · obtain ⟨v, hv⟩ := face_nonempty τ
      refine ⟨f v, h2 τ hτ ?_ (Finset.mem_image_of_mem _ hv)⟩
      rw [h]
      exact (Finsupp.mem_support_iff.1 hτ).symm
    · exact ⟨g τ, h1 τ hτ h⟩
  · intro a ha b hb
    rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 hb
      have hpair : ({τ, τ'} : Finset (Face K)) ∈ sd K :=
        (TauCeti.PreAbstractSimplicialComplex.pair_mem_barycentricSubdivision_iff τ τ').2
          (hchain τ (Finset.mem_filter.1 hτ).1 τ' (Finset.mem_filter.1 hτ').1)
      simpa [Finset.image_insert] using g.map_face hpair
    · obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨τ, hτ, hb⟩ := Finset.mem_biUnion.1 hb
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
      rw [Finset.pair_comm]
      exact hfg' τ (Finset.mem_filter.1 hτ).1 v hv (Finset.mem_filter.1 hτ).2 τ'
        (Finset.mem_filter.1 hτ').1 (Finset.mem_filter.1 hτ').2
    · obtain ⟨τ, hτ, ha⟩ := Finset.mem_biUnion.1 ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 hb
      exact hfg' τ (Finset.mem_filter.1 hτ).1 v hv (Finset.mem_filter.1 hτ).2 τ'
        (Finset.mem_filter.1 hτ').1 (Finset.mem_filter.1 hτ').2
    · obtain ⟨τ, hτ, ha⟩ := Finset.mem_biUnion.1 ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨τ', hτ', hb⟩ := Finset.mem_biUnion.1 hb
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hb
      rcases hchain τ (Finset.mem_filter.1 hτ).1 τ' (Finset.mem_filter.1 hτ').1 with h | h
      · refine hsub (f.map_face τ'.2) (by simp) ?_
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_image_of_mem _ (h hv), Finset.mem_image_of_mem _ hv'⟩
      · refine hsub (f.map_face τ.2) (by simp) ?_
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_image_of_mem _ hv, Finset.mem_image_of_mem _ (h hv')⟩

/-- The value of the homotopy. -/
def value (p : unitInterval × Realization (sd K)) : Realization L :=
  ⟨coords f g p.2.1.support p.2.1 p.1, by
    obtain ⟨s, hs, h1, h2⟩ := exists_mem hL f g hfg p.2 p.1
    refine mem_realization_iff.2 ⟨s, hs, ?_⟩
    rw [Finset.coe_image]
    exact coords_mem (Realization.nonneg _ p.2) (sum_support_eq_one p.2) h1 h2⟩

theorem value_val (p : unitInterval × Realization (sd K)) {ρ : Finset (Face K)}
    (hρ : p.2.1.support ⊆ ρ) :
    (value hL f g hfg p).1 = coords f g ρ p.2.1 p.1 :=
  coords_eq_of_subset _ _ hρ (fun _ h => Finsupp.notMem_support_iff.1 h) _

theorem continuous_value : Continuous (value hL f g hfg) := by
  rw [continuous_prod_iff_faceInclusion]
  intro ρ
  have hsupp : ∀ p : unitInterval × StandardSimplex ρ.1,
      (faceInclusion (sd K) ρ p.2).1.support ⊆ ρ.1 := fun p => by
    rw [faceInclusion_val]
    exact StandardSimplex.support_subset p.2
  have hval : ∀ p : unitInterval × StandardSimplex ρ.1,
      (value hL f g hfg (p.1, faceInclusion (sd K) ρ p.2)).1 = coords f g ρ.1 p.2.1 p.1 := by
    intro p
    rw [value_val hL f g hfg _ (hsupp p), faceInclusion_val]
  have hcoe : Continuous fun x : StandardSimplex ρ.1 => (x.1 : Face K → ℝ) :=
    continuous_induced_dom
  have hcoord : ∀ τ, Continuous fun p : unitInterval × StandardSimplex ρ.1 => p.2.1 τ := fun τ =>
    (continuous_apply τ).comp (hcoe.comp continuous_snd)
  have hab : ∀ τ, Continuous fun p : unitInterval × StandardSimplex ρ.1 =>
      above ρ.1 p.2.1 τ := fun τ =>
    continuous_finsetSum _ fun τ' _ => hcoord τ'
  have ht : Continuous fun p : unitInterval × StandardSimplex ρ.1 => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hup : ∀ τ, Continuous fun p : unitInterval × StandardSimplex ρ.1 =>
      upper ρ.1 p.2.1 p.1 τ := fun τ =>
    (ht.min ((hab τ).add (hcoord τ))).sub (ht.min (hab τ))
  refine Simplicial.continuous_realization_of_eventually_support_subset (fun w => ?_) fun p =>
    ⟨ρ.1.image g ∪ ρ.1.biUnion fun τ => τ.1.image f, Eventually.of_forall fun p => ?_⟩
  · simp only [hval, coords, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    exact continuous_finsetSum _ fun τ _ => ((hup τ).mul continuous_const).add
      (((hcoord τ).sub (hup τ)).mul continuous_const)
  · rw [hval]
    have hmem := coords_mem (f := f) (g := g) (t := p.1) (ρ := ρ.1) (StandardSimplex.nonneg p.2)
      ((Finsupp.sum_of_support_subset _ (StandardSimplex.support_subset p.2) (fun _ r => r)
        (by simp)).symm.trans (StandardSimplex.sum_eq_one p.2))
      (s := ρ.1.image g ∪ ρ.1.biUnion fun τ => τ.1.image f)
      (fun τ hτ _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hτ))
      (fun τ hτ _ => (Finset.subset_biUnion_of_mem (fun τ : Face K => τ.1.image f) hτ).trans
        Finset.subset_union_right)
    exact (mem_standardSimplex_iff.1 hmem).2.2

theorem value_zero (q : Realization (sd K)) :
    value hL f g hfg (0, q) = f.realizationMap (barycentricSubdivisionRealizationMap K q) := by
  apply Subtype.ext
  have hu : ∀ τ, upper q.1.support q.1 0 τ = 0 := fun τ => by
    have h1 := above_nonneg (ρ := q.1.support) (Realization.nonneg _ q) τ
    rw [upper, min_eq_left h1, min_eq_left (add_nonneg h1 (Realization.nonneg _ q τ)), sub_self]
  rw [SimplicialMap.realizationMap_val, barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_eq_linearCombination, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.mapDomain_finsetSum]
  simp only [value, coords, Set.Icc.coe_zero, hu, zero_smul, zero_add, sub_zero,
    Finsupp.mapDomain_smul]

theorem value_one (q : Realization (sd K)) :
    value hL f g hfg (1, q) = g.realizationMap q := by
  apply Subtype.ext
  have hu : ∀ τ ∈ q.1.support, upper q.1.support q.1 1 τ = q.1 τ := fun τ hτ => by
    have h1 := above_add_le (Realization.nonneg _ q) hτ
    rw [sum_support_eq_one] at h1
    rw [upper, min_eq_right h1, min_eq_right (by linarith [Realization.nonneg _ q τ]),
      add_sub_cancel_left]
  rw [SimplicialMap.realizationMap_val, Finsupp.mapDomain, Finsupp.sum]
  simp only [value, coords, Set.Icc.coe_one]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [hu τ hτ, sub_self, zero_smul, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The homotopy on `|sd K|`. -/
def homotopy : (f.realizationMap.comp
    ⟨barycentricSubdivisionRealizationMap K,
      continuous_barycentricSubdivisionRealizationMap K⟩).Homotopy g.realizationMap where
  toFun := value hL f g hfg
  continuous_toFun := continuous_value hL f g hfg
  map_zero_left := value_zero hL f g hfg
  map_one_left := value_one hL f g hfg

end SubdivisionHomotopy

open PreAbstractSimplicialComplex (SimplicialMap)

/-- The homeomorphism `|K| → |sd K|` as a continuous map. -/
def toSdMap {V : Type*} (K : AbstractSimplicialComplex V) : C(Realization K, Realization (sd K)) :=
  ⟨toSd K, continuous_toSd K⟩

/-- **Lemma 4.1 of arXiv:2612.46767.** Let `L` be a flag complex and let `f : K → L` and
`g : sd K → L` be simplicial maps. If, for every simplex `σ` of `K`, the vertices of `f(σ)`
together with the vertex `g(σ)` span a simplex of `L`, then `|f|` and `|g|` are homotopic, where
`|K|` is identified with `|sd K|` by the canonical homeomorphism. -/
theorem realizationMap_homotopic_of_barycentricSubdivision {V W : Type*}
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} (hL : IsFlagComplex L)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : SimplicialMap (sd K).toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hfg : ∀ σ : Face K, insert (g σ) (σ.1.image f) ∈ L) :
    f.realizationMap.Homotopic (g.realizationMap.comp
      (barycentricSubdivisionRealizationHomeomorph K).symm) := by
  have h := ContinuousMap.Homotopic.comp ⟨SubdivisionHomotopy.homotopy hL f g hfg⟩
    (ContinuousMap.Homotopic.refl (toSdMap K))
  have he : (f.realizationMap.comp ⟨barycentricSubdivisionRealizationMap K,
      continuous_barycentricSubdivisionRealizationMap K⟩).comp (toSdMap K) = f.realizationMap :=
    ContinuousMap.ext fun p => congrArg f.realizationMap
      (barycentricSubdivisionRealizationMap_toSd K p)
  rw [he] at h
  exact h

end TopComb.SpacesWithCenters
