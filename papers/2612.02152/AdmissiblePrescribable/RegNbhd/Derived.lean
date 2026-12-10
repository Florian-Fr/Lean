module

public import AdmissiblePrescribable.RegNbhd.SimplexCoord
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Topology.PL.Map
public import TauCeti.Analysis.Convex.Polyhedron.Simplex
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Derived subdivisions as weights on chains (C3(b))

Let `K` be a finite geometric simplicial complex (its faces listed by a finset `Fs`) and choose a
point `b s` in the open simplex of each face `s`. The first derived subdivision of `K` with these
points has a simplex `conv {b s₀, …, b s_k}` for every chain `s₀ ⊂ ⋯ ⊂ s_k` of faces. We do not
build it as a simplicial complex. Instead every point `x ∈ |K|` has a unique *derived
representation*: nonnegative weights `w` on the faces, supported on a chain, with
`∑ w s = 1` and `∑ w s • b s = x` (`exists_isRep`, `isRep_unique`). The peeling argument: the
largest face of the chain is the carrier of `x`, and `x = lineMap (b s) y t` with `y` on a proper
face, where `t` and `y` are determined by the radial structure of the simplex
(`SimplexCoord.lean`).

For a second choice `b'` of points, the *derived map* `x ↦ ∑ w s • b' s` is then a PL
self-bijection of `|K|` with inverse the derived map from `b'` back to `b`
(`derivedMap_derivedMap`, `isPiecewiseAffineOn_derivedMap`): on the derived simplex of a chain it
is the affine map `b s ↦ b' s`.
-/

noncomputable section

open Set Finset Geometry

namespace AdmissiblePrescribable.RegNbhd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine maps commute with convex combinations. -/
theorem affine_sum_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ᴬ[ℝ] F)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (p : ι → E) (hw : ∑ i ∈ S, w i = 1) :
    f (∑ i ∈ S, w i • p i) = ∑ i ∈ S, w i • f (p i) := by
  rw [← S.affineCombination_eq_linear_combination p w hw,
    ← S.affineCombination_eq_linear_combination _ w hw]
  exact S.map_affineCombination p w hw f.toAffineMap

/-- Affine functionals vanish on combinations with total weight zero that vanish. -/
theorem affine_sum_mul_eq_zero (f : E →ᴬ[ℝ] ℝ) {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (p : ι → E) (hw : ∑ i ∈ S, w i = 0) (hp : ∑ i ∈ S, w i • p i = 0) :
    ∑ i ∈ S, w i * f (p i) = 0 := by
  have h : ∀ i ∈ S, w i * f (p i) = w i * f.contLinear (p i) + w i * f 0 := fun i _ => by
    rw [← mul_add, f.decomp]
    simp
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.sum_mul, hw, zero_mul, add_zero]
  have := congrArg f.contLinear hp
  rw [map_sum, map_zero] at this
  simpa [smul_eq_mul] using this

/-- The rest of a derived representation below its largest face `s`, renormalized. -/
def restWeights {E : Type*} [DecidableEq E] (w : Finset E → ℝ) (s : Finset E) (u : Finset E) : ℝ :=
  (w u - if u = s then w s else 0) / (1 - w s)

theorem restWeights_self {E : Type*} [DecidableEq E] (w : Finset E → ℝ) (s : Finset E) : restWeights w s s = 0 := by
  simp [restWeights]

theorem restWeights_of_ne {E : Type*} [DecidableEq E] (w : Finset E → ℝ) {s u : Finset E} (h : u ≠ s) :
    restWeights w s u = w u / (1 - w s) := by
  rw [restWeights, ite_eq_right h, sub_zero]

theorem restWeights_ne_zero {E : Type*} [DecidableEq E] {w : Finset E → ℝ} {s u : Finset E}
    (h : restWeights w s u ≠ 0) : u ≠ s ∧ w u ≠ 0 := by
  by_cases hus : u = s
  · rw [hus, restWeights_self] at h
    exact absurd rfl h
  · rw [restWeights_of_ne w hus] at h
    exact ⟨hus, fun h0 => h (by rw [h0, zero_div])⟩

variable (Fs : Finset (Finset E)) (b : Finset E → E)

/-- `w` is a derived representation of `x`: nonnegative weights on faces in `Fs`, supported on a
chain, with total weight `1` and barycentre `∑ w s • b s = x`. -/
structure IsRep (x : E) (w : Finset E → ℝ) : Prop where
  supp : ∀ s, w s ≠ 0 → s ∈ Fs
  nonneg : ∀ s, 0 ≤ w s
  chain : ∀ s t, w s ≠ 0 → w t ≠ 0 → s ⊆ t ∨ t ⊆ s
  sum_one : ∑ s ∈ Fs, w s = 1
  sum_eq : ∑ s ∈ Fs, w s • b s = x

variable {Fs b}

/-- A derived representation has a largest face. -/
theorem IsRep.exists_top {x : E} {w : Finset E → ℝ} (h : IsRep Fs b x w) :
    ∃ s, w s ≠ 0 ∧ ∀ t, w t ≠ 0 → t ⊆ s := by
  classical
  set S := Fs.filter (fun s => w s ≠ 0)
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : ∑ s ∈ Fs, w s = 0 := Finset.sum_eq_zero fun s hs => by
      by_contra h0
      have : s ∈ S := Finset.mem_filter.2 ⟨hs, h0⟩
      rw [hne] at this
      simp at this
    rw [h.sum_one] at h0
    norm_num at h0
  obtain ⟨s, hs, hmax⟩ := S.exists_max_image Finset.card hS
  have hs' := (Finset.mem_filter.1 hs).2
  refine ⟨s, hs', fun t ht => ?_⟩
  rcases h.chain s t hs' ht with hst | hts
  · have := hmax t (Finset.mem_filter.2 ⟨h.supp t ht, ht⟩)
    rw [Finset.eq_of_subset_of_card_le hst this]
  · exact hts

theorem IsRep.le_one {x : E} {w : Finset E → ℝ} (h : IsRep Fs b x w) (s : Finset E) :
    w s ≤ 1 := by
  by_cases hs : w s = 0
  · rw [hs]
    exact zero_le_one
  · rw [← h.sum_one]
    exact Finset.single_le_sum (fun t _ => h.nonneg t) (h.supp s hs)

/-- The sums of a derived representation run over its support. -/
theorem IsRep.sum_smul_filter {x : E} {w : Finset E → ℝ} [DecidablePred fun s => w s ≠ 0]
    (h : IsRep Fs b x w) : ∑ s ∈ Fs.filter (fun s => w s ≠ 0), w s • b s = x := by
  rw [← h.sum_eq]
  exact Finset.sum_filter_of_ne fun s _ hs h0 => hs (by rw [h0, zero_smul])

theorem IsRep.sum_filter {x : E} {w : Finset E → ℝ} [DecidablePred fun s => w s ≠ 0]
    (h : IsRep Fs b x w) : ∑ s ∈ Fs.filter (fun s => w s ≠ 0), w s = 1 := by
  rw [← h.sum_one]
  exact Finset.sum_filter_of_ne fun s _ hs => hs

/-- The same weights with other points. -/
theorem IsRep.change {x : E} {w : Finset E → ℝ} (h : IsRep Fs b x w) (b' : Finset E → E) :
    IsRep Fs b' (∑ s ∈ Fs, w s • b' s) w :=
  ⟨h.supp, h.nonneg, h.chain, h.sum_one, rfl⟩

variable {K : SimplicialComplex ℝ E} (hFs : ∀ s ∈ Fs, s ∈ K.faces)
  (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
include hFs hb

omit hFs in
theorem mem_convexHull_self_of_face {s : Finset E} (hs : s ∈ K.faces) :
    b s ∈ convexHull ℝ (s : Set E) :=
  intrinsicInterior_subset (hb s hs)

/-- A derived representation supported below `s` represents a point of the simplex `s`. -/
theorem IsRep.mem_convexHull {x : E} {w : Finset E → ℝ} (h : IsRep Fs b x w) {s : Finset E}
    (hs : ∀ t, w t ≠ 0 → t ⊆ s) : x ∈ convexHull ℝ (s : Set E) := by
  classical
  rw [← h.sum_smul_filter]
  refine (convex_convexHull ℝ _).sum_mem (fun t _ => h.nonneg t) h.sum_filter fun t ht => ?_
  obtain ⟨htF, ht0⟩ := Finset.mem_filter.1 ht
  exact convexHull_mono (by exact_mod_cast hs t ht0)
    (mem_convexHull_self_of_face hb (hFs t htF))

/-- The largest face of a derived representation is the carrier of the point. -/
theorem IsRep.mem_intrinsicInterior {x : E} {w : Finset E → ℝ} (h : IsRep Fs b x w)
    {s : Finset E} (hs0 : w s ≠ 0) (hs : ∀ t, w t ≠ 0 → t ⊆ s) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  classical
  have hsK := hFs s (h.supp s hs0)
  have hind := K.indep hsK
  have hx := h.mem_convexHull hFs hb hs
  rw [mem_intrinsicInterior_iff_simplexCoord hind]
  refine ⟨convexHull_subset_affineSpan _ hx, fun i => ?_⟩
  rw [← h.sum_smul_filter, affine_sum_smul _ _ _ _ h.sum_filter]
  simp only [smul_eq_mul]
  have hmem : s ∈ Fs.filter (fun s => w s ≠ 0) := Finset.mem_filter.2 ⟨h.supp s hs0, hs0⟩
  have hnn : ∀ t ∈ Fs.filter (fun s => w s ≠ 0), 0 ≤ w t * simplexCoord hind i (b t) := by
    intro t ht
    obtain ⟨htF, ht0⟩ := Finset.mem_filter.1 ht
    refine mul_nonneg (h.nonneg t) (simplexCoord_nonneg hind ?_ i)
    exact convexHull_mono (by exact_mod_cast hs t ht0)
      (mem_convexHull_self_of_face hb (hFs t htF))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn hmem)
  exact mul_pos ((h.nonneg s).lt_of_ne' hs0)
    (((mem_intrinsicInterior_iff_simplexCoord hind).1 (hb s hsK)).2 i)

omit hFs in
/-- **Existence of derived representations.** -/
theorem exists_isRep [DecidableEq E] (hFs' : ∀ s ∈ K.faces, s ∈ Fs) :
    ∀ n : ℕ, ∀ s ∈ K.faces, s.card ≤ n → ∀ x ∈ convexHull ℝ (s : Set E),
      ∃ w, IsRep Fs b x w ∧ ∀ t, w t ≠ 0 → t ⊆ s := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs hcard
    have := (K.nonempty_of_mem_faces hs).card_pos
    omega
  | succ n ih =>
    intro s hs hcard x hx
    by_cases hxb : x = b s
    · refine ⟨fun t => if t = s then 1 else 0, ⟨fun t ht => ?_, fun t => ?_, fun t u ht hu => ?_,
        ?_, ?_⟩, fun t ht => ?_⟩
      · rw [ite_ne_right_iff] at ht
        rw [ht.1]
        exact hFs' s hs
      · split_ifs <;> norm_num
      · rw [ite_ne_right_iff] at ht hu
        rw [ht.1, hu.1]
        exact Or.inl subset_rfl
      · rw [Finset.sum_ite_eq' Fs s, ite_eq_left (hFs' s hs)]
      · simp only [ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_eq' Fs s, ite_eq_left (hFs' s hs), hxb]
      · rw [ite_ne_right_iff] at ht
        rw [ht.1]
    · obtain ⟨t, ⟨ht0, ht1⟩, v, y, hy, rfl⟩ := exists_radial (K.indep hs) (hb s hs) hx hxb
      have hne : (s.erase v).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne] at hy
        simp at hy
      have hs'K : s.erase v ∈ K.faces := K.down_closed hs (Finset.erase_subset _ _) hne
      have hcard' : (s.erase v).card ≤ n := by
        rw [Finset.card_erase_of_mem v.2]
        omega
      obtain ⟨wy, hwy, hwys⟩ := ih (s.erase v) hs'K hcard' y hy
      have hws : wy s = 0 := by
        by_contra h0
        have := hwys s h0
        exact (Finset.notMem_erase (v : E) s) (this v.2)
      refine ⟨fun u => (if u = s then 1 - t else 0) + t * wy u, ⟨fun u hu => ?_, fun u => ?_,
        fun u u' hu hu' => ?_, ?_, ?_⟩, fun u hu => ?_⟩
      · by_cases hus : u = s
        · rw [hus]
          exact hFs' s hs
        · rw [ite_eq_right hus, zero_add] at hu
          exact hwy.supp u (right_ne_zero_of_mul hu)
      · have := hwy.nonneg u
        split_ifs <;> nlinarith
      · have key : ∀ u, (if u = s then 1 - t else 0) + t * wy u ≠ 0 → u ⊆ s := by
          intro u hu
          by_cases hus : u = s
          · rw [hus]
          · rw [ite_eq_right hus, zero_add] at hu
            exact (hwys u (right_ne_zero_of_mul hu)).trans (Finset.erase_subset _ _)
        by_cases hus : u = s
        · exact Or.inr (hus ▸ key u' hu')
        by_cases hus' : u' = s
        · exact Or.inl (hus' ▸ key u hu)
        rw [ite_eq_right hus, zero_add] at hu
        rw [ite_eq_right hus', zero_add] at hu'
        exact hwy.chain u u' (right_ne_zero_of_mul hu) (right_ne_zero_of_mul hu')
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Fs s, ite_eq_left (hFs' s hs),
          ← Finset.mul_sum, hwy.sum_one]
        ring
      · simp only [add_smul, ite_smul, zero_smul, mul_smul]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Fs s, ite_eq_left (hFs' s hs),
          ← Finset.smul_sum, hwy.sum_eq, AffineMap.lineMap_apply_module]
      · simp only at hu
        by_cases hus : u = s
        · rw [hus]
        · rw [ite_eq_right hus, zero_add] at hu
          exact (hwys u (right_ne_zero_of_mul hu)).trans (Finset.erase_subset _ _)

omit hFs hb in
/-- Peeling off the largest face. -/
theorem IsRep.rest [DecidableEq E] {x : E} {w : Finset E → ℝ} (h : IsRep Fs b x w) {s : Finset E}
    (hs0 : w s ≠ 0) (hs : ∀ t, w t ≠ 0 → t ⊆ s) (hlt : w s < 1) :
    IsRep Fs b (∑ u ∈ Fs, restWeights w s u • b u) (restWeights w s) ∧
      x = AffineMap.lineMap (b s) (∑ u ∈ Fs, restWeights w s u • b u) (1 - w s) ∧
      ∀ u, restWeights w s u ≠ 0 → u ⊂ s := by
  classical
  have hsF := h.supp s hs0
  have h1 : 0 < 1 - w s := by linarith
  refine ⟨⟨fun u hu => h.supp u (restWeights_ne_zero hu).2, fun u => ?_, fun u u' hu hu' =>
    h.chain u u' (restWeights_ne_zero hu).2 (restWeights_ne_zero hu').2, ?_, rfl⟩, ?_,
    fun u hu => ?_⟩
  · by_cases hus : u = s
    · rw [hus, restWeights_self]
    · rw [restWeights_of_ne w hus]
      exact div_nonneg (h.nonneg u) h1.le
  · simp only [restWeights]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, h.sum_one, Finset.sum_ite_eq' Fs s, ite_eq_left hsF,
      div_self h1.ne']
  · simp only [restWeights, div_eq_inv_mul, mul_smul, sub_smul, ite_smul, zero_smul]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq' Fs s, ite_eq_left hsF, h.sum_eq,
      AffineMap.lineMap_apply_module, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
    abel_nf
  · obtain ⟨hus, hu0⟩ := restWeights_ne_zero hu
    exact Finset.ssubset_iff_subset_ne.2 ⟨hs u hu0, hus⟩

omit hFs hb in
/-- A derived representation with all its weight on `s` is the indicator of `s`. -/
theorem IsRep.eq_indicator [DecidableEq E] {x : E} {w : Finset E → ℝ} (h : IsRep Fs b x w) {s : Finset E}
    (hs1 : w s = 1) : w = fun u => if u = s then 1 else 0 := by
  classical
  have hs0 : w s ≠ 0 := by rw [hs1]; exact one_ne_zero
  have hsF := h.supp s hs0
  have hrest : ∑ u ∈ Fs.erase s, w u = 0 := by
    have := h.sum_one
    rw [← Finset.add_sum_erase _ _ hsF, hs1] at this
    linarith
  funext u
  by_cases hus : u = s
  · rw [ite_eq_left hus, hus, hs1]
  · rw [ite_eq_right hus]
    by_cases huF : u ∈ Fs
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ => h.nonneg t).1 hrest u
        (Finset.mem_erase.2 ⟨hus, huF⟩)
    · by_contra h0
      exact huF (h.supp u h0)

/-- **Uniqueness of derived representations.** -/
theorem isRep_unique [DecidableEq E] : ∀ n : ℕ, ∀ x : E, ∀ w w' : Finset E → ℝ, IsRep Fs b x w →
    IsRep Fs b x w' → (∀ u, w u ≠ 0 → u.card ≤ n) → w = w' := by
  classical
  intro n
  induction n with
  | zero =>
    intro x w w' h _ hn
    obtain ⟨s, hs0, -⟩ := h.exists_top
    have := hn s hs0
    have := (K.nonempty_of_mem_faces (hFs s (h.supp s hs0))).card_pos
    omega
  | succ n ih =>
    intro x w w' h h' hn
    obtain ⟨s, hs0, hs⟩ := h.exists_top
    obtain ⟨s', hs0', hs'⟩ := h'.exists_top
    have hsK := hFs s (h.supp s hs0)
    have hs'K := hFs s' (h'.supp s' hs0')
    have heq : s = s' := K.eq_of_mem_intrinsicInterior hsK hs'K
      (h.mem_intrinsicInterior hFs hb hs0 hs) (h'.mem_intrinsicInterior hFs hb hs0' hs')
    subst heq
    have hind := K.indep hsK
    have hbpos := ((mem_intrinsicInterior_iff_simplexCoord hind).1 (hb s hsK)).2
    -- a point on a proper face of `s` has a vanishing coordinate
    have hzero : ∀ (v : Finset E → ℝ) (y : E), IsRep Fs b y v → (∀ u, v u ≠ 0 → u ⊂ s) →
        y ∈ convexHull ℝ (s : Set E) ∧ ∃ i : s, simplexCoord hind i y = 0 := by
      intro v y hv hvs
      obtain ⟨s2, hs20, hs2⟩ := hv.exists_top
      have hss := hvs s2 hs20
      obtain ⟨i, his, hi2⟩ := Finset.exists_of_ssubset hss
      have hy2 := hv.mem_convexHull hFs hb hs2
      exact ⟨convexHull_mono (by exact_mod_cast hss.subset) hy2, ⟨i, his⟩,
        simplexCoord_eq_zero_of_mem_affineSpan hind hss.subset
          (convexHull_subset_affineSpan _ hy2) hi2⟩
    -- the case of a representation concentrated on `s`
    have hcase : ∀ (w w' : Finset E → ℝ), IsRep Fs b x w → IsRep Fs b x w' → w s = 1 →
        w' s ≠ 0 → (∀ t, w' t ≠ 0 → t ⊆ s) → w' s = 1 := by
      intro w w' h h' hws hws0 hws'
      by_contra hne
      have hlt : w' s < 1 := lt_of_le_of_ne (h'.le_one s) hne
      obtain ⟨hr, hx, hrs⟩ := h'.rest hws0 hws' hlt
      have hxb : x = b s := by
        rw [h.eq_indicator hws] at h
        rw [← h.sum_eq]
        simp only [ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_eq' Fs s, ite_eq_left (h.supp s (by simp))]
      obtain ⟨-, i, hi⟩ := hzero _ _ hr hrs
      have ht : (1 - w' s) ≠ 0 := by linarith
      have hyb := lineMap_injective_right ht ((AffineMap.lineMap_same_apply (b s) (1 - w' s)).trans
        (hxb.symm.trans hx))
      rw [← hyb] at hi
      exact (hbpos i).ne' hi
    by_cases h1 : w s = 1
    · have h1' := hcase w w' h h' h1 hs0' hs'
      rw [h.eq_indicator h1, h'.eq_indicator h1']
    by_cases h1' : w' s = 1
    · exact absurd (hcase w' w h' h h1' hs0 hs) h1
    have hlt : w s < 1 := lt_of_le_of_ne (h.le_one s) h1
    have hlt' : w' s < 1 := lt_of_le_of_ne (h'.le_one s) h1'
    obtain ⟨hr, hx, hrs⟩ := h.rest hs0 hs hlt
    obtain ⟨hr', hx', hrs'⟩ := h'.rest hs0' hs' hlt'
    obtain ⟨hyc, i, hi⟩ := hzero _ _ hr hrs
    obtain ⟨hyc', i', hi'⟩ := hzero _ _ hr' hrs'
    have hxx := hx.symm.trans hx'
    have htt := radial_unique hind (hb s hsK) hyc hi hyc' hi' (by linarith) (by linarith) hxx
    have hws : w s = w' s := by linarith
    rw [htt] at hxx
    have hyy := lineMap_injective_right (by linarith) hxx
    have hrr := ih _ _ _ hr (hyy ▸ hr') fun u hu => by
      have := Finset.card_lt_card (hrs u hu)
      have := hn s hs0
      omega
    funext u
    by_cases hus : u = s
    · rw [hus, hws]
    · have := congrFun hrr u
      rw [restWeights_of_ne w hus, restWeights_of_ne w' hus, ← hws] at this
      have hne : (1 - w s) ≠ 0 := by linarith
      field_simp at this
      exact this

end AdmissiblePrescribable.RegNbhd
