module

public import TopComb.PolytopeTverberg.SimplexMap
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Coordinates of a simplex on a polytope

Let `P` be a nonempty polytope of dimension `m`. There is a continuous bijection `h` from `P` to
the simplex `Δ_m` such that every point `r` of the minimal face of `p` satisfies
`supp (h r) ⊆ supp (h p)` (`exists_simplexCoordinates`). So the preimage of every face of the
simplex is a union of faces of `P`. This is Theorem 1 of B. Grünbaum, *On the facial structure of
convex polytopes*, Bull. Amer. Math. Soc. 71 (1965), 559–560, in coordinates. Moreover a point whose
image has a support with `k + 1` elements lies in a face of dimension at most `k`.

## The proof

The proof is by induction on `m`. Let `v` be a vertex of `P`, and let `Q = P ∩ {l = c}` be the
section by a hyperplane that separates `v` from the other vertices.

* `exists_vertexGauge`: there is a continuous function `M`, homogeneous on the rays from `v`, that
  has the value `1` at the last point of `P` on each ray. The minimal face of this last point does
  not contain `v`.
* For `p ∈ P`, `p ≠ v`, the ray from `v` through `p` meets `Q` in one point `π p`.

If `h'` are the coordinates on `Q`, then `h p = (1 - M p, M p • h' (π p))`.
-/

@[expose] public section

open Set Topology

namespace TopComb.PolytopeTverberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {v : E} {l : StrongDual ℝ E} {c : ℝ}

/-! ### The gauge at a vertex -/

/-- **The gauge of a polytope at one of its points `v`**: a continuous function that is homogeneous
on the rays from `v` and has the value `1` at the last point of `P` on each ray. -/
theorem exists_vertexGauge (hP : Convex.IsPolytope P) (hv : v ∈ P) :
    ∃ M : E → ℝ, Continuous M ∧ (∀ x, ∀ t : ℝ, 0 ≤ t → M (v + t • (x - v)) = t * M x) ∧
      ∀ x ∈ P, x ≠ v → 0 < M x ∧ M x ≤ 1 ∧ v + (M x)⁻¹ • (x - v) ∈ P ∧
        v ∉ Convex.minimalFace P (v + (M x)⁻¹ • (x - v)) := by
  classical
  obtain ⟨hb, r, a, b, hab⟩ :=
    TopComb.Polytope.isPolytope_iff_isBounded_and_exists_halfspaces.1 hP
  have hle : ∀ x, x ∈ P ↔ ∀ i, a i x ≤ b i := fun x => by rw [hab]; rfl
  by_cases h0 : ∀ x ∈ P, x = v
  · exact ⟨fun _ => 0, continuous_const, by simp, fun x hx hne => (hne (h0 x hx)).elim⟩
  push Not at h0
  obtain ⟨q₀, hq₀, hq₀v⟩ := h0
  set N : Finset (Fin r) := Finset.univ.filter fun i => a i v < b i with hN
  have hpos : ∀ q ∈ P, q ≠ v → ∃ i ∈ N, 0 < (a i q - a i v) / (b i - a i v) := by
    intro q hq hqv
    by_contra! hcon
    have hray : ∀ t : ℝ, 0 ≤ t → v + t • (q - v) ∈ P := by
      intro t ht
      rw [hle]
      intro i
      have hvi := (hle v).1 hv i
      have hqi := (hle q).1 hq i
      have h1 : a i q - a i v ≤ 0 := by
        rcases hvi.lt_or_eq with h | h
        · have h2 := hcon i (by simp [hN, h])
          by_contra! h3
          exact absurd h2 (not_le.2 (div_pos h3 (by linarith)))
        · linarith
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
      nlinarith
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    have hn : 0 < ‖q - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hqv)
    have h1 := hR _ (hray ((|R| + ‖v‖ + 1) / ‖q - v‖) (by positivity))
    have h2 : ‖((|R| + ‖v‖ + 1) / ‖q - v‖) • (q - v)‖ = |R| + ‖v‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    have h3 := norm_sub_le (v + ((|R| + ‖v‖ + 1) / ‖q - v‖) • (q - v)) v
    rw [add_sub_cancel_left, h2] at h3
    linarith [le_abs_self R]
  have hNne : N.Nonempty := (hpos q₀ hq₀ hq₀v).imp fun i hi => hi.1
  set M : E → ℝ := fun q => N.sup' hNne fun i => (a i q - a i v) / (b i - a i v) with hM
  refine ⟨M, ?_, fun x t ht => ?_, fun q hq hqv => ?_⟩
  · refine Continuous.finset_sup'_apply hNne fun i _ => ?_
    exact (((a i).continuous.sub continuous_const).div_const _)
  · have h1 : ∀ i, (a i (v + t • (x - v)) - a i v) / (b i - a i v) =
        t * ((a i x - a i v) / (b i - a i v)) := fun i => by
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
      ring
    simp only [hM, h1]
    exact (Finset.mul₀_sup' ht _ _ hNne).symm
  have hMq : 0 < M q := by
    obtain ⟨i, hi, h⟩ := hpos q hq hqv
    exact h.trans_le (Finset.le_sup' (fun i => (a i q - a i v) / (b i - a i v)) hi)
  have hM1 : M q ≤ 1 := Finset.sup'_le _ _ fun i hi => by
    have hi' : a i v < b i := by simpa [hN] using hi
    rw [div_le_one (by linarith)]
    linarith [(hle q).1 hq i]
  have heP : v + (M q)⁻¹ • (q - v) ∈ P := by
    rw [hle]
    intro i
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
    rcases ((hle v).1 hv i).lt_or_eq with h | h
    · have h1 : (a i q - a i v) / (b i - a i v) ≤ M q :=
        Finset.le_sup' (fun i => (a i q - a i v) / (b i - a i v)) (by simp [hN, h])
      rw [div_le_iff₀ (by linarith)] at h1
      have h2 : (M q)⁻¹ * (a i q - a i v) ≤ b i - a i v := by
        rw [inv_mul_le_iff₀ hMq]
        exact h1
      linarith
    · have h1 := (hle q).1 hq i
      have h2 : (M q)⁻¹ * (a i q - a i v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
  refine ⟨hMq, hM1, heP, ?_⟩
  obtain ⟨i, hi, hiM⟩ := Finset.exists_mem_eq_sup' hNne
    fun i => (a i q - a i v) / (b i - a i v)
  have hi' : a i v < b i := by simpa [hN] using hi
  have hiM' : M q = (a i q - a i v) / (b i - a i v) := hiM
  have hface : Convex.IsFace P {x ∈ P | ∀ y ∈ P, a i y ≤ a i x} := fun _ => ⟨a i, rfl⟩
  have hval : a i (v + (M q)⁻¹ • (q - v)) = b i := by
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
    have h1 : a i q - a i v = M q * (b i - a i v) := by
      rw [hiM', div_mul_cancel₀ _ (by linarith)]
    rw [h1, inv_mul_cancel_left₀ hMq.ne']
    ring
  intro hvm
  have h1 := Convex.minimalFace_subset hface
    ⟨heP, fun y hy => by rw [hval]; exact (hle y).1 hy i⟩ hvm
  have h2 := h1.2 _ heP
  rw [hval] at h2
  exact absurd hi' (not_lt.2 h2)

/-! ### Rays from a vertex -/

omit [FiniteDimensional ℝ E] in
/-- A face that contains `v` and a point `x ≠ v` contains all points of `P` on the ray from `v`
through `x`. -/
theorem mem_of_mem_ray {F : Set E} (hP : Convex.IsPolytope P) (hF : Convex.IsFace P F)
    (hv : v ∈ F) {x : E} (hx : x ∈ F) {t : ℝ} (ht : 0 ≤ t) (hy : v + t • (x - v) ∈ P) :
    v + t • (x - v) ∈ F := by
  rcases le_or_gt t 1 with h | h
  · refine (hF.convex hP.convex).segment_subset hv hx ?_
    rw [segment_eq_image']
    exact ⟨t, ⟨ht, h⟩, rfl⟩
  · refine hF.mem_right_of_Ioc_combo (hF.subset hv) hy (t := t⁻¹)
      ⟨by positivity, inv_le_one_of_one_le₀ h.le⟩ ?_
    have h1 : (1 - t⁻¹) • v + t⁻¹ • (v + t • (x - v)) = x := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ (by positivity)]
      module
    rwa [h1]

omit [FiniteDimensional ℝ E] in
/-- A point whose minimal face does not contain the separated vertex `v` lies on the other side of
the hyperplane. -/
theorem Separates.lt_of_notMem_minimalFace (hs : Separates P v l c) (hP : Convex.IsPolytope P)
    {q : E} (hq : q ∈ P) (hv : v ∉ Convex.minimalFace P q) : l q < c := by
  have hF := Convex.isFace_minimalFace hP hq
  have h1 : Convex.minimalFace P q ⊆ {x | l x < c} := by
    rw [hF.eq_convexHull_extremePoints hP]
    refine convexHull_min (fun u hu => hs.gt u hu.1 fun h => hv (h ▸ hu.2)) ?_
    exact convex_halfSpace_lt l.toLinearMap.isLinear c
  exact h1 (Convex.mem_minimalFace P q)

/-- The section has dimension less than `dim P`. -/
theorem Separates.affineDim_section_lt (hs : Separates P v l c)
    (hne : {x ∈ P | l x = c}.Nonempty) :
    Convex.affineDim {x ∈ P | l x = c} < Convex.affineDim P := by
  obtain ⟨q, hq⟩ := hne
  have hsub : vectorSpan ℝ {x ∈ P | l x = c} ≤ LinearMap.ker l.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [hx.2, hy.2]
  refine Submodule.finrank_lt_finrank_of_lt
    ((vectorSpan_mono ℝ (sep_subset _ _)).lt_of_ne fun h => ?_)
  have h1 : v -ᵥ q ∈ vectorSpan ℝ {x ∈ P | l x = c} :=
    h ▸ vsub_mem_vectorSpan ℝ hs.mem hq.1
  have h2 := hsub h1
  simp only [vsub_eq_sub, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hq.2] at h2
  linarith [hs.lt]

/-! ### The coordinates -/

/-- **Coordinates of the simplex `Δ_m` on a polytope `P`**: a continuous bijection `h` from `P` to
`Δ_m`. The supports of the images do not increase from a point to the points of its minimal face, a
point with `k + 1` positive coordinates lies in a face of dimension at most `k`, and a point with
positive coordinates lies in no proper face. -/
structure IsSimplexCoordinates (P : Set E) (m : ℕ) (h : E → Fin (m + 1) → ℝ) : Prop where
  continuousOn : ContinuousOn h P
  bijOn : BijOn h P (Simplex m)
  supp_subset : ∀ p ∈ P, ∀ r ∈ Convex.minimalFace P p, supp (h r) ⊆ supp (h p)
  affineDim_lt : ∀ p ∈ P, Convex.affineDim (Convex.minimalFace P p) < (supp (h p)).card
  minimalFace_eq : ∀ p ∈ P, supp (h p) = Finset.univ → Convex.minimalFace P p = P

namespace IsSimplexCoordinates

variable {m : ℕ} {h : E → Fin (m + 1) → ℝ}

omit [FiniteDimensional ℝ E] in
/-- Coordinates of the simplex have a continuous inverse. -/
theorem exists_inverse (hh : IsSimplexCoordinates P m h) (hP : IsCompact P) :
    ∃ g : (Fin (m + 1) → ℝ) → E, ContinuousOn g (Simplex m) ∧ BijOn g (Simplex m) P ∧
      (∀ x ∈ Simplex m, h (g x) = x) ∧ ∀ p ∈ P, g (h p) = p := by
  classical
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  have hhom : IsHomeomorph (MapsTo.restrict h _ _ hh.bijOn.mapsTo) :=
    isHomeomorph_iff_continuous_bijective.2
      ⟨hh.continuousOn.mapsToRestrict hh.bijOn.mapsTo, hh.bijOn.bijective⟩
  let φ := hhom.homeomorph
  have h1 (x : Simplex m) : h (φ.symm x) = x := congrArg Subtype.val (φ.apply_symm_apply x)
  let g : (Fin (m + 1) → ℝ) → E := fun x => if hx : x ∈ Simplex m then φ.symm ⟨x, hx⟩ else 0
  have hg (x : Simplex m) : g x = φ.symm x := by simp [g]
  have hl : ∀ x ∈ Simplex m, h (g x) = x := fun x hx => by rw [hg ⟨x, hx⟩, h1]
  have hgP : MapsTo g (Simplex m) P := fun x hx => by
    rw [hg ⟨x, hx⟩]
    exact Subtype.property _
  have hr : ∀ p ∈ P, g (h p) = p := fun p hp =>
    hh.bijOn.injOn (hgP (hh.bijOn.mapsTo hp)) hp (hl _ (hh.bijOn.mapsTo hp))
  refine ⟨g, ?_, ⟨hgP, fun x hx y hy hxy => ?_, fun p hp => ⟨h p, hh.bijOn.mapsTo hp, hr p hp⟩⟩,
    hl, hr⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp φ.symm.continuous).congr fun x => (hg x).symm
  · rw [← hl x hx, hxy, hl y hy]

end IsSimplexCoordinates

/-- The inductive step: coordinates on the section by a hyperplane near a vertex give coordinates
on the polytope. -/
private theorem exists_isSimplexCoordinates_succ (hP : Convex.IsPolytope P)
    (hvP : v ∈ P.extremePoints ℝ) (hs : Separates P v l c) {m : ℕ} {h' : E → Fin (m + 1) → ℝ}
    (hh : IsSimplexCoordinates {x ∈ P | l x = c} m h') :
    ∃ h, IsSimplexCoordinates P (m + 1) h := by
  obtain ⟨M, hMc, hMt, hM⟩ := exists_vertexGauge hP hs.mem
  have hcv : 0 < l v - c := by linarith [hs.lt]
  have hMv : M v = 0 := by simpa using hMt v 0 le_rfl
  have hQP := isPolytope_section hP l c
  -- all other points of `P` have smaller values of `l`
  have hlt : ∀ p ∈ P, p ≠ v → l p < l v ∧ M p * (l v - c) < l v - l p := by
    intro p hp hpv
    obtain ⟨h0, h1, h2, h3⟩ := hM p hp hpv
    have h4 := hs.lt_of_notMem_minimalFace hP h2 h3
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at h4
    have h5 : M p * (l v - c) < l v - l p := by
      have h6 : (M p)⁻¹ * (l p - l v) < c - l v := by linarith
      rw [inv_mul_lt_iff₀ h0] at h6
      linarith
    exact ⟨by nlinarith, h5⟩
  -- the projection to the section
  let t : E → ℝ := fun p => (l v - c) / (l v - l p)
  let π : E → E := fun p => v + t p • (p - v)
  have ht0 : ∀ p ∈ P, p ≠ v → 0 < t p := fun p hp hpv => div_pos hcv (by linarith [hlt p hp hpv])
  have hπl : ∀ p ∈ P, p ≠ v → l (π p) = c := by
    intro p hp hpv
    have h1 : l v - l p ≠ 0 := by linarith [hlt p hp hpv]
    simp only [π, t, map_add, map_smul, map_sub, smul_eq_mul]
    field_simp
    ring
  have hπv : ∀ p ∈ P, p ≠ v → π p ≠ v := fun p hp hpv h => by
    have h1 := hπl p hp hpv
    rw [h] at h1
    linarith
  have hπP : ∀ p ∈ P, p ≠ v → π p ∈ {x ∈ P | l x = c} := by
    intro p hp hpv
    obtain ⟨h0, h1, h2, h3⟩ := hM p hp hpv
    refine ⟨?_, hπl p hp hpv⟩
    have h4 : π p = v + (t p * M p) • (v + (M p)⁻¹ • (p - v) - v) := by
      rw [add_sub_cancel_left, smul_smul, mul_assoc, mul_inv_cancel₀ h0.ne', mul_one]
    rw [h4]
    refine hP.convex.segment_subset hs.mem h2 ?_
    rw [segment_eq_image']
    refine ⟨_, ⟨(mul_pos (ht0 p hp hpv) h0).le, ?_⟩, rfl⟩
    have h5 := hlt p hp hpv
    rw [show t p * M p = (M p * (l v - c)) / (l v - l p) by simp only [t]; ring,
      div_le_one (by linarith)]
    exact h5.2.le
  have hback : ∀ p ∈ P, p ≠ v → p = v + (t p)⁻¹ • (π p - v) := fun p hp hpv => by
    simp only [π]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ht0 p hp hpv).ne']
    module
  -- the projection of a point is determined by the ray
  have hπray : ∀ q ∈ {x ∈ P | l x = c}, ∀ s : ℝ, 0 < s → π (v + s • (q - v)) = q := by
    rintro q ⟨-, hq⟩ s hs0
    have h1 : t (v + s • (q - v)) = s⁻¹ := by
      simp only [t, map_add, map_smul, map_sub, smul_eq_mul, hq]
      rw [show l v - (l v + s * (c - l v)) = (l v - c) * s by ring, div_mul_cancel_left₀ hcv.ne']
    simp only [π, h1, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0.ne']
    module
  -- faces through `v`
  have hvF : ∀ p ∈ P, p ≠ v → v ∈ Convex.minimalFace P (π p) := fun p hp hpv =>
    hs.mem_of_isFace hP (Convex.isFace_minimalFace hP (hπP p hp hpv).1)
      (Convex.mem_minimalFace P _) (hπP p hp hpv).2
  have hsub : ∀ p ∈ P, p ≠ v → Convex.minimalFace P p ⊆ Convex.minimalFace P (π p) := by
    intro p hp hpv
    have hF := Convex.isFace_minimalFace hP (hπP p hp hpv).1
    refine Convex.minimalFace_subset hF ?_
    have h1 := mem_of_mem_ray hP hF (hvF p hp hpv) (Convex.mem_minimalFace P (π p))
      (t := (t p)⁻¹) (inv_nonneg.2 (ht0 p hp hpv).le) (by rwa [← hback p hp hpv])
    rwa [← hback p hp hpv] at h1
  have hπF : ∀ p ∈ P, p ≠ v → ∀ r ∈ Convex.minimalFace P p, r ≠ v →
      π r ∈ Convex.minimalFace {x ∈ P | l x = c} (π p) := by
    intro p hp hpv r hr hrv
    have hrP := Convex.minimalFace_subset_self hp hr
    refine mem_minimalFace_section hP (hπP p hp hpv) ?_ (hπl r hrP hrv)
    exact mem_of_mem_ray hP (Convex.isFace_minimalFace hP (hπP p hp hpv).1) (hvF p hp hpv)
      (hsub p hp hpv hr) (ht0 r hrP hrv).le (hπP r hrP hrv).1
  -- the points with gauge `1`
  have hM1 : ∀ p ∈ P, p ≠ v → (M p = 1 ↔ v ∉ Convex.minimalFace P p) := by
    intro p hp hpv
    obtain ⟨h0, h1, h2, h3⟩ := hM p hp hpv
    constructor
    · intro h
      rwa [h, inv_one, one_smul, add_sub_cancel] at h3
    · intro h
      by_contra hne
      refine h ((Convex.isFace_minimalFace hP hp).mem_left_of_open_combo hs.mem h2
        (t := M p) ⟨h0, h1.lt_of_ne hne⟩ ?_)
      have h4 : (1 - M p) • v + M p • (v + (M p)⁻¹ • (p - v)) = p := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ h0.ne']
        module
      rw [h4]
      exact Convex.mem_minimalFace P p
  -- the coordinates
  let h : E → Fin (m + 1 + 1) → ℝ := fun p => Fin.cons (1 - M p) fun i => M p * h' (π p) i
  have hz : ∀ p, h p 0 = 1 - M p := fun p => rfl
  have hsucc : ∀ p i, h p (Fin.succ i) = M p * h' (π p) i := fun p i => rfl
  have hs0 : ∀ p, (0 : Fin (m + 1 + 1)) ∈ supp (h p) ↔ M p ≠ 1 := fun p => by
    simp [supp, hz, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  have hsi : ∀ p ∈ P, p ≠ v → ∀ i : Fin (m + 1), i.succ ∈ supp (h p) ↔ i ∈ supp (h' (π p)) :=
    fun p hp hpv i => by simp [supp, hsucc, (hM p hp hpv).1.ne']
  have hsv : ∀ i : Fin (m + 1), i.succ ∉ supp (h v) := fun i => by simp [supp, hsucc, hMv]
  have hcard : ∀ p ∈ P, p ≠ v → (supp (h p)).card =
      (supp (h' (π p))).card + if M p = 1 then 0 else 1 := by
    intro p hp hpv
    have h1 : supp (h p) = (supp (h' (π p))).map (Fin.succEmb _) ∪
        (if M p = 1 then ∅ else {0}) := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [hs0]
        split_ifs with h2 <;> simp [h2]
      · rw [hsi p hp hpv]
        split_ifs with h2 <;> simp
    rw [h1, Finset.card_union_of_disjoint, Finset.card_map]
    · split_ifs <;> simp
    · split_ifs <;> simp [Finset.disjoint_left]
  refine ⟨h, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- continuity
    refine continuousOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (continuous_const.sub hMc).continuousOn
    intro p hp
    by_cases hpv : p = v
    · subst hpv
      have h1 : h p (Fin.succ i) = 0 := by rw [hsucc, hMv, zero_mul]
      rw [ContinuousWithinAt, h1]
      refine squeeze_zero' (g := M) ?_ ?_ (by
        have h2 := (hMc.tendsto p).mono_left (nhdsWithin_le_nhds (s := P))
        rwa [hMv] at h2)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        rw [hsucc]
        by_cases hrv : r = p
        · rw [hrv, hMv, zero_mul]
        · exact mul_nonneg (hM r hr hrv).1.le ((hh.bijOn.mapsTo (hπP r hr hrv)).1 i)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        rw [hsucc]
        by_cases hrv : r = p
        · rw [hrv, hMv, zero_mul]
        · have h3 := hh.bijOn.mapsTo (hπP r hr hrv)
          refine mul_le_of_le_one_right (hM r hr hrv).1.le ?_
          rw [← h3.2]
          exact Finset.single_le_sum (fun j _ => h3.1 j) (Finset.mem_univ i)
    · have hπc : ContinuousOn π (P \ {v}) := by
        have h1 : ContinuousOn t (P \ {v}) := continuousOn_const.div (by fun_prop)
          fun r hr => by linarith [hlt r hr.1 hr.2]
        exact continuousOn_const.add (h1.smul (by fun_prop))
      have h1 : ContinuousOn (fun p => h p (Fin.succ i)) (P \ {v}) := by
        have h2 : ContinuousOn (h' ∘ π) (P \ {v}) :=
          hh.continuousOn.comp hπc fun r hr => hπP r hr.1 hr.2
        exact hMc.continuousOn.mul (continuousOn_pi.1 h2 i)
      exact (h1 p ⟨hp, hpv⟩).mono_of_mem_nhdsWithin
        (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (isOpen_compl_singleton.mem_nhds hpv)))
  · -- values in the simplex
    intro p hp
    by_cases hpv : p = v
    · subst hpv
      refine ⟨Fin.forall_fin_succ.2 ⟨?_, fun i => ?_⟩, ?_⟩
      · simp [hz, hMv]
      · simp [hsucc, hMv]
      · simp [Fin.sum_univ_succ, hz, hsucc, hMv]
    · obtain ⟨h0, h1, -⟩ := hM p hp hpv
      have h2 := hh.bijOn.mapsTo (hπP p hp hpv)
      refine ⟨Fin.forall_fin_succ.2 ⟨?_, fun i => ?_⟩, ?_⟩
      · rw [hz]
        linarith
      · exact mul_nonneg h0.le (h2.1 i)
      · rw [Fin.sum_univ_succ, hz]
        simp only [hsucc]
        rw [← Finset.mul_sum, h2.2]
        ring
  · -- injectivity
    intro p hp r hr hpr
    have h1 : M p = M r := by
      have := congrFun hpr 0
      rw [hz, hz] at this
      linarith
    by_cases hpv : p = v
    · by_contra hne
      have hrv : r ≠ v := fun h => hne (hpv.trans h.symm)
      have h2 := (hM r hr hrv).1
      rw [← h1, hpv, hMv] at h2
      exact h2.false
    have hrv : r ≠ v := by
      rintro rfl
      have h2 := (hM p hp hpv).1
      rw [h1, hMv] at h2
      exact h2.false
    have h2 : π p = π r := by
      refine hh.bijOn.injOn (hπP p hp hpv) (hπP r hr hrv) (funext fun i => ?_)
      have := congrFun hpr i.succ
      rw [hsucc, hsucc, h1] at this
      exact mul_left_cancel₀ (hM r hr hrv).1.ne' this
    have h3 : t p * M p = t r * M r := by
      rw [← hMt p _ (ht0 p hp hpv).le, ← hMt r _ (ht0 r hr hrv).le]
      exact congrArg M h2
    rw [h1] at h3
    rw [hback p hp hpv, hback r hr hrv, h2, mul_right_cancel₀ (hM r hr hrv).1.ne' h3]
  · -- surjectivity
    intro x hx
    have hsum := hx.2
    rw [Fin.sum_univ_succ] at hsum
    set s := ∑ i : Fin (m + 1), x i.succ with hsdef
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => hx.1 _
    rcases hs0.eq_or_lt with h0 | h0
    · refine ⟨v, hs.mem, funext fun j => Fin.cases ?_ (fun i => ?_) j⟩
      · rw [hz, hMv]
        linarith
      · rw [hsucc, hMv, zero_mul]
        exact ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx.1 _).1 (hsdef.symm.trans h0.symm) i
          (Finset.mem_univ i)).symm
    obtain ⟨q, hq, hqx⟩ := hh.bijOn.surjOn (show (fun i : Fin (m + 1) => s⁻¹ * x i.succ) ∈
      Simplex m from ⟨fun i => mul_nonneg (inv_nonneg.2 h0.le) (hx.1 _), by
        rw [← Finset.mul_sum, ← hsdef, inv_mul_cancel₀ h0.ne']⟩)
    have hqv : q ≠ v := fun h => by
      have := hq.2
      rw [h] at this
      linarith
    obtain ⟨hq0, hq1, hq2, -⟩ := hM q hq.1 hqv
    have hsM : 0 < s * (M q)⁻¹ := by positivity
    refine ⟨v + (s * (M q)⁻¹) • (q - v), ?_, ?_⟩
    · have h1 : v + (s * (M q)⁻¹) • (q - v) = v + s • (v + (M q)⁻¹ • (q - v) - v) := by
        rw [add_sub_cancel_left, smul_smul]
      rw [h1]
      refine hP.convex.segment_subset hs.mem hq2 ?_
      rw [segment_eq_image']
      exact ⟨s, ⟨hs0, by linarith [hx.1 0]⟩, rfl⟩
    · have h1 : M (v + (s * (M q)⁻¹) • (q - v)) = s := by
        rw [hMt q _ hsM.le, mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]
      refine funext fun j => Fin.cases ?_ (fun i => ?_) j
      · rw [hz, h1]
        linarith
      · rw [hsucc, h1, hπray q hq _ hsM, hqx]
        exact mul_inv_cancel_left₀ h0.ne' _
  · -- supports
    intro p hp r hr
    have hrP := Convex.minimalFace_subset_self hp hr
    by_cases hpv : p = v
    · subst hpv
      rw [(Convex.minimalFace_eq_singleton_iff hP hs.mem).2 hvP] at hr
      rw [mem_singleton_iff.1 hr]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hs0, hs0, not_imp_not]
      intro h1
      have h2 := (hM1 p hp hpv).1 h1
      have h3 : r ≠ v := fun h => h2 (h ▸ hr)
      exact (hM1 r hrP h3).2 fun h => h2 (Convex.minimalFace_subset
        (Convex.isFace_minimalFace hP hp) hr h)
    · intro hi
      by_cases hrv : r = v
      · exact (hsv i (hrv ▸ hi)).elim
      rw [hsi r hrP hrv] at hi
      rw [hsi p hp hpv]
      exact hh.supp_subset _ (hπP p hp hpv) _ (hπF p hp hpv r hr hrv) hi
  · -- dimensions
    intro p hp
    by_cases hpv : p = v
    · subst hpv
      rw [(Convex.minimalFace_eq_singleton_iff hP hs.mem).2 hvP, Convex.affineDim_singleton]
      exact Finset.card_pos.2 ⟨0, (hs0 p).2 (by rw [hMv]; exact zero_ne_one)⟩
    have hq := hπP p hp hpv
    have hF := Convex.isFace_minimalFace hP hq.1
    have hsF : Separates (Convex.minimalFace P (π p)) v l c :=
      ⟨hvF p hp hpv, hs.lt, fun u hu hne => by
        rw [hF.extremePoints_eq] at hu
        exact hs.gt u hu.1 hne⟩
    have h1 : Convex.affineDim (Convex.minimalFace P (π p)) ≤ (supp (h' (π p))).card := by
      refine (hsF.affineDim_le (hP.of_isFace hF)).trans ?_
      refine Nat.succ_le_of_lt (lt_of_le_of_lt (Convex.affineDim_mono ?_)
        (hh.affineDim_lt _ hq))
      exact fun x hx => mem_minimalFace_section hP hq hx.1 hx.2
    rw [hcard p hp hpv]
    split_ifs with h2
    · refine lt_of_lt_of_le ?_ h1
      have hG := (Convex.isFace_minimalFace hP hp).mono hF.subset (hsub p hp hpv)
      refine Convex.affineDim_lt_of_isFace_ne (hF.convex hP.convex) hG
        (Convex.minimalFace_nonempty P p) fun h3 => (hM1 p hp hpv).1 h2 ?_
      rw [h3]
      exact hvF p hp hpv
    · exact Nat.lt_succ_of_le ((Convex.affineDim_mono (hsub p hp hpv)).trans h1)
  · -- points with full support
    intro p hp hfull
    have hpv : p ≠ v := fun hpv => hsv 0 (by rw [← hpv, hfull]; exact Finset.mem_univ _)
    have hF := Convex.isFace_minimalFace hP hp
    have h1 : v ∈ Convex.minimalFace P p := by
      by_contra h2
      exact (hs0 p).1 (by rw [hfull]; exact Finset.mem_univ _) ((hM1 p hp hpv).2 h2)
    have h2 : π p ∈ Convex.minimalFace P p := mem_of_mem_ray hP hF h1 (Convex.mem_minimalFace P p)
      (ht0 p hp hpv).le (hπP p hp hpv).1
    have h3 := hh.minimalFace_eq (π p) (hπP p hp hpv) (Finset.eq_univ_iff_forall.2 fun i =>
      (hsi p hp hpv i).1 (by rw [hfull]; exact Finset.mem_univ _))
    have h4 : {x ∈ P | l x = c} ⊆ Convex.minimalFace P p := by
      rw [← h3]
      exact (Convex.minimalFace_subset (hF.inter_of_subset (sep_subset _ _))
        ⟨h2, hπP p hp hpv⟩).trans inter_subset_left
    refine (Convex.minimalFace_subset_self hp).antisymm fun r hr => ?_
    by_cases hrv : r = v
    · rwa [hrv]
    rw [hback r hr hrv]
    exact mem_of_mem_ray hP hF h1 (h4 (hπP r hr hrv)) (inv_nonneg.2 (ht0 r hr hrv).le)
      (by rwa [← hback r hr hrv])

/-- **A polytope of dimension `m` has coordinates of the simplex `Δ_m`**: there is a continuous
bijection onto `Δ_m` under which the preimage of every face is a union of faces of `P`. This is
Theorem 1 of B. Grünbaum, *On the facial structure of convex polytopes*, Bull. Amer. Math. Soc. 71
(1965), 559–560, in coordinates. -/
theorem exists_isSimplexCoordinates (hP : Convex.IsPolytope P) (hne : P.Nonempty) {m : ℕ}
    (hm : Convex.affineDim P = m) : ∃ h, IsSimplexCoordinates P m h := by
  induction m generalizing P with
  | zero =>
    obtain ⟨p, hp⟩ := hne
    have hsub := Convex.affineDim_eq_zero_iff_subsingleton.1 hm
    have h1 : ∀ x : Fin 1 → ℝ, x ∈ Simplex 0 ↔ x = fun _ => 1 := fun x => by
      refine ⟨fun hx => funext fun i => ?_, fun hx => ?_⟩
      · rw [Subsingleton.elim i 0]
        simpa using hx.2
      · subst hx
        exact ⟨fun _ => zero_le_one, by simp⟩
    refine ⟨fun _ _ => 1, continuousOn_const, ⟨fun _ _ => (h1 _).2 rfl,
      fun x hx y hy _ => hsub hx hy, fun x hx => ⟨p, hp, ((h1 x).1 hx).symm⟩⟩,
      fun _ _ _ _ => subset_rfl, fun x hx => ?_, fun x hx _ =>
        (Convex.minimalFace_subset_self hx).antisymm fun y hy =>
          hsub hx hy ▸ Convex.mem_minimalFace P x⟩
    rw [Convex.affineDim_eq_zero_iff_subsingleton.2
      (hsub.anti (Convex.minimalFace_subset_self hx))]
    simp [supp]
  | succ m ih =>
    obtain ⟨v, hv⟩ : (P.extremePoints ℝ).Nonempty := hP.isCompact.extremePoints_nonempty hne
    obtain ⟨l, c, hs⟩ := exists_separates hP hv
    have hQne : {x ∈ P | l x = c}.Nonempty := by
      obtain ⟨u, hu, huv⟩ : ∃ u ∈ P.extremePoints ℝ, u ≠ v := by
        by_contra! hcon
        have h1 : P ⊆ {v} := by
          rw [hP.convexHull_extremePoints]
          exact convexHull_min hcon (convex_singleton v)
        have h2 := Convex.affineDim_eq_zero_iff_subsingleton.2 (subsingleton_singleton.anti h1)
        omega
      obtain ⟨z, hz, hzc, -⟩ := hs.exists_mem_segment (hs.gt u hu huv).le
      exact ⟨z, hP.convex.segment_subset hs.mem hu.1 hz, hzc⟩
    have hdim := hs.affineDim_le hP
    have hdim' := hs.affineDim_section_lt hQne
    obtain ⟨h', hh⟩ := ih (isPolytope_section hP l c) hQne (by omega)
    exact exists_isSimplexCoordinates_succ hP hv hs hh

end TopComb.PolytopeTverberg
