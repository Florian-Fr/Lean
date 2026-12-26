module

public import TopComb.CellShelling.OrientedMatroids
public import TopComb.Polytopes.FaceLattice

import TauCeti.Analysis.Convex.Polyhedron.Face

/-!
# Boundary complexes of polytopes are shellable

Let `P` be a polytope of any dimension, in a normed space of finite dimension. The faces of `P`,
with the empty face, are the face poset of a regular cell complex. By a theorem of Bruggesser and
Mani its boundary has a shelling. Here this is deduced from the tope shellings of oriented matroids:
let `g i x ≤ 0` be finitely many inequalities that describe `P`. The signs of the values of the
functions `g i` at points form an oriented matroid (`TopComb.CellShelling.coneMatroid`), and the
face lattice of `P` is isomorphic to the poset of the faces of the covector of a point in the
relative interior of `P`.

## Main results

* `TopComb.CellShelling.isShellable_boundary_polytope`: **the boundary complex of a polytope is
  shellable**, in the sense of cell complexes.
* `TopComb.CellShelling.exists_isShelling_visible`: **line shellings.** For a point `q` of the
  affine span of `P` there is a shelling that begins with the facets visible from `q`.
* `TopComb.CellShelling.isCLShellable_dual_polytopeFaceLattice`,
  `TopComb.CellShelling.isCLShellable_polytopeFaceLattice`: **the face lattice of a polytope and its
  dual are CL-shellable**.

## References

* H. Bruggesser, P. Mani, *Shellable decompositions of cells and spheres*, Math. Scand. 29 (1971),
  197–205.
* A. Björner, M. L. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277
  (1983), 323–341.
-/

@[expose] public section

open Set Convex TopComb.SignVector TopComb.OrientedMatroid TopComb.LexShelling TopComb.Polytopes

namespace TopComb.CellShelling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The functionals `(y, t) ↦ t` and `(y, t) ↦ -t * g i (y / t)` on `E × ℝ`. They are not negative
on the cone over `P × {1}` if `P` is described by the inequalities `g i x ≤ 0`. -/
def coneVector (g : ι → E →ᴬ[ℝ] ℝ) : Option ι → Module.Dual ℝ (E × ℝ)
  | none => LinearMap.snd ℝ E ℝ
  | some i => -((g i).toAffineMap.linear ∘ₗ LinearMap.fst ℝ E ℝ + g i 0 • LinearMap.snd ℝ E ℝ)

variable (g : ι → E →ᴬ[ℝ] ℝ)

@[simp]
theorem coneVector_none (w : E × ℝ) : coneVector g none w = w.2 := rfl

theorem coneVector_some (i : ι) (w : E × ℝ) :
    coneVector g (some i) w = -((g i).toAffineMap.linear w.1 + g i 0 * w.2) := rfl

theorem apply_eq_linear_add (i : ι) (x : E) : g i x = (g i).toAffineMap.linear x + g i 0 := by
  have := (g i).toAffineMap.map_vadd 0 x
  simpa using this

theorem coneVector_some_one (i : ι) (x : E) : coneVector g (some i) (x, 1) = -g i x := by
  rw [coneVector_some, apply_eq_linear_add g i x, mul_one]

theorem coneVector_eq_mul {w : E × ℝ} (hw : w.2 ≠ 0) (e : Option ι) :
    coneVector g e w = w.2 * coneVector g e (w.2⁻¹ • w.1, 1) := by
  have : w = w.2 • ((w.2⁻¹ • w.1, 1) : E × ℝ) := by
    ext
    · simp [smul_smul, mul_inv_cancel₀ hw]
    · simp
  conv_lhs => rw [this, map_smul]
  rfl

variable [Finite ι]

/-- The oriented matroid of the hyperplanes `g i x = 0` and the hyperplane at infinity. -/
noncomputable def coneMatroid : OrientedMatroid (Option ι) := ofVectors ℝ (coneVector g)

/-- The signs of the functionals at a point `w` of `E × ℝ`. -/
noncomputable def signsAt (w : E × ℝ) : Option ι → SignType := fun e =>
  SignType.sign (coneVector g e w)

theorem signsAt_mem (w : E × ℝ) : signsAt g w ∈ (coneMatroid g).covectors :=
  ⟨Module.Dual.eval ℝ (E × ℝ) w, fun _ => rfl⟩

variable {g}

omit [Finite ι] in
theorem signsAt_eq_zero_iff {w : E × ℝ} {e : Option ι} :
    signsAt g w e = 0 ↔ coneVector g e w = 0 := sign_eq_zero_iff

variable [FiniteDimensional ℝ E]

theorem exists_signsAt_eq {X : Option ι → SignType} (hX : X ∈ (coneMatroid g).covectors) :
    ∃ w : E × ℝ, signsAt g w = X := by
  obtain ⟨f, hf⟩ := hX
  refine ⟨(Module.evalEquiv ℝ (E × ℝ)).symm f, funext fun e => ?_⟩
  rw [← hf, signsAt, Module.apply_evalEquiv_symm_apply]

omit [Finite ι] [FiniteDimensional ℝ E] in
/-- A bounded set that is described by the inequalities `g i x ≤ 0` has no direction of
recession. -/
theorem eq_zero_of_forall_linear_nonpos {P : Set E} (hP : P = {x | ∀ i, g i x ≤ 0})
    (hb : Bornology.IsBounded P) (hne : P.Nonempty) {y : E}
    (hy : ∀ i, (g i).toAffineMap.linear y ≤ 0) : y = 0 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  by_contra h0
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr h0
  have hmem : ∀ s : ℝ, 0 ≤ s → p + s • y ∈ P := fun s hs => by
    rw [hP] at hp ⊢
    intro i
    have h1 := hp i
    rw [apply_eq_linear_add] at h1 ⊢
    rw [map_add, map_smul, smul_eq_mul]
    have := mul_nonpos_of_nonneg_of_nonpos hs (hy i)
    linarith
  have hR0 : ‖p‖ ≤ R := hR p hp
  have hp0 := norm_nonneg p
  have h1 := hR _ (hmem ((2 * R + 1) / ‖y‖) (div_nonneg (by linarith) hny.le))
  have h2 : ‖((2 * R + 1) / ‖y‖) • y‖ = 2 * R + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hny.le), div_mul_cancel₀ _ hny.ne']
  have h3 := norm_sub_le (p + ((2 * R + 1) / ‖y‖) • y) p
  rw [add_sub_cancel_left, h2] at h3
  linarith

omit [FiniteDimensional ℝ E] in
/-- A nonempty convex set on which `g i ≤ 0` contains a point at which only those `g i` vanish that
vanish on the whole set. -/
theorem exists_forall_eq_zero {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty)
    (hle : ∀ x ∈ C, ∀ i, g i x ≤ 0) : ∃ p ∈ C, ∀ i, g i p = 0 → ∀ x ∈ C, g i x = 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, ∃ p ∈ C, ∀ i ∈ S, g i p = 0 → ∀ x ∈ C, g i x = 0 by
    obtain ⟨p, hp, h⟩ := this Finset.univ
    exact ⟨p, hp, fun i => h i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, hp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨p, hp, h⟩ := ih
    by_cases h0 : g i p = 0 ∧ ∃ x ∈ C, g i x ≠ 0
    · obtain ⟨-, x, hx, hxi⟩ := h0
      have hmid : ∀ j, g j (midpoint ℝ p x) = (g j p + g j x) / 2 := fun j => by
        have := (g j).toAffineMap.map_midpoint p x
        simp only [ContinuousAffineMap.coe_toAffineMap] at this
        rw [this, midpoint_eq_smul_add, smul_eq_mul]
        simp
        ring
      refine ⟨midpoint ℝ p x, hC.midpoint_mem hp hx, fun j hj h1 => ?_⟩
      rw [hmid] at h1
      have h2 := hle p hp j
      have h3 := hle x hx j
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hxi (by linarith)).elim
      · exact h j hj (by linarith)
    · refine ⟨p, hp, fun j hj hj0 => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · by_contra! h1
        exact h0 ⟨hj0, h1⟩
      · exact h j hj hj0

/-! ### The face lattice -/

section FaceLattice

variable {P : Set E} (hP : P = {x | ∀ i, g i x ≤ 0}) (hb : Bornology.IsBounded P)
  {p : E} (hp : p ∈ P) (hp' : ∀ i, g i p = 0 → ∀ x ∈ P, g i x = 0)

/-- The face of `P` for a covector. -/
def faceOfCovector (g : ι → E →ᴬ[ℝ] ℝ) (P : Set E) (X : Option ι → SignType) : Set E :=
  {x ∈ P | X none ≠ 0 ∧ ∀ i, X (some i) = 0 → g i x = 0}

include hP in
omit [FiniteDimensional ℝ E] in
theorem isFace_faceOfCovector (X : Option ι → SignType) : IsFace P (faceOfCovector g P X) := by
  classical
  have := Fintype.ofFinite ι
  by_cases h : X none = 0
  · have : faceOfCovector g P X = ∅ := by simp [faceOfCovector, h]
    rw [this]
    exact isFace_empty P
  · have := TauCeti.isExposed_setOf_active g (Finset.univ.filter fun i => X (some i) = 0)
    rw [← hP] at this
    have h' : faceOfCovector g P X = {x | (∀ i, g i x ≤ 0) ∧
        ∀ i ∈ Finset.univ.filter fun i => X (some i) = 0, g i x = 0} := by
      ext x
      simp [faceOfCovector, h, hP]
    rwa [h']

omit [Finite ι] [FiniteDimensional ℝ E] in
theorem signsAt_one_none (x : E) : signsAt g (x, 1) none = 1 := by
  simp [signsAt]

omit [Finite ι] [FiniteDimensional ℝ E] in
theorem signsAt_one_some (x : E) (i : ι) : signsAt g (x, 1) (some i) = SignType.sign (-g i x) := by
  rw [signsAt, coneVector_some_one]

omit [Finite ι] [FiniteDimensional ℝ E] in
theorem signsAt_one_some_eq_zero_iff {x : E} {i : ι} :
    signsAt g (x, 1) (some i) = 0 ↔ g i x = 0 := by
  rw [signsAt_one_some, sign_eq_zero_iff, neg_eq_zero]

omit [Finite ι] [FiniteDimensional ℝ E] in
theorem mem_faceOfCovector_signsAt {x : E} (hx : x ∈ P) :
    x ∈ faceOfCovector g P (signsAt g (x, 1)) :=
  ⟨hx, fun h => one_ne_zero ((signsAt_one_none x).symm.trans h),
    fun _ hi => signsAt_one_some_eq_zero_iff.mp hi⟩

include hP hp hp' in
omit [Finite ι] [FiniteDimensional ℝ E] in
/-- The signs at a point of `P` are a face of the signs at a point in the relative interior. -/
theorem signsAt_conforms {x : E} (hx : x ∈ P) : signsAt g (x, 1) ≤ₛ signsAt g (p, 1) := by
  intro e he
  cases e with
  | none => rw [signsAt_one_none, signsAt_one_none]
  | some i =>
    rw [signsAt_one_some] at he ⊢
    rw [signsAt_one_some]
    have h1 : g i x ≤ 0 := by rw [hP] at hx; exact hx i
    have h2 : g i p ≤ 0 := by rw [hP] at hp; exact hp i
    have h3 : g i x ≠ 0 := fun h => he (by simp [h])
    have h4 : g i p ≠ 0 := fun h => h3 (hp' i h x hx)
    rw [sign_pos (by linarith [lt_of_le_of_ne h1 h3]),
      sign_pos (by linarith [lt_of_le_of_ne h2 h4])]

include hP hb hp in
omit [Finite ι] in
/-- Every covector that is a face of the signs at a point in the relative interior of `P` is zero or
consists of the signs at a point of `P`. -/
theorem exists_signsAt_one_eq [Finite ι] {X : Option ι → SignType}
    (hX : X ∈ (coneMatroid g).covectors) (hle : X ≤ₛ signsAt g (p, 1)) (h0 : X ≠ 0) :
    ∃ x ∈ P, signsAt g (x, 1) = X := by
  obtain ⟨w, rfl⟩ := exists_signsAt_eq hX
  have hnn : ∀ e, 0 ≤ coneVector g e w := fun e => by
    by_contra! h
    have h1 : signsAt g w e = -1 := sign_neg h
    have h2 := hle e (by rw [h1]; decide)
    rw [h1] at h2
    cases e with
    | none => rw [signsAt_one_none] at h2; exact absurd h2 (by decide)
    | some i =>
      rw [signsAt_one_some] at h2
      have h3 : g i p ≤ 0 := by rw [hP] at hp; exact hp i
      have h4 := sign_eq_neg_one_iff.mp h2.symm
      linarith
  have hw : w.2 ≠ 0 := by
    intro hw
    refine h0 (funext fun e => ?_)
    have h1 : w.1 = 0 := eq_zero_of_forall_linear_nonpos hP hb ⟨p, hp⟩ fun i => by
      have := hnn (some i)
      rw [coneVector_some, hw, mul_zero, add_zero] at this
      linarith
    have h2 : w = 0 := Prod.ext h1 hw
    rw [h2, signsAt, map_zero, sign_zero]
    rfl
  have hw' : 0 < w.2 := lt_of_le_of_ne (hnn none) (Ne.symm hw)
  have hmul := coneVector_eq_mul g hw
  refine ⟨w.2⁻¹ • w.1, ?_, funext fun e => ?_⟩
  · rw [hP]
    intro i
    have := hnn (some i)
    rw [hmul, coneVector_some_one] at this
    have := nonneg_of_mul_nonneg_right this hw'
    linarith
  · rw [signsAt, signsAt, hmul, sign_mul, sign_pos hw', one_mul]

include hP hb hp hp' in
/-- **The face lattice of a polytope in an oriented matroid.** The covectors that are faces of the
covector of a point in the relative interior of `P` correspond to the faces of `P`. -/
theorem exists_orderIso_faceLattice :
    ∃ φ : Iic (⟨signsAt g (p, 1), signsAt_mem g _⟩ : (coneMatroid g).Covector) ≃o FaceLattice P,
      ∀ X, (φ X).1 = faceOfCovector g P X.1.1 := by
  let T : (coneMatroid g).Covector := ⟨signsAt g (p, 1), signsAt_mem g _⟩
  let f : Iic T → FaceLattice P := fun X => ⟨faceOfCovector g P X.1.1, isFace_faceOfCovector hP _⟩
  have hf : ∀ X Y : Iic T, f X ≤ f Y ↔ X ≤ Y := fun X Y => by
    constructor
    · intro h
      by_cases hX : X.1.1 = 0
      · exact fun e he => (he (congrFun hX e)).elim
      obtain ⟨x, hx, hxX⟩ := exists_signsAt_one_eq hP hb hp X.1.2 X.2 hX
      have hxf : x ∈ (f X).1 := by
        have := mem_faceOfCovector_signsAt (g := g) hx
        rwa [hxX] at this
      obtain ⟨-, h1, h2⟩ := h hxf
      have h3 : ∀ e, X.1.1 e ≠ 0 → Y.1.1 e ≠ 0 := fun e he h0 => by
        cases e with
        | none => exact h1 h0
        | some i =>
          rw [← hxX] at he
          exact he (signsAt_one_some_eq_zero_iff.mpr (h2 i h0))
      exact fun e he => (X.2 e he).trans (Y.2 e (h3 e he)).symm
    · rintro h x ⟨hx, h1, h2⟩
      exact ⟨hx, fun h0 => h1 (Conforms.zeros_subset h h0),
        fun i hi => h2 i (Conforms.zeros_subset h hi)⟩
  have hsurj : Function.Surjective f := fun F => by
    by_cases hF : F.1.Nonempty
    · have hFP := F.2.subset
      have hle : ∀ x ∈ F.1, ∀ i, g i x ≤ 0 := fun x hx => by
        have := hFP hx
        rwa [hP] at this
      have hconv : Convex ℝ P := by
        rw [hP, ofPred_forall]
        exact convex_iInter fun i => (convex_Iic (0 : ℝ)).affine_preimage (g i).toAffineMap
      obtain ⟨z, hz, hz'⟩ := exists_forall_eq_zero (F.2.convex hconv) hF hle
      refine ⟨⟨⟨signsAt g (z, 1), signsAt_mem g _⟩, signsAt_conforms hP hp hp' (hFP hz)⟩,
        Subtype.ext (Set.ext fun x => ?_)⟩
      have h1 : ∀ i, signsAt g (z, 1) (some i) = 0 ↔ g i z = 0 := fun i =>
        signsAt_one_some_eq_zero_iff
      constructor
      · rintro ⟨hx, -, h2⟩
        have := Fintype.ofFinite ι
        have hF' : IsExposed ℝ {x | ∀ i, g i x ≤ 0} F.1 := hP ▸ F.2
        obtain ⟨I, hI⟩ := IsExposed.eq_setOf_active g hF' hF
        rw [hI] at hz ⊢
        rw [hP] at hx
        exact ⟨hx, fun i hi => h2 i ((h1 i).mpr (hz.2 i hi))⟩
      · intro hx
        exact ⟨hFP hx, fun h => one_ne_zero ((signsAt_one_none z).symm.trans h),
          fun i hi => hz' i ((h1 i).mp hi) x hx⟩
    · refine ⟨⟨⊥, mem_Iic.mpr bot_le⟩, Subtype.ext ?_⟩
      rw [not_nonempty_iff_eq_empty.mp hF]
      ext x
      simp [f, faceOfCovector]
  exact ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hsurj, fun _ => rfl⟩

end FaceLattice

/-! ### Line shellings -/

omit [Finite ι] [FiniteDimensional ℝ E] in
theorem map_lineMap_eq (f : E →ᵃ[ℝ] ℝ) (x y : E) (t : ℝ) :
    f (AffineMap.lineMap x y t) = (1 - t) * f x + t * f y := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]

/-- Finitely many positive numbers remain positive after a small change. -/
theorem exists_forall_pos (a b : ι → ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, 0 < a i → 0 < (1 - t) * a i + t * b i := by
  have h : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), ∀ i, 0 < a i → 0 < (1 - t) * a i + t * b i := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases hi : 0 < a i
    · have hc : Continuous fun t : ℝ => (1 - t) * a i + t * b i := by fun_prop
      have := (hc.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simpa using hi))
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht _ => ht
    · exact .of_forall fun t h => (hi h).elim
  have h1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t < 1 :=
    (gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨h, h1⟩, h0⟩ := ((h.and h1).and self_mem_nhdsWithin).exists
  exact ⟨t, h0, h1, h⟩

/-- **Line shellings** (H. Bruggesser and P. Mani, 1971). Let `P` be a polytope of any dimension and
let `q` be a point of its affine span. The boundary complex of `P` has a shelling that begins with
the facets that are visible from `q`: these are the facets `F` for which some affine function is not
positive on `P`, zero on `F` and positive at `q`. -/
theorem exists_isShelling_visible {P : Set E} (hP : IsPolytope P) {q : E}
    (hq : q ∈ affineSpan ℝ P) : ∃ m₁ m₂ : List (FaceLattice P),
      IsShelling (Iio (⊤ : FaceLattice P)) (m₁ ++ m₂) ∧ ∀ F, F ∈ m₁ ↔ F ⋖ ⊤ ∧
        ∃ f : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, f x ≤ 0) ∧ (∀ x ∈ F.1, f x = 0) ∧ 0 < f q := by
  have hne : P.Nonempty := (affineSpan_nonempty ℝ).mp ⟨q, hq⟩
  have hc := isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨hne, hP⟩
  obtain ⟨m, g, hg⟩ := TauCeti.isConvexPolyhedron_iff.mp hc.isConvexPolyhedron
  have hle : ∀ x ∈ P, ∀ i, g i x ≤ 0 := fun x hx => by rwa [hg] at hx
  obtain ⟨p, hp, hp'⟩ := exists_forall_eq_zero hP.convex hne hle
  obtain ⟨φ, hφ⟩ := exists_orderIso_faceLattice hg hc.isCompact.isBounded hp hp'
  have hzero : ∀ i, g i p = 0 → g i q = 0 := fun i hi =>
    AffineMap.eqOn_affineSpan (s := P) (f := (g i).toAffineMap) (g := 0) (fun x hx => hp' i hi x hx)
      hq
  have hgmap : ∀ i (x y : E) (t : ℝ), g i (AffineMap.lineMap x y t) = (1 - t) * g i x + t * g i y :=
    fun i => map_lineMap_eq (g i).toAffineMap
  -- a point near `q` that lies in no hyperplane
  obtain ⟨t, ht0, ht1, ht⟩ := exists_forall_pos (fun i => g i q) fun i => g i p
  set q' := AffineMap.lineMap q p t with hq'
  have hpos : ∀ i, 0 < g i q' ↔ 0 < g i q := fun i => by
    refine ⟨fun h => ?_, fun h => by rw [hgmap]; exact ht i h⟩
    rw [hgmap] at h
    by_contra! h1
    have h2 := mul_nonpos_of_nonneg_of_nonpos ht0.le (hle p hp i)
    have h3 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1.le) h1
    linarith
  have hz : ∀ i, g i q' = 0 ↔ g i p = 0 := fun i => by
    refine ⟨fun h => ?_, fun h => by rw [hgmap, h, hzero i h]; ring⟩
    by_contra h1
    have h1 := mul_neg_of_pos_of_neg ht0 (lt_of_le_of_ne (hle p hp i) h1)
    have h2 := (hpos i).not.mp h.not_gt
    have h3 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1.le) (not_lt.mp h2)
    rw [hgmap] at h
    linarith
  have hzeros : zeros (signsAt g (p, 1)) = zeros (signsAt g (q', 1)) := by
    ext e
    rw [mem_zeros, mem_zeros]
    cases e with
    | none => rw [signsAt_one_none, signsAt_one_none]
    | some i => rw [signsAt_one_some_eq_zero_iff, signsAt_one_some_eq_zero_iff, hz]
  have hsep : ∀ e, e ∈ sep (signsAt g (p, 1)) (signsAt g (q', 1)) ↔
      ∃ i, e = some i ∧ 0 < g i q := by
    intro e
    rw [SignVector.mem_sep]
    cases e with
    | none =>
      rw [signsAt_one_none, signsAt_one_none]
      exact iff_of_false (fun h => absurd h.2 (by decide)) (by simp)
    | some i =>
      simp only [Option.some.injEq, exists_eq_left']
      rw [Ne, signsAt_one_some_eq_zero_iff, signsAt_one_some, signsAt_one_some, ← hpos]
      constructor
      · rintro ⟨h1, h2⟩
        rw [sign_pos (neg_pos.mpr (lt_of_le_of_ne (hle p hp i) h1)), ← neg_eq_iff_eq_neg] at h2
        have := sign_eq_neg_one_iff.mp h2.symm
        linarith
      · intro h
        have h1 : g i p ≠ 0 := fun h1 => h.ne' ((hz i).mpr h1)
        rw [sign_pos (neg_pos.mpr (lt_of_le_of_ne (hle p hp i) h1)),
          sign_neg (neg_neg_iff_pos.mpr h), neg_neg]
        exact ⟨h1, rfl⟩
  -- the shelling of the oriented matroid
  obtain ⟨m₁, m₂, hm, hm₁⟩ := exists_isShelling_Iio (M := coneMatroid g)
    ⟨signsAt g (p, 1), signsAt_mem g _⟩ (signsAt_mem g (q', 1)) hzeros
  obtain ⟨l, hl, hsh⟩ := hm.exists_of_orderIso φ
  obtain ⟨n₁, n₂, rfl, hn₁, -⟩ := List.map_eq_append_iff.mp hl
  refine ⟨n₁, n₂, hsh, fun F => ?_⟩
  have hinj : Function.Injective fun F => (φ.symm F).1 :=
    Subtype.val_injective.comp φ.symm.injective
  have hcov : (φ.symm F).1 ⋖ ⟨signsAt g (p, 1), signsAt_mem g _⟩ ↔ F ⋖ ⊤ := by
    have h1 := hm.mem_iff (φ.symm F).1
    rw [maximal_mem_Iio_iff, ← hl, List.mem_map_of_injective hinj, hsh.mem_iff,
      maximal_mem_Iio_iff] at h1
    exact h1.symm
  have hF : F.1 = faceOfCovector g P (φ.symm F).1.1 := by rw [← hφ, φ.apply_symm_apply]
  rw [← List.mem_map_of_injective hinj, hn₁, hm₁, hcov]
  refine and_congr_right fun hFt => ⟨?_, ?_⟩
  · rintro ⟨e, he, he0⟩
    obtain ⟨i, rfl, hi⟩ := (hsep e).mp he
    refine ⟨(g i).toAffineMap, fun x hx => hle x hx i, fun x hx => ?_, hi⟩
    rw [hF] at hx
    exact hx.2.2 i he0
  · rintro ⟨f, hf, hfF, hfq⟩
    -- a point in the relative interior of the face
    have hFP := F.2.subset
    have hFne : F.1.Nonempty := by
      by_contra hE
      have hE := not_nonempty_iff_eq_empty.mp hE
      have hr := faceRank_covBy hP hFt
      rw [hE, faceRank_empty, zero_add] at hr
      have hr : faceRank P = 1 := hr
      rw [faceRank_of_nonempty hne, Nat.add_eq_right, affineDim_eq_zero_iff_subsingleton] at hr
      rw [hr.eq_singleton_of_mem hp, AffineSubspace.mem_affineSpan_singleton] at hq
      exact (hf p hp).not_gt (hq ▸ hfq)
    obtain ⟨z, hz, hz'⟩ := exists_forall_eq_zero (F.2.convex hP.convex) hFne
      fun x hx => hle x (hFP hx)
    obtain ⟨i, hi0, hiq⟩ : ∃ i, g i z = 0 ∧ 0 < g i q := by
      by_contra! hno
      obtain ⟨s, hs0, hs1, hs⟩ := exists_forall_pos (fun i => -g i z) fun i => -g i q
      have hmem : AffineMap.lineMap z q s ∈ P := by
        rw [hg]
        intro i
        rw [hgmap]
        by_cases hi : g i z = 0
        · have := mul_nonpos_of_nonneg_of_nonpos hs0.le (hno i hi)
          rw [hi]
          linarith
        · have := hs i (neg_pos.mpr (lt_of_le_of_ne (hle z (hFP hz) i) hi))
          linarith
      have h1 := hf _ hmem
      rw [map_lineMap_eq, hfF z hz] at h1
      have := mul_pos hs0 hfq
      linarith
    refine ⟨some i, (hsep _).mpr ⟨i, rfl, hiq⟩, ?_⟩
    have hX0 : (φ.symm F).1.1 ≠ 0 := fun h => by
      rw [hF, h] at hz
      exact hz.2.1 rfl
    obtain ⟨x, hx, hxX⟩ := exists_signsAt_one_eq hg hc.isCompact.isBounded hp (φ.symm F).1.2
      (φ.symm F).2 hX0
    have hxF : x ∈ F.1 := by
      have := mem_faceOfCovector_signsAt (g := g) hx
      rwa [hxX, ← hF] at this
    rw [← hxX]
    exact signsAt_one_some_eq_zero_iff.mpr (hz' i hi0 x hxF)

/-- **The boundary complex of a polytope is shellable** (H. Bruggesser and P. Mani, 1971). The cells
are the proper faces of `P` with the empty face. The dimension of `P` is arbitrary; for a point the
boundary consists of the empty face, and for the empty polytope there is no face in the boundary. -/
theorem isShellable_boundary_polytope {P : Set E} (hP : IsPolytope P) :
    IsShellable (Iio (⊤ : FaceLattice P)) := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · refine ⟨[], .intro (fun _ => []) List.nodup_nil (fun a => ?_) (fun a ha => ?_) (by simp)⟩
    · refine iff_of_false List.not_mem_nil fun ha => ?_
      exact (show a < ⊤ from ha.1).ne (Subtype.ext (subset_empty_iff.mp a.2.subset))
    · exact ((show a < ⊤ from ha.1).ne (Subtype.ext (subset_empty_iff.mp a.2.subset))).elim
  obtain ⟨m₁, m₂, h, -⟩ := exists_isShelling_visible hP (subset_affineSpan ℝ P hq)
  exact ⟨_, h⟩

/-- **The dual of the face lattice of a polytope is CL-shellable** (A. Björner and M. L. Wachs, from
the shellings of Bruggesser and Mani). -/
theorem isCLShellable_dual_polytopeFaceLattice {P : Set E} (hP : IsPolytope P) :
    IsCLShellable (FaceLattice P)ᵒᵈ :=
  have : Fact (IsPolytope P) := ⟨hP⟩
  isShellable_Iio_top_iff.mp (isShellable_boundary_polytope hP)

/-- **The face lattice of a polytope is CL-shellable**, since it is the dual of the face lattice of
the polar polytope. -/
theorem isCLShellable_polytopeFaceLattice {P : Set E} (hP : IsPolytope P) :
    IsCLShellable (FaceLattice P) := by
  have : Fact (IsPolytope P) := ⟨hP⟩
  rcases P.eq_empty_or_nonempty with rfl | hne
  · have : Subsingleton (FaceLattice (∅ : Set E)) := ⟨fun F G => Subtype.ext
      ((subset_empty_iff.mp F.2.subset).trans (subset_empty_iff.mp G.2.subset).symm)⟩
    exact isCLShellable_iff.mpr ⟨[], .intro (fun _ => []) List.nodup_nil
      (fun a => iff_of_false List.not_mem_nil fun h => h.ne (Subsingleton.elim _ _))
      (fun a h => (h.ne (Subsingleton.elim _ _)).elim) (by simp) (by simp)⟩
  · obtain ⟨Q, hQ, -, -, ⟨e⟩⟩ := exists_dual hP hne
    have : Fact (IsPolytope Q) := ⟨hQ⟩
    obtain ⟨l, hl⟩ := isCLShellable_iff.mp (isCLShellable_dual_polytopeFaceLattice hQ)
    have := isRecursiveAtomOrder_map e.symm hl
    rw [map_bot] at this
    exact isCLShellable_iff.mpr ⟨_, this⟩

end TopComb.CellShelling
