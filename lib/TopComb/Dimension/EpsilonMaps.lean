module

public import TopComb.Dimension.NerveMap
public import TopComb.Dimension.Hausdorff
public import PaperLib.Topology.Dimension.EuclideanDimension
public import Mathlib.Algebra.BigOperators.Field

/-!
# Maps of compact metric spaces to polyhedra with small fibres

A map `f : X → P` on a metric space is an `ε`-map if any two points with the same image have
distance less than `ε`. This file proves the characterizations of dimension by P. Alexandroff,
*Über den allgemeinen Dimensionsbegriff und seine Beziehungen zur elementaren geometrischen
Anschauung*, Math. Ann. 98 (1928), 617-635, for the Lebesgue covering dimension.

* `TopComb.hasCoveringDimLE_iff_forall_exists_surjective_realization`: a compact metric space `X`
  has dimension at most `n` if and only if for every `ε > 0` there is an `ε`-map of `X` onto the
  realization of a finite simplicial complex of dimension at most `n`.
* `IsCompact.hasCoveringDimLE_iff_forall_exists_displacement`: a compact subset `X` of a
  normed space has dimension at most `n` if and only if for every `ε > 0` there is a continuous map
  of `X` into a union of finitely many simplices of dimension at most `n` that moves every point by
  less than `ε`.

The parts of the proof:

* `TopComb.exists_surjective_realization`: for an open cover `U` of a compact Hausdorff space `X` of
  dimension at most `n` there are a finite complex `K` of dimension at most `n`, with vertices
  among the indices of `U`, and a continuous surjection `f : X → |K|` such that the inverse image of
  the open star of the vertex `i` lies in `U i`. A partition of unity gives a map into the
  nerve. If this map misses a point `q` in the open simplex of a face `s`, the simplices that
  contain `s` are pushed away from `q` (`TopComb.Push.push`), and `s` is not needed any more.
* `TopComb.hasCoveringDimLE_of_forall_exists_fiber_subset`: if every open cover of a compact
  Hausdorff space `X` has a map to a compact Hausdorff space of dimension at most `n` with each
  fibre in a member of the cover, then `X` has dimension at most `n`.
* `TopComb.hasCoveringDimLE_simplices`, `TopComb.hasCoveringDimLE_realization`: finite unions of
  simplices of dimension at most `n` have covering dimension at most `n`.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex Finset

namespace TopComb

/-! ### Finite unions of simplices -/

section Simplices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convex hull of at most `n + 1` points has Hausdorff dimension at most `n`. -/
theorem dimH_convexHull_le {n : ℕ} {t : Finset E} (ht : t.card ≤ n + 1) :
    dimH (convexHull ℝ (t : Set E)) ≤ n := by
  classical
  obtain rfl | ⟨a, ha⟩ := t.eq_empty_or_nonempty
  · simp
  let W : Submodule ℝ E := Submodule.span ℝ ((t.image fun x => x - a).erase 0 : Finset E)
  have hW : Module.finrank ℝ W ≤ n := by
    refine (finrank_span_finset_le_card _).trans ?_
    have h0 : (0 : E) ∈ t.image fun x => x - a := Finset.mem_image.mpr ⟨a, ha, sub_self a⟩
    rw [Finset.card_erase_of_mem h0]
    have := (Finset.card_image_le (s := t) (f := fun x => x - a)).trans ht
    omega
  have hfin : FiniteDimensional ℝ W := FiniteDimensional.span_finset ℝ _
  have hg : LipschitzWith 1 fun w : W => (w : E) + a := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_add_right, NNReal.coe_one, one_mul, Subtype.dist_eq]
  have hsub : convexHull ℝ (t : Set E) ⊆ range fun w : W => (w : E) + a := by
    have hconv : Convex ℝ (range fun w : W => (w : E) + a) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ α β _ _ hαβ
      refine ⟨α • x + β • y, ?_⟩
      have : a = α • a + β • a := by rw [← add_smul, hαβ, one_smul]
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_add]
      nth_rewrite 1 [this]
      abel
    refine convexHull_min (fun x hx => ?_) hconv
    by_cases hxa : x = a
    · exact ⟨0, by simp [hxa]⟩
    · refine ⟨⟨x - a, Submodule.subset_span ?_⟩, sub_add_cancel x a⟩
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨sub_ne_zero.mpr hxa, Finset.mem_image_of_mem _ hx⟩
  calc dimH (convexHull ℝ (t : Set E)) ≤ dimH (range fun w : W => (w : E) + a) := dimH_mono hsub
    _ ≤ dimH (univ : Set W) := hg.dimH_range_le
    _ = Module.finrank ℝ W := Real.dimH_univ_eq_finrank W
    _ ≤ n := by exact_mod_cast hW

/-- A set covered by finitely many simplices of dimension at most `n` in a normed space has covering
dimension at most `n`. -/
theorem hasCoveringDimLE_simplices {n : ℕ} {T : Set (Finset E)} (hT : T.Finite)
    (h : ∀ t ∈ T, t.card ≤ n + 1) {S : Set E} (hS : S ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E)) :
    HasCoveringDimLE S n := by
  classical
  have hd : dimH S ≤ n := by
    refine (dimH_mono hS).trans ?_
    rw [dimH_bUnion hT.countable]
    exact iSup₂_le fun t ht => dimH_convexHull_le (h t ht)
  -- the points lie in a subspace of finite dimension
  let W : Submodule ℝ E := Submodule.span ℝ (hT.toFinset.biUnion id : Finset E)
  have hfin : FiniteDimensional ℝ W := FiniteDimensional.span_finset ℝ _
  have hSW : ∀ x ∈ S, x ∈ W := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hS hx)
    refine convexHull_min (fun y hy => Submodule.subset_span ?_) W.convex hxt
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, hT.mem_toFinset.mpr ht, hy⟩)
  have hd' : dimH ((↑) ⁻¹' S : Set W) ≤ n := by
    rw [← (isometry_subtype_coe (s := (W : Set E))).dimH_image]
    exact (dimH_mono (image_preimage_subset _ _)).trans hd
  have he : IsEmbedding fun x : S => (⟨⟨x, hSW x x.2⟩, x.2⟩ : ((↑) ⁻¹' S : Set W)) :=
    (IsEmbedding.subtypeVal.codRestrict (W : Set E) fun x : S => hSW x x.2).codRestrict _
      fun x => x.2
  exact he.hasCoveringDimLE (hasCoveringDimLE_of_dimH_le hd')

/-- **The realization of a finite complex of dimension at most `n` has covering dimension at most
`n`.** -/
theorem hasCoveringDimLE_realization {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)
    {n : ℕ} (hK : K.dimension ≤ n) : HasCoveringDimLE K.Realization n := by
  classical
  let g : K.Realization → V → ℝ := fun x => x.1
  have hg : IsEmbedding g := (K.isClosedEmbedding_realization_coe K.faces.toFinite).isEmbedding
  let T : Set (Finset (V → ℝ)) := (fun s : Finset V => s.image fun v => Pi.single v 1) '' K.faces
  have hd : HasCoveringDimLE (range g) n := by
    refine hasCoveringDimLE_simplices (T := T) (K.faces.toFinite.image _) ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      have h1 := dimension_le_iff.mp hK s hs
      have h2 : s.card - 1 ≤ n := by exact_mod_cast h1
      exact Finset.card_image_le.trans (by omega)
    · rintro _ ⟨x, rfl⟩
      refine mem_iUnion₂.mpr ⟨_, ⟨x.1.support, support_mem K x, rfl⟩, ?_⟩
      have h1 : g x = ∑ v ∈ x.1.support, x.1 v • (Pi.single v 1 : V → ℝ) := by
        funext w
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, g]
        split_ifs with hw
        · rfl
        · exact Finsupp.notMem_support_iff.mp hw
      rw [h1]
      refine (convex_convexHull ℝ _).sum_mem (fun v _ => Realization.nonneg K x v)
        (Realization.sum_eq_one K x) fun v hv => subset_convexHull ℝ _ ?_
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv)
  exact (hg.codRestrict (range g) fun x => mem_range_self x).hasCoveringDimLE hd

end Simplices

/-- Barycentric coordinates whose support is a face determine a point of the realization. -/
theorem mem_space_of_support_mem {V : Type*} (K : AbstractSimplicialComplex V) {x : V →₀ ℝ}
    (h0 : ∀ v, 0 ≤ x v) (h1 : x.sum (fun _ r => r) = 1) (hx : x.support ∈ K) :
    x ∈ (standardGeometricComplex K).space := by
  classical
  refine mem_realization_iff.2 ⟨x.support, hx, ?_⟩
  rw [Finset.coe_image]
  exact mem_standardSimplex_iff.2 ⟨h0, h1, subset_rfl⟩

/-! ### Pushing away from a point of a simplex -/

namespace Push

variable {κ : Type*} [Fintype κ]

/-- Nonnegative coordinates with sum `1`. -/
structure IsBarycentric (y : κ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ y i
  sum_eq : ∑ i, y i = 1

/-- The set of nonzero coordinates. -/
def supp (y : κ → ℝ) : Finset κ := by classical exact univ.filter fun i => y i ≠ 0

@[simp]
theorem mem_supp {y : κ → ℝ} {i : κ} : i ∈ supp y ↔ y i ≠ 0 := by
  classical
  simp [supp]

theorem supp_nonempty {y : κ → ℝ} (hy : IsBarycentric y) : (supp y).Nonempty := by
  by_contra h
  have h0 : ∀ i, y i = 0 := fun i => by
    by_contra hi
    exact h ⟨i, mem_supp.mpr hi⟩
  have := hy.2
  simp [h0] at this

variable {q : κ → ℝ} (hq : IsBarycentric q)

/-- The largest `l` with `l q ≤ y`. -/
def ratio (y : κ → ℝ) : ℝ := (supp q).inf' (supp_nonempty hq) fun i => y i / q i

theorem continuous_ratio : Continuous (ratio hq) :=
  Continuous.finset_inf'_apply _ fun i _ => by fun_prop

/-- The point of the simplex obtained by moving `y` away from `q` until a coordinate that does not
vanish at `q` becomes zero. -/
def push (y : κ → ℝ) : κ → ℝ := fun i => (y i - ratio hq y * q i) / (1 - ratio hq y)

variable {hq}

theorem ratio_mul_le {y : κ → ℝ} (hy : ∀ i, 0 ≤ y i) (i : κ) : ratio hq y * q i ≤ y i := by
  by_cases hi : q i = 0
  · rw [hi, mul_zero]
    exact hy i
  · have h1 : ratio hq y ≤ y i / q i := Finset.inf'_le _ (mem_supp.mpr hi)
    exact (le_div_iff₀ ((hq.1 i).lt_of_ne' hi)).mp h1

theorem ratio_nonneg {y : κ → ℝ} (hy : ∀ i, 0 ≤ y i) : 0 ≤ ratio hq y :=
  Finset.le_inf' _ _ fun i _ => div_nonneg (hy i) (hq.1 i)

theorem ratio_lt_one {y : κ → ℝ} (hy : IsBarycentric y) (hne : y ≠ q) : ratio hq y < 1 := by
  by_contra! h
  have h1 : ∀ i ∈ (univ : Finset κ), q i ≤ y i := fun i _ =>
    (le_mul_of_one_le_left (hq.1 i) h).trans (ratio_mul_le hy.1 i)
  have h2 := (Finset.sum_eq_sum_iff_of_le h1).mp (hq.2.trans hy.2.symm)
  exact hne (funext fun i => (h2 i (Finset.mem_univ i)).symm)

theorem push_mem {y : κ → ℝ} (hy : IsBarycentric y) (hne : y ≠ q) :
    IsBarycentric (push hq y) := by
  have h := sub_pos.mpr (ratio_lt_one (hq := hq) hy hne)
  refine ⟨fun i => div_nonneg (sub_nonneg.mpr (ratio_mul_le hy.1 i)) h.le, ?_⟩
  simp only [push]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hy.2, hq.2, mul_one]
  exact div_self h.ne'

/-- Coordinates that vanish at `y` vanish at the image. -/
theorem push_eq_zero {y : κ → ℝ} (hy : ∀ i, 0 ≤ y i) {i : κ} (hi : y i = 0) :
    push hq y i = 0 := by
  have h1 : ratio hq y * q i = 0 :=
    le_antisymm (hi ▸ ratio_mul_le hy i) (mul_nonneg (ratio_nonneg hy) (hq.1 i))
  rw [push, hi, h1, sub_zero, zero_div]

/-- Some coordinate that does not vanish at `q` vanishes at the image. -/
theorem exists_push_eq_zero (y : κ → ℝ) : ∃ i, q i ≠ 0 ∧ push hq y i = 0 := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' (supp_nonempty hq) fun i => y i / q i
  refine ⟨i, mem_supp.mp hi, ?_⟩
  rw [push, ratio, h, div_mul_cancel₀ _ (mem_supp.mp hi), sub_self, zero_div]

variable {X : Type*}

/-- Continuous maps to the simplex on `κ` whose `i`-th coordinate vanishes off `U i` and which have
at most `m` nonzero coordinates at every point. -/
structure IsCoordinateMap [TopologicalSpace X] (U : κ → Set X) (m : ℕ) (f : X → κ → ℝ) : Prop where
  continuous : Continuous f
  mem : ∀ x, IsBarycentric (f x)
  subset : ∀ x i, f x i ≠ 0 → x ∈ U i
  card_le : ∀ x, (supp (f x)).card ≤ m

/-- The faces that are carried by the supports of the values of `f`. -/
def carried (f : X → κ → ℝ) : Finset (Finset κ) := by
  classical exact univ.filter fun s => s.Nonempty ∧ ∃ x, s ⊆ supp (f x)

@[simp]
theorem mem_carried {f : X → κ → ℝ} {s : Finset κ} :
    s ∈ carried f ↔ s.Nonempty ∧ ∃ x, s ⊆ supp (f x) := by
  classical
  simp [carried]

/-- **A coordinate map onto a complex.** Some coordinate map takes every value `q` in the simplex
whose support lies in the support of a value of the map. -/
theorem IsCoordinateMap.exists_surjective [TopologicalSpace X] {U : κ → Set X} {m : ℕ}
    {f : X → κ → ℝ} (hf : IsCoordinateMap U m f) : ∃ g : X → κ → ℝ, IsCoordinateMap U m g ∧
      ∀ q, IsBarycentric q → (∃ x, supp q ⊆ supp (g x)) → ∃ x, g x = q := by
  induction hc : (carried f).card using Nat.strong_induction_on generalizing f with
  | _ c ih =>
    by_cases h : ∀ q, IsBarycentric q → (∃ x, supp q ⊆ supp (f x)) → ∃ x, f x = q
    · exact ⟨f, hf, h⟩
    push Not at h
    obtain ⟨q, hq, hx, hqf⟩ := h
    have hsupp : ∀ x, supp (push hq (f x)) ⊆ supp (f x) := fun x i hi => by
      rw [mem_supp] at hi ⊢
      exact fun h0 => hi (push_eq_zero (hf.mem x).1 h0)
    have hf' : IsCoordinateMap U m fun x => push hq (f x) := by
      refine ⟨continuous_pi fun i => ?_, fun x => push_mem (hf.mem x) (hqf x), fun x i hi =>
        hf.subset x i (mem_supp.mp (hsupp x (mem_supp.mpr hi))), fun x =>
        (Finset.card_le_card (hsupp x)).trans (hf.card_le x)⟩
      have hr : Continuous fun x => ratio hq (f x) := (continuous_ratio hq).comp hf.continuous
      exact (((continuous_apply i).comp hf.continuous).sub (hr.mul continuous_const)).div
        (continuous_const.sub hr) fun x => (sub_pos.mpr (ratio_lt_one (hf.mem x) (hqf x))).ne'
    refine ih _ ?_ hf' rfl
    rw [← hc]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun s hs => ?_).mpr
      ⟨supp q, mem_carried.mpr ⟨supp_nonempty hq, hx⟩, fun hmem => ?_⟩)
    · obtain ⟨hne, x, hs⟩ := mem_carried.mp hs
      exact mem_carried.mpr ⟨hne, x, hs.trans (hsupp x)⟩
    · obtain ⟨-, x, hs⟩ := mem_carried.mp hmem
      obtain ⟨i, hi, h0⟩ := exists_push_eq_zero (hq := hq) (f x)
      exact mem_supp.mp (hs (mem_supp.mpr hi)) h0

end Push

open Push

variable {X : Type*} [TopologicalSpace X]

/-- **Surjections onto polyhedra subordinate to a cover.** Let `U` be a finite open cover of a
compact Hausdorff space `X` of covering dimension at most `n`. There are a finite simplicial complex
`K` of dimension at most `n` whose vertices are indices of `U` and a continuous surjection
`f : X → |K|` such that the coordinate of `f x` at a vertex `i` vanishes unless `x ∈ U i`. -/
theorem exists_surjective_realization [CompactSpace X] [T2Space X] {n : ℕ}
    (hdim : HasCoveringDimLE X n) {κ : Type*} [Fintype κ] (U : κ → Set X)
    (hUo : ∀ i, IsOpen (U i)) (hUc : ⋃ i, U i = univ) :
    ∃ (V : Set κ) (K : AbstractSimplicialComplex V) (f : C(X, K.Realization)),
      K.dimension ≤ n ∧ Function.Surjective f ∧ ∀ x v, (f x).1 v ≠ 0 → x ∈ U v := by
  classical
  obtain ⟨ρ, hρ, hcard⟩ := exists_partitionOfUnity_card_finsupport_le hdim U hUo hUc
  have hf : IsCoordinateMap U (n + 1) fun x i => ρ i x := by
    refine ⟨continuous_pi fun i => (ρ i).continuous, fun x => ⟨fun i => ρ.nonneg i x, ?_⟩,
      fun x i hi => Nerve.mem_of_isSubordinate ρ hρ hi, fun x => ?_⟩
    · rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (mem_univ x)
    · refine le_trans (Finset.card_le_card fun i hi => ?_) (hcard x)
      exact (ρ.mem_finsupport x).mpr (mem_supp (y := fun i => ρ i x).mp hi)
  obtain ⟨g, hg, hsurj⟩ := hf.exists_surjective
  let V : Set κ := {i | ∃ x, g x i ≠ 0}
  let K : AbstractSimplicialComplex V := {
    faces := {s | s.Nonempty ∧ ∃ x, ∀ i ∈ s, g x i ≠ 0}
    isRelLowerSet_faces := fun {_} hs =>
      ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp fun _ h i hi => h i (hts hi)⟩⟩
    singleton_mem := fun v => ⟨Finset.singleton_nonempty v, v.2.imp fun _ h i hi =>
      Finset.mem_singleton.mp hi ▸ h⟩ }
  -- the coordinates at the vertices of `K` determine a point
  have hsumV : ∀ y : κ → ℝ, (∀ i, y i ≠ 0 → i ∈ V) → ∑ v : V, y v = ∑ i, y i := fun y hy =>
    Fintype.sum_of_injective (fun v : V => (v : κ)) Subtype.val_injective _ _
      (fun i hi => by_contra fun h => hi ⟨⟨i, hy i h⟩, rfl⟩) fun _ => rfl
  let c : X → V →₀ ℝ := fun x => Finsupp.equivFunOnFinite.symm fun v => g x v
  have hc : ∀ x v, c x v = g x v := fun _ _ => rfl
  have hmem : ∀ x, c x ∈ (standardGeometricComplex K).space := fun x => by
    have hsum : (c x).sum (fun _ r => r) = 1 := by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact (hsumV (g x) fun i hi => ⟨x, hi⟩).trans (hg.mem x).2
    refine mem_space_of_support_mem K (fun v => (hg.mem x).1 v) hsum
      ⟨?_, x, fun i hi => Finsupp.mem_support_iff.mp hi⟩
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
    rw [h, Finsupp.sum_zero_index] at hsum
    exact zero_ne_one hsum
  refine ⟨V, K, ⟨fun x => ⟨c x, hmem x⟩, Simplicial.continuous_realization_of_finite_faces
    K.faces.toFinite fun v => (continuous_apply (v : κ)).comp hg.continuous⟩, ?_, fun z => ?_,
    fun x v hv => hg.subset x v hv⟩
  · refine dimension_le_iff.mpr fun s hs => ?_
    obtain ⟨-, x, hx⟩ := hs
    have h1 : s.card ≤ n + 1 := by
      rw [← Finset.card_image_of_injective s Subtype.val_injective]
      refine (Finset.card_le_card fun i hi => ?_).trans (hg.card_le x)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      exact mem_supp.mpr (hx v hv)
    exact_mod_cast (by omega : s.card - 1 ≤ n)
  · -- extend the coordinates of `z` by zero
    let q : κ → ℝ := fun i => if h : i ∈ V then z.1 ⟨i, h⟩ else 0
    have hqV : ∀ v : V, q v = z.1 v := fun v => dite_eq_left v.2
    have hq0 : ∀ i, q i ≠ 0 → i ∈ V := fun i hi => by_contra fun h => hi (dite_eq_right h)
    have hq : IsBarycentric q := by
      refine ⟨fun i => ?_, ?_⟩
      · by_cases h : i ∈ V
        · exact (hqV ⟨i, h⟩).ge.trans' (Realization.nonneg K z _)
        · exact (dite_eq_right h : q i = 0).ge
      · rw [← hsumV q hq0]
        simp only [hqV]
        exact (Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans (Realization.sum_eq_one K z)
    obtain ⟨-, x, hx⟩ := support_mem K z
    have hs : supp q ⊆ supp (g x) := fun i hi => by
      have hi' := mem_supp.mp hi
      refine mem_supp.mpr (hx ⟨i, hq0 i hi'⟩ (Finsupp.mem_support_iff.mpr ?_))
      rwa [← hqV]
    obtain ⟨y, hy⟩ := hsurj q hq ⟨x, hs⟩
    exact ⟨y, Subtype.ext (Finsupp.ext fun v => (congrFun hy v).trans (hqV v))⟩

/-- **Closed maps with small fibres.** Let every finite open cover `U` of a space `X` admit a closed
continuous map `f` to a space of covering dimension at most `n` such that every nonempty fibre of
`f` lies in a member of `U`. Then `X` has covering dimension at most `n`. -/
theorem hasCoveringDimLE_of_forall_exists_fiber_subset {n : ℕ}
    (h : ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
      ∃ (P : Type*) (_ : TopologicalSpace P) (f : C(X, P)), HasCoveringDimLE P n ∧
        IsClosedMap f ∧ ∀ x, ∃ i, f ⁻¹' {f x} ⊆ U i) : HasCoveringDimLE X n := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact hasCoveringDimLT_of_isEmpty (X := X) (n + 1)
  | inr hX =>
    intro k U hUo hUc
    obtain ⟨P, _, f, hP, hf, hfib⟩ := h k U hUo hUc
    obtain ⟨x₀⟩ := hX
    obtain ⟨i₀, -⟩ := hfib x₀
    obtain ⟨W, hWo, hWV, hWc, hWn⟩ := hP k (fun i => (f '' (U i)ᶜ)ᶜ)
      (fun i => (hf _ (hUo i).isClosed_compl).isOpen_compl) (eq_univ_of_forall fun p => by
        by_cases hp : p ∈ range f
        · obtain ⟨x, rfl⟩ := hp
          obtain ⟨i, hi⟩ := hfib x
          refine mem_iUnion.mpr ⟨i, ?_⟩
          rintro ⟨y, hy, hyx⟩
          exact hy (hi hyx)
        · refine mem_iUnion.mpr ⟨i₀, ?_⟩
          rintro ⟨y, -, rfl⟩
          exact hp (mem_range_self y))
    refine ⟨fun i => f ⁻¹' W i, fun i => (hWo i).preimage f.continuous, fun i x hx => ?_, ?_,
      fun x => hWn (f x)⟩
    · by_contra hxU
      exact hWV i hx ⟨x, hxU, rfl⟩
    · rw [← preimage_iUnion, hWc, Set.preimage_univ]

/-- **Alexandroff's characterization of dimension by `ε`-maps** (P. Alexandroff, *Über den
allgemeinen Dimensionsbegriff und seine Beziehungen zur elementaren geometrischen Anschauung*, Math.
Ann. 98 (1928), 617-635). A compact metric space `X` has covering dimension at most `n` if and only
if for every `ε > 0` there are a finite simplicial complex `K` of dimension at most `n` and a
continuous map of `X` onto the realization of `K` such that points with the same image have distance
less than `ε`. -/
theorem hasCoveringDimLE_iff_forall_exists_surjective_realization {X : Type*} [MetricSpace X]
    [CompactSpace X] {n : ℕ} :
    HasCoveringDimLE X n ↔ ∀ ε > 0, ∃ (V : Type) (_ : Fintype V) (K : AbstractSimplicialComplex V)
      (f : C(X, K.Realization)), K.dimension ≤ n ∧ Function.Surjective f ∧
        ∀ x y, f x = f y → dist x y < ε := by
  classical
  constructor
  · intro hdim ε hε
    obtain ⟨t, -, ht⟩ := (isCompact_univ (X := X)).elim_finite_subcover_image
      (b := univ) (c := fun x => Metric.ball x (ε / 2)) (fun _ _ => Metric.isOpen_ball)
      fun x _ => mem_iUnion₂.mpr ⟨x, mem_univ x, Metric.mem_ball_self (half_pos hε)⟩
    obtain ⟨htf, ht⟩ := ht
    let e := htf.toFinset.equivFin
    let p : Fin htf.toFinset.card → X := fun i => (e.symm i : X)
    obtain ⟨V, K, f, hK, hf, hfU⟩ := exists_surjective_realization hdim
      (fun i => Metric.ball (p i) (ε / 2)) (fun _ => Metric.isOpen_ball)
      (eq_univ_of_forall fun x => by
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
        exact mem_iUnion.mpr ⟨e ⟨y, htf.mem_toFinset.mpr hy⟩, by simpa [p] using hxy⟩)
    refine ⟨V, inferInstance, K, f, hK, hf, fun x y hxy => ?_⟩
    obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem (support_mem K (f x))
    have h1 := hfU x v (Finsupp.mem_support_iff.mp hv)
    have h2 := hfU y v (hxy ▸ Finsupp.mem_support_iff.mp hv)
    have := dist_triangle_right x y (p v)
    rw [Metric.mem_ball] at h1 h2
    linarith
  · intro h
    refine hasCoveringDimLE_of_forall_exists_fiber_subset.{_, 0} fun k U hUo hUc => ?_
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := X)) hUo hUc.ge
    obtain ⟨V, _, K, f, hK, -, hf⟩ := h δ hδ
    refine ⟨K.Realization, inferInstance, f, hasCoveringDimLE_realization K hK,
      f.continuous.isClosedMap, fun x => ?_⟩
    obtain ⟨i, hi⟩ := hball x (mem_univ x)
    exact ⟨i, fun y hy => hi (hf y x hy)⟩

/-- **Alexandroff's theorem on small displacements** (P. Alexandroff, *Über den allgemeinen
Dimensionsbegriff und seine Beziehungen zur elementaren geometrischen Anschauung*, Math. Ann. 98
(1928), 617-635). A compact subset `S` of a normed space has covering dimension at most `n` if and
only if for every `ε > 0` there is a continuous map of `S` into a union of finitely many simplices
of dimension at most `n` that moves every point by less than `ε`. The simplices are the convex hulls
of finite sets of at most `n + 1` points. -/
theorem _root_.IsCompact.hasCoveringDimLE_iff_forall_exists_displacement {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : IsCompact S) {n : ℕ} :
    HasCoveringDimLE S n ↔ ∀ ε > 0, ∃ (T : Set (Finset E)) (f : C(S, E)), T.Finite ∧
      (∀ t ∈ T, t.card ≤ n + 1) ∧ (∀ x, f x ∈ ⋃ t ∈ T, convexHull ℝ (t : Set E)) ∧
      ∀ x : S, dist (x : E) (f x) < ε := by
  classical
  constructor
  · intro hdim ε hε
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS
    obtain ⟨t, ht⟩ := (isCompact_univ (X := S)).elim_finite_subcover
      (fun x : S => Metric.ball x ε) (fun _ => Metric.isOpen_ball)
      fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε⟩
    obtain ⟨ρ, hρ, hcard⟩ := exists_partitionOfUnity_card_finsupport_le hdim
      (fun y : t => Metric.ball (y : S) ε) (fun _ => Metric.isOpen_ball)
      (eq_univ_of_forall fun x => by
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
        exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩)
    let pt : t → E := fun y => ((y : S) : E)
    have h0 : ∀ x y, y ∉ ρ.finsupport x → ρ y x = 0 := fun x y hy =>
      not_not.mp fun h => hy ((ρ.mem_finsupport x).mpr h)
    have hsum1 : ∀ x, ∑ y ∈ ρ.finsupport x, ρ y x = 1 := fun x => by
      rw [Finset.sum_subset (Finset.subset_univ _) fun y _ hy => h0 x y hy,
        ← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (mem_univ x)
    have hsumf : ∀ x, ∑ y ∈ ρ.finsupport x, ρ y x • pt y = ∑ y, ρ y x • pt y := fun x =>
      Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by rw [h0 x y hy, zero_smul]
    refine ⟨(fun s : Finset t => s.image pt) '' {s | s.card ≤ n + 1},
      ⟨fun x => ∑ y, ρ y x • pt y, continuous_finsetSum _ fun y _ =>
        (ρ y).continuous.smul continuous_const⟩, (toFinite _).image _, ?_, fun x => ?_,
      fun x => ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact Finset.card_image_le.trans hs
    · refine mem_iUnion₂.mpr ⟨_, ⟨ρ.finsupport x, hcard x, rfl⟩, ?_⟩
      change ∑ y, ρ y x • pt y ∈ _
      rw [← hsumf x]
      exact (convex_convexHull ℝ _).sum_mem (fun y _ => ρ.nonneg y x) (hsum1 x) fun y hy =>
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
    · -- `f x` is a convex combination of points of the ball around `x`
      have h1 : ∑ y ∈ ρ.finsupport x, ρ y x • pt y ∈ Metric.ball (x : E) ε := by
        refine (convex_ball (x : E) ε).sum_mem (fun y _ => ρ.nonneg y x) (hsum1 x) fun y hy => ?_
        have := Nerve.mem_of_isSubordinate ρ hρ ((ρ.mem_finsupport x).mp hy)
        rwa [Metric.mem_ball, dist_comm] at this
      rw [dist_comm]
      rw [hsumf x] at h1
      exact h1
  · intro h
    refine Metric.hasCoveringDimLE_of_forall_pos_exists_continuous_dist_lt hS fun ε hε => ?_
    obtain ⟨T, f, hT, hcard, hf, hd⟩ := h ε hε
    exact ⟨⋃ t ∈ T, convexHull ℝ (t : Set E),
      hT.isCompact_biUnion fun t _ => t.finite_toSet.isCompact_convexHull ℝ,
      hasCoveringDimLE_simplices hT hcard subset_rfl, fun x => ⟨f x, hf x⟩,
      f.continuous.subtype_mk _, hd⟩

end TopComb
