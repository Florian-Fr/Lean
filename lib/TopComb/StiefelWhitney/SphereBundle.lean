module

public import TopComb.StiefelWhitney.Whitney
public import TopComb.Cohomology.DoubleCover.TransferRing

@[expose] public section

/-!
# Sphere bundles and frame bundles of vector bundles with vanishing Stiefel–Whitney classes

Let `E` be a vector bundle of rank `n` over `X`, given as a family of projections.

* `ProjectionBundle.HasRank.pullRing_sphere_injective`: if `w_n(E) = 0` and `n ≥ 1`, then the map
  `H*(X; 𝔽₂) → H*(S(E); 𝔽₂)` of the sphere bundle is injective;
* `ProjectionBundle.diff`, `ProjectionBundle.HasRank.sw_diff_span`: the orthogonal complement of a
  subbundle in `E`, and its Stiefel–Whitney classes `w_i(E)` for the subbundle spanned by
  orthonormal sections of `E`;
* `ProjectionBundle.HasRank.exists_orthonormal_sections`: if `w_i(E) = 0` for all `i > 0`, then
  there is a map `f : B → X` that is injective on `H*(-; 𝔽₂)` such that `f^*E` has `n` orthonormal
  sections. The space `B` is an iterated sphere bundle, the bundle of orthonormal frames of `E`.

The first statement is a part of the Gysin sequence. It follows from the transfer sequence of the
double cover `S(E) → P(E)` and the relation `x^n + w₁(E) x^{n-1} + ⋯ + w_n(E) = 0`: a class of `X`
that vanishes on `S(E)` is a multiple of `x` on `P(E)`, hence a multiple of `w_n(E)`. The argument
with the tower of sphere bundles is in the Appendix of M. C. Crabb, *On Borsuk–Ulam theorems and
convex sets*, Mathematika 69 (2023), 366–370, arXiv:2108.10705.
-/

noncomputable section

open Topology Module
open scoped RealInnerProductSpace
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull pull_comp)

namespace TopComb

namespace ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The sphere bundle -/

/-- The projection of the sphere bundle. -/
def sphToBase (E : ProjectionBundle X V) : C(E.Sph, X) := ⟨Sph.pt, Sph.continuous_pt⟩

@[simp] theorem sphToBase_apply (E : ProjectionBundle X V) (z : E.Sph) : E.sphToBase z = z.pt := rfl

theorem toBase_comp_line (E : ProjectionBundle X V) : E.toBase.comp E.line = E.sphToBase :=
  ContinuousMap.ext fun _ => E.toBase_line _

variable [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {n : ℕ}

/-- **Injectivity for a sphere bundle.** If the Stiefel–Whitney class `w_n(E)` of a bundle of rank
`n ≥ 1` over `X` is zero, then the pullback `H*(X; 𝔽₂) → H*(S(E); 𝔽₂)` is injective. -/
theorem HasRank.pullRing_sphere_injective (hr : E.HasRank (n + 1)) (hw : hr.sw (n + 1) = 0) :
    Function.Injective (pullRing E.sphToBase) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  rw [← toBase_comp_line, pullRing_comp] at ha
  obtain ⟨y, hy⟩ := (pullRing_eq_zero_iff E.isCover _).1 ha
  obtain ⟨c, rfl, -⟩ := hr.existsUnique_ring_sum y
  have h0 : hr.relCoeff 0 = 0 := by
    rw [← hr.cls_sw]
    exact (congrArg _ hw).trans (map_zero _)
  have key := hr.ring_coeff_unique
    (c := fun i => (Fin.cons 0 (fun j : Fin n => c j.castSucc) : Fin (n + 1) → HRing X) i +
      c (Fin.last n) * hr.relCoeff i)
    (c' := Pi.single 0 a) (by
      have h1 : ∑ i : Fin (n + 1), pullRing E.toBase ((Pi.single 0 a : Fin (n + 1) → HRing X) i) *
          E.tautRing ^ (i : ℕ) = pullRing E.toBase a := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi
          simp [hi]
        · simp
      rw [h1, ← hy]
      change _ = E.tautRing * _
      simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc]
      rw [← Finset.mul_sum, ← hr.taut_pow_eq, Fin.sum_univ_succ, Fin.sum_univ_castSucc, mul_add,
        Finset.mul_sum]
      simp only [Fin.cons_zero, map_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ,
        Fin.val_castSucc, Fin.val_last]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring)
  have := congrFun key 0
  simpa [h0] using this.symm

/-! ### Complements of orthonormal sections -/

section Diff

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The orthogonal complement of a subbundle `F` in `E`. -/
def diff (E F : ProjectionBundle X V) (h : ∀ x, F.fiber x ≤ E.fiber x) : ProjectionBundle X V where
  pr := E.pr - F.pr
  idem x v := by
    have h1 : E.pr x (F.pr x v) = F.pr x v := E.mem_fiber.1 (h x (F.pr_mem x v))
    have h2 : F.pr x (E.pr x v) = F.pr x v := ext_inner_right ℝ fun w => by
      rw [F.symm, E.symm, E.mem_fiber.1 (h x (F.pr_mem x w)), F.symm]
    change E.pr x (E.pr x v - F.pr x v) - F.pr x (E.pr x v - F.pr x v) = E.pr x v - F.pr x v
    rw [map_sub, map_sub, E.idem, F.idem, h1, h2, sub_self, sub_zero]
  symm x v w := by
    change ⟪E.pr x v - F.pr x v, w⟫ = ⟪v, E.pr x w - F.pr x w⟫
    rw [inner_sub_left, inner_sub_right, E.symm, F.symm]

theorem mem_fiber_diff {E F : ProjectionBundle X V} {h : ∀ x, F.fiber x ≤ E.fiber x} {x : X}
    {v : V} : v ∈ (E.diff F h).fiber x ↔ v ∈ E.fiber x ∧ F.pr x v = 0 := by
  constructor
  · intro hv
    have hv1 : E.pr x v - F.pr x v = v := (mem_fiber _).1 hv
    have h1 : v ∈ E.fiber x := by
      rw [← hv1]
      exact (E.fiber x).sub_mem (E.pr_mem x v) (h x (F.pr_mem x v))
    rw [E.mem_fiber.1 h1, sub_eq_self] at hv1
    exact ⟨h1, hv1⟩
  · rintro ⟨h1, h2⟩
    refine (mem_fiber _).2 ?_
    change E.pr x v - F.pr x v = v
    rw [E.mem_fiber.1 h1, h2, sub_zero]

/-- The linear map `c ↦ ∑ cᵢ sᵢ(x)` for sections `sᵢ`. -/
def spanOp {k : ℕ} (s : Fin k → C(X, V)) : C(X, EuclideanSpace ℝ (Fin k) →L[ℝ] V) :=
  ∑ i, ⟨fun x => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).smulRight (s i x),
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin k)) V
      (EuclideanSpace.proj i)).continuous).comp (s i).continuous⟩

theorem spanOp_apply {k : ℕ} (s : Fin k → C(X, V)) (x : X) (c : EuclideanSpace ℝ (Fin k)) :
    spanOp s x c = ∑ i, c i • s i x := by
  rw [spanOp, ContinuousMap.sum_apply, sum_apply]
  rfl

theorem norm_spanOp {k : ℕ} (s : Fin k → C(X, V)) (hs : ∀ x, Orthonormal ℝ fun i => s i x) (x : X)
    (c : EuclideanSpace ℝ (Fin k)) : ‖spanOp s x c‖ = ‖c‖ := by
  rw [spanOp_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    (hs x).inner_sum, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => (sq (c i)).symm

variable [FiniteDimensional ℝ V]

/-- The trivial subbundle spanned by orthonormal sections. -/
def spanBundle {k : ℕ} (s : Fin k → C(X, V)) (hs : ∀ x, Orthonormal ℝ fun i => s i x) :
    ProjectionBundle X V :=
  (trivial X (EuclideanSpace ℝ (Fin k))).isomImage (spanOp s) fun x v _ => norm_spanOp s hs x v

theorem mem_fiber_spanBundle {k : ℕ} {s : Fin k → C(X, V)}
    {hs : ∀ x, Orthonormal ℝ fun i => s i x} {x : X} {v : V} :
    v ∈ (spanBundle s hs).fiber x ↔ ∃ c, spanOp s x c = v := by
  rw [spanBundle, fiber_isomImage, fiber_trivial, Submodule.mem_map]
  exact ⟨fun ⟨c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨c, Submodule.mem_top, h⟩⟩

theorem spanBundle_le {E : ProjectionBundle X V} {k : ℕ} {s : Fin k → C(X, V)}
    {hs : ∀ x, Orthonormal ℝ fun i => s i x} (h : ∀ x i, s i x ∈ E.fiber x) (x : X) :
    (spanBundle s hs).fiber x ≤ E.fiber x := by
  intro v hv
  obtain ⟨c, rfl⟩ := mem_fiber_spanBundle.1 hv
  rw [spanOp_apply]
  exact (E.fiber x).sum_mem fun i _ => (E.fiber x).smul_mem _ (h x i)

/-- A vector of the complement is orthogonal to the sections. -/
theorem inner_eq_zero_of_mem_diff {E : ProjectionBundle X V} {k : ℕ} {s : Fin k → C(X, V)}
    {hs : ∀ x, Orthonormal ℝ fun i => s i x} (h : ∀ x i, s i x ∈ E.fiber x) {x : X} {v : V}
    (hv : v ∈ (E.diff (spanBundle s hs) (spanBundle_le h)).fiber x) (i : Fin k) :
    ⟪s i x, v⟫ = 0 := by
  have h1 : s i x ∈ (spanBundle s hs).fiber x := mem_fiber_spanBundle.2
    ⟨EuclideanSpace.single i 1, by simp [spanOp_apply]⟩
  rw [← (mem_fiber _).1 h1, ProjectionBundle.symm, (mem_fiber_diff.1 hv).2, inner_zero_right]

/-- The bundle `E` is the sum of the complement of the sections and the trivial bundle spanned by
the sections. -/
def diffSpanMap {E : ProjectionBundle X V} {k : ℕ} {s : Fin k → C(X, V)}
    {hs : ∀ x, Orthonormal ℝ fun i => s i x} (h : ∀ x i, s i x ∈ E.fiber x) :
    FiberMap (.id X) ((E.diff (spanBundle s hs) (spanBundle_le h)).sum
      (trivial X (EuclideanSpace ℝ (Fin k)))) E where
  op := ⟨fun x => (WithLp.fstL 2 ℝ V (EuclideanSpace ℝ (Fin k))) +
      (spanOp s x).comp (WithLp.sndL 2 ℝ V (EuclideanSpace ℝ (Fin k))),
    continuous_const.add ((spanOp s).continuous.clm_comp continuous_const)⟩
  mem x v hv := by
    have h1 := (mem_fiber_sum _).1 hv
    exact (E.fiber x).add_mem (mem_fiber_diff.1 h1.1).1
      (spanBundle_le (hs := hs) h x (mem_fiber_spanBundle.2 ⟨_, rfl⟩))
  inj x v hv h0 := by
    have h1 := (mem_fiber_sum _).1 hv
    have h2 : v.fst + spanOp s x v.snd = 0 := h0
    have h3 : spanOp s x v.snd = 0 := by
      have h4 := congrArg ((spanBundle s hs).pr x) h2
      rwa [map_add, (mem_fiber_diff.1 h1.1).2, zero_add, map_zero,
        (mem_fiber _).1 (mem_fiber_spanBundle.2 ⟨_, rfl⟩)] at h4
    have h5 : v.snd = 0 := by rw [← norm_eq_zero, ← norm_spanOp s hs x, h3, norm_zero]
    rw [h3, add_zero] at h2
    exact WithLp.ofLp_injective 2 (Prod.ext h2 h5)

/-- The complement of `k` orthonormal sections has rank `n - k`. -/
theorem HasRank.diff_span {E : ProjectionBundle X V} {k r : ℕ} {s : Fin k → C(X, V)}
    {hs : ∀ x, Orthonormal ℝ fun i => s i x} (h : ∀ x i, s i x ∈ E.fiber x)
    (hr : E.HasRank (r + k)) : (E.diff (spanBundle s hs) (spanBundle_le h)).HasRank r := fun x => by
  have h1 : Function.Surjective ((diffSpanMap (hs := hs) h).fiberMap x) := by
    rintro ⟨v, hv⟩
    obtain ⟨c, hc⟩ := mem_fiber_spanBundle.1 ((spanBundle s hs).pr_mem x v)
    refine ⟨⟨WithLp.toLp 2 (v - (spanBundle s hs).pr x v, c), (mem_fiber_sum _).2
      ⟨mem_fiber_diff.2 ⟨(E.fiber x).sub_mem hv (spanBundle_le h x ((spanBundle s hs).pr_mem x v)),
        by rw [WithLp.toLp_fst, map_sub, ProjectionBundle.idem, sub_self]⟩, ?_⟩⟩,
      Subtype.ext ?_⟩
    · rw [fiber_trivial]
      exact Submodule.mem_top
    · change v - (spanBundle s hs).pr x v + spanOp s x c = v
      rw [hc, sub_add_cancel]
  have h2 := (LinearEquiv.ofBijective _
    ⟨(diffSpanMap (hs := hs) h).fiberMap_injective x, h1⟩).finrank_eq
  rw [(fiberSumEquiv _ _ x).finrank_eq, finrank_prod, fiber_trivial, finrank_top,
    finrank_euclideanSpace_fin] at h2
  have h3 := hr x
  change _ = finrank ℝ (E.fiber x) at h2
  omega

end Diff

/-- The complement of orthonormal sections has the Stiefel–Whitney classes of the bundle. -/
theorem HasRank.sw_diff_span {k r : ℕ} {s : Fin k → C(X, V)}
    {hs : ∀ x, Orthonormal ℝ fun i => s i x} (h : ∀ x i, s i x ∈ E.fiber x)
    (hr : E.HasRank (r + k)) (i : ℕ) : (hr.diff_span (hs := hs) h).sw i = hr.sw i := by
  have h1 : (trivial X (EuclideanSpace ℝ (Fin k))).HasRank k := fun x => by
    rw [fiber_trivial, finrank_top, finrank_euclideanSpace_fin]
  rw [← (hr.diff_span (hs := hs) h).sw_sum_trivial h1]
  exact HasRank.sw_eq_of_fiberMap _ _ (diffSpanMap h) i

/-! ### The frame bundle -/

/-- **The frame bundle of a bundle with trivial Stiefel–Whitney classes.** Let `E` be a vector
bundle of rank `n` over `X` with `w_i(E) = 0` for all `i > 0`. Then there are a space `B`, a map `f
: B → X` that is injective on `H*(-; 𝔽₂)`, and `n` orthonormal sections of `f^*E`. -/
theorem HasRank.exists_orthonormal_sections (hr : E.HasRank n) (hw : ∀ i, 0 < i → hr.sw i = 0) :
    ∃ (B : Type) (_ : TopologicalSpace B) (f : C(B, X)) (s : Fin n → C(B, V)),
      Function.Injective (pullRing f) ∧ (∀ b, Orthonormal ℝ fun i => s i b) ∧
      ∀ b i, s i b ∈ E.fiber (f b) := by
  suffices key : ∀ k r, (hn : r + k = n) → ∃ (B : Type) (_ : TopologicalSpace B) (f : C(B, X))
      (s : Fin k → C(B, V)), Function.Injective (pullRing f) ∧
        (∀ b, Orthonormal ℝ fun i => s i b) ∧ ∀ b i, s i b ∈ E.fiber (f b) from
    key n 0 (zero_add n)
  intro k
  induction k with
  | zero =>
    intro r _
    refine ⟨X, inferInstance, .id X, Fin.elim0, fun a b h => ?_, fun b => ?_, fun b i => i.elim0⟩
    · rwa [pullRing_id, pullRing_id] at h
    · exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro r hn
    obtain ⟨B, _, f, s, hf, hs, hsE⟩ := ih (r + 1) (by omega)
    obtain rfl : r + 1 + k = n := by omega
    have hsE' : ∀ b i, s i b ∈ (E.pullback f).fiber b := hsE
    let D := (E.pullback f).diff (spanBundle s hs) (spanBundle_le hsE')
    have hD : D.HasRank (r + 1) := (hr.pullback f).diff_span hsE'
    have h0 : hD.sw (r + 1) = 0 := by
      rw [HasRank.sw_diff_span hsE' (hr.pullback f), hr.sw_pullback, hw _ (Nat.succ_pos r),
        map_zero]
    refine ⟨D.Sph, inferInstance, f.comp D.sphToBase,
      Fin.snoc (fun i => (s i).comp D.sphToBase) ⟨Sph.vec, Sph.continuous_vec⟩, ?_, fun z => ?_,
      fun z i => ?_⟩
    · intro a b h
      rw [pullRing_comp, pullRing_comp] at h
      exact hf (hD.pullRing_sphere_injective h0 h)
    · have hz : ∀ i, ⟪s i z.pt, z.vec⟫ = 0 := inner_eq_zero_of_mem_diff hsE' z.vec_mem
      constructor
      · intro i
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simpa using (hs z.pt).1 i
      · intro i j hij
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => exact absurd rfl hij
          | cast j => simpa [real_inner_comm] using hz j
        | cast i =>
          induction j using Fin.lastCases with
          | last => simpa using hz i
          | cast j =>
            have := (hs z.pt).2 (i := i) (j := j) fun h => hij (congrArg _ h)
            simpa using this
    · induction i using Fin.lastCases with
      | last => simpa using (mem_fiber_diff.1 z.vec_mem).1
      | cast i => simpa using hsE z.pt i

end ProjectionBundle

end TopComb
