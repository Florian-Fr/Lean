module

public import QuantifyingDiscontinuity.Defs
public import TopComb.Index.Sphere
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Detecting continuity by normalized differences

The scale-invariant modulus detects continuity when the image is not contained in an affine
line, as in Theorem 3.7 of arXiv:2511.07636. Two normalized directions reconstruct the original
function locally. Specialization first supplies the separation property needed to keep their
anchor points out of a neighborhood, so the domain may be an arbitrary topological space.
Corollary 3.8 uses an antipodal circle witness. Lemma 3.9 characterizes vanishing modulus for
real functions by strict monotonicity in either direction.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopComb TopComb.Discontinuity
open scoped InnerProductSpace

namespace QuantifyingDiscontinuity

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def rayDirection (a b : E) : E := ‖a - b‖⁻¹ • (a - b)

private theorem norm_smul_rayDirection (a b : E) :
    ‖a - b‖ • rayDirection a b = a - b := by
  by_cases h : a - b = 0
  · simp [rayDirection, h]
  · simp only [rayDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

private theorem norm_rayDirection {a b : E} (h : a ≠ b) : ‖rayDirection a b‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.mpr h)

private theorem sub_mem_span_of_rayDirection_eq {a b c : E} (hab : a ≠ b)
    (h : rayDirection a c = rayDirection b c) :
    c - a ∈ Submodule.span ℝ {b - a} := by
  let u := rayDirection a c
  have ha : ‖a - c‖ • u = a - c := norm_smul_rayDirection a c
  have hb : ‖b - c‖ • u = b - c := by
    rw [show u = rayDirection b c from h]
    exact norm_smul_rayDirection b c
  have hd : b - a = (‖b - c‖ - ‖a - c‖) • u := by
    rw [sub_smul, hb, ha]
    abel
  have hn : ‖b - c‖ - ‖a - c‖ ≠ 0 := by
    intro hn
    have hz : b - a = 0 := by simpa only [hn, zero_smul] using hd
    exact hab (sub_eq_zero.mp hz).symm
  refine Submodule.mem_span_singleton.mpr ⟨-‖a - c‖ / (‖b - c‖ - ‖a - c‖), ?_⟩
  rw [hd, smul_smul, div_mul_cancel₀ _ hn, neg_smul, ha, neg_sub]

variable [TopologicalSpace X]

private theorem t1Space_of_continuous_normalizedDiff (f : X → E) (hf : Function.Injective f)
    (hφ : Continuous (normalizedDiff f hf))
    (hline : ¬ ∃ p v : E, range f ⊆ AffineSubspace.mk' p (Submodule.span ℝ {v})) :
    T1Space X := by
  apply t1Space_iff_specializes_imp_eq.mpr
  intro x y hspec
  by_contra hxy
  apply hline
  refine ⟨f x, f y - f x, ?_⟩
  rintro _ ⟨w, rfl⟩
  change f w - f x ∈ Submodule.span ℝ {f y - f x}
  by_cases hwx : w = x
  · simp [hwx]
  by_cases hwy : w = y
  · simpa only [hwy] using Submodule.mem_span_singleton_self (f y - f x)
  have hp : (⟨(x, w), Ne.symm hwx⟩ : Conf₂ X) ⤳ ⟨(y, w), Ne.symm hwy⟩ :=
    (subtype_specializes_iff _ _).mpr (hspec.prod specializes_rfl)
  have heq : rayDirection (f x) (f w) = rayDirection (f y) (f w) :=
    congrArg (fun u : AngSphere E => (u : E)) (hp.map hφ).eq
  exact sub_mem_span_of_rayDirection_eq (hf.ne hxy) heq

private theorem continuousOn_rayDirection (f : X → E) (hf : Function.Injective f)
    (hφ : Continuous (normalizedDiff f hf)) (y : X) :
    ContinuousOn (fun x => rayDirection (f x) (f y)) {x | x ≠ y} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (AngSphere.continuous_coe.comp hφ).comp
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk (fun x => x.property))

private def rayReconstruct (p q u v : E) : E :=
  p + ((⟪q - p, u⟫_ℝ - ⟪u, v⟫_ℝ * ⟪q - p, v⟫_ℝ) /
    (1 - ⟪u, v⟫_ℝ ^ 2)) • u

private theorem rayReconstruct_eq {a p q : E} (hap : a ≠ p) (haq : a ≠ q)
    (hden : 1 - ⟪rayDirection a p, rayDirection a q⟫_ℝ ^ 2 ≠ 0) :
    rayReconstruct p q (rayDirection a p) (rayDirection a q) = a := by
  let u := rayDirection a p
  let v := rayDirection a q
  have hu : ⟪u, u⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one (norm_rayDirection hap)
  have hv : ⟪v, v⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one (norm_rayDirection haq)
  have hb : q - p = ‖a - p‖ • u - ‖a - q‖ • v := by
    rw [norm_smul_rayDirection, norm_smul_rayDirection]
    abel
  have hbu : ⟪q - p, u⟫_ℝ = ‖a - p‖ - ‖a - q‖ * ⟪u, v⟫_ℝ := by
    rw [hb, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hu,
      real_inner_comm v u, mul_one]
  have hbv : ⟪q - p, v⟫_ℝ = ‖a - p‖ * ⟪u, v⟫_ℝ - ‖a - q‖ := by
    rw [hb, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv, mul_one]
  have hs : (⟪q - p, u⟫_ℝ - ⟪u, v⟫_ℝ * ⟪q - p, v⟫_ℝ) /
      (1 - ⟪u, v⟫_ℝ ^ 2) = ‖a - p‖ := by
    apply (div_eq_iff hden).mpr
    rw [hbu, hbv]
    ring
  change p + ((⟪q - p, u⟫_ℝ - ⟪u, v⟫_ℝ * ⟪q - p, v⟫_ℝ) /
    (1 - ⟪u, v⟫_ℝ ^ 2)) • u = a
  rw [hs, norm_smul_rayDirection]
  abel

private theorem rayDirection_gram_ne_zero {a p q : E} (hap : a ≠ p) (haq : a ≠ q)
    (hline : q - a ∉ Submodule.span ℝ {p - a}) :
    1 - ⟪rayDirection a p, rayDirection a q⟫_ℝ ^ 2 ≠ 0 := by
  intro hden
  have hs : ⟪rayDirection a p, rayDirection a q⟫_ℝ ^ 2 = 1 := by linarith
  let S := Submodule.span ℝ {p - a}
  have hu : rayDirection a p ∈ S := by
    apply S.smul_mem
    simpa only [neg_sub] using S.neg_mem (Submodule.mem_span_singleton_self (p - a))
  have hv : rayDirection a q ∈ S := by
    rcases sq_eq_one_iff.mp hs with h | h
    · have heq := (inner_eq_one_iff_of_norm_eq_one
        (norm_rayDirection hap) (norm_rayDirection haq)).mp h
      rwa [← heq]
    · have heq := (inner_eq_neg_one_iff_of_norm_eq_one
        (norm_rayDirection hap) (norm_rayDirection haq)).mp h
      have heq' : rayDirection a q = -rayDirection a p := by rw [heq, neg_neg]
      rw [heq']
      exact S.neg_mem hu
  apply hline
  have hv' := S.smul_mem ‖a - q‖ hv
  rw [norm_smul_rayDirection] at hv'
  simpa only [neg_sub] using S.neg_mem hv'

private theorem continuous_of_continuous_normalizedDiff (f : X → E) (hf : Function.Injective f)
    (hφ : Continuous (normalizedDiff f hf))
    (hline : ¬ ∃ p v : E, range f ⊆ AffineSubspace.mk' p (Submodule.span ℝ {v})) :
    Continuous f := by
  let : T1Space X := t1Space_of_continuous_normalizedDiff f hf hφ hline
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨y, hxy⟩ : ∃ y : X, x ≠ y := by
    by_contra! h
    apply hline
    refine ⟨f x, 0, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [← h z]
    exact AffineSubspace.self_mem_mk' _ _
  obtain ⟨z, hz⟩ : ∃ z : X, f z - f x ∉ Submodule.span ℝ {f y - f x} := by
    by_contra! h
    exact hline ⟨f x, f y - f x, by
      rintro _ ⟨z, rfl⟩
      exact h z⟩
  have hxz : x ≠ z := by
    intro h
    apply hz
    simp [← h]
  have hu : ContinuousAt (fun t => rayDirection (f t) (f y)) x :=
    (continuousOn_rayDirection f hf hφ y).continuousAt (eventually_ne_nhds hxy)
  have hv : ContinuousAt (fun t => rayDirection (f t) (f z)) x :=
    (continuousOn_rayDirection f hf hφ z).continuousAt (eventually_ne_nhds hxz)
  have hden := rayDirection_gram_ne_zero (hf.ne hxy) (hf.ne hxz) hz
  have hd : ContinuousAt
      (fun t => 1 - ⟪rayDirection (f t) (f y), rayDirection (f t) (f z)⟫_ℝ ^ 2) x :=
    continuousAt_const.sub ((hu.inner hv).pow 2)
  have hc : ContinuousAt
      (fun t => rayReconstruct (f y) (f z) (rayDirection (f t) (f y))
        (rayDirection (f t) (f z))) x := by
    apply continuousAt_const.add
    apply ContinuousAt.smul _ hu
    exact ((continuousAt_const.inner hu).sub
      ((hu.inner hv).mul (continuousAt_const.inner hv))).div hd hden
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hxy, eventually_ne_nhds hxz, hd.eventually_ne hden]
    with t hty htz htden
  exact (rayReconstruct_eq (hf.ne hty) (hf.ne htz) htden).symm

/-- Theorem 3.7 of arXiv:2511.07636: normalized differences detect continuity when the image
of an injection is not contained in an affine line. -/
theorem theorem_3_7 {d : ℕ} (f : X → EuclideanSpace ℝ (Fin d))
    (hf : Function.Injective f)
    (hline : ¬ ∃ p v : EuclideanSpace ℝ (Fin d),
      range f ⊆ AffineSubspace.mk' p (Submodule.span ℝ {v})) :
    alpha f hf = 0 ↔ Continuous f :=
  ⟨fun h => continuous_of_continuous_normalizedDiff f hf
    ((alpha_eq_zero_iff_continuous_normalizedDiff f hf).mp h) hline,
    alpha_eq_zero_of_continuous f hf⟩

/-- Corollary 3.8 of arXiv:2511.07636: a circle in the domain that separates antipodal points
makes the scale-invariant modulus detect continuity of every injection. -/
theorem corollary_3_8 {d : ℕ} (f : X → EuclideanSpace ℝ (Fin d))
    (hf : Function.Injective f) (ψ : C(Examples.Sphere 1, X))
    (hψ : ∀ x, ψ x ≠ ψ (-x)) : alpha f hf = 0 ↔ Continuous f := by
  constructor
  · intro hα
    apply (theorem_3_7 f hf ?_).mp hα
    rintro ⟨p, v, hline⟩
    have hφ := (alpha_eq_zero_iff_continuous_normalizedDiff f hf).mp hα
    let pair : C(Examples.Sphere 1, Conf₂ X) :=
      ⟨fun x => ⟨(ψ x, ψ (-x)), hψ x⟩,
        (ψ.continuous.prodMk (ψ.continuous.comp continuous_neg)).subtype_mk _⟩
    have hpair (x : Examples.Sphere 1) : pair (-x) = Conf₂.swap (pair x) := by
      apply Subtype.ext
      change (ψ (-x), ψ (-(-x))) = (ψ (-x), ψ x)
      rw [neg_neg]
    let g : Examples.Sphere 1 → Fin 1 → ℝ :=
      fun x _ => ⟪(normalizedDiff f hf (pair x) : EuclideanSpace ℝ (Fin d)), v⟫_ℝ
    have hg : Continuous g := continuous_pi fun _ =>
      ((AngSphere.continuous_coe.comp hφ).comp pair.continuous).inner continuous_const
    have hodd (x : Examples.Sphere 1) (i : Fin 1) : g (-x) i = -g x i := by
      change ⟪(normalizedDiff f hf (pair (-x)) : EuclideanSpace ℝ (Fin d)), v⟫_ℝ =
        -⟪(normalizedDiff f hf (pair x) : EuclideanSpace ℝ (Fin d)), v⟫_ℝ
      rw [hpair, normalizedDiff_swap, AngSphere.coe_neg, inner_neg_left]
    have hne (x : Examples.Sphere 1) : g x 0 ≠ 0 := by
      intro hz
      let u := normalizedDiff f hf (pair x)
      let S := Submodule.span ℝ {v}
      have ha : f (ψ x) - p ∈ S := (AffineSubspace.mem_mk').mp (hline (mem_range_self _))
      have hb : f (ψ (-x)) - p ∈ S :=
        (AffineSubspace.mem_mk').mp (hline (mem_range_self _))
      have hd : f (ψ x) - f (ψ (-x)) ∈ S := by
        convert S.sub_mem ha hb using 1
        abel
      have hu : (u : EuclideanSpace ℝ (Fin d)) ∈ S := S.smul_mem _ hd
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
      have hself : ⟪(u : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ =
          0 := by
        calc
          _ = ⟪(u : EuclideanSpace ℝ (Fin d)), c • v⟫_ℝ :=
            congrArg (inner ℝ (u : EuclideanSpace ℝ (Fin d))) hc.symm
          _ = c * ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ := by
            rw [real_inner_smul_right]
          _ = 0 := by
            change c * g x 0 = 0
            rw [hz, mul_zero]
      exact u.coe_ne_zero (inner_self_eq_zero.mp hself)
    have hco : CoindexGE (fun x : Examples.Sphere 1 => -x) 1 :=
      ⟨ContinuousMap.id _, fun _ => rfl⟩
    obtain ⟨x, hx⟩ := hco.exists_eq hg
    have hx₀ := congrFun hx 0
    rw [hodd x 0] at hx₀
    exact hne x (by linarith)
  · exact alpha_eq_zero_of_continuous f hf

private theorem norm_euclidean_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private theorem rayDirection_one_pos {a b : EuclideanSpace ℝ (Fin 1)} (h : b 0 < a 0) :
    rayDirection a b 0 = 1 := by
  simp only [rayDirection, PiLp.smul_apply, smul_eq_mul, norm_euclidean_one, PiLp.sub_apply]
  rw [abs_of_pos (sub_pos.mpr h), inv_mul_cancel₀ (sub_ne_zero.mpr h.ne')]

private theorem rayDirection_one_neg {a b : EuclideanSpace ℝ (Fin 1)} (h : a 0 < b 0) :
    rayDirection a b 0 = -1 := by
  simp only [rayDirection, PiLp.smul_apply, smul_eq_mul, norm_euclidean_one, PiLp.sub_apply]
  rw [abs_of_neg (sub_neg.mpr h), inv_neg, neg_mul,
    inv_mul_cancel₀ (sub_ne_zero.mpr h.ne)]

private theorem injective_one_coord {f : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hf : Function.Injective f) : Function.Injective (fun x => f x 0) := by
  intro x y h
  apply hf
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  simpa only [hi] using h

private theorem strictMono_or_strictAnti_of_continuous_normalizedDiff
    (f : ℝ → EuclideanSpace ℝ (Fin 1)) (hf : Function.Injective f)
    (hφ : Continuous (normalizedDiff f hf)) :
    StrictMono (fun x => f x 0) ∨ StrictAnti (fun x => f x 0) := by
  let H : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hconv : Convex ℝ H := by
    have h := convex_halfSpace_lt
      ((LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear) (0 : ℝ)
    simpa only [LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply, sub_lt_zero]
      using h
  let g : ℝ × ℝ → ℝ := fun p => rayDirection (f p.1) (f p.2) 0
  have hg : ContinuousOn g H := by
    let ι : H → Conf₂ ℝ := fun p => ⟨p.1, ne_of_lt p.property⟩
    have hι : Continuous ι := continuous_subtype_val.subtype_mk _
    have hv : Continuous (fun z : Conf₂ ℝ =>
        (normalizedDiff f hf z : EuclideanSpace ℝ (Fin 1))) :=
      (AngSphere.continuous_coe (E := EuclideanSpace ℝ (Fin 1))).comp hφ
    have he : Continuous (fun z : Conf₂ ℝ =>
        (normalizedDiff f hf z : EuclideanSpace ℝ (Fin 1)) 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp hv
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (he.comp hι).congr
    intro p
    change (normalizedDiff f hf (ι p) : EuclideanSpace ℝ (Fin 1)) 0 = g p.1
    rw [coe_normalizedDiff]
    rfl
  have hcoord := injective_one_coord hf
  have hmaps : MapsTo g H ({1, -1} : Set ℝ) := by
    intro p hp
    change rayDirection (f p.1) (f p.2) 0 ∈ ({1, -1} : Set ℝ)
    rcases lt_or_gt_of_ne (hcoord.ne (ne_of_lt hp)) with h | h
    · rw [rayDirection_one_neg h]
      simp
    · rw [rayDirection_one_pos h]
      simp
  have hconst {x y : ℝ} (hxy : x < y) : g (x, y) = g (0, 1) :=
    hconv.isPreconnected.constant_of_mapsTo ((finite_singleton (-1 : ℝ)).insert 1).isDiscrete
      hg hmaps hxy (show (0 : ℝ) < 1 from zero_lt_one)
  rcases lt_or_gt_of_ne (hcoord.ne (zero_ne_one : (0 : ℝ) ≠ 1)) with h | h
  · left
    intro x y hxy
    rcases lt_or_gt_of_ne (hcoord.ne hxy.ne) with hlt | hgt
    · exact hlt
    · have hc := hconst hxy
      change rayDirection (f x) (f y) 0 = rayDirection (f 0) (f 1) 0 at hc
      rw [rayDirection_one_pos hgt, rayDirection_one_neg h] at hc
      norm_num at hc
  · right
    intro x y hxy
    rcases lt_or_gt_of_ne (hcoord.ne hxy.ne) with hlt | hgt
    · have hc := hconst hxy
      change rayDirection (f x) (f y) 0 = rayDirection (f 0) (f 1) 0 at hc
      rw [rayDirection_one_neg hlt, rayDirection_one_pos h] at hc
      norm_num at hc
    · exact hgt

private theorem continuous_normalizedDiff_of_strictMono_or_strictAnti
    (f : ℝ → EuclideanSpace ℝ (Fin 1)) (hf : Function.Injective f)
    (hmono : StrictMono (fun x => f x 0) ∨ StrictAnti (fun x => f x 0)) :
    Continuous (normalizedDiff f hf) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc : ContinuousAt (fun _ : Conf₂ ℝ => normalizedDiff f hf z) z := continuousAt_const
  apply hc.congr_of_eventuallyEq
  rcases lt_or_gt_of_ne z.property with hz | hz
  · filter_upwards [(isOpen_lt continuous_subtype_val.fst
      continuous_subtype_val.snd).mem_nhds hz] with w hw
    apply AngSphere.ext
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change rayDirection (f w.1.1) (f w.1.2) 0 = rayDirection (f z.1.1) (f z.1.2) 0
    rcases hmono with h | h
    · rw [rayDirection_one_neg (h hw), rayDirection_one_neg (h hz)]
    · rw [rayDirection_one_pos (h hw), rayDirection_one_pos (h hz)]
  · filter_upwards [(isOpen_lt continuous_subtype_val.snd
      continuous_subtype_val.fst).mem_nhds hz] with w hw
    apply AngSphere.ext
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change rayDirection (f w.1.1) (f w.1.2) 0 = rayDirection (f z.1.1) (f z.1.2) 0
    rcases hmono with h | h
    · rw [rayDirection_one_pos (h hw), rayDirection_one_pos (h hz)]
    · rw [rayDirection_one_neg (h hw), rayDirection_one_neg (h hz)]

/-- Lemma 3.9 of arXiv:2511.07636: an injective real function has vanishing scale-invariant
modulus exactly when its coordinate function is strictly increasing or strictly decreasing. -/
theorem lemma_3_9 (f : ℝ → EuclideanSpace ℝ (Fin 1)) (hf : Function.Injective f) :
    alpha f hf = 0 ↔ StrictMono (fun x => f x 0) ∨ StrictAnti (fun x => f x 0) := by
  rw [alpha_eq_zero_iff_continuous_normalizedDiff]
  exact ⟨strictMono_or_strictAnti_of_continuous_normalizedDiff f hf,
    continuous_normalizedDiff_of_strictMono_or_strictAnti f hf⟩

end QuantifyingDiscontinuity
