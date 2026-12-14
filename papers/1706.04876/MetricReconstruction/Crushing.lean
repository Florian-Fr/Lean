module

public import TopComb.MetricThickening.Complex
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

/-!
# Crushings: Lemma B.1 of arXiv:1706.04876

A crushing from a metric space `X` onto a subset `A` (Hausmann) is a continuous map
`F : X × [0, 1] → X` with `F(x, 1) = x`, `F(x, 0) ∈ A`, `F(a, t) = a` for `a ∈ A`, and
`d(F(x, t'), F(y, t')) ≤ d(F(x, t), F(y, t))` for `t' ≤ t` (`Crushing`). It has bounded speed `c`
when `d(F(x, t), F(x, t')) ≤ c |t − t'|`. Lemma B.1: then the inclusions `VR^m(A; r) → VR^m(X; r)`
and `Č^m(A; r) → Č^m(X; r)` are homotopy equivalences, with homotopy inverse induced by
`f₀ = F(·, 0)`, and the homotopy `t ↦ f̃_t` induced by `f_t = F(·, t)`.

The construction works for any complexes `K_A` on `A` and `K_X` on `X` such that the inclusion,
every `f_t` and `f₀` send faces to faces (`crushingHomotopyEquiv`); the Vietoris–Rips and Čech
complexes of both conventions have this property because each `f_t` is `1`-Lipschitz.
-/

noncomputable section

open TopComb Topology
open scoped ContinuousMap

namespace MetricReconstruction

variable {X : Type*} [MetricSpace X]

/-- A crushing from `X` onto `A ⊆ X` (Hausmann). -/
structure Crushing (X : Type*) [MetricSpace X] (A : Set X) where
  /-- The map `F(x, t)`. -/
  toFun : X → unitInterval → X
  continuous_toFun : Continuous fun p : X × unitInterval => toFun p.1 p.2
  map_one : ∀ x, toFun x 1 = x
  map_zero_mem : ∀ x, toFun x 0 ∈ A
  map_mem : ∀ a ∈ A, ∀ t, toFun a t = a
  dist_le : ∀ x y : X, ∀ t t' : unitInterval, t' ≤ t →
    dist (toFun x t') (toFun y t') ≤ dist (toFun x t) (toFun y t)

namespace Crushing

variable {A : Set X} (F : Crushing X A)

/-- A crushing has bounded speed `c` if `d(F(x, t), F(x, t')) ≤ c |t − t'|`. -/
def BoundedSpeed (c : NNReal) : Prop :=
  ∀ x : X, ∀ t t' : unitInterval, dist (F.toFun x t) (F.toFun x t') ≤ c * |(t : ℝ) - t'|

/-- Each `f_t` is `1`-Lipschitz. -/
theorem dist_toFun_le (x y : X) (t : unitInterval) :
    dist (F.toFun x t) (F.toFun y t) ≤ dist x y := by
  have h := F.dist_le x y 1 t t.2.2
  rwa [F.map_one, F.map_one] at h

/-- The retraction `f₀ : X → A`. -/
def retraction (x : X) : A := ⟨F.toFun x 0, F.map_zero_mem x⟩

theorem retraction_val (a : A) : F.retraction a = a :=
  Subtype.ext (F.map_mem a a.2 0)

end Crushing

section Generic

variable {A : Set X} (F : Crushing X A) {c : NNReal} (hc : F.BoundedSpeed c)
  {S T : Type*} [SetLike S (Finset A)] [SetLike T (Finset X)] (KA : S) (KX : T)
  [DecidableEq X] [DecidableEq A]
  (hι : ∀ σ ∈ KA, σ.image Subtype.val ∈ KX)
  (hF : ∀ t : unitInterval, ∀ σ ∈ KX, σ.image (F.toFun · t) ∈ KX)
  (h₀ : ∀ σ ∈ KX, σ.image F.retraction ∈ KA)

omit [DecidableEq A] in
include hc in
/-- `(t, μ) ↦ f̃_t(μ)` is continuous: `d(f̃_t μ, f̃_{t'} μ') ≤ d(μ, μ') + c |t − t'|`. -/
theorem continuous_crushingMap :
    Continuous fun p : unitInterval × ComplexThickening KX =>
      ComplexThickening.map (F.toFun · p.1) (hF p.1) p.2 := by
  refine Metric.continuous_iff.mpr fun p ε hε => ?_
  refine ⟨ε / (c + 1), div_pos hε (by positivity), fun q hq => ?_⟩
  rw [Prod.dist_eq] at hq
  have h1 : dist q.2 p.2 < ε / (c + 1) := (le_max_right _ _).trans_lt hq
  have h2 : dist q.1 p.1 < ε / (c + 1) := (le_max_left _ _).trans_lt hq
  change dist (FiniteProbability.map (F.toFun · q.1) q.2.1)
    (FiniteProbability.map (F.toFun · p.1) p.2.1) < ε
  have hl : dist (FiniteProbability.map (F.toFun · q.1) q.2.1)
      (FiniteProbability.map (F.toFun · q.1) p.2.1) ≤ dist q.2 p.2 := by
    have hlip : LipschitzWith 1 (F.toFun · q.1) :=
      LipschitzWith.of_dist_le_mul fun x y => by simpa using F.dist_toFun_le x y q.1
    have := (FiniteProbability.lipschitzWith_map_of_lipschitzWith hlip).dist_le_mul q.2.1 p.2.1
    rwa [NNReal.coe_one, one_mul] at this
  have hs : dist (FiniteProbability.map (F.toFun · q.1) p.2.1)
      (FiniteProbability.map (F.toFun · p.1) p.2.1) ≤ c * dist q.1 p.1 := by
    refine (FiniteProbability.dist_map_map_le _ _ _).trans ?_
    calc p.2.1.linearExt (fun x => dist (F.toFun x q.1) (F.toFun x p.1))
        ≤ p.2.1.linearExt fun _ => (c : ℝ) * dist q.1 p.1 :=
          FiniteProbability.linearExt_mono _ fun x _ => by
            rw [Subtype.dist_eq, Real.dist_eq]; exact hc x q.1 p.1
      _ = c * dist q.1 p.1 := FiniteProbability.linearExt_const _ _
  have hc' : (c : ℝ) * dist q.1 p.1 ≤ c * (ε / (c + 1)) :=
    mul_le_mul_of_nonneg_left h2.le c.2
  calc _ ≤ dist q.2 p.2 + c * dist q.1 p.1 := (dist_triangle _ _ _).trans (add_le_add hl hs)
    _ < ε / (c + 1) + c * (ε / (c + 1)) := by linarith
    _ = ε := by field_simp; ring

omit [DecidableEq A] in
/-- The inclusion `K_A^m → K_X^m` induced by `A ⊆ X`. -/
def crushingInclusion : C(ComplexThickening KA, ComplexThickening KX) :=
  ⟨ComplexThickening.map Subtype.val hι,
    (ComplexThickening.lipschitzWith_map (c := 1) (LipschitzWith.of_dist_le_mul fun x y => by
      simp [Subtype.dist_eq]) hι).continuous⟩

omit [DecidableEq X] in
/-- The map `f̃₀ : K_X^m → K_A^m` induced by `f₀`. -/
def crushingRetraction : C(ComplexThickening KX, ComplexThickening KA) :=
  ⟨ComplexThickening.map F.retraction h₀,
    (ComplexThickening.lipschitzWith_map (c := 1) (LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul]; exact F.dist_toFun_le x y 0) h₀).continuous⟩

include hc in
/-- The inclusion `K_A^m → K_X^m` is a homotopy equivalence with homotopy inverse `f̃₀`, for a
crushing of bounded speed from `X` onto `A`, when the inclusion, every `f_t` and `f₀` send faces
to faces (the argument of Lemma B.1 of arXiv:1706.04876). -/
def crushingHomotopyEquiv : ComplexThickening KA ≃ₕ ComplexThickening KX :=
  { toFun := crushingInclusion KA KX hι
    invFun := crushingRetraction F KA KX h₀
    left_inv := by
      have h : (crushingRetraction F KA KX h₀).comp (crushingInclusion KA KX hι) =
          ContinuousMap.id _ := by
        ext μ : 1
        apply Subtype.ext
        change FiniteProbability.map F.retraction (FiniteProbability.map Subtype.val μ.1) = μ.1
        rw [FiniteProbability.map_map]
        have hid : F.retraction ∘ Subtype.val = (id : A → A) := funext F.retraction_val
        rw [hid, FiniteProbability.map_id]
      rw [h]
    right_inv := ⟨
      { toFun := fun p => ComplexThickening.map (F.toFun · p.1) (hF p.1) p.2
        continuous_toFun := continuous_crushingMap F hc KX hF
        map_zero_left := fun μ => Subtype.ext (by
          change FiniteProbability.map _ μ.1 =
            FiniteProbability.map Subtype.val (FiniteProbability.map F.retraction μ.1)
          rw [FiniteProbability.map_map]
          rfl)
        map_one_left := fun μ => Subtype.ext (by
          change FiniteProbability.map _ μ.1 = μ.1
          have hid : (F.toFun · 1) = (id : X → X) := funext F.map_one
          rw [hid, FiniteProbability.map_id]) }⟩ }

end Generic

section Faces

variable {Y : Type*} [MetricSpace Y] [DecidableEq Y] {g : X → Y}
  (hg : ∀ x y, dist (g x) (g y) ≤ dist x y) {r : ℝ} {σ : Finset X}

include hg

theorem image_mem_vietorisRipsLt_of_dist_le (hσ : σ ∈ vietorisRipsLt X r) :
    σ.image g ∈ vietorisRipsLt Y r := by
  refine ⟨hσ.1.image g, ?_⟩
  simp only [Finset.mem_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hg x y).trans_lt (hσ.2 x hx y hy)

theorem image_mem_vietorisRipsLe_of_dist_le (hσ : σ ∈ vietorisRipsLe X r) :
    σ.image g ∈ vietorisRipsLe Y r := by
  refine ⟨hσ.1.image g, ?_⟩
  simp only [Finset.mem_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hg x y).trans (hσ.2 x hx y hy)

theorem image_mem_cechLt_of_dist_le (hσ : σ ∈ cechLt X r) : σ.image g ∈ cechLt Y r := by
  obtain ⟨hne, z, hz⟩ := hσ
  refine ⟨hne.image g, g z, ?_⟩
  simp only [Finset.mem_image]
  rintro _ ⟨x, hx, rfl⟩
  exact Metric.mem_ball.mpr ((hg z x).trans_lt (Metric.mem_ball.mp (hz x hx)))

theorem image_mem_cechLe_of_dist_le (hσ : σ ∈ cechLe X r) : σ.image g ∈ cechLe Y r := by
  obtain ⟨hne, z, hz⟩ := hσ
  refine ⟨hne.image g, g z, ?_⟩
  simp only [Finset.mem_image]
  rintro _ ⟨x, hx, rfl⟩
  have hcont : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using hg x y).continuous
  exact map_mem_closure hcont (hz x hx) fun y hy =>
    Metric.mem_ball.mpr ((hg y x).trans_lt (Metric.mem_ball.mp hy))

end Faces

section LemmaB1

variable {A : Set X} (F : Crushing X A) {c : NNReal} (hc : F.BoundedSpeed c) (r : ℝ)

theorem Crushing.dist_retraction_le (x y : X) :
    dist (F.retraction x) (F.retraction y) ≤ dist x y :=
  F.dist_toFun_le x y 0

include hc

/-- **Lemma B.1** of arXiv:1706.04876 for `VR_<`: for a crushing of bounded speed from `X` onto
`A`, the inclusion `VR^m_<(A; r) → VR^m_<(X; r)` is a homotopy equivalence. -/
theorem lemma_B_1_vietorisRipsLt :
    ∃ e : ComplexThickening (vietorisRipsLt A r) ≃ₕ ComplexThickening (vietorisRipsLt X r),
      ∀ μ, (e.toFun μ).1 = FiniteProbability.map Subtype.val μ.1 := by
  classical
  exact ⟨crushingHomotopyEquiv F hc _ _
    (fun _ => image_mem_vietorisRipsLt_of_dist_le (g := Subtype.val) fun _ _ => le_rfl)
    (fun t _ => image_mem_vietorisRipsLt_of_dist_le fun x y => F.dist_toFun_le x y t)
    (fun _ => image_mem_vietorisRipsLt_of_dist_le F.dist_retraction_le), fun _ => rfl⟩

/-- **Lemma B.1** of arXiv:1706.04876 for `VR_≤`: for a crushing of bounded speed from `X` onto
`A`, the inclusion `VR^m_≤(A; r) → VR^m_≤(X; r)` is a homotopy equivalence. -/
theorem lemma_B_1_vietorisRipsLe :
    ∃ e : ComplexThickening (vietorisRipsLe A r) ≃ₕ ComplexThickening (vietorisRipsLe X r),
      ∀ μ, (e.toFun μ).1 = FiniteProbability.map Subtype.val μ.1 := by
  classical
  exact ⟨crushingHomotopyEquiv F hc _ _
    (fun _ => image_mem_vietorisRipsLe_of_dist_le (g := Subtype.val) fun _ _ => le_rfl)
    (fun t _ => image_mem_vietorisRipsLe_of_dist_le fun x y => F.dist_toFun_le x y t)
    (fun _ => image_mem_vietorisRipsLe_of_dist_le F.dist_retraction_le), fun _ => rfl⟩

/-- **Lemma B.1** of arXiv:1706.04876 for `Č_<`: for a crushing of bounded speed from `X` onto
`A`, the inclusion `Č^m_<(A; r) → Č^m_<(X; r)` is a homotopy equivalence. -/
theorem lemma_B_1_cechLt :
    ∃ e : ComplexThickening (cechLt A r) ≃ₕ ComplexThickening (cechLt X r),
      ∀ μ, (e.toFun μ).1 = FiniteProbability.map Subtype.val μ.1 := by
  classical
  exact ⟨crushingHomotopyEquiv F hc _ _
    (fun _ => image_mem_cechLt_of_dist_le (g := Subtype.val) fun _ _ => le_rfl)
    (fun t _ => image_mem_cechLt_of_dist_le fun x y => F.dist_toFun_le x y t)
    (fun _ => image_mem_cechLt_of_dist_le F.dist_retraction_le), fun _ => rfl⟩

/-- **Lemma B.1** of arXiv:1706.04876 for `Č_≤`: for a crushing of bounded speed from `X` onto
`A`, the inclusion `Č^m_≤(A; r) → Č^m_≤(X; r)` is a homotopy equivalence. -/
theorem lemma_B_1_cechLe :
    ∃ e : ComplexThickening (cechLe A r) ≃ₕ ComplexThickening (cechLe X r),
      ∀ μ, (e.toFun μ).1 = FiniteProbability.map Subtype.val μ.1 := by
  classical
  exact ⟨crushingHomotopyEquiv F hc _ _
    (fun _ => image_mem_cechLe_of_dist_le (g := Subtype.val) fun _ _ => le_rfl)
    (fun t _ => image_mem_cechLe_of_dist_le fun x y => F.dist_toFun_le x y t)
    (fun _ => image_mem_cechLe_of_dist_le F.dist_retraction_le), fun _ => rfl⟩

end LemmaB1

end MetricReconstruction
