module

public import TopComb.KTheory.MvN
public import TopComb.KTheory.Retract
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-!
# Homotopic families of projections are Murray–von Neumann equivalent

If `‖p - q‖ ≤ 1/2` for projections `p`, `q`, then `z = q p + (1 - q)(1 - p)` satisfies `z p = q z`
and `zᴴ z = 1 - (p - q)²`, which is invertible and commutes with `p`; the partial isometry
`v = z (zᴴ z)^{-1/2} p` (polar decomposition, by the continuous functional calculus) has
`vᴴ v = p` and `v vᴴ = q`, and depends continuously on `p`, `q`. Hence uniformly close families
of projections are Murray–von Neumann equivalent, and on a compact space homotopic families are
equivalent (the set of times `t` at which the slice is equivalent to the initial one is open and
closed in `[0, 1]`). With the rotation trick this identifies Murray–von Neumann equivalence with
stable homotopy: `P ⊕ 0` homotopic to `0 ⊕ Q` (Atiyah, *K-Theory*, §1.4; Blackadar, *K-Theory for
Operator Algebras*, §4).

* `TopComb.KTheory.Proj.mvnEquiv_of_norm_sub_le`: close families are equivalent;
* `TopComb.KTheory.Proj.Homotopic.mvnEquiv`: homotopic families on a compact space are
  equivalent;
* `TopComb.KTheory.Proj.StablyHomotopic`, `TopComb.KTheory.Proj.stablyHomotopic_iff_mvnEquiv`:
  stable homotopy, an equivalence relation on compact spaces.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Set Filter Topology
open scoped Matrix.Norms.L2Operator

variable {N M : ℕ}

/-- The function `t ↦ t^{-1/2}`. -/
def invSqrt (t : ℝ) : ℝ := (Real.sqrt t)⁻¹

theorem continuousOn_invSqrt : ContinuousOn invSqrt (Icc (1 / 2) 2) :=
  Real.continuous_sqrt.continuousOn.inv₀ fun t ht =>
    (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'

/-- The spectrum of `1 - d` for `‖d‖ ≤ 1/4`. -/
theorem spectrum_one_sub_subset {d : Mat N} (hd : ‖d‖ ≤ 1 / 4) :
    spectrum ℝ (1 - d) ⊆ Icc (1 / 2) 2 := by
  intro t ht
  have h1 : (1 : ℝ) - t ∈ spectrum ℝ (algebraMap ℝ (Mat N) 1 - (1 - d)) := by
    rw [← spectrum.singleton_sub_eq]
    exact ⟨1, rfl, t, ht, rfl⟩
  rw [map_one, sub_sub_cancel] at h1
  have h2 := (abs_le_norm_of_mem_spectrum h1).trans hd
  rw [abs_le] at h2
  constructor <;> linarith [h2.1, h2.2]

/-- The algebra of the polar decomposition. -/
theorem polar_conjTranspose_mul_self {p q : Mat N} (hp : p * p = p) (hq : q * q = q)
    (hpsa : pᴴ = p) (hqsa : qᴴ = q) :
    (q * p + (1 - q) * (1 - p))ᴴ * (q * p + (1 - q) * (1 - p)) = 1 - (p - q) * (p - q) := by
  have hq' : ∀ a : Mat N, a * q * q = a * q := fun a => by rw [Matrix.mul_assoc, hq]
  simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hpsa,
    hqsa]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, ← Matrix.mul_assoc, hp, hq, hq']
  abel

theorem polar_mul_left {p q : Mat N} (hp : p * p = p) (hq : q * q = q) :
    (q * p + (1 - q) * (1 - p)) * p = q * (q * p + (1 - q) * (1 - p)) := by
  have hp' : ∀ a : Mat N, a * p * p = a * p := fun a => by rw [Matrix.mul_assoc, hp]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, ← Matrix.mul_assoc, hp, hq, hp']
  abel

theorem commute_one_sub_sq {p q : Mat N} (hp : p * p = p) (hq : q * q = q) :
    Commute (1 - (p - q) * (p - q)) p := by
  have hp' : ∀ a : Mat N, a * p * p = a * p := fun a => by rw [Matrix.mul_assoc, hp]
  show _ * _ = _ * _
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc,
    hp, hq, hp']
  abel

/-- The partial isometry of the polar decomposition, `z (zᴴ z)^{-1/2} p` with
`z = q p + (1 - q)(1 - p)`. -/
def polarIso (p q : Mat N) : Mat N :=
  (q * p + (1 - q) * (1 - p)) * cfc invSqrt (1 - (p - q) * (p - q)) * p

theorem polarIso_spec {p q : Mat N} (hp : p * p = p) (hq : q * q = q) (hpsa : pᴴ = p)
    (hqsa : qᴴ = q) (h : ‖p - q‖ ≤ 1 / 2) :
    (polarIso p q)ᴴ * polarIso p q = p ∧ polarIso p q * (polarIso p q)ᴴ = q := by
  set z := q * p + (1 - q) * (1 - p) with hz
  set w := 1 - (p - q) * (p - q) with hw
  set s := cfc invSqrt w with hs
  have hd : ‖(p - q) * (p - q)‖ ≤ 1 / 4 :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (p - q)])
  have hspec := spectrum_one_sub_subset hd
  have hwsa : IsSelfAdjoint w := by
    show wᴴ = w
    rw [hw, ← polar_conjTranspose_mul_self hp hq hpsa hqsa, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hzz : zᴴ * z = w := polar_conjTranspose_mul_self hp hq hpsa hqsa
  have hssa : sᴴ = s := cfc_predicate invSqrt w
  have hsw : Commute s w := (Commute.refl w).cfc_real invSqrt
  have hsp : Commute s p := (commute_one_sub_sq hp hq).cfc_real invSqrt
  have hssw : s * s * w = 1 := by
    have hcont : ContinuousOn invSqrt (spectrum ℝ w) := continuousOn_invSqrt.mono hspec
    have e : s * s * w = cfc (fun t => invSqrt t * invSqrt t * t) w := by
      rw [cfc_mul (fun t => invSqrt t * invSqrt t) (fun t => t) w (hcont.mul hcont)
        continuousOn_id, cfc_id' ℝ w, cfc_mul invSqrt invSqrt w hcont hcont]
    rw [e, ← cfc_one ℝ w]
    refine cfc_congr fun t ht => ?_
    have ht' := hspec ht
    have h0 : 0 < t := by linarith [ht'.1]
    simp only [invSqrt, Pi.one_apply]
    rw [← mul_inv, Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  have hzs : z * (s * s * zᴴ) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, hzz, hssw]
  have hzp : z * p = q * z := polar_mul_left hp hq
  constructor
  · show (z * s * p)ᴴ * (z * s * p) = p
    rw [conjTranspose_mul, conjTranspose_mul, hssa, hpsa]
    have hsws : s * w * s = s * s * w := by
      rw [Matrix.mul_assoc, ← hsw.eq, ← Matrix.mul_assoc]
    calc p * (s * zᴴ) * (z * s * p) = p * (s * (zᴴ * z) * s) * p := by
          simp only [Matrix.mul_assoc]
      _ = p := by rw [hzz, hsws, hssw, Matrix.mul_one, hp]
  · show (z * s * p) * (z * s * p)ᴴ = q
    rw [conjTranspose_mul, conjTranspose_mul, hssa, hpsa]
    calc z * s * p * (p * (s * zᴴ)) = z * p * (s * s * zᴴ) := by
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (z * s) p p, hp, Matrix.mul_assoc z s p, hsp.eq]
          simp only [← Matrix.mul_assoc]
      _ = q := by rw [hzp, Matrix.mul_assoc, hzs, Matrix.mul_one]

namespace Proj

variable {X : Type*} [TopologicalSpace X]

/-- Two continuous families of projections with `‖P x - Q x‖ ≤ 1/2` everywhere are
Murray–von Neumann equivalent. -/
theorem mvnEquiv_of_norm_sub_le {P Q : Proj X N} (h : ∀ x, ‖P x - Q x‖ ≤ 1 / 2) :
    MvNEquiv P Q := by
  refine ⟨P.mul_self, Q.mul_self, fun x => polarIso (P x) (Q x), ?_,
    fun x => (polarIso_spec (P.mul_self x) (Q.mul_self x) (P.conjTranspose_eq x)
      (Q.conjTranspose_eq x) (h x)).1,
    fun x => (polarIso_spec (P.mul_self x) (Q.mul_self x) (P.conjTranspose_eq x)
      (Q.conjTranspose_eq x) (h x)).2⟩
  have hw : Continuous fun x => 1 - (P x - Q x) * (P x - Q x) := by
    have := P.continuous; have := Q.continuous; fun_prop
  have hs : Continuous fun x => cfc invSqrt (1 - (P x - Q x) * (P x - Q x)) := by
    refine Continuous.cfc' isCompact_Icc invSqrt hw (fun x => spectrum_one_sub_subset ?_)
      continuousOn_invSqrt fun x => ?_
    · exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (P x - Q x), h x])
    · show (1 - (P x - Q x) * (P x - Q x))ᴴ = _
      simp [conjTranspose_sub, P.conjTranspose_eq, Q.conjTranspose_eq]
  unfold polarIso
  have := P.continuous; have := Q.continuous
  fun_prop

/-- On a compact space, for each time `t` the slices of a homotopy at times near `t` are within
`1/2` of the slice at `t`. -/
theorem eventually_norm_slice_sub_le [CompactSpace X] (H : Proj (unitInterval × X) N)
    (t : unitInterval) : ∀ᶠ s in 𝓝 t, ∀ x, ‖H (s, x) - H (t, x)‖ ≤ 1 / 2 := by
  have hK := (isCompact_univ : IsCompact (univ : Set X))
  have := hK.eventually_forall_of_forall_eventually (x₀ := t)
    (P := fun s x => ‖H (s, x) - H (t, x)‖ < 1 / 2) fun y _ => by
      have hg : Continuous fun z : unitInterval × X => ‖H (z.1, z.2) - H (t, z.2)‖ := by
        have := H.continuous; fun_prop
      exact hg.continuousAt.eventually_lt continuousAt_const (by simp)
  exact this.mono fun s hs x => (hs x (mem_univ x)).le

/-- On a compact space, homotopic families of projections are Murray–von Neumann equivalent. -/
theorem Homotopic.mvnEquiv [CompactSpace X] {P Q : Proj X N} (h : P.Homotopic Q) :
    MvNEquiv P Q := by
  obtain ⟨H, h0, h1⟩ := h
  have key : ∀ t, ∀ᶠ s in 𝓝 t, MvNEquiv (H.slice t) (H.slice s) := fun t =>
    (eventually_norm_slice_sub_le H t).mono fun s hs =>
      mvnEquiv_of_norm_sub_le fun x => by rw [norm_sub_rev]; exact hs x
  let S : Set unitInterval := {t | MvNEquiv (H.slice 0) (H.slice t)}
  have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht => (key t).mono fun s hs =>
    MvNEquiv.trans ht hs
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff]
    exact isOpen_iff_mem_nhds.mpr fun t ht => (key t).mono fun s hs hs' =>
      ht (MvNEquiv.trans hs' hs.symm)
  have h0S : (0 : unitInterval) ∈ S := (H.slice 0).mvnEquiv_refl
  have h1S : (1 : unitInterval) ∈ S := by
    rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0S⟩]
    trivial
  exact ((h1S.congr_left fun x => h0 x).congr_right fun x => h1 x)

/-- Stable homotopy: `P ⊕ 0` is homotopic to `0 ⊕ Q` (both of size `N + M`). -/
def StablyHomotopic (P : Proj X N) (Q : Proj X M) : Prop :=
  (P.blockSum (Proj.zero X M)).Homotopic ((Proj.zero X N).blockSum Q)

/-- Murray–von Neumann equivalence implies stable homotopy (the rotation trick). -/
theorem MvNEquiv.stablyHomotopic {P : Proj X N} {Q : Proj X M} (h : MvNEquiv P Q) :
    StablyHomotopic P Q :=
  homotopic_blockSum_zero_of_mvnEquiv h

/-- On a compact space, stable homotopy is Murray–von Neumann equivalence. -/
theorem stablyHomotopic_iff_mvnEquiv [CompactSpace X] {P : Proj X N} {Q : Proj X M} :
    StablyHomotopic P Q ↔ MvNEquiv P Q :=
  ⟨fun h => (mvnEquiv_blockSum_zero P M).symm.trans
      (h.mvnEquiv.trans (mvnEquiv_zero_blockSum Q N)),
    fun h => MvNEquiv.stablyHomotopic h⟩

theorem StablyHomotopic.refl (P : Proj X N) : StablyHomotopic P P :=
  MvNEquiv.stablyHomotopic P.mvnEquiv_refl

theorem StablyHomotopic.symm [CompactSpace X] {P : Proj X N} {Q : Proj X M}
    (h : StablyHomotopic P Q) : StablyHomotopic Q P :=
  stablyHomotopic_iff_mvnEquiv.mpr (stablyHomotopic_iff_mvnEquiv.mp h).symm

theorem StablyHomotopic.trans [CompactSpace X] {L : ℕ} {P : Proj X N} {Q : Proj X M}
    {R : Proj X L} (h : StablyHomotopic P Q) (h' : StablyHomotopic Q R) :
    StablyHomotopic P R :=
  stablyHomotopic_iff_mvnEquiv.mpr
    ((stablyHomotopic_iff_mvnEquiv.mp h).trans (stablyHomotopic_iff_mvnEquiv.mp h'))

/-- Homotopic families are stably homotopic. -/
theorem Homotopic.stablyHomotopic [CompactSpace X] {P Q : Proj X N} (h : P.Homotopic Q) :
    StablyHomotopic P Q :=
  MvNEquiv.stablyHomotopic h.mvnEquiv

end Proj

end TopComb.KTheory
