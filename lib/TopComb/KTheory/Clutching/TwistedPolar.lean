module

public import TopComb.KTheory.Clutching.TwistedBasic

@[expose] public section

/-!
# Injective clutching functions over the sphere bundle

Atiyah, *K-Theory*, §2.6. An injective matrix `W` has the polar part `W (Wᴴ W)^{-1/2}`
(continuous functional calculus), an isometry with the same range. A family `W` over the sphere
bundle `S(V)` of a line bundle of injective maps into the range of a projection family `q` on `X`
of rank equal to the source dimension therefore defines clutching data `(1, q, W (Wᴴ W)^{-1/2})`
(`TopComb.KTheory.SMap`). Its class is unchanged along homotopies through such families.

* `TopComb.KTheory.polarPart`: the polar part `W (Wᴴ W)^{-1/2}`, an isometry
  (`polarPart_left`), continuous in families (`Continuous.polarPart`);
* `TopComb.KTheory.mul_conjTranspose_eq_of_trace`: an isometry into the range of a projection of
  the same rank is onto it;
* `TopComb.KTheory.isUnit_segment_polarPart`: the segment from `W` to its polar part consists of
  injective maps;
* `TopComb.KTheory.SMap`, `SMap.cls`, `SMap.cls_eq_of_homotopy`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Set Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

section LinearAlgebra

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem isUnit_conjTranspose_mul_self_of_isUnit_mul {L : Matrix ι κ ℂ} {M : Matrix κ ι ℂ}
    (h : IsUnit (L * M)) : IsUnit (Mᴴ * M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h ⊢
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [conjTranspose_mul_self_mulVec_eq_zero] at hMv
  exact h (Matrix.exists_mulVec_eq_zero_iff.1
    ⟨v, hv, by rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]⟩)

theorem spectrum_conjTranspose_mul_self_subset_Ioi' {W : Matrix κ ι ℂ}
    (hW : IsUnit (Wᴴ * W)) : spectrum ℝ (Wᴴ * W) ⊆ Ioi 0 := by
  intro t ht
  have ht' := ht
  rw [(isHermitian_conjTranspose_mul_self W).spectrum_real_eq_range_eigenvalues] at ht'
  obtain ⟨i, rfl⟩ := ht'
  refine lt_of_le_of_ne (eigenvalues_conjTranspose_mul_self_nonneg W i) fun h0 => ?_
  rw [← h0] at ht
  exact (spectrum.zero_mem_iff ℝ).mp ht hW

/-- The polar part `W (Wᴴ W)^{-1/2}` of a matrix. -/
def polarPart (W : Matrix κ ι ℂ) : Matrix κ ι ℂ := W * cfc invSqrt (Wᴴ * W)

theorem polarPart_left {W : Matrix κ ι ℂ} (hW : IsUnit (Wᴴ * W)) :
    (polarPart W)ᴴ * polarPart W = 1 := by
  set h := Wᴴ * W
  have hsa : IsSelfAdjoint h := isHermitian_conjTranspose_mul_self W
  have hspec := spectrum_conjTranspose_mul_self_subset_Ioi' hW
  have hssh : cfc invSqrt h * cfc invSqrt h * h = 1 := cfc_invSqrt_mul_self_mul hsa hspec
  have hssa : (cfc invSqrt h)ᴴ = cfc invSqrt h := cfc_predicate invSqrt h
  have hsh : Commute (cfc invSqrt h) h := (Commute.refl h).cfc_real invSqrt
  rw [polarPart, conjTranspose_mul, hssa, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ]
  change cfc invSqrt h * (h * cfc invSqrt h) = 1
  rw [← hsh.eq, ← Matrix.mul_assoc, hssh]

theorem polarPart_of_isometry {U : Matrix κ ι ℂ} (hU : Uᴴ * U = 1) : polarPart U = U := by
  rw [polarPart, hU, cfc_invSqrt_one, Matrix.mul_one]

theorem polarPart_mul_left {μ : Type*} [Fintype μ] {D : Matrix μ κ ℂ} {W : Matrix κ ι ℂ}
    (h : Dᴴ * D * W = W) : polarPart (D * W) = D * polarPart W := by
  have e : (D * W)ᴴ * (D * W) = Wᴴ * W := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, h]
  rw [polarPart, polarPart, e, Matrix.mul_assoc]

theorem mul_polarPart {q : Matrix κ κ ℂ} {W : Matrix κ ι ℂ} (h : q * W = W) :
    q * polarPart W = polarPart W := by
  rw [polarPart, ← Matrix.mul_assoc, h]

omit [DecidableEq ι] in
/-- **Rank**: a partial isometry from `p` into the range of a projection `q` with
`tr q = tr p` is onto the range of `q`. -/
theorem mul_conjTranspose_eq_of_trace {p : Matrix ι ι ℂ} {q : Matrix κ κ ℂ} {U : Matrix κ ι ℂ}
    (hp : p * p = p) (hq : q * q = q) (hqsa : qᴴ = q) (hU : Uᴴ * U = p) (hqU : q * U = U)
    (htr : q.trace = p.trace) : U * Uᴴ = q := by
  have hUp : U * p = U := mul_eq_of_conjTranspose_mul_self hU hp
  have hRq : U * Uᴴ * q = U * Uᴴ := by
    rw [Matrix.mul_assoc, ← hqsa, ← conjTranspose_mul, hqU]
  have hqR : q * (U * Uᴴ) = U * Uᴴ := by rw [← Matrix.mul_assoc, hqU]
  have hRR : U * Uᴴ * (U * Uᴴ) = U * Uᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, ← Matrix.mul_assoc, hUp]
  have hD : (q - U * Uᴴ)ᴴ * (q - U * Uᴴ) = q - U * Uᴴ := by
    rw [conjTranspose_sub, hqsa, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, hq, hqR, hRq, hRR]
    abel
  have htr0 : ((q - U * Uᴴ)ᴴ * (q - U * Uᴴ)).trace = 0 := by
    rw [hD, trace_sub, trace_mul_comm, hU, htr, sub_self]
  exact (sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp htr0)).symm

/-- The segment from an injective matrix to its polar part consists of injective matrices. -/
theorem isUnit_segment_polarPart {W : Matrix κ ι ℂ} (hW : IsUnit (Wᴴ * W)) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsUnit ((((1 - t : ℝ) : ℂ) • W + (t : ℂ) • polarPart W)ᴴ *
      (((1 - t : ℝ) : ℂ) • W + (t : ℂ) • polarPart W)) := by
  refine isUnit_conjTranspose_mul_self_of_isUnit_mul (L := (polarPart W)ᴴ) ?_
  set h := Wᴴ * W
  have hsa : IsSelfAdjoint h := isHermitian_conjTranspose_mul_self W
  have hspec := spectrum_conjTranspose_mul_self_subset_Ioi' hW
  have hssa : (cfc invSqrt h)ᴴ = cfc invSqrt h := cfc_predicate invSqrt h
  have hcont : ContinuousOn invSqrt (spectrum ℝ h) :=
    (Real.continuous_sqrt.continuousOn.inv₀ fun _ ht => (Real.sqrt_pos.mpr ht).ne').mono hspec
  have e : (polarPart W)ᴴ * (((1 - t : ℝ) : ℂ) • W + (t : ℂ) • polarPart W) =
      cfc (fun x => (1 - t) * (invSqrt x * x) + t) h := by
    rw [cfc_add (a := h) (fun x => (1 - t) * (invSqrt x * x)) (fun _ => t)
        ((continuousOn_const.mul (hcont.mul continuousOn_id))) continuousOn_const,
      cfc_const_mul (1 - t) (fun x => invSqrt x * x) h (hcont.mul continuousOn_id),
      cfc_mul invSqrt (fun x => x) h hcont continuousOn_id,
      cfc_id' ℝ h, cfc_const t h, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      polarPart_left hW, polarPart, conjTranspose_mul, hssa, Matrix.mul_assoc,
      Algebra.algebraMap_eq_smul_one]
    rw [← Complex.coe_smul, ← Complex.coe_smul]
  rw [e]
  refine isUnit_cfc _ _ (continuousOn_const.mul (hcont.mul continuousOn_id) |>.add
    continuousOn_const) hsa fun x hx => ?_
  have hx0 : 0 < x := hspec hx
  have hix : 0 < invSqrt x * x := mul_pos (inv_pos.2 (Real.sqrt_pos.2 hx0)) hx0
  rcases eq_or_lt_of_le ht₀ with h0 | h0
  · subst h0; simpa using hix.ne'
  · have : 0 ≤ (1 - t) * (invSqrt x * x) := mul_nonneg (by linarith) hix.le
    linarith

theorem continuous_polarPart {Z : Type*} [TopologicalSpace Z] {W : Z → Matrix κ ι ℂ}
    (hW : Continuous W) (hu : ∀ z, IsUnit ((W z)ᴴ * W z)) :
    Continuous fun z => polarPart (W z) := by
  refine hW.matrix_mul ?_
  refine Continuous.cfc_of_mem_nhdsSet invSqrt (s := Ioi 0) ?_
    (hW.matrix_conjTranspose.matrix_mul hW) (fun z => isHermitian_conjTranspose_mul_self _)
    (Real.continuous_sqrt.continuousOn.inv₀ fun _ ht => (Real.sqrt_pos.mpr ht).ne')
  exact isOpen_Ioi.mem_nhdsSet.mpr (iUnion_subset fun z =>
    spectrum_conjTranspose_mul_self_subset_Ioi' (hu z))

theorem isUnit_gram_iff {G : Matrix κ ι ℂ} : IsUnit (Gᴴ * G) ↔ ∀ w, G *ᵥ w = 0 → w = 0 := by
  constructor
  · intro h w hw
    have : (Gᴴ * G) *ᵥ w = (Gᴴ * G) *ᵥ 0 := by
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero, Matrix.mulVec_zero]
    exact Matrix.mulVec_injective_iff_isUnit.2 h this
  · intro h
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [conjTranspose_mul_self_mulVec_eq_zero] at hMv
    exact hv (h v hMv)

theorem isUnit_gram_mul {μ : Type*} [Fintype μ] [DecidableEq μ] {G : Matrix κ ι ℂ}
    {H : Matrix ι μ ℂ} (hG : IsUnit (Gᴴ * G)) (hH : IsUnit (Hᴴ * H)) :
    IsUnit ((G * H)ᴴ * (G * H)) := by
  rw [isUnit_gram_iff] at hG hH ⊢
  intro w hw
  rw [← Matrix.mulVec_mulVec] at hw
  exact hH w (hG _ hw)

/-- If `Wᴴ W` commutes with `p` and `q (W p) = W p`, then also `q (polarPart W p) = polarPart W p`.
-/
theorem mul_polarPart_mul {q : Matrix κ κ ℂ} {W : Matrix κ ι ℂ} {p : Matrix ι ι ℂ}
    (hc : Commute (Wᴴ * W) p) (h : q * (W * p) = W * p) :
    q * (polarPart W * p) = polarPart W * p := by
  have e : polarPart W * p = W * p * cfc invSqrt (Wᴴ * W) := by
    rw [polarPart, Matrix.mul_assoc, (hc.cfc_real invSqrt).eq, Matrix.mul_assoc]
  rw [e, ← Matrix.mul_assoc, h]

end LinearAlgebra

variable {X : Type} [TopologicalSpace X] {N : ℕ}

namespace SIso

variable {P : Proj X N} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Clutching data with the same projections and clutching functions have the same class. -/
theorem cls_congr (L L' : SIso P ι κ) (hp : ∀ x, L.p x = L'.p x) (hq : ∀ x, L.q x = L'.q x)
    (hU : ∀ s, L.U s = L'.U s) : L.cls = L'.cls :=
  cls_eq_of_iso L L' L.p L.q (fun x => by rw [L.p_conjTranspose, L.p_mul_self])
    (fun x => by rw [L.p_conjTranspose, L.p_mul_self, hp])
    (fun x => by rw [L.q_conjTranspose, L.q_mul_self])
    (fun x => by rw [L.q_conjTranspose, L.q_mul_self, hq])
    fun s => by rw [← hU, L.U_mul_p, L.q_mul_U]

end SIso

/-- Injective clutching data over the sphere bundle: a projection family `q` on `X` and a
family `W` of injective maps `ℂ^ι → range q` over `S(V)`, with `rank q = |ι|`. -/
structure SMap (P : Proj X N) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] where
  /-- The target projection family. -/
  q : C(X, Matrix κ κ ℂ)
  /-- The clutching function. -/
  W : C(P.sphereBundle, Matrix κ ι ℂ)
  q_mul_self : ∀ x, q x * q x = q x
  q_conjTranspose : ∀ x, (q x)ᴴ = q x
  q_mul_W : ∀ s, q s.1.1 * W s = W s
  isUnit : ∀ s, IsUnit ((W s)ᴴ * W s)
  trace_q : ∀ x, (q x).trace = Fintype.card ι

namespace SMap

variable {P : Proj X N} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The clutching data `(1, q, W (Wᴴ W)^{-1/2})`. -/
def toSIso (A : SMap P ι κ) : SIso P ι κ where
  p := 1
  q := A.q
  U := ⟨fun s => polarPart (A.W s), continuous_polarPart A.W.continuous A.isUnit⟩
  p_mul_self _ := Matrix.mul_one 1
  p_conjTranspose _ := conjTranspose_one
  q_mul_self := A.q_mul_self
  q_conjTranspose := A.q_conjTranspose
  U_left s := polarPart_left (A.isUnit s)
  U_right s := mul_conjTranspose_eq_of_trace (Matrix.mul_one 1) (A.q_mul_self _)
    (A.q_conjTranspose _) (polarPart_left (A.isUnit s)) (mul_polarPart (A.q_mul_W s))
    (by rw [A.trace_q, trace_one])

/-- The class of injective clutching data. -/
def cls (A : SMap P ι κ) : KRel P.discBundle P.discRel := A.toSIso.cls

/-- Injective clutching data from clutching data with trivial source. -/
def ofSIso (hP : P.IsLine) (L : SIso P ι κ) (hL : ∀ x, L.p x = 1) : SMap P ι κ where
  q := L.q
  W := L.U
  q_mul_self := L.q_mul_self
  q_conjTranspose := L.q_conjTranspose
  q_mul_W := L.q_mul_U
  isUnit s := by rw [L.U_left, hL]; exact isUnit_one
  trace_q x := by
    obtain ⟨s, rfl⟩ := Proj.exists_sphere_mk hP x
    rw [← L.U_right, trace_mul_comm, L.U_left, hL, trace_one]

theorem cls_ofSIso (hP : P.IsLine) (L : SIso P ι κ) (hL : ∀ x, L.p x = 1) :
    (ofSIso hP L hL).cls = L.cls :=
  SIso.cls_congr _ _ (fun x => (hL x).symm) (fun _ => rfl) fun s =>
    polarPart_of_isometry (show (L.U s)ᴴ * L.U s = 1 by rw [L.U_left, hL])

variable [CompactSpace X] [T2Space X]

/-- **Homotopy invariance** of the class of injective clutching data. -/
theorem cls_eq_of_homotopy (hP : P.IsLine) (A B : SMap P ι κ) (hq : ∀ x, A.q x = B.q x)
    (H : C(unitInterval × P.sphereBundle, Matrix κ ι ℂ)) (h0 : ∀ s, H (0, s) = A.W s)
    (h1 : ∀ s, H (1, s) = B.W s) (hHq : ∀ t s, A.q s.1.1 * H (t, s) = H (t, s))
    (hHu : ∀ t s, IsUnit ((H (t, s))ᴴ * H (t, s))) : A.cls = B.cls :=
  SIso.cls_eq_of_homotopy hP A.toSIso B.toSIso (fun _ => rfl) hq
    ⟨fun r => polarPart (H r), continuous_polarPart H.continuous fun r => hHu r.1 r.2⟩
    (fun s => by change polarPart (H (0, s)) = polarPart (A.W s); rw [h0])
    (fun s => by change polarPart (H (1, s)) = polarPart (B.W s); rw [h1])
    (fun t s => polarPart_left (hHu t s))
    (fun t s => mul_conjTranspose_eq_of_trace (Matrix.mul_one 1) (A.q_mul_self _)
      (A.q_conjTranspose _) (polarPart_left (hHu t s)) (mul_polarPart (hHq t s))
      (by rw [show A.toSIso.q s.1.1 = A.q s.1.1 from rfl, A.trace_q, trace_one]))

/-- Injective clutching data joined by a segment of injective maps have the same class. -/
theorem cls_eq_of_segment (hP : P.IsLine) (A B : SMap P ι κ) (hq : ∀ x, A.q x = B.q x)
    (hu : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ s, IsUnit
      ((((1 - t : ℝ) : ℂ) • A.W s + (t : ℂ) • B.W s)ᴴ *
        (((1 - t : ℝ) : ℂ) • A.W s + (t : ℂ) • B.W s))) : A.cls = B.cls := by
  refine cls_eq_of_homotopy hP A B hq
    ⟨fun r => (((1 - r.1 : ℝ) : ℂ) • A.W r.2 + ((r.1 : ℝ) : ℂ) • B.W r.2), by fun_prop⟩
    (fun s => ?_) (fun s => ?_) (fun t s => ?_) (fun t s => hu t t.2.1 t.2.2 s)
  · simp
  · simp
  · change A.q s.1.1 * (((1 - t : ℝ) : ℂ) • A.W s + ((t : ℝ) : ℂ) • B.W s) = _
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, A.q_mul_W, hq, B.q_mul_W]
    rfl

/-- Injective clutching data has the class of its polar part. -/
theorem cls_eq_polar (hP : P.IsLine) (A B : SMap P ι κ) (hq : ∀ x, A.q x = B.q x)
    (hB : ∀ s, B.W s = polarPart (A.W s)) : A.cls = B.cls :=
  cls_eq_of_segment hP A B hq fun t ht₀ ht₁ s => by
    rw [hB]; exact isUnit_segment_polarPart (A.isUnit s) ht₀ ht₁

/-- Right multiplication by an invertible family on `X` does not change the class. -/
theorem cls_mul_right (hP : P.IsLine) (A B : SMap P ι κ) (hq : ∀ x, A.q x = B.q x)
    (σ : C(X, Matrix ι ι ℂ)) (hσ : ∀ x, IsUnit (σ x)) (hB : ∀ s, B.W s = A.W s * σ s.1.1) :
    A.cls = B.cls := by
  have hσσ : ∀ x, IsUnit ((σ x)ᴴ * σ x) := fun x => by
    rw [← Matrix.star_eq_conjTranspose]; exact (hσ x).star.mul (hσ x)
  set u : C(X, Matrix ι ι ℂ) := ⟨fun x => polarPart (σ x), continuous_polarPart σ.continuous hσσ⟩
  have hu1 : ∀ x, (u x)ᴴ * u x = 1 := fun x => polarPart_left (hσσ x)
  have hu2 : ∀ x, u x * (u x)ᴴ = 1 := fun x => mul_eq_one_comm.mp (hu1 x)
  have huu : ∀ x, IsUnit ((u x)ᴴ * u x) := fun x => by rw [hu1]; exact isUnit_one
  let C1 : SMap P ι κ :=
    { q := A.q
      W := ⟨fun s => A.W s * u s.1.1, A.W.continuous.matrix_mul
        (u.continuous.comp P.sphereProj.continuous)⟩
      q_mul_self := A.q_mul_self
      q_conjTranspose := A.q_conjTranspose
      q_mul_W := fun s => by
        change A.q s.1.1 * (A.W s * u s.1.1) = _; rw [← Matrix.mul_assoc, A.q_mul_W]; rfl
      isUnit := fun s => isUnit_gram_mul (A.isUnit s) (huu _)
      trace_q := A.trace_q }
  let C2 : SMap P ι κ :=
    { q := A.q
      W := ⟨fun s => polarPart (A.W s) * u s.1.1, (continuous_polarPart A.W.continuous
        A.isUnit).matrix_mul (u.continuous.comp P.sphereProj.continuous)⟩
      q_mul_self := A.q_mul_self
      q_conjTranspose := A.q_conjTranspose
      q_mul_W := fun s => by
        change A.q s.1.1 * (polarPart (A.W s) * u s.1.1) = _
        rw [← Matrix.mul_assoc, mul_polarPart (A.q_mul_W s)]; rfl
      isUnit := fun s => isUnit_gram_mul (by rw [polarPart_left (A.isUnit s)]; exact isUnit_one)
        (huu _)
      trace_q := A.trace_q }
  have e1 : B.cls = C1.cls := by
    refine cls_eq_of_segment hP B C1 (fun x => (hq x).symm) fun t ht₀ ht₁ s => ?_
    have e : ((1 - t : ℝ) : ℂ) • B.W s + (t : ℂ) • C1.W s =
        A.W s * (((1 - t : ℝ) : ℂ) • σ s.1.1 + (t : ℂ) • polarPart (σ s.1.1)) := by
      rw [hB, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]; rfl
    rw [e]
    exact isUnit_gram_mul (A.isUnit s) (isUnit_segment_polarPart (hσσ _) ht₀ ht₁)
  have e2 : C1.cls = C2.cls := by
    refine cls_eq_of_segment hP C1 C2 (fun _ => rfl) fun t ht₀ ht₁ s => ?_
    have e : ((1 - t : ℝ) : ℂ) • C1.W s + (t : ℂ) • C2.W s =
        (((1 - t : ℝ) : ℂ) • A.W s + (t : ℂ) • polarPart (A.W s)) * u s.1.1 := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]; rfl
    rw [e]
    exact isUnit_gram_mul (isUnit_segment_polarPart (A.isUnit s) ht₀ ht₁) (huu _)
  have e3 : A.cls = C2.cls := by
    refine SIso.cls_eq_of_iso A.toSIso C2.toSIso
      ⟨fun x => (u x)ᴴ, u.continuous.matrix_conjTranspose⟩ A.q (fun x => ?_) (fun x => ?_)
      (fun x => by rw [A.q_conjTranspose, A.q_mul_self]; rfl)
      (fun x => by rw [A.q_conjTranspose, A.q_mul_self]; rfl) (fun s => ?_)
    · change (u x)ᴴᴴ * (u x)ᴴ = 1; rw [conjTranspose_conjTranspose, hu2]
    · change (u x)ᴴ * (u x)ᴴᴴ = 1; rw [conjTranspose_conjTranspose, hu1]
    · change polarPart (polarPart (A.W s) * u s.1.1) * (u s.1.1)ᴴ =
        A.q s.1.1 * polarPart (A.W s)
      have hiso : (polarPart (A.W s) * u s.1.1)ᴴ * (polarPart (A.W s) * u s.1.1) = 1 := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (polarPart (A.W s))ᴴ,
          polarPart_left (A.isUnit s), Matrix.one_mul, hu1]
      rw [polarPart_of_isometry hiso, Matrix.mul_assoc, hu2, Matrix.mul_one,
        mul_polarPart (A.q_mul_W s)]
  rw [e3, e1, e2]

omit [CompactSpace X] [T2Space X] in
/-- Padding the target by a zero block does not change the class. -/
theorem cls_pad {μ : Type} [Fintype μ] (A : SMap P ι κ) (B : SMap P ι (κ ⊕ μ))
    (hq : ∀ x, B.q x = fromBlocks (A.q x) 0 0 0) (hW : ∀ s, B.W s = fromRows (A.W s) 0) :
    A.cls = B.cls := by
  refine SIso.cls_eq_of_iso A.toSIso B.toSIso 1
    ⟨fun x => fromRows (A.q x) 0, by
      refine continuous_pi fun i => ?_
      rcases i with i | i
      · exact (continuous_apply i).comp A.q.continuous
      · exact continuous_const⟩
    (fun x => by change (1 : Matrix ι ι ℂ)ᴴ * 1 = 1; simp)
    (fun x => by change (1 : Matrix ι ι ℂ) * 1ᴴ = 1; simp) (fun x => ?_)
    (fun x => ?_) (fun s => ?_)
  · change (fromRows (A.q x) 0)ᴴ * fromRows (A.q x) 0 = A.q x
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      A.q_conjTranspose, A.q_mul_self]
    simp
  · change fromRows (A.q x) 0 * (fromRows (A.q x) 0)ᴴ = B.q x
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols,
      A.q_conjTranspose, A.q_mul_self, hq]
    simp
  · change polarPart (B.W s) * (1 : C(X, Matrix ι ι ℂ)) s.1.1 =
      fromRows (A.q s.1.1) 0 * polarPart (A.W s)
    have e : (B.W s)ᴴ * B.W s = (A.W s)ᴴ * A.W s := by
      rw [hW, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
      simp
    have hB' : polarPart (B.W s) = fromRows (polarPart (A.W s)) 0 := by
      unfold polarPart; rw [e, hW, fromRows_mul, Matrix.zero_mul]
    rw [ContinuousMap.one_apply, Matrix.mul_one, hB', fromRows_mul,
      mul_polarPart (A.q_mul_W s), Matrix.zero_mul]

omit [CompactSpace X] [T2Space X] in
/-- Padding the target by a zero block. -/
def pad (A : SMap P ι κ) (μ : Type) [Fintype μ] : SMap P ι (κ ⊕ μ) where
  q := ⟨fun x => fromBlocks (A.q x) 0 0 0, Continuous.matrix_fromBlocks A.q.continuous
    continuous_const continuous_const continuous_const⟩
  W := ⟨fun s => fromRows (A.W s) 0, continuous_fromRows A.W.continuous continuous_const⟩
  q_mul_self x := by
    change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply, A.q_mul_self]; simp
  q_conjTranspose x := by
    change (fromBlocks _ _ _ _)ᴴ = fromBlocks _ _ _ _
    rw [fromBlocks_conjTranspose, A.q_conjTranspose]; simp
  q_mul_W s := by
    change fromBlocks _ _ _ _ * fromRows _ _ = fromRows _ _
    rw [fromBlocks_mul_fromRows, A.q_mul_W]; simp
  isUnit s := by
    change IsUnit ((fromRows _ _)ᴴ * fromRows _ _)
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simpa using A.isUnit s
  trace_q x := by
    change (fromBlocks _ _ _ _).trace = _
    simp [Matrix.trace, Fintype.sum_sum_type, ← A.trace_q x]

omit [CompactSpace X] [T2Space X] in
theorem cls_pad_eq (A : SMap P ι κ) (μ : Type) [Fintype μ] : A.cls = (A.pad μ).cls :=
  cls_pad A _ (fun _ => rfl) fun _ => rfl

end SMap

end TopComb.KTheory
