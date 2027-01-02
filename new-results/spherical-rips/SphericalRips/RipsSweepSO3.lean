import SphericalRips.RipsSweepOp
import SphericalRips.RipsModelHomCircle
import SphericalRips.RipsModelHomMV
import SphericalRips.RipsAttHomPair
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# The sweep of a section disk of `SO(3) → S²`

Let `K ⊆ G = SO(3)` be the rotations about the pole `e₀`, acting on `G` by left multiplication
(`SphericalRips.Sweep.actG`). The map `g ↦ g⁻¹ e₀` identifies `K \ G` with `S²`, and `K` is the
fibre over `e₀`. This module builds a disk `σ : (D², S¹) → (G, K)` transverse to the fibres
(`SphericalRips.Sweep.sec`): for `d = a + i b` in the closed unit disk and `c = √(1 - |d|²)`,
`σ(d)` is the rotation of the unit quaternion `(a, b, c, 0)`, so that

* the first row of `σ(d)`, that is `σ(d)⁻¹ e₀`, is `(1 - 2c², 2bc, 2ac)`, which takes every value
  of `S² \ {e₀}` exactly once on the open disk (`SphericalRips.Sweep.injOn_psi`,
  `SphericalRips.Sweep.exists_psi_eq`);
* on the boundary circle `σ(u) = rotAbout (u²)` lies in `K` and winds twice around it
  (`SphericalRips.Sweep.sec_boundary`).

Hence `Ψ : D² × K → G`, `(d, k) ↦ k σ(d)`, attaches `D² × K` to `K` along `S¹ × K`
(`SphericalRips.Sweep.isAttachment_psi`), and by excision
`Ψ_* : H₃(D² × K, S¹ × K) ≅ H₃(G, K)`. The relative cross product `w × [K]` of the generators of
`H₂(D², S¹)` and `H₁(K)` generates `H₃(D² × K, S¹ × K) ≅ H₁(K) ≅ ℤ`, because the relative
Künneth map is a split monomorphism. Since `Ψ = act ∘ (σ × id)`, the relative sweep of
`y₂ = σ_* w` is `Ψ_*(w × [K])`:

* `SphericalRips.Sweep.span_sweepRel_yTwo`: **the relative sweep of `y₂` generates
  `H₃(SO(3), K) ≅ H₃(SO(3)) ≅ ℤ`**, the degree-one sweep of `SO(3)`, a step of an elementary
  proof of `prop:sweep` (not the manuscript's, which uses the Borel construction and the Serre
  spectral sequence);
* `SphericalRips.Sweep.genG`, `SphericalRips.Sweep.eq_zsmul_genG`: the corresponding generator of
  `H₃(SO(3))`;
* `SphericalRips.Sweep.exists_δ_yTwo_eq_two_smul`: the boundary of `y₂` in `H₁(K)` is divisible by
  two, since the boundary loop `u ↦ rotAbout (u²)` factors through the squaring map of the circle.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set Matrix MonoidalCategory
open SphericalRips.ModelHom
open SphericalRips.AttHom (IsDiskGauge Disk sphereIn diskSet IsAttachment
  isIso_singularHomologyMap_attach)

namespace SphericalRips.Sweep

/-! ### The rotations about the pole as a circle -/

/-- The rotations about the pole form a circle, `S¹ ≃ₜ K`. -/
def kHomeo : Circle ≃ₜ K :=
  continuous_toK.homeoOfEquivCompactToT2 (f := circleEquivK.toEquiv)

theorem kHomeo_apply (z : Circle) : ((kHomeo z : K) : SO3) = rotAbout z := rfl

/-- `H₁(K) ≅ ℤ`. -/
def kEquiv : HS (TopCat.of K) 1 ≃ₗ[ℤ] ℤ :=
  ((hsIso kHomeo 1).symm ≪≫ Circle.singularHomologyOneIso Rz).toLinearEquiv

/-- **The class `[K] ∈ H₁(K)`** of the circle of rotations about the pole, a generator. -/
def kClass : HS (TopCat.of K) 1 := kEquiv.symm 1

theorem span_kClass : Submodule.span ℤ {kClass} = ⊤ :=
  kEquiv.span_singleton_eq_top_iff_isUnit.2 (by simp [kClass])

theorem isZero_K {j : ℕ} (hj : 2 ≤ j) : IsZero (HS (TopCat.of K) j) :=
  (hasSphereHomology_circle.isZero j (by omega) (by omega)).of_iso (hsIso kHomeo j).symm

/-- The action of `K` on `SO(3)` by left multiplication, `(g, k) ↦ k g`. -/
def actG : C(SO3 × K, SO3) := ⟨fun p ↦ (p.2 : SO3) * p.1, by fun_prop⟩

theorem mapsTo_actG : Set.MapsTo actG (Prod.fst ⁻¹' (K : Set SO3)) (K : Set SO3) :=
  fun p hp ↦ K.mul_mem p.2.2 hp

/-! ### The unit disk of `ℂ` -/

/-- The norm of `ℂ`, the gauge of the unit disk. -/
def normC : ℂ → ℝ := fun z ↦ ‖z‖

theorem isDiskGauge_normC : IsDiskGauge normC where
  continuous := continuous_norm
  smul {t} ht v := by simp [normC, abs_of_nonneg ht]
  pos hv := norm_pos_iff.2 hv

/-- The closed unit disk `D²`. -/
abbrev D2 : Type := Disk normC

/-- Its boundary circle `S¹`. -/
abbrev S1 : Set D2 := sphereIn normC

theorem mem_S1 (z : D2) : z ∈ S1 ↔ ‖z.1‖ = 1 := Iff.rfl

theorem norm_le_one (z : D2) : ‖z.1‖ ≤ 1 := z.2

theorem normSq_le_one (z : D2) : Complex.normSq z.1 ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_le_one z, norm_nonneg z.1]

instance : CompactSpace D2 := by
  refine isCompact_iff_compactSpace.1 ?_
  convert isCompact_closedBall (0 : ℂ) 1 using 1
  ext z
  simp [diskSet, normC]

/-! ### The section disk -/

/-- The rotation matrix of the unit quaternion `(a, b, c, 0)`. -/
def secMat (a b c : ℝ) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ :=
  !![1 - 2 * c ^ 2, 2 * b * c, 2 * a * c; 2 * b * c, 1 - 2 * b ^ 2, -(2 * a * b);
    -(2 * a * c), 2 * a * b, 1 - 2 * b ^ 2 - 2 * c ^ 2]

theorem secMat_mem {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    secMat a b c ∈ specialOrthogonalGroup (Fin (1 + 2)) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [secMat, Matrix.mul_apply, Fin.sum_univ_succ]
    · linear_combination 4 * c ^ 2 * h
    · linear_combination (-4 * b * c) * h
    · ring
    · linear_combination (-4 * b * c) * h
    · linear_combination 4 * b ^ 2 * h
    · ring
    · ring
    · ring
    · linear_combination 4 * (b ^ 2 + c ^ 2) * h
  · simp [secMat, Matrix.det_fin_three]
    linear_combination 4 * (b ^ 2 + c ^ 2) * h

/-- The height `c = √(1 - |d|²)` over the disk. -/
def cOf (z : ℂ) : ℝ := Real.sqrt (1 - Complex.normSq z)

theorem cOf_nonneg (z : ℂ) : 0 ≤ cOf z := Real.sqrt_nonneg _

theorem cOf_sq (z : D2) : cOf z.1 ^ 2 = 1 - Complex.normSq z.1 :=
  Real.sq_sqrt (by linarith [normSq_le_one z])

theorem sum_sq_cOf (z : D2) : z.1.re ^ 2 + z.1.im ^ 2 + cOf z.1 ^ 2 = 1 := by
  rw [cOf_sq, Complex.normSq_apply]; ring

theorem cOf_eq_zero_iff (z : D2) : cOf z.1 = 0 ↔ z ∈ S1 := by
  rw [mem_S1, ← sq_eq_zero_iff, cOf_sq, Complex.normSq_eq_norm_sq, sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- **The section disk** `σ : D² → SO(3)`. -/
def secPt (z : D2) : SO3 := ⟨secMat z.1.re z.1.im (cOf z.1), secMat_mem (sum_sq_cOf z)⟩

theorem continuous_secPt : Continuous secPt := by
  apply Continuous.subtype_mk
  have hc : Continuous fun z : D2 ↦ cOf z.1 :=
    Real.continuous_sqrt.comp (continuous_const.sub
      (Complex.continuous_normSq.comp continuous_subtype_val))
  have hre : Continuous fun z : D2 ↦ z.1.re := Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun z : D2 ↦ z.1.im := Complex.continuous_im.comp continuous_subtype_val
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [secMat] <;> fun_prop

/-- The section disk, as a continuous map. -/
def sec : C(D2, SO3) := ⟨secPt, continuous_secPt⟩

theorem sec_apply (z : D2) (i j : Fin (1 + 2)) :
    ((sec z : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) i j =
      secMat z.1.re z.1.im (cOf z.1) i j := rfl

/-! ### Matrices of `K` -/

theorem orth_row (g : SO3) : (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 0 ^ 2 +
    (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 1 ^ 2 +
      (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 2 ^ 2 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).1 g.2.1) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ] at h
  linear_combination h

theorem orth_col (g : SO3) : (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 0 ^ 2 +
    (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 1 0 ^ 2 +
      (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 2 0 ^ 2 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 g.2.1) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ] at h
  linear_combination h

theorem row_zero_of_mem_K (k : K) (j : Fin (1 + 2)) :
    ((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 j = (if j = 0 then 1 else 0) := by
  have hc := col_zero_of_mem_K k
  have hr := orth_row (k : SO3)
  have h0 : ((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 0 = 1 := by simpa using hc 0
  rw [h0] at hr
  have h1 : ((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 1 = 0 := by
    nlinarith [sq_nonneg (((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 1),
      sq_nonneg (((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 2)]
  have h2 : ((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 2 = 0 := by
    nlinarith [sq_nonneg (((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 1),
      sq_nonneg (((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 2)]
  fin_cases j
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- Left multiplication by a rotation about the pole keeps the first row. -/
theorem mul_apply_zero (k : K) (g : SO3) (j : Fin (1 + 2)) :
    (((k : SO3) * g : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 j =
      (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 j := by
  have h := row_zero_of_mem_K k
  change (((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) *
    (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ)) 0 j = _
  simp [Matrix.mul_apply, h]

/-- **`g ∈ K` exactly when the corner entry of `g` is one.** -/
theorem mem_K_iff (g : SO3) : g ∈ K ↔ (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 0 = 1 := by
  refine ⟨fun hg ↦ by simpa using col_zero_of_mem_K ⟨g, hg⟩ 0, fun h ↦ ?_⟩
  have hc := orth_col g
  rw [h] at hc
  have h1 : (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 1 0 = 0 := by
    nlinarith [sq_nonneg ((g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 1 0),
      sq_nonneg ((g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 2 0)]
  have h2 : (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 2 0 = 0 := by
    nlinarith [sq_nonneg ((g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 1 0),
      sq_nonneg ((g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 2 0)]
  rw [MulAction.mem_stabilizer_iff, smul_pole]
  apply Subtype.ext
  rw [TauCeti.coe_specialOrthogonalSphereMap, pole, TauCeti.coe_specialOrthogonalSphereMap]
  congr 1
  ext i
  fin_cases i
  · simpa using h
  · simpa using h1
  · simpa using h2

theorem sec_mem_K_iff (z : D2) : sec z ∈ K ↔ z ∈ S1 := by
  rw [mem_K_iff, sec_apply, ← cOf_eq_zero_iff]
  simp only [secMat]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one]
  constructor
  · intro h
    have : cOf z.1 ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · intro h; rw [h]; ring

theorem mapsTo_sec : Set.MapsTo sec S1 (K : Set SO3) := fun z hz ↦ (sec_mem_K_iff z).2 hz

theorem sec_row (z : D2) :
    ((sec z : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 0 = 1 - 2 * cOf z.1 ^ 2 ∧
      ((sec z : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 1 = 2 * z.1.im * cOf z.1 ∧
        ((sec z : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 2 = 2 * z.1.re * cOf z.1 := by
  simp [sec_apply, secMat]

/-! ### The attachment `Ψ : D² × K → SO(3)` -/

/-- `Ψ (d, k) = k σ(d)`. -/
def psi : C(D2 × K, SO3) :=
  ⟨fun p ↦ (p.2 : SO3) * sec p.1,
    (continuous_subtype_val.comp continuous_snd).mul (sec.continuous.comp continuous_fst)⟩

theorem psi_apply (d : D2) (k : K) : psi (d, k) = (k : SO3) * sec d := rfl

theorem psi_eq_actG (d : D2) (k : K) : psi (d, k) = actG (sec d, k) := rfl

/-- The boundary `S¹ × K` of `D² × K`. -/
abbrev SK : Set (D2 × K) := Prod.fst ⁻¹' S1

theorem psi_mem_K_iff (p : D2 × K) : psi p ∈ K ↔ p ∈ SK := by
  change (p.2 : SO3) * sec p.1 ∈ K ↔ p.1 ∈ S1
  rw [K.mul_mem_cancel_left p.2.2, sec_mem_K_iff]

theorem mapsTo_psi : Set.MapsTo psi SK (K : Set SO3) := fun p hp ↦ (psi_mem_K_iff p).2 hp

theorem cOf_pos {d : D2} (hd : d ∉ S1) : 0 < cOf d.1 :=
  lt_of_le_of_ne (cOf_nonneg _) fun h0 ↦ hd ((cOf_eq_zero_iff d).1 h0.symm)

theorem injOn_psi : Set.InjOn psi SKᶜ := by
  rintro ⟨d, k⟩ hp ⟨d', k'⟩ hp' h
  have hc := cOf_pos (d := d) hp
  have hc' := cOf_pos (d := d') hp'
  have e := fun j ↦ congrArg (fun g : SO3 ↦ (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 j) h
  simp only [psi_apply, mul_apply_zero] at e
  obtain ⟨a0, a1, a2⟩ := sec_row d
  obtain ⟨b0, b1, b2⟩ := sec_row d'
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  rw [a0, b0] at e0
  rw [a1, b1] at e1
  rw [a2, b2] at e2
  have hcc : cOf d.1 = cOf d'.1 := by nlinarith
  rw [← hcc] at e1 e2
  have hd : d = d' := by
    apply Subtype.ext
    apply Complex.ext
    · have := mul_right_cancel₀ hc.ne' e2; linarith
    · have := mul_right_cancel₀ hc.ne' e1; linarith
  subst hd
  have hk : k = k' := Subtype.ext (mul_right_cancel h)
  rw [hk]

theorem exists_psi_eq (g : SO3) (hg : g ∉ K) : ∃ p, psi p = g := by
  have hr := orth_row g
  set p0 := (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 0 with hp0
  set p1 := (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 1 with hp1
  set p2 := (g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 2 with hp2
  have hne : p0 ≠ 1 := fun h ↦ hg ((mem_K_iff g).2 h)
  have hlt : p0 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg p1, sq_nonneg p2]) hne
  set c := Real.sqrt ((1 - p0) / 2) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hc2 : c ^ 2 = (1 - p0) / 2 := Real.sq_sqrt (by linarith)
  let z : ℂ := ⟨p2 / (2 * c), p1 / (2 * c)⟩
  have hz : Complex.normSq z = (1 + p0) / 2 := by
    rw [Complex.normSq_apply]
    change p2 / (2 * c) * (p2 / (2 * c)) + p1 / (2 * c) * (p1 / (2 * c)) = _
    field_simp
    nlinarith
  have hzD : ‖z‖ ≤ 1 := by
    have h1 : ‖z‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, hz]; nlinarith [sq_nonneg p1, sq_nonneg p2]
    nlinarith [norm_nonneg z]
  let d : D2 := ⟨z, hzD⟩
  have hcd : cOf d.1 = c := by
    change Real.sqrt (1 - Complex.normSq z) = c
    rw [hz, hcdef]; congr 1; ring
  obtain ⟨a0, a1, a2⟩ := sec_row d
  rw [hcd] at a0 a1 a2
  have q0 : ((sec d : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 0 = p0 := by
    rw [a0, hc2]; ring
  have q1 : ((sec d : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 1 = p1 := by
    rw [a1]; change 2 * (p1 / (2 * c)) * c = p1; field_simp
  have q2 : ((sec d : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) 0 2 = p2 := by
    rw [a2]; change 2 * (p2 / (2 * c)) * c = p2; field_simp
  have hk : g * (sec d)⁻¹ ∈ K := by
    rw [mem_K_iff]
    change ((g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) *
      star ((sec d : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ)) 0 0 = 1
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Fin.sum_univ_succ,
      Fin.sum_univ_zero]
    simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at q0 q1 q2 ⊢
    rw [q0, q1, q2]
    linear_combination hr
  exact ⟨(d, ⟨_, hk⟩), by simp [psi_apply]⟩

instance : CompactSpace ↥(K : Set SO3) := inferInstanceAs (CompactSpace K)

theorem isClosed_K : IsClosed (K : Set SO3) :=
  (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace K))).isClosed

/-- **`Ψ` attaches `D² × K` to `K` along `S¹ × K`.** -/
theorem isAttachment_psi : IsAttachment SK (K : Set SO3) psi where
  isClosed_sub := isClosed_K
  mapsTo := mapsTo_psi
  not_mem p hp h := hp ((psi_mem_K_iff p).1 h)
  injOn := injOn_psi
  cover := exists_psi_eq
  isQuotientMap := by
    have hcont : Continuous (Sum.elim (Subtype.val : ↥(K : Set SO3) → SO3) psi) :=
      continuous_sum_dom.2 ⟨continuous_subtype_val, psi.continuous⟩
    refine hcont.isClosedMap.isQuotientMap hcont fun g ↦ ?_
    by_cases hg : g ∈ K
    · exact ⟨Sum.inl ⟨g, hg⟩, rfl⟩
    · obtain ⟨p, hp⟩ := exists_psi_eq g hg
      exact ⟨Sum.inr p, hp⟩

/-- The radial push of `D² × K` onto `S¹ × K`, fibrewise. -/
def pushDK : C(unitInterval × (D2 × K), D2 × K) :=
  ⟨fun q ↦ (AttHom.diskPush isDiskGauge_normC (q.1, q.2.1), q.2.2),
    ((AttHom.diskPush isDiskGauge_normC).continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)⟩

/-- **Excision for the attachment**: `Ψ_* : Hₙ(D² × K, S¹ × K) ≅ Hₙ(SO(3), K)`. -/
theorem isIso_relMap_psi (n : ℕ) : IsIso (relMap psi mapsTo_psi n) := by
  have hμ := isDiskGauge_normC
  refine isIso_singularHomologyMap_attach (Φ := TopCat.ofHom psi) isAttachment_psi
    (isClosed_eq (hμ.continuous.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const)
    (O := {p : D2 × K | 1 / 2 < normC p.1.1})
    (isOpen_lt continuous_const (hμ.continuous.comp (continuous_subtype_val.comp continuous_fst)))
    (fun p hp ↦ by
      change normC p.1.1 = 1 at hp
      change 1 / 2 < normC p.1.1
      rw [hp]; norm_num)
    pushDK ?_ ?_ ?_ ?_ Rz n
  · rintro ⟨v, k⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    change AttHom.pushFactor 0 (normC v.1) • v.1 = v.1
    rw [AttHom.pushFactor_zero, one_smul]
  · rintro t ⟨v, k⟩ hv
    change normC v.1 = 1 at hv
    refine Prod.ext (Subtype.ext ?_) rfl
    change AttHom.pushFactor t (normC v.1) • v.1 = v.1
    rw [hv, AttHom.pushFactor_of_one, one_smul]
  · rintro t ⟨v, k⟩ hv
    change 1 / 2 < normC v.1 at hv
    change 1 / 2 < normC (AttHom.diskPush hμ (t, v)).1
    rw [AttHom.μ_diskPush hμ]
    have := AttHom.one_le_pushFactor t (s := normC v.1) v.2
    nlinarith
  · rintro ⟨v, k⟩ hv
    change 1 / 2 < normC v.1 at hv
    change normC (AttHom.diskPush hμ (1, v)).1 = 1
    rw [AttHom.μ_diskPush hμ, AttHom.pushFactor_one_mul hv]

/-! ### The relative Künneth class `w × [K]` -/

/-- A split monomorphism `M ⊗ N → P` between modules isomorphic to `R` carries the tensor product
of generators to a generator. -/
theorem span_apply_tmul_eq_top {R : Type} [CommRing R] {M N P : ModuleCat.{0} R}
    (φ : M ⊗ N ⟶ P) [IsSplitMono φ] (eM : M ≃ₗ[R] R) (eN : N ≃ₗ[R] R) (eP : P ≃ₗ[R] R)
    {x : M} {y : N} (hx : Submodule.span R {x} = ⊤) (hy : Submodule.span R {y} = ⊤) :
    Submodule.span R {φ.hom (x ⊗ₜ[R] y)} = ⊤ := by
  let eT : (M ⊗ N : ModuleCat.{0} R) ≃ₗ[R] R :=
    (TensorProduct.congr eM eN).trans (TensorProduct.lid R R)
  have hu : IsUnit (eT (x ⊗ₜ[R] y)) := by
    have h1 := eM.span_singleton_eq_top_iff_isUnit.1 hx
    have h2 := eN.span_singleton_eq_top_iff_isUnit.1 hy
    have he : eT (x ⊗ₜ[R] y) = eM x * eN y := by
      change TensorProduct.lid R R (TensorProduct.congr eM eN (x ⊗ₜ[R] y)) = _
      rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]
    rw [he]
    exact h1.mul h2
  have hgf : Function.LeftInverse (retraction φ).hom φ.hom := fun a ↦ by
    rw [← ModuleCat.comp_apply, IsSplitMono.id, ModuleCat.id_apply]
  exact φ.hom.span_singleton_apply_eq_top_of_leftInverse eT eP hgf
    (eT.span_singleton_eq_top_iff_isUnit.2 hu)

/-- `H₂(D², S¹) ≅ ℤ`. -/
def eD : HRel S1 2 ≃ₗ[ℤ] ℤ := by
  have e := (AttHom.fibreIso isDiskGauge_normC).toLinearEquiv
  rw [Complex.finrank_real_complex] at e
  exact e

/-- The generator `w` of `H₂(D², S¹)`. -/
def wGen : HRel S1 2 := eD.symm 1

theorem span_wGen : Submodule.span ℤ {wGen} = ⊤ :=
  eD.span_singleton_eq_top_iff_isUnit.2 (by simp [wGen])

/-- The pair `(D² × K, S¹ × K)` is the product pair `K × (D², S¹)` of the Thom comparison. -/
def swapIso : TopPair.ofSubset (X := TopCat.of (D2 × K)) SK ≅ AttHom.diskPair K normC :=
  TopPair.ofSubsetIso (Homeomorph.prodComm D2 K) fun _ ↦ Iff.rfl

/-- `H₃(D² × K, S¹ × K) ≅ H₁(K) ≅ ℤ`. -/
def eP : HRel SK 3 ≃ₗ[ℤ] ℤ :=
  haveI := AttHom.isIso_toThom isDiskGauge_normC K Rz 3
  (TopPair.singularHomologyMapIso Rz swapIso 3 ≪≫
    asIso (TopPair.singularHomologyMap (AttHom.toThom isDiskGauge_normC K) Rz 3) ≪≫
      TauCeti.prodThomPairSingularHomologyIso Rz K ℂ 1 3
        (by rw [Complex.finrank_real_complex])).toLinearEquiv.trans kEquiv

theorem isSplitMono_crossRel : IsSplitMono (TopCat.singularHomologyCrossRel (TopCat.of D2)
    (TopCat.of K) S1 Rz Rz 2 1 3 rfl) := by
  have hP : ∀ n, Module.Projective ℤ
      (((TopPair.ofSubset (X := TopCat.of D2) S1).singularChainComplex Rz).X n) :=
    fun n ↦ Module.Projective.of_basis (AttHom.relBasis (X := TopCat.of D2) S1 n)
  have h1 : ∀ p, IsSplitMono
      (((TopPair.ofSubset (X := TopCat.of D2) S1).singularChainComplex Rz).iCycles p) :=
    fun p ↦ by
      have := hP ((ComplexShape.down ℕ).next p)
      exact HomologicalComplex.isSplitMono_iCycles_of_isPrincipalIdealRing _ _
  have h2 : ∀ q, IsSplitMono (((TopCat.toSSet.obj (TopCat.of K)).chainComplex Rz).iCycles q) :=
    fun q ↦ inferInstance
  have := TopCat.isSplitMono_singularHomologyKunnethRel (TopCat.of D2) (TopCat.of K) S1 Rz Rz 3
  rw [← TopCat.ι_singularHomologyKunnethRel]
  infer_instance

/-- **The relative cross product `w × [K]` generates `H₃(D² × K, S¹ × K) ≅ ℤ`.** -/
theorem span_crossRelK : Submodule.span ℤ {crossRelK kClass S1 2 wGen} = ⊤ := by
  obtain ⟨r, hr⟩ : ∃ r, TopCat.singularHomologyCrossRel (TopCat.of D2) (TopCat.of K) S1 Rz Rz 2
      1 3 rfl ≫ r = 𝟙 _ := ⟨_, (isSplitMono_crossRel).exists_splitMono.some.id⟩
  have : IsSplitMono (TopCat.singularHomologyCrossRel (TopCat.of D2) (TopCat.of K) S1 Rz Rz 2 1 3
      rfl ≫ coefRel _ 3) :=
    IsSplitMono.mk' ⟨inv (coefRel _ 3) ≫ r, by rw [Category.assoc, IsIso.hom_inv_id_assoc, hr]⟩
  exact span_apply_tmul_eq_top (TopCat.singularHomologyCrossRel (TopCat.of D2) (TopCat.of K) S1
    Rz Rz 2 1 3 rfl ≫ coefRel _ 3) eD kEquiv eP span_wGen span_kClass

/-! ### The sweep of the section disk -/

/-- **The class `y₂ = σ_* w ∈ H₂(SO(3), K)`** of the section disk. -/
def yTwo : HRel (K : Set SO3) 2 := (relMap sec mapsTo_sec 2).hom wGen

/-- The relative sweep of `y₂` is `Ψ_* (w × [K])`. -/
theorem sweepRel_yTwo : sweepRel kClass actG (K : Set SO3) mapsTo_actG 2 yTwo =
    (relMap psi mapsTo_psi 3).hom (crossRelK kClass S1 2 wGen) :=
  sweepRel_relMap kClass actG mapsTo_actG sec mapsTo_sec psi psi_eq_actG mapsTo_psi 2 wGen

theorem span_map_eq_top {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N) {x : M} (hx : Submodule.span R {x} = ⊤) :
    Submodule.span R {e x} = ⊤ := by
  rw [Submodule.span_singleton_eq_top_iff] at hx ⊢
  intro v
  obtain ⟨r, hr⟩ := hx (e.symm v)
  exact ⟨r, by rw [← map_smul, hr, e.apply_symm_apply]⟩

/-- **The relative sweep of `y₂` generates `H₃(SO(3), K)`**: the section disk, swept by `K`, has
degree one (a step of an elementary proof of `prop:sweep`, not the manuscript's). -/
theorem span_sweepRel_yTwo :
    Submodule.span ℤ {sweepRel kClass actG (K : Set SO3) mapsTo_actG 2 yTwo} = ⊤ := by
  have := isIso_relMap_psi 3
  rw [sweepRel_yTwo]
  exact span_map_eq_top (asIso (relMap psi mapsTo_psi 3)).toLinearEquiv span_crossRelK

/-- `H₃(SO(3), K) ≅ ℤ`. -/
def eGK : HRel (K : Set SO3) 3 ≃ₗ[ℤ] ℤ :=
  haveI := isIso_relMap_psi 3
  (asIso (relMap psi mapsTo_psi 3)).toLinearEquiv.symm.trans eP

theorem isIso_relπ_K : IsIso (relπ (K : Set SO3) 3) :=
  isIso_π_of (TopPair.ofSubset (X := TopCat.of SO3) (K : Set SO3)) 2 (isZero_K (by norm_num))
    (isZero_K le_rfl)

/-! ### The generator of `H₃(SO(3))` -/

/-- **The generator of `H₃(SO(3)) ≅ ℤ`** lifting the relative sweep of `y₂`. -/
def genG : HS (TopCat.of SO3) 3 :=
  haveI := isIso_relπ_K
  (inv (relπ (K : Set SO3) 3)).hom (sweepRel kClass actG (K : Set SO3) mapsTo_actG 2 yTwo)

theorem relπ_genG :
    (relπ (K : Set SO3) 3).hom genG = sweepRel kClass actG (K : Set SO3) mapsTo_actG 2 yTwo := by
  have := isIso_relπ_K
  rw [genG, ← ModuleCat.comp_apply, IsIso.inv_hom_id, ModuleCat.id_apply]

theorem span_genG : Submodule.span ℤ {genG} = ⊤ := by
  have := isIso_relπ_K
  exact span_map_eq_top (asIso (relπ (K : Set SO3) 3)).toLinearEquiv.symm span_sweepRel_yTwo

/-- `H₃(SO(3)) ≅ ℤ`. -/
def eG : HS (TopCat.of SO3) 3 ≃ₗ[ℤ] ℤ :=
  haveI := isIso_relπ_K
  (asIso (relπ (K : Set SO3) 3)).toLinearEquiv.trans eGK

/-- **Every class of `H₃(SO(3))` is a multiple of `genG`.** -/
theorem eq_zsmul_genG (y : HS (TopCat.of SO3) 3) : ∃ c : ℤ, c • genG = y := by
  obtain ⟨r, hr⟩ := (Submodule.span_singleton_eq_top_iff ℤ genG).1 span_genG y
  exact ⟨r, (int_smul_eq_zsmul _ r genG).symm.trans hr⟩

theorem genG_ne_zero : genG ≠ 0 := by
  intro h
  have h1 := span_genG
  rw [h, Submodule.span_singleton_eq_bot.2 rfl] at h1
  have h2 : eG.symm 1 = 0 := by
    have : eG.symm 1 ∈ (⊥ : Submodule ℤ (HS (TopCat.of SO3) 3)) := h1 ▸ Submodule.mem_top
    exact (Submodule.mem_bot ℤ).1 this
  have := congrArg eG h2
  simp at this

/-! ### The boundary of `y₂` is divisible by two -/

/-- A homomorphism from a group isomorphic to `ℤ` to itself multiplying one nonzero element by
`a` is multiplication by `a`. -/
theorem addHom_eq_zsmul {M : Type} [AddCommGroup M] (e : M ≃+ ℤ) (T : M →+ M) {x₀ : M}
    (hx₀ : x₀ ≠ 0) (a : ℤ) (h : T x₀ = a • x₀) (x : M) : T x = a • x := by
  have key : ∀ y, e (T y) = e y * e (T (e.symm 1)) := by
    intro y
    have hy : y = e y • e.symm 1 := by
      apply e.injective
      rw [map_zsmul, e.apply_symm_apply, smul_eq_mul, mul_one]
    conv_lhs => rw [hy]
    rw [map_zsmul, map_zsmul, smul_eq_mul]
  have hne : e x₀ ≠ 0 := fun h0 ↦ hx₀ (e.injective (h0.trans (map_zero e).symm))
  have h1 := key x₀
  rw [h, map_zsmul, smul_eq_mul] at h1
  have hc : e (T (e.symm 1)) = a := mul_left_cancel₀ hne (h1.symm.trans (mul_comm _ _))
  apply e.injective
  rw [key, hc, map_zsmul, smul_eq_mul, mul_comm]

open TauCeti.HurewiczOne in
/-- The class of the loop `t ↦ [n t]` of `ℝ / ℤ`. -/
abbrev windClass (n : ℤ) : H₁ (TopCat.of (AddCircle (1 : ℝ))) :=
  loopClass (X := TopCat.of (AddCircle (1 : ℝ))) (AddCircle.zsmulLoop 1 0 n)

open TauCeti.HurewiczOne in
theorem windClass_eq (n : ℤ) :
    windClass n = hurewiczAddEquiv (X := TopCat.of (AddCircle (1 : ℝ)))
      ((0 : ℝ) : AddCircle (1 : ℝ)) (Additive.ofMul ((Group.Abelianization.of :
        FundamentalGroup (AddCircle (1 : ℝ)) _ →* _) (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 n))))) :=
  (hurewiczAddEquiv_ofMul_of_mk _ _).symm

theorem winding_zsmulLoop (n : ℤ) :
    (AddCircle.windingNumberIso (p := (1 : ℝ)) ((0 : ℝ) : AddCircle (1 : ℝ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (AddCircle.zsmulLoop 1 0 n)))).toAdd = n := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 n

theorem windClass_two : windClass 2 = (2 : ℤ) • windClass 1 := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 2)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1)) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1)) := by
    apply (AddCircle.windingNumberIso (p := (1 : ℝ)) ((0 : ℝ) : AddCircle (1 : ℝ))).injective
    apply Multiplicative.toAdd.injective
    rw [map_mul, toAdd_mul, winding_zsmulLoop, winding_zsmulLoop]
    norm_num
  rw [windClass_eq, windClass_eq, hg, map_mul, ofMul_mul, map_add, two_zsmul]

/-- The class of the circuit of `ℝ / ℤ` in `H₁`. -/
def circuit : HS (TopCat.of (AddCircle (1 : ℝ))) 1 :=
  TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of (AddCircle (1 : ℝ))) (windClass 1)

theorem circuit_ne_zero : circuit ≠ 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  intro h
  have h1 := (map_eq_zero_iff _ (TauCeti.HurewiczOne.H₁AddEquivHomology _).injective).1 h
  rw [windClass_eq] at h1
  have h2 := congrArg (TauCeti.HurewiczOne.hurewiczAddEquiv
    (X := TopCat.of (AddCircle (1 : ℝ))) ((0 : ℝ) : AddCircle (1 : ℝ))).symm h1
  rw [AddEquiv.symm_apply_apply, map_zero] at h2
  have h3 := congrArg (fun a ↦ Group.Abelianization.lift
    (AddCircle.windingNumberIso (p := (1 : ℝ))
      ((0 : ℝ) : AddCircle (1 : ℝ))).toMonoidHom (Additive.toMul a)) h2
  simp only [toMul_ofMul, Group.Abelianization.lift_apply_of, MulEquiv.coe_toMonoidHom,
    toMul_zero, map_one] at h3
  have hw := winding_zsmulLoop 1
  rw [h3] at hw
  exact absurd hw (by decide)

/-- The squaring map of the circle. -/
def sqMap : C(Circle, Circle) := ⟨fun z ↦ z ^ 2, continuous_pow 2⟩

/-- **The squaring map of the circle has degree two.** -/
theorem hs_sqMap (x : HS (TopCat.of Circle) 1) :
    (hs (TopCat.ofHom sqMap) 1).hom x = (2 : ℤ) • x := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let d : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) := ⟨fun θ ↦ (2 : ℤ) • θ, continuous_zsmul 2⟩
  have hcomm : sqMap.comp (e : C(AddCircle (1 : ℝ), Circle)) =
      (e : C(AddCircle (1 : ℝ), Circle)).comp d := by
    ext θ
    change (AddCircle.homeomorphCircle one_ne_zero θ ^ 2 : ℂ) =
      (AddCircle.homeomorphCircle one_ne_zero ((2 : ℤ) • θ) : ℂ)
    rw [AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_zsmul, zpow_two, pow_two]
    exact (Circle.coe_mul _ _).symm
  let x₀ : HS (TopCat.of Circle) 1 :=
    (hs (TopCat.ofHom (e : C(AddCircle (1 : ℝ), Circle))) 1).hom circuit
  have hF : (hs (TopCat.ofHom (e.symm : C(Circle, AddCircle (1 : ℝ)))) 1).hom x₀ = circuit := by
    change (hs (TopCat.ofHom (e : C(AddCircle (1 : ℝ), Circle))) 1 ≫
      hs (TopCat.ofHom (e.symm : C(Circle, AddCircle (1 : ℝ)))) 1).hom circuit = circuit
    rw [hs_comp]
    have hid : (e.symm : C(Circle, AddCircle (1 : ℝ))).comp (e : C(AddCircle (1 : ℝ), Circle)) =
        ContinuousMap.id _ := by
      ext θ; simp
    rw [hid]
    exact ContinuousMap.singularHomologyMap_id _
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    apply circuit_ne_zero
    rw [← hF, h0, map_zero]
  have hd : (hs (TopCat.ofHom d) 1).hom circuit = (2 : ℤ) • circuit := by
    have h1 := ContinuousMap.singularHomologyMap_loopClass d (AddCircle.zsmulLoop 1 0 1)
    have h2 : TauCeti.HurewiczOne.loopClass ((AddCircle.zsmulLoop 1 0 1).map d.continuous) =
        windClass 2 := by
      apply TauCeti.HurewiczOne.loopClass_eq_of_apply_eq
      intro t
      rw [Path.map_coe, Function.comp_apply, AddCircle.zsmulLoop_apply,
        AddCircle.zsmulLoop_apply]
      change (2 : ℤ) • (((1 : ℤ) • ((t : ℝ) * 1) + 0 : ℝ) : AddCircle (1 : ℝ)) = _
      rw [← AddCircle.coe_zsmul]
      congr 1
      simp only [one_smul, add_zero, mul_one]
    have h3 : TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of (AddCircle (1 : ℝ)))
        (windClass 2) = (2 : ℤ) • circuit := by
      rw [windClass_two, map_zsmul]; rfl
    exact h1.trans ((congrArg _ h2).trans h3)
  have h : (hs (TopCat.ofHom sqMap) 1).hom x₀ = (2 : ℤ) • x₀ := by
    change (hs (TopCat.ofHom (e : C(AddCircle (1 : ℝ), Circle))) 1 ≫
      hs (TopCat.ofHom sqMap) 1).hom circuit = _
    rw [hs_comp, hcomm, ← hs_comp, ModuleCat.comp_apply, hd, map_zsmul]
  exact addHom_eq_zsmul (Circle.singularHomologyOneIso Rz).toLinearEquiv.toAddEquiv
    (hs (TopCat.ofHom sqMap) 1).hom.toAddMonoidHom hx₀ 2 h x

/-- The boundary circle of `D²` as the unit circle. -/
def iotaC : C(↥S1, Circle) :=
  ⟨fun u ↦ ⟨u.1.1, mem_sphere_zero_iff_norm.2 u.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- **On the boundary circle, `σ(u) = rotAbout (u²)`**: the boundary loop of the section disk
winds twice around `K`. -/
theorem sec_boundary (u : ↥S1) : sec u.1 = rotAbout (iotaC u ^ 2) := by
  have hc : cOf u.1.1 = 0 := (cOf_eq_zero_iff u.1).2 u.2
  have hn : u.1.1.re ^ 2 + u.1.1.im ^ 2 = 1 := by
    have := sum_sq_cOf u.1
    rw [hc] at this
    linarith
  apply Subtype.ext
  rw [coe_rotAbout]
  have hz : ((iotaC u ^ 2 : Circle) : ℂ) = u.1.1 ^ 2 := by rw [Circle.coe_pow]; rfl
  simp only [rotMat, hz]
  ext i j
  rw [sec_apply, hc]
  fin_cases i <;> fin_cases j <;> simp [secMat, sq, Complex.mul_re, Complex.mul_im]
  · linear_combination -hn
  · ring
  · ring
  · linear_combination -hn

/-- The boundary loop of the section disk, as a map `S¹ → K`. -/
def secBoundary : C(↥S1, K) := ((kHomeo : C(Circle, K)).comp sqMap).comp iotaC

theorem snd_sec : TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom sec) mapsTo_sec) =
    TopCat.ofHom secBoundary := by
  ext u
  exact Subtype.ext (sec_boundary u)

/-- **The boundary of `y₂` in `H₁(K)` is divisible by two.** -/
theorem exists_δ_yTwo_eq_two_smul : ∃ b : HS (TopCat.of K) 1,
    ((TopPair.ofSubset (X := TopCat.of SO3) (K : Set SO3)).singularHomologyδ Rz 2 1 rfl).hom
      yTwo = (2 : ℤ) • b := by
  have hnat := congrArg (fun φ ↦ φ.hom wGen) (TopPair.singularHomologyδ_naturality Rz
    (TopPair.ofSubsetMap (TopCat.ofHom sec) mapsTo_sec) 2 1 rfl)
  let z := ((TopPair.ofSubset (X := TopCat.of D2) S1).singularHomologyδ Rz 2 1 rfl).hom wGen
  have hfac : hs (TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom sec) mapsTo_sec)) 1 =
      hs (TopCat.ofHom iotaC) 1 ≫ hs (TopCat.ofHom sqMap) 1 ≫
        hs (TopCat.ofHom (kHomeo : C(Circle, K))) 1 := by
    rw [snd_sec, hs_comp, hs_comp]
    rfl
  refine ⟨(hs (TopCat.ofHom (kHomeo : C(Circle, K))) 1).hom
    ((hs (TopCat.ofHom iotaC) 1).hom z), hnat.symm.trans ?_⟩
  have e1 : (hs (TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom sec) mapsTo_sec)) 1).hom z =
      (hs (TopCat.ofHom (kHomeo : C(Circle, K))) 1).hom ((hs (TopCat.ofHom sqMap) 1).hom
        ((hs (TopCat.ofHom iotaC) 1).hom z)) := by rw [hfac]; rfl
  have e2 : (hs (TopCat.ofHom (kHomeo : C(Circle, K))) 1).hom ((hs (TopCat.ofHom sqMap) 1).hom
      ((hs (TopCat.ofHom iotaC) 1).hom z)) = (2 : ℤ) • (hs (TopCat.ofHom (kHomeo : C(Circle, K)))
        1).hom ((hs (TopCat.ofHom iotaC) 1).hom z) := by rw [hs_sqMap, map_zsmul]
  exact e1.trans e2

end SphericalRips.Sweep
