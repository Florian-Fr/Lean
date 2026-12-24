/-
Copyright (c) 2026 The TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicTopology.HopfInvariant.AdamsOperation
public import TopComb.KTheory.AdamsOperations.EvenSpheres
public import TopComb.KTheory.HopfInvariant.HopfSquare

/-!
# Maps `Sⁿ × Sⁿ → Sⁿ` with two odd degrees

Let `n` be odd and let `f : Sⁿ × Sⁿ → Sⁿ` be a continuous map for which the degrees of the two maps
`b ↦ f(s, b)` and `a ↦ f(a, s)` are odd. Then `n = 1`, `3` or `7`. The proof is the one of Adams and
Atiyah: the reduced K-theory of the mapping cone of the Hopf construction of `f` has a basis `x`,
`y` with `x²` an odd multiple of `y`, and the operations `ψ²` and `ψ³` commute.

* `TopComb.KTheory.BiradialMap.ofSphereMap`: the extension of a map `S × S → S`;
* `TopComb.KTheory.BiradialMap.finrank_eq_of_odd`: the statement for homogeneous maps `V × V → V`;
* `TopComb.KTheory.finrank_eq_of_odd_sphereDegree`: the statement for unit spheres.

## References

* J. F. Adams and M. F. Atiyah, *K-theory and the Hopf invariant*, Quart. J. Math. Oxford 17
  (1966), 31–38.
-/

@[expose] public section

noncomputable section

namespace TopComb.KTheory

open Metric Module Topology OnePoint HopfSpace
open TauCeti (eq_zero_or_exists_eq_smul_coe_sphere)

namespace BiradialMap

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- **Hopf invariant one**: if the degrees of `b ↦ B(s, b)` and `a ↦ B(a, s)` are odd, then the
complex dimension of `V` is `1`, `2` or `4`. -/
theorem finrank_eq_of_odd (B : BiradialMap V) {s : V} (hs : ‖s‖ = 1)
    (h₁ : Odd (B.left s hs).degree) (h₂ : Odd (B.swap.left s hs).degree) :
    finrank ℂ V = 1 ∨ finrank ℂ V = 2 ∨ finrank ℂ V = 4 := by
  have hnt : Nontrivial V := ⟨s, 0, fun h ↦ by rw [h, norm_zero] at hs; exact zero_ne_one hs⟩
  have : ProperSpace V := FiniteDimensional.proper ℂ _
  have : ProperSpace (Double V) := FiniteDimensional.proper ℂ _
  let k := finrank ℂ V
  have hk : 1 ≤ k := finrank_pos
  have hV : finrank ℝ V = 2 * k := finrank_real_of_complex V
  have hW' : finrank ℂ (Double V) = 2 * k := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℂ (V × V)), finrank_prod, two_mul]
  have hW : finrank ℝ (Double V) = 2 * (2 * k) := by rw [finrank_real_of_complex, hW']
  let p₀ : HopfSpace B := sphereIncl B ∞
  -- the classes `x` and `y`
  obtain ⟨x, hx⟩ := pull_surjective_of_evenSphere hW (sphereIncl_injective B) (isCollapse_proj B)
    (sphereBottK V)
  have hinj := pull_injective_of_evenSphere hV (sphereIncl_injective B) (isCollapse_proj B)
  let y : K (HopfSpace B) := pull (proj B) (sphereBottK (Double V))
  have hx0 : x ∈ Ktilde p₀ := by
    change K.rankAt p₀ x = 0
    rw [← K.rankAt_pull, hx, rankAt_sphereBottK]
  have hy0 : y ∈ Ktilde p₀ := by
    change K.rankAt p₀ y = 0
    rw [K.rankAt_pull]
    exact rankAt_infty_sphereBottK
  have hjy : pull (sphereIncl B) y = 0 := by
    have h : (proj B).comp (sphereIncl B) =
        (ContinuousMap.const PUnit.{1} ∞).comp (ContinuousMap.const _ PUnit.unit) := by
      ext1 u
      exact (isCollapse_proj B).map_eq _ ⟨u, rfl⟩
    rw [pull_pull_apply, h, ← pull_pull_apply,
      (rankAt_eq_zero_iff ∞ (sphereBottK (Double V))).1 rankAt_infty_sphereBottK]
    exact map_zero _
  have hex (a : K (HopfSpace B)) (ha : pull (sphereIncl B) a = 0) : ∃ n : ℤ, a = n • y := by
    obtain ⟨z, hz, rfl⟩ := exists_pull_eq_of_isCollapse ∞ (sphereIncl_injective B)
      (isCollapse_proj B) ha
    obtain ⟨n, rfl⟩ := exists_eq_smul_sphereBottK hz
    exact ⟨n, map_zsmul _ _ _⟩
  have hψ (p : ℕ) [Fact p.Prime] : ∃ n : ℤ, adamsPsi p x = (p : ℤ) ^ k • x + n • y := by
    obtain ⟨n, hn⟩ := hex (adamsPsi p x - (p : ℤ) ^ k • x) (by
      rw [map_sub, map_zsmul, pull_adamsPsi, hx, adamsPsi_sphereBottK V p rfl hk, sub_self])
    exact ⟨n, by rw [← hn, add_sub_cancel]⟩
  have hψy (p : ℕ) [Fact p.Prime] : adamsPsi p y = (p : ℤ) ^ (2 * k) • y := by
    rw [← pull_adamsPsi, adamsPsi_sphereBottK _ p hW' (by omega), map_zsmul]
  -- the basis of the reduced group
  let X : Ktilde p₀ := ⟨x, hx0⟩
  let Y : Ktilde p₀ := ⟨y, hy0⟩
  have hli : LinearIndependent ℤ ![X, Y] := by
    refine LinearIndependent.pair_iff.2 fun m n h ↦ ?_
    have h1 : m • x + n • y = 0 := congrArg Subtype.val h
    have h2 := congrArg (pull (sphereIncl B)) h1
    rw [map_add, map_zsmul, map_zsmul, hjy, hx, smul_zero, add_zero, map_zero] at h2
    have hm : m = 0 := smul_sphereBottK_injective (V := V) (h2.trans (zero_smul ℤ _).symm)
    rw [hm, zero_smul, zero_add, ← map_zsmul, ← map_zero (pull (proj B))] at h1
    exact ⟨hm, smul_sphereBottK_injective (V := Double V)
      ((hinj h1).trans (zero_smul ℤ _).symm)⟩
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range ![X, Y]) := by
    rintro ⟨a, ha⟩ -
    have h1 : K.rankAt (∞ : OnePoint V) (pull (sphereIncl B) a) = 0 := by
      rw [K.rankAt_pull]
      exact ha
    obtain ⟨m, hm⟩ := exists_eq_smul_sphereBottK h1
    obtain ⟨n, hn⟩ := hex (a - m • x) (by rw [map_sub, map_zsmul, hx, hm, sub_self])
    have h2 : (⟨a, ha⟩ : Ktilde p₀) = m • X + n • Y :=
      Subtype.ext ((sub_eq_iff_eq_add'.1 hn))
    rw [h2]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b : Basis (Fin 2) ℤ (Ktilde p₀) := Basis.mk hli hsp
  have hb0 : b 0 = X := congrFun (Basis.coe_mk hli hsp) 0
  have hb1 : b 1 = Y := congrFun (Basis.coe_mk hli hsp) 1
  let ψ (p : ℕ) [Fact p.Prime] : Ktilde p₀ →+ Ktilde p₀ :=
    { toFun := fun a ↦ ⟨adamsPsi p a, rankAt_adamsPsi_eq_zero a.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  obtain ⟨e, he, hsq⟩ := exists_sq_eq B hx hs
  obtain ⟨b₂, hb₂⟩ := hψ 2
  obtain ⟨b₃, hb₃⟩ := hψ 3
  have he' : Odd e := by
    have : Odd (e * e) := he ▸ odd_one
    exact (Int.odd_mul.1 this).1
  refine TauCeti.eq_one_or_eq_two_or_eq_four_of_adamsOperation b (r := k)
    (h := e * ((B.left s hs).degree * (B.swap.left s hs).degree)) (he'.mul (h₁.mul h₂))
    (b₂ := b₂) (b₃ := b₃) (ψ₂ := ψ 2) (ψ₃ := ψ 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hb0, hb1]
    exact Subtype.ext hsq
  · rw [hb0, hb1]
    exact Subtype.ext hb₂
  · rw [hb1]
    exact Subtype.ext (hψy 2)
  · rw [hb0, hb1]
    exact Subtype.ext hb₃
  · rw [hb1]
    exact Subtype.ext (hψy 3)
  · rw [hb0]
    exact Subtype.ext (adamsPsi_comm (by norm_num) x)
  · obtain ⟨c, hc⟩ := exists_adamsPsi_sub_pow_eq (p := 2) x
    rw [sq] at hc
    have hc0 : c ∈ Ktilde p₀ := by
      have h1 := congrArg (K.rankAt p₀) hc
      rw [map_sub, map_mul, rankAt_adamsPsi_eq_zero hx0, mem_Ktilde.1 hx0, zero_mul, sub_zero,
        map_zsmul, smul_eq_mul] at h1
      exact mem_Ktilde.2 (by simpa using h1.symm)
    refine ⟨⟨c, hc0⟩, ?_⟩
    rw [hb0]
    exact Subtype.ext hc

/-! ### Maps of spheres -/

section Sphere

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem inv_norm_smul_mem_sphere {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
  simp [norm_smul, hx]

open Classical in
/-- The function `(a, b) ↦ |a| |b| f(a/|a|, b/|b|)`. -/
def coneFun (f : C(sphere (0 : E) 1 × sphere (0 : E) 1, sphere (0 : E) 1)) (p : E × E) : E :=
  if h : p.1 ≠ 0 ∧ p.2 ≠ 0 then
    (‖p.1‖ * ‖p.2‖) • (f (⟨‖p.1‖⁻¹ • p.1, inv_norm_smul_mem_sphere h.1⟩,
      ⟨‖p.2‖⁻¹ • p.2, inv_norm_smul_mem_sphere h.2⟩) : E)
  else 0

variable (f : C(sphere (0 : E) 1 × sphere (0 : E) 1, sphere (0 : E) 1))

theorem coneFun_smul_coe {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (u v : sphere (0 : E) 1) :
    coneFun f (r • u, t • v) = (r * t) • (f (u, v) : E) := by
  have hu : ‖r • (u : E)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
  have hv : ‖t • (v : E)‖ = t := by
    rw [norm_smul, norm_eq_of_mem_sphere v, mul_one, Real.norm_of_nonneg ht.le]
  have h : r • (u : E) ≠ 0 ∧ t • (v : E) ≠ 0 :=
    ⟨norm_ne_zero_iff.1 (by rw [hu]; exact hr.ne'), norm_ne_zero_iff.1 (by rw [hv]; exact ht.ne')⟩
  rw [coneFun, dite_eq_left h]
  have h1 : (⟨‖r • (u : E)‖⁻¹ • r • (u : E), inv_norm_smul_mem_sphere h.1⟩ :
      sphere (0 : E) 1) = u := Subtype.ext (by simp only [hu, inv_smul_smul₀ hr.ne'])
  have h2 : (⟨‖t • (v : E)‖⁻¹ • t • (v : E), inv_norm_smul_mem_sphere h.2⟩ :
      sphere (0 : E) 1) = v := Subtype.ext (by simp only [hv, inv_smul_smul₀ ht.ne'])
  have h3 : ‖r • (u : E)‖ * ‖t • (v : E)‖ = r * t := by rw [hu, hv]
  exact congrArg₂ (fun (c : ℝ) (w : sphere (0 : E) 1 × sphere (0 : E) 1) ↦ c • (f w : E)) h3
    (Prod.ext h1 h2)

theorem coneFun_zero_left (b : E) : coneFun f (0, b) = 0 := dite_eq_right fun h ↦ h.1 rfl

theorem coneFun_zero_right (a : E) : coneFun f (a, 0) = 0 := dite_eq_right fun h ↦ h.2 rfl

theorem norm_coneFun (a b : E) : ‖coneFun f (a, b)‖ = ‖a‖ * ‖b‖ := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere a with rfl | ⟨r, hr, u, rfl⟩
  · rw [coneFun_zero_left, norm_zero, zero_mul]
  rcases eq_zero_or_exists_eq_smul_coe_sphere b with rfl | ⟨t, ht, v, rfl⟩
  · rw [coneFun_zero_right, norm_zero, mul_zero]
  rw [coneFun_smul_coe f hr ht]
  simp only [norm_smul, norm_mul, norm_eq_of_mem_sphere, mul_one]

theorem continuous_coneFun : Continuous (coneFun f) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
  · have ho : IsOpen {p : E × E | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
      (isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun continuous_snd continuous_const)
    refine (ho.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, hp⟩)).1 ?_
    have h1 : coneFun f ∘ Subtype.val = fun p : {p : E × E | p.1 ≠ 0 ∧ p.2 ≠ 0} ↦
        (‖p.1.1‖ * ‖p.1.2‖) • (f (⟨‖p.1.1‖⁻¹ • p.1.1, inv_norm_smul_mem_sphere p.2.1⟩,
          ⟨‖p.1.2‖⁻¹ • p.1.2, inv_norm_smul_mem_sphere p.2.2⟩) : E) :=
      funext fun p ↦ dite_eq_left p.2
    rw [h1]
    have h2 : Continuous fun p : {p : E × E | p.1 ≠ 0 ∧ p.2 ≠ 0} ↦ ‖p.1.1‖⁻¹ • p.1.1 :=
      .smul (.inv₀ (by fun_prop) fun p ↦ norm_ne_zero_iff.2 p.2.1) (by fun_prop)
    have h3 : Continuous fun p : {p : E × E | p.1 ≠ 0 ∧ p.2 ≠ 0} ↦ ‖p.1.2‖⁻¹ • p.1.2 :=
      .smul (.inv₀ (by fun_prop) fun p ↦ norm_ne_zero_iff.2 p.2.2) (by fun_prop)
    exact (Continuous.smul (by fun_prop) (continuous_subtype_val.comp
      (f.continuous.comp ((h2.subtype_mk _).prodMk (h3.subtype_mk _))))).continuousAt
  · have h1 : coneFun f p = 0 := dite_eq_right hp
    rw [ContinuousAt, h1, tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Continuous fun p : E × E ↦ ‖p.1‖ * ‖p.2‖ := by fun_prop
    have h3 : ‖p.1‖ * ‖p.2‖ = 0 := by rw [← norm_coneFun f p.1 p.2, h1, norm_zero]
    have h4 : Filter.Tendsto (fun p : E × E ↦ ‖p.1‖ * ‖p.2‖) (𝓝 p) (𝓝 0) := h3 ▸ h2.tendsto p
    exact h4.congr fun p ↦ (norm_coneFun f p.1 p.2).symm

/-- The extension `(a, b) ↦ |a| |b| f(a/|a|, b/|b|)` of a map `S × S → S` of unit spheres. -/
def ofSphereMap : BiradialMap E where
  toFun := coneFun f
  continuous_toFun := continuous_coneFun f
  norm_map' := norm_coneFun f
  map_smul_left' c hc a b := by
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_smul, zero_smul, coneFun_zero_left]
    rcases eq_zero_or_exists_eq_smul_coe_sphere a with rfl | ⟨r, hr, u, rfl⟩
    · rw [smul_zero, coneFun_zero_left, smul_zero]
    rcases eq_zero_or_exists_eq_smul_coe_sphere b with rfl | ⟨t, ht, v, rfl⟩
    · rw [coneFun_zero_right, coneFun_zero_right, smul_zero]
    rw [smul_smul, coneFun_smul_coe f (mul_pos hc hr) ht, coneFun_smul_coe f hr ht, smul_smul,
      mul_assoc]
  map_smul_right' c hc a b := by
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_smul, zero_smul, coneFun_zero_right]
    rcases eq_zero_or_exists_eq_smul_coe_sphere a with rfl | ⟨r, hr, u, rfl⟩
    · rw [coneFun_zero_left, coneFun_zero_left, smul_zero]
    rcases eq_zero_or_exists_eq_smul_coe_sphere b with rfl | ⟨t, ht, v, rfl⟩
    · rw [smul_zero, coneFun_zero_right, smul_zero]
    rw [smul_smul, coneFun_smul_coe f hr (mul_pos hc ht), coneFun_smul_coe f hr ht, smul_smul,
      mul_left_comm]

theorem ofSphereMap_coe (u v : sphere (0 : E) 1) :
    (ofSphereMap f).toFun ((u : E), (v : E)) = f (u, v) := by
  have h := coneFun_smul_coe f one_pos one_pos u v
  rwa [one_smul, one_smul, mul_one, one_smul] at h

/-- Transport of a homogeneous map along a linear isometry. -/
def conj {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (B : BiradialMap E)
    (e : E ≃ₗᵢ[ℝ] F) : BiradialMap F where
  toFun p := e (B.toFun (e.symm p.1, e.symm p.2))
  continuous_toFun := e.continuous.comp (B.continuous_toFun.comp (by fun_prop))
  norm_map' a b := by simp [B.norm_map']
  map_smul_left' r hr a b := by simp [B.map_smul_left' r hr]
  map_smul_right' r hr a b := by simp [B.map_smul_right' r hr]

end Sphere

end BiradialMap

section Spheres

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Hopf invariant one for maps `S × S → S`** of the unit sphere of an even-dimensional
Euclidean space `E`. If the maps `b ↦ f(s, b)` and `a ↦ f(a, s)` have odd degree, then the
dimension of `E` is `2`, `4` or `8`. -/
theorem finrank_eq_of_odd_sphereDegree [Nontrivial E] (hE : Even (finrank ℝ E))
    (f : C(sphere (0 : E) 1 × sphere (0 : E) 1, sphere (0 : E) 1)) (s : sphere (0 : E) 1)
    (h₁ : Odd (f.comp ((ContinuousMap.const _ s).prodMk (.id _))).sphereDegree)
    (h₂ : Odd (f.comp ((ContinuousMap.id _).prodMk (.const _ s))).sphereDegree) :
    finrank ℝ E = 2 ∨ finrank ℝ E = 4 ∨ finrank ℝ E = 8 := by
  obtain ⟨k, hk⟩ := hE
  suffices h : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V],
      finrank ℂ V = k → finrank ℂ V = 1 ∨ finrank ℂ V = 2 ∨ finrank ℂ V = 4 by
    have h1 := h (EuclideanSpace ℂ (Fin k)) (by simp)
    rw [finrank_euclideanSpace_fin] at h1
    omega
  intro V _ _ _ hV
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  let _ : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  let e : E ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ V)
    (finCongr (by rw [finrank_real_of_complex, hV, hk, two_mul]))
  let B := BiradialMap.ofSphereMap f
  have hs : ‖(s : E)‖ = 1 := norm_eq_of_mem_sphere s
  have hs' : ‖e s‖ = 1 := by rw [e.norm_map, hs]
  have h1 : ((B.conj e).left (e s) hs').degree = (B.left s hs).degree :=
    RadialMap.degree_conj e _ _ fun x ↦ by
      change e (B.toFun (e.symm (e s), e.symm (e x))) = e (B.toFun (s, x))
      rw [e.symm_apply_apply, e.symm_apply_apply]
  have h2 : ((B.conj e).swap.left (e s) hs').degree = (B.swap.left s hs).degree :=
    RadialMap.degree_conj e _ _ fun x ↦ by
      change e (B.toFun (e.symm (e x), e.symm (e s))) = e (B.toFun (x, s))
      rw [e.symm_apply_apply, e.symm_apply_apply]
  have h3 : B.left s hs =
      RadialMap.ofSphereMap (f.comp ((ContinuousMap.const _ s).prodMk (.id _))) :=
    RadialMap.ext_sphere fun x ↦
      (BiradialMap.ofSphereMap_coe f s x).trans (RadialMap.ofSphereMap_coe
        (f.comp ((ContinuousMap.const _ s).prodMk (.id _))) x).symm
  have h4 : B.swap.left s hs =
      RadialMap.ofSphereMap (f.comp ((ContinuousMap.id _).prodMk (.const _ s))) :=
    RadialMap.ext_sphere fun x ↦
      (BiradialMap.ofSphereMap_coe f x s).trans (RadialMap.ofSphereMap_coe
        (f.comp ((ContinuousMap.id _).prodMk (.const _ s))) x).symm
  refine (B.conj e).finrank_eq_of_odd hs' ?_ ?_
  · rwa [h1, h3, RadialMap.degree_ofSphereMap]
  · rwa [h2, h4, RadialMap.degree_ofSphereMap]

end Spheres

end TopComb.KTheory
