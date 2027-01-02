import SphericalRips.RipsTorusAtt

/-!
# The apex torus from the pentagon loop

The hypothesis `ApexTorus` of the module `RipsTorusAtt` uses periodic parametrizations on `ℝ`.
This file builds it from data on the unit interval, in the form of the pentagon loop hypothesis
`PentagonLoop` of the module `RipsMonoYhom` (Lemma `lem:monodromy`):

* `continuous_of_forall_Icc`: a function on `ℝ` that agrees on each `[m, m + 1]` with a continuous
  function is continuous;
* `twistExt p k`: the extension `t ↦ p(fract t) k^⌊t⌋` of a path `p` in a topological group with
  `p 1 = p 0 k`, which satisfies `twistExt p k (t + 1) = twistExt p k t · k`;
* `loopExt γ`: the periodic extension `t ↦ γ(fract t)` of a loop;
* `ApexTorus.ofPentagonLoop`: the apex torus from a pentagon loop, a rotation `g ∈ H` fixing the
  fibre pointwise, a path of rotations from `1` to `g`, orthogonal equivariance of the attaching
  map, and the relabelling of the starting frame of the pentagon loop by `g`.

With `subMap_eq_zero_of_pentagonLoop` and `attachHTwoEquivZModTwoOfPentagonLoop` this gives the
`d = 5, 6` cases of Proposition `prop:Yhom` of the manuscript from these data, for an abstract
attachment `Y` to `Q ≅ Q_d`. The space `Y_d` of the manuscript is constructed only in later
modules; for it, `PentagonLoop` and the apex data `rot`, `rotPath`, `equivariant`, `apex` are
discharged by `Yd.pentagonFrameData` (module `RipsYdHom`), and the orientation hypothesis `hnor`
in module `RipsAttachCrit`.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Module TauCeti TopologicalSpace
  TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame SphericalRips.AttHom SphericalRips.Mono
open scoped ContinuousMap

namespace SphericalRips.Torus

/-- **Gluing along the integers**: a function on `ℝ` that agrees on every `[m, m + 1]` with a
continuous function is continuous. -/
theorem continuous_of_forall_Icc {Z : Type} [TopologicalSpace Z] (f : ℝ → Z) (g : ℤ → ℝ → Z)
    (hg : ∀ m, Continuous (g m)) (hfg : ∀ (m : ℤ) t, (m : ℝ) ≤ t → t ≤ m + 1 → f t = g m t) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun t₀ =>
    continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
  · have hm := Int.floor_le t₀
    have hm' := Int.lt_floor_add_one t₀
    rcases hm.lt_or_eq with h | h
    · refine ((hg ⌊t₀⌋).continuousWithinAt).congr_of_eventuallyEq ?_ (hfg _ t₀ hm hm'.le)
      filter_upwards [Ioc_mem_nhdsLE h] with t ht
      exact hfg _ t ht.1.le (ht.2.trans hm'.le)
    · refine ((hg (⌊t₀⌋ - 1)).continuousWithinAt).congr_of_eventuallyEq ?_
        (hfg _ t₀ (by push_cast; linarith) (by push_cast; linarith))
      filter_upwards [Ioc_mem_nhdsLE (show ((⌊t₀⌋ : ℝ) - 1) < t₀ by linarith)] with t ht
      exact hfg _ t (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])
  · have hm := Int.floor_le t₀
    have hm' := Int.lt_floor_add_one t₀
    refine ((hg ⌊t₀⌋).continuousWithinAt).congr_of_eventuallyEq ?_ (hfg _ t₀ hm hm'.le)
    filter_upwards [Ico_mem_nhdsGE hm'] with t ht
    exact hfg _ t (hm.trans ht.1) ht.2.le

theorem floor_eq_of_mem {m : ℤ} {t : ℝ} (h1 : (m : ℝ) ≤ t) (h2 : t < m + 1) : ⌊t⌋ = m :=
  Int.floor_eq_iff.2 ⟨h1, h2⟩

theorem fract_eq_of_mem {m : ℤ} {t : ℝ} (h1 : (m : ℝ) ≤ t) (h2 : t < m + 1) :
    Int.fract t = t - m := by
  rw [Int.fract, floor_eq_of_mem h1 h2]

section Twist

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- The twisted periodic extension `t ↦ p(fract t) k^⌊t⌋` of a path `p` with `p 1 = p 0 k`. -/
def twistExt (p : C(unitInterval, K)) (k : K) (hp : p 1 = p 0 * k) : C(ℝ, K) where
  toFun t := p (Set.projIcc 0 1 zero_le_one (Int.fract t)) * k ^ ⌊t⌋
  continuous_toFun := by
    refine continuous_of_forall_Icc _
      (fun m t => p (Set.projIcc 0 1 zero_le_one (t - m)) * k ^ m) (fun m => ?_) ?_
    · exact (p.continuous.comp (continuous_projIcc.comp
        (continuous_id.sub continuous_const))).mul continuous_const
    · intro m t h1 h2
      rcases h2.lt_or_eq with h2 | h2
      · rw [fract_eq_of_mem h1 h2, floor_eq_of_mem h1 h2]
      · subst h2
        have e1 : Int.fract ((m : ℝ) + 1) = 0 := by
          rw [show ((m : ℝ) + 1) = ((m + 1 : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
        have e2 : ⌊(m : ℝ) + 1⌋ = m + 1 := by
          rw [show ((m : ℝ) + 1) = ((m + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
        rw [e1, e2, show (m : ℝ) + 1 - m = 1 by ring, Set.projIcc_left, Set.projIcc_right]
        change p 0 * k ^ (m + 1) = p 1 * k ^ m
        rw [hp, zpow_add_one, mul_assoc, ((Commute.refl k).zpow_left m).eq]

theorem twistExt_apply (p : C(unitInterval, K)) (k : K) (hp : p 1 = p 0 * k) (t : ℝ) :
    twistExt p k hp t = p (Set.projIcc 0 1 zero_le_one (Int.fract t)) * k ^ ⌊t⌋ := rfl

theorem twistExt_add_one (p : C(unitInterval, K)) (k : K) (hp : p 1 = p 0 * k) (t : ℝ) :
    twistExt p k hp (t + 1) = twistExt p k hp t * k := by
  rw [twistExt_apply, twistExt_apply, Int.fract_add_one, Int.floor_add_one, zpow_add_one,
    mul_assoc]

theorem twistExt_zero (p : C(unitInterval, K)) (k : K) (hp : p 1 = p 0 * k) :
    twistExt p k hp 0 = p 0 := by
  rw [twistExt_apply, Int.fract_zero, Int.floor_zero, zpow_zero, mul_one, Set.projIcc_left]
  rfl

end Twist

section Loop

variable {Z : Type} [TopologicalSpace Z]

/-- The periodic extension `t ↦ γ(fract t)` of a loop `γ`. -/
def loopExt {x : Z} (γ : Path x x) : C(ℝ, Z) where
  toFun t := γ (Set.projIcc 0 1 zero_le_one (Int.fract t))
  continuous_toFun := by
    refine continuous_of_forall_Icc _ (fun m t => γ (Set.projIcc 0 1 zero_le_one (t - m)))
      (fun m => γ.continuous.comp (continuous_projIcc.comp
        (continuous_id.sub continuous_const))) ?_
    intro m t h1 h2
    rcases h2.lt_or_eq with h2 | h2
    · rw [fract_eq_of_mem h1 h2]
    · subst h2
      have e1 : Int.fract ((m : ℝ) + 1) = 0 := by
        rw [show ((m : ℝ) + 1) = ((m + 1 : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
      rw [e1, show (m : ℝ) + 1 - m = 1 by ring, Set.projIcc_left, Set.projIcc_right]
      exact γ.source.trans γ.target.symm

theorem loopExt_apply {x : Z} (γ : Path x x) (t : ℝ) :
    loopExt γ t = γ (Set.projIcc 0 1 zero_le_one (Int.fract t)) := rfl

theorem loopExt_add_one {x : Z} (γ : Path x x) (t : ℝ) : loopExt γ (t + 1) = loopExt γ t := by
  rw [loopExt_apply, loopExt_apply, Int.fract_add_one]

end Loop

variable {n : ℕ} [NeZero (n + 1)] {H : Subgroup (Rotation n)} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : F → ℝ} {ρ : H →* (F ≃L[ℝ] F)} {hρ : ∀ h v, μ (ρ h v) = μ v}
  (hμ : IsDiskGauge μ) {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
  {hA : IsAttachment (attSphere H ρ hρ) Q Φ} {eQ : Q ≃ₜ Qd n}

/-- **The apex torus from the pentagon loop.** The data are: the pentagon loop `L` (a loop in the
boundary of the fibre over `1` whose image in `Q_d` has a frame lift with three-cycle frame
monodromy, Lemma `lem:monodromy`); a rotation `rot ∈ H` fixing the fibre pointwise and a path of
rotations from `1` to `rot`; orthogonal equivariance of the attaching map; and a three-cycle
`apexMono`, disjoint from the frame monodromy of `L`, by which `rot` relabels the starting frame of
`L`. -/
def ApexTorus.ofPentagonLoop (L : PentagonLoop H ρ hρ hA eQ) (rot : H) (rot_fix : ∀ v, ρ rot v = v)
    (rotPath : Path (1 : Rotation n) rot)
    (equivariant : ∀ (k g : Rotation n) (v : sphereIn μ),
      eQ (attachSphereMap H ρ hρ hA (k * g, v)) = k • eQ (attachSphereMap H ρ hρ hA (g, v)))
    (apexMono : alternatingGroup (Vertices n))
    (apexMono_isThreeCycle : (apexMono : Equiv.Perm (Vertices n)).IsThreeCycle)
    (disjoint : (apexMono : Equiv.Perm (Vertices n)).Disjoint L.mono)
    (apex : (rot : Rotation n) * L.frame 0 = L.frame 0 * alternatingRotation n apexMono) :
    ApexTorus H ρ hρ hA eQ where
  rot := rot
  rot_fix := rot_fix
  path := twistExt rotPath.toContinuousMap rot (by simp)
  path_add_one := twistExt_add_one _ _ _
  bdry := loopExt L.loop
  bdry_add_one := loopExt_add_one L.loop
  equivariant := equivariant
  frame := twistExt L.frame (alternatingRotation n L.mono) L.endpoint
  ringMono := L.mono
  apexMono := apexMono
  frame_lifts y := by
    rw [twistExt_apply, ← map_zpow, loopExt_apply, ← L.lifts]
    exact QuotientGroup.mk_mul_of_mem _ ⟨_, rfl⟩
  frame_add_one := twistExt_add_one _ _ _
  apex := by rw [twistExt_zero]; exact apex
  ringMono_isThreeCycle := L.isThreeCycle
  apexMono_isThreeCycle := apexMono_isThreeCycle
  disjoint := disjoint

variable [Finite H] [FiniteDimensional ℝ F]

omit [NeZero (n + 1)] [Finite H] [FiniteDimensional ℝ F] in
include hμ in
/-- **For an attachment to `Q ≅ Q_d`, `d ∈ {5, 6}`, under `PentagonLoop` and the apex data,
`H₂(Q) → H₂(Y)` is zero**, from the pentagon loop and the apex rotation (`prop:Yhom`). -/
theorem subMap_eq_zero_of_pentagonLoop (hn : n = 4 ∨ n = 5) (L : PentagonLoop H ρ hρ hA eQ)
    (rot : H) (rot_fix : ∀ v, ρ rot v = v) (rotPath : Path (1 : Rotation n) rot)
    (equivariant : ∀ (k g : Rotation n) (v : sphereIn μ),
      eQ (attachSphereMap H ρ hρ hA (k * g, v)) = k • eQ (attachSphereMap H ρ hρ hA (g, v)))
    (apexMono : alternatingGroup (Vertices n))
    (apexMono_isThreeCycle : (apexMono : Equiv.Perm (Vertices n)).IsThreeCycle)
    (disjoint : (apexMono : Equiv.Perm (Vertices n)).Disjoint L.mono)
    (apex : (rot : Rotation n) * L.frame 0 = L.frame 0 * alternatingRotation n apexMono)
    (x : Hs (TopCat.of Q) 2) : subMap (Y := Y) (Q := Q) 2 x = 0 :=
  subMap_eq_zero_of_apexTorus hμ hn (ApexTorus.ofPentagonLoop L rot rot_fix rotPath equivariant
    apexMono apexMono_isThreeCycle disjoint apex) x

include hμ in
/-- **`H₂(Y) ≅ ℤ/2` for an attachment to `Q ≅ Q_d`, `d ∈ {5, 6}`, under `PentagonLoop` and the
apex data and `hnor`**, from the pentagon loop and the apex rotation, for fibres that are not
coherently orientable (`prop:Yhom`). -/
def attachHTwoEquivZModTwoOfPentagonLoop (hn : n = 4 ∨ n = 5) (L : PentagonLoop H ρ hρ hA eQ)
    (rot : H) (rot_fix : ∀ v, ρ rot v = v) (rotPath : Path (1 : Rotation n) rot)
    (equivariant : ∀ (k g : Rotation n) (v : sphereIn μ),
      eQ (attachSphereMap H ρ hρ hA (k * g, v)) = k • eQ (attachSphereMap H ρ hρ hA (g, v)))
    (apexMono : alternatingGroup (Vertices n))
    (apexMono_isThreeCycle : (apexMono : Equiv.Perm (Vertices n)).IsThreeCycle)
    (disjoint : (apexMono : Equiv.Perm (Vertices n)).Disjoint L.mono)
    (apex : (rot : Rotation n) * L.frame 0 = L.frame 0 * alternatingRotation n apexMono)
    (hF : 1 + 1 = finrank ℝ F) (hnor : ∃ h : H, ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det < 0) :
    Hs Y 2 ≃+ ZMod 2 :=
  attachHTwoEquivZModTwoOfApexTorus hμ hn (ApexTorus.ofPentagonLoop L rot rot_fix rotPath
    equivariant apexMono apexMono_isThreeCycle disjoint apex) hF hnor

end SphericalRips.Torus
