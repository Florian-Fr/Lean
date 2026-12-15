module

public import TopComb.Index.Products.RamosDegree.Basic
public import PaperLib.Analysis.BrouwerDegree.Borsuk
public import Mathlib.Algebra.Module.Submodule.Union
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-!
# Borsuk's theorem: odd maps of spheres have odd degree

Consequences of Borsuk's odd-degree theorem for the Brouwer degree (vendored,
`BrouwerDegree.brouwerDegree_odd_of_odd_on`):

* `TopComb.BorsukDegree.odd_sphereDegree_of_odd`: an odd self-map of the unit sphere of a
  finite-dimensional real normed space has odd degree (`ContinuousMap.sphereDegree`), and
  `TopComb.BorsukDegree.exists_odd_singularHomologyMap_eq_smul` is the same statement for the
  induced map on `Hₙ(Sⁿ; ℤ)`. The map is extended radially to the unit ball; its Brouwer degree is
  the degree of the boundary map (`TopComb.brouwerDegree_ball_eq_normalizedSphereDegree`).
* `TopComb.BorsukDegree.odd_ncard_zeros_upper`: an odd map `Sᵐ → E`, `dim E = m`, without zeros on
  the equator and injective near each of its finitely many zeros, has an odd number of zeros in
  the open upper hemisphere. In the graph chart of the hemisphere the map is odd on the boundary
  of the unit ball, and the parity of its degree counts the zeros (`TopComb.odd_brouwerDegree_iff`).
* `TopComb.BorsukDegree.exists_odd_ncard_zeros_eq_two_mul`: without the condition on the equator,
  such a map has `2k` zeros with `k` odd. A reflection moves the finitely many zeros off the
  equator.
-/

noncomputable section

open Set Metric Topology Module Function

attribute [local instance] Classical.propDecidable

namespace TopComb.BorsukDegree

open Examples Products

/-! ### Odd self-maps of spheres -/

section SphereDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial extension `x ↦ ‖x‖ • g (x / ‖x‖)` of a self-map of the unit sphere, `0` at `0`. -/
def coneMap (g : C(sphere (0 : E) 1, sphere (0 : E) 1)) (x : E) : E :=
  if hx : x = 0 then 0 else ‖x‖ • (g ⟨‖x‖⁻¹ • x, normalize_mem_sphere hx⟩ : E)

theorem norm_coneMap_le (g : C(sphere (0 : E) 1, sphere (0 : E) 1)) (x : E) :
    ‖coneMap g x‖ ≤ ‖x‖ := by
  unfold coneMap
  split_ifs with hx
  · simp
  · rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (g _).2, mul_one]

theorem coneMap_of_mem_sphere (g : C(sphere (0 : E) 1, sphere (0 : E) 1)) {x : E}
    (hx : x ∈ sphere (0 : E) 1) : coneMap g x = g ⟨x, hx⟩ := by
  have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have h0 : x ≠ 0 := fun h => by simp [h] at hn
  simp only [coneMap, h0, dite_false, hn, inv_one, one_smul]

theorem continuous_coneMap (g : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    Continuous (coneMap g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h0 : coneMap g 0 = 0 := by simp [coneMap]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => norm_coneMap_le g y) ?_
    simpa using (continuous_norm (E := E)).tendsto 0
  · -- away from `0` the map is a composition of continuous maps
    let U : Set E := {0}ᶜ
    have hU : IsOpen U := isOpen_compl_singleton
    let n : U → sphere (0 : E) 1 := fun y => ⟨‖(y : E)‖⁻¹ • (y : E), normalize_mem_sphere y.2⟩
    have hn : Continuous n := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.norm.inv₀ fun y => norm_ne_zero_iff.2 y.2).smul
        continuous_subtype_val
    have hcont : ContinuousOn (coneMap g) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : U.domRestrict (coneMap g) = fun y : U => ‖(y : E)‖ • (g (n y) : E) := by
        funext y
        have hy : (y : E) ≠ 0 := y.2
        simp only [domRestrict_apply, coneMap, hy, dite_false]
        rfl
      rw [this]
      exact continuous_subtype_val.norm.smul (continuous_subtype_val.comp (g.continuous.comp hn))
    exact hcont.continuousAt (hU.mem_nhds hx)

theorem coneMap_neg (g : C(sphere (0 : E) 1, sphere (0 : E) 1)) (hg : ∀ x, g (-x) = -g x)
    (x : E) : coneMap g (-x) = -coneMap g x := by
  by_cases hx : x = 0
  · simp [coneMap, hx]
  · have hx' : -x ≠ 0 := neg_ne_zero.2 hx
    have h := congrArg (fun z : sphere (0 : E) 1 => (z : E))
      (hg ⟨‖x‖⁻¹ • x, normalize_mem_sphere hx⟩)
    simp only [coneMap, hx, hx', dite_false, norm_neg]
    simp only [coe_neg_sphere] at h
    rw [← smul_neg, ← h]
    congr 3
    exact Subtype.ext (by simp [smul_neg])

/-- **Borsuk's theorem.** A continuous odd self-map `g` of the unit sphere of a
finite-dimensional real normed space (`g (−x) = −g x`) has odd degree. -/
theorem odd_sphereDegree_of_odd [FiniteDimensional ℝ E] [Nontrivial E]
    (g : C(sphere (0 : E) 1, sphere (0 : E) 1)) (hg : ∀ x, g (-x) = -g x) :
    Odd g.sphereDegree := by
  set f := coneMap g
  have hfc : Continuous f := continuous_coneMap g
  have hne : ∀ x ∈ sphere (0 : E) 1, f x ≠ 0 := fun x hx h => by
    have h1 := mem_sphere_zero_iff_norm.1 (g ⟨x, hx⟩).2
    rw [← coneMap_of_mem_sphere g hx] at h1
    change ‖f x‖ = 1 at h1
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hdeg := brouwerDegree_ball_eq_normalizedSphereDegree f hfc.continuousOn hne
  have hmap : normalizedSphereMap f (hfc.continuousOn.mono sphere_subset_closedBall) hne = g := by
    ext x
    change ‖f x.1‖⁻¹ • f x.1 = (g x : E)
    have hx : f x.1 = g x := coneMap_of_mem_sphere g x.2
    rw [hx, mem_sphere_zero_iff_norm.1 (g x).2, inv_one, one_smul]
  rw [hmap] at hdeg
  rw [← hdeg]
  refine BrouwerDegree.brouwerDegree_odd_of_odd_on isOpen_ball isBounded_ball
    (mem_ball_self one_pos) (fun x hx => by simpa using hx) hfc.continuousOn ?_ ?_
  · rintro ⟨x, hx, h0⟩
    rw [frontier_ball 0 one_ne_zero] at hx
    exact hne x hx h0
  · intro x _
    exact coneMap_neg g hg x

/-- **Borsuk's theorem** on integral homology: an odd self-map of `Sᵐ⁺¹` (the unit sphere of a
real normed space of dimension `m + 2`) acts on `Hₘ₊₁(Sᵐ⁺¹; ℤ)` as multiplication by an odd
integer. -/
theorem exists_odd_singularHomologyMap_eq_smul {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hE : finrank ℝ E = m + 2)
    (g : C(sphere (0 : E) 1, sphere (0 : E) 1)) (hg : ∀ x, g (-x) = -g x) :
    ∃ k : ℤ, Odd k ∧ g.singularHomologyMap ℤ (m + 1) = k • LinearMap.id := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact ⟨g.sphereDegree, odd_sphereDegree_of_odd g hg,
    g.singularHomologyMap_eq_sphereDegree_smul hE⟩

end SphereDegree

/-! ### Zeros of odd maps `Sᵐ → ℝᵐ` -/

section Zeros

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One sphere factor of dimension `m`, in the coordinates of `Products.chartB`. -/
abbrev one (m : ℕ) : Fin 1 → ℕ := fun _ => m

theorem norm_degreeSpace_one (w : DegreeSpace (one m)) : ‖w‖ = ‖w 0‖ := by
  have : w = fun _ => w 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [this, pi_norm_const]

/-- **Odd maps have an odd number of zeros in a hemisphere.** Let `F : Sᵐ → E` with
`dim E = m` be continuous and odd, without zeros on the equator `x_m = 0`, with finitely many
zeros, and injective on a neighbourhood of each zero. Then `F` has an odd number of zeros with
`x_m > 0`. -/
theorem odd_ncard_zeros_upper (hE : finrank ℝ E = m) {F : Sphere m → E} (hF : Continuous F)
    (hodd : ∀ x, F (-x) = -F x) (heq : ∀ x : Sphere m, x.1 (Fin.last m) = 0 → F x ≠ 0)
    (hfin : {x | F x = 0}.Finite) (hloc : ∀ x, F x = 0 → ∃ U ∈ 𝓝 x, InjOn F U) :
    Odd {x : Sphere m | 0 < x.1 (Fin.last m) ∧ F x = 0}.ncard := by
  set n := one m
  -- the map on the graph chart of the upper hemisphere
  let L : E ≃L[ℝ] DegreeSpace n := ContinuousLinearEquiv.ofFinrankEq (by
    rw [hE, finrank_degreeSpace]; simp [n])
  let G : DegreeSpace n → DegreeSpace n := fun w => L (F (chartB n w 0))
  have hGc : Continuous G :=
    L.continuous.comp (hF.comp ((continuous_apply 0).comp (continuous_chartB n)))
  have hfr : frontier (ball (0 : DegreeSpace n) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hodd' : ∀ w ∈ sphere (0 : DegreeSpace n) 1, G (-w) = -G w := by
    intro w hw
    have h1 : ‖w 0‖ = 1 := by rw [← norm_degreeSpace_one]; exact mem_sphere_zero_iff_norm.1 hw
    have hc := congrFun (chartB_update_neg_of_norm_eq_one n 0 h1) 0
    have hw' : Function.update w 0 (-w 0) = -w := funext fun i => by
      rw [Subsingleton.elim i 0]; simp
    rw [hw', Function.update_self] at hc
    simp only [G, hc, hodd, map_neg]
  have hne : ∀ w ∈ sphere (0 : DegreeSpace n) 1, G w ≠ 0 := by
    intro w hw h
    have h1 : ‖w 0‖ = 1 := by rw [← norm_degreeSpace_one]; exact mem_sphere_zero_iff_norm.1 hw
    exact heq _ (chartB_last_eq_zero n 0 h1) (L.map_eq_zero_iff.1 h)
  have hdeg := BrouwerDegree.brouwerDegree_odd_of_odd_on isOpen_ball isBounded_ball
    (mem_ball_self one_pos) (fun x hx => by simpa using hx) hGc.continuousOn
    (by rintro ⟨w, hw, h0⟩; rw [hfr] at hw; exact hne w hw h0) (by rw [hfr]; exact hodd')
  -- the zeros of `G` in the ball are the zeros of `F` in the open upper hemisphere
  let F' : SphereProduct n → E := fun x => F (x 0)
  let e : SphereProduct n ≃ Sphere m := Equiv.funUnique (Fin 1) (Sphere m)
  let L' : E ≃L[ℝ] EuclideanSpace ℝ (Fin m) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  have hb := chartB_bijOn_zeros n (fun x => L' (F' x))
  have hz : {w ∈ ball (0 : DegreeSpace n) 1 | G w = 0} =
      {w ∈ ball (0 : DegreeSpace n) 1 | L' (F' (chartB n w)) = 0} := by
    ext w
    simp only [mem_ofPred_eq, G, F', L.map_eq_zero_iff, L'.map_eq_zero_iff]
  have hset : {x ∈ Bset n | L' (F' x) = 0} = e ⁻¹' {x | 0 < x.1 (Fin.last m) ∧ F x = 0} := by
    ext x
    simp only [Bset, mem_ofPred_eq, mem_preimage, F', e, Equiv.funUnique_apply,
      L'.map_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1 0, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => by rw [Subsingleton.elim i 0]; exact h1, h2⟩
  have hfin' : {x ∈ Bset n | L' (F' x) = 0}.Finite := by
    rw [hset]
    exact (hfin.subset fun x (hx : x ∈ {x : Sphere m | 0 < x.1 (Fin.last m) ∧ F x = 0}) =>
      hx.2).preimage e.injective.injOn
  have hloc' : IsLocalHomeomorphOn G {w ∈ ball (0 : DegreeSpace n) 1 | G w = 0} := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    rintro w ⟨hwb, hw0⟩
    obtain ⟨U, hU, hinj⟩ := hloc (chartB n w 0) (L.map_eq_zero_iff.1 hw0)
    set W : Set (DegreeSpace n) :=
      ball 0 1 ∩ (fun v => chartB n v 0) ⁻¹' interior U
    have hWo : IsOpen W := isOpen_ball.inter
      (isOpen_interior.preimage ((continuous_apply 0).comp (continuous_chartB n)))
    have hwW : w ∈ W := ⟨hwb, mem_interior_iff_mem_nhds.2 hU⟩
    have hinjW : InjOn G W := by
      intro a ha b hb' hab
      have h2 : chartB n a 0 = chartB n b 0 :=
        hinj (interior_subset ha.2) (interior_subset hb'.2) (L.injective hab)
      have h3 : chartB n a = chartB n b := funext fun i => by rw [Subsingleton.elim i 0]; exact h2
      rw [← projectionB_chartB n (mem_ball_zero_iff.1 ha.1).le,
        ← projectionB_chartB n (mem_ball_zero_iff.1 hb'.1).le, h3]
    exact ⟨W, hWo.mem_nhds hwW,
      IsOpen.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := DegreeSpace n)
        (F := DegreeSpace n) hWo hGc.continuousOn hinjW
        rfl⟩
  rw [odd_brouwerDegree_iff isOpen_ball hGc.continuousOn
    (by rw [hz]; exact hb.finite_iff_finite.2 hfin') hloc', hz, hb.ncard_eq, hset,
    ncard_preimage_of_injective_subset_range e.injective (by simp)] at hdeg
  exact hdeg

/-- The unit vector `e_m` of `ℝᵐ⁺¹`. -/
abbrev lastUnit (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) 1

theorem inner_lastUnit (v : EuclideanSpace ℝ (Fin (m + 1))) :
    inner ℝ v (lastUnit m) = v (Fin.last m) := by
  simp [lastUnit, EuclideanSpace.inner_single_right]

/-- A linear isometry of `ℝᵐ⁺¹` acting on `Sᵐ`. -/
def sphereMapOf (Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (x : Sphere m) : Sphere m :=
  ⟨Q x.1, by rw [mem_sphere_zero_iff_norm, Q.norm_map]; exact mem_sphere_zero_iff_norm.1 x.2⟩

/-- **The number of zeros of an odd map.** A continuous odd map `F : Sᵐ → E`, `dim E = m`,
with finitely many zeros, injective on a neighbourhood of each zero, has `2k` zeros with `k`
odd. -/
theorem exists_odd_ncard_zeros_eq_two_mul (hE : finrank ℝ E = m) {F : Sphere m → E}
    (hF : Continuous F) (hodd : ∀ x, F (-x) = -F x) (hfin : {x | F x = 0}.Finite)
    (hloc : ∀ x, F x = 0 → ∃ U ∈ 𝓝 x, InjOn F U) :
    ∃ k, Odd k ∧ {x | F x = 0}.ncard = 2 * k := by
  set Z := {x | F x = 0}
  have : Finite Z := hfin
  -- a unit vector `u` orthogonal to no zero
  obtain ⟨u, hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (K := ℝ) (M := EuclideanSpace ℝ (Fin (m + 1)))
    (fun z : Option Z => innerₛₗ ℝ (Option.elim z (lastUnit m) fun z => (z.1 : _)))
    (fun z => by
      rcases z with _ | z
      · exact ⟨lastUnit m, by simp [lastUnit]⟩
      · refine ⟨z.1.1, ?_⟩
        simp only [Option.elim_some, innerₛₗ_apply_apply, real_inner_self_eq_norm_sq,
          mem_sphere_zero_iff_norm.1 z.1.2]
        norm_num)
  have hu0 : u ≠ 0 := fun h => by simpa [h] using hu none
  set u' := ‖u‖⁻¹ • u
  have hu' : ∀ z ∈ Z, inner ℝ (z : EuclideanSpace ℝ (Fin (m + 1))) u' ≠ 0 := fun z hz => by
    have := hu (some ⟨z, hz⟩)
    simp only [Option.elim_some, innerₛₗ_apply_apply] at this
    rw [inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hu0)) this
  have hnorm : ‖lastUnit m‖ = ‖u'‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    simp [lastUnit]
  -- the reflection exchanging `e_m` and `u'`
  set Q := (Submodule.span ℝ {lastUnit m - u'})ᗮ.reflection
  have hQe : Q (lastUnit m) = u' := Submodule.reflection_sub hnorm
  have hQQ : ∀ v, Q (Q v) = v := Submodule.reflection_reflection _
  set ρ := sphereMapOf Q
  have hρρ : ∀ x, ρ (ρ x) = x := fun x => Subtype.ext (hQQ x.1)
  have hρc : Continuous ρ :=
    (Q.continuous.comp continuous_subtype_val).subtype_mk _
  have hρn : ∀ x, ρ (-x) = -ρ x := fun x => Subtype.ext (by simp [ρ, sphereMapOf])
  set F' := F ∘ ρ
  have hlast : ∀ x : Sphere m, x.1 (Fin.last m) = inner ℝ ((ρ x : Sphere m) :
      EuclideanSpace ℝ (Fin (m + 1))) u' := fun x => by
    rw [← inner_lastUnit, ← hQe, ← Q.inner_map_map]
    rfl
  have hZ' : {x | F' x = 0} = ρ ⁻¹' Z := rfl
  have hρinj : Injective ρ := fun a b h => by rw [← hρρ a, h, hρρ]
  have hfin' : {x | F' x = 0}.Finite := hfin.preimage hρinj.injOn
  obtain hk := odd_ncard_zeros_upper hE (hF.comp hρc) (fun x => by simp [hρn, hodd])
    (fun x hx h => hu' _ h (by rw [← hlast]; exact hx)) hfin' (fun x hx => by
      obtain ⟨U, hU, hinj⟩ := hloc (ρ x) hx
      exact ⟨ρ ⁻¹' U, hρc.continuousAt.preimage_mem_nhds hU, fun a ha b hb h =>
        hρinj (hinj ha hb h)⟩)
  refine ⟨_, hk, ?_⟩
  -- the zeros of `F'` split into the upper and the lower ones
  set Up := {x : Sphere m | 0 < x.1 (Fin.last m) ∧ F' x = 0}
  set Dn := {x : Sphere m | x.1 (Fin.last m) < 0 ∧ F' x = 0}
  have hsplit : {x | F' x = 0} = Up ∪ Dn := by
    ext x
    simp only [mem_ofPred_eq, mem_union, Up, Dn]
    constructor
    · intro h
      rcases lt_trichotomy (x.1 (Fin.last m)) 0 with h' | h' | h'
      · exact Or.inr ⟨h', h⟩
      · exact absurd (by rw [hlast] at h'; exact h') (hu' _ h)
      · exact Or.inl ⟨h', h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hdisj : Disjoint Up Dn :=
    disjoint_left.2 fun x h1 h2 => absurd (h1.1.trans h2.1) (lt_irrefl _)
  have hDn : Dn = (fun x : Sphere m => -x) ⁻¹' Up := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, Up, Dn, coe_neg_sphere, PiLp.neg_apply,
      Left.neg_pos_iff]
    rw [show F' (-x) = -F' x from by simp [F', hρn, hodd], neg_eq_zero]
  have hcardD : Dn.ncard = Up.ncard := by
    rw [hDn]
    exact ncard_preimage_of_injective_subset_range neg_injective (by simp)
  have hfinU : Up.Finite := hfin'.subset fun x hx => hx.2
  have hfinD : Dn.Finite := hfin'.subset fun x hx => hx.2
  have hZcard : Z.ncard = {x | F' x = 0}.ncard := by
    rw [hZ']
    exact (ncard_preimage_of_injective_subset_range hρinj (fun z _ => ⟨ρ z, hρρ z⟩)).symm
  rw [hZcard, hsplit, ncard_union_eq hdisj hfinU hfinD, hcardD, two_mul]

end Zeros

end TopComb.BorsukDegree
