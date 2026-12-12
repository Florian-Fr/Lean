module

public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Index.Sphere
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-! # A quotient presentation of the join of two unit spheres -/

noncomputable section
namespace TopComb.Rips

open Set TopComb TopComb.Examples Topology
open scoped NNReal

abbrev JoinEuclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev JoinInterval := Set.Icc (0 : ℝ) 1

/-- The coordinate domain for the join of the n-sphere and the circle. -/
abbrev SphereJoinDomain (n : ℕ) := Sphere n × Sphere 1 × JoinInterval

def sphereJoinFlip {n : ℕ} (x : SphereJoinDomain n) : SphereJoinDomain n :=
  (-x.1,-x.2.1,x.2.2)

def sphereJoinSplitLp (n : ℕ) : JoinEuclidean (n+3) ≃ₗᵢ[ℝ] WithLp 2 (JoinEuclidean (n+1) × JoinEuclidean 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := n+1) (n := 2)).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin (n+1) ⊕ Fin 2 => ℝ))

def sphereJoinSplit (n : ℕ) : JoinEuclidean (n+3) ≃L[ℝ] JoinEuclidean (n+1) × JoinEuclidean 2 :=
  (sphereJoinSplitLp n).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

private theorem split_norm_sq (n : ℕ) (u : JoinEuclidean (n+3)) :
    ‖u‖^2 = ‖(sphereJoinSplit n u).1‖^2 + ‖(sphereJoinSplit n u).2‖^2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (sphereJoinSplitLp n u)
  rw [(sphereJoinSplitLp n).norm_map] at h
  exact h

def sphereJoinVector {n : ℕ} (p : SphereJoinDomain n) : JoinEuclidean (n+3) :=
  (sphereJoinSplit n).symm (Real.sqrt (1-p.2.2.val) • p.1.val, Real.sqrt p.2.2.val • p.2.1.val)

private theorem sphereJoinVector_unit {n : ℕ} (p : SphereJoinDomain n) : ‖sphereJoinVector p‖ = 1 := by
  have h0 := p.2.2.property.1
  have h1 := p.2.2.property.2
  have hsum := split_norm_sq n (sphereJoinVector p)
  rw [show sphereJoinSplit n (sphereJoinVector p) =
      (Real.sqrt (1-p.2.2.val) • p.1.val, Real.sqrt p.2.2.val • p.2.1.val) from (sphereJoinSplit n).apply_symm_apply _] at hsum
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Rips.unit, mul_one,
    Real.sq_sqrt (sub_nonneg.mpr h1), Real.sq_sqrt h0, sub_add_cancel] at hsum
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsum.trans (one_pow _).symm)

/-- The standard round parametrization of the spherical join. The squared
norm of the circle block is the interval parameter. -/
def sphereJoinMap {n : ℕ} (p : SphereJoinDomain n) : Sphere (n+2) :=
  ⟨sphereJoinVector p, by simpa using sphereJoinVector_unit p⟩

theorem continuous_sphereJoinMap (n : ℕ) : Continuous (@sphereJoinMap n) := by
  apply Continuous.subtype_mk
  apply (sphereJoinSplit n).symm.continuous.comp
  exact ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_subtype_val.comp
    continuous_snd.snd))).smul (continuous_subtype_val.comp continuous_fst)).prodMk
    ((Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_snd.snd)).smul
      (continuous_subtype_val.comp continuous_snd.fst))

theorem sphereJoinMap_flip {n : ℕ} (p : SphereJoinDomain n) :
    sphereJoinMap (sphereJoinFlip p) = -sphereJoinMap p := by
  apply Subtype.ext
  change sphereJoinVector (sphereJoinFlip p) = -sphereJoinVector p
  simp only [sphereJoinVector, sphereJoinFlip, coe_neg_sphere, smul_neg]
  rw [← map_neg]
  rfl

private theorem exists_direction {n : ℕ} (u : JoinEuclidean (n+1)) :
    ∃ x : Sphere n, ‖u‖ • x.val = u := by
  by_cases h : u = 0
  · obtain ⟨x⟩ := sphere_nonempty n
    exact ⟨x, by simp [h]⟩
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr h
    let x : Sphere n := ⟨‖u‖⁻¹ • u, by
      simp [norm_smul, hn.ne']⟩
    exact ⟨x, by simp [x, smul_smul, hn.ne']⟩

theorem sphereJoinMap_surjective (n : ℕ) : Function.Surjective (@sphereJoinMap n) := by
  intro u
  let a := (sphereJoinSplit n u.val).1
  let b := (sphereJoinSplit n u.val).2
  have hnorm : ‖a‖^2 + ‖b‖^2 = 1 := by
    rw [← split_norm_sq n u.val,Rips.unit,one_pow]
  obtain ⟨x,hx⟩ := exists_direction a
  obtain ⟨z,hz⟩ := exists_direction b
  let t : JoinInterval := ⟨‖b‖^2, sq_nonneg _, by nlinarith [sq_nonneg ‖a‖]⟩
  refine ⟨(x,z,t), Subtype.ext ?_⟩
  apply (sphereJoinSplit n).injective
  have ht : 1-t.val = ‖a‖^2 := by change 1-‖b‖^2 = _; linarith
  change sphereJoinSplit n ((sphereJoinSplit n).symm (Real.sqrt (1-t.val) • x.val, Real.sqrt t.val • z.val)) =
    sphereJoinSplit n u.val
  rw [(sphereJoinSplit n).apply_symm_apply, ht, Real.sqrt_sq (norm_nonneg a)]
  change (‖a‖ • x.val, Real.sqrt (‖b‖^2) • z.val) = (a,b)
  rw [Real.sqrt_sq (norm_nonneg b),hx,hz]

private theorem join_parameters_of_eq {n : ℕ} {p q : SphereJoinDomain n}
    (h : sphereJoinMap p = sphereJoinMap q) :
    (p.2.2 : ℝ) = q.2.2 ∧
      (p.2.2.val < 1 → p.1 = q.1) ∧ (0 < p.2.2.val → p.2.1 = q.2.1) := by
  have hu := congrArg (fun x : Sphere (n+2) => sphereJoinSplit n x.val) h
  change sphereJoinSplit n (sphereJoinVector p) = sphereJoinSplit n (sphereJoinVector q) at hu
  simp only [sphereJoinVector, ContinuousLinearEquiv.apply_symm_apply] at hu
  have ha := congrArg Prod.fst hu
  have hb := congrArg Prod.snd hu
  have ht := congrArg (fun x : JoinEuclidean 2 => ‖x‖^2) hb
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Rips.unit, mul_one, Real.sq_sqrt p.2.2.property.1, Real.sq_sqrt q.2.2.property.1] at ht
  refine ⟨ht, ?_, ?_⟩
  · intro hp
    change Real.sqrt (1-p.2.2.val) • p.1.val = Real.sqrt (1-q.2.2.val) • q.1.val at ha
    rw [← ht] at ha
    exact Subtype.ext (smul_right_injective _ (Real.sqrt_ne_zero'.mpr (sub_pos.mpr hp)) ha)
  · intro hp
    change Real.sqrt p.2.2.val • p.2.1.val = Real.sqrt q.2.2.val • q.2.1.val at hb
    rw [← ht] at hb
    exact Subtype.ext (smul_right_injective _ (Real.sqrt_ne_zero'.mpr hp) hb)

/-- An equivariant continuous map on the join parameters gives coindex at
least n+2 when each of the two ends forgets its collapsed sphere coordinate. -/
theorem coindex_of_sphereJoin {n : ℕ} {X : Type*} [TopologicalSpace X] {τ : X → X}
    (F : C(SphereJoinDomain n,X)) (hflip : ∀ p, F (sphereJoinFlip p) = τ (F p))
    (h0 : ∀ x (z z' : Sphere 1) (u : JoinInterval), u.val = 0 → F (x,z,u) = F (x,z',u))
    (h1 : ∀ x x' (z : Sphere 1) (u : JoinInterval), u.val = 1 → F (x,z,u) = F (x',z,u)) :
    CoindexGE τ (n+2) := by
  have hc := continuous_sphereJoinMap n
  have hs := sphereJoinMap_surjective n
  have hq : IsQuotientMap (@sphereJoinMap n) := hc.isClosedMap.isQuotientMap hc hs
  let π : C(SphereJoinDomain n, Sphere (n+2)) := ⟨sphereJoinMap, hc⟩
  have hπ : IsQuotientMap π := hq
  have fibers : Function.FactorsThrough F π := by
    rintro ⟨x,z,t⟩ ⟨x',z',t'⟩ h
    obtain ⟨ht,hx,hz⟩ := join_parameters_of_eq h
    have he : t' = t := Subtype.ext ht.symm
    subst t'
    change t.val < 1 → x = x' at hx
    change 0 < t.val → z = z' at hz
    rcases eq_or_lt_of_le t.2.1 with hzero | hpos
    · rw [hx (by linarith)]
      exact h0 _ _ _ _ hzero.symm
    rcases lt_or_eq_of_le t.2.2 with hlt | hone
    · rw [hx hlt,hz hpos]
    · rw [hz hpos]
      exact h1 _ _ _ _ hone
  let g := hπ.lift F fibers
  have on_map (p : SphereJoinDomain n) : g (sphereJoinMap p) = F p :=
    ContinuousMap.congr_fun (hπ.lift_comp F fibers) p
  refine ⟨g, ?_⟩
  intro u
  obtain ⟨p,rfl⟩ := hs u
  rw [← sphereJoinMap_flip, on_map, on_map, hflip]

end TopComb.Rips
