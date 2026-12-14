module

public import TopComb.Index.Products.SphereStrata
public import TopComb.Index.Hyperoctahedral.Avoid
public import TopComb.Index.Antipodal
public import TopComb.Basic.AverageGroup
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

/-!
# Avoidance for products of spheres

The coordinate sign group acts freely on a product of unit spheres. Continuous equivariant
maps extend to its Euclidean ambient space by Tietze extension and finite averaging. The
finite-group avoidance theorem then perturbs their linear homotopy away from the strata
where two coordinates vanish, as required for Lemma 2.3 of arXiv:1902.00935.
-/

noncomputable section

open Set Metric Finset

namespace TopComb.Products.RamosAvoid

variable {k N : ℕ} (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))

/-- The finite group of independent signs on the sphere factors. -/
abbrev SignGroup (k : ℕ) := Fin k → ℤˣ

/-- The real value of an integer unit. -/
def realSign (u : ℤˣ) : ℝ := (u : ℤ)

@[simp] theorem realSign_one : realSign 1 = 1 := by simp [realSign]

@[simp] theorem realSign_neg_one : realSign (-1) = -1 := by simp [realSign]

theorem realSign_mul (u v : ℤˣ) : realSign (u * v) = realSign u * realSign v := by
  simp [realSign]

theorem norm_realSign (u : ℤˣ) : ‖realSign u‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- Independent sign changes on the ambient Euclidean blocks. -/
def sourceL (g : SignGroup k) : SphereAmbient n →L[ℝ] SphereAmbient n :=
  ContinuousLinearMap.pi fun i => realSign (g i) • ContinuousLinearMap.proj i

@[simp] theorem sourceL_apply (g : SignGroup k) (z : SphereAmbient n) (i : Fin k) :
    sourceL n g z i = realSign (g i) • z i := rfl

theorem sourceL_one (z : SphereAmbient n) : sourceL n 1 z = z := by
  ext i j
  simp

theorem sourceL_mul (g h : SignGroup k) (z : SphereAmbient n) :
    sourceL n (g * h) z = sourceL n g (sourceL n h z) := by
  ext i j
  simp [realSign_mul, mul_smul]

/-- The character action in the target. -/
def targetL (g : SignGroup k) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun j => (∏ i ∈ χ j, realSign (g i)) * v j
      map_add' := by intro v w; ext j; simp [mul_add]
      map_smul' := by intro a v; ext j; simp; ring }

@[simp] theorem targetL_apply (g : SignGroup k) (v : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    targetL χ g v j = (∏ i ∈ χ j, realSign (g i)) * v j := rfl

theorem targetL_one (v : EuclideanSpace ℝ (Fin N)) : targetL χ 1 v = v := by
  ext j
  simp

theorem targetL_mul (g h : SignGroup k) (v : EuclideanSpace ℝ (Fin N)) :
    targetL χ (g * h) v = targetL χ g (targetL χ h v) := by
  ext j
  simp [realSign_mul, prod_mul_distrib, mul_assoc]

/-- Each character action is a continuous linear automorphism. -/
def targetEquiv (g : SignGroup k) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun := targetL χ g
  invFun := targetL χ g⁻¹
  map_add' := (targetL χ g).map_add
  map_smul' := (targetL χ g).map_smul
  left_inv := fun v => by rw [← targetL_mul, inv_mul_cancel, targetL_one]
  right_inv := fun v => by rw [← targetL_mul, mul_inv_cancel, targetL_one]
  continuous_toFun := (targetL χ g).continuous
  continuous_invFun := (targetL χ g⁻¹).continuous

@[simp] theorem targetEquiv_apply (g : SignGroup k) (v : EuclideanSpace ℝ (Fin N)) :
    targetEquiv χ g v = targetL χ g v := rfl

@[simp] theorem targetEquiv_symm_apply (g : SignGroup k) (v : EuclideanSpace ℝ (Fin N)) :
    (targetEquiv χ g).symm v = targetL χ g⁻¹ v := rfl

/-- The sign action on the source and the prescribed character action on the target. -/
def action : Hyperoctahedral.GrpAct (SignGroup k) (SphereAmbient n)
    (EuclideanSpace ℝ (Fin N)) where
  A := sourceL n
  T := targetL χ
  A_one := sourceL_one n
  A_mul := sourceL_mul n
  T_one := targetL_one χ
  T_mul := targetL_mul χ

/-- The sign action is free at every point of the sphere product. -/
theorem action_free {z : SphereAmbient n} (hz : ∀ i, ‖z i‖ = 1) :
    (action n χ).Free z := by
  intro g hg hfix
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ 1 := by
    by_contra! h
    exact hg (funext h)
  have hgi : g i = -1 := (Int.units_eq_one_or (g i)).resolve_left hi
  have heq : -z i = z i := by
    have := congrFun hfix i
    simpa [action, hgi] using this
  have hzero : z i = 0 := by
    ext j
    exact neg_eq_self.mp (congrArg (fun v : EuclideanSpace ℝ (Fin (n i + 1)) => v j) heq)
  have := hz i
  simp [hzero] at this

/-- Forgetting the unit-length conditions of the sphere product. -/
def ambient (x : ∀ i, Examples.Sphere (n i)) : SphereAmbient n := fun i => (x i).1

theorem continuous_ambient : Continuous (ambient n) := by
  exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

theorem norm_ambient (x : ∀ i, Examples.Sphere (n i)) (i : Fin k) :
    ‖ambient n x i‖ = 1 := mem_sphere_zero_iff_norm.1 (x i).2

theorem ambient_injective : Function.Injective (ambient n) := by
  intro x y h
  funext i
  exact Subtype.ext (congrFun h i)

/-- Sign changes on the product of spheres. -/
def sphereAction (g : SignGroup k) (x : ∀ i, Examples.Sphere (n i)) :
    ∀ i, Examples.Sphere (n i) := fun i => if g i = 1 then x i else -x i

theorem ambient_sphereAction (g : SignGroup k) (x : ∀ i, Examples.Sphere (n i)) :
    ambient n (sphereAction n g x) = sourceL n g (ambient n x) := by
  funext i
  rcases Int.units_eq_one_or (g i) with hi | hi <;>
    simp [ambient, sphereAction, hi]

theorem sphereAction_one (x : ∀ i, Examples.Sphere (n i)) : sphereAction n 1 x = x := by
  funext i
  simp [sphereAction]

theorem sphereAction_mul (g h : SignGroup k) (x : ∀ i, Examples.Sphere (n i)) :
    sphereAction n (g * h) x = sphereAction n g (sphereAction n h x) := by
  apply ambient_injective n
  simp only [ambient_sphereAction, sourceL_mul]

theorem sphereAction_single (i : Fin k) (x : ∀ i, Examples.Sphere (n i)) :
    sphereAction n (Pi.mulSingle i (-1)) x = Function.update x i (-x i) := by
  funext l
  by_cases hl : l = i
  · subst l
    simp [sphereAction]
  · simp [sphereAction, Pi.mulSingle_eq_of_ne hl, Function.update_of_ne hl]

theorem targetL_single (i : Fin k) (v : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    targetL χ (Pi.mulSingle i (-1)) v j = (if i ∈ χ j then -1 else 1) * v j := by
  simp only [targetL_apply]
  have he (l : Fin k) : realSign ((Pi.mulSingle i (-1) : SignGroup k) l) =
      if l = i then -1 else 1 := by
    by_cases hl : l = i
    · subst l; simp
    · simp [hl]
  simp [he]

theorem targetEquiv_single (i : Fin k) (v : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    targetEquiv χ (Pi.mulSingle i (-1)) v j =
      (if i ∈ χ j then -1 else 1) * v j := targetL_single χ i v j

/-- Equivariance for the generators implies equivariance for the full sign group. -/
theorem equivariant_of_generators
    {F : (∀ i, Examples.Sphere (n i)) → EuclideanSpace ℝ (Fin N)}
    (heq : ∀ x i j, F (Function.update x i (-x i)) j =
      (if i ∈ χ j then -1 else 1) * F x j) :
    ∀ g x, F (sphereAction n g x) = targetL χ g (F x) := by
  intro g
  apply Pi.mulSingle_induction
    (fun g : SignGroup k => ∀ x, F (sphereAction n g x) = targetL χ g (F x)) g
  · intro x
    rw [sphereAction_one, targetL_one]
  · intro g h hg hh x
    rw [sphereAction_mul, hg, hh, targetL_mul]
  · intro i u
    rcases Int.units_eq_one_or u with rfl | rfl
    · intro x
      simp only [Pi.mulSingle_one, sphereAction_one, targetL_one]
    · intro x
      rw [sphereAction_single]
      ext j
      rw [targetL_single]
      exact heq x i j

/-- An equivariant map from a product of spheres extends equivariantly to its Euclidean
ambient space. This is the extension used before the avoidance argument in Lemma 2.3 of
arXiv:1902.00935. -/
theorem exists_equivariant_extension
    (F : (∀ i, Examples.Sphere (n i)) → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (heq : ∀ x i j, F (Function.update x i (-x i)) j =
      (if i ∈ χ j then -1 else 1) * F x j) :
    ∃ f : SphereAmbient n → EuclideanSpace ℝ (Fin N), Continuous f ∧
      (∀ g z, f (sourceL n g z) = targetL χ g (f z)) ∧
      ∀ x, f (ambient n x) = F x := by
  let S : Set (SphereAmbient n) := {z | ∀ i, ‖z i‖ = 1}
  have hS : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq (continuous_norm.comp (continuous_apply i)) continuous_const
  let toSphere : S → ∀ i, Examples.Sphere (n i) := fun z i =>
    ⟨z.1 i, mem_sphere_zero_iff_norm.2 (z.2 i)⟩
  have hto : Continuous toSphere := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  let F₀ : C(S, EuclideanSpace ℝ (Fin N)) := ⟨F ∘ toSphere, hF.comp hto⟩
  obtain ⟨f, hf⟩ := F₀.exists_restrict_eq hS
  have hfS (x : ∀ i, Examples.Sphere (n i)) : f (ambient n x) = F x := by
    exact DFunLike.congr_fun hf ⟨ambient n x, norm_ambient n x⟩
  have hX : IsGroupAct (fun g : SignGroup k => sourceL n g) :=
    ⟨sourceL_one n, sourceL_mul n⟩
  have hV : IsLinearGroupAct (fun g : SignGroup k => (targetL χ g).toLinearMap) :=
    ⟨targetL_one χ, targetL_mul χ⟩
  refine ⟨groupAverage (fun g => sourceL n g) (fun g => (targetL χ g).toLinearMap) f,
    continuous_groupAverage (fun g => (sourceL n g).continuous)
      (fun g => (targetL χ g).continuous) f.continuous,
    groupAverage_equivariant hX hV f, ?_⟩
  intro x
  rw [groupAverage_eq_of_equivariant hV]
  · exact hfS x
  · intro g
    rw [← ambient_sphereAction, hfS, equivariant_of_generators n χ heq, hfS]
    rfl

/-- A continuous homotopy between equivariant sphere-product maps can be approximated
uniformly by an equivariant homotopy that has no zeros where two coordinates vanish.
The target may have any dimension at least `∑ i, n i`. This is the perturbation used in
the proof of Lemma 2.3 of arXiv:1902.00935. -/
theorem exists_avoiding_homotopy (hdim : (∑ i, n i) ≤ N)
    (F G : (∀ i, Examples.Sphere (n i)) → EuclideanSpace ℝ (Fin N))
    (hF : Continuous F) (hG : Continuous G)
    (heF : ∀ x i j, F (Function.update x i (-x i)) j =
      (if i ∈ χ j then -1 else 1) * F x j)
    (heG : ∀ x i j, G (Function.update x i (-x i)) j =
      (if i ∈ χ j then -1 else 1) * G x j)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ × (∀ i, Examples.Sphere (n i)) → EuclideanSpace ℝ (Fin N), Continuous H ∧
      (∀ t x i j, H (t, Function.update x i (-x i)) j =
        (if i ∈ χ j then -1 else 1) * H (t, x) j) ∧
      (∀ t x, ‖H (t, x) - ((1 - t) • F x + t • G x)‖ < η) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ambient n x ∈ badSphereSet n → H (t, x) ≠ 0 := by
  obtain ⟨f, hf, hef, hfF⟩ := exists_equivariant_extension n χ F hF heF
  obtain ⟨g, hg, heg, hgG⟩ := exists_equivariant_extension n χ G hG heG
  let H : ℝ × SphereAmbient n → EuclideanSpace ℝ (Fin N) :=
    fun p => (1 - p.1) • f p.2 + p.1 • g p.2
  have hH : Continuous H :=
    ((continuous_const.sub continuous_fst).smul (hf.comp continuous_snd)).add
      (continuous_fst.smul (hg.comp continuous_snd))
  have heH : (action n χ).Equivariant H := by
    intro a t z
    simp only [H, action, hef, heg, map_add, map_smul]
  obtain ⟨H', hH', heH', hnear, hno⟩ := (action n χ).exists_avoid hH heH
    (isCompact_badSphereSet n)
    (fun z hz => action_free n χ (norm_eq_one_of_mem_badSphereSet n hz))
    (fun q hq => dense_compl_image_badSphereSet n (by simpa using hdim) hq) hη
  refine ⟨fun p => H' (p.1, ambient n p.2),
    hH'.comp (continuous_fst.prodMk ((continuous_ambient n).comp continuous_snd)),
    ?_, ?_, ?_⟩
  · intro t x i j
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v j)
      (heH' (Pi.mulSingle i (-1)) t (ambient n x))
    simpa only [action, ← ambient_sphereAction, sphereAction_single, targetL_single] using h
  · intro t x
    simpa only [H, hfF, hgG] using hnear (t, ambient n x)
  · intro t ht x hx
    exact hno t ht (ambient n x) hx

end TopComb.Products.RamosAvoid
