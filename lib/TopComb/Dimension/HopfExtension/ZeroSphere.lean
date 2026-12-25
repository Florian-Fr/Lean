module

public import TopComb.Dimension.HopfExtension.RelativeCochains
public import TopComb.Cech.Bockstein
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Relative cohomology in degree one and separation, with integral coefficients

Let `X` be a space and let `K₀` and `K₁` be disjoint closed subsets with `Ȟ¹(X, K₀ ∪ K₁; ℤ) = 0`.

* `HopfExtension.exists_isClopen_separation`: an open and closed set contains `K₁` and does not
  meet `K₀`. The version for coefficients with nonzero `Ȟ⁰` of a point on paracompact spaces is
  `Cech.exists_isClopen_of_subsingleton_cohomology_one`.
* `HopfExtension.exists_zeroSphere_extension`: Hopf's extension theorem for maps into `S⁰`.

For the proof the characteristic function of `K₁` is a function on the vertices of the nerve of a
covering whose coboundary vanishes on the simplices that meet `K₀ ∪ K₁`. After a correction it
becomes locally constant.
-/

noncomputable section

open Finset Topology Metric
open TopComb.NerveMaps TopComb.AlexanderSpanier

namespace TopComb.HopfExtension

universe u

variable {X : Type u} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- The coboundary of a function of one variable. -/
theorem coboundary_one {M : Type*} [AddCommGroup M] (φ : X → M) (a : Fin 2 → X) :
    coboundary (fun a : Fin 1 → X => φ (a 0)) a = φ (a 1) - φ (a 0) := by
  rw [coboundary, Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • φ (a 1) + (-1 : ℤ) ^ 1 • φ (a 0) = _
  simp [sub_eq_add_neg]

/-- **Separation by an open and closed set** if `Ȟ¹(X, K₀ ∪ K₁; ℤ) = 0`. -/
theorem exists_isClopen_separation {K₀ K₁ : Set X} (h₀ : IsClosed K₀) (h₁ : IsClosed K₁)
    (hd : Disjoint K₀ K₁)
    (h : Subsingleton (Cech.cohomology PUnit.{1} X (K₀ ∪ K₁) Cech.intCoeff.{u} 1)) :
    ∃ U : Set X, IsClopen U ∧ K₁ ⊆ U ∧ Disjoint U K₀ := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let u : PointCovering X := ⟨fun x => (if x ∈ K₀ then Set.univ else K₀ᶜ) ∩
    (if x ∈ K₁ then Set.univ else K₁ᶜ), fun x => by
      refine IsOpen.inter ?_ ?_
      · split_ifs
        exacts [isOpen_univ, h₀.isOpen_compl]
      · split_ifs
        exacts [isOpen_univ, h₁.isOpen_compl], fun x => by
      constructor <;> split_ifs with hx
      exacts [trivial, hx, trivial, hx]⟩
  have hu₀ {p x : X} (hp : p ∈ u.sets x) (hpK : p ∈ K₀) : x ∈ K₀ := by
    by_contra hx
    have := hp.1
    rw [ite_eq_right hx] at this
    exact this hpK
  have hu₁ {p x : X} (hp : p ∈ u.sets x) (hpK : p ∈ K₁) : x ∈ K₁ := by
    by_contra hx
    have := hp.2
    rw [ite_eq_right hx] at this
    exact this hpK
  let e (x : X) : ℤ := if x ∈ K₁ then 1 else 0
  obtain ⟨u', hu, b, hb, hbA⟩ := relVanishes_of_subsingleton h u
    (coboundary fun a : Fin 1 → X => e (a 0))
    (fun a _ => congrFun (coboundary_coboundary _) a) fun a ha => by
      obtain ⟨-, p, hp, hpA⟩ := ha
      have hp' (j : Fin 2) : p ∈ u.sets (a j) :=
        Set.mem_iInter₂.1 hp (a j) (mem_image_of_mem a (mem_univ j))
      rw [coboundary_one, sub_eq_zero]
      rcases hpA with hp0 | hp1
      · have h2 (j : Fin 2) : e (a j) = 0 :=
          ite_eq_right (Set.disjoint_left.1 hd (hu₀ (hp' j) hp0))
        rw [h2, h2]
      · have h2 (j : Fin 2) : e (a j) = 1 := ite_eq_left (hu₁ (hp' j) hp1)
        rw [h2, h2]
  let g (x : X) : ℤ := e x - b fun _ => x
  have hlt {x y p : X} (hx : p ∈ u'.sets x) (hy : p ∈ u'.sets y) (hxy : x < y) : g x = g y := by
    have h2 := hb ![x, y] ⟨Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exact hxy, univ_nonempty.image _, p, Set.mem_iInter₂.2 fun w hw => by
        obtain ⟨j, -, rfl⟩ := mem_image.1 hw
        fin_cases j
        exacts [hx, hy]⟩
    have h3 : b = fun a : Fin 1 → X => (fun x => b fun _ => x) (a 0) :=
      funext fun a => congrArg b (funext fun j => congrArg a (Fin.ext (by omega)))
    have h4 : coboundary b ![x, y] = b (fun _ => y) - b fun _ => x :=
      (congrArg (fun φ => coboundary φ ![x, y]) h3).trans (coboundary_one (fun x => b fun _ => x) _)
    rw [h4, coboundary_one] at h2
    simp only [Matrix.cons_val] at h2
    simp only [g]
    linarith
  have hg {x p : X} (hx : p ∈ u'.sets x) : g p = g x := by
    rcases lt_trichotomy p x with h2 | h2 | h2
    · exact hlt (u'.mem p) hx h2
    · rw [h2]
    · exact (hlt hx (u'.mem p) h2).symm
  have hloc : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    Filter.eventually_of_mem ((u'.isOpen x).mem_nhds (u'.mem x)) fun p hp => hg hp
  have hbK {x : X} (hx : x ∈ K₀ ∪ K₁) : b (fun _ => x) = 0 :=
    hbA _ ⟨univ_nonempty.image _, x, Set.mem_iInter₂.2 fun w hw => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 hw
      exact u'.mem x, hx⟩
  refine ⟨g ⁻¹' {1}, hloc.isClopen_fiber 1, fun x hx => ?_, Set.disjoint_left.2 fun x hx hx0 => ?_⟩
  · change e x - b (fun _ => x) = 1
    rw [hbK (Or.inr hx), show e x = 1 from ite_eq_left hx, sub_zero]
  · have h2 : e x - b (fun _ => x) = 1 := hx
    rw [hbK (Or.inl hx0), show e x = 0 from ite_eq_right (Set.disjoint_left.1 hd hx0)] at h2
    omega

/-- **Hopf's extension theorem for `S⁰`.** Let `A ⊆ X` be closed. If `Ȟ¹(X, A; ℤ) = 0`, then every
map from `A` to `S⁰` extends to `X`. -/
theorem exists_zeroSphere_extension {A : Set X} (hA : IsClosed A)
    (h : Subsingleton (Cech.cohomology PUnit.{1} X A Cech.intCoeff.{u} 1))
    (φ : C(A, sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) :
    ∃ F : C(X, sphere (0 : EuclideanSpace ℝ (Fin 1)) 1), ∀ a : A, F a = φ a := by
  classical
  let y₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hy (y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : y = y₀ ∨ y = -y₀ := by
    have h1 : |y.1 0| = 1 := by
      have := mem_sphere_zero_iff_norm.1 y.2
      rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
        Real.norm_eq_abs] at this
    rcases eq_or_eq_neg_of_abs_eq h1 with h2 | h2
    · refine Or.inl (Subtype.ext (PiLp.ext fun i => ?_))
      rw [Subsingleton.elim i 0, h2]
      simp [y₀]
    · refine Or.inr (Subtype.ext (PiLp.ext fun i => ?_))
      rw [Subsingleton.elim i 0, h2]
      simp [y₀]
  have hne : y₀ ≠ -y₀ := fun h1 => by
    have h2 := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 => y.1 0) h1
    simp [y₀] at h2
    norm_num at h2
  let K (y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : Set X := Subtype.val '' (φ ⁻¹' {y})
  have hK (y) : IsClosed (K y) :=
    hA.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage φ.continuous)
  have hd : Disjoint (K (-y₀)) (K y₀) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', haa⟩
    obtain rfl := Subtype.val_injective haa
    exact hne (Eq.trans (Eq.symm ha') ha)
  have hun : K (-y₀) ∪ K y₀ = A := by
    ext x
    constructor
    · rintro (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) <;> exact a.2
    · intro hx
      rcases hy (φ ⟨x, hx⟩) with h1 | h1
      · exact Or.inr ⟨_, h1, rfl⟩
      · exact Or.inl ⟨_, h1, rfl⟩
  obtain ⟨U, hU, h1, h2⟩ := exists_isClopen_separation (hK (-y₀)) (hK y₀) hd (by rwa [hun])
  refine ⟨⟨fun x => if x ∈ U then y₀ else -y₀, ?_⟩, fun a => ?_⟩
  · refine Continuous.if (fun x hx => ?_) continuous_const continuous_const
    have : x ∈ frontier U := hx
    rw [hU.frontier_eq] at this
    exact this.elim
  · change (if a.1 ∈ U then y₀ else -y₀) = φ a
    rcases hy (φ a) with h3 | h3
    · rw [ite_eq_left (h1 ⟨a, h3, rfl⟩), h3]
    · rw [ite_eq_right (Set.disjoint_right.1 h2 ⟨a, h3, rfl⟩), h3]

end TopComb.HopfExtension
