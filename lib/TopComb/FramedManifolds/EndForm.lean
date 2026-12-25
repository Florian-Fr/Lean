module

public import TopComb.FramedManifolds.Index
public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products

@[expose] public section

/-!
# The form of the end of a bordism

Let `U` have the cohomology of finitely many copies `sⱼ : M → U` of `M`, let `i : U → Z` be a map
and `φ` a functional on `H²ᵐ(M; ℝ)`, `m` even. If `∑ⱼ φ(xⱼ²) = 0` for the restrictions `xⱼ` of the
classes `x ∈ Hᵐ(Z; ℝ)`, and if a class of `U` extends to `Z` as soon as it is orthogonal to all
classes that extend, for a functional on `H²ᵐ(U; ℝ)`, then the index of `M` with respect to `φ` is
`0` (`TopComb.FramedManifolds.cupIndex_eq_zero_of_end`).
-/

noncomputable section

open CategoryTheory Limits Module Set TauCeti Topology

namespace TopComb.FramedManifolds

section Copies

variable {k : Type} [CommRing k] {ι M U : Type} [TopologicalSpace M] [TopologicalSpace U]

/-- The restriction of the classes of `U` to the copies `sⱼ : M → U`. -/
def copiesPull (s : ι → C(M, U)) (n : ℕ) : AbsH k U n →ₗ[k] ι → AbsH k M n :=
  LinearMap.pi fun j => absPull (s j) n

@[simp]
theorem copiesPull_apply (s : ι → C(M, U)) (n : ℕ) (x : AbsH k U n) (j : ι) :
    copiesPull s n x j = absPull (s j) n x := rfl

/-- The inclusion of the `j`-th copy of `M` in a disjoint union of copies of `M`. -/
def copyMap (ι M : Type) [TopologicalSpace M] (j : ι) : C(M, Σ _ : ι, M) :=
  ContinuousMap.sigmaMk (X := fun _ : ι => M) j

/-- The cohomology of a disjoint union of copies of `M` is the product of copies of the cohomology
of `M`. -/
theorem bijective_copiesPull_sigma (ι M : Type) [TopologicalSpace M] (n : ℕ) :
    Function.Bijective (copiesPull (k := k)
      (copyMap ι M) n) := by
  have h := isLimitFanSingularCohomology (fun _ : ι => TopCat.of M) (ModuleCat.{0} k)
    (ModuleCat.of k k) k (ModuleCat.of k k) n
  let e := h.conePointUniqueUpToIso
    (ModuleCat.productConeIsLimit fun _ : ι => ModuleCat.of k (AbsH k M n))
  have he (x : AbsH k (Σ _ : ι, M) n) : e.hom x = copiesPull (copyMap ι M) n x :=
    funext fun j => ConcreteCategory.congr_hom (h.conePointUniqueUpToIso_hom_comp
      (ModuleCat.productConeIsLimit fun _ : ι => ModuleCat.of k (AbsH k M n)) ⟨j⟩) x
  have hb := (ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance
  exact (show ⇑(e.hom) = _ from funext he) ▸ hb

/-- **Spaces that are homotopy equivalent to copies of `M`**: let `g : U → ⊔ M` be a map that is a
homotopy inverse of the map given by `sⱼ : M → U`. Then the restrictions to the copies identify the
cohomology of `U` with the product of copies of the cohomology of `M`. -/
theorem bijective_copiesPull (s : ι → C(M, U)) (g : C(U, Σ _ : ι, M))
    (h₁ : ∀ j m, g (s j m) = ⟨j, m⟩)
    (H : (ContinuousMap.id U).Homotopy
      ((⟨fun z : Σ _ : ι, M => s z.1 z.2, continuous_sigma fun j => (s j).continuous⟩ :
        C(Σ _ : ι, M, U)).comp g)) (n : ℕ) :
    Function.Bijective (copiesPull (k := k) s n) := by
  let S : C(Σ _ : ι, M, U) :=
    ⟨fun z => s z.1 z.2, continuous_sigma fun j => (s j).continuous⟩
  have hS : g.comp S = ContinuousMap.id _ := ContinuousMap.ext fun z => h₁ z.1 z.2
  have hb : Function.Bijective (absPull (k := k) S n) := by
    refine Function.bijective_iff_has_inverse.2 ⟨absPull g n, fun x => ?_, fun x => ?_⟩
    · rw [absPull_absPull]
      exact (LinearMap.congr_fun (absPull_eq_of_homotopy (k := k) H n) x).symm.trans
        (absPull_id n x)
    · rw [absPull_absPull, hS, absPull_id]
  have h := (bijective_copiesPull_sigma (k := k) ι M n).comp hb
  convert h using 1
  refine funext fun x => funext fun j => ?_
  exact (absPull_absPull (copyMap ι M j) S n x).symm

end Copies

section Form

variable {ι M U Z : Type} [Fintype ι] [Nonempty ι] [TopologicalSpace M] [TopologicalSpace U]
  [TopologicalSpace Z] {m d : ℕ}

theorem absPull_cohomologyCup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {k : Type} [CommRing k] {p q n : ℕ} (h : p + q = n) (a : AbsH k Y p) (b : AbsH k Y q) :
    absPull f n (cohomologyCup h a b) = cohomologyCup h (absPull f p a) (absPull f q b) :=
  cohomologyMap_cup (TopCat.ofHom f) h a b

/-- **The index of the end of a bordism.** Let `i : U → Z` be a map and let `sⱼ : M → U` be maps
that identify the cohomology of `U` with the product of finitely many copies of the cohomology of
`M`. Suppose that every class of `Hᵐ(U; ℝ)` that is orthogonal for `Λ` to the classes from `Z` comes
from `Z`, that every functional on `H²ᵐ(M; ℝ)` is a multiple of `φ`, and that the sum of the values
of `φ` on the restrictions of a class of `H²ᵐ(Z; ℝ)` to the copies is zero. Then the index of `M`
with respect to every functional is `0`. -/
theorem cupIndex_eq_zero_of_end (hm : Even m) (h : m + m = d) [FiniteDimensional ℝ (AbsH ℝ M m)]
    (s : ι → C(M, U)) (hs : ∀ n, Function.Bijective (copiesPull (k := ℝ) s n)) (i : C(U, Z))
    (Λ : AbsH ℝ U d →ₗ[ℝ] ℝ)
    (hΛ : ∀ a : AbsH ℝ U m, (∀ b : AbsH ℝ Z m, Λ (cohomologyCup h a (absPull i m b)) = 0) →
      ∃ c, absPull i m c = a)
    (φ : AbsH ℝ M d →ₗ[ℝ] ℝ) (hφ : ∀ μ : AbsH ℝ M d →ₗ[ℝ] ℝ, ∃ c : ℝ, μ = c • φ)
    (hZ : ∀ x : AbsH ℝ Z d, ∑ j, φ (absPull (i.comp (s j)) d x) = 0) (μ : AbsH ℝ M d →ₗ[ℝ] ℝ) :
    cupIndex h μ = 0 := by
  classical
  obtain ⟨c, rfl⟩ := hφ μ
  refine cupIndex_smul_eq_zero h ?_ c
  let Q : QuadraticForm ℝ (ι → AbsH ℝ M m) := QuadraticMap.pi fun _ => cupForm h φ
  have hQ (v : ι → AbsH ℝ M m) : Q v = ∑ j, φ (cohomologyCup h (v j) (v j)) :=
    QuadraticMap.pi_apply _ _
  suffices hQ0 : quadIndex Q = 0 by
    rw [quadIndex_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hQ0
    exact (mul_eq_zero.1 hQ0).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  let em := LinearEquiv.ofBijective _ (hs m)
  let ed := LinearEquiv.ofBijective _ (hs d)
  let L : Submodule ℝ (ι → AbsH ℝ M m) := LinearMap.range (copiesPull s m ∘ₗ absPull i m)
  let β : (ι → AbsH ℝ M m) →ₗ[ℝ] (ι → AbsH ℝ M m) →ₗ[ℝ] ℝ :=
    ((cohomologyCup h).compl₁₂ em.symm.toLinearMap em.symm.toLinearMap).compr₂ Λ
  have hβ (a b) : β a b = Λ (cohomologyCup h (em.symm a) (em.symm b)) := rfl
  -- the functional `Λ` is a combination of the functionals `φ` of the copies
  choose γ hγ using fun j =>
    hφ (Λ ∘ₗ ed.symm.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ : ι => AbsH ℝ M d) j)
  have hΛ' (w : AbsH ℝ U d) : Λ w = ∑ j, γ j * φ (absPull (s j) d w) := by
    have h₁ : w =
        ed.symm (∑ j, LinearMap.single ℝ (fun _ => AbsH ℝ M d) j (absPull (s j) d w)) := by
      refine (ed.symm_apply_eq.2 ?_).symm
      exact LinearMap.sum_single_apply _ (copiesPull s d w)
    conv_lhs => rw [h₁, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => LinearMap.congr_fun (hγ j) _
  have hem (a : ι → AbsH ℝ M m) (j : ι) : absPull (s j) m (em.symm a) = a j :=
    congrFun (em.apply_symm_apply a) j
  have hβ' (a b) : β a b = ∑ j, γ j * φ (cohomologyCup h (a j) (b j)) := by
    rw [hβ, hΛ']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [absPull_cohomologyCup, hem, hem]
  refine quadIndex_eq_zero_of_orthogonal (L := L) ?_ β ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [hQ, ← hZ (cohomologyCup h x x)]
    refine Finset.sum_congr rfl fun j _ => congrArg φ ?_
    rw [absPull_cohomologyCup, ← absPull_absPull]
    rfl
  · intro a ha
    obtain ⟨c, hc⟩ := hΛ (em.symm a) fun b => by
      have h₁ := ha _ ⟨b, rfl⟩
      rw [hβ] at h₁
      rwa [show em.symm ((copiesPull s m ∘ₗ absPull i m) b) = absPull i m b from
        em.symm_apply_apply _] at h₁
    exact ⟨c, (congrArg em hc).trans (em.apply_symm_apply a)⟩
  · intro b hb
    have h₁ (j : ι) (x : AbsH ℝ M m) : φ (cohomologyCup h (b j) x) = 0 := by
      have h₂ : QuadraticMap.polar Q b (Pi.single j x) = 0 := by
        obtain ⟨h₃, h₄⟩ := QuadraticMap.mem_radical_iff'.1 hb
        rw [QuadraticMap.polar, h₄, h₃, sub_zero, sub_self]
      have h₃ : QuadraticMap.polar Q b (Pi.single j x) =
          2 * φ (cohomologyCup h (b j) x) := by
        rw [QuadraticMap.polar, hQ, hQ, hQ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single j]
        · rw [Pi.add_apply, Pi.single_eq_same, map_add, LinearMap.map_add₂, LinearMap.map_add₂,
            cohomologyCup_comm h h x (b j), (hm.mul_right m).neg_one_pow, one_smul]
          simp only [map_add]
          ring
        · intro l _ hl
          rw [Pi.add_apply, Pi.single_eq_of_ne hl, add_zero, map_zero, map_zero]
          ring
        · exact fun hj => absurd (Finset.mem_univ j) hj
      have h₄ := h₃.symm.trans h₂
      linarith
    refine fun a => ⟨?_, ?_⟩
    · rw [hβ']
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [cohomologyCup_comm h h (b j) (a j), (hm.mul_right m).neg_one_pow, one_smul, h₁, mul_zero]
    · rw [hβ']
      exact Finset.sum_eq_zero fun j _ => by rw [h₁, mul_zero]

end Form

end TopComb.FramedManifolds
