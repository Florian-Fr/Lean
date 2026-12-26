module

public import TopComb.Laplacian.Cochains
public import TopComb.LinAlg.EquivOfKerEq
public import TopComb.GraphComplexes.AlexanderDuality
public import TopComb.Simplicial.Homology.RedHomVanishing
public import TopComb.Simplicial.SubcomplexHomology

/-!
# The combinatorial Hodge theorem

For every weight on a finite complex `S`, the kernel of the combinatorial Laplacian in degree `k` is
isomorphic to the reduced cohomology `H̃^k(S; ℝ)`. This is a theorem of B. Eckmann, *Harmonische
Funktionen und Randwertaufgaben in einem Komplex*, Comment. Math. Helv. 17 (1944/45).

* `cohomologyEquiv`: the cohomology of the spaces `Cochain W n` is the reduced simplicial cohomology
  `SetChain.RedCohom ℝ S k`;
* `hodgeEquiv`: **the combinatorial Hodge theorem**, `ker Δ_k ≃ H̃^k(S; ℝ)`;
* `finrank_ker_laplacian`: `dim ker Δ_k = dim H̃_k(S; ℝ)`;
* `hZero_iff_not_hasEigenvalue_zero`: `H̃_k(S; ℝ) = 0` if and only if `0` is not an eigenvalue of
  `Δ_k`, and `HasSpectralBound.hZero`: positive lower bounds for the eigenvalues give
  `H̃_k(S; ℝ) = 0`; `HasSpectralBound.hZero_rat` is the same for rational coefficients;
* `redHomEquivSingular`: for an abstract simplicial complex `K` the reduced simplicial homology is
  the singular homology of `|K|` in positive degrees;
* `finrank_ker_laplacian_singular`: `dim ker Δ_k = dim H_k(|K|; ℝ)` for `k ≥ 1`.
-/

@[expose] public section

noncomputable section

open Module Finset CategoryTheory

namespace TopComb.Laplacian

open Cochain

variable {α : Type*} [LinearOrder α] {S : Set (Finset α)}

theorem pair_bdFace_eq_cobd (φ : Finset α → ℝ) (s : Finset α) :
    SetChain.pair ℝ φ (SetChain.bdFace ℝ s) = SetChain.cobd φ s := SetChain.pair_bdFace φ s

theorem mem_cocycles_iff {k : ℕ} {φ : Finset α → ℝ} :
    φ ∈ SetChain.cocycles ℝ S k ↔ ∀ t ∈ S, #t = k + 2 → SetChain.cobd φ t = 0 :=
  ⟨fun h t h1 h2 => (pair_bdFace_eq_cobd φ t).symm.trans (h t ⟨h1, h2⟩),
    fun h t ht => (pair_bdFace_eq_cobd φ t).trans (h t ht.1 ht.2)⟩

theorem mem_coboundaries_iff {k : ℕ} {φ : Finset α → ℝ} :
    φ ∈ SetChain.coboundaries ℝ S k ↔
      ∃ ψ : Finset α → ℝ, ∀ t ∈ S, #t = k + 1 → φ t = SetChain.cobd ψ t :=
  ⟨fun ⟨ψ, h⟩ => ⟨ψ, fun t h1 h2 => (h t ⟨h1, h2⟩).trans (pair_bdFace_eq_cobd ψ t)⟩,
    fun ⟨ψ, h⟩ => ⟨ψ, fun t ht => (h t ht.1 ht.2).trans (pair_bdFace_eq_cobd ψ t).symm⟩⟩

theorem cobd_restrict (W : FaceWeight S) {n : ℕ} (φ : Finset α → ℝ) {t : Finset α} (ht : t ∈ S)
    (hc : #t = n + 1) : SetChain.cobd (restrict W n φ) t = SetChain.cobd φ t :=
  cobd_congr fun v hv => restrict_apply_of_mem φ (W.mem_of_subset ht (Finset.erase_subset v t)) (by
    rw [Finset.card_erase_of_mem hv, hc, Nat.add_sub_cancel])

theorem d_restrict (W : FaceWeight S) {n : ℕ} (φ : Finset α → ℝ) :
    d W n (restrict W n φ) = restrict W (n + 1) (SetChain.cobd φ) :=
  Cochain.ext fun t ht hc => by
    rw [d_apply_of_mem _ ht, cobd_restrict W φ ht hc, restrict_apply_of_mem _ ht hc]

/-- The cohomology of the weighted cochain spaces is the reduced simplicial cohomology. -/
def cohomologyEquiv (W : FaceWeight S) (k : ℕ) :
    SetChain.RedCohom ℝ S k ≃ₗ[ℝ]
      LinearMap.ker (d W (k + 1)) ⧸
        (LinearMap.range (d W k)).submoduleOf (LinearMap.ker (d W (k + 1))) := by
  have hcoc : ∀ φ ∈ SetChain.cocycles ℝ S k,
      restrict W (k + 1) φ ∈ LinearMap.ker (d W (k + 1)) := by
    intro φ hφ
    rw [LinearMap.mem_ker, d_restrict]
    refine Cochain.ext fun t ht hc => ?_
    rw [restrict_apply_of_mem _ ht hc, mem_cocycles_iff.1 hφ t ht hc]
    rfl
  let Φ : SetChain.cocycles ℝ S k →ₗ[ℝ] LinearMap.ker (d W (k + 1)) :=
    (restrict W (k + 1)).restrict hcoc
  have hker : (SetChain.coboundaries ℝ S k).submoduleOf (SetChain.cocycles ℝ S k) =
      ((LinearMap.range (d W k)).submoduleOf (LinearMap.ker (d W (k + 1)))).comap Φ := by
    ext ⟨φ, hφ⟩
    change φ ∈ SetChain.coboundaries ℝ S k ↔ restrict W (k + 1) φ ∈ LinearMap.range (d W k)
    rw [mem_coboundaries_iff]
    constructor
    · rintro ⟨ψ, hψ⟩
      refine ⟨restrict W k ψ, ?_⟩
      rw [d_restrict]
      exact Cochain.ext fun t ht hc => by
        rw [restrict_apply_of_mem _ ht hc, restrict_apply_of_mem _ ht hc, hψ t ht hc]
    · rintro ⟨ψ, hψ⟩
      refine ⟨ψ, fun t ht hc => ?_⟩
      rw [← restrict_apply_of_mem (W := W) φ ht hc, ← hψ, d_apply_of_mem _ ht]
  refine LinearEquiv.ofBijective (Submodule.mapQ _ _ Φ hker.le) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, ← hker, Submodule.mkQ_map_self]
  · intro q
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h1 : φ.toFun ∈ SetChain.cocycles ℝ S k := mem_cocycles_iff.2 fun t ht _ => by
      rw [← d_apply_of_mem φ ht, hφ]; rfl
    refine ⟨Submodule.Quotient.mk ⟨φ, h1⟩, ?_⟩
    rw [Submodule.mapQ_apply]
    exact congrArg _ (Subtype.ext (restrict_coe φ))

variable [Fintype α]

/-- **The combinatorial Hodge theorem** (B. Eckmann, 1944/45): for every weight on the faces, the
kernel of the Laplacian in degree `k` is isomorphic to the reduced cohomology `H̃^k(S; ℝ)`. -/
def hodgeEquiv (W : FaceWeight S) (k : ℕ) :
    LinearMap.ker (laplacian W (k + 1)) ≃ₗ[ℝ] SetChain.RedCohom ℝ S k :=
  (harmonicEquiv (d_comp_d W k)).trans (cohomologyEquiv W k).symm

/-- The dimension of the space of harmonic cochains is the Betti number: `dim ker Δ_k =
dim H̃_k(S; ℝ)`. -/
theorem finrank_ker_laplacian (W : FaceWeight S) (k : ℕ) :
    finrank ℝ (LinearMap.ker (laplacian W (k + 1))) = finrank ℝ (SetChain.RedHom ℝ S k) := by
  rw [(hodgeEquiv W k).finrank_eq,
    (SetChain.redCohomDualEquiv (fun _ hs _ ht => W.mem_of_subset hs ht) k).finrank_eq,
    Subspace.dual_finrank_eq]

/-- `H̃_k(S; ℝ) = 0` if and only if there is no nonzero harmonic cochain. -/
theorem hZero_iff_ker_laplacian (W : FaceWeight S) (k : ℕ) :
    SetChain.HZero ℝ S k ↔ LinearMap.ker (laplacian W (k + 1)) = ⊥ := by
  rw [SetChain.hZero_iff_acyc, ← subsingleton_redHom_iff, ← Submodule.finrank_eq_zero (R := ℝ),
    finrank_ker_laplacian]
  have : Module.Finite ℝ (SetChain.RedHom ℝ S k) := inferInstance
  exact (Module.finrank_zero_iff (R := ℝ)).symm

theorem hZero_iff_not_hasEigenvalue_zero (W : FaceWeight S) (k : ℕ) :
    SetChain.HZero ℝ S k ↔ ¬ End.HasEigenvalue (laplacian W (k + 1)) 0 := by
  rw [hZero_iff_ker_laplacian W, End.hasEigenvalue_iff, End.eigenspace_zero, not_ne_iff]

/-- If all eigenvalues of the Laplacian in degree `k` are positive, then `H̃_k(S; ℝ) = 0`. -/
theorem HasSpectralBound.hZero {W : FaceWeight S} {k : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (h : HasSpectralBound W (k + 1) μ) : SetChain.HZero ℝ S k :=
  (hZero_iff_not_hasEigenvalue_zero W k).2 fun h0 => (h 0 h0).not_gt hμ

omit [Fintype α] in
/-- Reduced homology with real and with rational coefficients vanish together; here the direction
from real to rational coefficients. -/
theorem hZero_rat_of_hZero_real (hS : IsLowerSet S) {k : ℕ} (h : SetChain.HZero ℝ S k) :
    SetChain.HZero ℚ S k := by
  refine SetChain.hZero_rat_of_cocycle_real S k fun φ hφ => ?_
  have h1 : Subsingleton (SetChain.RedCohom ℝ S k) := by
    have := subsingleton_redHom_iff.2 ((SetChain.hZero_iff_acyc ℝ S k).1 h)
    exact (SetChain.redCohomDualEquiv (fun _ hs _ ht => hS ht hs) k).toEquiv.subsingleton
  have h2 := (Submodule.Quotient.mk_eq_zero _).1
    (Subsingleton.elim (Submodule.Quotient.mk (⟨φ, mem_cocycles_iff.2 hφ⟩ :
      SetChain.cocycles ℝ S k) : SetChain.RedCohom ℝ S k) 0)
  exact mem_coboundaries_iff.1 h2

/-- If all eigenvalues of the Laplacian in degree `k` are positive, then `H̃_k(S; ℚ) = 0`. -/
theorem HasSpectralBound.hZero_rat {W : FaceWeight S} {k : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (h : HasSpectralBound W (k + 1) μ) : SetChain.HZero ℚ S k :=
  hZero_rat_of_hZero_real W.isLowerSet (h.hZero hμ)

/-! ### Singular homology -/

section Singular

variable {β : Type} [LinearOrder β] (K : AbstractSimplicialComplex β) (R : Type) [CommRing R]

/-- The reduced simplicial homology of an abstract simplicial complex in degree `m + 1` is the
homology of the complex of ordered simplicial chains. -/
def redHomEquivOrdered (m : ℕ) : SetChain.RedHom R (SetChain.cxFaces K) (m + 1) ≃ₗ[R]
    (TauCeti.orderedSimplicialChainComplex K R).homology (m + 1) := by
  let C := TauCeti.orderedSimplicialChainComplex K R
  have hm : (ComplexShape.down ℕ).next (m + 1) = m := by simp
  -- the ordered cycles map onto both homology groups
  let A := LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) R m)
  let i₁ : A →ₗ[R] SetChain.cycles R (SetChain.cxFaces K) (m + 1) :=
    (SetChain.toSet K R (m + 1)).restrict fun y hy =>
      ⟨by rw [← SetChain.range_toSet]; exact ⟨y, rfl⟩, by
        rw [SetLike.mem_coe, LinearMap.mem_ker, ← SetChain.toSet_boundary, hy, map_zero]⟩
  let i₂ : A →ₗ[R] LinearMap.ker (C.d (m + 1) m).hom :=
    (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R (m + 1)).symm).hom.restrict
      fun y hy => by
        rw [LinearMap.mem_ker]
        exact (SetChain.orderedD_toC K m y).trans (by rw [hy]; exact map_zero _)
  have hi₁ : Function.Bijective i₁ := by
    constructor
    · intro y y' h
      exact Subtype.ext (SetChain.toSet_injective R (m + 1) (congrArg Subtype.val h))
    · intro z
      obtain ⟨y, hy⟩ : z.1 ∈ LinearMap.range (SetChain.toSet K R (m + 1)) := by
        rw [SetChain.range_toSet]; exact z.2.1
      refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
      refine SetChain.toSet_injective R m ?_
      rw [SetChain.toSet_boundary, hy, z.2.2, map_zero]
  let q₀ := C.moduleCatKerHomologyClass hm ∘ₗ i₂
  have hq₀ : Function.Surjective q₀ := by
    refine (C.moduleCatKerHomologyClass_surjective hm).comp fun z => ?_
    have h1 := SetChain.toC_ofC K (m + 1) z.1
    refine ⟨⟨SetChain.ofC K (m + 1) z.1, ?_⟩, Subtype.ext h1⟩
    refine SetChain.toC_injective K m ?_
    rw [← SetChain.orderedD_toC, h1]
    exact z.2.trans (map_zero _).symm
  let e := LinearEquiv.ofBijective i₁ hi₁
  let q : SetChain.cycles R (SetChain.cxFaces K) (m + 1) →ₗ[R] C.homology (m + 1) :=
    q₀ ∘ₗ e.symm.toLinearMap
  have hpq : LinearMap.ker (SetChain.homClass R (SetChain.cxFaces K) (m + 1)) =
      LinearMap.ker q := by
    ext z
    obtain ⟨y, rfl⟩ := e.surjective z
    rw [LinearMap.mem_ker, LinearMap.mem_ker, show q (e y) = q₀ y by
      simp only [q, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]]
    refine Iff.trans SetChain.homClass_eq_zero_iff
      (Iff.trans ?_ (SetChain.kerClass_eq_zero_iff K m (i₂ y)).symm)
    constructor
    · rintro ⟨c, hc, hcy⟩
      obtain ⟨c, rfl⟩ : c ∈ LinearMap.range (SetChain.toSet K R (m + 2)) := by
        rw [SetChain.range_toSet]; exact hc
      refine ⟨c, congrArg (SetChain.toC K (m + 1)) (SetChain.toSet_injective R (m + 1) ?_)⟩
      rw [SetChain.toSet_boundary]
      exact hcy
    · rintro ⟨c, hc⟩
      refine ⟨SetChain.toSet K R (m + 2) c, ?_, ?_⟩
      · have : SetChain.toSet K R (m + 2) c ∈ LinearMap.range (SetChain.toSet K R (m + 2)) :=
          ⟨c, rfl⟩
        rwa [SetChain.range_toSet] at this
      · rw [← SetChain.toSet_boundary]
        exact congrArg (SetChain.toSet K R (m + 1)) (SetChain.toC_injective K (m + 1) hc)
  exact equivOfKerEq (Z := SetChain.cycles R (SetChain.cxFaces K) (m + 1))
    (V := SetChain.RedHom R (SetChain.cxFaces K) (m + 1)) (V' := C.homology (m + 1))
    (SetChain.homClass R (SetChain.cxFaces K) (m + 1)) q (SetChain.homClass_surjective (m + 1))
    (hq₀.comp e.symm.surjective) hpq

/-- The reduced simplicial homology of an abstract simplicial complex `K` is the singular homology
of its realization in positive degrees. -/
def redHomEquivSingular (m : ℕ) : SetChain.RedHom R (SetChain.cxFaces K) (m + 1) ≃ₗ[R]
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (m + 1)).obj
      (ModuleCat.of R R)).obj (TopCat.of K.Realization) :=
  (redHomEquivOrdered K R m).trans
    (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R (m + 1)).toLinearEquiv

/-- **The combinatorial Hodge theorem for singular homology**: for a finite simplicial complex `K`
and any weight on its faces the dimension of the space of harmonic cochains in degree `k ≥ 1` is the
dimension of `H_k(|K|; ℝ)`. -/
theorem finrank_ker_laplacian_singular [Fintype β] (W : FaceWeight (SetChain.cxFaces K)) (m : ℕ) :
    finrank ℝ (LinearMap.ker (laplacian W (m + 2))) =
      finrank ℝ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) (m + 1)).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of K.Realization)) := by
  rw [finrank_ker_laplacian, (redHomEquivSingular K ℝ m).finrank_eq]

end Singular

end TopComb.Laplacian
