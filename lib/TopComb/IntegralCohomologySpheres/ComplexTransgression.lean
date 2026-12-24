module

public import TopComb.Cohomology.PeriodicExtensions.EulerExtension
public import TopComb.IntegralCohomologySpheres.PartialHomotopies

/-!
# The transgression for complexes of representations

Let `P` be a projective resolution of the trivial representation `ℤ` of a group `G`, let `D` be a
complex of projective representations and `p : D → P` a chain map. A cocycle `c : Pₙ₊₁ → ℤ` is a
transgression of a homomorphism `o : Hₙ(D) → ℤ` if there is an equivariant cochain `θ : Dₙ → ℤ`
with `θ ∘ d = c ∘ p` and `θ(z) = o([z]) + c(v)` for all cycles `z` of `D` and chains `v` with
`d v = p(z)`.

* `TopComb.ComplexTransgression.exists_cochain`: if `D` maps over the identity of `ℤ` to a complex
  `K` with the homology of an oriented `n`-sphere, the negative of the characteristic cocycle of `K`
  is a transgression of the orientation;
* `TopComb.ComplexTransgression.exists_coboundary`: if `D` is exact in the degrees between `0` and
  `n`, a transgression of the zero homomorphism is a coboundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex TopComb.SpherePeriod TopComb.PeriodicExtensions
  TopComb.PartialHomotopies

namespace TopComb.ComplexTransgression

variable {G : Type} [Group G] {m : ℕ} {P : ProjectiveResolution (Rep.trivial ℤ G ℤ)}
  {D : ChainComplex (Rep ℤ G) ℕ}

section Existence

variable {K : ChainComplex (Rep ℤ G) ℕ}

theorem augment_eq {n : ℕ} (h : Oriented K n) {A : Rep ℤ G} (g : A ⟶ K.X 0) :
    augment h g = g ≫ augment h (𝟙 (K.X 0)) := by
  have h1 : g ≫ K.liftCycles (𝟙 (K.X 0)) 0 (by simp) (by simp) =
      K.liftCycles g 0 (by simp) (by simp) := by
    rw [← cancel_mono (K.iCycles 0), Category.assoc, K.liftCycles_i, K.liftCycles_i,
      Category.comp_id]
  rw [augment, augment, ← h1, Category.assoc]

theorem exactBelow {n : ℕ} (h : Oriented K n) : ExactBelow K (augment h (𝟙 (K.X 0))) n where
  zero := d_augment h
  exact_zero _ := by
    have hl : K.iCycles 0 ≫ K.liftCycles (𝟙 (K.X 0)) 0 (by simp) (by simp) = 𝟙 _ := by
      rw [← cancel_mono (K.iCycles 0), Category.assoc, K.liftCycles_i, Category.comp_id,
        Category.id_comp]
    have hl' : K.liftCycles (𝟙 (K.X 0)) 0 (by simp) (by simp) ≫ K.iCycles 0 = 𝟙 _ :=
      K.liftCycles_i _ _ _ _
    have hk : (ShortComplex.mk (K.toCycles 1 0) (K.homologyπ 0) (by simp)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel 1 0 (by simp))
    refine (ShortComplex.exact_iff_of_iso
      (S₁ := ShortComplex.mk _ _ (K.toCycles_comp_homologyπ 1 0))
      (S₂ := ShortComplex.mk _ _ (d_augment h)) (ShortComplex.isoMk (Iso.refl _)
        ⟨K.iCycles 0, K.liftCycles (𝟙 (K.X 0)) 0 (by simp) (by simp), hl, hl'⟩
        h.augmentation ?_ ?_)).mp hk
    · simp
    · change K.iCycles 0 ≫ K.liftCycles (𝟙 (K.X 0)) 0 _ _ ≫ K.homologyπ 0 ≫ _ = _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ K.homologyπ 0 ≫ h.augmentation.hom) hl).trans (Category.id_comp _))
  exact_succ i hi := (K.exactAt_iff' (i + 2) (i + 1) i (by simp) (by simp)).mp
    ((K.exactAt_iff_isZero_homology _).mpr (h.vanish (i + 1) (by lia) (by lia)))

variable {h : Oriented K (m + 1)} (φ : PartialMap P h) [∀ i, Projective (D.X i)]
  (p : D ⟶ P.complex) (ψ : D ⟶ K) (hψ : augment h (ψ.f 0) = p.f 0 ≫ P.π.f 0)

/-- The value of the orientation on a cycle of a spherical complex. -/
def orient (h : Oriented K (m + 1)) {T : Rep ℤ G} (z : T ⟶ K.X (m + 1))
    (hz : z ≫ K.d (m + 1) m = 0) : T ⟶ Rep.trivial ℤ G ℤ :=
  K.liftCycles z m (by simp) hz ≫ K.homologyπ (m + 1) ≫ h.orientation.hom

include hψ in
/-- **The transgression of the orientation.** Let `D → K` be a chain map to a complex with the
homology of an oriented sphere and `D → P` a chain map to a projective resolution, both over the
identity of `ℤ`. The negative of the characteristic cocycle of `K` is a transgression of the
orientation. -/
theorem exists_cochain :
    ∃ θ : D.X (m + 1) ⟶ Rep.trivial ℤ G ℤ,
      D.d (m + 2) (m + 1) ≫ θ = -(p.f (m + 2) ≫ φ.topCocycle) ∧
      ∀ (T : Rep ℤ G) (z : T ⟶ D.X (m + 1)) (v : T ⟶ P.complex.X (m + 2))
        (hz : z ≫ D.d (m + 1) m = 0) (_ : v ≫ P.complex.d (m + 2) (m + 1) = z ≫ p.f (m + 1)),
        z ≫ θ = orient h (z ≫ ψ.f (m + 1)) (by
          rw [Category.assoc, ψ.comm, reassoc_of% hz, zero_comp]) - v ≫ φ.topCocycle := by
  obtain ⟨s, hs₀, hs⟩ := exists_homotopy (exactBelow h) (P := D) (fun i ↦ ψ.f i)
    (fun i ↦ p.f i ≫ φ.f i)
    (by rw [Category.assoc, ← augment_eq, ← augment_eq, hψ]; exact congrArg _ φ.aug.symm)
    (fun i _ ↦ ψ.comm _ _) fun i hi ↦ by
      rw [Category.assoc, φ.comm i (by lia), ← Category.assoc, ← Category.assoc, p.comm]
  let η : D.X (m + 1) ⟶ K.X (m + 1) :=
    ψ.f (m + 1) - p.f (m + 1) ≫ φ.f (m + 1) - D.d (m + 1) m ≫ s m
  have hη : η ≫ K.d (m + 1) m = 0 := by
    have hsm : D.d (m + 1) m ≫ s m ≫ K.d (m + 1) m =
        D.d (m + 1) m ≫ (ψ.f m - p.f m ≫ φ.f m) := by
      cases m with
      | zero => rw [hs₀ (Nat.succ_pos _)]
      | succ m =>
        rw [hs m (by lia), Preadditive.comp_sub _ _ (D.d _ _ ≫ _), D.d_comp_d_assoc, zero_comp,
          sub_zero]
    rw [Preadditive.sub_comp, Preadditive.sub_comp, ψ.comm, Category.assoc, Category.assoc,
      φ.comm m (Nat.lt_succ_self m), hsm, Preadditive.comp_sub, p.comm_assoc, sub_self]
  have key {T : Rep ℤ G} (z : T ⟶ D.X (m + 1)) (hz : z ≫ D.d (m + 1) m = 0)
      (v : T ⟶ P.complex.X (m + 2)) (hv : v ≫ P.complex.d (m + 2) (m + 1) = z ≫ p.f (m + 1))
      (hz' : (z ≫ ψ.f (m + 1)) ≫ K.d (m + 1) m = 0) :
      z ≫ orient h η hη = orient h (z ≫ ψ.f (m + 1)) hz' - v ≫ φ.topCocycle := by
    have h₁ : z ≫ K.liftCycles η m (by simp) hη =
        K.liftCycles (z ≫ ψ.f (m + 1)) m (by simp) hz' - v ≫ φ.cycle (m + 1) le_rfl := by
      rw [← cancel_mono (K.iCycles (m + 1)), Category.assoc, K.liftCycles_i,
        Preadditive.sub_comp, K.liftCycles_i, Category.assoc, φ.cycle_i, reassoc_of% hv,
        Preadditive.comp_sub, Preadditive.comp_sub, reassoc_of% hz, zero_comp, sub_zero]
    rw [orient, ← Category.assoc, h₁, Preadditive.sub_comp, Category.assoc]
    rfl
  refine ⟨orient h η hη, ?_, fun T z v hz hv ↦ key z hz v hv _⟩
  have hz' : (D.d (m + 2) (m + 1) ≫ ψ.f (m + 1)) ≫ K.d (m + 1) m = 0 := by
    rw [Category.assoc, ψ.comm, D.d_comp_d_assoc, zero_comp]
  rw [key (D.d (m + 2) (m + 1)) (D.d_comp_d _ _ _) (p.f (m + 2)) (p.comm _ _) hz']
  have h₂ : K.liftCycles (D.d (m + 2) (m + 1) ≫ ψ.f (m + 1)) m (by simp) hz' =
      ψ.f (m + 2) ≫ K.toCycles (m + 2) (m + 1) := by
    rw [← cancel_mono (K.iCycles (m + 1)), K.liftCycles_i, Category.assoc, K.toCycles_i, ψ.comm]
  rw [orient, h₂, Category.assoc, K.toCycles_comp_homologyπ_assoc, zero_comp, comp_zero,
    zero_sub]

end Existence

section Uniqueness

variable {U : Rep ℤ G}

/-- **Uniqueness of the transgression.** Let `D → P` be a chain map over `ℤ` from a complex which
is exact between the degrees `0` and `n` to a projective resolution. If a cocycle `c` on `P` is a
transgression of zero, then it is a coboundary. -/
theorem exists_coboundary {n : ℕ} (p : D ⟶ P.complex) [Epi (p.f 0 ≫ P.π.f 0)]
    (hD : ExactBelow D (p.f 0 ≫ P.π.f 0) n)
    (hP : ExactBelow P.complex (P.π.f 0) (n + 1)) (hn : 0 < n)
    (c : P.complex.X (n + 1) ⟶ U) (θ : D.X n ⟶ U)
    (hθ : ∀ (z : P.complex.X (n + 1) ⟶ D.X n) (v : P.complex.X (n + 1) ⟶ P.complex.X (n + 1)),
      z ≫ D.d n (n - 1) = 0 → v ≫ P.complex.d (n + 1) n = z ≫ p.f n → z ≫ θ = v ≫ c) :
    ∃ β : P.complex.X n ⟶ U, P.complex.d (n + 1) n ≫ β = c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := P.projective
  obtain ⟨s, hs₀, hs⟩ := exists_lift (P.π.f 0) P.complex_d_comp_π_f_zero hD
  obtain ⟨t, ht₀, ht⟩ := exists_homotopy hP (fun i ↦ s i ≫ p.f i) (fun i ↦ 𝟙 _)
    (by rw [Category.assoc, hs₀, Category.id_comp])
    (fun i hi ↦ by rw [Category.assoc, p.comm, reassoc_of% hs i (by lia)])
    (fun i _ ↦ by rw [Category.id_comp, Category.comp_id])
  refine ⟨s (n + 1) ≫ θ - t (n + 1) ≫ c, ?_⟩
  have h := hθ (P.complex.d (n + 2) (n + 1) ≫ s (n + 1))
    (𝟙 _ + P.complex.d (n + 2) (n + 1) ≫ t (n + 1))
    (by
      change _ ≫ D.d (n + 1) n = 0
      rw [Category.assoc, hs n (Nat.lt_succ_self n), P.complex.d_comp_d_assoc, zero_comp])
    (by
      rw [Preadditive.add_comp, Category.id_comp, Category.assoc, ht n (by lia),
        Preadditive.comp_sub, Preadditive.comp_sub, P.complex.d_comp_d_assoc, zero_comp,
        sub_zero, Category.comp_id, Category.assoc]
      abel)
  rw [Preadditive.comp_sub, ← Category.assoc, h, Preadditive.add_comp, Category.id_comp,
    Category.assoc, add_sub_cancel_right]

end Uniqueness

end TopComb.ComplexTransgression
