module

public import TopComb.Homotopy.DiskHomeomorphismIsotopy
public import TopComb.TransformationGroups.CoveringHomotopy
public import TopComb.TransformationGroups.HomogeneousRetract
public import TopComb.TransformationGroups.SigmaSelfEquivalenceOver

/-!
# Self-equivalences of `Σ_k^{2n-1}` and homeomorphisms of `D²`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.5
(p. 266), `n ≥ 2`. A self-equivalence of the `O(n)`-space `Σ_k^{2n-1}` is an equivariant
homeomorphism onto itself; it induces a homeomorphism of the orbit space `D²`.

* `TopComb.SpaceOver.inducedHomeomorph`: the induced homeomorphism of the orbit space.
* `TopComb.isEquivariantSelfHomeomorph_of_covers`: an equivariant map `Σ_k → Σ_k` over a
  homeomorphism of `D²` is a self-equivalence.
* `TopComb.exists_homotopicWith_overDisk`: a self-equivalence over a homeomorphism of `D²` that
  preserves orientation (its restriction to `S¹` has degree `1`) is isotopic, through
  self-equivalences, to one over the identity. The isotopy of `D²` to the identity
  (`TopComb.disk_homotopicWith_id`) is lifted by the covering homotopy theorem II.7.3.
* `TopComb.sigmaReflection`: the self-equivalence `ψ(x, y) = (x, θ_x(y))` with the interchange of
  the two copies of `S^{n-1} × Dⁿ`; it is over complex conjugation, a reflection of `D²`.
* `TopComb.homotopicWith_id_or_neg_of_degree_one`, `TopComb.homotopicWith_sigmaReflection`: for
  `k ≠ 0` every self-equivalence is isotopic to `1`, `-1` or to their composites with
  `sigmaReflection`, where `-1` denotes `(x, y) ↦ (-x, -y)`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix unitInterval Topology Function

namespace TopComb

/-! ### The induced homeomorphism of the orbit space -/

/-- **A self-equivalence of a `G`-space**: a map `W → W` that is an equivariant homeomorphism. -/
def IsEquivariantSelfHomeomorph (G : Type*) [Group G] {W : Type*} [TopologicalSpace W]
    [MulAction G W] (f : C(W, W)) : Prop :=
  ∃ θ : EquivariantHomeomorph G W W, ⇑θ = ⇑f

namespace SpaceOver

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] {τ : X → OrbitType G}
  {W : Type*} [TopologicalSpace W] [MulAction G W]

theorem IsSelfEquivalence.isEquivariantSelfHomeomorph {s : SpaceOver τ W} {f : C(W, W)}
    (hf : s.IsSelfEquivalence f) : IsEquivariantSelfHomeomorph G f := hf.1

/-- The map of `X` induced by an equivariant homeomorphism of a `G`-space `W` over `X`. -/
def inducedFun (s : SpaceOver τ W) (θ : EquivariantHomeomorph G W W) (x : X) : X :=
  s.homeo (orbitSpaceMap θ θ.map_smul (s.homeo.symm x))

theorem inducedFun_proj (s : SpaceOver τ W) (θ : EquivariantHomeomorph G W W) (w : W) :
    s.inducedFun θ (s.proj w) = s.proj (θ w) := by
  rw [inducedFun, proj, Homeomorph.symm_apply_apply, orbitSpaceMap_mk, proj]

theorem proj_surjective (s : SpaceOver τ W) : Surjective s.proj :=
  s.homeo.surjective.comp Quotient.mk_surjective

theorem continuous_inducedFun (s : SpaceOver τ W) (θ : EquivariantHomeomorph G W W) :
    Continuous (s.inducedFun θ) :=
  s.homeo.continuous.comp
    ((continuous_orbitSpaceMap θ.continuous θ.map_smul).comp s.homeo.symm.continuous)

/-- **The homeomorphism of the orbit space `X` induced by a self-equivalence.** -/
def inducedHomeomorph (s : SpaceOver τ W) (θ : EquivariantHomeomorph G W W) : X ≃ₜ X where
  toFun := s.inducedFun θ
  invFun := s.inducedFun θ.symm
  left_inv x := by
    obtain ⟨w, rfl⟩ := s.proj_surjective x
    rw [inducedFun_proj, inducedFun_proj]
    exact congrArg _ (θ.symm_apply_apply w)
  right_inv x := by
    obtain ⟨w, rfl⟩ := s.proj_surjective x
    rw [inducedFun_proj, inducedFun_proj]
    exact congrArg _ (θ.apply_symm_apply w)
  continuous_toFun := s.continuous_inducedFun θ
  continuous_invFun := s.continuous_inducedFun θ.symm

/-- **Every self-equivalence covers a homeomorphism of the orbit space.** -/
theorem inducedHomeomorph_proj (s : SpaceOver τ W) (θ : EquivariantHomeomorph G W W) (w : W) :
    s.inducedHomeomorph θ (s.proj w) = s.proj (θ w) := s.inducedFun_proj θ w

theorem inducedHomeomorph_eq (s : SpaceOver τ W) (θ : EquivariantHomeomorph G W W) {e : X ≃ₜ X}
    (h : ∀ w, s.proj (θ w) = e (s.proj w)) : s.inducedHomeomorph θ = e :=
  Homeomorph.ext fun x => by
    obtain ⟨w, rfl⟩ := s.proj_surjective x
    rw [inducedHomeomorph_proj, h]

end SpaceOver

/-! ### Lifting isotopies of `D²` -/

variable {n : ℕ} (hn : 2 ≤ n)

/-- Homeomorphisms of `D²` preserve the orbit structure. -/
theorem diskOrbitStructure_apply (e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) : diskOrbitStructure n (e z) = diskOrbitStructure n z := by
  simp only [diskOrbitStructure, norm_diskHomeomorph_eq_one_iff e z]

/-- **An equivariant map of `Σ_k^{2n-1}` over a homeomorphism of `D²` is a self-equivalence.** -/
theorem isEquivariantSelfHomeomorph_of_covers {k : ℤ} {f : C(SigmaSpace n k, SigmaSpace n k)}
    (hf : ∀ (A : orthogonalGroup (Fin n) ℝ) w, f (A • w) = A • f w)
    (e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (he : ∀ w, (sigmaSpaceOver hn k).proj (f w) = e ((sigmaSpaceOver hn k).proj w)) :
    IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ) f := by
  let s' : SpaceOver (diskOrbitStructure n) (SigmaSpace n k) :=
    { homeo := (sigmaSpaceOver hn k).homeo.trans e.symm
      orbitStructure_homeo := fun q => by
        rw [Homeomorph.trans_apply, diskOrbitStructure_apply,
          (sigmaSpaceOver hn k).orbitStructure_homeo] }
  refine SpaceOver.exists_equivariantHomeomorph_of_map (sigmaSpaceOver hn k) s' ⟨f, hf⟩ fun w => ?_
  change e.symm ((sigmaSpaceOver hn k).proj (f w)) = _
  rw [he, e.symm_apply_apply]

/-- **A self-equivalence over a homeomorphism of `D²` that preserves orientation is isotopic,
through self-equivalences, to a self-equivalence over the identity** (Bredon, *Introduction to
Compact Transformation Groups*, Example V.7.5 (p. 266)). -/
theorem exists_homotopicWith_overDisk {k : ℤ}
    (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k))
    (hθ : (diskBoundary ((sigmaSpaceOver hn k).inducedHomeomorph θ) :
      C(Circle, Circle)).circleDegree = 1) :
    ∃ g : C(SigmaSpace n k, SigmaSpace n k), (sigmaSpaceOver hn k).IsSelfEquivalence g ∧
      ContinuousMap.HomotopicWith ⟨θ, θ.continuous⟩ g
        (IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ)) := by
  set s := sigmaSpaceOver hn k with hs
  obtain ⟨H⟩ := disk_homotopicWith_id (s.inducedHomeomorph θ) hθ
  let F' : C(orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) × I,
      orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k)) :=
    ⟨fun p => s.homeo.symm (H (p.2, s.homeo p.1)), s.homeo.symm.continuous.comp
      (H.continuous.comp (continuous_snd.prodMk (s.homeo.continuous.comp continuous_fst)))⟩
  have hstage : ∀ t, ∃ e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, ∀ z, e z = H (t, z) :=
    fun t => by
      obtain ⟨e, he⟩ := H.prop' t
      exact ⟨e, congrFun he⟩
  have hF' : ∀ q t, orbitStructure (orthogonalGroup (Fin n) ℝ) (F' (q, t)) =
      orbitStructure (orthogonalGroup (Fin n) ℝ) q := fun q t => by
    obtain ⟨e, he⟩ := hstage t
    rw [← s.orbitStructure_homeo, ← s.orbitStructure_homeo]
    change diskOrbitStructure n (s.homeo (s.homeo.symm (H (t, s.homeo q)))) = _
    rw [Homeomorph.apply_symm_apply, ← he, diskOrbitStructure_apply]
  have hF'0 : ∀ q, F' (q, 0) = orbitSpaceMap θ θ.map_smul q := fun q => by
    change s.homeo.symm (H (0, s.homeo q)) = _
    rw [H.apply_zero, Homeomorph.symm_apply_eq]
    change s.homeo (orbitSpaceMap θ θ.map_smul (s.homeo.symm (s.homeo q))) = _
    rw [Homeomorph.symm_apply_apply]
  have hX : HereditarilyParacompact
      (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k)) :=
    HereditarilyParacompact.of_homeomorph HereditarilyParacompact.of_metrizableSpace s.homeo.symm
  obtain ⟨F, hFG, hFq, hF0⟩ := exists_covering_homotopy
    (isFiniteDimRealLieGroup_orthogonalGroup n) hX ⟨⟨θ, θ.continuous⟩, θ.map_smul⟩ F' hF' hF'0
  have hproj : ∀ w t, s.proj (F (w, t)) = H (t, s.proj w) := fun w t => by
    rw [SpaceOver.proj, hFq]
    exact s.homeo.apply_symm_apply _
  let Fc : I → C(SigmaSpace n k, SigmaSpace n k) := fun t =>
    ⟨fun w => F (w, t), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨Fc 1, ?_, ⟨{ toFun := fun p => F (p.2, p.1)
                       continuous_toFun := F.continuous.comp continuous_swap
                       map_zero_left := hF0
                       map_one_left := fun _ => rfl
                       prop' := fun t => ?_ }⟩⟩
  · refine (s.isSelfEquivalence_iff _).2 ⟨fun A w => hFG A w 1, fun w => ?_⟩
    change s.proj (F (w, 1)) = _
    rw [hproj, H.apply_one]
    rfl
  · obtain ⟨e, he⟩ := hstage t
    exact isEquivariantSelfHomeomorph_of_covers hn (f := Fc t) (fun A w => hFG A w t) e
      fun w => by
        rw [he]
        exact hproj w t

/-! ### The self-equivalence over a reflection -/

/-- **`ψ(x, y) = (x, θ_x(y))` together with the interchange of the two copies of `S^{n-1} × Dⁿ`**
(Bredon, *Introduction to Compact Transformation Groups*, Example V.7.5 (p. 266)). -/
def sigmaReflection (n : ℕ) (k : ℤ) :
    EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k) :=
  (SigmaSpace.swapEquiv k).trans (SigmaSpace.psiEquiv k)

theorem sigmaReflection_inl (k : ℤ) (p : SigmaPiece n) :
    sigmaReflection n k (SigmaSpace.inl p) = SigmaSpace.inr (sigmaPsi n p) := rfl

theorem sigmaReflection_inr (k : ℤ) (p : SigmaPiece n) :
    sigmaReflection n k (SigmaSpace.inr p) = SigmaSpace.inl (sigmaPsi n p) := rfl

theorem sigmaReflection_sigmaReflection (k : ℤ) (z : SigmaSpace n k) :
    sigmaReflection n k (sigmaReflection n k z) = z := by
  have h : ∀ p, sigmaPsi n (sigmaPsi n p) = p := (sigmaPsi n).left_inv
  rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [sigmaReflection_inl, sigmaReflection_inr, h]
  · rw [sigmaReflection_inr, sigmaReflection_inl, h]

/-- **`sigmaReflection` covers complex conjugation**, a reflection of `D²`. -/
theorem diskCoord_sigmaReflection (k : ℤ) (z : SigmaSpace n k) :
    SigmaSpace.diskCoord n k (sigmaReflection n k z) =
      starRingEnd ℂ (SigmaSpace.diskCoord n k z) :=
  (SigmaSpace.diskCoord_psiEquiv k (SigmaSpace.swapEquiv k z)).trans
    (SigmaSpace.diskCoord_swapEquiv k z)

theorem proj_sigmaReflection (k : ℤ) (z : SigmaSpace n k) :
    (sigmaSpaceOver hn k).proj (sigmaReflection n k z) =
      diskConj ((sigmaSpaceOver hn k).proj z) := Subtype.ext (diskCoord_sigmaReflection k z)

/-! ### All self-equivalences of `Σ_k^{2n-1}` for `k ≠ 0` -/

/-- **A self-equivalence of `Σ_k^{2n-1}`, `k ≠ 0`, over an orientation-preserving homeomorphism of
`D²` is isotopic to the identity or to `(x, y) ↦ (-x, -y)`.** -/
theorem homotopicWith_id_or_neg_of_degree_one {k : ℤ} (hk : k ≠ 0)
    (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k))
    (hθ : (diskBoundary ((sigmaSpaceOver hn k).inducedHomeomorph θ) :
      C(Circle, Circle)).circleDegree = 1) :
    ContinuousMap.HomotopicWith ⟨θ, θ.continuous⟩ (ContinuousMap.id _)
        (IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ)) ∨
      ContinuousMap.HomotopicWith ⟨θ, θ.continuous⟩ (sigmaNeg hn k)
        (IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ)) := by
  obtain ⟨g, hg, hθg⟩ := exists_homotopicWith_overDisk hn θ hθ
  have hmono : ∀ {f₀ f₁ : C(SigmaSpace n k, SigmaSpace n k)},
      ContinuousMap.HomotopicWith f₀ f₁ (sigmaSpaceOver hn k).IsSelfEquivalence →
      ContinuousMap.HomotopicWith f₀ f₁
        (IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ)) := fun ⟨F⟩ =>
    ⟨{ toHomotopy := F.toHomotopy, prop' := fun t => (F.prop' t).1 }⟩
  exact (sigmaSpace_homotopicWith_id_or_neg hn hk hg).imp (fun h => hθg.trans (hmono h))
    fun h => hθg.trans (hmono h)

/-- **Orientation-reversing homeomorphisms of `D²`.** A self-equivalence `θ` of `Σ_k^{2n-1}` covers
a homeomorphism whose restriction to `S¹` has degree `1`, or its composite with `sigmaReflection`
does. -/
theorem circleDegree_inducedHomeomorph_or {k : ℤ}
    (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k)) :
    (diskBoundary ((sigmaSpaceOver hn k).inducedHomeomorph θ) :
        C(Circle, Circle)).circleDegree = 1 ∨
      (diskBoundary ((sigmaSpaceOver hn k).inducedHomeomorph (θ.trans (sigmaReflection n k))) :
        C(Circle, Circle)).circleDegree = 1 := by
  refine (circleDegree_homeomorph _).imp id fun h => ?_
  have : (sigmaSpaceOver hn k).inducedHomeomorph (θ.trans (sigmaReflection n k)) =
      ((sigmaSpaceOver hn k).inducedHomeomorph θ).trans diskConj :=
    SpaceOver.inducedHomeomorph_eq _ _ fun w => by
      rw [Homeomorph.trans_apply, SpaceOver.inducedHomeomorph_proj]
      exact proj_sigmaReflection hn k (θ w)
  rw [this, diskBoundary_conj, h, neg_neg]

/-- **The self-equivalences over the orientation-reversing homeomorphisms of `D²`** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.7.5 (p. 266)): for `k ≠ 0` and `n ≥ 2`, a
self-equivalence of `Σ_k^{2n-1}` that covers a homeomorphism of `D²` whose restriction to `S¹` has
degree `-1` is homotopic, through self-equivalences, to `sigmaReflection` or to its composite with
`(x, y) ↦ (-x, -y)`. -/
theorem homotopicWith_sigmaReflection {k : ℤ} (hk : k ≠ 0)
    (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k))
    (hθ : (diskBoundary ((sigmaSpaceOver hn k).inducedHomeomorph θ) :
      C(Circle, Circle)).circleDegree = -1) :
    ContinuousMap.HomotopicWith ⟨θ, θ.continuous⟩
        ⟨sigmaReflection n k, (sigmaReflection n k).continuous⟩
        (IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ)) ∨
      ContinuousMap.HomotopicWith ⟨θ, θ.continuous⟩
        ((⟨sigmaReflection n k, (sigmaReflection n k).continuous⟩ :
          C(SigmaSpace n k, SigmaSpace n k)).comp (sigmaNeg hn k))
        (IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ)) := by
  have h1 := (circleDegree_inducedHomeomorph_or hn θ).resolve_left (by rw [hθ]; decide)
  let E : C(SigmaSpace n k, SigmaSpace n k) :=
    ⟨sigmaReflection n k, (sigmaReflection n k).continuous⟩
  have hE : ∀ {f g : C(SigmaSpace n k, SigmaSpace n k)},
      ContinuousMap.HomotopicWith f g
        (IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ)) →
      ContinuousMap.HomotopicWith (E.comp f) (E.comp g)
        (IsEquivariantSelfHomeomorph (orthogonalGroup (Fin n) ℝ)) := fun ⟨F⟩ =>
    ⟨{  toHomotopy := (ContinuousMap.Homotopy.refl E).comp F.toHomotopy
        prop' := fun t => by
          obtain ⟨η, hη⟩ := F.prop' t
          exact ⟨η.trans (sigmaReflection n k),
            funext fun z => congrArg (sigmaReflection n k) (congrFun hη z)⟩ }⟩
  have e : E.comp ⟨θ.trans (sigmaReflection n k), (θ.trans (sigmaReflection n k)).continuous⟩ =
      ⟨θ, θ.continuous⟩ := ContinuousMap.ext fun z => sigmaReflection_sigmaReflection k (θ z)
  refine (homotopicWith_id_or_neg_of_degree_one hn hk _ h1).imp (fun h => ?_) fun h => ?_
  · have := hE h
    rwa [e] at this
  · have := hE h
    rwa [e] at this

end TopComb
