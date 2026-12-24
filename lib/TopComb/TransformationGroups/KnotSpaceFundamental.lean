module

public import TopComb.TransformationGroups.KnotSpaceSimplyConnected

/-!
# The fundamental group of knot spaces off the wild points

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.11.1 (p. 287). Let `X` be a compact contractible `(k + 3)`-manifold with boundary `B`, let
`A ⊆ B` be a closed `k`-manifold and `W₀ ⊆ A` the set of points at which `A` is wild
(`TopComb.wildPoints`). Let `M` be an amenable `O(n)`-space over `X` with fixed set `A`. If
`W₀ ≠ A`, then the part of `M` over `X - W₀` is simply connected
(`TopComb.BoundaryCollar.simplyConnectedSpace_compl_wildPoints`).

The closed ball has the collar `(x, t) ↦ (1 - t/4) x` of its boundary (`TopComb.closedBallCollar`),
which gives the case of `Σ^k ⊆ S^{k+2} ⊆ D^{k+3}`.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Module TauCeti Metric

namespace TopComb

open AlexanderDuality

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### Wild points -/

/-- **The wild points** of `A ⊆ B`: the points of `A` at which `A` is not locally flat. -/
def wildPoints {B : Type} [TopologicalSpace B] (k : ℕ) (A : Set B) : Set B :=
  {b | b ∈ A ∧ ¬ IsLocallyFlatAt k A b}

theorem IsLocallyFlatAt.of_translate {B : Type} [TopologicalSpace B] {k : ℕ} {A : Set B}
    {e : C(EuclideanSpace ℝ (Fin k) × ℂ, B)} (he : IsOpenEmbedding e) (hA : ∀ p, e p ∈ A ↔ p.2 = 0)
    (u : EuclideanSpace ℝ (Fin k)) : IsLocallyFlatAt k A (e (u, 0)) := by
  refine ⟨e.comp ⟨Homeomorph.addRight (u, 0), (Homeomorph.addRight _).continuous⟩,
    he.comp (Homeomorph.addRight _).isOpenEmbedding, fun p => (hA _).trans ?_, ?_⟩
  · change p.2 + 0 = 0 ↔ _
    rw [add_zero]
  · change e ((0, 0) + (u, 0)) = _
    rw [Prod.mk_add_mk, zero_add, zero_add]

/-- The set of wild points of a closed set is closed. -/
theorem isClosed_wildPoints {B : Type} [TopologicalSpace B] {k : ℕ} {A : Set B} (hA : IsClosed A) :
    IsClosed (wildPoints k A) := by
  refine isClosed_of_closure_subset fun b hb => ?_
  have hbA : b ∈ A := closure_minimal (fun x (h : x ∈ wildPoints k A) => h.1) hA hb
  refine ⟨hbA, fun ⟨e, he, hAe, h0⟩ => ?_⟩
  obtain ⟨b', ⟨p, rfl⟩, hb', hw⟩ := mem_closure_iff.1 hb _ he.isOpen_range ⟨_, h0⟩
  obtain ⟨u, z⟩ := p
  obtain rfl : z = 0 := (hAe _).1 hb'
  exact hw (.of_translate he hAe u)

/-- Locally flat points of `A` are limits of points of `B - A`. -/
theorem IsLocallyFlatAt.mem_closure_compl {B : Type} [TopologicalSpace B] {k : ℕ} {A : Set B}
    {b : B} (h : IsLocallyFlatAt k A b) : b ∈ closure Aᶜ := by
  obtain ⟨e, he, hAe, rfl⟩ := h
  have h₀ : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := by
    rw [closure_compl_singleton]
    exact mem_univ _
  refine closure_mono (image_subset_iff.2 fun z hz => ?_)
    (image_closure_subset_closure_image (f := fun z : ℂ => e (0, z)) (by fun_prop) ⟨0, h₀, rfl⟩)
  exact fun h => hz ((hAe _).1 h)

/-! ### The part of an amenable space off the wild points -/

namespace BoundaryCollar

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  [T2Space X] {k : ℕ} [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
  {A : Set B} (hA : IsClosed A) [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)
  [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]
  {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
  (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) M)

include oB oA in
/-- **Simple connectivity off the wild points** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.11.1 (p. 287)): let `M` be an amenable `O(n)`-space over the compact contractible
`(k + 3)`-manifold `X`, with fixed set the `k`-manifold `A` in the boundary of `X`. If `A` is
locally flat at some point, then `M - W₀` is simply connected, where `W₀` is the set
of wild points of `A`. -/
theorem simplyConnectedSpace_compl_wildPoints (hs : c.IsAmenable hA oB oA hn s)
    (hw : wildPoints k A ≠ A) :
    SimplyConnectedSpace {m : M | s.proj m ∉ c.bottom '' wildPoints k A} := by
  obtain ⟨a, haA, haf⟩ : ∃ a ∈ A, IsLocallyFlatAt k A a := by
    by_contra! h
    exact hw (Subset.antisymm (fun _ h => h.1) fun b hb => ⟨hb, h b hb⟩)
  have hinj := c.isClosedEmbedding_bottom.injective
  have hWc : IsClosed (c.bottom '' wildPoints k A) :=
    c.isClosedEmbedding_bottom.isClosedMap _ (isClosed_wildPoints hA)
  have : ContractibleSpace ↥(c.bottom '' wildPoints k A)ᶜ := c.contractibleSpace_compl _
  have hflat (m : M) (hm : s.proj m ∉ c.bottom '' wildPoints k A) :
      ∃ F : Set M, IsLinearSlice (orthogonalGroup (Fin n) ℝ) m F :=
    c.exists_isLinearSlice_of_isAmenable oB hA oA hn s hs fun b hb => by
      by_contra h
      exact hm ⟨b, ⟨b.2, h⟩, hb.symm⟩
  obtain ⟨S, h, ⟨θ, hθ⟩, -⟩ := hs
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  let j : C(↥(c.bottom '' wildPoints k A)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := hWc.isOpen_compl.isOpenEmbedding_subtypeVal
  have hf := GramSpace.isOpenEmbedding_baseMap hn S hj
  have : T2Space (GramSpace hn (S.comp j)) := inferInstanceAs (T2Space (Subtype _))
  -- the part of `M` as the space over `X - W₀`
  have hG (m : {m : M | s.proj m ∉ c.bottom '' wildPoints k A}) :
      pairGram (Pullback.snd _ (θ m.1)) = (S.comp j) ⟨s.proj m.1, m.2⟩ := by
    rw [GramSpace.pairGram_snd]
    exact congrArg (fun x => (S x : ℝ × ℂ)) (hθ m.1)
  have hI (p : GramSpace hn (S.comp j)) :
      s.proj (θ.symm (GramSpace.baseMap hn S j p)) = (Pullback.fst _ p).1 := by
    rw [← hθ, θ.apply_symm_apply]
    rfl
  have hI' (p : GramSpace hn (S.comp j)) :
      s.proj (θ.symm (GramSpace.baseMap hn S j p)) ∉ c.bottom '' wildPoints k A := by
    rw [hI p]
    exact (Pullback.fst _ p).2
  have hL (m : {m : M | s.proj m ∉ c.bottom '' wildPoints k A}) : GramSpace.baseMap hn S j
      (GramSpace.mk ⟨s.proj m.1, m.2⟩ (Pullback.snd _ (θ m.1)) (hG m)) = θ m.1 :=
    Pullback.ext (hθ m.1).symm rfl
  have hR (p : GramSpace hn (S.comp j)) :
      Pullback.snd _ (θ (θ.symm (GramSpace.baseMap hn S j p))) = Pullback.snd _ p := by
    rw [θ.apply_symm_apply]
    rfl
  let Φ : {m : M | s.proj m ∉ c.bottom '' wildPoints k A} ≃ₜ GramSpace hn (S.comp j) :=
    { toFun := fun m => GramSpace.mk ⟨s.proj m.1, m.2⟩ (Pullback.snd _ (θ m.1)) (hG m)
      invFun := fun p => ⟨θ.symm (GramSpace.baseMap hn S j p), hI' p⟩
      left_inv := fun m => Subtype.ext
        ((congrArg θ.symm (hL m)).trans (θ.symm_apply_apply m.1))
      right_inv := fun p => Pullback.ext (Subtype.ext (hI p)) (hR p)
      continuous_toFun := GramSpace.continuous_mk
        ((s.continuous_proj.comp continuous_subtype_val).subtype_mk fun m => m.2)
        ((Pullback.snd _).continuous.comp (θ.continuous.comp continuous_subtype_val)) hG
      continuous_invFun := (θ.symm.continuous.comp hf.continuous).subtype_mk hI' }
  -- it is locally smooth
  have hLS : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (GramSpace hn (S.comp j)) := fun p => by
    obtain ⟨F, hF⟩ := hflat (Φ.symm p).1 (Φ.symm p).2
    have h₁ := hF.map θ.toHomeomorph.isOpenEmbedding fun g y => θ.map_smul g y
    have h₂ : θ (Φ.symm p).1 = GramSpace.baseMap hn S j p := θ.apply_symm_apply _
    change IsLinearSlice _ (θ (Φ.symm p).1) _ at h₁
    rw [h₂] at h₁
    obtain ⟨F', hF'F, hF'⟩ := h₁.exists_subset_nhds (hf.isOpen_range.mem_nhds (mem_range_self _))
    exact ⟨_, hF'.comap hf.isEmbedding (fun g y => rfl) fun z hz => (hF'F hz).2⟩
  have ha : c.bottom a ∉ c.bottom '' wildPoints k A := by
    rintro ⟨b, hb, hab⟩
    exact hb.2 (hinj hab ▸ haf)
  have hSC : SimplyConnectedSpace (GramSpace hn (S.comp j)) := by
    refine GramSpace.simplyConnectedSpace hn (S.comp j) (a := ⟨c.bottom a, ha⟩)
      (h.zero _ ⟨a, haA, rfl⟩) ?_ fun p =>
        hLS.exists_isLocallyEuclideanAt (isFiniteDimRealLieGroup_orthogonalGroup n) p
    -- the part of `B - W₀`
    have hBc := c.pathConnectedSpace_compl hA oB oA
    let β : ↥Aᶜ → ↥(c.bottom '' wildPoints k A)ᶜ := fun b => ⟨c.bottom b, by
      rintro ⟨b', hb', hbb'⟩
      exact b.2 (hinj hbb' ▸ hb'.1)⟩
    have hβ : Continuous β := (c.bottom.continuous.comp continuous_subtype_val).subtype_mk _
    have : ConnectedSpace ↥Aᶜ := inferInstanceAs (ConnectedSpace (complOpens hA))
    refine (isPreconnected_range hβ).subset_closure ?_ ?_
    · rintro _ ⟨b, rfl⟩
      exact h.boundary _ ⟨b, rfl⟩
    · rintro ⟨x, hx⟩ hxB
      have hxB' : x ∈ range c.bottom := by
        by_contra hx'
        exact (h.interior x hx').ne hxB
      obtain ⟨b, rfl⟩ := hxB'
      have hb : b ∈ closure Aᶜ := by
        by_cases hbA : b ∈ A
        · refine IsLocallyFlatAt.mem_closure_compl (k := k) ?_
          by_contra h'
          exact hx ⟨b, ⟨hbA, h'⟩, rfl⟩
        · exact subset_closure hbA
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      change c.bottom b ∈ closure _
      refine closure_mono ?_ (image_closure_subset_closure_image c.bottom.continuous ⟨b, hb, rfl⟩)
      rintro _ ⟨b', hb', rfl⟩
      exact ⟨β ⟨b', hb'⟩, mem_range_self _, rfl⟩
  exact Φ.toHomotopyEquiv.simplyConnectedSpace

end BoundaryCollar

/-! ### The closed ball -/

section Ball

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The collar of the sphere in the closed ball**: `(x, t) ↦ (1 - t/4) x`. -/
def closedBallCollar [ProperSpace E] : BoundaryCollar (sphere (0 : E) 1) (closedBall (0 : E) 1) :=
  have hn (p : sphere (0 : E) 1 × Icc (0 : ℝ) 2) :
      ‖(1 - (p.2 : ℝ) / 4) • p.1.1‖ = 1 - (p.2 : ℝ) / 4 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_of_nonneg]
    linarith [p.2.2.2]
  { toFun := ⟨fun p => ⟨(1 - (p.2 : ℝ) / 4) • p.1.1, mem_closedBall_zero_iff.2 (by
        rw [hn]
        linarith [p.2.2.1])⟩, by fun_prop⟩
    isClosedEmbedding := by
      refine Continuous.isClosedEmbedding (by fun_prop) fun p q hpq => ?_
      have h₁ : (1 - (p.2 : ℝ) / 4) • p.1.1 = (1 - (q.2 : ℝ) / 4) • q.1.1 :=
        congrArg Subtype.val hpq
      have h₂ := congrArg norm h₁
      rw [hn, hn] at h₂
      have h₃ : p.2 = q.2 := Subtype.ext (by linarith)
      refine Prod.ext (Subtype.ext ?_) h₃
      rw [h₃] at h₁
      exact smul_right_injective _ (by linarith [q.2.2.2] : (1 - (q.2 : ℝ) / 4) ≠ 0) h₁
    isOpen_image_lt := by
      convert isOpen_lt (continuous_const (y := (1 / 2 : ℝ)))
        (continuous_subtype_val.norm : Continuous fun x : closedBall (0 : E) 1 => ‖x.1‖) using 1
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        change 1 / 2 < ‖(1 - (p.2 : ℝ) / 4) • p.1.1‖
        rw [hn]
        have : (p.2 : ℝ) < 2 := hp
        linarith
      · intro hx
        have hx₀ : 1 / 2 < ‖x.1‖ := hx
        have hx₁ : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
        have hx₂ : ‖x.1‖ ≠ 0 := by linarith
        refine ⟨(⟨‖x.1‖⁻¹ • x.1, mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx₂])⟩,
          ⟨4 * (1 - ‖x.1‖), by linarith, by linarith⟩), ?_, Subtype.ext ?_⟩
        · change 4 * (1 - ‖x.1‖) < 2
          linarith
        · change (1 - 4 * (1 - ‖x.1‖) / 4) • ‖x.1‖⁻¹ • x.1 = x.1
          rw [smul_smul, show 1 - 4 * (1 - ‖x.1‖) / 4 = ‖x.1‖ by ring, mul_inv_cancel₀ hx₂,
            one_smul] }

theorem closedBallCollar_bottom [ProperSpace E] (x : sphere (0 : E) 1) :
    ((closedBallCollar E).bottom x : E) = x := by
  change (1 - (0 : ℝ) / 4) • x.1 = x.1
  rw [zero_div, sub_zero, one_smul]

/-- The complement of the boundary of the closed ball as an open subset of the vector space. -/
theorem isOpenEmbedding_interior_closedBallCollar [ProperSpace E] :
    IsOpenEmbedding fun x : ↥(range (closedBallCollar E).bottom)ᶜ => (x.1 : E) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  convert isOpen_ball (x := (0 : E)) (ε := 1) using 1
  ext x
  rw [mem_ball_zero_iff]
  constructor
  · rintro ⟨y, rfl⟩
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.1.2) fun h => y.2 ?_
    exact ⟨⟨y.1.1, mem_sphere_zero_iff_norm.2 h⟩, Subtype.ext (closedBallCollar_bottom E _)⟩
  · intro hx
    refine ⟨⟨⟨x, mem_closedBall_zero_iff.2 hx.le⟩, ?_⟩, rfl⟩
    rintro ⟨y, hy⟩
    have h : y.1 = x := (closedBallCollar_bottom E y).symm.trans (congrArg Subtype.val hy)
    rw [← h, mem_sphere_zero_iff_norm.1 y.2] at hx
    exact hx.false

/-- The closed unit ball is contractible. -/
theorem contractibleSpace_closedBall_one : ContractibleSpace (closedBall (0 : E) 1) :=
  (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

/-- **The knot manifolds over the closed ball** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.11.1 (p. 287)): let `A ⊆ S^{k+2}` be a closed oriented `k`-manifold, possibly
wild, let `n ≥ 2`, and let `M` be an amenable `O(n)`-space over `D^{k+3}` with orbit types
`O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `S^{k+2} - A` and `O(n)/O(n - 2)` in the interior. If `A` is
not wild at all of its points, then `M - W₀` is simply connected, `W₀` the set of wild points. -/
theorem simplyConnectedSpace_knotSpace_compl_wildPoints {k : ℕ}
    (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
      (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
      (Fin (k + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
    (hs : (closedBallCollar _).IsAmenable hA oB oA hn s) (hw : wildPoints k A ≠ A) :
    SimplyConnectedSpace {m : M | s.proj m ∉ (closedBallCollar _).bottom '' wildPoints k A} := by
  have := contractibleSpace_closedBall_one (EuclideanSpace ℝ (Fin (k + 2 + 1)))
  have hi := isOpenEmbedding_interior_closedBallCollar (EuclideanSpace ℝ (Fin (k + 2 + 1)))
  have h0 : (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) ∈ range fun x :
      ↥(range (closedBallCollar (EuclideanSpace ℝ (Fin (k + 2 + 1)))).bottom)ᶜ => x.1.1 := by
    refine ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩, rfl⟩
    rintro ⟨y, hy⟩
    have h : y.1 = 0 := (closedBallCollar_bottom _ y).symm.trans (congrArg Subtype.val hy)
    have h₁ := mem_sphere_zero_iff_norm.1 y.2
    rw [h, norm_zero] at h₁
    exact zero_ne_one h₁
  have : Nonempty ↥(range (closedBallCollar (EuclideanSpace ℝ (Fin (k + 2 + 1)))).bottom)ᶜ :=
    h0.nonempty
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k + 3)))
    ↥(range (closedBallCollar (EuclideanSpace ℝ (Fin (k + 2 + 1)))).bottom)ᶜ :=
    hi.singletonChartedSpace
  exact (closedBallCollar _).simplyConnectedSpace_compl_wildPoints oB hA oA hn s hs hw

end Ball

end TopComb
