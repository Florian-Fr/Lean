module

public import TopComb.BurnsideRingLie.MultiplicativeInduction
public import TopComb.BurnsideRingLie.FiniteGroups
public import TopComb.BurnsideRingLie.Restriction.FiniteQuotients

/-!
# Powers of compact `G`-ENRs

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), proof of (2.19) (p. 246). Let `G` be a
compact Lie group and `K` a finite group which acts on the finite set `ι` through
`ρ : K → Sym(ι)`. For a compact `G`-ENR `X` the group `K × G` acts on `X^ι` by
`((k, g) f)(i) = g f(ρ(k)⁻¹ i)`.

* `IsGENR.finitePower`: the space `X^ι` is a `(K × G)`-ENR;
* `CompactGENR.fixedEulerChar_finitePower`: `χ((X^ι)^H) = ∏ χ(X^{H(i)})`, the product over the
  `H`-orbits of `ι`, with `H(i) ≤ G` the image of the isotropy group of a point of the orbit;
* `LieBurnsideRing.finitePower ρ`: the map `A(G) → A(K × G)`, `[X] ↦ [X^ι]`. It is multiplicative.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Equiv

universe u

namespace TopComb

open Cech

/-- A discrete group is a Lie group of dimension zero. -/
instance fact_isFiniteDimRealLieGroup_of_discrete {K : Type*} [Group K] [TopologicalSpace K]
    [DiscreteTopology K] :
    Fact (TopologicalGroup.IsFiniteDimRealLieGroup K) := ⟨isFiniteDimRealLieGroup_of_finite⟩

/-- A product of two compact Lie groups is a compact Lie group. -/
instance fact_isFiniteDimRealLieGroup_prod {K G : Type*} [Group K] [TopologicalSpace K] [Group G]
    [TopologicalSpace G] [hK : Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)]
    [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :
    Fact (TopologicalGroup.IsFiniteDimRealLieGroup (K × G)) :=
  ⟨isFiniteDimRealLieGroup_prod hK.out hG.out⟩

section Action

variable {K G ι : Type*} [Group K] [Group G] (ρ : K →* Perm ι)

/-- **The action of `K × G` on `X^ι`**: `((k, g) f)(i) = g f(ρ(k)⁻¹ i)`. -/
@[implicit_reducible]
def finitePowerAction (G : Type*) [Group G] (X : Type*) [MulAction G X] :
    MulAction (K × G) (ι → X) where
  smul p f := fun i => p.2 • f ((ρ p.1)⁻¹ i)
  one_smul f := funext fun i => by
    change (1 : G) • f ((ρ 1)⁻¹ i) = f i
    rw [map_one, inv_one, Perm.one_apply, one_smul]
  mul_smul p q f := funext fun i => by
    change (p.2 * q.2) • f ((ρ (p.1 * q.1))⁻¹ i) = p.2 • q.2 • f ((ρ q.1)⁻¹ ((ρ p.1)⁻¹ i))
    rw [map_mul, mul_inv_rev, Perm.mul_apply, mul_smul]

/-- The formula for the action of `K × G` on `X^ι`. -/
theorem finitePowerAction_smul {X : Type*} [MulAction G X] (p : K × G) (f : ι → X) (i : ι) :
    letI := finitePowerAction ρ G X
    (p • f) i = p.2 • f ((ρ p.1)⁻¹ i) := rfl

/-- **The group `H(i)`** for a subgroup `H` of `K × G` and `i ∈ ι`: the image in `G` of the isotropy
group of `i` in `H`. -/
def powerStabilizer (H : Subgroup (K × G)) (i : ι) : Subgroup G :=
  (H ⊓ (stabilizer (Perm ι) i).comap (ρ.comp (MonoidHom.fst K G))).map (MonoidHom.snd K G)

variable {ρ}

/-- `g ∈ H(i)` if and only if `(k, g) ∈ H` for some `k` with `ρ(k) i = i`. -/
theorem mem_powerStabilizer {H : Subgroup (K × G)} {i : ι} {g : G} :
    g ∈ powerStabilizer ρ H i ↔ ∃ k, (k, g) ∈ H ∧ ρ k i = i := by
  constructor
  · rintro ⟨⟨k, g⟩, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨k, h₁, h₂⟩
  · rintro ⟨k, h₁, h₂⟩
    exact ⟨(k, g), ⟨h₁, h₂⟩, rfl⟩

variable (ρ) in
/-- The image in `Sym(ι)` of a subgroup of `K × G`. -/
abbrev permImage (H : Subgroup (K × G)) : Subgroup (Perm ι) :=
  H.map (ρ.comp (MonoidHom.fst K G))

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

variable (ρ) in
/-- **The fixed point sets of `X^ι`**: `(X^ι)^H ≅ ∏ X^{H(i)}`, the product over representatives `i`
of the `H`-orbits of `ι`. The map evaluates at the representatives. -/
theorem exists_homeomorph_fixedPoints_finitePower (H : Subgroup (K × G)) :
    letI := finitePowerAction ρ G X
    Nonempty (fixedSubMulAction H (ι → X) ≃ₜ
      ∀ ω : orbitRel.Quotient (permImage ρ H) ι,
        fixedSubMulAction (powerStabilizer ρ H ω.out) X) := by
  let _ := finitePowerAction ρ G X
  have hfix : ∀ (f : fixedSubMulAction H (ι → X)) (k : K) (g : G), (k, g) ∈ H → ∀ i,
      (f : ι → X) (ρ k i) = g • (f : ι → X) i := fun f k g h i => by
    have h' := congrFun (f.2 (k, g) h) (ρ k i)
    rw [finitePowerAction_smul] at h'
    change g • (f : ι → X) ((ρ k)⁻¹ (ρ k i)) = _ at h'
    rw [Perm.inv_def, Equiv.symm_apply_apply] at h'
    exact h'.symm
  have hsplit : ∀ i : ι, ∃ (k : K) (g : G), (k, g) ∈ H ∧
      ρ k (Quotient.mk (orbitRel (permImage ρ H) ι) i).out = i := fun i => by
    obtain ⟨⟨_, ⟨k, g⟩, h, rfl⟩, hk⟩ := mem_orbit_iff.1 (mem_orbit_symm.1 (orbitRel_apply.1
      (Quotient.mk_out (s := orbitRel (permImage ρ H) ι) i)))
    exact ⟨k, g, h, hk⟩
  let F : fixedSubMulAction H (ι → X) → ∀ ω : orbitRel.Quotient (permImage ρ H) ι,
      fixedSubMulAction (powerStabilizer ρ H ω.out) X := fun f ω =>
    ⟨(f : ι → X) ω.out, fun g hg => by
      obtain ⟨k, hk, hi⟩ := mem_powerStabilizer.1 hg
      rw [← hfix f k g hk, hi]⟩
  have hF : Continuous F := continuous_pi fun ω => Continuous.subtype_mk
    ((continuous_apply _).comp continuous_subtype_val) _
  have hFi : Function.Injective F := fun f f' hff => Subtype.ext (funext fun i => by
    obtain ⟨k, g, h, hi⟩ := hsplit i
    have h' : (f : ι → X) _ = (f' : ι → X) _ :=
      congrArg Subtype.val (congrFun hff (Quotient.mk _ i))
    rw [← hi, hfix f k g h, hfix f' k g h, h'])
  have hFs : Function.Surjective F := fun x => by
    choose k g h hi using hsplit
    have key : ∀ (ω : orbitRel.Quotient (permImage ρ H) ι) (a a' : K × G), a ∈ H → a' ∈ H →
        ρ a.1 ω.out = ρ a'.1 ω.out → a.2 • (x ω : X) = a'.2 • (x ω : X) := by
      intro ω a a' ha ha' haa
      rw [← inv_smul_eq_iff, ← mul_smul]
      refine (x ω).2 _ (mem_powerStabilizer.2 ⟨a'.1⁻¹ * a.1, H.mul_mem (H.inv_mem ha') ha, ?_⟩)
      rw [map_mul, Perm.mul_apply, haa, map_inv, Perm.inv_def, Equiv.symm_apply_apply]
    refine ⟨⟨fun i => g i • (x (Quotient.mk _ i) : X), ?_⟩, funext fun ω => Subtype.ext ?_⟩
    · rintro ⟨c, d⟩ hcd
      refine funext fun i => ?_
      rw [finitePowerAction_smul]
      change d • g ((ρ c)⁻¹ i) • (x (Quotient.mk _ ((ρ c)⁻¹ i)) : X) = g i • (x _ : X)
      have hq : (Quotient.mk (orbitRel (permImage ρ H) ι) ((ρ c)⁻¹ i)) = Quotient.mk _ i :=
        Quotient.sound (orbitRel_apply.2 ⟨⟨(ρ c)⁻¹, inv_mem ⟨(c, d), hcd, rfl⟩⟩, rfl⟩)
      have h₁ := hi ((ρ c)⁻¹ i)
      rw [hq] at h₁ ⊢
      rw [← mul_smul]
      refine key _ ((c, d) * (k ((ρ c)⁻¹ i), g ((ρ c)⁻¹ i))) (k i, g i) (H.mul_mem hcd (h _))
        (h i) ?_
      change ρ (c * k ((ρ c)⁻¹ i)) _ = ρ (k i) _
      rw [map_mul, Perm.mul_apply, h₁, hi i, Perm.inv_def, Equiv.apply_symm_apply]
    · change g ω.out • (x (Quotient.mk _ ω.out) : X) = x ω
      have h₁ := hi ω.out
      have hq : (Quotient.mk (orbitRel (permImage ρ H) ι) ω.out) = ω := Quotient.out_eq _
      rw [hq] at h₁ ⊢
      refine (key ω (k ω.out, g ω.out) 1 (h _) H.one_mem ?_).trans (one_smul _ _)
      rw [h₁, Prod.fst_one, map_one, Perm.one_apply]
  have hcl : IsClosed (fixedSubMulAction H (ι → X) : Set (ι → X)) := by
    change IsClosed {f : ι → X | ∀ p ∈ H, p • f = f}
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq
      (continuous_pi fun i => (continuous_const_smul p.2).comp (continuous_apply _)) continuous_id
  have : CompactSpace (fixedSubMulAction H (ι → X)) := isCompact_iff_compactSpace.1 hcl.isCompact
  exact ⟨(Equiv.ofBijective F ⟨hFi, hFs⟩).toHomeomorphOfIsInducing
    (hF.isClosedEmbedding hFi).isInducing⟩

end Action

/-! ### The power of a `G`-ENR is a `(K × G)`-ENR -/

section Retract

variable {K G ι : Type*} [Group K] [Group G] (ρ : K →* Perm ι) [Finite ι] {m : ℕ}

attribute [local instance] Fintype.ofFinite

/-- The representation of `K × G` on `V^ι` for an orthogonal representation `V` of `G`:
`((k, g) v)(i) = g v(ρ(k)⁻¹ i)`. -/
def powerRep (τ : G →* Matrix.orthogonalGroup (Fin m) ℝ) :
    ContRepresentation ℝ (K × G) (ι → EuclideanSpace ℝ (Fin m)) :=
  .ofMonoidHom
    { toFun := fun p => ContinuousLinearMap.pi fun i =>
        (orthogonalOp τ p.2).comp (ContinuousLinearMap.proj ((ρ p.1)⁻¹ i))
      map_one' := ContinuousLinearMap.ext fun v => funext fun i => by
        change orthogonalOp τ 1 (v ((ρ 1)⁻¹ i)) = v i
        rw [map_one, inv_one, Perm.one_apply, orthogonalOp_one]
        rfl
      map_mul' := fun p q => ContinuousLinearMap.ext fun v => funext fun i => by
        change orthogonalOp τ (p.2 * q.2) (v ((ρ (p.1 * q.1))⁻¹ i)) =
          orthogonalOp τ p.2 (orthogonalOp τ q.2 (v ((ρ q.1)⁻¹ ((ρ p.1)⁻¹ i))))
        rw [map_mul, mul_inv_rev, Perm.mul_apply, orthogonalOp_mul]
        rfl }

omit [Finite ι] in
/-- The formula for the representation of `K × G` on `V^ι`. -/
theorem powerRep_apply (τ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (p : K × G)
    (v : ι → EuclideanSpace ℝ (Fin m)) (i : ι) :
    powerRep ρ τ p v i = orthogonalOp τ p.2 (v ((ρ p.1)⁻¹ i)) := rfl

variable [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace G]

/-- The representation of `K × G` on `V^ι` is continuous. -/
theorem continuous_powerRep {τ : G →* Matrix.orthogonalGroup (Fin m) ℝ} (hτ : Continuous τ) :
    Continuous (powerRep ρ τ : ContRepresentation ℝ (K × G) _) := by
  refine continuous_clm_apply.2 fun v => continuous_pi fun i => ?_
  have h : Continuous fun k : K => v ((ρ k)⁻¹ i) := continuous_of_discreteTopology
  exact ((continuous_orthogonalOp τ hτ).comp continuous_snd).clm_apply (h.comp continuous_fst)

/-- **Powers of `G`-ENRs** (tom Dieck, *Transformation Groups*, proof of (2.19) (p. 246)): for a
`G`-ENR `X` the space `X^ι` is a `(K × G)`-ENR, if the finite group `K` acts on the finite set
`ι`. -/
theorem IsGENR.finitePower [Finite K] [IsTopologicalGroup G] [CompactSpace G] {X : Type*}
    [TopologicalSpace X] [MulAction G X] (h : IsGENR G X) :
    letI := finitePowerAction ρ G X
    IsGENR (K × G) (ι → X) := by
  let _ := finitePowerAction ρ G X
  have hG' := h
  rcases h with h | ⟨m, τ, e, N, r, hτ, he, heG, hN, heN, hNG, hr, hre, hrG⟩
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · refine Or.inr ⟨0, 1, fun _ => 0, univ, fun _ i => hι.elim i, continuous_one,
        .of_subsingleton _, fun _ _ => Subsingleton.elim _ _, isOpen_univ, subset_univ _,
        fun _ _ _ => mem_univ _, continuousOn_const, fun _ => Subsingleton.elim _ _,
        fun _ _ _ => Subsingleton.elim _ _⟩
    · exact Or.inl ⟨fun f => h.false (f i)⟩
  obtain ⟨M, σ, E, hσ, hE⟩ := exists_orthogonalOp_of_contRepresentation (powerRep ρ τ)
    (continuous_powerRep ρ hτ)
  let W := ι → EuclideanSpace ℝ (Fin m)
  let j : (ι → X) → W := fun f i => e (f i)
  let O : Set W := Set.pi univ fun _ => N
  let s : W → ι → X := fun v i => r (v i)
  have hO : IsOpen O := isOpen_set_pi finite_univ fun _ _ => hN
  have hjO : ∀ f, j f ∈ O := fun f q _ => heN (mem_range_self _)
  have hsj : ∀ f, s (j f) = f := fun f => funext fun i => hre _
  have hs : ContinuousOn s O := continuousOn_pi.2 fun q =>
    hr.comp (_root_.continuous_apply q).continuousOn fun v hv => hv q (mem_univ q)
  have hj : Continuous j := continuous_pi fun q => he.continuous.comp (_root_.continuous_apply q)
  have hje : IsEmbedding j := by
    have : IsEmbedding fun f => (⟨j f, hjO f⟩ : O) :=
      .of_leftInverse (f := fun v : O => s v) hsj hs.domRestrict (hj.subtype_mk _)
    exact IsEmbedding.subtypeVal.comp this
  have hjG : ∀ (g : K × G) f, j (g • f) = powerRep ρ τ g (j f) := fun g f => funext fun q => by
    rw [powerRep_apply]
    exact heG _ _
  have hOG : ∀ g : K × G, ∀ v ∈ O, powerRep ρ τ g v ∈ O := fun g v hv q _ => by
    rw [powerRep_apply]
    exact hNG _ _ (hv _ (mem_univ _))
  have hsG : ∀ g : K × G, ∀ v ∈ O, s (powerRep ρ τ g v) = g • s v := fun g v hv =>
    funext fun i => by
      change r (powerRep ρ τ g v i) = _
      rw [powerRep_apply, hrG _ _ (hv _ (mem_univ _))]
      rfl
  refine Or.inr ⟨M, σ, E ∘ j, E.symm ⁻¹' O, s ∘ E.symm, hσ, E.toHomeomorph.isEmbedding.comp hje,
    fun g f => ?_, hO.preimage E.symm.continuous, ?_, fun g v hv => ?_,
    hs.comp E.symm.continuous.continuousOn fun v hv => hv, fun f => ?_, fun g v hv => ?_⟩
  · rw [Function.comp_apply, hjG, hE]
    rfl
  · rintro _ ⟨f, rfl⟩
    rw [mem_preimage, Function.comp_apply, E.symm_apply_apply]
    exact hjO f
  · have : E.symm (orthogonalOp σ g v) = powerRep ρ τ g (E.symm v) :=
      E.injective (by rw [E.apply_symm_apply, hE, E.apply_symm_apply])
    rw [mem_preimage, this]
    exact hOG g _ hv
  · rw [Function.comp_apply, Function.comp_apply, E.symm_apply_apply, hsj]
  · have : E.symm (orthogonalOp σ g v) = powerRep ρ τ g (E.symm v) :=
      E.injective (by rw [E.apply_symm_apply, hE, E.apply_symm_apply])
    rw [Function.comp_apply, this, hsG g _ hv]
    rfl

end Retract

/-! ### The power operation on Burnside rings -/

section Power

variable {K G ι : Type} [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
  [Finite ι] (ρ : K →* Perm ι) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- **The `(K × G)`-space `X^ι`** for a compact `G`-ENR `X`, with the action
`((k, g) f)(i) = g f(ρ(k)⁻¹ i)`. -/
def CompactGENR.finitePower (X : CompactGENR G) : CompactGENR (K × G) :=
  let _ := finitePowerAction ρ G X
  ⟨ι → X, X.isGENR.finitePower ρ⟩

/-- **The Euler characteristics of `(X^ι)^H`**: the product of the numbers `χ(X^{H(i)})`, where `i`
runs through representatives of the `H`-orbits of `ι` and `H(i)` is the image in `G` of the isotropy
group of `i`. -/
theorem CompactGENR.fixedEulerChar_finitePower (X : CompactGENR G) (H : Subgroup (K × G)) :
    fixedEulerChar H (X.finitePower ρ) = ∏ᶠ ω : orbitRel.Quotient (permImage ρ H) ι,
      fixedEulerChar (powerStabilizer ρ H ω.out) X := by
  have := X.isGENR.continuousSMul
  have := X.isGENR.isENR.metrizableSpace
  let _ := finitePowerAction ρ G X
  let _ := Fintype.ofFinite (orbitRel.Quotient (permImage ρ H) ι)
  have : ∀ L : Subgroup G, CompactSpace (fixedSubMulAction L X) := fun L =>
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := L) (X := X)).isCompact
  obtain ⟨e⟩ := exists_homeomorph_fixedPoints_finitePower ρ H (X := X)
  rw [finprod_eq_prod_of_fintype]
  exact (eulerChar_eq_of_homeomorph e preimage_empty).trans
    (IsENR.eulerChar_pi _ fun ω => (X.isGENR.fixedPoints _).isENR).2

variable [T2Space G]

omit [Finite ι] in
/-- The group `H(i)` is closed for a closed subgroup `H` of `K × G`. -/
def powerStabilizerSpace (H : SubgroupSpace (K × G)) (i : ι) : SubgroupSpace G :=
  .mk (powerStabilizer ρ H.toSubgroup i) (by
    have h : IsClosed ((H.toSubgroup ⊓ (stabilizer (Perm ι) i).comap
        (ρ.comp (MonoidHom.fst K G)) : Subgroup (K × G)) : Set (K × G)) :=
      H.isClosed_toSubgroup.inter ((isClosed_discrete {k : K | ρ k i = i}).preimage continuous_fst)
    exact (h.isCompact.image continuous_snd).isClosed)

namespace LieBurnsideRing

variable [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The power operation** `A(G) → A(K × G)`, `[X] ↦ [X^ι]` (tom Dieck, *Transformation Groups*,
the map `w` in the proof of (2.19) (p. 246)). It is not additive. -/
def finitePower (x : LieBurnsideRing G) : LieBurnsideRing (K × G) :=
  ofGENR ((Function.surjInv ofGENR_surjective x).finitePower ρ)

/-- **The marks of powers**: `φ_H(x^ι) = ∏ φ_{H(i)}(x)`, where `i` runs through representatives of
the `H`-orbits of `ι` and `H(i)` is the image in `G` of the isotropy group of `i`. -/
theorem mark_finitePower (H : SubgroupSpace (K × G)) (x : LieBurnsideRing G) :
    mark H (finitePower ρ x) = ∏ᶠ ω : orbitRel.Quotient (permImage ρ H.toSubgroup) ι,
      mark (powerStabilizerSpace ρ H ω.out) x := by
  rw [finitePower, mark_ofGENR, CompactGENR.fixedEulerChar_finitePower]
  refine finprod_congr fun ω => ?_
  conv_rhs => rw [← Function.surjInv_eq ofGENR_surjective x, mark_ofGENR]
  rfl

/-- `[X] ↦ [X^ι]`. -/
theorem finitePower_ofGENR (X : CompactGENR G) :
    finitePower ρ (ofGENR X) = ofGENR (X.finitePower ρ) :=
  ext_mark fun H => by
    rw [mark_finitePower, mark_ofGENR, CompactGENR.fixedEulerChar_finitePower]
    rfl

/-- **The power operation is multiplicative.** -/
theorem finitePower_mul (x y : LieBurnsideRing G) :
    finitePower ρ (x * y) = finitePower ρ x * finitePower ρ y :=
  ext_mark fun H => by
    rw [map_mul, mark_finitePower, mark_finitePower, mark_finitePower,
      ← finprod_mul_distrib (toFinite _) (toFinite _)]
    exact finprod_congr fun ω => map_mul _ x y

/-- The power of `1` is `1`. -/
theorem finitePower_one : finitePower ρ (1 : LieBurnsideRing G) = 1 :=
  ext_mark fun H => by
    rw [mark_finitePower, map_one, finprod_congr fun ω => map_one _, finprod_one]

end LieBurnsideRing

end Power

end TopComb
