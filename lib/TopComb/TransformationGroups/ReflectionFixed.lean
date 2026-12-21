module

public import TopComb.Cech.SphereHalves
public import TopComb.Cech.Spheres
public import TopComb.Cech.TopDegreeBasic
public import TopComb.Cech.OrientationProduct
public import TopComb.TransformationGroups.FixedSetComponents
public import TopComb.TransformationGroups.PrincipalOrbitOrientation

/-!
# Involutions with fixed sets of codimension one on cohomology spheres

Theorem IV.2.6 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 179: if a group `G` of order `2` acts locally smoothly on a compact `n`-manifold `Σ`
that is an integral Čech cohomology `n`-sphere, with `Σ^G` of dimension `n − 1`, then `Σ^G` is an
integral Čech cohomology `(n − 1)`-sphere, `Σ* = Σ/G` is acyclic over the integers, and the orbit
map `Σ → Σ*` has a continuous section.

* `exists_two_sides_of_involution`: a topological lemma. For an involution `τ` of a connected,
  locally connected space with fixed set `F`, if `X − F` is not connected and every fixed point
  has a neighborhood `U` and a connected set `P ⊆ X − F` such that every point of `U − F` lies in
  `P` or in `τ(P)` and `U ∩ F ⊆ cl P`, then a component `C` of `X − F` satisfies
  `X − F = C ∪ τ(C)`, `C ∩ τ(C) = ∅`, and `C ∪ F` is closed;
* `exists_halfSpace_of_isLocallySmooth`: near a fixed point of a locally smooth action of a
  group of order `2` on an `(k + 1)`-manifold with fixed set of dimension `k`, the generator acts
  on a linear slice `S ≅ ℝᵏ⁺¹` as a reflection; `S − Σ^G` is the union of an open half-space `P`
  and its image under the generator, and `S ∩ Σ^G ⊆ cl P`;
* `isIntCohomologySphere_fixedPoints_of_card_eq_two` (**Theorem IV.2.6**): `Σ^G` is a mod `2`
  Čech cohomology `k`-sphere (Theorem III.7.11 and the dimension of `Σ^G`), so `Σ − Σ^G` is not
  connected (`Cech.not_isPreconnected_compl_of_not_surjective_of_compactSpace`); the generator
  exchanges its two sides, `M₁ = C ∪ Σ^G` maps homeomorphically onto `Σ*`, which gives the
  section, and `Σ*`, `M₁`, `M₂ = τ(M₁)` are acyclic (`Cech.isAcyclic_of_section`). The
  Mayer–Vietoris sequence of `Σ = M₁ ∪ M₂` (`Cech.isIntCohomologySphere_inter`) then shows that
  `Σ^G = M₁ ∩ M₂` is an integral Čech cohomology `k`-sphere; the book uses Poincaré–Lefschetz
  duality for this last step.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module

open scoped RealInnerProductSpace

namespace TopComb

universe u

/-! ### The two sides of the fixed set of an involution -/

section Sides

variable {X : Type*} [TopologicalSpace X] {τ : X → X}

/-- **The two sides of the fixed set of an involution** (Bredon, *Introduction to Compact
Transformation Groups*, the proof of Theorem IV.2.6, p. 179): let `τ` be an involution of a
connected, locally connected space `X` with closed fixed set `F`, such that `X − F` is not
connected and every fixed point `x` has a neighborhood `U` and a connected set `P ⊆ X − F` with
`U − F ⊆ P ∪ τ(P)` and `U ∩ F ⊆ cl P`. Then the component `C` of `X − F` through a point `z`
satisfies `X − F ⊆ C ∪ τ⁻¹(C)` and `C ∩ τ⁻¹(C) = ∅`, and `C ∪ F` is closed. -/
theorem exists_two_sides_of_involution [PreconnectedSpace X] [LocallyConnectedSpace X]
    (hτ : Continuous τ) (hττ : ∀ x, τ (τ x) = x) (hF : IsClosed {x | τ x = x})
    (hW : ¬IsPreconnected {x | τ x ≠ x})
    (hloc : ∀ x, τ x = x → ∃ U ∈ 𝓝 x, ∃ P : Set X, IsPreconnected P ∧ (∀ y ∈ P, τ y ≠ y) ∧
      (∀ y ∈ U, τ y ≠ y → y ∈ P ∨ τ y ∈ P) ∧ ∀ y ∈ U, τ y = y → y ∈ closure P)
    {z : X} (hz : τ z ≠ z) :
    (∀ y, τ y ≠ y → y ∈ connectedComponentIn {x | τ x ≠ x} z ∨
        τ y ∈ connectedComponentIn {x | τ x ≠ x} z) ∧
      (∀ y ∈ connectedComponentIn {x | τ x ≠ x} z,
        τ y ∉ connectedComponentIn {x | τ x ≠ x} z) ∧
      IsClosed (connectedComponentIn {x | τ x ≠ x} z ∪ {x | τ x = x}) := by
  set W := {x | τ x ≠ x} with hWdef
  set C := connectedComponentIn W z with hCdef
  have hWo : IsOpen W := hF.isOpen_compl
  have hCo : IsOpen C := hWo.connectedComponentIn
  have hCW : C ⊆ W := connectedComponentIn_subset _ _
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hτW : ∀ y, τ y ≠ y → τ (τ y) ≠ τ y := fun y hy h => hy ((hττ y).symm.trans h).symm
  have hsub : ∀ P : Set X, IsPreconnected P → P ⊆ W → (P ∩ C).Nonempty → P ⊆ C := by
    rintro P hP hPW ⟨c, hcP, hcC⟩
    have := hP.subset_connectedComponentIn hcP hPW
    rwa [hCdef, connectedComponentIn_eq hcC]
  have himg : ∀ P : Set X, P ⊆ W → τ '' P ⊆ W := by
    rintro P hPW _ ⟨w, hw, rfl⟩
    exact hτW w (hPW hw)
  have hclW : ∀ y ∈ closure C, τ y ≠ y → y ∈ C := by
    intro y hy hyW
    obtain ⟨c, hc1, hc2⟩ := mem_closure_iff.1 hy _ hWo.connectedComponentIn
      (mem_connectedComponentIn hyW)
    rw [hCdef, connectedComponentIn_eq hc2, ← connectedComponentIn_eq hc1]
    exact mem_connectedComponentIn hyW
  set A := C ∪ τ ⁻¹' C ∪ ({x | τ x = x} ∩ closure C) with hAdef
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    rcases hy with (hy | hy) | ⟨hyF, hycl⟩
    · exact Filter.mem_of_superset (hCo.mem_nhds hy) fun w hw => Or.inl (Or.inl hw)
    · exact Filter.mem_of_superset ((hCo.preimage hτ).mem_nhds hy) fun w hw =>
        Or.inl (Or.inr hw)
    · obtain ⟨U, hU, P, hP, hPW, hcov, hclo⟩ := hloc y hyF
      obtain ⟨c, hcU, hcC⟩ := mem_closure_iff_nhds.1 hycl U hU
      have key : P ⊆ C ∨ τ '' P ⊆ C := by
        rcases hcov c hcU (hCW hcC) with hcP | hcP
        · exact Or.inl (hsub P hP hPW ⟨c, hcP, hcC⟩)
        · exact Or.inr (hsub _ (hP.image τ hτ.continuousOn) (himg P hPW)
            ⟨c, ⟨τ c, hcP, hττ c⟩, hcC⟩)
      refine Filter.mem_of_superset hU fun w hwU => ?_
      by_cases hwF : τ w = w
      · refine Or.inr ⟨hwF, ?_⟩
        rcases key with key | key
        · exact closure_mono key (hclo w hwU hwF)
        · have := image_closure_subset_closure_image hτ ⟨w, hclo w hwU hwF, rfl⟩
          rw [hwF] at this
          exact closure_mono key this
      · rcases hcov w hwU hwF with hwP | hwP <;> rcases key with key | key
        · exact Or.inl (Or.inl (key hwP))
        · exact Or.inl (Or.inr (key ⟨w, hwP, rfl⟩))
        · exact Or.inl (Or.inr (key hwP))
        · exact Or.inl (Or.inl (hττ w ▸ key ⟨τ w, hwP, rfl⟩))
  have hAc : IsClosed A := by
    rw [← closure_subset_iff_isClosed, closure_union, closure_union]
    refine union_subset (union_subset ?_ ?_) ?_
    · intro y hy
      by_cases hyF : τ y = y
      · exact Or.inr ⟨hyF, hy⟩
      · exact Or.inl (Or.inl (hclW y hy hyF))
    · intro y hy
      have hy' : τ y ∈ closure C := hτ.closure_preimage_subset C hy
      by_cases hyF : τ y = y
      · exact Or.inr ⟨hyF, hyF ▸ hy'⟩
      · exact Or.inl (Or.inr (hclW _ hy' (hτW y hyF)))
    · exact (hF.inter isClosed_closure).closure_subset.trans subset_union_right
  have hAu : A = univ := IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨z, Or.inl (Or.inl hzC)⟩
  have hcover : ∀ y, τ y ≠ y → y ∈ C ∨ τ y ∈ C := fun y hy => by
    have : y ∈ A := hAu ▸ mem_univ y
    rcases this with (h | h) | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hy
  refine ⟨hcover, fun y hyC hτy => hW ?_, ?_⟩
  · have hpre : τ ⁻¹' C = τ '' C := by
      ext w
      constructor
      · intro hw
        exact ⟨τ w, hw, hττ w⟩
      · rintro ⟨c, hc, rfl⟩
        change τ (τ c) ∈ C
        rw [hττ]
        exact hc
    have hτC : τ ⁻¹' C ⊆ C := by
      rw [hpre]
      exact hsub _ (isPreconnected_connectedComponentIn.image τ hτ.continuousOn) (himg C hCW)
        ⟨y, ⟨τ y, hτy, hττ y⟩, hyC⟩
    have hWC : W = C := Subset.antisymm (fun w hw => (hcover w hw).elim id fun h => hτC h) hCW
    rw [hWC]
    exact isPreconnected_connectedComponentIn
  · rw [← closure_subset_iff_isClosed, closure_union]
    refine union_subset (fun y hy => ?_) (hF.closure_subset.trans subset_union_right)
    by_cases hyF : τ y = y
    · exact Or.inr hyF
    · exact Or.inl (hclW y hy hyF)

end Sides

/-! ### Reflections in linear slices -/

section Reflection

variable {G : Type*} [Group G] [TopologicalSpace G] {Z : Type u} [TopologicalSpace Z]
  [MulAction G Z]

omit [TopologicalSpace G] in
/-- **The fixed set in a linear slice at a fixed point** is the fixed subspace of the
representation: for a linear slice `S` at a fixed point `x`, `e : S ≃ₜ ℝᵐ` carrying the action
to `ρ`, a point `s ∈ S` is fixed if and only if `e(s)` is fixed by `ρ`. -/
theorem mem_fixedPoints_iff_mem_orthogonalFixed {x : Z} (hx : x ∈ fixedPoints G Z) {S : Set Z}
    {m : ℕ} {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ}
    {e : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (he : ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ h v) : S) : Z) = (h : G) • (e.symm v : Z)) (s : S) :
    (s : Z) ∈ fixedPoints G Z ↔ e s ∈ orthogonalFixed ρ := by
  constructor
  · intro hs
    rw [mem_orthogonalFixed]
    intro h
    apply e.symm.injective
    apply Subtype.ext
    rw [he, e.symm_apply_apply]
    exact hs (h : G)
  · intro hv g
    have := he ⟨g, hx g⟩ (e s)
    rw [mem_orthogonalFixed.1 hv, e.symm_apply_apply] at this
    exact this.symm

/-- **Half-spaces at a fixed point of an involution** (Bredon, *Introduction to Compact
Transformation Groups*, the proof of Theorem IV.2.6, p. 179, "consideration of a neighborhood of
a point in `Σ^G`"): let a group `G` of order `2`, with generator `t`, act locally smoothly on a
space `Z` that is locally Euclidean of dimension `k + 1`, with `Z^G` locally Euclidean of
dimension `k`. Every fixed point `x` has a neighborhood `U` (a linear slice `S ≅ ℝᵏ⁺¹`, on which
`t` acts as a reflection) and a connected set `P` (an open half-space of `S`) of points not fixed
by `t`, such that every point of `U` not fixed by `t` lies in `P` or is carried into `P` by `t`,
and every fixed point of `U` lies in the closure of `P`. -/
theorem exists_halfSpace_of_isLocallySmooth (hM : IsLocallySmooth G Z) {k : ℕ}
    (hZ : Cech.IsLocallyEuclidean (k + 1) Z) (hF : Cech.IsLocallyEuclidean k (fixedPoints G Z))
    {t : G} (ht : ∀ g : G, g ≠ 1 → g = t) {x : Z} (hx : t • x = x) :
    ∃ U ∈ 𝓝 x, ∃ P : Set Z, IsPreconnected P ∧ (∀ y ∈ P, t • y ≠ y) ∧
      (∀ y ∈ U, t • y ≠ y → y ∈ P ∨ t • y ∈ P) ∧ ∀ y ∈ U, t • y = y → y ∈ closure P := by
  have hfix : ∀ y : Z, t • y = y → y ∈ fixedPoints G Z := fun y hy g => by
    by_cases hg : g = 1
    · rw [hg, one_smul]
    · rw [ht g hg, hy]
  have hxG := hfix x hx
  obtain ⟨S, hS, m, ρ, e, -, he⟩ := hM x
  have hSo : IsOpen S := hS.isOpen_of_mem_fixedPoints hxG
  have hxS : x ∈ S := hS.mem
  have hfixS := mem_fixedPoints_iff_mem_orthogonalFixed hxG he
  -- the dimensions
  have hm : m = k + 1 := by
    have hφ : IsOpenEmbedding fun v => (e.symm v : Z) :=
      hSo.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
    have h1 : IsLocallyEuclideanAt x m :=
      ⟨_, hφ, e ⟨x, hxS⟩, by simp⟩
    exact h1.eq (Cech.isLocallyEuclidean_iff.1 hZ x)
  set V := orthogonalFixed ρ with hVdef
  have hV : finrank ℝ V = k := by
    let β : V → fixedPoints G Z := fun w =>
      ⟨(e.symm w : Z), (hfixS _).2 (by rw [e.apply_symm_apply]; exact w.2)⟩
    have hβ : IsEmbedding β := (IsEmbedding.subtypeVal.of_comp_iff).1
      ((IsEmbedding.subtypeVal.comp e.symm.isEmbedding).comp IsEmbedding.subtypeVal)
    have hrange : range β = (Subtype.val ⁻¹' S : Set (fixedPoints G Z)) := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact (e.symm w).2
      · intro hz
        refine ⟨⟨e ⟨z, hz⟩, (hfixS ⟨z, hz⟩).1 z.2⟩, ?_⟩
        apply Subtype.ext
        change (e.symm (e ⟨z, hz⟩) : Z) = z
        rw [e.symm_apply_apply]
    have hβo : IsOpenEmbedding β :=
      ⟨hβ, hrange ▸ hSo.preimage continuous_subtype_val⟩
    set b := stdOrthonormalBasis ℝ V
    have hψ : IsOpenEmbedding (β ∘ b.repr.symm) :=
      hβo.comp b.repr.symm.toHomeomorph.isOpenEmbedding
    have h1 : IsLocallyEuclideanAt (⟨x, hxG⟩ : fixedPoints G Z) (finrank ℝ V) := by
      refine ⟨_, hψ, b.repr ⟨e ⟨x, hxS⟩, (hfixS _).1 hxG⟩, ?_⟩
      apply Subtype.ext
      simp [β]
    exact h1.eq (Cech.isLocallyEuclidean_iff.1 hF _)
  have hfin : finrank ℝ (orthogonalFixed ρ) + 1 = m := by rw [← hVdef, hV, hm]
  obtain ⟨u, hu, hl⟩ := exists_unitReflection_of_finrank_orthogonalFixed ρ hfin
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  -- an element acting by the reflection
  obtain ⟨l₀, hl₀⟩ : ∃ l, ∀ v, orthogonalOp ρ l v = unitReflection u hu v := by
    by_contra hall
    push Not at hall
    have htop : V = ⊤ := by
      rw [eq_top_iff]
      intro v _
      rw [hVdef, mem_orthogonalFixed]
      intro l
      obtain ⟨w, hw⟩ := hall l
      exact ((hl l).resolve_right fun h => hw (h w)) v
    have := congrArg (fun W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) => finrank ℝ W) htop
    simp only [finrank_top, finrank_euclideanSpace_fin] at this
    omega
  have hVu : ∀ v, v ∈ V ↔ ⟪u, v⟫ = 0 := by
    intro v
    constructor
    · intro hv
      have h1 := congrArg (fun w => ⟪u, w⟫) ((mem_orthogonalFixed.1 hv) l₀)
      rw [hl₀, real_inner_comm, inner_unitReflection, real_inner_comm] at h1
      linarith
    · intro hv0
      rw [hVdef, mem_orthogonalFixed]
      intro l
      rcases hl l with h | h
      · exact h v
      · rw [h v]
        exact unitReflection_of_inner_eq_zero u hu (by rw [real_inner_comm]; exact hv0)
  have hl₀t : ((l₀ : stabilizer G x) : G) = t := by
    refine ht _ fun h1 => ?_
    have := he l₀ u
    rw [hl₀ u, unitReflection_self, h1, one_smul] at this
    have h2 : -u = u := e.symm.injective (Subtype.ext this)
    have h3 := congrArg (fun w => ⟪u, w⟫) h2
    simp only [inner_neg_right, huu] at h3
    linarith
  have hact : ∀ v, t • (e.symm v : Z) = e.symm (unitReflection u hu v) := fun v => by
    rw [← hl₀t, ← he l₀ v, hl₀]
  -- the half-space
  refine ⟨S, hSo.mem_nhds hxS, (fun v => (e.symm v : Z)) '' {v | 0 < ⟪u, v⟫}, ?_, ?_, ?_, ?_⟩
  · refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp e.symm.continuous).continuousOn
    have : {v : EuclideanSpace ℝ (Fin m) | 0 < ⟪u, v⟫} =
        (innerₛₗ ℝ u) ⁻¹' Ioi 0 := by
      ext v
      simp
    rw [this]
    exact ((convex_Ioi 0).linear_preimage _).isPreconnected
  · rintro _ ⟨v, hv, rfl⟩ hfx
    have := (hfixS (e.symm v)).1 (hfix _ hfx)
    rw [e.apply_symm_apply, hVu] at this
    exact (ne_of_gt hv) this
  · intro y hyS hy
    have hv : ⟪u, e ⟨y, hyS⟩⟫ ≠ 0 := fun h0 =>
      hy ((hfixS ⟨y, hyS⟩).2 ((hVu _).2 h0) t)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · refine Or.inr ⟨unitReflection u hu (e ⟨y, hyS⟩), ?_, ?_⟩
      · change 0 < ⟪u, unitReflection u hu (e ⟨y, hyS⟩)⟫
        rw [real_inner_comm, inner_unitReflection, real_inner_comm]
        linarith
      · change (e.symm (unitReflection u hu (e ⟨y, hyS⟩)) : Z) = t • y
        rw [← hact, e.symm_apply_apply]
    · exact Or.inl ⟨e ⟨y, hyS⟩, hgt, by simp⟩
  · intro y hyS hy
    have hv0 : ⟪u, e ⟨y, hyS⟩⟫ = 0 := (hVu _).1 ((hfixS ⟨y, hyS⟩).1 (hfix y hy))
    set v := e ⟨y, hyS⟩
    have hc : Continuous fun ε : ℝ => (e.symm (v + ε • u) : Z) :=
      continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    have ht0 : Filter.Tendsto (fun ε : ℝ => (e.symm (v + ε • u) : Z)) (𝓝 0) (𝓝 y) := by
      convert hc.tendsto 0 using 2
      simp [v]
    refine mem_closure_of_tendsto (ht0.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun (ε : ℝ) (hε : ε ∈ Ioi (0 : ℝ)) =>
        ⟨v + ε • u, ?_, rfl⟩)
    change 0 < ⟪u, v + ε • u⟫
    rw [inner_add_right, inner_smul_right, hv0, huu]
    have : 0 < ε := hε
    linarith

end Reflection

/-! ### Theorem IV.2.6 -/

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] {Z : Type u} [TopologicalSpace Z] [T2Space Z]
  [SecondCountableTopology Z] [CompactSpace Z] [MulAction G Z] [ContinuousSMul G Z]

/-- **Theorem IV.2.6** (Bredon, *Introduction to Compact Transformation Groups*, p. 179): let a
group `G` of order `2` act locally smoothly on a compact Hausdorff, second countable space `Σ`
that is locally Euclidean of dimension `n = k + 1` and an integral Čech cohomology `n`-sphere,
with `Σ^G` nonempty and locally Euclidean of dimension `n − 1 = k`. Then `Σ^G` is an integral
Čech cohomology `(n − 1)`-sphere, `Σ* = Σ/G` is acyclic over the integers, and the orbit map
`Σ → Σ*` has a continuous section. -/
theorem isIntCohomologySphere_fixedPoints_of_card_eq_two (hG : Nat.card G = 2)
    (hM : IsLocallySmooth G Z) {k : ℕ} (hZ : Cech.IsLocallyEuclidean (k + 1) Z)
    (hS : Cech.IsIntCohomologySphere Z (k + 1))
    (hF : Cech.IsLocallyEuclidean k (fixedPoints G Z)) (hFne : (fixedPoints G Z).Nonempty) :
    Cech.IsIntCohomologySphere (fixedPoints G Z) k ∧ Cech.IsAcyclic (orbitRel.Quotient G Z) ∧
      ∃ s : orbitRel.Quotient G Z → Z, Continuous s ∧
        ∀ q, Quotient.mk (orbitRel G Z) (s q) = q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact two_ne_zero)
  have := hS.preconnectedSpace (Nat.succ_ne_zero k)
  have := hZ.locallyConnectedSpace
  -- the generator `t`
  obtain ⟨t, ht1, ht⟩ := (Nat.card_eq_two_iff' (1 : G)).1 hG
  have htt : ∀ y : Z, t • t • y = y := fun y => by
    have : t * t = 1 := by
      by_contra h
      have := ht _ h
      rw [mul_eq_right] at this
      exact ht1 this
    rw [← mul_smul, this, one_smul]
  have hFeq : fixedPoints G Z = {y | t • y = y} := by
    ext y
    constructor
    · intro hy
      exact hy t
    · intro hy g
      by_cases hg : g = 1
      · rw [hg, one_smul]
      · rw [ht g hg, hy]
  set F := fixedPoints G Z with hFdef
  have hFc : IsClosed F := by
    rw [hFeq]
    exact isClosed_eq (continuous_const_smul t) continuous_id
  have : CompactSpace F := isCompact_iff_compactSpace.1 hFc.isCompact
  -- `Σ^G` is a mod `2` cohomology `k`-sphere
  set 𝔽 := Smith.fieldCoeff.{0, u} (ZMod 2)
  have hZ2 := hS.isModCohomologySphere 2
  obtain ⟨r, -, hr⟩ : ∃ r ≤ k + 1, Cech.IsModCohomologySphere 2 F r := by
    rcases Cech.fixed_isModCohomologySphere (IsPGroup.of_card (n := 1) (by rw [hG, pow_one]))
      (Cech.finitistic_of_compactSpace (X := Z)) hZ2 with ⟨he, -⟩ | ⟨r, hr, h, -⟩
    · exact absurd hFne.to_subtype (not_nonempty_iff.2 he)
    · exact ⟨r, hr, h⟩
  have hvan : ∀ j, k < j → Subsingleton (Cech.cohomology PUnit.{1} F ∅ 𝔽 j) := fun j hj =>
    Cech.subsingleton_cohomology_of_coveringDimLE
      (coveringDimLE_iff_hasCoveringDimLE.2 (coveringDim_le_iff.1 hF.coveringDim_le)) ∅ 𝔽 hj
  have hntop : Nontrivial (Cech.cohomology PUnit.{1} F ∅ 𝔽 k) := by
    obtain ⟨x₀, hx₀⟩ := hFne
    obtain ⟨V, hV, -⟩ := hF ⟨x₀, hx₀⟩
    have h := Cech.nontrivial_cohomology_zmod_two_of_isProperMap k hF (C := F) isProperMap_id hV
      hV.1.isOpenEmbedding_subtypeVal (by simp)
    exact (Equiv.ofBijective _ (Cech.bijective_cohomologyMap_coe_onePoint (X := F) 𝔽 k)).symm
      |>.nontrivial
  have hrk : r = k := by
    have hle : r ≤ k := by
      by_contra hlt
      have := hvan r (by omega)
      have h := hr r
      rw [rankENat_eq_zero] at h
      simp at h
      split_ifs at h <;> norm_num at h
    by_contra hne
    have hk0 : k ≠ 0 := by omega
    have h := hr k
    simp only [hk0, Ne.symm hne, ↓reduceIte, Nat.add_zero, Nat.cast_zero] at h
    have := rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp h)
    exact not_subsingleton _ this
  rw [hrk] at hr
  -- the restriction `Ȟᵏ(Σ; ℤ₂) → Ȟᵏ(Σ^G; ℤ₂)` is not onto, so `Σ − Σ^G` is not connected
  have hns : ¬Function.Surjective (Cech.cohomologyRestriction F 𝔽 k).hom := by
    intro hsurj
    have h := OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_surjective _ hsurj)
    change rankENat (ZMod 2) _ ≤ rankENat (ZMod 2) _ at h
    rw [hr k, hZ2 k] at h
    by_cases hk0 : k = 0 <;> simp [hk0] at h
  have hWc := Cech.not_isPreconnected_compl_of_not_surjective_of_compactSpace hZ hFc hns
  rw [hFeq] at hWc
  -- the two sides
  have hτ : Continuous fun y : Z => t • y := continuous_const_smul t
  have hloc := fun x (hx : t • x = x) =>
    exists_halfSpace_of_isLocallySmooth hM hZ hF (fun g hg => ht g hg) hx
  obtain ⟨z, hz⟩ : ∃ z : Z, t • z ≠ z := by
    by_contra h
    push Not at h
    refine hWc ?_
    convert isPreconnected_empty
    ext y
    simp [h y]
  obtain ⟨hcover, hdisj, hclosed⟩ := exists_two_sides_of_involution (τ := fun y : Z => t • y) hτ
    htt (by rw [← hFeq]; exact hFc) hWc hloc hz
  set C := connectedComponentIn {x : Z | t • x ≠ x} z with hCdef
  have hCW : ∀ y ∈ C, t • y ≠ y := fun y hy => connectedComponentIn_subset _ _ hy
  set M₁ := C ∪ {x : Z | t • x = x} with hM₁
  set M₂ := {x : Z | t • x ∈ M₁} with hM₂
  have hM₂c : IsClosed M₂ := hclosed.preimage hτ
  have htz : t • z ∉ M₁ := by
    rintro (h | h)
    · exact hdisj z (mem_connectedComponentIn hz) h
    · exact hz ((htt z).symm.trans h).symm
  -- `M₁ → Σ*` is a homeomorphism
  set π : Z → orbitRel.Quotient G Z := Quotient.mk (orbitRel G Z)
  have hπ : Continuous π := continuous_quotient_mk'
  have hπeq : ∀ a b : Z, π a = π b → a = b ∨ a = t • b := fun a b h => by
    obtain ⟨g, hg'⟩ := orbitRel_apply.1 (Quotient.exact h)
    change g • b = a at hg'
    subst hg'
    by_cases hg : g = 1
    · exact Or.inl (by rw [hg, one_smul])
    · exact Or.inr (by rw [ht g hg])
  have hπt : ∀ a : Z, π (t • a) = π a := fun a =>
    Quotient.sound (orbitRel_apply.2 ⟨t, rfl⟩)
  let f : M₁ → orbitRel.Quotient G Z := fun a => π a
  have hfc : Continuous f := hπ.comp continuous_subtype_val
  have hfb : Function.Bijective f := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      apply Subtype.ext
      change a = b
      rcases hπeq a b hab with h | h
      · exact h
      · rcases ha with ha | ha
        · rcases hb with hb | hb
          · exact absurd (h ▸ ha) (hdisj b hb)
          · rw [h, hb]
        · rw [← ha, h, htt]
    · intro q
      induction q using Quotient.inductionOn with
      | h y =>
        by_cases hy : y ∈ M₁
        · exact ⟨⟨y, hy⟩, rfl⟩
        · have hyF : t • y ≠ y := fun h => hy (Or.inr h)
          have hyC : t • y ∈ C := (hcover y hyF).resolve_left fun h => hy (Or.inl h)
          exact ⟨⟨t • y, Or.inl hyC⟩, hπt y⟩
  have : CompactSpace M₁ := isCompact_iff_compactSpace.1 hclosed.isCompact
  have : T2Space (orbitRel.Quotient G Z) := Cech.t2Space_orbitRel_quotient_of_finite
  let h : M₁ ≃ₜ orbitRel.Quotient G Z :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc
  have hhf : ∀ a : M₁, h a = π a := fun _ => rfl
  set s : orbitRel.Quotient G Z → Z := fun q => (h.symm q : Z) with hsdef
  have hs : Continuous s := continuous_subtype_val.comp h.symm.continuous
  have hπs : ∀ q, π (s q) = q := fun q => by
    rw [hsdef]
    change π (h.symm q : Z) = q
    rw [← hhf, h.apply_symm_apply]
  have hsM : ∀ q, s q ∈ M₁ := fun q => (h.symm q).2
  have hM₁u : M₁ ≠ univ := fun hu => htz (hu ▸ mem_univ _)
  have hM₂u : M₂ ≠ univ := fun hu => htz (show z ∈ M₂ from hu ▸ mem_univ z)
  -- acyclicity of `Σ*`, `M₁`, `M₂`
  have hn : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hacZ := Cech.isAcyclic_of_section hn hZ hS hπ hs hπs hclosed hM₁u hsM
  have hac₁ : Cech.IsAcyclic M₁ := Cech.isAcyclic_of_section hn hZ hS
    (π := fun y => h.symm (π y)) (s := Subtype.val) (h.symm.continuous.comp hπ)
    continuous_subtype_val (fun a => by rw [← hhf, h.symm_apply_apply]) hclosed hM₁u
    fun a => a.2
  have hr₂ : ∀ y, t • s (π y) ∈ M₂ := fun y => by
    change t • t • s (π y) ∈ M₁
    rw [htt]
    exact hsM _
  have hac₂ : Cech.IsAcyclic M₂ := Cech.isAcyclic_of_section hn hZ hS
    (π := fun y => ⟨t • s (π y), hr₂ y⟩) (s := Subtype.val)
    ((hτ.comp (hs.comp hπ)).subtype_mk _) continuous_subtype_val (fun a => by
      apply Subtype.ext
      change t • s (π a) = a
      have ha : t • (a : Z) ∈ M₁ := a.2
      have : s (π a) = t • a := by
        have h1 : h ⟨t • a, ha⟩ = π a := by rw [hhf]; exact hπt a
        rw [hsdef]
        change ((h.symm (π a) : M₁) : Z) = t • a
        rw [← h1, h.symm_apply_apply]
      rw [this, htt]) hM₂c hM₂u fun a => a.2
  -- Mayer–Vietoris for `Σ = M₁ ∪ M₂`
  have hcov : M₁ ∪ M₂ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : t • y = y
    · exact Or.inl (Or.inr hy)
    · rcases hcover y hy with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  have hinter : M₁ ∩ M₂ = F := by
    rw [hFeq]
    ext y
    constructor
    · rintro ⟨hy₁, hy₂⟩
      rcases hy₂ with h | h
      · rcases hy₁ with h' | h'
        · exact absurd h (hdisj y h')
        · exact h'
      · exact ((htt y).symm.trans h).symm
    · intro hy
      refine ⟨Or.inr hy, Or.inr ?_⟩
      change t • t • y = t • y
      rw [hy, hy]
  have hsph := Cech.isIntCohomologySphere_inter hclosed hM₂c hcov hac₁ hac₂
    (by rw [hinter]; exact hFne) hS
  exact ⟨hsph.of_homeomorph (Homeomorph.setCongr hinter), hacZ, s, hs, hπs⟩

end Main

end TopComb
