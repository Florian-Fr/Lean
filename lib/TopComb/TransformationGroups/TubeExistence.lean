module

public import TopComb.TransformationGroups.TubesSlices
public import TopComb.TransformationGroups.Extension
public import TopComb.TransformationGroups.OrthogonalAction
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# The existence of tubes: the general part

Results of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Chapter I, Exercise 8 and Chapter II, Section 5, that do not depend on the theory of compact Lie
groups:

* `exists_equivariant_extension_of_isCompact`: the Tietze–Gleason theorem for a compact invariant
  subset of a completely regular space (Exercise I.8), from the Stone–Čech compactification and
  the averaging of `exists_equivariant_extension_of_continuousMap`;
* `isSlice_preimage_of_retraction`: an equivariant map `ψ : X → Y` with `ψ x = y` and
  `G_y ⊆ G_x`, and an equivariant retraction `r` of an open invariant neighborhood `W` of `G(y)`
  onto `G(y)`, give the slice `ψ⁻¹(r⁻¹(y))` at `x` (the core of the proof of Theorem II.5.4);
* `exists_isSlice_of_orthogonal`: the proof of Theorem II.5.4 for a completely regular `G`-space,
  given an orthogonal representation with a vector `v` with `G_v = G_x` and an equivariant
  retraction onto `G(v)`;
* `IsSlice.isOpen_smul`, `IsSlice.exists_nhds_conj_le`, `IsSlice.exists_isOpen_conj_le`:
  Corollary II.5.5 for a point with a slice.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Function Matrix

open TopComb.TwistedProduct

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-! ### Exercise I.8: the Tietze–Gleason theorem for completely regular spaces -/

/-- **The Tietze–Gleason theorem for completely regular spaces** (Chapter I, Exercise 8 of
Bredon, *Introduction to Compact Transformation Groups*). For a compact group `G` acting on a
completely regular Hausdorff space `X`, a continuous homomorphism `M : G → M_n(ℝ)` into the
multiplicative monoid of matrices and a compact invariant set `A ⊆ X`, every map `φ : A → ℝⁿ`
with `φ (g a) = M(g) φ(a)` extends to a map `ψ : X → ℝⁿ` with `ψ (g x) = M(g) ψ(x)`. -/
theorem exists_equivariant_extension_of_isCompact [CompactSpace G] [CompletelyRegularSpace X]
    [T2Space X] {n : ℕ} (M : G →* Matrix (Fin n) (Fin n) ℝ) (hM : Continuous M) {A : Set X}
    (hA : IsCompact A) (hAG : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (φ : C(A, Fin n → ℝ))
    (hφ : ∀ (g : G) (a : A), φ ⟨g • (a : X), hAG g a a.2⟩ = M g *ᵥ φ a) :
    ∃ ψ : C(X, Fin n → ℝ), (∀ (g : G) (x : X), ψ (g • x) = M g *ᵥ ψ x) ∧
      ∀ a : A, ψ a = φ a := by
  have : T35Space X := ⟨⟩
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  -- Extend `φ` over the Stone–Čech compactification, in which `A` is closed.
  have he : IsClosedEmbedding (stoneCechUnit ∘ ((↑) : A → X)) :=
    (continuous_stoneCechUnit.comp continuous_subtype_val).isClosedEmbedding
      (injective_stoneCechUnit_of_t35Space.comp Subtype.val_injective)
  obtain ⟨f, hf⟩ := ContinuousMap.exists_extension he φ
  let φ' : C(X, Fin n → ℝ) := f.comp ⟨stoneCechUnit, continuous_stoneCechUnit⟩
  have hφ'A : ∀ a : A, φ' a = φ a := fun a => DFunLike.congr_fun hf a
  obtain ⟨ψ, hψ, hψA⟩ := exists_equivariant_extension_of_continuousMap M hM φ' fun g a ha => by
    rw [hφ'A ⟨a, ha⟩, show g • a = ((⟨g • a, hAG g a ha⟩ : A) : X) from rfl, hφ'A]
    exact hφ g ⟨a, ha⟩
  exact ⟨ψ, hψ, fun a => (hψA a a.2).trans (hφ'A a)⟩

/-! ### Slices from equivariant maps to a space with an equivariant retraction -/

section Retraction

variable [CompactSpace G] {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-- **Slices from an equivariant retraction** (the core of the proof of Theorem II.5.4 of Bredon,
*Introduction to Compact Transformation Groups*). Let `ψ : X → Y` be an equivariant map with
`ψ x = y` and `G_y ⊆ G_x`, and let `r` be an equivariant map from an open invariant set
`W ∋ y` into the orbit `G(y)` with `r y = y`. Then `S = ψ⁻¹(W ∩ r⁻¹(y))` is a slice at `x`, with
saturation `G(S) = ψ⁻¹(W)`. -/
theorem isSlice_preimage_of_retraction [T1Space X] [T1Space Y] {x : X} {y : Y}
    (hxy : stabilizer G y ≤ stabilizer G x) {W : Set Y} (hW : IsOpen W) (hyW : y ∈ W)
    (hWG : ∀ g : G, ∀ w ∈ W, g • w ∈ W) (r : Y → Y) (hr : ContinuousOn r W)
    (hrG : ∀ g : G, ∀ w ∈ W, r (g • w) = g • r w) (hrW : ∀ w ∈ W, r w ∈ orbit G y)
    (hry : r y = y) (ψ : C(X, Y)) (hψ : ∀ (g : G) (z : X), ψ (g • z) = g • ψ z)
    (hψx : ψ x = y) :
    IsSlice G x (ψ ⁻¹' (W ∩ r ⁻¹' {y})) ∧
      (univ : Set G) • (ψ ⁻¹' (W ∩ r ⁻¹' {y})) = ψ ⁻¹' W := by
  set S := ψ ⁻¹' (W ∩ r ⁻¹' {y}) with hSdef
  have hx : x ∈ S := ⟨hψx ▸ hyW, by rw [mem_preimage, hψx, hry]; rfl⟩
  have hsat : (univ : Set G) • S = ψ ⁻¹' W := by
    ext z
    rw [mem_univ_smul_iff, mem_preimage]
    constructor
    · rintro ⟨g, hg, -⟩
      rw [hψ] at hg
      simpa using hWG g _ hg
    · intro hz
      obtain ⟨g, hg⟩ := hrW _ hz
      refine ⟨g, ?_, ?_⟩
      · show ψ (g⁻¹ • z) ∈ W
        rw [hψ]
        exact hWG _ _ hz
      · show r (ψ (g⁻¹ • z)) = y
        rw [hψ, hrG _ _ hz, ← hg, inv_smul_smul]
  have hxy' : stabilizer G x ≤ stabilizer G y := fun g hg => by
    rw [mem_stabilizer_iff, ← hψx, ← hψ, show g • x = x from hg]
  refine ⟨(isSlice_iff hx).mpr ⟨fun z hz hcl => ?_, ?_, fun h hh s hs => ?_,
    fun g s hs hgs => ?_⟩, hsat⟩
  · rw [hsat] at hz
    have hc : ContinuousAt (r ∘ ψ) z :=
      (hr.continuousAt (hW.mem_nhds hz)).comp ψ.continuous.continuousAt
    have := hc.continuousWithinAt.mem_closure_image hcl
    have him : (r ∘ ψ) '' S ⊆ {y} := by
      rintro _ ⟨s, hs, rfl⟩
      exact hs.2
    have := closure_mono him this
    rw [closure_singleton] at this
    exact ⟨hz, this⟩
  · rw [hsat]
    exact hW.preimage ψ.continuous
  · refine ⟨?_, ?_⟩
    · show ψ (h • s) ∈ W
      rw [hψ]
      exact hWG h _ hs.1
    · show r (ψ (h • s)) = y
      rw [hψ, hrG _ _ hs.1, show r (ψ s) = y from hs.2]
      exact hxy' hh
  · have h1 : r (ψ (g • s)) = y := hgs.2
    rw [hψ, hrG _ _ hs.1, show r (ψ s) = y from hs.2] at h1
    exact hxy h1

end Retraction

/-! ### Orthogonal representations -/

section Orthogonal

variable {m : ℕ}

/-- **Tubes from an orthogonal representation** (the proof of Theorem II.5.4 of Bredon,
*Introduction to Compact Transformation Groups*). Let a compact group `G` act on a completely
regular Hausdorff space `X`, and let `x ∈ X`. Let `ρ : G → O(m)` be a continuous homomorphism with
a vector `v ∈ ℝᵐ` whose isotropy group is `G_x`, and let `r` be an equivariant map from an open
invariant set `W ∋ v` into the orbit `G(v)` with `r v = v` (an equivariant retraction of `W` onto
`G(v)`). Then there is a slice at `x`, hence a tube about `G(x)`. -/
theorem exists_isSlice_of_orthogonal [CompactSpace G] [CompletelyRegularSpace X] [T2Space X]
    (ρ : G →* orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ) (x : X)
    (v : EuclideanSpace ℝ (Fin m))
    (hv : ∀ g : G, toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v = v ↔ g ∈ stabilizer G x)
    {W : Set (EuclideanSpace ℝ (Fin m))} (hW : IsOpen W) (hvW : v ∈ W)
    (hWG : ∀ g : G, ∀ w ∈ W, toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) w ∈ W)
    (r : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (hr : ContinuousOn r W)
    (hrG : ∀ g : G, ∀ w ∈ W, r (toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) w) =
      toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) (r w))
    (hrW : ∀ w ∈ W, ∃ g : G, r w = toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v)
    (hrv : r v = v) :
    ∃ S : Set X, IsSlice G x S := by
  let M : G →* Matrix (Fin m) (Fin m) ℝ := (orthogonalGroup (Fin m) ℝ).subtype.comp ρ
  have hM : Continuous M := continuous_subtype_val.comp hρ
  set v' : Fin m → ℝ := WithLp.ofLp v
  -- `g • x ↦ ρ(g) v` is well defined on the orbit `G(x)`.
  have hwd : ∀ g g' : G, g • x = g' • x → M g *ᵥ v' = M g' *ᵥ v' := by
    intro g g' h
    have hs : g'⁻¹ * g ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
    have h1 : M (g'⁻¹ * g) *ᵥ v' = v' := congrArg WithLp.ofLp ((hv _).mpr hs)
    calc M g *ᵥ v' = M g' *ᵥ (M (g'⁻¹ * g) *ᵥ v') := by
          rw [mulVec_mulVec, ← map_mul, mul_inv_cancel_left]
      _ = M g' *ᵥ v' := by rw [h1]
  let A := orbit G x
  let c : A → G := fun a => a.2.choose
  have hc : ∀ a : A, c a • x = a := fun a => a.2.choose_spec
  let q : G → A := fun g => ⟨g • x, mem_orbit x g⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous
    (fun a => ⟨c a, Subtype.ext (hc a)⟩) ((continuous_id.smul continuous_const).subtype_mk _)
  let φf : A → Fin m → ℝ := fun a => M (c a) *ᵥ v'
  have hφq : φf ∘ q = fun g => M g *ᵥ v' := funext fun g => hwd _ _ (hc (q g))
  have hφc : Continuous φf := hq.continuous_iff.mpr (by
    rw [hφq]
    exact hM.matrix_mulVec continuous_const)
  let φ : C(A, Fin m → ℝ) := ⟨φf, hφc⟩
  have hAG : ∀ g : G, ∀ a ∈ A, g • a ∈ A := fun g a ha => by
    obtain ⟨h, rfl⟩ := ha
    exact ⟨g * h, mul_smul _ _ _⟩
  have hA : IsCompact A := isCompact_range (continuous_id.smul continuous_const)
  -- Extend `φ` equivariantly over `X` (Exercise I.8).
  obtain ⟨ψ₀, hψ₀, hψ₀A⟩ := exists_equivariant_extension_of_isCompact M hM hA hAG φ
    fun g a => by
      change M (c _) *ᵥ v' = M g *ᵥ (M (c a) *ᵥ v')
      rw [mulVec_mulVec, ← map_mul]
      exact hwd _ _ (by rw [hc, mul_smul, hc])
  let _ := orthogonalMulAction ρ
  let ψ : C(X, EuclideanSpace ℝ (Fin m)) :=
    ⟨fun z => WithLp.toLp 2 (ψ₀ z), (PiLp.continuous_toLp 2 _).comp ψ₀.continuous⟩
  have hψ : ∀ (g : G) (z : X), ψ (g • z) = g • ψ z := fun g z => by
    change WithLp.toLp 2 (ψ₀ (g • z)) = WithLp.toLp 2 (M g *ᵥ ψ₀ z)
    rw [hψ₀]
  have hψx : ψ x = v := by
    change WithLp.toLp 2 (ψ₀ ((⟨x, mem_orbit_self x⟩ : A) : X)) = v
    rw [hψ₀A]
    change WithLp.toLp 2 (M (c _) *ᵥ v') = v
    rw [hwd _ 1 (by rw [hc, one_smul]), map_one, one_mulVec]
  have hxy : stabilizer G v ≤ stabilizer G x := fun g hg => (hv g).mp hg
  exact ⟨_, (isSlice_preimage_of_retraction hxy hW hvW hWG r hr hrG
    (fun w hw => by
      obtain ⟨g, hg⟩ := hrW w hw
      exact ⟨g, hg.symm⟩) hrv ψ hψ hψx).1⟩

end Orthogonal

/-! ### Corollary II.5.5 -/

section Corollary

variable {x : X} {S : Set X}

/-- **Translates of a slice by an open set.** For a slice `S` at `x` and an open set `U ⊆ G`, the
set `U(S)` is open. -/
theorem IsSlice.isOpen_smul (h : IsSlice G x S) {U : Set G} (hU : IsOpen U) : IsOpen (U • S) := by
  obtain ⟨-, hS, ht⟩ := h
  set T := subMulActionOfSMulSubset (stabilizer G x) S hS.subset
  have : U • S = twistedSMul T '' (mk' '' (U ×ˢ univ)) := by
    ext y
    constructor
    · rintro ⟨g, hg, s, hs, rfl⟩
      exact ⟨mk g ⟨s, hs⟩, ⟨(g, ⟨s, hs⟩), ⟨hg, mem_univ _⟩, rfl⟩,
        twistedSMul_mk _ _ _⟩
    · rintro ⟨_, ⟨⟨g, s⟩, ⟨hg, -⟩, rfl⟩, rfl⟩
      exact ⟨g, hg, s, s.2, (twistedSMul_mk T g s).symm⟩
  rw [this]
  exact ht.isOpenEmbedding.isOpenMap _
    (isOpenQuotientMap_mk'.isOpenMap _ (hU.prod isOpen_univ))

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- **Isotropy groups near a slice.** For a slice `S` at `x`, the isotropy group of `u • s`,
`s ∈ S`, satisfies `u⁻¹ G_{u s} u ⊆ G_x`. -/
theorem IsSlice.map_conj_stabilizer_le (h : IsSlice G x S) {s : X} (hs : s ∈ S) (u : G) :
    (stabilizer G (u • s)).map (MulAut.conj u⁻¹).toMonoidHom ≤ stabilizer G x := by
  rintro _ ⟨k, hk, rfl⟩
  have hk' : k • u • s = u • s := hk
  have : (u⁻¹ * k * u) • s = s := by rw [mul_smul, mul_smul, hk', inv_smul_smul]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  exact h.mem_stabilizer hs (this.symm ▸ hs)

/-- **Corollary II.5.5, second sentence, for a point with a slice** (Bredon, *Introduction to
Compact Transformation Groups*, p. 86). If there is a slice at `x`, then for every neighborhood
`U` of `e` in `G` there is a neighborhood `V` of `x` such that every `y ∈ V` has
`u⁻¹ G_y u ⊆ G_x` for some `u ∈ U`. -/
theorem IsSlice.exists_nhds_conj_le (h : IsSlice G x S) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∃ u ∈ U,
      (stabilizer G y).map (MulAut.conj u⁻¹).toMonoidHom ≤ stabilizer G x := by
  refine ⟨interior U • S, (h.isOpen_smul isOpen_interior).mem_nhds
    ⟨1, mem_interior_iff_mem_nhds.mpr hU, x, h.mem, one_smul G x⟩, ?_⟩
  rintro _ ⟨u, hu, s, hs, rfl⟩
  exact ⟨u, interior_subset hu, h.map_conj_stabilizer_le hs u⟩

/-- **Corollary II.5.5, first sentence, for a point with a slice** (Bredon, *Introduction to
Compact Transformation Groups*, p. 86). If there is a slice at `x`, then the orbit `P = G(x)` has
an open neighborhood all of whose orbits `Q` have `type(Q) ≥ type(P)`: every isotropy group `G_y`
in it is conjugate to a subgroup of `G_x`. -/
theorem IsSlice.exists_isOpen_conj_le (h : IsSlice G x S) :
    ∃ N : Set X, IsOpen N ∧ orbit G x ⊆ N ∧ ∀ y ∈ N, ∃ g : G,
      (stabilizer G y).map (MulAut.conj g).toMonoidHom ≤ stabilizer G x := by
  refine ⟨(univ : Set G) • S, h.isOpen_smul isOpen_univ, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    exact smul_mem_smul (mem_univ g) h.mem
  · rintro _ ⟨u, -, s, hs, rfl⟩
    exact ⟨u⁻¹, h.map_conj_stabilizer_le hs u⟩

end Corollary

end TopComb
