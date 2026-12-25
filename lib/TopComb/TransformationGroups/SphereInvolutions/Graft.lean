module

public import TopComb.TransformationGroups.SphereInvolutions.LocalMaps

/-!
# Insertion of maps along an open embedding

Let `φ : N → M` be an injective local diffeomorphism, let `J : M → M'` and `g : N → M'` be maps
such that `g = J ∘ φ` outside a set `C` with closed image `φ(C)`. The map `TopComb.graft φ g J`
is `g ∘ φ⁻¹` on the range of `φ` and `J` elsewhere.

* `TopComb.contMDiff_graft`, `TopComb.isLocalDiffeomorph_graft`: it is smooth, and a local
  diffeomorphism, if `g` and `J` are;
* `TopComb.graft_involutive`: insertion of an involution in an involution;
* `TopComb.FixedOrientation.glue`: the orientation of the fixed set of the insertion.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open scoped Manifold ContDiff

namespace TopComb

section Basic

variable {N M M' : Type*} {φ : N → M} {g : N → M'} {J : M → M'} {C : Set N}

open Classical in
/-- **Insertion of a map along an embedding.** The map `g ∘ φ⁻¹` on the range of `φ` and `J`
elsewhere. -/
def graft (φ : N → M) (g : N → M') (J : M → M') (x : M) : M' :=
  if h : ∃ v, φ v = x then g h.choose else J x

theorem graft_apply (hφ : Function.Injective φ) (v : N) : graft φ g J (φ v) = g v := by
  have h : ∃ w, φ w = φ v := ⟨v, rfl⟩
  rw [graft, dite_eq_left h, hφ h.choose_spec]

theorem graft_of_notMem_image (hφ : Function.Injective φ) (hg : ∀ v ∉ C, g v = J (φ v)) {x : M}
    (hx : x ∉ φ '' C) : graft φ g J x = J x := by
  by_cases h : ∃ v, φ v = x
  · obtain ⟨v, rfl⟩ := h
    rw [graft_apply hφ, hg v fun hv => hx (mem_image_of_mem φ hv)]
  · rw [graft, dite_eq_right h]

theorem graft_of_notMem_range {x : M} (hx : x ∉ range φ) : graft φ g J x = J x :=
  dite_eq_right hx

theorem mem_range_or_notMem_image (x : M) (φ : N → M) (C : Set N) :
    (∃ v, φ v = x) ∨ x ∉ φ '' C := by
  by_cases h : ∃ v, φ v = x
  · exact Or.inl h
  · exact Or.inr fun ⟨v, _, hv⟩ => h ⟨v, hv⟩

/-- **Insertion of an involution** `t` along an embedding that carries it to `J` outside `C`. -/
theorem graft_involutive (hφ : Function.Injective φ) {t : N → N} {J : M → M}
    (ht : Function.Involutive t) (hJ : Function.Involutive J) (h : ∀ v ∉ C, φ (t v) = J (φ v))
    (hC : ∀ x ∉ φ '' C, J x ∉ φ '' C) : Function.Involutive (graft φ (φ ∘ t) J) := fun x => by
  rcases mem_range_or_notMem_image x φ C with ⟨v, rfl⟩ | hx
  · rw [graft_apply hφ, Function.comp_apply, graft_apply hφ, Function.comp_apply, ht]
  · have h1 : ∀ y ∉ φ '' C, graft φ (φ ∘ t) J y = J y := fun y hy => graft_of_notMem_image hφ h hy
    rw [h1 x hx, h1 _ (hC x hx), hJ]

/-- **Maps between insertions.** A map `h` commutes with two insertions if it does so on the range
of the embedding and outside `φ(C)`. -/
theorem graft_comm {P Q : Type*} (hφ : Function.Injective φ) (hg : ∀ v ∉ C, g v = J (φ v))
    {h : M' → Q} {k : M → P} {f : P → Q} (h1 : ∀ v, h (g v) = f (k (φ v)))
    (h2 : ∀ x ∉ φ '' C, h (J x) = f (k x)) (x : M) : h (graft φ g J x) = f (k x) := by
  rcases mem_range_or_notMem_image x φ C with ⟨v, rfl⟩ | hx
  · rw [graft_apply hφ, h1]
  · rw [graft_of_notMem_image hφ hg hx, h2 x hx]

theorem graft_injective (hφ : Function.Injective φ) (hg : ∀ v ∉ C, g v = J (φ v))
    (hgi : Function.Injective g) (hJ : InjOn J (φ '' C)ᶜ)
    (hd : ∀ v ∈ C, ∀ x ∉ φ '' C, g v ≠ J x) : Function.Injective (graft φ g J) := by
  intro x y hxy
  by_cases hx : x ∈ φ '' C <;> by_cases hy : y ∈ φ '' C
  · obtain ⟨v, -, rfl⟩ := hx
    obtain ⟨w, -, rfl⟩ := hy
    rw [graft_apply hφ, graft_apply hφ] at hxy
    rw [hgi hxy]
  · obtain ⟨v, hv, rfl⟩ := hx
    rw [graft_apply hφ, graft_of_notMem_image hφ hg hy] at hxy
    exact absurd hxy (hd v hv y hy)
  · obtain ⟨v, hv, rfl⟩ := hy
    rw [graft_apply hφ, graft_of_notMem_image hφ hg hx] at hxy
    exact absurd hxy.symm (hd v hv x hx)
  · rw [graft_of_notMem_image hφ hg hx, graft_of_notMem_image hφ hg hy] at hxy
    exact hJ hx hy hxy

end Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {φ : N → M} {g : N → M'} {J : M → M'} {C : Set N}

omit [TopologicalSpace M'] in
/-- Near a point of the range the insertion is `g` composed with a local inverse of `φ`. -/
theorem eventually_graft_eq (hφ : Function.Injective φ) {v : N}
    (hd : IsLocalDiffeomorphAt IN I ∞ φ v) :
    ∃ ψ : M → N, IsLocalDiffeomorphAt I IN ∞ ψ (φ v) ∧ ψ (φ v) = v ∧
      graft φ g J =ᶠ[𝓝 (φ v)] g ∘ ψ := by
  refine ⟨hd.localInverse, hd.localInverse_isLocalDiffeomorphAt,
    hd.localInverse_left_inv hd.localInverse_mem_target, ?_⟩
  filter_upwards [hd.localInverse_eventuallyEq_right] with x hx
  have h : φ (hd.localInverse x) = x := hx
  conv_lhs => rw [← h]
  exact graft_apply hφ _

omit [TopologicalSpace M'] [TopologicalSpace N] in
/-- Near a point outside `φ(C)` the insertion is `J`. -/
theorem eventuallyEq_graft (hφ : Function.Injective φ) (hg : ∀ v ∉ C, g v = J (φ v))
    (hC : IsClosed (φ '' C)) {x : M} (hx : x ∉ φ '' C) : graft φ g J =ᶠ[𝓝 x] J := by
  filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy using graft_of_notMem_image hφ hg hy

/-- **Insertions are smooth.** -/
theorem contMDiff_graft (hφ : Function.Injective φ) (hd : IsLocalDiffeomorph IN I ∞ φ)
    (hg : ∀ v ∉ C, g v = J (φ v)) (hC : IsClosed (φ '' C)) (hgs : ContMDiff IN I' ∞ g)
    (hJ : ∀ x ∉ φ '' C, ContMDiffAt I I' ∞ J x) : ContMDiff I I' ∞ (graft φ g J) := fun x => by
  rcases mem_range_or_notMem_image x φ C with ⟨v, rfl⟩ | hx
  · obtain ⟨ψ, h1, h2, h3⟩ := eventually_graft_eq (g := g) (J := J) hφ (hd v)
    exact (ContMDiffAt.comp (φ v) (h2.symm ▸ hgs _) h1.contMDiffAt).congr_of_eventuallyEq h3
  · exact (hJ x hx).congr_of_eventuallyEq (eventuallyEq_graft hφ hg hC hx)

/-- A map that agrees near a point with a local diffeomorphism is one. -/
theorem isLocalDiffeomorphAt_congr {f f' : M → M'} {x : M}
    (h : IsLocalDiffeomorphAt I I' ∞ f' x) (hf : f =ᶠ[𝓝 x] f') :
    IsLocalDiffeomorphAt I I' ∞ f x := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hf
  let Φ := h.localInverse.symm.restrOpen U hUo
  have hΦ : Φ.source = h.localInverse.target ∩ U := PartialDiffeomorph.restrOpen_source _ _
  refine TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Φ)
    (hΦ ▸ ⟨h.localInverse_mem_target, hxU⟩) fun y hy => ?_
  rw [hΦ] at hy
  rw [hU y hy.2]
  have h1 := h.localInverse_right_inv (h.localInverse.map_target hy.1)
  rw [h.localInverse.right_inv hy.1] at h1
  exact h1.trans (congrFun
    (PartialDiffeomorph.coe_restrOpen h.localInverse.symm hUo).symm y)

/-- **Insertions of local diffeomorphisms.** -/
theorem isLocalDiffeomorph_graft (hφ : Function.Injective φ) (hd : IsLocalDiffeomorph IN I ∞ φ)
    (hg : ∀ v ∉ C, g v = J (φ v)) (hC : IsClosed (φ '' C)) (hgs : IsLocalDiffeomorph IN I' ∞ g)
    (hJ : ∀ x ∉ φ '' C, IsLocalDiffeomorphAt I I' ∞ J x) :
    IsLocalDiffeomorph I I' ∞ (graft φ g J) := fun x => by
  rcases mem_range_or_notMem_image x φ C with ⟨v, rfl⟩ | hx
  · obtain ⟨ψ, h1, h2, h3⟩ := eventually_graft_eq (g := g) (J := J) hφ (hd v)
    have h4 : IsLocalDiffeomorphAt IN I' ∞ g (ψ (φ v)) := hgs _
    exact isLocalDiffeomorphAt_congr (h1.comp _ _ h4) h3
  · exact isLocalDiffeomorphAt_congr (hJ x hx) (eventuallyEq_graft hφ hg hC hx)

section Orientation

variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold IN ∞ N] [IsManifold IN 1 N] {k : ℕ}
  {t : N → N} {T J : M → M}

omit [IsManifold I ∞ M] in
theorem OrientsNear.congr {P P' : ∀ y : M, (Fin k → TangentSpace I y) → Prop} {x : M}
    (h : OrientsNear I J P' x) (hJ : J =ᶠ[𝓝 x] T)
    (hP : ∀ᶠ y in 𝓝 x, T y = y → ∀ b, P' y b ↔ P y b) : OrientsNear I T P x := by
  obtain ⟨V, hV, h⟩ := h
  refine ⟨V, hV, ?_⟩
  filter_upwards [h, hP, hJ, hJ.eventually_nhds] with y h1 h2 h3 h4 hTy
  obtain ⟨⟨h5, h6⟩, h7⟩ := h1 (by rw [h3, hTy])
  refine ⟨⟨h5, fun v => ?_⟩, fun b => by rw [← h2 hTy, h7]⟩
  rw [h6]
  have h8 : mfderiv I I J y = mfderiv I I T y := Filter.EventuallyEq.mfderiv_eq h4
  have h9 : (mfderiv I I J y v : E) = mfderiv I I T y v := by rw [h8]; rfl
  exact iff_of_eq (congrArg (· = (v : E)) h9)

/-- **Gluing orientations of fixed sets.** Let `φ : N → M` be an injective local diffeomorphism that
carries `t` to `T`, and let `T = J` outside the closed set `φ(C)`. An orientation of the fixed set
of `t` and an orientation of the fixed set of `J` that agree outside `C` define an orientation of
the fixed set of `T`. -/
def FixedOrientation.glue (hφ : Function.Injective φ) (hd : IsLocalDiffeomorph IN I ∞ φ)
    (hC : IsClosed (φ '' C)) (ht : MDifferentiable IN IN t) (hT : MDifferentiable I I T)
    (hc : ∀ v, φ (t v) = T (φ v)) (hJ : ∀ x ∉ φ '' C, T =ᶠ[𝓝 x] J)
    (o : FixedOrientation IN t k) (o' : FixedOrientation I J k)
    (h : ∀ v ∉ C, ∀ b, o.Positive v b ↔ o'.Positive (φ v) fun i => mfderiv IN I φ v (b i)) :
    FixedOrientation I T k where
  Positive x b := T x = x ∧ ((x ∉ φ '' C ∧ o'.Positive x b) ∨
    ∃ v c, φ v = x ∧ o.Positive v c ∧ ∀ i, (b i : E) = mfderiv IN I φ v (c i))
  apply_eq_of_positive h := h.1
  orientsNear x hx := by
    rcases mem_range_or_notMem_image x φ C with ⟨v, rfl⟩ | hx'
    · have hv : t v = v := hφ (by rw [hc, hx])
      refine (o.orientsNear v hv).map hv (hd v) (.of_forall ht) (.of_forall fun _ => hT _)
        (.of_forall hc) (.of_forall fun y hy b => ⟨fun hb => ⟨by rw [← hc, hy], Or.inr
          ⟨y, b, rfl, hb, fun _ => rfl⟩⟩, ?_⟩)
      rintro ⟨-, ⟨h1, h2⟩ | ⟨w, c, h1, h2, h3⟩⟩
      · exact (h y (fun hy => h1 (mem_image_of_mem φ hy)) b).2 h2
      · obtain rfl := hφ h1
        obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_mfderiv (hd w)
        have : b = c := funext fun i => L.injective (by rw [hL, hL]; exact h3 i)
        rwa [this]
    · refine (o'.orientsNear x (by rw [← (hJ x hx').eq_of_nhds, hx])).congr (hJ x hx').symm ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hx', (hJ x hx').eventually_nhds] with y hy hy' hTy b
      refine ⟨fun hb => ⟨hTy, Or.inl ⟨hy, hb⟩⟩, ?_⟩
      rintro ⟨-, ⟨-, h2⟩ | ⟨w, c, rfl, h2, h3⟩⟩
      · exact h2
      · have h4 := (h w (fun hw => hy (mem_image_of_mem φ hw)) c).1 h2
        rwa [show b = fun i => mfderiv IN I φ w (c i) from funext h3]

end Orientation

end TopComb
