module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Smooth parametrizations of subsets of vector spaces

Let `S` be a subset of a finite-dimensional real vector space `V` and `x ∈ S`. A smooth
parametrization of `S` near `x` is a homeomorphism `P` of a neighbourhood of `0` in a vector space
`T` with a neighbourhood of `x` in `S`, `P(0) = x`, that is smooth as a map to `V` and has a smooth
left inverse on a neighbourhood of `x` in `V`.

* `TopComb.OddFunctionTubes.IsSubsetParam`: this notion;
* `TopComb.OddFunctionTubes.exists_isSubsetParam`: the construction from a pair of smooth maps;
* `TopComb.OddFunctionTubes.IsSubsetParam.exists_openPartialHomeomorph`: a smooth map between
  subsets with an injective derivative along the parametrizations is a local homeomorphism if the
  dimensions agree;
* `TopComb.OddFunctionTubes.exists_isOpenEmbedding_restrict`: a map that is a local homeomorphism
  at the points of a compact set, and injective on it, is an open embedding of a neighbourhood.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module

open scoped ContDiff

namespace TopComb.OddFunctionTubes

variable {V T V' T' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup T'] [NormedSpace ℝ T']

/-- **Smooth parametrizations** of the subset `S` near the point `x`. -/
structure IsSubsetParam (S : Set V) (x : V) (P : OpenPartialHomeomorph T S) : Prop where
  zero_mem : (0 : T) ∈ P.source
  apply_zero : (P 0 : V) = x
  eventually_contDiffAt : ∀ᶠ t in 𝓝 (0 : T), ContDiffAt ℝ ∞ (fun t => (P t : V)) t
  exists_leftInverse : ∃ l : V → T, (∀ᶠ s in 𝓝 x, ContDiffAt ℝ ∞ l s) ∧
    ∀ᶠ t in 𝓝 (0 : T), l (P t) = t

/-- **Parametrizations from a pair of smooth maps** `φ : T → V`, `l : V → T` that are inverse to
each other near `0 ∈ T` and near `x ∈ S`. -/
theorem exists_isSubsetParam {S : Set V} {x : V} (hx : x ∈ S) {φ : T → V} {l : V → T}
    (hφ : ∀ᶠ t in 𝓝 (0 : T), ContDiffAt ℝ ∞ φ t) (hl : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ ∞ l s)
    (hφ0 : φ 0 = x)
    (hS : ∀ᶠ t in 𝓝 (0 : T), φ t ∈ S) (hlφ : ∀ᶠ t in 𝓝 (0 : T), l (φ t) = t)
    (hφl : ∀ᶠ s in 𝓝 x, s ∈ S → φ (l s) = s) :
    ∃ P : OpenPartialHomeomorph T S, IsSubsetParam S x P ∧
      ∀ᶠ t in 𝓝 (0 : T), (P t : V) = φ t := by
  classical
  have c1 : ∀ᶠ t in 𝓝 (0 : T), ContinuousAt φ t := hφ.mono fun _ h => h.continuousAt
  have c2 : ∀ᶠ s in 𝓝 x, ContinuousAt l s := hl.mono fun _ h => h.continuousAt
  obtain ⟨O, hO, hOo, h0O⟩ := eventually_nhds_iff.1 (c1.and (hS.and hlφ))
  obtain ⟨O', hO', hOo', hxO'⟩ := eventually_nhds_iff.1 (c2.and hφl)
  let p : T → S := fun t => if h : φ t ∈ S then ⟨φ t, h⟩ else ⟨x, hx⟩
  have hp : ∀ t ∈ O, (p t : V) = φ t := fun t ht =>
    congrArg Subtype.val (dite_eq_left (hO t ht).2.1)
  have hcφ : ContinuousOn φ O := fun t ht => (hO t ht).1.continuousWithinAt
  have hcl : ContinuousOn l O' := fun s hs => (hO' s hs).1.continuousWithinAt
  let P : OpenPartialHomeomorph T S :=
    { toFun := p
      invFun := fun s => l s
      source := O ∩ φ ⁻¹' O'
      target := Subtype.val ⁻¹' (O' ∩ l ⁻¹' O)
      map_source' := fun t ht => by
        change (p t : V) ∈ O' ∩ l ⁻¹' O
        rw [hp t ht.1]
        exact ⟨ht.2, by rw [mem_preimage, (hO t ht.1).2.2]; exact ht.1⟩
      map_target' := fun s hs => ⟨hs.2, by
        rw [mem_preimage, (hO' s hs.1).2 s.2]
        exact hs.1⟩
      left_inv' := fun t ht => by rw [hp t ht.1, (hO t ht.1).2.2]
      right_inv' := fun s hs => Subtype.ext (by rw [hp _ hs.2, (hO' s hs.1).2 s.2])
      open_source := hcφ.isOpen_inter_preimage hOo hOo'
      open_target := (hcl.isOpen_inter_preimage hOo' hOo).preimage continuous_subtype_val
      continuousOn_toFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
        ((hcφ.mono inter_subset_left).congr fun t ht => hp t ht.1)
      continuousOn_invFun := hcl.comp continuous_subtype_val.continuousOn fun s hs => hs.1 }
  have hPφ : ∀ᶠ t in 𝓝 (0 : T), (P t : V) = φ t := by
    filter_upwards [hOo.mem_nhds h0O] with t ht using hp t ht
  refine ⟨P, ⟨⟨h0O, ?_⟩, ?_, ?_, l, hl, ?_⟩, hPφ⟩
  · rw [mem_preimage, hφ0]
    exact hxO'
  · exact (hp 0 h0O).trans hφ0
  · filter_upwards [hφ, hPφ.eventually_nhds] with t h1 h2 using h1.congr_of_eventuallyEq h2
  · filter_upwards [hPφ, hlφ] with t h1 h2
    rw [h1, h2]

namespace IsSubsetParam

variable {S : Set V} {x : V} {P : OpenPartialHomeomorph T S} {S' : Set V'} {x' : V'}
  {P' : OpenPartialHomeomorph T' S'}

theorem mem (h : IsSubsetParam S x P) : x ∈ S := h.apply_zero ▸ (P 0).2

theorem contDiffAt (h : IsSubsetParam S x P) : ContDiffAt ℝ ∞ (fun t => (P t : V)) 0 :=
  h.eventually_contDiffAt.self_of_nhds

theorem hasFDerivAt (h : IsSubsetParam S x P) :
    HasFDerivAt (fun t => (P t : V)) (fderiv ℝ (fun t => (P t : V)) 0) 0 :=
  (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt

/-- The left inverse is a right inverse on `S` near `x`. -/
theorem eventually_right_inv (h : IsSubsetParam S x P) {l : V → T}
    (hl : ∀ᶠ t in 𝓝 (0 : T), l (P t) = t) : ∀ᶠ s in 𝓝[S] x, ∃ t ∈ P.source, (P t : V) = s ∧
      l s = t := by
  have h0 : P 0 = ⟨x, h.mem⟩ := Subtype.ext h.apply_zero
  have h1 : (⟨x, h.mem⟩ : S) ∈ P.target := h0 ▸ P.map_source h.zero_mem
  have h2 : P.symm ⟨x, h.mem⟩ = 0 := by rw [← h0, P.left_inv h.zero_mem]
  have h3 : ∀ᶠ s in 𝓝 (⟨x, h.mem⟩ : S), l (P (P.symm s)) = P.symm s := by
    have := (P.continuousAt_symm h1).tendsto
    rw [h2] at this
    exact this.eventually hl
  rw [← map_nhds_subtype_val ⟨x, h.mem⟩, eventually_map]
  filter_upwards [h3, P.open_target.mem_nhds h1] with s h4 h5
  exact ⟨P.symm s, P.map_target h5, congrArg Subtype.val (P.right_inv h5), by
    rw [P.right_inv h5] at h4; exact h4⟩

/-- **Local homeomorphisms between subsets.** Let `g` be a map from `S` to `S'` that is, near `x`,
the restriction of a map `G` smooth at `x`. If the derivative of `G` is injective on the tangent
space and the dimensions of the parameter spaces agree, then `g` is a homeomorphism near `x`, and
its inverse is the restriction of a smooth map. -/
theorem exists_openPartialHomeomorph [FiniteDimensional ℝ T] [FiniteDimensional ℝ T']
    (h : IsSubsetParam S x P) (h' : IsSubsetParam S' x' P') (hd : finrank ℝ T = finrank ℝ T')
    {g : S → S'} {G : V → V'} (hG : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ ∞ G s) (hx : G x = x')
    (hg : ∀ᶠ s : S in 𝓝 ⟨x, h.mem⟩, (g s : V') = G s)
    (hinj : ∀ v, fderiv ℝ G x (fderiv ℝ (fun t => (P t : V)) 0 v) = 0 → v = 0) :
    ∃ (e : OpenPartialHomeomorph S S') (H : V' → V), (⟨x, h.mem⟩ : S) ∈ e.source ∧
      (∀ s ∈ e.source, e s = g s) ∧ (∀ s ∈ e.target, (e.symm s : V) = H s) ∧
      ∀ᶠ s in 𝓝 x', ContDiffAt ℝ ∞ H s := by
  have := FiniteDimensional.completeSpace ℝ T
  obtain ⟨l, hl, hlP⟩ := h'.exists_leftInverse
  let φ : T → V := fun t => (P t : V)
  let φ' : T' → V' := fun t => (P' t : V')
  have h0 : P 0 = ⟨x, h.mem⟩ := Subtype.ext h.apply_zero
  have hφ0 : φ 0 = x := h.apply_zero
  have hφ0' : φ' 0 = x' := h'.apply_zero
  let k : T → T' := l ∘ G ∘ φ
  have hk0 : k 0 = 0 := by
    change l (G (φ 0)) = 0
    rw [hφ0, hx, ← hφ0']
    exact hlP.self_of_nhds
  have hφc : Tendsto φ (𝓝 0) (𝓝 x) := by
    have : Tendsto φ (𝓝 0) (𝓝 (φ 0)) := h.contDiffAt.continuousAt.tendsto
    rwa [hφ0] at this
  have hGφ' : ∀ᶠ t in 𝓝 (0 : T), ContDiffAt ℝ ∞ (G ∘ φ) t := by
    filter_upwards [h.eventually_contDiffAt, hφc.eventually hG] with t h1 h2 using h2.comp t h1
  have hGφ : ContDiffAt ℝ ∞ (G ∘ φ) 0 := hGφ'.self_of_nhds
  have hGc : Tendsto (G ∘ φ) (𝓝 0) (𝓝 x') := by
    have := hGφ.continuousAt.tendsto
    rwa [Function.comp_apply, hφ0, hx] at this
  have hk' : ∀ᶠ t in 𝓝 (0 : T), ContDiffAt ℝ ∞ k t := by
    filter_upwards [hGφ', hGc.eventually hl] with t h1 h2 using h2.comp t h1
  have hk : ContDiffAt ℝ ∞ k 0 := hk'.self_of_nhds
  have hkc : Tendsto k (𝓝 0) (𝓝 0) := by
    have := hk.continuousAt.tendsto
    rwa [hk0] at this
  -- `g ∘ P` near `0`
  have hPc : Tendsto P (𝓝 0) (𝓝 ⟨x, h.mem⟩) := h0 ▸ P.continuousAt h.zero_mem
  have hgP : ∀ᶠ t in 𝓝 (0 : T), (g (P t) : V') = G (φ t) := hPc.eventually hg
  have hGt : Tendsto (fun t => G (φ t)) (𝓝 0) (𝓝[S'] x') :=
    tendsto_nhdsWithin_iff.2 ⟨hGc, hgP.mono fun t ht => ht ▸ (g (P t)).2⟩
  have hfac : ∀ᶠ t in 𝓝 (0 : T), k t ∈ P'.source ∧ φ' (k t) = G (φ t) :=
    (hGt.eventually (h'.eventually_right_inv hlP)).mono fun t ⟨t', h1, h2, h3⟩ => by
      have h4 : k t = t' := h3
      rw [h4]
      exact ⟨h1, h2⟩
  have hker : ∀ v, fderiv ℝ k 0 v = 0 → v = 0 := fun v hv => by
    refine hinj v ?_
    have h1 : HasFDerivAt φ' (fderiv ℝ φ' 0) (k 0) := by rw [hk0]; exact h'.hasFDerivAt
    have h2 := h1.comp 0 (hk.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt G (fderiv ℝ G x) (φ 0) := by
      rw [hφ0]; exact (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h4 := h3.comp 0 h.hasFDerivAt
    have h5 := h4.unique (h2.congr_of_eventuallyEq (hfac.mono fun t ht => ht.2.symm))
    have h6 := DFunLike.congr_fun h5 v
    refine h6.trans ?_
    change fderiv ℝ φ' 0 (fderiv ℝ k 0 v) = 0
    exact (congrArg (fderiv ℝ φ' 0) hv).trans (map_zero _)
  let K : T ≃L[ℝ] T' := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ k 0 : T →ₗ[ℝ] T')
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hker)) hd).toContinuousLinearEquiv
  have hK : HasFDerivAt k (K : T →L[ℝ] T') 0 := (hk.differentiableAt (by simp)).hasFDerivAt
  let κ := hk.toOpenPartialHomeomorph k hK (by simp)
  have hκ0 : (0 : T) ∈ κ.source := hk.mem_toOpenPartialHomeomorph_source hK (by simp)
  have hκt : (0 : T') ∈ κ.target := hk0 ▸ κ.map_source hκ0
  have hκs : κ.symm 0 = 0 := by
    have := κ.left_inv hκ0
    rwa [show κ 0 = 0 from hk0] at this
  have hκc : Tendsto κ.symm (𝓝 0) (𝓝 0) := by
    have := (κ.continuousAt_symm hκt).tendsto
    rwa [hκs] at this
  -- the inverse of `k` is smooth near `0`
  have hinv : ∀ᶠ t in 𝓝 (0 : T'), ContDiffAt ℝ ∞ κ.symm t := by
    have h1 : ∀ᶠ t in 𝓝 (0 : T), fderiv ℝ k t ∈ range ((↑) : (T ≃L[ℝ] T') → T →L[ℝ] T') := by
      refine (hk.continuousAt_fderiv (by simp)).eventually ?_
      rw [hK.fderiv]
      exact ContinuousLinearEquiv.nhds K
    filter_upwards [hκc.eventually h1, hκc.eventually hk', κ.open_target.mem_nhds hκt] with
      t ⟨M, hM⟩ h3 h4
    refine κ.contDiffAt_symm h4 (f₀' := M) ?_ h3
    rw [hM]
    exact (h3.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨O, hO, hOo, h0O⟩ := eventually_nhds_iff.1 ((hfac.and hgP).and (hkc.eventually hlP))
  let e := (P.symm.trans (κ.restrOpen O hOo)).trans P'
  have hs : P.symm ⟨x, h.mem⟩ = 0 := by rw [← h0, P.left_inv h.zero_mem]
  have ht : (⟨x, h.mem⟩ : S) ∈ P.target := h0 ▸ P.map_source h.zero_mem
  have hl0 : l x' = 0 := by rw [← hφ0']; exact hlP.self_of_nhds
  refine ⟨e, φ ∘ κ.symm ∘ l, ?_, fun s hs' => ?_, fun s hs' => ?_, ?_⟩
  · refine ⟨⟨ht, ?_⟩, ?_⟩
    · change P.symm ⟨x, h.mem⟩ ∈ κ.source ∩ O
      rw [hs]
      exact ⟨hκ0, h0O⟩
    · change k (P.symm ⟨x, h.mem⟩) ∈ P'.source
      rw [hs, hk0]
      exact h'.zero_mem
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hs'
    have h4 := (hO (P.symm s) h2.2).1
    refine Subtype.ext ?_
    change φ' (k (P.symm s)) = _
    rw [h4.1.2, ← h4.2, P.right_inv h1]
  · obtain ⟨h1, h2, h3⟩ := hs'
    have h4 : P'.symm s ∈ κ.target := h2.1
    have h5 : κ.symm (P'.symm s) ∈ O := h2.2
    have h6 : k (κ.symm (P'.symm s)) = P'.symm s := κ.right_inv h4
    have h7 := (hO _ h5).2
    rw [h6, P'.right_inv h1] at h7
    change φ (κ.symm (P'.symm s)) = φ (κ.symm (l s))
    rw [h7]
  · have h1 : Tendsto l (𝓝 x') (𝓝 0) := by
      have := hl.self_of_nhds.continuousAt.tendsto
      rwa [hl0] at this
    filter_upwards [hl, h1.eventually hinv, (hκc.comp h1).eventually h.eventually_contDiffAt] with
      s h2 h3 h4 using ContDiffAt.comp s (g := φ) h4 (h3.comp s h2)

end IsSubsetParam

/-- **Open embeddings near a compact set.** Let `g : A → B` be a map to a Hausdorff space that is
injective on the compact set `K` and agrees with a local homeomorphism near every point of `K`.
Then `g` restricts to an open embedding of an open neighbourhood of `K`. -/
theorem exists_isOpenEmbedding_restrict {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] {g : A → B} {K : Set A} (hK : IsCompact K) (hinj : InjOn g K)
    (hloc : ∀ x ∈ K, ∃ e : OpenPartialHomeomorph A B, x ∈ e.source ∧ ∀ z ∈ e.source, e z = g z) :
    ∃ O : Set A, IsOpen O ∧ K ⊆ O ∧ ContinuousOn g O ∧ InjOn g O ∧
      ∀ O' ⊆ O, IsOpen O' → IsOpen (g '' O') := by
  choose e he heg using hloc
  have hc : ∀ x ∈ K, ContinuousAt g x := fun x hx => ((e x hx).continuousAt (he x hx)).congr
    (Filter.eventually_of_mem ((e x hx).open_source.mem_nhds (he x hx)) (heg x hx))
  obtain ⟨t, ht, hti⟩ := hinj.exists_mem_nhdsSet hK hc fun x hx =>
    ⟨(e x hx).source, (e x hx).open_source.mem_nhds (he x hx), fun a ha b hb hab =>
      (e x hx).injOn ha hb (by rw [heg x hx a ha, heg x hx b hb, hab])⟩
  obtain ⟨O, hO, hKO, hOt⟩ := mem_nhdsSet_iff_exists.1 ht
  refine ⟨O ∩ ⋃ (x) (hx : x ∈ K), (e x hx).source,
    hO.inter (isOpen_iUnion fun x => isOpen_iUnion fun hx => (e x hx).open_source),
    fun x hx => ⟨hKO hx, mem_iUnion₂.2 ⟨x, hx, he x hx⟩⟩, fun a ha => ?_,
    hti.mono (inter_subset_left.trans hOt), fun O' hO' hOo => isOpen_iff_mem_nhds.2 ?_⟩
  · obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 ha.2
    exact (((e x hx).continuousAt hax).congr (Filter.eventually_of_mem
      ((e x hx).open_source.mem_nhds hax) (heg x hx))).continuousWithinAt
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (hO' ha).2
    have h1 := (e x hx).isOpen_image_of_subset_source ((e x hx).open_source.inter hOo)
      inter_subset_left
    refine Filter.mem_of_superset (h1.mem_nhds ⟨a, ⟨hax, ha⟩, heg x hx a hax⟩) ?_
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    exact ⟨z, hz2, (heg x hx z hz1).symm⟩

end TopComb.OddFunctionTubes
