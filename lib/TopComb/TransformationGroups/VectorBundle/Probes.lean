module

public import TopComb.TransformationGroups.VectorBundle.Pullback
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Fibrewise constructions with vector bundles

Let `A` be a family of finite-dimensional vector spaces over `X`, with a jointly injective family of
fibrewise linear maps ("probes") `q i : A → E i` to vector bundles over `X`. The total space of `A`
gets the coarsest topology for which the projection and all probes are continuous
(`TopVectorBundle.probeTopology`). If near each point `x` there are local frames of the `E i` and
isomorphisms `A y ≅ A x` compatible with the probes, `A` is a vector bundle
(`TopVectorBundle.ofProbes`). In this way we obtain

* the tensor product `F ⊗ V` of a vector bundle with a vector space (`TopVectorBundle.tensor`), with
  the probes `id ⊗ ℓ : F ⊗ V → F` for the linear forms `ℓ` on `V`;
* the direct sum of a locally finite family of vector bundles (`TopVectorBundle.directSum`), with
  the projections to the summands as probes.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function
open scoped TensorProduct

namespace TopComb

universe u v v' w

open LinearBundle

namespace TopVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-! ### Continuity of fibrewise sums -/

/-- Fibrewise linear combinations are continuous. -/
theorem continuous_sum (E : TopVectorBundle.{u, v, w} 𝕜 X) {Z J : Type*} [TopologicalSpace Z]
    (s : Finset J) {r : Z → X} (hr : Continuous r) (a : J → Z → 𝕜) (ha : ∀ j ∈ s, Continuous (a j))
    (f : ∀ (_ : J) (z : Z), E.Fiber (r z))
    (hf : ∀ j ∈ s, Continuous fun z => (⟨r z, f j z⟩ : E.Total)) :
    Continuous fun z => (⟨r z, ∑ j ∈ s, a j z • f j z⟩ : E.Total) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨n, φ, hφ⟩ := E.exists_localFrame (r z₀)
  let U : Set Z := r ⁻¹' φ.base
  have hU : IsOpen U := φ.isOpen_base.preimage hr
  have h1 : ContinuousOn (fun z => ∑ j ∈ s, a j z • φ.coord (r z) (f j z)) U :=
    continuousOn_finsetSum s fun j hj => (ha j hj).continuousOn.smul
      (φ.continuousOn_coord.comp (hf j hj).continuousOn fun z hz => hz)
  refine ((φ.continuousOn_frame.comp (hr.continuousOn.prodMk h1)
    fun z hz => ⟨hz, mem_univ _⟩).congr fun z hz => ?_).continuousAt (hU.mem_nhds hφ)
  change _ = (⟨r z, φ.frame (r z) (∑ j ∈ s, a j z • φ.coord (r z) (f j z))⟩ : E.Total)
  simp only [map_sum, map_smul, φ.frame_coord _ hz]

/-! ### Frames with values in a fibre -/

/-- Near `x` there is a local frame with values in the fibre over `x`, which is the identity
over `x`. -/
theorem exists_localFrame_fiber [CompleteSpace 𝕜] (E : TopVectorBundle.{u, v, w} 𝕜 X) (x : X) :
    ∃ c : LocalFrame 𝕜 E.Fiber (E.Fiber x), x ∈ c.base ∧ ∀ v, c.coord x v = v := by
  obtain ⟨n, φ, hφ⟩ := E.exists_localFrame x
  exact ⟨φ.trans (φ.equivAt hφ).symm.toContinuousLinearEquiv, hφ, fun v => φ.frame_coord x hφ v⟩

/-- A continuous map from the part of `E` over the open set `V` to the fibre `F_x` which is an
isomorphism on the fibres is a local frame. -/
theorem exists_localFrame_of_linearEquivAt [CompleteSpace 𝕜] {E : TopVectorBundle.{u, v, w} 𝕜 X}
    {Y : Type*} [TopologicalSpace Y] {F : TopVectorBundle 𝕜 Y} {T : E.Total → F.Total} {V : Set X}
    (hV : IsOpen V) (hT : ContinuousOn T {e | e.proj ∈ V}) {y : Y}
    (h : ∀ x ∈ V, LinearEquivAt 𝕜 T x y) :
    ∃ c : LocalFrame 𝕜 E.Fiber (F.Fiber y), c.base = V ∧
      ∀ x ∈ V, ∀ v, T ⟨x, v⟩ = ⟨y, c.coord x v⟩ := by
  classical
  choose L hL using h
  let A : ∀ x, E.Fiber x →ₗ[𝕜] F.Fiber y := fun x => if hx : x ∈ V then L x hx else 0
  let B : ∀ x, F.Fiber y →ₗ[𝕜] E.Fiber x := fun x => if hx : x ∈ V then (L x hx).symm else 0
  have hTA : ∀ x ∈ V, ∀ v, T ⟨x, v⟩ = ⟨y, A x v⟩ := fun x hx v => by simp [A, hx, hL]
  have hAB : ∀ x ∈ V, ∀ v, A x (B x v) = v := fun x hx v => by simp [A, B, hx]
  have hBA : ∀ x ∈ V, ∀ v, B x (A x v) = v := fun x hx v => by simp [A, B, hx]
  have hAc : ContinuousOn (fun e : E.Total => A e.proj e.2) (π Unit E.Fiber ⁻¹' V) := by
    rw [(F.isEmbedding_mk y).isInducing.continuousOn_iff]
    exact hT.congr fun e he => (hTA e.proj he e.2).symm
  refine ⟨⟨V, hV, A, B, hBA, hAB, hAc, ?_⟩, rfl, hTA⟩
  rintro ⟨x₀, w₀⟩ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨n, φ, hφ⟩ := E.exists_localFrame x₀
  obtain ⟨m, ψ, hψ⟩ := F.exists_localFrame y
  let U : Set X := V ∩ φ.base
  have hU : IsOpen U := hV.inter φ.isOpen_base
  let M : F.Fiber y ≃ₗ[𝕜] (Fin m → 𝕜) := ψ.equivAt hψ
  have hM : Continuous M := M.toLinearMap.continuous_of_finiteDimensional
  let P : X → (Fin n → 𝕜) →ₗ[𝕜] (Fin m → 𝕜) := fun x => M.toLinearMap ∘ₗ A x ∘ₗ φ.frame x
  let Q : X → (Fin m → 𝕜) →ₗ[𝕜] (Fin n → 𝕜) := fun x => φ.coord x ∘ₗ B x ∘ₗ M.symm.toLinearMap
  have hP : ∀ w, ContinuousOn (fun x => P x w) U := fun w =>
    hM.comp_continuousOn (hAc.comp (φ.continuousOn_frame.comp
      (continuousOn_id.prodMk continuousOn_const) fun x (hx : x ∈ U) => ⟨hx.2, mem_univ _⟩)
      fun x hx => hx.1)
  have hPQ : ∀ x ∈ U, ∀ w, P x (Q x w) = w := fun x hx w => by
    simp [P, Q, φ.frame_coord x hx.2, hAB x hx.1]
  have hQP : ∀ x ∈ U, ∀ w, Q x (P x w) = w := fun x hx w => by
    simp [P, Q, hBA x hx.1, φ.coord_frame x hx.2]
  have hQ := continuousOn_linear_inverse P Q hP hPQ hQP
  have h1 : ContinuousOn (fun p : X × F.Fiber y => (p.1, Q p.1 (M p.2))) (U ×ˢ univ) :=
    continuousOn_fst.prodMk (hQ.comp (continuousOn_fst.prodMk (hM.comp continuous_snd).continuousOn)
      fun p hp => ⟨hp.1, mem_univ _⟩)
  refine ((φ.continuousOn_frame.comp h1 fun p hp => ⟨hp.1.2, mem_univ _⟩).congr fun p hp => ?_)
    |>.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨⟨hx₀.1, hφ⟩, mem_univ _⟩)
  change _ = (⟨p.1, φ.frame p.1 (Q p.1 (M p.2))⟩ : E.Total)
  simp [Q, φ.frame_coord _ hp.1.2]

/-! ### Probes -/

section Probes

variable {ι : Type*} (E : ι → TopVectorBundle.{u, v', w} 𝕜 X) {A : X → Type v}
  [∀ x, AddCommGroup (A x)] [∀ x, Module 𝕜 (A x)] (q : ∀ i x, A x →ₗ[𝕜] (E i).Fiber x)

/-- The map of total spaces of a probe. -/
def probe (i : ι) (e : LinearBundle.Total A) : (E i).Total :=
  ⟨e.proj, q i e.proj e.2⟩

@[simp]
theorem proj_probe (i : ι) (e : LinearBundle.Total A) : (probe E q i e).proj = e.proj :=
  rfl

theorem probe_mk (i : ι) (x : X) (a : A x) : probe E q i ⟨x, a⟩ = ⟨x, q i x a⟩ :=
  rfl

/-- The coarsest topology for which the projection and all probes are continuous. -/
abbrev probeTopology : TopologicalSpace (LinearBundle.Total A) :=
  .induced (fun e => e.proj) inferInstance ⊓ ⨅ i, .induced (probe E q i) inferInstance

theorem continuous_probeTopology_iff {Z : Type*} [TopologicalSpace Z]
    {T : Z → LinearBundle.Total A} :
    letI := probeTopology E q
    Continuous T ↔
      Continuous (fun z => (T z).proj) ∧ ∀ i, Continuous fun z => probe E q i (T z) := by
  rw [continuous_inf_rng, continuous_induced_rng, continuous_iInf_rng]
  exact and_congr Iff.rfl (forall_congr' fun i => continuous_induced_rng)

variable {E q} in
theorem total_ext_of_probe (hinj : ∀ x a, (∀ i, q i x a = 0) → a = 0) {e e' : LinearBundle.Total A}
    (hp : e.proj = e'.proj) (h : ∀ i, probe E q i e = probe E q i e') : e = e' := by
  obtain ⟨x, a⟩ := e
  obtain ⟨x', a'⟩ := e'
  obtain rfl : x = x' := hp
  have : a = a' := sub_eq_zero.1 (hinj x _ fun i => by
    rw [map_sub, sub_eq_zero]
    exact TotalSpace.mk_injective (F := Unit) x (h i))
  rw [this]

variable [CompleteSpace 𝕜] [∀ x, FiniteDimensional 𝕜 (A x)]
  (hinj : ∀ x a, (∀ i, q i x a = 0) → a = 0)
  (hloc : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ c : ∀ i, LocalFrame 𝕜 (E i).Fiber ((E i).Fiber x), (∀ i, U ⊆ (c i).base) ∧
      ∀ y ∈ U, ∃ κ : A y ≃ₗ[𝕜] A x, ∀ i a, (c i).coord y (q i y a) = q i x (κ a))

include hinj hloc in
theorem probe_trivialization (x : X) :
    letI := probeTopology E q
    ∃ (n : ℕ) (e : Trivialization (Fin n → 𝕜) (π Unit A)), x ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, IsLinearMap 𝕜 fun v : A y => (e ⟨y, v⟩).2 := by
  classical
  let _ := probeTopology E q
  have hcont := (continuous_probeTopology_iff E q (T := id)).1 continuous_id
  obtain ⟨U, hU, hxU, c, hc, hκ⟩ := hloc x
  choose κ hκ using hκ
  let β := (Module.finBasis 𝕜 (A x)).equivFun
  let κ' : LinearBundle.Total A → A x := fun e => if h : e.proj ∈ U then κ e.proj h e.2 else 0
  have hκ' : ∀ (y) (h : y ∈ U) (a : A y), κ' ⟨y, a⟩ = κ y h a := fun y h a => by simp [κ', h]
  -- linear forms on `A x` are combinations of linear forms on the probes
  let Λ : Submodule 𝕜 (Module.Dual 𝕜 (A x)) :=
    Submodule.span 𝕜 {m | ∃ (i : ι) (ℓ : Module.Dual 𝕜 ((E i).Fiber x)), m = ℓ ∘ₗ q i x}
  have hΛ : Λ = ⊤ := by
    have h1 : Λ.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      refine hinj x a fun i => ?_
      rw [← Module.forall_dual_apply_eq_zero_iff 𝕜]
      intro ℓ
      exact (Submodule.mem_dualCoannihilator a).1 ha _ (Submodule.subset_span ⟨i, ℓ, rfl⟩)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Λ), h1,
      Submodule.dualAnnihilator_bot]
  have hform : ∀ m : Module.Dual 𝕜 (A x), ContinuousOn (fun e => m (κ' e)) (π Unit A ⁻¹' U) := by
    intro m
    have hm : m ∈ Λ := hΛ ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i, ℓ, rfl⟩ := hm
      have h1 : ContinuousOn (fun e => ℓ ((c i).coord (probe E q i e).proj (probe E q i e).2))
          (π Unit A ⁻¹' U) :=
        ℓ.continuous_of_finiteDimensional.comp_continuousOn
          ((c i).continuousOn_coord.comp (hcont.2 i).continuousOn fun e he => hc i he)
      refine h1.congr fun e he => ?_
      have he' : e.proj ∈ U := he
      change ℓ (q i x (κ' ⟨e.proj, e.2⟩)) = ℓ ((c i).coord e.proj (q i e.proj e.2))
      rw [hκ' _ he', hκ]
    | zero => exact continuousOn_const
    | add m m' _ _ h h' => exact h.add h'
    | smul a m _ h => exact h.const_smul a
  let φ : LocalFrame 𝕜 A (Fin (Module.finrank 𝕜 (A x)) → 𝕜) :=
    .ofMaps hU (fun e => β (κ' e))
      (fun p => ⟨p.1, if h : p.1 ∈ U then (κ p.1 h).symm (β.symm p.2) else 0⟩)
      (continuousOn_pi.2 fun k => hform ((LinearMap.proj k) ∘ₗ β.toLinearMap)) (by
        rw [continuousOn_iff_continuous_domRestrict, continuous_probeTopology_iff]
        refine ⟨continuous_fst.comp continuous_subtype_val, fun i => ?_⟩
        have h1 : ContinuousOn (fun p : X × (Fin (Module.finrank 𝕜 (A x)) → 𝕜) =>
            (⟨p.1, (c i).frame p.1 (q i x (β.symm p.2))⟩ : (E i).Total)) (U ×ˢ univ) :=
          (c i).continuousOn_frame.comp (continuousOn_fst.prodMk
            ((q i x ∘ₗ β.symm.toLinearMap).continuous_of_finiteDimensional.comp
              continuous_snd).continuousOn) fun p hp => ⟨hc i hp.1, mem_univ _⟩
        refine (continuousOn_iff_continuous_domRestrict.1 h1).congr fun p => ?_
        have hp : (p : X × (Fin (Module.finrank 𝕜 (A x)) → 𝕜)).1 ∈ U := p.2.1
        change (⟨p.1.1, _⟩ : (E i).Total) = ⟨p.1.1, q i p.1.1
          (if h : p.1.1 ∈ U then (κ p.1.1 h).symm (β.symm p.1.2) else 0)⟩
        rw [dite_eq_left hp, ← (c i).frame_coord _ (hc i hp) (q i _ _), hκ _ hp,
          LinearEquiv.apply_symm_apply])
      fun y hy => ⟨(κ y hy).trans β, fun a => by simp [hκ' y hy], fun a => by simp [hy]⟩
  exact φ.exists_trivialization hcont.1 hxU

/-- **The vector bundle defined by probes.** -/
def ofProbes : TopVectorBundle.{u, v, w} 𝕜 X where
  Fiber := A
  topologicalSpace := probeTopology E q
  exists_trivialization := probe_trivialization E q hinj hloc

end Probes

/-! ### The tensor product with a vector space -/

section Tensor

variable [CompleteSpace 𝕜] (F : TopVectorBundle.{u, v, w} 𝕜 X) (V : Type v') [AddCommGroup V]
  [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- The map `id ⊗ ℓ : M ⊗ V → M` of a linear form `ℓ` on `V`. -/
def tensorForm {M V : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup V] [Module 𝕜 V]
    (ℓ : Module.Dual 𝕜 V) : M ⊗[𝕜] V →ₗ[𝕜] M :=
  (TensorProduct.rid 𝕜 M).toLinearMap ∘ₗ LinearMap.lTensor M ℓ

omit [CompleteSpace 𝕜] in
@[simp]
theorem tensorForm_tmul {M V : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup V] [Module 𝕜 V]
    (ℓ : Module.Dual 𝕜 V) (m : M) (v : V) : tensorForm ℓ (m ⊗ₜ[𝕜] v) = ℓ v • m := by
  simp [tensorForm]

omit [CompleteSpace 𝕜] in
/-- A tensor in terms of its images under the maps `id ⊗ ℓ`. -/
theorem sum_tensorForm {M V J : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup V] [Module 𝕜 V]
    [Fintype J] [DecidableEq J] (b : Module.Basis J 𝕜 V) (t : M ⊗[𝕜] V) :
    ∑ k, tensorForm (b.coord k) t ⊗ₜ[𝕜] b k = t := by
  induction t using TensorProduct.inductionOn with
  | tmul m v =>
    simp only [tensorForm_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
      Module.Basis.coord_apply, b.sum_repr]
  | add s t hs ht =>
    conv_rhs => rw [← hs, ← ht]
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]

omit [CompleteSpace 𝕜] in
theorem eq_zero_of_tensorForm {M V : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup V]
    [Module 𝕜 V] [FiniteDimensional 𝕜 V] (t : M ⊗[𝕜] V)
    (h : ∀ ℓ : Module.Dual 𝕜 V, tensorForm ℓ t = 0) : t = 0 := by
  classical
  rw [← sum_tensorForm (Module.finBasis 𝕜 V) t]
  simp [h]

/-- **The tensor product** `F ⊗ V` of a vector bundle `F` with a finite-dimensional vector space
`V`. Its fibres are the `F_x ⊗ V`, and the topology is the coarsest one for which the projection and
the maps `id ⊗ ℓ : F ⊗ V → F`, `ℓ` a linear form on `V`, are continuous. -/
def tensor : TopVectorBundle.{u, max v v', w} 𝕜 X :=
  ofProbes (fun _ : Module.Dual 𝕜 V => F) (A := fun x => F.Fiber x ⊗[𝕜] V)
    (fun ℓ _ => tensorForm ℓ) (fun _ => eq_zero_of_tensorForm) fun x => by
      obtain ⟨c, hx, -⟩ := F.exists_localFrame_fiber x
      refine ⟨c.base, c.isOpen_base, hx, fun _ => c, fun _ => subset_rfl, fun y hy =>
        ⟨TensorProduct.congr (c.equivAt hy) (.refl 𝕜 V), fun ℓ t => ?_⟩⟩
      induction t using TensorProduct.inductionOn with
      | tmul m v => simp
      | add s t hs ht => simp only [map_add, hs, ht]

/-- The map `id ⊗ ℓ : F ⊗ V → F`. -/
def tensorProbe (ℓ : Module.Dual 𝕜 V) (e : (F.tensor V).Total) : F.Total :=
  ⟨e.proj, tensorForm ℓ e.2⟩

theorem tensorProbe_mk (ℓ : Module.Dual 𝕜 V) (x : X) (t : F.Fiber x ⊗[𝕜] V) :
    F.tensorProbe V ℓ ⟨x, t⟩ = ⟨x, tensorForm ℓ t⟩ :=
  rfl

variable {F V}

theorem continuous_tensor_iff {Z : Type*} [TopologicalSpace Z] {T : Z → (F.tensor V).Total} :
    Continuous T ↔
      Continuous (fun z => (T z).proj) ∧ ∀ ℓ, Continuous fun z => F.tensorProbe V ℓ (T z) :=
  continuous_probeTopology_iff (fun _ : Module.Dual 𝕜 V => F) (A := fun x => F.Fiber x ⊗[𝕜] V)
    fun ℓ _ => tensorForm ℓ

theorem continuous_tensorProbe (ℓ : Module.Dual 𝕜 V) : Continuous (F.tensorProbe V ℓ) :=
  (continuous_tensor_iff.1 continuous_id).2 ℓ

end Tensor

/-! ### Direct sums -/

section DirectSum

variable [CompleteSpace 𝕜] {J : Type v'} (F : J → TopVectorBundle.{u, v, w} 𝕜 X)

/-- A family of vector bundles is locally finite if each point has a neighbourhood over which all
but finitely many of the bundles are zero. -/
def IsLocallyFinite : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, {j | ∃ y ∈ U, Nontrivial ((F j).Fiber y)}.Finite

variable {F}

omit [CompleteSpace 𝕜] in
theorem IsLocallyFinite.finiteDimensional (hF : IsLocallyFinite F) (x : X) :
    FiniteDimensional 𝕜 (Π₀ j, (F j).Fiber x) := by
  classical
  obtain ⟨U, hU, hfin⟩ := hF x
  let s := hfin.toFinset
  let g : (Π₀ j, (F j).Fiber x) →ₗ[𝕜] ∀ j : s, (F j).Fiber x :=
    LinearMap.pi fun j => DFinsupp.lapply (j : J)
  refine FiniteDimensional.of_injective g fun a b hab => ?_
  ext1 j
  by_cases hj : j ∈ s
  · exact congrFun hab ⟨j, hj⟩
  · have : ¬ Nontrivial ((F j).Fiber x) := fun h =>
      hj (hfin.mem_toFinset.2 ⟨x, mem_of_mem_nhds hU, h⟩)
    exact (not_nontrivial_iff_subsingleton.1 this).elim _ _

theorem IsLocallyFinite.exists_frames (hF : IsLocallyFinite F) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ c : ∀ j, LocalFrame 𝕜 (F j).Fiber ((F j).Fiber x),
      ∀ j, U ⊆ (c j).base := by
  classical
  obtain ⟨U₀, hU₀, hfin⟩ := hF x
  choose c hxc _ using fun j => (F j).exists_localFrame_fiber x
  let U : Set X := interior U₀ ∩ ⋂ j ∈ hfin.toFinset, (c j).base
  have hU : IsOpen U := isOpen_interior.inter
    (isOpen_biInter_finset fun j _ => (c j).isOpen_base)
  have hxU : x ∈ U := ⟨mem_interior_iff_mem_nhds.2 hU₀, mem_iInter₂.2 fun j _ => hxc j⟩
  have hsub : ∀ j, j ∉ hfin.toFinset → ∀ y ∈ U, Subsingleton ((F j).Fiber y) := fun j hj y hy =>
    not_nontrivial_iff_subsingleton.1 fun h =>
      hj (hfin.mem_toFinset.2 ⟨y, interior_subset hy.1, h⟩)
  have hc : ∀ j, ∃ c : LocalFrame 𝕜 (F j).Fiber ((F j).Fiber x), U ⊆ c.base := by
    intro j
    by_cases hj : j ∈ hfin.toFinset
    · exact ⟨c j, fun y hy => mem_iInter₂.1 hy.2 j hj⟩
    · exact ⟨
        { base := U
          isOpen_base := hU
          coord := fun _ => 0
          frame := fun _ => 0
          frame_coord := fun y hy v => (hsub j hj y hy).elim _ _
          coord_frame := fun y hy v => (hsub j hj x hxU).elim _ _
          continuousOn_coord := continuousOn_const
          continuousOn_frame := ((F j).continuous_sum (Z := X × (F j).Fiber x) (J := Empty) ∅
            (r := Prod.fst) continuous_fst (fun _ _ => 0) (fun j => j.elim) (fun _ _ => 0)
            fun j => j.elim).continuousOn }, subset_rfl⟩
  choose c' hc' using hc
  exact ⟨U, hU, hxU, c', hc'⟩

/-- **The direct sum** (Whitney sum) of a locally finite family of vector bundles. Its fibres are
the direct sums of the fibres, and the topology is the coarsest one for which the projections to `X`
and to the summands are continuous. -/
def directSum (hF : IsLocallyFinite F) : TopVectorBundle.{u, max v v', w} 𝕜 X :=
  haveI := hF.finiteDimensional
  ofProbes F (A := fun x => Π₀ j, (F j).Fiber x) (fun j _ => DFinsupp.lapply j)
    (fun _ _ h => DFinsupp.ext h) fun x => by
      obtain ⟨U, hU, hx, c, hc⟩ := hF.exists_frames x
      exact ⟨U, hU, hx, c, hc, fun y hy =>
        ⟨DFinsupp.mapRange.linearEquiv fun j => (c j).equivAt (hc j hy), fun j a => by simp⟩⟩

variable (hF : IsLocallyFinite F)

/-- The projection of a direct sum to a summand. -/
def directSumProj (j : J) (e : (directSum hF).Total) : (F j).Total :=
  ⟨e.proj, (show Π₀ j, (F j).Fiber e.proj from e.2) j⟩

theorem directSumProj_mk (j : J) (x : X) (a : Π₀ j, (F j).Fiber x) :
    directSumProj hF j ⟨x, a⟩ = ⟨x, a j⟩ :=
  rfl

variable {hF}

theorem continuous_directSum_iff {Z : Type*} [TopologicalSpace Z] {T : Z → (directSum hF).Total} :
    Continuous T ↔
      Continuous (fun z => (T z).proj) ∧ ∀ j, Continuous fun z => directSumProj hF j (T z) :=
  continuous_probeTopology_iff F (A := fun x => Π₀ j, (F j).Fiber x) fun j _ => DFinsupp.lapply j

theorem continuous_directSumProj (j : J) : Continuous (directSumProj hF j) :=
  (continuous_directSum_iff.1 continuous_id).2 j

theorem directSum_ext {e e' : (directSum hF).Total} (hp : e.proj = e'.proj)
    (h : ∀ j, directSumProj hF j e = directSumProj hF j e') : e = e' := by
  obtain ⟨x, a⟩ := e
  obtain ⟨x', a'⟩ := e'
  obtain rfl : x = x' := hp
  exact congrArg (TotalSpace.mk x)
    (DFinsupp.ext fun j => TotalSpace.mk_injective (F := Unit) (E := (F j).Fiber) x (h j))

end DirectSum

end TopVectorBundle

end TopComb
