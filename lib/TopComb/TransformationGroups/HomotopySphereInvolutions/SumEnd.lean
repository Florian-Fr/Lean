module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TopComb.TransformationGroups.HomotopySphereInvolutions.EndMaps
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumMaps
public import TopComb.TransformationGroups.SphereInvolutions.TubeInsertion

/-!
# Product ends given by connected sums

Let `C` be the connected sum of `A` and `B`. A product end `P × (a, b) → W` of `C` is given by maps
of the products of the two punctured manifolds with `(a, b)` that agree on the common part.

* `TopComb.SmoothInvolution.IsEndOn`: product ends on an open part of the manifold;
* `TopComb.SmoothInvolution.isEndOn_shift`: the restriction of an embedding of a part of `M × ℝ`;
* `TopComb.SmoothInvolution.IsSumAlong.exists_isEnd`: the product end of the sum.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

open SphereInvolution (inversion)

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  {J : W → W} {o : FixedOrientation I (id : W → W) (n + 1)} {o' : FixedOrientation I J (k + 1)}
  {A : SmoothInvolution n k M} {B : SmoothInvolution n k N} {C : SmoothInvolution n k P}
  {U : Set ℝ}

/-- **Product ends on a part `V` of the manifold**: the conditions of
`TopComb.SmoothInvolution.IsEnd` at the points of `V × U`. -/
structure IsEndOn (A : SmoothInvolution n k M) (o : FixedOrientation I (id : W → W) (n + 1))
    (o' : FixedOrientation I J (k + 1)) (e : M × ℝ → W) (V : Set M) (U : Set ℝ) : Prop where
  diffeo : ∀ x ∈ V, ∀ t ∈ U, IsLocalDiffeomorphAt (modelQ n) I ∞ e (x, t)
  injOn : ∀ x ∈ V, ∀ y ∈ V, ∀ t ∈ U, ∀ s ∈ U, e (x, t) = e (y, s) → x = y ∧ t = s
  apply_eq : ∀ x ∈ V, ∀ t ∈ U, e (A x, t) = J (e (x, t))
  positive : ∀ x ∈ V, ∀ t ∈ U, ∀ b, A.orientation.Positive x b →
    o.Positive (e (x, t)) fun j => mfderiv (modelQ n) I e (x, t) (consFrame (0, 1) b j)
  fixedPositive : ∀ x ∈ V, ∀ t ∈ U, ∀ b, A.fixedOrientation.Positive x b →
    o'.Positive (e (x, t)) fun j => mfderiv (modelQ n) I e (x, t) (consFrame (0, 1) b j)

/-- **Ends given by an embedding of a part `U₁` of `M × ℝ`** that carries an involution `K` to `J`
and preserves the orientations. -/
theorem isEndOn_shift {j : M × ℝ → W} {U₁ : Set (M × ℝ)} {K : M × ℝ → M × ℝ}
    {κ : FixedOrientation (modelQ n) K (k + 1)} {V : Set M} {τ : ℝ}
    (hd : ∀ p ∈ U₁, IsLocalDiffeomorphAt (modelQ n) I ∞ j p) (hi : InjOn j U₁)
    (hJ : ∀ p ∈ U₁, j (K p) = J (j p))
    (ho : ∀ p ∈ U₁, ∀ b, (A.orientation.prodLine mdifferentiable_id).Positive p b →
      o.Positive (j p) fun i => mfderiv (modelQ n) I j p (b i))
    (ho' : ∀ p ∈ U₁, ∀ b, κ.Positive p b →
      o'.Positive (j p) fun i => mfderiv (modelQ n) I j p (b i))
    (hU : ∀ x ∈ V, ∀ t ∈ U, (x, t + τ) ∈ U₁) (hK : ∀ x, ∀ t ∈ U, K (x, t + τ) = (A x, t + τ))
    (hκ : ∀ x, ∀ t ∈ U, ∀ b, A.fixedOrientation.Positive x b →
      κ.Positive (x, t + τ) (consFrame (0, 1) b)) :
    A.IsEndOn o o' (fun p => j (p.1, p.2 + τ)) V U := by
  let g : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    ⟨Equiv.addRight τ, (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.sub contDiff_const).contMDiff⟩
  have hs : IsLocalDiffeomorph (modelQ n) (modelQ n) ∞ (Prod.map id (· + τ) : M × ℝ → M × ℝ) :=
    ((Diffeomorph.refl (𝓡 n) M ∞).prodCongr g).isLocalDiffeomorph
  have hf : ∀ x t, (x, t + τ) ∈ U₁ → ∀ {m : ℕ} (b : Fin m → Euc n),
      (fun i => (mfderiv (modelQ n) I (fun p : M × ℝ => j (p.1, p.2 + τ)) (x, t)
        (consFrame (0, 1) b i) : E)) =
      fun i => (mfderiv (modelQ n) I j (x, t + τ) (consFrame (0, 1) b i) : E) := by
    intro x t ht m b
    funext i
    have h1 := mfderiv_comp_apply (x, t) (g := j) (f := Prod.map id (· + τ))
      ((hd (x, t + τ) ht).mdifferentiableAt (by simp))
      ((hs (x, t)).mdifferentiableAt (by simp)) (consFrame (0, 1) b i)
    have h2 := mfderiv_prodMap_line (M := M) (M' := M) (x := x) (f := id) (t := t)
      mdifferentiableAt_id ((hasDerivAt_id t).add_const τ) (consFrame (0, 1) b i)
    rw [mfderiv_id, mul_one] at h2
    exact h1.trans (congrArg (fun v => (mfderiv (modelQ n) I j (x, t + τ) v : E)) h2)
  refine ⟨fun x hx t ht => (hs (x, t)).comp (hg := hd _ (hU x hx t ht)),
    fun x hx y hy t ht s hs h => ?_, fun x hx t ht => ?_, fun x hx t ht b hb => ?_,
    fun x hx t ht b hb => ?_⟩
  · have h1 := Prod.mk.inj (hi (hU x hx t ht) (hU y hy s hs) h)
    exact ⟨h1.1, add_right_cancel h1.2⟩
  · exact (congrArg j (hK x t ht)).symm.trans (hJ _ (hU x hx t ht))
  · exact (congrArg (o.Positive (j (x, t + τ))) (hf x t (hU x hx t ht) b)).mpr
      (ho _ (hU x hx t ht) _ (FixedOrientation.prodLine_positive_consFrame.2 hb))
  · exact (congrArg (o'.Positive (j (x, t + τ))) (hf x t (hU x hx t ht) b)).mpr
      (ho' _ (hU x hx t ht) _ (hκ x t ht b hb))

/-- Composition with the embedding of a part of the manifold of a sum. -/
theorem IsEndOn.of_comp {V : Set M} {l : M → P} {e : M × ℝ → W} {F : P × ℝ → W}
    (hl : A.IsEmbeddingOn C V l) (h : A.IsEndOn o o' e V U) (hV : IsOpen V)
    (hU : IsOpen U)
    (hA : ∀ x ∈ V, A x ∈ V) (hF : ∀ x ∈ V, ∀ t ∈ U, F (l x, t) = e (x, t)) :
    C.IsEndOn o o' F (l '' V) U := by
  have hd : ∀ x ∈ V, ∀ t ∈ U, IsLocalDiffeomorphAt (modelQ n) I ∞ F (l x, t) ∧
      ∀ {m : ℕ} (b : Fin m → Euc n) i,
      (mfderiv (modelQ n) I F (l x, t) (consFrame (0, 1)
        (fun i => (mfderiv (𝓡 n) (𝓡 n) l x (b i) : Euc n)) i) : E) =
        mfderiv (modelQ n) I e (x, t) (consFrame (0, 1) b i) := fun x hx t ht => by
    have h1 : F ∘ Prod.map l id =ᶠ[𝓝 (x, t)] e := by
      filter_upwards [continuous_fst.continuousAt.eventually (hV.mem_nhds hx),
        continuous_snd.continuousAt.eventually (hU.mem_nhds ht)] with p hp hp'
      exact hF p.1 hp p.2 hp'
    have h2 : IsLocalDiffeomorphAt (modelQ n) (modelQ n) ∞ (Prod.map l id) (x, t) :=
      (hl.isLocalDiffeomorphAt x hx).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
    have h3 := (isLocalDiffeomorphAt_congr (h.diffeo x hx t ht) h1).of_comp_right h2
    refine ⟨h3, fun b i => ?_⟩
    have h4 := mfderiv_comp_apply (x, t) (h3.mdifferentiableAt (by simp))
      (h2.mdifferentiableAt (by simp)) (consFrame (0, 1) b i)
    rw [h1.mfderiv_eq] at h4
    refine Eq.trans ?_ h4.symm
    refine congrArg (fun v => (mfderiv (modelQ n) I F (l x, t) v : E)) (Eq.symm ?_)
    refine (mfderiv_prodMap_line ((hl.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))
      (hasDerivAt_id t) _).trans ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Prod.ext (map_zero _) (one_mul 1)
    · exact Prod.ext rfl (zero_mul 1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ t ht
    exact (hd x hx t ht).1
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht s hs hh
    rw [hF x hx t ht, hF y hy s hs] at hh
    obtain ⟨rfl, h1⟩ := h.injOn x hx y hy t ht s hs hh
    exact ⟨rfl, h1⟩
  · rintro _ ⟨x, hx, rfl⟩ t ht
    rw [← hl.apply_eq x hx, hF _ (hA x hx) t ht, hF x hx t ht, h.apply_eq x hx t ht]
  · rintro _ ⟨x, hx, rfl⟩ t ht c hc
    obtain ⟨b, hb, rfl⟩ := FixedOrientation.exists_positive_of_map (hl.isLocalDiffeomorphAt x hx)
      rfl (hl.positive x hx) hc
    exact (h.positive x hx t ht b hb).congr_point (hF x hx t ht).symm fun i => (hd x hx t ht).2 b i
  · rintro _ ⟨x, hx, rfl⟩ t ht c hc
    have hx' : A x = x := hl.injOn (hA x hx) hx
      ((hl.apply_eq x hx).trans (C.fixedOrientation.apply_eq_of_positive hc))
    obtain ⟨b, hb, rfl⟩ := FixedOrientation.exists_positive_of_map (hl.isLocalDiffeomorphAt x hx)
      hx' (hl.fixedPositive x hx) hc
    exact (h.fixedPositive x hx t ht b hb).congr_point (hF x hx t ht).symm
      fun i => (hd x hx t ht).2 b i

/-- **The product end of a connected sum.** Let `C` be the sum of `A` and `B` along `φ` and `ψ`, and
let product ends of `A` and `B` on the punctured manifolds be given that agree in the points that
are identified in the sum. They define a product end of `C`. -/
theorem IsSumAlong.exists_isEnd [T1Space M] [T1Space N] {φ : Euc n → M} {ψ : Euc n → N}
    {l₁ : M → P} {l₂ : N → P} (h : A.IsSumAlong B C φ ψ l₁ l₂) {e₁ : M × ℝ → W} {e₂ : N × ℝ → W}
    (hU : IsOpen U) (h₁ : A.IsEndOn o o' e₁ {φ 0}ᶜ U) (h₂ : B.IsEndOn o o' e₂ {ψ 0}ᶜ U)
    (hg : ∀ v, v ≠ 0 → ∀ t ∈ U, e₁ (φ v, t) = e₂ (ψ (inversion n v), t))
    (hi : ∀ x y, x ≠ φ 0 → y ≠ ψ 0 → ∀ t ∈ U, ∀ s ∈ U, e₁ (x, t) = e₂ (y, s) →
      t = s ∧ ∃ v, v ≠ 0 ∧ φ v = x ∧ ψ (inversion n v) = y) :
    ∃ F : P × ℝ → W, (∀ x, x ≠ φ 0 → ∀ t ∈ U, F (l₁ x, t) = e₁ (x, t)) ∧
      (∀ y, y ≠ ψ 0 → ∀ t ∈ U, F (l₂ y, t) = e₂ (y, t)) ∧ C.IsEnd o o' F U := by
  classical
  have hcov : ∀ c, (∃ x, x ≠ φ 0 ∧ l₁ x = c) ∨ ∃ y, y ≠ ψ 0 ∧ l₂ y = c := fun c => by
    have h1 : c ∈ l₁ '' {φ 0}ᶜ ∪ l₂ '' {ψ 0}ᶜ := h.cover ▸ mem_univ c
    exact h1
  let F : P × ℝ → W := fun q => if hq : ∃ x, x ≠ φ 0 ∧ l₁ x = q.1 then e₁ (hq.choose, q.2) else
    e₂ (((hcov q.1).resolve_left hq).choose, q.2)
  have hF₁ : ∀ x, x ≠ φ 0 → ∀ t ∈ U, F (l₁ x, t) = e₁ (x, t) := fun x hx t _ => by
    have h1 : ∃ x', x' ≠ φ 0 ∧ l₁ x' = l₁ x := ⟨x, hx, rfl⟩
    refine (dite_eq_left h1).trans ?_
    exact congrArg (fun x => e₁ (x, t)) (h.emb₁.injOn h1.choose_spec.1 hx h1.choose_spec.2)
  have hF₂ : ∀ y, y ≠ ψ 0 → ∀ t ∈ U, F (l₂ y, t) = e₂ (y, t) := fun y hy t ht => by
    by_cases h1 : ∃ x, x ≠ φ 0 ∧ l₁ x = l₂ y
    · obtain ⟨x, hx, hxy⟩ := h1
      obtain ⟨v, hv, rfl, rfl⟩ := h.eq_imp x y hx hy hxy
      rw [← hxy, hF₁ _ hx t ht, hg v hv t ht]
    · refine (dite_eq_right h1).trans ?_
      have h2 := ((hcov (l₂ y)).resolve_left h1).choose_spec
      exact congrArg (fun y => e₂ (y, t)) (h.emb₂.injOn h2.1 hy h2.2)
  have hc₁ := h₁.of_comp h.emb₁ isOpen_compl_singleton hU (fun x hx => fun h0 => hx (by
    rw [mem_singleton_iff] at h0 ⊢
    rw [← A.involutive x, h0, h.chart₁.apply_zero])) hF₁
  have hc₂ := h₂.of_comp h.emb₂ isOpen_compl_singleton hU (fun x hx => fun h0 => hx (by
    rw [mem_singleton_iff] at h0 ⊢
    rw [← B.involutive x, h0, h.chart₂.apply_zero])) hF₂
  refine ⟨F, hF₁, hF₂, fun p hp => (hcov p.1).elim (hc₁.diffeo p.1 · p.2 hp)
    (hc₂.diffeo p.1 · p.2 hp), ?_, fun x t ht => (hcov x).elim (hc₁.apply_eq x · t ht)
    (hc₂.apply_eq x · t ht), fun x t ht => (hcov x).elim (hc₁.positive x · t ht)
    (hc₂.positive x · t ht), fun x t ht => (hcov x).elim (hc₁.fixedPositive x · t ht)
    (hc₂.fixedPositive x · t ht)⟩
  have key : ∀ x y, x ≠ φ 0 → y ≠ ψ 0 → ∀ t ∈ U, ∀ s ∈ U, F (l₁ x, t) = F (l₂ y, s) →
      (l₁ x, t) = (l₂ y, s) := fun x y hx hy t ht s hs hh => by
    rw [hF₁ x hx t ht, hF₂ y hy s hs] at hh
    obtain ⟨rfl, v, hv, rfl, rfl⟩ := hi x y hx hy t ht s hs hh
    exact Prod.ext (h.glue v hv) rfl
  rintro ⟨c, t⟩ ht ⟨c', s⟩ hs hh
  obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := hcov c <;> obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := hcov c'
  · have h3 := hc₁.injOn _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht s hs hh
    exact Prod.ext h3.1 h3.2
  · exact key x y hx hy t ht s hs hh
  · exact (key y x hy hx s hs t ht hh.symm).symm
  · have h3 := hc₂.injOn _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht s hs hh
    exact Prod.ext h3.1 h3.2

end TopComb.SmoothInvolution
