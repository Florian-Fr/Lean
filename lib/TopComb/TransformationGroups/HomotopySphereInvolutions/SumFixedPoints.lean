module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumLEquivalence

/-!
# Fixed sets of connected sums

Bredon, *Introduction to Compact Transformation Groups*, p. 338: the fixed set of a connected sum
is the connected sum of the fixed sets.

* `TopComb.fixedInclusion`: `ℝᵏ` as the fixed set of the linear involution of `ℝⁿ`;
* `TopComb.SmoothInvolution.IsSumAlong.exists_fixed`: the fixed set of a connected sum.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution (inversion)

variable {n k : ℕ}

/-- The inclusion of `ℝᵏ` in `ℝⁿ` as the space of the first `k` coordinates. -/
def fixedInclusion (n k : ℕ) (w : Euc k) : Euc n :=
  WithLp.toLp 2 fun i : Fin n => if h : (i : ℕ) < k then w ⟨i, h⟩ else 0

theorem fixedInclusion_apply (w : Euc k) (i : Fin n) :
    fixedInclusion n k w i = if h : (i : ℕ) < k then w ⟨i, h⟩ else 0 := rfl

/-- The space `ℝᵏ` is the fixed set of the linear involution of `ℝⁿ`. -/
def fixedHomeomorph (hk : k ≤ n) : Euc k ≃ₜ {v : Euc n | linInvolution n k v = v} where
  toFun w := ⟨fixedInclusion n k w, by
    ext i
    rw [linInvolution_apply, fixedInclusion_apply]
    split_ifs <;> simp⟩
  invFun v := WithLp.toLp 2 fun i : Fin k => (v : Euc n) (i.castLE hk)
  left_inv w := by
    ext i
    exact dite_eq_left i.2
  right_inv v := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have h1 : linInvolution n k (v : Euc n) i = (v : Euc n) i := congrArg (· i) v.2
    rw [linInvolution_apply] at h1
    change (if h : (i : ℕ) < k then (v : Euc n) i else 0) = _
    split_ifs at h1 ⊢
    · rfl
    · linarith
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    split_ifs <;> fun_prop
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fun_prop)

/-- The inversion of `ℝⁿ` restricts to the inversion of `ℝᵏ`, for `k > 0`. -/
theorem inversion_fixedInclusion (hk0 : k ≠ 0) (hk : k ≤ n) (w : Euc k) :
    inversion n (fixedInclusion n k w) = fixedInclusion n k (inversion k w) := by
  have hn : ‖fixedInclusion n k w‖ = ‖w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Fin.sum_univ_add]
    simp [fixedInclusion_apply]
  ext i
  rw [fixedInclusion_apply, inversion_eq, inversion_eq, hn, PiLp.smul_apply, reflectFirst_apply,
    fixedInclusion_apply]
  split_ifs with h1 h2 h2
  · exact congrArg _ ((reflectFirst_apply w ⟨i, h2⟩).trans (ite_eq_left h1)).symm
  · omega
  · exact congrArg _ ((reflectFirst_apply w ⟨i, h2⟩).trans (ite_eq_right h1)).symm
  · simp

namespace SmoothInvolution

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P]
  {A : SmoothInvolution n k M} {B : SmoothInvolution n k N} {C : SmoothInvolution n k P}
  {φ : Euc n → M} {ψ : Euc n → N} {j₁ : M → P} {j₂ : N → P}

theorem IsPositiveChart.apply_mem_compl (h : A.IsPositiveChart φ) :
    ∀ x ∈ ({φ 0}ᶜ : Set M), A x ∈ ({φ 0}ᶜ : Set M) := fun x hx h0 => hx <| by
  rw [mem_singleton_iff] at h0 ⊢
  rw [← A.involutive x, h0, h.apply_zero]

/-- An invariant chart restricts to a chart of the fixed set. -/
theorem IsPositiveChart.exists_fixed (hk : k ≤ n) (h : A.IsPositiveChart φ) :
    ∃ e : Euc k → {x | A x = x}, IsOpenEmbedding e ∧ (∀ w, (e w : M) = φ (fixedInclusion n k w)) ∧
      (e 0 : M) = φ 0 ∧ ∀ v x, φ v = (x : {x | A x = x}) → ∃ w, fixedInclusion n k w = v := by
  have hfix : {v | linInvolution n k v = v} = φ ⁻¹' {x | A x = x} := by
    ext v
    exact (h.injective.eq_iff.symm.trans (by rw [h.apply_eq]; rfl))
  refine ⟨_, (h.isOpenEmbedding.restrictPreimage {x | A x = x}).comp
    ((fixedHomeomorph hk).trans (.setCongr hfix)).isOpenEmbedding, fun w => rfl, ?_, ?_⟩
  · refine congrArg φ (PiLp.ext fun i => ?_)
    exact (fixedInclusion_apply 0 i).trans (by split_ifs <;> rfl)
  · intro v x hx
    have hv : linInvolution n k v = v :=
      hfix.ge (show A (φ v) = φ v by rw [hx]; exact x.2)
    exact ⟨_, congrArg Subtype.val ((fixedHomeomorph hk).apply_symm_apply ⟨v, hv⟩)⟩

/-- An equivariant embedding restricts to an open embedding of the fixed sets. -/
theorem IsEmbeddingOn.exists_fixed {U : Set M} {j : M → P} (h : A.IsEmbeddingOn C U j)
    (hU : IsOpen U) (hA : ∀ x ∈ U, A x ∈ U) :
    ∃ l : {x | A x = x} → {z | C z = z}, (∀ x : {x | A x = x}, (x : M) ∈ U → (l x : P) = j x) ∧
      IsOpenEmbedding ((Subtype.val ⁻¹' U).domRestrict l) := by
  classical
  obtain ⟨c, hc⟩ := C.exists_apply_eq
  let l : {x | A x = x} → {z | C z = z} := fun x => if hx : (x : M) ∈ U then
    ⟨j x, (h.apply_eq x hx).symm.trans (congrArg j x.2)⟩ else ⟨c, hc⟩
  have hl : ∀ x : {x | A x = x}, (x : M) ∈ U → (l x : P) = j x := fun x hx =>
    congrArg Subtype.val (dite_eq_left hx)
  refine ⟨l, hl, ?_⟩
  have h1 := (isOpenEmbedding_restrict hU h.isLocalDiffeomorphAt h.injOn).restrictPreimage
    {z | C z = z}
  let e : (Subtype.val ⁻¹' U : Set {x | A x = x}) ≃ₜ
      ((fun x : U => j x) ⁻¹' {z | C z = z} : Set U) :=
    { toFun := fun x => ⟨⟨x, x.2⟩, (h.apply_eq x x.2).symm.trans (congrArg j x.1.2)⟩
      invFun := fun x => ⟨⟨x.1, h.injOn (hA _ x.1.2) x.1.2 ((h.apply_eq _ x.1.2).trans x.2)⟩, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  convert h1.comp e.isOpenEmbedding using 1
  exact funext fun x => Subtype.ext (hl x x.2)

/-- **The fixed set of a connected sum is the connected sum of the fixed sets** (Bredon,
*Introduction to Compact Transformation Groups*, p. 338), for `0 < k ≤ n`. The invariant charts
`φ`, `ψ` restrict to charts `e₁`, `e₂` of the fixed sets `F_A`, `F_B` on `ℝᵏ`, the embeddings `j₁`,
`j₂` restrict to open embeddings `l₁`, `l₂` of the punctured fixed sets in the fixed set `F_C`, and
`F_C` is the union of the images, glued along the punctured charts by the inversion of `ℝᵏ`. -/
theorem IsSumAlong.exists_fixed [T1Space M] [T1Space N] (hk0 : k ≠ 0) (hk : k ≤ n)
    (h : A.IsSumAlong B C φ ψ j₁ j₂) :
    ∃ (e₁ : Euc k → {x | A x = x}) (e₂ : Euc k → {y | B y = y})
      (l₁ : {x | A x = x} → {z | C z = z}) (l₂ : {y | B y = y} → {z | C z = z}),
      (∀ w, (e₁ w : M) = φ (fixedInclusion n k w)) ∧ (∀ w, (e₂ w : N) = ψ (fixedInclusion n k w)) ∧
      (∀ x, x ≠ e₁ 0 → (l₁ x : P) = j₁ x) ∧ (∀ y, y ≠ e₂ 0 → (l₂ y : P) = j₂ y) ∧
      IsOpenEmbedding e₁ ∧ IsOpenEmbedding e₂ ∧
      IsOpenEmbedding (({e₁ 0}ᶜ : Set _).domRestrict l₁) ∧
      IsOpenEmbedding (({e₂ 0}ᶜ : Set _).domRestrict l₂) ∧
      (∀ w, w ≠ 0 → l₁ (e₁ w) = l₂ (e₂ (inversion k w))) ∧
      (∀ x y, x ≠ e₁ 0 → y ≠ e₂ 0 → l₁ x = l₂ y →
        ∃ w, w ≠ 0 ∧ e₁ w = x ∧ e₂ (inversion k w) = y) ∧
      l₁ '' {e₁ 0}ᶜ ∪ l₂ '' {e₂ 0}ᶜ = univ := by
  have hinv := h.chart₁.apply_mem_compl
  have hinv' := h.chart₂.apply_mem_compl
  obtain ⟨e₁, he₁, hφ, h₁, hs₁⟩ := h.chart₁.exists_fixed hk
  obtain ⟨e₂, he₂, hψ, h₂, -⟩ := h.chart₂.exists_fixed hk
  obtain ⟨l₁, hl₁, ho₁⟩ := h.emb₁.exists_fixed isOpen_compl_singleton hinv
  obtain ⟨l₂, hl₂, ho₂⟩ := h.emb₂.exists_fixed isOpen_compl_singleton hinv'
  have hne₁ : ∀ x : {x | A x = x}, x ≠ e₁ 0 ↔ (x : M) ∈ ({φ 0}ᶜ : Set M) := fun x =>
    not_congr (Subtype.ext_iff.trans (by rw [h₁]; rfl))
  have hne₂ : ∀ y : {y | B y = y}, y ≠ e₂ 0 ↔ (y : N) ∈ ({ψ 0}ᶜ : Set N) := fun y =>
    not_congr (Subtype.ext_iff.trans (by rw [h₂]; rfl))
  have hU₁ : (Subtype.val ⁻¹' {φ 0}ᶜ : Set {x | A x = x}) = {e₁ 0}ᶜ := ext fun x => (hne₁ x).symm
  have hU₂ : (Subtype.val ⁻¹' {ψ 0}ᶜ : Set {y | B y = y}) = {e₂ 0}ᶜ := ext fun y => (hne₂ y).symm
  have hw₂ : ∀ w, (e₂ (inversion k w) : N) = ψ (inversion n (fixedInclusion n k w)) := fun w => by
    rw [hψ, inversion_fixedInclusion hk0 hk]
  refine ⟨e₁, e₂, l₁, l₂, hφ, hψ, fun x hx => hl₁ x ((hne₁ x).1 hx),
    fun y hy => hl₂ y ((hne₂ y).1 hy), he₁, he₂, hU₁ ▸ ho₁, hU₂ ▸ ho₂, fun w hw => ?_,
    fun x y hx hy hxy => ?_, eq_univ_of_forall fun z => ?_⟩
  · have hv : fixedInclusion n k w ≠ 0 := fun h0 => hw (he₁.injective (Subtype.ext (by
      rw [hφ, h0, h₁])))
    refine Subtype.ext ?_
    rw [hl₁ _ ((hne₁ _).1 fun h0 => hw (he₁.injective h0)),
      hl₂ _ ((hne₂ _).1 fun h0 => inversion_ne_zero hw (he₂.injective h0)), hφ, hw₂, h.glue _ hv]
  · obtain ⟨v, hv, h3, h4⟩ := h.eq_imp x y ((hne₁ x).1 hx) ((hne₂ y).1 hy) (by
      rw [← hl₁ x ((hne₁ x).1 hx), ← hl₂ y ((hne₂ y).1 hy), hxy])
    obtain ⟨w, rfl⟩ := hs₁ v x h3
    have hx' : e₁ w = x := Subtype.ext ((hφ w).trans h3)
    exact ⟨w, fun h0 => hx (by rw [← hx', h0]), hx', Subtype.ext ((hw₂ w).trans h4)⟩
  · rcases (h.cover.symm ▸ mem_univ (z : P) : (z : P) ∈ j₁ '' {φ 0}ᶜ ∪ j₂ '' {ψ 0}ᶜ) with
      ⟨x, hx, hxz⟩ | ⟨y, hy, hyz⟩
    · have hf : A x = x := h.emb₁.injOn (hinv x hx) hx
        ((h.emb₁.apply_eq x hx).trans (by rw [hxz]; exact z.2))
      exact .inl ⟨⟨x, hf⟩, (hne₁ ⟨x, hf⟩).2 hx, Subtype.ext ((hl₁ ⟨x, hf⟩ hx).trans hxz)⟩
    · have hf : B y = y := h.emb₂.injOn (hinv' y hy) hy
        ((h.emb₂.apply_eq y hy).trans (by rw [hyz]; exact z.2))
      exact .inr ⟨⟨y, hf⟩, (hne₂ ⟨y, hf⟩).2 hy, Subtype.ext ((hl₂ ⟨y, hf⟩ hy).trans hyz)⟩

end SmoothInvolution

end TopComb
