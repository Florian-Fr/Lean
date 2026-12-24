module

public import TopComb.GCW.ObstructionLie.Naturality

/-!
# Obstructions in terms of maps and homotopies on the base

T. tom Dieck, *Transformation Groups*, II(3.11), (3.16) and (3.17), and the primary obstruction,
for a topological group and an obstruction theory over the component group.

* The obstruction cocycle depends only on the `G`-homotopy class of a map on `Xₙ`.
* The primary obstruction is natural in the relative complex and in the target.
* Every class in degree `n` is `γ(a, k, b)` for a prescribed `G`-homotopy `k` on `A` which starts
  at the restriction of `a`.
* On a complex of dimension at most `n` the elements `γ(a, b)` classify all `G`-maps which agree
  with `a` on `A`, up to `G`-homotopy relative to `A`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval

namespace TopComb.ObstructionTheory

open RelGCWComplex RelGCWComplex.SkeletonGMap

variable {G : Type} [Group G] [TopologicalSpace G] {N : Subgroup G} [N.Normal]
  [PathConnectedSpace N] {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y] [MulAction G Y]

/-- **II(3.11).** `G`-homotopic maps on `Xₙ` have the same obstruction cocycle. -/
theorem cochain_eq_of_homotopy {n : ℕ} (T : ObstructionTheory N Y n)
    {a b : SkeletonGMap K (Y := Y) n} (F : a.toFun.Homotopy b.toFun) (hF : a.IsEquivariant b F) :
    T.cochain a = T.cochain b := by
  have h := T.d_difference (restrictHomotopy F hF)
  rw [T.difference_eq_zero (restrictHomotopy F hF) F hF fun _ _ ↦ rfl, Limits.comp_zero] at h
  exact sub_eq_zero.1 h.symm

section Primary

variable [ContinuousSMul G Y] [Nonempty Y] {n : ℕ} (T : ObstructionTheory N Y n)
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  (hY : ∀ k < n, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))

/-- **Naturality of the primary obstruction** in the relative complex: for a cellular `G`-map
`f : (X', A') → (X, A)` with free action outside the bases, `f^* γ[φ] = γ[φ ∘ f|A']`. -/
theorem primaryObstruction_precomp {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (hfree' : ∀ x ∈ C', x ∉ D' → MulAction.stabilizer G x = ⊥) (f : CellularGMap K' K)
    (φ : C(D, Y)) (hφ : ∀ (γ : G) (x : D), φ ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • φ x)
    (ψ : C(D', Y)) (hψ : ∀ (γ : G) (x : D'), ψ ⟨γ • x.1, K'.smul_mem_base γ x.2⟩ = γ • ψ x)
    (hb : ∀ (x : D') (hx : x.1 ∈ C'), (f.toFun ⟨x.1, hx⟩ : X) ∈ D)
    (h : ∀ (x : D') (hx : x.1 ∈ C'), ψ x = φ ⟨f.toFun ⟨x.1, hx⟩, hb x hx⟩) :
    f.componentCohomologyMap ℤ N T.coeff (n + 1) (T.primaryObstruction K hfree hY φ hφ) =
      T.primaryObstruction K' hfree' hY ψ hψ := by
  obtain ⟨a, rfl⟩ := K.exists_skeletal_extension hfree hY φ hφ
  rw [T.primaryObstruction_eq hfree hY _ hφ a rfl, T.obstructionClass_precomp]
  refine (T.primaryObstruction_eq hfree' hY ψ hψ (a.precomp f) (ContinuousMap.ext fun x ↦ ?_)).symm
  have hx := K'.skeletonLT_subset (n + 1) (K'.base_subset_skeletonLT _ x.2)
  exact (h x hx).symm

/-- **Naturality of the primary obstruction** in the target: `f_* γ[φ] = γ[f ∘ φ]`. -/
theorem Morphism.primaryObstruction_postcomp {Y' : Type} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] [Nonempty Y'] {T : ObstructionTheory N Y n}
    {T' : ObstructionTheory N Y' n} {f : C(Y, Y')} {hf : ∀ (g : G) y, f (g • y) = g • f y}
    (μ : T.Morphism T' f hf)
    (hY' : ∀ k < n, ∀ y : Y', Subsingleton (HomotopyGroup (Fin k) Y' y))
    (φ : C(D, Y)) (hφ : ∀ (γ : G) (x : D), φ ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • φ x) :
    K.componentCoefficientMap ℤ μ.map (n + 1) (T.primaryObstruction K hfree hY φ hφ) =
      T'.primaryObstruction K hfree hY' (f.comp φ)
        (fun γ x ↦ (congrArg f (hφ γ x)).trans (hf γ _)) := by
  obtain ⟨a, rfl⟩ := K.exists_skeletal_extension hfree hY φ hφ
  rw [T.primaryObstruction_eq hfree hY _ hφ a rfl, μ.obstructionClass_postcomp]
  exact (T'.primaryObstruction_eq hfree hY' _ _ (postcomp K a f hf) rfl).symm

end Primary

section Free

variable [ContinuousSMul G Y] [Nonempty Y] {m : ℕ} (T : ObstructionTheory N Y (m + 1))
  {a : SkeletonGMap K (Y := Y) (m + 1)}
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  (hY : ∀ k < m + 1, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))

include hfree hY

/-- **II(3.16)(iv).** Let `a` be an extendable map on `Xₙ` and `H` a `G`-homotopy on `A` from the
restriction of `a` to `φ`. Every class in degree `n` is `γ(a, H, b)` for a `G`-map `b` on `Xₙ` with
restriction `φ`. -/
theorem exists_gamma_eq_of_base (ha : a.Extendable) (φ : C(D, Y))
    (hφ : ∀ (γ : G) (x : D), φ ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • φ x)
    (H : a.baseMap.Homotopy φ) (hG : ∀ (γ : G) (t : I) (x : D),
      H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x))
    (v : K.componentCohomology ℤ N T.coeff (m + 1)) :
    ∃ b : SkeletonGMap K (Y := Y) (m + 1), b.baseMap = φ ∧
      ∃ (k : a.BelowHomotopy b) (hb : b.Extendable),
        (∀ t x, k.atBase t x = H (t, x)) ∧ T.gamma k ha hb = v := by
  obtain ⟨b, rfl⟩ := K.exists_skeletal_extension hfree hY φ hφ
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy hfree hY a b H hG
  obtain ⟨b', e, k', hb', h, hv⟩ := T.exists_gamma_eq (K.isotropy_eq_bot_of_free hfree _)
    (K.isotropy_eq_bot_of_free hfree _) k ha v
  exact ⟨b', ContinuousMap.ext fun x ↦ e _ (K.base_subset_skeletonLT _ x.2), k', hb',
    fun t x ↦ (h _).trans (hk t x), hv⟩

/-- **II(3.17).** On a complex of dimension at most `n = m + 1` the assignment `[b] ↦ γ(a, b)` is a
bijection from the `G`-homotopy classes relative to `A` of `G`-maps which agree with `a` on `A` onto
`𝔥ⁿ_G(X, A; M)`. -/
theorem exists_relativeClassification (hX : C ⊆ K.skeletonLT (m + 2))
    (a : SkeletonGMap K (Y := Y) (m + 1)) :
    ∃ Φ : a.RelativeClasses ≃ K.componentCohomology ℤ N T.coeff (m + 1),
      ∀ (b : SkeletonGMap K (Y := Y) (m + 1)) (e : a.baseMap = b.baseMap),
        Φ (a.relativeClass b e) = T.relativeGamma hfree hY (extendable_of_subset hX a)
          (extendable_of_subset hX b) e := by
  obtain ⟨Φ, hΦ⟩ := T.exists_classification hfree hY (extendable_of_subset hX a)
  let u : a.RelativeClasses ≃ a.ExtendableClasses :=
    Quotient.congr (Equiv.subtypeEquivRight fun b ↦
      ⟨fun h ↦ ⟨h, extendable_of_subset hX b⟩, fun h ↦ h.1⟩) fun _ _ ↦ Iff.rfl
  exact ⟨u.trans Φ, fun b e ↦ hΦ ⟨b, e.symm, extendable_of_subset hX b⟩⟩

end Free

end TopComb.ObstructionTheory
