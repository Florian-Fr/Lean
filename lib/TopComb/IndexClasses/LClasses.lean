module

public import TopComb.IndexClasses.CubeCycles
public import TopComb.IndexClasses.HurewiczPairing
public import TopComb.IndexClasses.HurewiczTorsion
public import TopComb.IndexClasses.LocalDegree

@[expose] public section

/-!
# The existence of index classes

Let `ξ` be a normalized bundle of rank `r` over `K`. A class `ℓ ∈ Hᵈ(K; ℝ)` is an *index class* of
`ξ` if the index of the zero set of each cycle `c : X → Th(ξ)`, `dim X = d + r`, is `⟨ℓ, c⟩`, the
value of the characteristic functional of `c` on `ℓ` (`TopComb.IndexClasses.OrBundle.IsIndexClass`).

* `TopComb.IndexClasses.OrBundle.evalInt_cls`: the functional of a cube cycle is a multiple of the
  evaluation on the Hurewicz class;
* `TopComb.IndexClasses.OrBundle.idx_eq_of_hurewicz_eq`: the index of a cube cycle depends only on
  the image of its class in the integral homology of the Thom space;
* `TopComb.IndexClasses.OrBundle.exists_isIndexClass`: index classes exist for `r ≥ d + 2`.
-/

noncomputable section

open Set Function Topology Module Bornology
open TopComb.FramedManifolds TopComb.BaseBordism
open TauCeti
open scoped unitInterval Topology.Homotopy

namespace TopComb.IndexClasses

/-! ### Classes of the Thom space -/

section ThomPairs

variable {K E X : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : C(K, E →L[ℝ] E)} [TopologicalSpace X]

/-- The inclusion of the total space in the Thom space. -/
def thomIncl (P : C(K, E →L[ℝ] E)) : C(Tot P, ThomSpace P) :=
  ⟨ThomSpace.coe, ThomSpace.continuous_coe⟩

theorem mapsTo_thomIncl : MapsTo (thomIncl P) {z | z.vec ≠ 0} (thomZero P)ᶜ :=
  fun _ hz h ↦ hz (coe_mem_thomZero.1 h)

theorem bijective_thomIncl (n : ℕ) :
    Bijective (pairPull (k := ℝ) (thomIncl P) mapsTo_thomIncl n) :=
  bijective_pairPull_of_isOpenEmbedding ThomSpace.isOpenEmbedding_coe
    (ThomSpace.isClosed_norm_le 0) (image_subset_range _ _) mapsTo_thomIncl
    (fun _ hx h ↦ hx (coe_mem_thomZero.2 h)) n

theorem mem_zeroSet_iff {c : C(X, ThomSpace P)} {x : X} : x ∈ zeroSet c ↔ c x ∈ thomZero P := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(c x).toTot h₁, by rw [mem_ofPred_eq, ThomSpace.vec_toTot, h₂, norm_zero],
      ThomSpace.coe_toTot _ _⟩
  · rintro ⟨z, hz, h⟩
    refine ⟨fun h' ↦ ThomSpace.coe_ne_infty z (h.trans h'), ?_⟩
    rw [← h, ThomSpace.vec_coe]
    exact norm_le_zero_iff.1 hz

theorem mapsTo_zeroSet_compl (c : C(X, ThomSpace P)) : MapsTo c (zeroSet c)ᶜ (thomZero P)ᶜ :=
  fun _ hx h ↦ hx (mem_zeroSet_iff.2 h)

/-- The pull back of a class of the Thom space is the pull back of its restriction to the total
space. -/
theorem pairPull_eq_thomPull (c : C(X, ThomSpace P)) (n : ℕ)
    (z : PairH ℝ (ThomSpace P) (thomZero P)ᶜ n) :
    pairPull c (mapsTo_zeroSet_compl c) n z =
      thomPull c (pairPull (thomIncl P) mapsTo_thomIncl n z) := by
  refine (bijective_res (k := ℝ) (isClosed_zeroSet c) (isOpen_finiteSet c)
    (zeroSet_subset c) n).1 ?_
  rw [res_thomPull]
  exact pairPull_square _ _ _ _ (fun x ↦ (ThomSpace.coe_toTot _ x.2).symm) n z

/-- The classes of positive degree of the Thom space come from classes relative to the complement of
the zero section. -/
theorem exists_toAbs_thomSpace {n : ℕ} (hn : n ≠ 0) (a : AbsH ℝ (ThomSpace P) n) :
    ∃ z, toAbs (thomZero P)ᶜ n z = a := by
  have : ContractibleSpace ((thomZero P)ᶜ : Set (ThomSpace P)) :=
    contractibleSpace_zeroSection_compl
  have : Subsingleton (AbsH ℝ ((thomZero P)ᶜ : Set (ThomSpace P)) n) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_contractibleSpace _ _ _ _ hn)
  exact (absPull_val_eq_zero_iff (thomZero P)ᶜ n a).1 (Subsingleton.elim _ _)

end ThomPairs

/-- **Extension of additive functions**: let `φ : S → A` be a map to an abelian group whose image is
a subgroup, and let `f : S → ℤ` be additive for the sums in `A` and depend only on `φ`. Then `f`
extends to a homomorphism `A → ℝ`. -/
theorem exists_addMonoidHom_extension {S A : Type*} [AddCommGroup A] (s₀ : S) (φ : S → A)
    (f : S → ℤ) (hadd : ∀ s s', ∃ t, φ t = φ s + φ s' ∧ f t = f s + f s')
    (hneg : ∀ s, ∃ t, φ t = -φ s ∧ f t = -f s) (hf : ∀ s s', φ s = φ s' → f s = f s') :
    ∃ ψ : A →+ ℝ, ∀ s, ψ (φ s) = f s := by
  let G : AddSubgroup A :=
    { carrier := range φ
      add_mem' := by
        rintro _ _ ⟨s, rfl⟩ ⟨s', rfl⟩
        obtain ⟨t, ht, -⟩ := hadd s s'
        exact ⟨t, ht⟩
      neg_mem' := by
        rintro _ ⟨s, rfl⟩
        obtain ⟨t, ht, -⟩ := hneg s
        exact ⟨t, ht⟩
      zero_mem' := by
        obtain ⟨t, ht, -⟩ := hneg s₀
        obtain ⟨t', ht', -⟩ := hadd s₀ t
        exact ⟨t', by rw [ht', ht, add_neg_cancel]⟩ }
  choose b hb using fun z : G ↦ z.2
  let g : G →+ ℝ := AddMonoidHom.mk' (fun z ↦ (f (b z) : ℝ)) fun z z' ↦ by
    obtain ⟨t, h₁, h₂⟩ := hadd (b z) (b z')
    rw [hf (b (z + z')) t (by rw [h₁, hb, hb, hb]; rfl), h₂, Int.cast_add]
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom G.subtype
    G.subtype_injective g
  refine ⟨ψ, fun s ↦ ?_⟩
  have h₁ : ψ (φ s) = (f (b ⟨φ s, s, rfl⟩) : ℝ) := DFunLike.congr_fun hψ ⟨φ s, s, rfl⟩
  rw [h₁, hf _ _ (hb _)]

namespace OrBundle

variable {K : Type} [TopologicalSpace K]

/-- **Index classes**: the index of each cycle for `ξ` is the value of its characteristic functional
on `ℓ`. -/
def IsIndexClass (ξ : OrBundle K) {d : ℕ} (ℓ : AbsH ℝ K d) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) (h : d + ξ.rk = n)
    (u : PairH ℝ X {0}ᶜ n) (c : C(X, ThomSpace ξ.P)), IsUnitClass u → IsCycle c →
      (ξ.idx h u c : ℝ) = ξ.lam h u c ℓ

/-- **The unit is an index class** in degree zero. -/
theorem isIndexClass_one (ξ : OrBundle K) : ξ.IsIndexClass (cohomologyOne : AbsH ℝ K 0) :=
  fun _ _ _ _ h _ _ hu hc ↦ idx_eq_lam_one hu hc h

variable {ξ : OrBundle K} {d : ℕ}

/-- **The functional of a cube cycle** is a multiple of the evaluation on its Hurewicz class. -/
theorem evalInt_cls {l : ℕ} {u : PairH ℝ (Fin (l + 1) → ℝ) {0}ᶜ (l + 1)} (hu : IsGenerator u) :
    ∃ κ : ℝ, ∀ {c : C(Fin (l + 1) → ℝ, ThomSpace ξ.P)} (hc : IsCubeCycle c)
      (z : PairH ℝ (ThomSpace ξ.P) (thomZero ξ.P)ᶜ (l + 1)),
      evalInt (HomotopyGroup.hurewiczIntHom _ _ l (Additive.ofMul hc.cls))
        (toAbs (thomZero ξ.P)ᶜ (l + 1) z) = κ * integ u (zeroSet c)
          (thomPull c (pairPull (thomIncl ξ.P) mapsTo_thomIncl (l + 1) z)) := by
  obtain ⟨κ, hκ⟩ := exists_evalInt_hurewicz_eq hu
  refine ⟨κ, fun {c} hc z ↦ ?_⟩
  have h₁ : ((cubeLoop c hc.eq_infty : Ω^ (Fin (l + 1)) (ThomSpace ξ.P) ThomSpace.infty) :
      C(Fin (l + 1) → I, ThomSpace ξ.P)).comp (clamp (l + 1)) = c := loopMap_cubeLoop hc
  have h₂ : MapsTo (((cubeLoop c hc.eq_infty : Ω^ (Fin (l + 1)) (ThomSpace ξ.P) ThomSpace.infty) :
      C(Fin (l + 1) → I, ThomSpace ξ.P)).comp (clamp (l + 1))) (zeroSet c)ᶜ (thomZero ξ.P)ᶜ := by
    rw [h₁]
    exact mapsTo_zeroSet_compl c
  refine (hκ (cubeLoop c hc.eq_infty) infty_notMem_thomZero
    (hc.isCycle.isBounded.subset (zeroSet_subset c)) h₂ z).trans ?_
  rw [← pairPull_eq_thomPull]
  exact congrArg (fun y ↦ κ * integ u (zeroSet c) y)
    (LinearMap.congr_fun (pairPull_congr h₁ h₂ (mapsTo_zeroSet_compl c) (l + 1)) z)

section Torsion

variable {L : ℕ} [Nonempty (Fin L)] {u : PairH ℝ (Fin L → ℝ) {0}ᶜ L}
  {c : C(Fin L → ℝ, ThomSpace ξ.P)}

theorem idx_eq_zero_aux {K E F : Type} [TopologicalSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : C(K, E →L[ℝ] E)} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ}
    (hC : ∀ x, ‖P x‖ ≤ C) {r : ℕ} (hF : finrank ℝ F = r)
    (hr : ∀ x, finrank ℝ (P x : E →ₗ[ℝ] E).range = r) (hr₂ : 2 ≤ r)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r} (hΘ : IsFibrewiseNonzero F Θ)
    {c : C(Fin L → ℝ, ThomSpace P)} (hc : IsCubeCycle c) {k : ℕ} (hk : hc.cls ^ (k + 1) = 1)
    {m d : ℕ} (hm : Even m) (hm₀ : 0 < m) (hmd : m + m = d) (hn : d + r = L)
    {N : Set (Fin L → ℝ)} (hN : IsOpen N) (hYN : zeroSet c ⊆ N) (ρ : C(N, zeroSet c))
    (hρ : ∀ z, ρ (inclusionMap hYN z) = z) (hu : IsUnitClass u) {μ : AbsH ℝ (zeroSet c) d →ₗ[ℝ] ℝ}
    (hμ : ∀ x y, IsGysin hn (thomPull c Θ) x y → μ x = integ u (zeroSet c) y) :
    cupIndex hmd μ = 0 := by
  subst hF
  obtain ⟨R, hR⟩ := (hc.isCycle.isBounded.subset (zeroSet_subset c)).subset_closedBall 0
  have h₁ : μ = gysinEval Θ c hN hYN ρ hR hn (integ u (Metric.closedBall 0 R)) := by
    refine LinearMap.ext fun x ↦ (hμ x _ (isGysin_gysin (isClosed_zeroSet c) hN hYN ρ hρ hn _
      x)).trans ?_
    exact (integ_widen hu.gen hR Metric.isBounded_closedBall _).symm
  rw [h₁]
  exact cupIndex_eq_zero_of_pow_eq_one hP hC hr hr₂ hΘ hc.isTransverse hc.eq_infty hk hm hm₀ hmd hn
    hN hYN ρ hρ hR (convex_closedBall 0 R) Metric.isBounded_closedBall _

/-- **Classes of finite order** have the index zero. -/
theorem idx_eq_zero_of_pow_eq_one (hu : IsUnitClass u) (h : d + ξ.rk = L) (hd : 0 < d)
    (hr : 2 ≤ ξ.rk) (hc : IsCubeCycle c) {k : ℕ} (hk : hc.cls ^ (k + 1) = 1) :
    ξ.idx h u c = 0 := by
  by_cases h4 : 4 ∣ d
  swap
  · exact idx_eq_zero h h4 u c
  obtain ⟨m, hm⟩ := h4
  have hm' : 2 * m + 2 * m = d := by omega
  obtain ⟨μ, hμ⟩ := exists_isEval hu.gen hc.isCycle h
  rw [idx_eq hu.gen hc.isCycle h hm' (even_two_mul m) hμ]
  obtain ⟨N, hN, hYN, ρ, hρ⟩ := exists_gysin hu.gen hc.isCycle h
  obtain ⟨C, hC⟩ := ξ.exists_bound
  exact idx_eq_zero_aux (F := EuclideanSpace ℝ (Fin ξ.rk)) ξ.idem hC finrank_euclideanSpace_fin
    ξ.finrank_range hr ξ.isFibrewiseNonzero hc hk (even_two_mul m) (by omega) hm' h hN hYN ρ hρ hu
    hμ

end Torsion

/-- The Thom space is connected below the rank of the bundle. -/
theorem connectedBelow_thomSpace (ξ : OrBundle K) (hr : 0 < ξ.rk) :
    StableTorsion.ConnectedBelow ξ.rk (ThomSpace ξ.P) := by
  obtain ⟨C, hC⟩ := ξ.exists_bound
  have h (k) (hk : k < ξ.rk) :
      Subsingleton (HomotopyGroup (Fin k) (ThomSpace ξ.P) ThomSpace.infty) :=
    subsingleton_homotopyGroup_thomSpace ξ.idem hC fun x ↦ (ξ.finrank_range x).symm ▸ hk
  have := (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero
    (ThomSpace.infty : ThomSpace ξ.P)).2 (h 0 hr)
  exact .of_basepoint ThomSpace.infty h

section Extension

variable {l : ℕ} {u : PairH ℝ (Fin (l + 1) → ℝ) {0}ᶜ (l + 1)}

/-- The Hurewicz class of a cube cycle. -/
def hur {c : C(Fin (l + 1) → ℝ, ThomSpace ξ.P)} (hc : IsCubeCycle c) :
    IntHom (ThomSpace ξ.P) (l + 1) :=
  HomotopyGroup.hurewiczIntHom _ _ l (Additive.ofMul hc.cls)

variable (hu : IsUnitClass u) (h : d + ξ.rk = l + 1) (hd : 0 < d) (hr : d + 2 ≤ ξ.rk)

include hu in
theorem exists_hur_add {c c' : C(Fin (l + 1) → ℝ, ThomSpace ξ.P)} (hc : IsCubeCycle c)
    (hc' : IsCubeCycle c') : ∃ (c₂ : C(Fin (l + 1) → ℝ, ThomSpace ξ.P)) (hc₂ : IsCubeCycle c₂),
      hur hc₂ = hur hc + hur hc' ∧ ξ.idx h u c₂ = ξ.idx h u c + ξ.idx h u c' := by
  obtain ⟨c₂, hc₂, h₁, h₂⟩ := exists_mul hu.gen h hc' hc
  refine ⟨c₂, hc₂, ?_, h₂.trans (add_comm _ _)⟩
  exact (congrArg (fun a ↦ HomotopyGroup.hurewiczIntHom _ _ l (Additive.ofMul a)) h₁).trans
    (map_add (HomotopyGroup.hurewiczIntHom _ _ l) (Additive.ofMul hc.cls) (Additive.ofMul hc'.cls))

include hu in
theorem exists_hur_neg {c : C(Fin (l + 1) → ℝ, ThomSpace ξ.P)} (hc : IsCubeCycle c) :
    ∃ (c₂ : C(Fin (l + 1) → ℝ, ThomSpace ξ.P)) (hc₂ : IsCubeCycle c₂),
      hur hc₂ = -hur hc ∧ ξ.idx h u c₂ = -ξ.idx h u c := by
  obtain ⟨c₂, hc₂, h₁, h₂⟩ := exists_inv hu.gen h hc
  refine ⟨c₂, hc₂, ?_, h₂⟩
  exact (congrArg (fun a ↦ HomotopyGroup.hurewiczIntHom _ _ l (Additive.ofMul a)) h₁).trans
    (map_neg (HomotopyGroup.hurewiczIntHom _ _ l) (Additive.ofMul hc.cls))

include hu hd hr in
/-- **The index depends only on the homology class**: two cube cycles with the same Hurewicz class
in the integral homology of the Thom space have the same index. -/
theorem idx_eq_of_hurewicz_eq {c c' : C(Fin (l + 1) → ℝ, ThomSpace ξ.P)} (hc : IsCubeCycle c)
    (hc' : IsCubeCycle c') (hcc : hur hc = hur hc') : ξ.idx h u c = ξ.idx h u c' := by
  obtain ⟨c₁, hc₁, h₁, h₁'⟩ := exists_hur_neg hu h hc'
  obtain ⟨c₂, hc₂, h₂, h₂'⟩ := exists_hur_add hu h hc hc₁
  rw [h₁, hcc, add_neg_cancel] at h₂
  have h₃ : IsOfFinAddOrder (hur hc₂) := h₂ ▸ IsOfFinAddOrder.zero
  have h₄ := isOfFinAddOrder_of_hurewicz ThomSpace.infty (by omega)
    (ξ.connectedBelow_thomSpace (by omega)) (by omega) (by omega) h₃
  obtain ⟨k, hk, hk'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h₄
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h₅ : ξ.idx h u c₂ = 0 := idx_eq_zero_of_pow_eq_one hu h hd (by omega) hc₂ hk'
  rw [h₂', h₁'] at h₅
  omega

/-- The constant map to the point `∞` is a cube cycle. -/
theorem isCubeCycle_const (P : C(K, ξ.E →L[ℝ] ξ.E)) (L : ℕ) :
    IsCubeCycle (.const (Fin L → ℝ) (ThomSpace.infty : ThomSpace P)) := by
  have h (x) (hx : x ∈ finiteSet (.const (Fin L → ℝ) (ThomSpace.infty : ThomSpace P))) : False :=
    hx rfl
  exact ⟨⟨fun x hx ↦ (h x hx).elim, fun x hx ↦ (h x hx).elim,
    fun x hx ↦ (h x (zeroSet_subset _ hx)).elim⟩, fun _ _ ↦ rfl⟩

include hu hd hr in
/-- The index extends to an additive function on the integral homology of the Thom space. -/
theorem exists_extension_idx : ∃ ψ : IntHom (ThomSpace ξ.P) (l + 1) →+ ℝ,
    ∀ {c : C(Fin (l + 1) → ℝ, ThomSpace ξ.P)} (hc : IsCubeCycle c),
      ψ (hur hc) = ξ.idx h u c := by
  let S := {c : C(Fin (l + 1) → ℝ, ThomSpace ξ.P) // IsCubeCycle c}
  obtain ⟨ψ, hψ⟩ := exists_addMonoidHom_extension (S := S) ⟨_, isCubeCycle_const ξ.P (l + 1)⟩
    (fun c ↦ hur c.2) (fun c ↦ ξ.idx h u c.1)
    (fun c c' ↦ by
      obtain ⟨c₂, hc₂, h₂⟩ := exists_hur_add hu h c.2 c'.2
      exact ⟨⟨c₂, hc₂⟩, h₂⟩)
    (fun c ↦ by
      obtain ⟨c₂, hc₂, h₂⟩ := exists_hur_neg hu h c.2
      exact ⟨⟨c₂, hc₂⟩, h₂⟩)
    (fun c c' hcc ↦ idx_eq_of_hurewicz_eq hu h hd hr c.2 c'.2 hcc)
  exact ⟨ψ, fun {c} hc ↦ hψ ⟨c, hc⟩⟩

include hu hd hr in
theorem exists_isIndexClass_cube : ∃ ℓ : AbsH ℝ K d,
    ∀ {c : C(Fin (l + 1) → ℝ, ThomSpace ξ.P)}, IsCubeCycle c →
      (ξ.idx h u c : ℝ) = ξ.lam h u c ℓ := by
  obtain ⟨ψ, hψ⟩ := exists_extension_idx hu h hd hr
  obtain ⟨a, ha⟩ := exists_evalInt_eq ψ
  obtain ⟨z, rfl⟩ := exists_toAbs_thomSpace (Nat.succ_ne_zero l) a
  obtain ⟨ℓ, hℓ⟩ := (ξ.bijective_thomMap h).2 (pairPull (thomIncl ξ.P) mapsTo_thomIncl (l + 1) z)
  obtain ⟨κ, hκ⟩ := evalInt_cls (ξ := ξ) hu.gen
  refine ⟨κ • ℓ, fun {c} hc ↦ ?_⟩
  rw [← hψ hc, ← ha, map_smul, lam_apply, hℓ]
  exact hκ hc z

end Extension

/-- **Index classes exist** in the degrees `d ≤ r - 2`. -/
theorem exists_isIndexClass (ξ : OrBundle K) (hr : d + 2 ≤ ξ.rk) :
    ∃ ℓ : AbsH ℝ K d, ξ.IsIndexClass ℓ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨_, ξ.isIndexClass_one⟩
  obtain ⟨l, hl⟩ : ∃ l, d + ξ.rk = l + 1 := ⟨d + ξ.rk - 1, by omega⟩
  by_cases H : ∃ u : PairH ℝ (Fin (l + 1) → ℝ) {0}ᶜ (l + 1), IsUnitClass u
  swap
  · refine ⟨0, fun X _ _ n h u c hu hc ↦ absurd ?_ H⟩
    obtain rfl : n = l + 1 := by omega
    have := hu.finiteDimensional
    exact ⟨_, hu.linPull (W := Fin (l + 1) → ℝ) (ContinuousLinearEquiv.ofFinrankEq
      ((finrank_fin_fun ℝ).trans hu.finrank_eq.symm))⟩
  obtain ⟨u₀, hu₀⟩ := H
  obtain ⟨ℓ, hℓ⟩ := exists_isIndexClass_cube hu₀ hl hd hr
  refine ⟨ℓ, fun X _ _ n h u c hu hc ↦ ?_⟩
  obtain rfl : n = l + 1 := by omega
  have := hu.finiteDimensional
  obtain ⟨T, f, b, hT, hD⟩ := exists_affine_cube hu.finrank_eq hc.isBounded
  let c' : C(Fin (l + 1) → ℝ, ThomSpace ξ.P) := c.comp (T : C(_, X))
  have H₁ : IsCopies c' (fun _ : Unit ↦ c) (fun _ ↦ univ) (fun _ ↦ T.symm) (fun _ ↦ f.symm)
      (fun _ ↦ -f.symm b) :=
    { isOpen := fun _ ↦ isOpen_univ
      subset := fun _ ↦ subset_univ _
      apply_eq := fun _ x ↦ by
        rw [Homeomorph.symm_apply_eq, hT, map_add, map_neg, f.apply_symm_apply, f.apply_symm_apply,
          neg_add_cancel_right]
      disjoint := fun _ _ _ _ _ _ _ ↦ rfl
      map_eq := fun _ x _ ↦ congrArg c (T.apply_symm_apply x)
      exists_eq := fun x _ ↦ ⟨(), T x, mem_univ _, T.symm_apply_apply x⟩ }
  have hc' : IsCubeCycle c' := by
    refine ⟨(H₁.isCycle fun _ ↦ hc).isTransverse, fun x hx ↦ ?_⟩
    by_contra h₁
    exact hx (hD x h₁)
  have H₂ : IsCopies c (fun _ : Unit ↦ c') (fun _ ↦ univ) (fun _ ↦ T) (fun _ ↦ f)
      (fun _ ↦ b) :=
    { isOpen := fun _ ↦ isOpen_univ
      subset := fun _ ↦ subset_univ _
      apply_eq := fun _ x ↦ hT x
      disjoint := fun _ _ _ _ _ _ _ ↦ rfl
      map_eq := fun _ x _ ↦ rfl
      exists_eq := fun x _ ↦ ⟨(), T.symm x, mem_univ _, T.apply_symm_apply x⟩ }
  rw [H₂.idx_eq_sum hu.gen (fun _ ↦ hc'.isCycle) h, H₂.lam_eq_sum hu.gen (fun _ ↦ hc'.isCycle) h,
    Fintype.sum_unique, Fintype.sum_unique]
  rcases hu₀.eq_or_eq_neg (hu.linPull f) with h₁ | h₁
  · rw [h₁]
    exact hℓ hc'
  · rw [h₁, idx_neg hu₀.gen hc'.isCycle, lam_neg hu₀.gen hc'.isCycle, Int.cast_neg,
      LinearMap.neg_apply]
    exact congrArg _ (hℓ hc')

end OrBundle

end TopComb.IndexClasses
