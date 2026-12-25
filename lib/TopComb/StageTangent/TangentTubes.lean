module

public import TopComb.StageTangent.TangentModels
public import TopComb.StageTangent.StageWeights
public import TopComb.StageTangent.VerticalDerivative

/-!
# The normal bundles of the fixed point components in the complexified tangent bundle

Let the circle act smoothly on the closed manifold `M`, let `E ≅ TM ⊗ ℂ` be a tangent model of `M`
with the map `L : TM → E`, and let `F` be a component of the fixed set. Over `F` the bundle `E` is
the sum of its parts `E_m` of the weights `m`. Let `φ : ξ → M` be an equivariant tube of `F`. For a
vector `v` of `ξ` let `V(v)` be the image under `L` of the derivative of `φ` along `v` at the zero
section. The sum of the maps `P_m ∘ V : ξ → E_m`, `m ≥ 1`, is an isomorphism:

* if `P_m V(v) = 0` for `m ≥ 1`, then this is the case for all `m ≠ 0`, since `V(v)` is fixed by the
  conjugation. So `V(v)` and `v` are fixed by the circle, and `v = 0`;
* if `e_m ∈ E_m` for `m ≥ 1`, `e = ∑ e_m`, then `e + J e` is in `L(TM)`, and up to a vector in the
  image of `TF`, on which the `P_m` vanish, it is of the form `V(v)`.

So the bundles `E_m`, `m ≥ 1`, are the summands of the normal bundle of `F`.

* `TopComb.StageTangent.TangentModel.exists_weightModel_tube`: the splitting of a tube;
* `TopComb.StageTangent.exists_fixedPoint_tangentModels`: the tubes of the fixed point components
  with the splittings of their normal bundles in the parts of `TM ⊗ ℂ`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction TauCeti Module Bundle Topology

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb.StageTangent

open ComplexProjectionBundle StageLocalization

variable {n : ℕ} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [MulAction Circle M]

/-- The inclusion of an invariant subspace. -/
def subInclusion {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] (B : SubMulAction Circle Y) :
    C(B, Y) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The restriction of an equivariant bundle to an invariant subspace. -/
abbrev CircleBundle.restrict {Y : Type} [TopologicalSpace Y] [MulAction Circle Y]
    (E : CircleBundle Y n) (B : SubMulAction Circle Y) : CircleBundle B n :=
  E.pullback (subInclusion B) fun _ _ ↦ rfl

/-! ### Tangent vectors with given parts of positive weights -/

/-- If the parts of the weights `m ≥ 1` of a vector `v` in the fixed space of the conjugation are
zero, then the parts of the weights `m ≠ 0` are zero. -/
theorem RealStructure.apply_eq_zero {X : Type} [TopologicalSpace X] [MulAction Circle X]
    {E : CircleBundle X n} (J : RealStructure E) {v : EuclideanSpace ℂ (Fin n)} (hv : J.op v = v)
    (h : ∀ m : ℕ, 0 < m → coordProj E.weight {(m : ℤ)} v = 0) {i : Fin n} (hi : E.weight i ≠ 0) :
    v i = 0 := by
  obtain ⟨m, hm⟩ := (E.weight i).eq_nat_or_neg
  have hm₀ : 0 < m := by omega
  rcases hm with hm | hm
  · rw [← coordProj_apply_mem (A := {(m : ℤ)}) v (mem_singleton_iff.2 hm), h m hm₀, PiLp.zero_apply]
  · have h₁ := J.op_coordProj {(m : ℤ)} v
    rw [h m hm₀, map_zero, hv] at h₁
    rw [← coordProj_apply_mem (A := Neg.neg ⁻¹' {(m : ℤ)}) v
      (show -E.weight i = m by rw [hm, neg_neg]), ← h₁, PiLp.zero_apply]

namespace TangentModel

section Weights

variable [IsManifold IM 1 M] {E : CircleBundle M n} (T : TangentModel IM E)

/-- **Tangent vectors are determined by the parts of the weights** `m ≥ 0`: if all these parts of
`L(a)` are zero, then `a = 0`. -/
theorem eq_zero_of_coordProj {x : M} {a : TangentSpace IM x}
    (h : ∀ m : ℕ, coordProj E.weight {(m : ℤ)} (T.map ⟨x, a⟩) = 0) : a = 0 := by
  refine T.eq_zero x a (PiLp.ext fun i ↦ ?_)
  by_cases hi : E.weight i = 0
  · rw [← coordProj_apply_mem (A := {((0 : ℕ) : ℤ)}) _ (mem_singleton_iff.2 hi), h 0]
  · exact T.toRealStructure.apply_eq_zero (T.op_map _) (fun m _ ↦ h m) hi

/-- **Tangent vectors with given parts of positive weights.** Let `k_j ≥ 1` be different weights,
and let `e_j ∈ E_x` be vectors of the weights `k_j`. There is a tangent vector `a ∈ T_x M`
such that the part of the weight `k_j` of `L(a)` is `e_j` for all `j`. -/
theorem exists_coordProj_eq {ι : Type} [Fintype ι] {k : ι → ℕ} (hk : Injective k)
    (hk₀ : ∀ j, 0 < k j) (x : M) {e : ι → EuclideanSpace ℂ (Fin n)}
    (he : ∀ j, e j ∈ E.bundle.fiber x) (hek : ∀ j i, E.weight i ≠ k j → e j i = 0) :
    ∃ a : TangentSpace IM x, ∀ j, coordProj E.weight {(k j : ℤ)} (T.map ⟨x, a⟩) = e j := by
  have hsum : ∑ j, e j ∈ E.bundle.fiber x := Submodule.sum_mem _ fun j _ ↦ he j
  obtain ⟨a, b, hab⟩ := (T.mem_fiber x _).1 (Submodule.add_mem _ hsum (T.op_mem x _ hsum))
  have h₁ := congrArg T.op hab
  rw [map_add, map_smulₛₗ, T.op_map, T.op_map, map_add, T.op_op, add_comm (T.op _), ← hab,
    Complex.conj_I, neg_smul] at h₁
  have h₂ : (2 : ℂ) • (Complex.I • T.map ⟨x, b⟩) = 0 := by
    linear_combination (norm := module) (-1 : ℂ) • h₁
  rw [(smul_eq_zero.1 h₂).resolve_left two_ne_zero, add_zero] at hab
  have hself (j) : coordProj E.weight {(k j : ℤ)} (e j) = e j := coordProj_eq_self_iff.2 (hek j)
  refine ⟨a, fun j ↦ ?_⟩
  rw [hab, map_add, map_sum, map_sum, map_sum, Finset.sum_eq_single j, hself,
    Finset.sum_eq_zero, add_zero]
  · intro l _
    rw [← hself l, T.op_coordProj, coordProj_coordProj]
    refine PiLp.ext fun i ↦ coordProj_apply_notMem _ fun h ↦ ?_
    have h₃ : E.weight i = k j := h.1
    have h₄ : -E.weight i = k l := h.2
    have := hk₀ j
    omega
  · intro l _ hl
    rw [← hself l, coordProj_coordProj]
    refine PiLp.ext fun i ↦ coordProj_apply_notMem _ fun h ↦ hl (hk ?_)
    have h₃ : E.weight i = k j := h.1
    have h₄ : E.weight i = k l := h.2
    omega
  · exact fun h ↦ absurd (Finset.mem_univ j) h

end Weights

end TangentModel

section Tube

variable [IsManifold IM ∞ M] {E : CircleBundle M n} (T : TangentModel IM E)
  {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [MulAction Circle A] [IsManifold IA ∞ A] {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {HC : Type} [TopologicalSpace HC] {I : ModelWithCorners ℝ EC HC} [ChartedSpace HC Circle]

include T in
/-- **The splitting of a tube in the parts of** `TM ⊗ ℂ`. Let `A` be an invariant submanifold with
trivial circle action, with an equivariant tube `φ : ξ → M` such that the vectors `v ≠ 0` of `ξ` are
not fixed by the circle. If all weights of `E ≅ TM ⊗ ℂ` are at most `m`, then the parts of the
weights `1, …, m` of the restriction of `E` to `A` are the summands of the normal bundle. If `r_j`
are their ranks, then the real rank of `ξ` is `2 ∑_j r_j`. -/
theorem TangentModel.exists_weightModel_tube (ξ : SmoothGVectorBundle.{0, 0, 0} I IA Circle A)
    {f : C(A, M)} (hf : ∀ (g : Circle) x, f (g • x) = g • f x) {φ : ξ.Total → M}
    (hφ : IsInvariantTube Circle IA IM f φ) (hfc : IsClosed (range f))
    (hM : ∀ g : Circle, MDifferentiable IM IM (g • · : M → M))
    (hA : ∀ (g : Circle) (x : A), g • x = x)
    (hξ : ∀ x (v : ξ.Fiber x), (∀ g : Circle, g • (⟨x, v⟩ : ξ.Total) = ⟨x, v⟩) → v = 0)
    {m : ℕ} (hm : ∀ i, |E.weight i| ≤ m) :
    Nonempty (WeightModel (smoothTube ξ hφ hfc) (fun j : Fin m ↦ (j : ℕ) + 1) fun j ↦
      ((E.pullback f hf).weightPart hA ((j : ℕ) + 1 : ℕ)).bundle) ∧
    ∀ r : Fin m → ℕ,
      (∀ j : Fin m, ((E.pullback f hf).weightPart hA ((j : ℕ) + 1 : ℕ)).bundle.HasRank (r j)) →
        ∀ x, finrank ℝ (ξ.Fiber x) = 2 * ∑ j, r j := by
  have hφs := hφ.isLocalDiffeomorph.contMDiff
  let S (x : A) : ξ.Fiber x →ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    (T.fiberMap _).comp (verticalMap (IA := IA) (IM := IM) φ x)
  let V : C(ξ.Total, EuclideanSpace ℂ (Fin n)) :=
    T.map.comp ⟨_, continuous_verticalDerivative (IA := IA) hφs⟩
  have hV (x : A) (v : ξ.Fiber x) : V ⟨x, v⟩ = S x v :=
    congrArg T.map (verticalDerivative_eq (IA := IA) hφs x v)
  have hVJ (p) : T.op (V p) = V p := T.op_map _
  have hVg (g : Circle) (p : ξ.Total) : V (g • p) = weightOp E.weight g (V p) :=
    (congrArg T.map (verticalDerivative_smul (IA := IA) hφs g (hM g) (hφ.map_smul g)
      (fun t p ↦ fiberScale_circle_smul ξ t g p) p)).trans (T.map_smul g _ _)
  have hS (x : A) : Injective (S x) := by
    refine Injective.comp (g := T.fiberMap (φ ⟨x, 0⟩)) ?_
      (verticalMap_injective hφ.isLocalDiffeomorph x)
    exact (injective_iff_map_eq_zero _).2 fun v hv ↦ T.eq_zero _ v hv
  have hVE (x : A) (v : ξ.Fiber x) : V ⟨x, v⟩ ∈ (E.pullback f hf).bundle.fiber x := by
    change _ ∈ E.bundle.fiber (f x)
    rw [← hφ.map_zero x, hV]
    exact T.map_mem _ _
  let P (j : Fin m) := coordProj E.weight {(((j : ℕ) + 1 : ℕ) : ℤ)}
  have hP₀ (v : EuclideanSpace ℂ (Fin n)) (h : ∀ j, P j v = 0) (l : ℕ) (hl : 0 < l) :
      coordProj E.weight {(l : ℤ)} v = 0 := by
    by_cases hlm : l ≤ m
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, l = j + 1 := ⟨l - 1, by omega⟩
      exact h ⟨j, by omega⟩
    · refine PiLp.ext fun i ↦ coordProj_apply_notMem _ fun hi ↦ hlm ?_
      have h₁ := (le_abs_self _).trans (hm i)
      rw [mem_singleton_iff.1 hi] at h₁
      exact_mod_cast h₁
  have hinj (x : A) (v : ξ.Fiber x) (h : ∀ j, P j (V ⟨x, v⟩) = 0) : v = 0 := by
    refine hξ x v fun g ↦ ?_
    have h₁ (i) (hi : E.weight i ≠ 0) : V ⟨x, v⟩ i = 0 :=
      T.toRealStructure.apply_eq_zero (hVJ _) (hP₀ _ h) hi
    have h₂ : V (g • ⟨x, v⟩) = V ⟨x, v⟩ := by
      rw [hVg]
      ext i
      rw [weightOp_apply]
      by_cases hi : E.weight i = 0
      · rw [hi, zpow_zero, Circle.coe_one, one_mul]
      · rw [h₁ i hi, mul_zero]
    obtain ⟨y, w, hw⟩ : ∃ y w, g • (⟨x, v⟩ : ξ.Total) = ⟨y, w⟩ := ⟨_, _, rfl⟩
    obtain rfl : y = x :=
      (congrArg TotalSpace.proj hw).symm.trans ((ξ.isGBundle.proj_smul g _).trans (hA g x))
    rw [hw] at h₂ ⊢
    rw [hV, hV] at h₂
    rw [hS _ h₂]
  have hsurj (x : A) (w : Fin m → EuclideanSpace ℂ (Fin n))
      (hw : ∀ j : Fin m, w j ∈ ((E.pullback f hf).weightPart hA ((j : ℕ) + 1 : ℕ)).bundle.fiber x) :
      ∃ v : ξ.Fiber x, ∀ j, P j (V ⟨x, v⟩) = w j := by
    have hw' (j) := (CircleBundle.mem_fiber_weightPart hA).1 (hw j)
    obtain ⟨a, ha⟩ := T.exists_coordProj_eq (k := fun j : Fin m ↦ (j : ℕ) + 1)
      (fun i j h ↦ Fin.ext (Nat.succ_injective h)) (fun j ↦ Nat.succ_pos _) (φ ⟨x, 0⟩) (e := w)
      (fun j ↦ by rw [hφ.map_zero x]; exact (hw' j).1) fun j ↦ (hw' j).2
    obtain ⟨u, v, huv⟩ := exists_add_verticalMap hφ.isLocalDiffeomorph x a
    refine ⟨v, fun j ↦ ?_⟩
    have hu (g : Circle) : weightOp E.weight g (T.map ⟨φ ⟨x, 0⟩,
        mfderiv IA IM (fun y ↦ φ ⟨y, 0⟩) x u⟩) = T.map ⟨φ ⟨x, 0⟩,
          mfderiv IA IM (fun y ↦ φ ⟨y, 0⟩) x u⟩ := by
      let q : A → M := fun y ↦ φ ⟨y, 0⟩
      have hq : MDifferentiable IA IM q := (hφs.comp
        (Bundle.contMDiff_zeroSection ℝ ξ.Fiber (IB := IA) (n := ∞))).mdifferentiable (by simp)
      have hgq : (g • · : M → M) ∘ q = q := funext fun y ↦ by
        change g • φ ⟨y, 0⟩ = φ ⟨y, 0⟩
        rw [hφ.map_zero, ← hf, hA]
      have h₁ := tangentMap_comp_at (⟨x, u⟩ : TangentBundle IA A) (hM g (q x)) (hq x)
      rw [hgq] at h₁
      exact (T.map_smul g _ _).symm.trans (congrArg T.map h₁).symm
    have hu₀ : P j (T.map ⟨φ ⟨x, 0⟩, mfderiv IA IM (fun y ↦ φ ⟨y, 0⟩) x u⟩) = 0 := by
      refine PiLp.ext fun i ↦ ?_
      by_cases hi : E.weight i ∈ ({(((j : ℕ) + 1 : ℕ) : ℤ)} : Set ℤ)
      · refine (coordProj_apply_mem _ hi).trans
          (eq_zero_of_weightOp (k := E.weight) (m := 0) (fun g ↦ ?_) ?_)
        · rw [hu g, zpow_zero, Circle.coe_one, one_smul]
        · rw [mem_singleton_iff.1 hi]
          omega
      · exact coordProj_apply_notMem _ hi
    rw [← ha j, ← huv]
    refine Eq.trans ?_ (congrArg (P j) (map_add (T.fiberMap (φ ⟨x, 0⟩)) _ _)).symm
    rw [map_add, hV]
    exact ((congrArg (· + _) hu₀).trans (zero_add _)).symm
  have hPV (j : Fin m) (p : ξ.Total) :
      P j (V p) ∈ ((E.pullback f hf).weightPart hA ((j : ℕ) + 1 : ℕ)).bundle.fiber p.proj :=
    CircleBundle.coordProj_mem_part _ (hVE p.proj p.2)
  refine ⟨⟨⟨fun j ↦ (⟨P j, (P j).continuous⟩ : C(_, _)).comp V, hPV, fun j g p ↦ ?_, fun j x ↦ ?_,
    fun x w hw ↦ ?_⟩⟩, fun r hr x ↦ ?_⟩
  · change P j (V (g • p)) = _ • P j (V p)
    refine ((congrArg (P j) (hVg g p)).trans (coordProj_weightOp _ _ g _)).trans ?_
    ext i
    rw [weightOp_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : E.weight i ∈ ({(((j : ℕ) + 1 : ℕ) : ℤ)} : Set ℤ)
    · rw [mem_singleton_iff.1 hi, zpow_natCast]
    · rw [coordProj_apply_notMem _ hi, mul_zero, mul_zero]
  · change P j (V ⟨x, 0⟩) = 0
    rw [hV, map_zero, map_zero]
  · obtain ⟨v, hv⟩ := hsurj x w hw
    refine ⟨⟨x, v⟩, ⟨rfl, hv⟩, ?_⟩
    rintro ⟨y, v'⟩ ⟨hy, hv'⟩
    obtain rfl : y = x := hy
    refine congrArg _ (sub_eq_zero.1 (hinj _ _ fun j ↦ ?_))
    have h₁ : P j (V ⟨y, v'⟩) = w j := hv' j
    rw [hV, map_sub, ← hV, ← hV, map_sub, h₁, hv, sub_self]
  · let N (j : Fin m) := ((E.pullback f hf).weightPart hA ((j : ℕ) + 1 : ℕ)).bundle.fiber x
    have hN (v : ξ.Fiber x) (j : Fin m) : P j (S x v) ∈ N j := by
      rw [← hV]
      exact hPV j ⟨x, v⟩
    let e : ξ.Fiber x →ₗ[ℝ] ∀ j : Fin m, N j := LinearMap.pi fun j ↦
      (((P j).toLinearMap.restrictScalars ℝ).comp (S x)).codRestrict
        ((N j).restrictScalars ℝ) fun v ↦ hN v j
    have he (v j) : (e v j : EuclideanSpace ℂ (Fin n)) = P j (V ⟨x, v⟩) :=
      congrArg (P j) (hV x v).symm
    have he' : Bijective e := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun v h ↦ hinj x v fun j ↦ ?_, fun w ↦ ?_⟩
      · rw [← he, h]
        rfl
      · obtain ⟨v, hv⟩ := hsurj x (fun j ↦ w j) fun j ↦ (w j).2
        exact ⟨v, funext fun j ↦ Subtype.ext ((he v j).trans (hv j))⟩
    rw [(LinearEquiv.ofBijective e he').finrank_eq, finrank_pi_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [finrank_real_of_complex, hr j x]

end Tube

/-- **The fixed point components and their normal bundles in** `TM ⊗ ℂ`. Let the circle act smoothly
on the closed manifold `M`, let `E ≅ TM ⊗ ℂ` be a tangent model, and let `m` be a bound for the
absolute values of its weights. There are finitely many disjoint, connected and compact submanifolds
`B_j` of `M`, whose union is the fixed set, and equivariant tubes of the `B_j` in `M` with disjoint
images. The normal bundle of `B_j` in `M` is the sum of the parts of the weights `1, …, m` of the
restriction of `E` to `B_j`. If `r_{j,i}` is the rank of the part of the weight `i + 1`, then
`dim B_j + 2 ∑_i r_{j,i} = dim M`. The `B_j` are locally contractible, and the circle acts trivially
on them. -/
theorem exists_fixedPoint_tangentModels [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ContMDiffSMul (𝓡 1) IM ∞ Circle M] {E : CircleBundle M n} (T : TangentModel IM E) {m : ℕ}
    (hm : ∀ i, |E.weight i| ≤ m) :
    ∃ (J : Type) (_ : Fintype J) (d : J → ℕ) (B : J → SubMulAction Circle M)
      (_ : ∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (d j))) (B j))
      (τ : ∀ j, EquivariantTube M (B j)) (hB : ∀ j (g : Circle) (x : B j), g • x = x)
      (r : J → Fin m → ℕ),
      (∀ j, IsManifold (𝓡 (d j)) ∞ (B j)) ∧
      (∀ j, Nonempty (WeightModel (τ j) (fun i : Fin m ↦ (i : ℕ) + 1) fun i ↦
        ((E.restrict (B j)).weightPart (hB j) ((i : ℕ) + 1 : ℕ)).bundle)) ∧
      (∀ j (i : Fin m), ((E.restrict (B j)).weightPart (hB j) ((i : ℕ) + 1 : ℕ)).bundle.HasRank
        (r j i)) ∧
      (∀ j, d j + 2 * ∑ i, r j i = finrank ℝ EM) ∧
      Pairwise (Function.onFun Disjoint fun j ↦ range (τ j).embed) ∧
        fixedPoints Circle M ⊆ ⋃ j, range (τ j).embed ∧ (∀ j x, (τ j).core x = x) ∧
        ⋃ j, (B j : Set M) = fixedPoints Circle M ∧
        ∀ j, ConnectedSpace (B j) ∧ CompactSpace (B j) ∧
          StronglyLocallyContractibleSpace (B j) := by
  obtain ⟨h1, h2, h3⟩ := fixedPoints_circle (IM := IM) (M := M) (𝓡 1)
  obtain ⟨J, _, d, B, _, hman, _, f, hf, hBc, hcon, hd, hU⟩ :=
    exists_component_embeddings (𝓡 1) h1 h2 h3
  have hr (j : J) : range (f j) = B j := by
    rw [show ⇑(f j) = Subtype.val from funext (hf j)]
    exact Subtype.range_coe
  have hcl (j : J) : IsClosed (range (f j)) := by rw [hr]; exact hBc j
  obtain ⟨ξ, φ, hφ, hdis⟩ := exists_disjoint_isInvariantTube (I := 𝓡 1) f
    (fun j g x ↦ by rw [hf, hf]; rfl) hcl
    (fun i j hij ↦ by simpa [Function.onFun, hr] using hd hij)
  have hf' (j : J) : ⇑(f j) = subInclusion (B j) := funext (hf j)
  have hφ' (j : J) : IsInvariantTube Circle (𝓡 (d j)) IM (subInclusion (B j)) (φ j) :=
    hf' j ▸ hφ j
  have hcl' (j : J) : IsClosed (range (subInclusion (B j))) := hf' j ▸ hcl j
  have hc (j : J) (x) : (smoothTube (ξ j) (hφ' j) (hcl' j)).core x = x :=
    smoothTube_core _ _ _ x
  have hA (j) (g : Circle) (x : B j) : g • x = x :=
    Subtype.ext (hU.le (mem_iUnion.2 ⟨j, x.2⟩) g)
  have hcpt (j) : CompactSpace (B j) := isCompact_iff_compactSpace.1 (hBc j).isCompact
  have hξ (j) (x : B j) (v : (ξ j).Fiber x)
      (hv : ∀ g : Circle, g • (⟨x, v⟩ : (ξ j).Total) = ⟨x, v⟩) : v = 0 := by
    have h₁ : φ j ⟨x, v⟩ ∈ ⋃ i, (B i : Set M) := by
      rw [hU]
      exact fun g ↦ ((hφ j).map_smul g _).symm.trans (congrArg _ (hv g))
    obtain ⟨i, hi⟩ := mem_iUnion.1 h₁
    obtain ⟨y, h₂⟩ : ∃ y : B i, φ i ⟨y, 0⟩ = φ j ⟨x, v⟩ :=
      ⟨⟨_, hi⟩, ((hφ i).map_zero _).trans (hf i _)⟩
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hdis hij) ⟨_, h₂⟩ ⟨_, rfl⟩
    have h₃ := (hφ i).injective h₂
    obtain ⟨h₄, h₅⟩ := Bundle.TotalSpace.mk.inj h₃
    subst h₄
    exact (eq_of_heq h₅).symm
  have hM (g : Circle) : MDifferentiable IM IM (g • · : M → M) :=
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (n := ∞) g).mdifferentiable (by simp)
  have hW (j) := T.exists_weightModel_tube (ξ j) (f := subInclusion (B j)) (fun _ _ ↦ rfl)
    (φ := φ j) (hφ' j) (hcl' j) hM (hA j) (hξ j) hm
  choose r hr' using fun j (i : Fin m) ↦
    ((E.restrict (B j)).weightPart (hA j) ((i : ℕ) + 1 : ℕ)).bundle.exists_hasRank
  have hloc (n : ℕ) : StronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin n)) :=
    inferInstance
  refine ⟨J, inferInstance, d, B, inferInstance, fun j ↦ smoothTube (ξ j) (hφ' j) (hcl' j), hA, r,
    hman, fun j ↦ (hW j).1, hr', fun j ↦ ?_, hdis, ?_, hc, hU, fun j ↦ ⟨hcon j, hcpt j,
      ChartedSpace.stronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin (d j))) _⟩⟩
  · obtain ⟨x⟩ := (hcon j).toNonempty
    rw [← (hW j).2 _ (hr' j) x, ← finrank_add_finrank_fiber (ξ j) (hφ j) x,
      finrank_euclideanSpace_fin]
  · rw [← hU]
    exact iUnion_mono fun j x hx ↦ ⟨(smoothTube (ξ j) (hφ' j) (hcl' j)).zero ⟨x, hx⟩,
      hc j ⟨x, hx⟩⟩

end TopComb.StageTangent
