module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.Projective
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Group

/-!
# Endomorphisms of trace one and invariant classes of complexes of representations

Let `N` be a subgroup of finite index in a group `G` and let `V` be a representation of `G` over a
field on which `N` acts trivially. An endomorphism `e` of the vector space `V` has trace one if
`∑_{w ∈ G/N} w e w⁻¹ = 1` (`TopComb.FixedPointModules.HasTraceOne`). If `N` is normal and `V` is a
projective module over the group ring of `G/N`, such an endomorphism exists
(`TopComb.FixedPointModules.hasTraceOne_of_projective`).

Let `V⁰ → V¹ → ⋯` be a complex of such representations, and suppose that all `Vⁿ` and all cohomology
groups `Hⁿ` have endomorphisms of trace one. Then invariant classes are represented by invariant
cocycles, and an invariant cocycle that is a coboundary is the coboundary of an invariant element
(`TopComb.FixedPointModules.ComplexData.exists_invariant_cocycle`,
`TopComb.FixedPointModules.ComplexData.exists_invariant_primitive`). So the cohomology of the
complex of the invariants is the group of the invariants of the cohomology. The proof constructs
equivariant projections of `Vⁿ` onto the cocycles by induction on `n`.
-/

@[expose] public section

noncomputable section

namespace TopComb.FixedPointModules

variable {K G : Type*} [Field K] [Group G] (N : Subgroup G) [Fintype (G ⧸ N)]

section Average

variable {V W U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] (ρ : Representation K G V) (σ : Representation K G W)
  (τ : Representation K G U)

/-- The sum `∑_{w ∈ G/N} w f w⁻¹` for a linear map `f` between representations of `G`. -/
def cosetSum (f : V →ₗ[K] W) : V →ₗ[K] W :=
  ∑ w : G ⧸ N, σ w.out ∘ₗ f ∘ₗ ρ w.out⁻¹

/-- The value of the sum over the cosets. -/
theorem cosetSum_apply (f : V →ₗ[K] W) (x : V) :
    cosetSum N ρ σ f x = ∑ w : G ⧸ N, σ w.out (f (ρ w.out⁻¹ x)) := by
  rw [cosetSum, LinearMap.sum_apply]
  rfl

variable {N ρ σ τ} (hρ : ∀ n ∈ N, ρ n = 1) (hσ : ∀ n ∈ N, σ n = 1)

omit [Fintype (G ⧸ N)] in
include hρ in
/-- If `N` acts trivially, the action of an element depends only on its coset. -/
theorem apply_eq_of_mk_eq {g h : G} (hgh : (g : G ⧸ N) = h) : ρ g = ρ h := by
  have h₁ := hρ _ (QuotientGroup.eq.1 hgh)
  have h₂ : h = g * (g⁻¹ * h) := by group
  rw [h₂, map_mul, h₁, mul_one]

omit [Fintype (G ⧸ N)] in
include hρ in
/-- The action of the inverse depends only on the coset. -/
theorem apply_inv_eq_of_mk_eq {g h : G} (hgh : (g : G ⧸ N) = h) : ρ g⁻¹ = ρ h⁻¹ := by
  have h₁ := hρ _ (QuotientGroup.eq.1 hgh)
  have h₂ : g⁻¹ = g⁻¹ * h * h⁻¹ := by group
  rw [h₂, map_mul, h₁, one_mul]

include hρ hσ in
/-- The sum over the cosets is equivariant. -/
theorem cosetSum_equivariant (f : V →ₗ[K] W) (g : G) (x : V) :
    cosetSum N ρ σ f (ρ g x) = σ g (cosetSum N ρ σ f x) := by
  rw [cosetSum_apply, cosetSum_apply, map_sum,
    ← Equiv.sum_comp (MulAction.toPerm (α := G) (β := G ⧸ N) g)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h : (((g • w : G ⧸ N).out : G) : G ⧸ N) = ((g * w.out : G) : G ⧸ N) := by
    rw [QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  change σ (g • w : G ⧸ N).out (f (ρ (g • w : G ⧸ N).out⁻¹ (ρ g x))) = _
  have h₁ : ρ (g * w.out)⁻¹ (ρ g x) = ρ w.out⁻¹ x := by
    have h₂ : w.out⁻¹ = (g * w.out)⁻¹ * g := by group
    rw [h₂, map_mul]
    rfl
  rw [apply_eq_of_mk_eq hσ h, apply_inv_eq_of_mk_eq hρ h, h₁, map_mul]
  rfl

/-- The sum over the cosets of a composition with an equivariant map on the left. -/
theorem cosetSum_comp_left (f : V →ₗ[K] W) (a : W →ₗ[K] U) (ha : ∀ g x, a (σ g x) = τ g (a x))
    (x : V) : cosetSum N ρ τ (a ∘ₗ f) x = a (cosetSum N ρ σ f x) := by
  rw [cosetSum_apply, cosetSum_apply, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ (ha _ _).symm

/-- The sum over the cosets of a composition with an equivariant map on the right. -/
theorem cosetSum_comp_right (f : W →ₗ[K] U) (a : V →ₗ[K] W) (ha : ∀ g x, a (ρ g x) = σ g (a x))
    (x : V) : cosetSum N ρ τ (f ∘ₗ a) x = cosetSum N σ τ f (a x) := by
  rw [cosetSum_apply, cosetSum_apply]
  exact Finset.sum_congr rfl fun w _ ↦ congrArg (fun y ↦ τ _ (f y)) (ha _ _)

end Average

/-- **Endomorphisms of trace one**: there is a linear endomorphism `e` of `V` with
`∑_{w ∈ G/N} w e w⁻¹ = 1`. -/
def HasTraceOne {V : Type*} [AddCommGroup V] [Module K V] (ρ : Representation K G V) : Prop :=
  ∃ e : V →ₗ[K] V, ∀ x, cosetSum N ρ ρ e x = x

/-- A representation that is isomorphic to one with an endomorphism of trace one has an endomorphism
of trace one. -/
theorem HasTraceOne.of_equiv {N : Subgroup G} [Fintype (G ⧸ N)] {V W : Type*} [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {ρ : Representation K G V}
    {σ : Representation K G W} (h : HasTraceOne N σ) (a : V →ₗ[K] W) (b : W →ₗ[K] V)
    (ha : ∀ g x, a (ρ g x) = σ g (a x)) (hb : ∀ g x, b (σ g x) = ρ g (b x))
    (hba : ∀ x, b (a x) = x) : HasTraceOne N ρ := by
  obtain ⟨e, he⟩ := h
  refine ⟨b ∘ₗ e ∘ₗ a, fun x ↦ ?_⟩
  rw [cosetSum_comp_left (σ := σ) (e ∘ₗ a) b hb, cosetSum_comp_right (σ := σ) e a ha, he, hba]

/-! ### Projective modules over the group ring -/

section Projective

variable {W : Type*} [Group W] [Fintype W]

/-- The functional that sends an element of a free module with basis `P` over the group ring to the
combination of the basis elements with the coefficients at the unit element. -/
def coefficientOne (P : Type*) [AddCommGroup P] [Module K P] :
    (P →₀ MonoidAlgebra K W) →ₗ[K] P :=
  Finsupp.lsum K fun p ↦ (LinearMap.toSpanSingleton K P p) ∘ₗ
    { toFun := fun r ↦ r.coeff 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- An element of a module over the group ring is recovered from its coefficients at the unit
element. -/
theorem sum_coefficientOne {P : Type*} [AddCommGroup P] [Module K P]
    [Module (MonoidAlgebra K W) P] [IsScalarTower K (MonoidAlgebra K W) P]
    (f : P →₀ MonoidAlgebra K W) :
    ∑ w : W, MonoidAlgebra.single w (1 : K) •
        coefficientOne P (MonoidAlgebra.single w⁻¹ (1 : K) • f) =
      Finsupp.linearCombination (MonoidAlgebra K W) id f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [smul_add, map_add, Finset.sum_add_distrib, hf, hg]
  | single p r =>
    have h₁ (w : W) : coefficientOne P (MonoidAlgebra.single w⁻¹ (1 : K) • Finsupp.single p r) =
        r.coeff w • p := by
      rw [Finsupp.smul_single, coefficientOne, Finsupp.lsum_single]
      change (MonoidAlgebra.single w⁻¹ (1 : K) * r).coeff 1 • p = _
      rw [MonoidAlgebra.coeff_single_mul_apply, inv_inv, mul_one, one_mul]
    have h₂ : ∑ w : W, MonoidAlgebra.single w (r.coeff w) = r := by
      clear h₁
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        conv_rhs => rw [← hx, ← hy]
        simp [Finset.sum_add_distrib, MonoidAlgebra.single_add]
      | single m a =>
        classical
        rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hb
          simp [hb.symm]
        · simp
    rw [Finsupp.linearCombination_single]
    conv_rhs => rw [← h₂]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [h₁, ← smul_one_smul (MonoidAlgebra K W) (r.coeff w) p, ← mul_smul]
    refine congrArg (· • p) ?_
    rw [mul_smul_comm, mul_one, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

variable {N} [N.Normal] {V : Type*} [AddCommGroup V] [Module K V] (ρ : Representation K G V)
  [Representation.IsTrivial (ρ.comp N.subtype)]

/-- **Projective modules**: if `V` is a projective module over the group ring of `G/N`, there is an
endomorphism of trace one. -/
theorem hasTraceOne_of_projective
    (h : Module.Projective (MonoidAlgebra K (G ⧸ N)) (ρ.ofQuotient N).asModule) :
    HasTraceOne N ρ := by
  let P := (ρ.ofQuotient N).asModule
  obtain ⟨s, hs⟩ := Module.projective_def'.1 h
  let e : P →ₗ[K] P := coefficientOne P ∘ₗ s.restrictScalars K
  have hact (w : G ⧸ N) (x : P) :
      MonoidAlgebra.single w (1 : K) • x = (show P from ρ w.out (show V from x)) := by
    refine (Representation.single_smul (ρ.ofQuotient N) (1 : K) w x).trans ?_
    rw [one_smul]
    conv_lhs => rw [← QuotientGroup.out_eq' w]
    rfl
  have hinv (w : G ⧸ N) : ρ w.out⁻¹ = ρ (w⁻¹ : G ⧸ N).out := by
    refine ρ.apply_eq_of_coe_eq N _ _ ?_
    rw [QuotientGroup.mk_inv, QuotientGroup.out_eq', QuotientGroup.out_eq']
  refine ⟨e, fun x ↦ ?_⟩
  refine (cosetSum_apply N ρ ρ (show V →ₗ[K] V from e) x).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun w _ ↦ ?_)
    ((sum_coefficientOne (s (show P from x))).trans (LinearMap.congr_fun hs x))
  refine Eq.trans ?_ (hact w _).symm
  refine congrArg (ρ w.out) (congrArg (coefficientOne P) ?_)
  rw [← map_smul s, hact, hinv]
  rfl

end Projective

/-! ### Complexes -/

/-- A complex `V⁰ → V¹ → ⋯` of representations of `G` on which `N` acts trivially, together with
representations `Hⁿ` and equivariant surjections from the cocycles onto `Hⁿ` whose kernels are the
coboundaries. -/
structure ComplexData (N : Subgroup G) (V H : ℕ → Type*) [∀ n, AddCommGroup (V n)]
    [∀ n, Module K (V n)] [∀ n, AddCommGroup (H n)] [∀ n, Module K (H n)]
    (ρ : ∀ n, Representation K G (V n)) (σ : ∀ n, Representation K G (H n)) where
  trivial : ∀ n, ∀ g ∈ N, ρ n g = 1
  trivial' : ∀ n, ∀ g ∈ N, σ n g = 1
  /-- The coboundary. -/
  d : ∀ n, V n →ₗ[K] V (n + 1)
  d_equivariant : ∀ n g x, d n (ρ n g x) = ρ (n + 1) g (d n x)
  d_d : ∀ n x, d (n + 1) (d n x) = 0
  /-- The class of a cocycle. -/
  cls : ∀ n, LinearMap.ker (d n) →ₗ[K] H n
  cls_equivariant : ∀ n g (x : LinearMap.ker (d n)) (hx : ρ n g x.1 ∈ LinearMap.ker (d n)),
    cls n ⟨_, hx⟩ = σ n g (cls n x)
  cls_surjective : ∀ n, Function.Surjective (cls n)
  cls_zero : ∀ x, cls 0 x = 0 → x = 0
  cls_succ : ∀ n x, cls (n + 1) x = 0 → ∃ c, d n c = x.1
  cls_d : ∀ n c, cls (n + 1) ⟨d n c, d_d n c⟩ = 0

namespace ComplexData

variable {N} {V H : ℕ → Type*} [∀ n, AddCommGroup (V n)]
  [∀ n, Module K (V n)] [∀ n, AddCommGroup (H n)] [∀ n, Module K (H n)]
  {ρ : ∀ n, Representation K G (V n)} {σ : ∀ n, Representation K G (H n)}
  (D : ComplexData N V H ρ σ) (hV : ∀ n, HasTraceOne N (ρ n)) (hH : ∀ n, HasTraceOne N (σ n))

include hH in
/-- There is an equivariant linear map that represents the classes by cocycles. -/
theorem exists_representatives (n : ℕ) : ∃ s : H n →ₗ[K] V n,
    (∀ g v, s (σ n g v) = ρ n g (s v)) ∧
      ∀ v, ∃ hv : s v ∈ LinearMap.ker (D.d n), D.cls n ⟨s v, hv⟩ = v := by
  obtain ⟨e, he⟩ := hH n
  obtain ⟨r, hr⟩ := (D.cls n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (D.cls_surjective n))
  let s₀ : H n →ₗ[K] V n := (LinearMap.ker (D.d n)).subtype ∘ₗ r
  have h₀ (v : H n) : s₀ v ∈ LinearMap.ker (D.d n) := (r v).2
  have h₁ (g : G) (v : H n) : ρ n g (s₀ v) ∈ LinearMap.ker (D.d n) := by
    rw [LinearMap.mem_ker, D.d_equivariant, LinearMap.mem_ker.1 (h₀ v), map_zero]
  refine ⟨cosetSum N (σ n) (ρ n) (s₀ ∘ₗ e),
    cosetSum_equivariant (D.trivial' n) (D.trivial n) _, fun v ↦ ?_⟩
  have h₂ : (∑ w : G ⧸ N, (⟨ρ n w.out (s₀ (e (σ n w.out⁻¹ v))), h₁ _ _⟩ :
      LinearMap.ker (D.d n))).1 = cosetSum N (σ n) (ρ n) (s₀ ∘ₗ e) v := by
    rw [cosetSum_apply, Submodule.coe_sum]
    rfl
  refine ⟨h₂ ▸ Subtype.prop _, ?_⟩
  have h₃ : (⟨cosetSum N (σ n) (ρ n) (s₀ ∘ₗ e) v, h₂ ▸ Subtype.prop _⟩ :
      LinearMap.ker (D.d n)) =
        ∑ w : G ⧸ N, ⟨ρ n w.out (s₀ (e (σ n w.out⁻¹ v))), h₁ _ _⟩ := Subtype.ext h₂.symm
  rw [h₃, map_sum]
  refine Eq.trans ?_ (he v)
  rw [cosetSum_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  refine (D.cls_equivariant n _ (r _) _).trans (congrArg _ ?_)
  exact LinearMap.congr_fun hr _

include hH in
/-- The classes of cocycles extend to an equivariant linear map on `Vⁿ`. -/
theorem exists_extension (n : ℕ) : ∃ c : V n →ₗ[K] H n,
    (∀ g x, c (ρ n g x) = σ n g (c x)) ∧ ∀ x : LinearMap.ker (D.d n), c x.1 = D.cls n x := by
  obtain ⟨e, he⟩ := hH n
  obtain ⟨c₀, hc₀⟩ := LinearMap.exists_extend (D.cls n)
  refine ⟨cosetSum N (ρ n) (σ n) (e ∘ₗ c₀), cosetSum_equivariant (D.trivial n) (D.trivial' n) _,
    fun x ↦ ?_⟩
  refine Eq.trans ?_ (he (D.cls n x))
  rw [cosetSum_apply, cosetSum_apply]
  refine Finset.sum_congr rfl fun w _ ↦ congrArg (σ n w.out) (congrArg e ?_)
  have hx : ρ n w.out⁻¹ x.1 ∈ LinearMap.ker (D.d n) := by
    rw [LinearMap.mem_ker, D.d_equivariant, LinearMap.mem_ker.1 x.2, map_zero]
  exact (LinearMap.congr_fun hc₀ ⟨_, hx⟩).trans (D.cls_equivariant n _ x hx)

include hV in
/-- An equivariant projection onto the cocycles in degree `n` gives equivariant primitives of the
coboundaries in degree `n + 1`. -/
theorem exists_primitives {n : ℕ} (π : V n →ₗ[K] V n) (hπ : ∀ g x, π (ρ n g x) = ρ n g (π x))
    (h₁ : ∀ x, D.d n (π x) = 0) (h₂ : ∀ x, D.d n x = 0 → π x = x) :
    ∃ R : V (n + 1) →ₗ[K] V n, (∀ g x, R (ρ (n + 1) g x) = ρ n g (R x)) ∧
      ∀ x, D.d n (R (D.d n x)) = D.d n x := by
  obtain ⟨e, he⟩ := hV n
  let q : V n →ₗ[K] V n := LinearMap.id - π
  have hq (g : G) (x : V n) : q (ρ n g x) = ρ n g (q x) := by
    change ρ n g x - π (ρ n g x) = ρ n g (x - π x)
    rw [hπ, map_sub]
  have hker : LinearMap.ker (D.d n) ≤ LinearMap.ker q := fun x hx ↦
    sub_eq_zero.2 (h₂ x hx).symm
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    ((LinearMap.ker (D.d n)).liftQ (D.d n) le_rfl)
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let r : V (n + 1) →ₗ[K] V n := (LinearMap.ker (D.d n)).liftQ q hker ∘ₗ l
  have hr : r ∘ₗ D.d n = q := LinearMap.ext fun x ↦
    congrArg ((LinearMap.ker (D.d n)).liftQ q hker)
      (LinearMap.congr_fun hl (Submodule.Quotient.mk x))
  refine ⟨cosetSum N (ρ (n + 1)) (ρ n) (e ∘ₗ r),
    cosetSum_equivariant (D.trivial _) (D.trivial n) _, fun x ↦ ?_⟩
  rw [← cosetSum_comp_right (σ := ρ (n + 1)) (e ∘ₗ r) (D.d n) (D.d_equivariant n),
    LinearMap.comp_assoc, hr, cosetSum_comp_right (σ := ρ n) e q hq, he]
  change D.d n (x - π x) = _
  rw [map_sub, h₁, sub_zero]

include hV hH in
/-- There are equivariant projections of `Vⁿ` onto the cocycles. -/
theorem exists_projection (n : ℕ) : ∃ π : V n →ₗ[K] V n, (∀ g x, π (ρ n g x) = ρ n g (π x)) ∧
    (∀ x, D.d n (π x) = 0) ∧ ∀ x, D.d n x = 0 → π x = x := by
  induction n with
  | zero =>
    obtain ⟨s, hs, hs'⟩ := D.exists_representatives hH 0
    obtain ⟨c, hc, hc'⟩ := D.exists_extension hH 0
    refine ⟨s ∘ₗ c, fun g x ↦ ?_, fun x ↦ (hs' (c x)).choose, fun x hx ↦ ?_⟩
    · rw [LinearMap.comp_apply, hc, hs]
      rfl
    · obtain ⟨h₁, h₂⟩ := hs' (c x)
      have h₃ : D.cls 0 (⟨s (c x), h₁⟩ - ⟨x, hx⟩) = 0 := by
        rw [map_sub, h₂, ← hc' ⟨x, hx⟩, sub_self]
      exact sub_eq_zero.1 (congrArg Subtype.val (D.cls_zero _ h₃))
  | succ n ih =>
    obtain ⟨π, hπ, h₁, h₂⟩ := ih
    obtain ⟨R, hR, hR'⟩ := D.exists_primitives hV π hπ h₁ h₂
    obtain ⟨s, hs, hs'⟩ := D.exists_representatives hH (n + 1)
    obtain ⟨c, hc, hc'⟩ := D.exists_extension hH (n + 1)
    let a : V (n + 1) →ₗ[K] V (n + 1) := s ∘ₗ c
    let b : V (n + 1) →ₗ[K] V (n + 1) := D.d n ∘ₗ R
    have ha (g x) : a (ρ (n + 1) g x) = ρ (n + 1) g (a x) :=
      (congrArg s (hc g x)).trans (hs g _)
    have hb (g x) : b (ρ (n + 1) g x) = ρ (n + 1) g (b x) :=
      (congrArg (D.d n) (hR g x)).trans (D.d_equivariant n g _)
    refine ⟨b + a - b ∘ₗ a, fun g x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · change b _ + a _ - b (a _) = ρ (n + 1) g (b x + a x - b (a x))
      rw [ha, hb, hb, map_sub, map_add]
    · change D.d (n + 1) (b x + a x - b (a x)) = 0
      rw [map_sub, map_add]
      have h₃ (y) : D.d (n + 1) (b y) = 0 := D.d_d n _
      have h₄ : D.d (n + 1) (a x) = 0 := (hs' (c x)).choose
      rw [h₃, h₃, h₄, add_zero, sub_zero]
    · obtain ⟨h₃, h₄⟩ := hs' (c x)
      have h₅ : D.cls (n + 1) (⟨x, hx⟩ - ⟨s (c x), h₃⟩) = 0 := by
        rw [map_sub, h₄, ← hc' ⟨x, hx⟩, sub_self]
      obtain ⟨z, hz⟩ := D.cls_succ n _ h₅
      have h₆ : b (x - a x) = x - a x := by
        have h₇ : D.d n z = x - a x := hz
        rw [← h₇]
        exact hR' z
      change b x + a x - b (a x) = x
      rw [map_sub] at h₆
      rw [add_sub_right_comm, h₆, sub_add_cancel]

include hH in
/-- **Invariant classes are represented by invariant cocycles.** -/
theorem exists_invariant_cocycle {n : ℕ} (v : H n) (hv : ∀ g, σ n g v = v) :
    ∃ (x : V n) (hx : x ∈ LinearMap.ker (D.d n)), (∀ g, ρ n g x = x) ∧ D.cls n ⟨x, hx⟩ = v := by
  obtain ⟨s, hs, hs'⟩ := D.exists_representatives hH n
  obtain ⟨h₁, h₂⟩ := hs' v
  exact ⟨s v, h₁, fun g ↦ by rw [← hs, hv], h₂⟩

include hV hH in
/-- **An invariant coboundary is the coboundary of an invariant element.** -/
theorem exists_invariant_primitive {n : ℕ} (x : V (n + 1)) (hx : ∀ g, ρ (n + 1) g x = x)
    (h : ∃ c, D.d n c = x) : ∃ c, (∀ g, ρ n g c = c) ∧ D.d n c = x := by
  obtain ⟨π, hπ, h₁, h₂⟩ := D.exists_projection hV hH n
  obtain ⟨R, hR, hR'⟩ := D.exists_primitives hV π hπ h₁ h₂
  obtain ⟨c, rfl⟩ := h
  exact ⟨R (D.d n c), fun g ↦ by rw [← hR, hx], hR' c⟩

end ComplexData

end TopComb.FixedPointModules
