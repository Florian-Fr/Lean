module

public import TopComb.TransformationGroups.BundleExercises.ChangeOfGroups
public import TopComb.TransformationGroups.PrincipalBundleMaps
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Connected.PathConnected

/-!
# Path components of the fixed point set of a classifying space

Let `Γ` be a compact Lie group, `G` a Hausdorff topological group and `p : X → B` a universal
`(Γ, G)`-bundle. If `p x` is a fixed point of `Γ`, then `γ x = ρ(γ)⁻¹ x` for a continuous
homomorphism `ρ : Γ → G` (`IsTwistedBundle.exists_homomorphism`), and `ρ` is unique up to
conjugation in `G`.

* `IsTwistedBundle.IsNumerable.exists_isOpen_conjugate`: for a numerable bundle the conjugacy class
  of the homomorphism is locally constant on the fixed point set `B^Γ`;
* `IsTwistedBundle.IsUniversal.joined_iff`: for a universal bundle two fixed points lie in one path
  component of `B^Γ` if and only if the homomorphisms are conjugate;
* `IsTwistedBundle.IsUniversal.exists_fixedComponentsEquiv`: the path components of `B^Γ` correspond
  to the conjugacy classes of continuous homomorphisms `Γ → G`; this is (8.22), Exercise 13, of
  Chapter I of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct

namespace TopComb

open TwistedBundle

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]

/-- Conjugacy of continuous homomorphisms `Γ → G` by elements of `G`. -/
def conjugateHomSetoid (Γ G : Type*) [Group Γ] [Group G] [TopologicalSpace Γ]
    [TopologicalSpace G] : Setoid (Γ →ₜ* G) where
  r ρ σ := ∃ c : G, ∀ γ, σ γ = c * ρ γ * c⁻¹
  iseqv := by
    refine ⟨fun ρ => ⟨1, fun γ => by simp⟩, ?_, ?_⟩
    · rintro ρ σ ⟨c, hc⟩
      exact ⟨c⁻¹, fun γ => by simp [hc, mul_assoc]⟩
    · rintro ρ σ τ ⟨c, hc⟩ ⟨d, hd⟩
      exact ⟨d * c, fun γ => by simp [hc, hd, mul_assoc]⟩

/-- A homomorphism on the whole group as a crossed map for the trivial twist; its graph is
`{(ρ(γ), γ)}`. -/
def homCocycle (ρ : Γ →ₜ* G) [IsTopologicalGroup G] :
    TwistedCocycle (1 : Γ →* MulAut G) (⊤ : Subgroup Γ) where
  toFun a := (ρ a)⁻¹
  continuous := ((map_continuous ρ).comp continuous_subtype_val).inv
  cocycle a b := by
    change (ρ (a * b : Γ))⁻¹ = (ρ b)⁻¹ * (ρ a)⁻¹
    rw [map_mul, mul_inv_rev]

/-- The conjugate `γ ↦ c ρ(γ) c⁻¹` of a continuous homomorphism. -/
def conjugateHom [IsTopologicalGroup G] (c : G) (ρ : Γ →ₜ* G) : Γ →ₜ* G where
  toFun γ := c * ρ γ * c⁻¹
  map_one' := by simp
  map_mul' γ δ := by simp [mul_assoc]
  continuous_toFun := (continuous_const.mul (map_continuous ρ)).mul continuous_const

/-- If the graphs of two homomorphisms `ρ`, `ρ'` fix points of one local object, then `ρ` and `ρ'`
are conjugate. -/
theorem TwistedCocycle.exists_conj_of_smul_eq {Λ : Subgroup Γ}
    (t : TwistedCocycle (1 : Γ →* MulAut G) Λ) {ρ ρ' : Γ →ₜ* G}
    {q q' : (G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ t.graph}
    (hq : ∀ γ, (⟨ρ γ, γ⟩ : G ⋊[(1 : Γ →* MulAut G)] Γ) • q = q)
    (hq' : ∀ γ, (⟨ρ' γ, γ⟩ : G ⋊[(1 : Γ →* MulAut G)] Γ) • q' = q') :
    ∃ c : G, ∀ γ, ρ' γ = c * ρ γ * c⁻¹ := by
  have key (σ : Γ →ₜ* G) (a : G ⋊[(1 : Γ →* MulAut G)] Γ)
      (ha : ∀ γ, (⟨σ γ, γ⟩ : G ⋊[(1 : Γ →* MulAut G)] Γ) • (a : _ ⧸ t.graph) = a) (γ : Γ) :
      ∃ hΛ : a.right⁻¹ * γ * a.right ∈ Λ,
        a.left⁻¹ * σ γ * a.left = (t.toFun ⟨_, hΛ⟩)⁻¹ := by
    have h1 : a⁻¹ * (⟨σ γ, γ⟩ * a) ∈ t.graph := QuotientGroup.eq.1 (ha γ).symm
    have h2 : a⁻¹ * (⟨σ γ, γ⟩ * a) =
        ⟨a.left⁻¹ * σ γ * a.left, a.right⁻¹ * γ * a.right⟩ := by
      rw [mul_assoc, mul_assoc]
      rfl
    rw [h2] at h1
    exact (t.mem_graph_iff _).1 h1
  induction q using QuotientGroup.induction_on with | H a =>
  induction q' using QuotientGroup.induction_on with | H b =>
  have hΛ (γ : Γ) : γ ∈ Λ := by
    obtain ⟨h, -⟩ := key ρ a hq (a.right * γ * a.right⁻¹)
    simpa [mul_assoc] using h
  let T : Γ →* G := MonoidHom.mk' (fun γ => (t.toFun ⟨γ, hΛ γ⟩)⁻¹) fun γ δ => by
    rw [← mul_inv_rev]
    exact congrArg (·⁻¹) (t.cocycle ⟨γ, hΛ γ⟩ ⟨δ, hΛ δ⟩)
  have hT (σ : Γ →ₜ* G) (a : G ⋊[(1 : Γ →* MulAut G)] Γ)
      (ha : ∀ γ, (⟨σ γ, γ⟩ : G ⋊[(1 : Γ →* MulAut G)] Γ) • (a : _ ⧸ t.graph) = a) (γ : Γ) :
      σ γ = a.left * ((T a.right)⁻¹ * T γ * T a.right) * a.left⁻¹ := by
    obtain ⟨h, h'⟩ := key σ a ha γ
    have h3 : a.left⁻¹ * σ γ * a.left = (T a.right)⁻¹ * T γ * T a.right := by
      rw [← map_inv, ← map_mul, ← map_mul]
      exact h'
    rw [← h3]
    group
  refine ⟨b.left * (T b.right)⁻¹ * T a.right * a.left⁻¹, fun γ => ?_⟩
  rw [hT ρ a hq, hT ρ' b hq']
  group

namespace IsTwistedBundle

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] [MulAction Γ X]
  [MulAction Γ B] {p : X → B}

/-- The actions of the structure group and of the acting group commute. -/
theorem smul_smul_comm (h : IsTwistedBundle (1 : Γ →* MulAut G) p) (γ : Γ) (g : G) (x : X) :
    γ • (g • x) = g • (γ • x) :=
  h.twist γ g x

/-- If `γ x = ρ(γ)⁻¹ x`, then the point `c x` belongs to the conjugate homomorphism `c ρ c⁻¹`. -/
theorem smul_eq_of_conj (h : IsTwistedBundle (1 : Γ →* MulAut G) p) {x : X} {ρ σ : Γ →ₜ* G}
    (hρ : ∀ γ : Γ, γ • x = (ρ γ)⁻¹ • x) {c : G} (hc : ∀ γ, σ γ = c * ρ γ * c⁻¹) (γ : Γ) :
    γ • (c • x) = (σ γ)⁻¹ • (c • x) := by
  rw [h.smul_smul_comm, hρ, hc, smul_smul, smul_smul]
  congr 1
  group

/-- If `x` and `c x` belong to `ρ` and `σ`, then `σ = c ρ c⁻¹`. -/
theorem conj_of_smul_eq (h : IsTwistedBundle (1 : Γ →* MulAut G) p) {x : X} {ρ σ : Γ →ₜ* G}
    (hρ : ∀ γ : Γ, γ • x = (ρ γ)⁻¹ • x) {c : G} (hσ : ∀ γ : Γ, γ • (c • x) = (σ γ)⁻¹ • (c • x))
    (γ : Γ) : σ γ = c * ρ γ * c⁻¹ := by
  have h1 := hσ γ
  rw [h.smul_smul_comm, hρ, smul_smul, smul_smul, ← inv_smul_eq_iff, smul_smul] at h1
  have h2 := h.principal.eq_one_of_smul_eq h1
  have h3 : c * (ρ γ)⁻¹ = (σ γ)⁻¹ * c := (inv_mul_eq_one.1 h2).symm
  rw [eq_mul_inv_iff_mul_eq, ← mul_right_inj (σ γ)⁻¹, inv_mul_cancel_left, ← mul_assoc, ← h3,
    inv_mul_cancel_right]

/-- A point `x` belongs to the homomorphism `ρ` if and only if the graph of `ρ` fixes `x`. -/
theorem graph_smul_eq (h : IsTwistedBundle (1 : Γ →* MulAut G) p) {x : X} {ρ : Γ →ₜ* G}
    (hρ : ∀ γ : Γ, γ • x = (ρ γ)⁻¹ • x) (γ : Γ) : letI := h.action
    (⟨ρ γ, γ⟩ : G ⋊[(1 : Γ →* MulAut G)] Γ) • x = x := by
  change ρ γ • (γ • x) = x
  rw [hρ, smul_inv_smul]

/-- **The conjugacy class is locally constant.** Let `p : X → B` be a numerable `(Γ, G)`-bundle and
`b` a point of `B`. There is a neighbourhood `V` of `b` such that all homomorphisms which belong to
points over `V` are conjugate. -/
theorem IsNumerable.exists_isOpen_conjugate [IsTopologicalGroup G]
    {h : IsTwistedBundle (1 : Γ →* MulAut G) p}
    (hn : h.IsNumerable) (b : B) : ∃ V : Set B, IsOpen V ∧ b ∈ V ∧
      ∀ (x y : X), p x ∈ V → p y ∈ V → ∀ ρ σ : Γ →ₜ* G, (∀ γ : Γ, γ • x = (ρ γ)⁻¹ • x) →
        (∀ γ : Γ, γ • y = (σ γ)⁻¹ • y) → ∃ c : G, ∀ γ, σ γ = c * ρ γ * c⁻¹ := by
  let := h.action
  obtain ⟨π, hπ, hF⟩ := hn
  obtain ⟨n, hn⟩ : ∃ n, 0 < π n b := by
    by_contra! hc
    have h1 := π.sum_eq_one (mem_univ b)
    rw [finsum_eq_zero_of_forall_eq_zero fun n => le_antisymm (hc n) (π.nonneg n b)] at h1
    exact zero_ne_one h1
  obtain ⟨F, hF⟩ := hF n
  obtain ⟨x₀, rfl⟩ := h.principal.surjective b
  let U : Set X := {x | 0 < π n (p x)}
  have hU : IsOpen U :=
    isOpen_lt continuous_const ((π n).continuous.comp h.principal.continuous_proj)
  let W : Set U := (fun x => (F x).1) ⁻¹' {(F ⟨x₀, hn⟩).1}
  have hW : IsOpen W :=
    (isOpen_sigma_fst_preimage {(F ⟨x₀, hn⟩).1}).preimage F.continuous
  refine ⟨p '' (Subtype.val '' W), h.principal.isOpenQuotientMap.isOpenMap _
    (hU.isOpenMap_subtype_val _ hW), ⟨x₀, ⟨⟨x₀, hn⟩, rfl, rfl⟩, rfl⟩, ?_⟩
  -- every point over the neighbourhood is a translate of a point of `W`
  have key (x : X) (hx : p x ∈ p '' (Subtype.val '' W)) (ρ : Γ →ₜ* G)
      (hρ : ∀ γ : Γ, γ • x = (ρ γ)⁻¹ • x) :
      ∃ (ρ' : Γ →ₜ* G) (q : (G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ (F ⟨x₀, hn⟩).1.t.graph),
        (∃ c : G, ∀ γ, ρ' γ = c * ρ γ * c⁻¹) ∧
          ∀ γ, (⟨ρ' γ, γ⟩ : G ⋊[(1 : Γ →* MulAut G)] Γ) • q = q := by
    obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hx
    obtain ⟨c, hc⟩ := h.principal.exists_smul_eq hzx.symm
    have h1 := h.smul_eq_of_conj hρ (σ := conjugateHom c ρ) (c := c) fun _ => rfl
    rw [hc] at h1
    have h2 (γ : Γ) : F z = (⟨conjugateHom c ρ γ, γ⟩ : G ⋊[(1 : Γ →* MulAut G)] Γ) • F z := by
      have h3 := h.graph_smul_eq h1 γ
      have h4 : 0 < π n (p ((⟨conjugateHom c ρ γ, γ⟩ : G ⋊[(1 : Γ →* MulAut G)] Γ) • z.1)) := by
        rw [h3]
        exact z.2
      exact (congrArg F (Subtype.ext h3.symm : z = ⟨_, h4⟩)).trans (hF _ z h4)
    have hz' : (F z).1 = (F ⟨x₀, hn⟩).1 := hz
    generalize F z = w at h2 hz'
    obtain ⟨i, q⟩ := w
    obtain rfl : i = (F ⟨x₀, hn⟩).1 := hz'
    exact ⟨conjugateHom c ρ, q, ⟨c, fun _ => rfl⟩, fun γ =>
      (eq_of_heq (Sigma.mk.inj (h2 γ)).2).symm⟩
  intro x y hx hy ρ σ hρ hσ
  obtain ⟨ρ', q, h1, hq⟩ := key x hx ρ hρ
  obtain ⟨σ', q', h2, hq'⟩ := key y hy σ hσ
  have h3 : (conjugateHomSetoid Γ G).r ρ' σ' :=
    (F ⟨x₀, hn⟩).1.t.exists_conj_of_smul_eq hq hq'
  exact (conjugateHomSetoid Γ G).trans' ((conjugateHomSetoid Γ G).trans' h1 h3)
    ((conjugateHomSetoid Γ G).symm' h2)

variable [IsTopologicalGroup G]

/-- **The homomorphism of a point over a fixed point.** If `p x` is fixed by `Γ`, there is a
continuous homomorphism `ρ : Γ → G` with `γ x = ρ(γ)⁻¹ x`. -/
theorem exists_homomorphism (h : IsTwistedBundle (1 : Γ →* MulAut G) p) {x : X}
    (hx : ∀ γ : Γ, γ • p x = p x) : ∃ ρ : Γ →ₜ* G, ∀ γ : Γ, γ • x = (ρ γ)⁻¹ • x := by
  have := h.continuous_total
  have hex (γ : Γ) : ∃ g : G, g • x = γ • x :=
    h.principal.exists_smul_eq (((h.proj_smul γ x).trans (hx γ)).symm)
  let t (γ : Γ) : G := translationFunction (⟨(x, γ • x), hex γ⟩ : translationDomain G X)
  have ht (γ : Γ) : t γ • x = γ • x :=
    translationFunction_smul (⟨(x, γ • x), hex γ⟩ : translationDomain G X)
  have htc : Continuous t := h.principal.continuous_translationFunction.comp
    ((continuous_const.prodMk (continuous_id.smul continuous_const)).subtype_mk _)
  have hmul (γ δ : Γ) : t (γ * δ) = t δ * t γ := by
    have h1 : t (γ * δ) • x = (t δ * t γ) • x := by
      rw [ht, mul_smul, mul_smul, ht, ← h.smul_smul_comm, ht]
    rw [← inv_smul_eq_iff, smul_smul] at h1
    exact (inv_mul_eq_one.1 (h.principal.eq_one_of_smul_eq h1)).symm
  refine ⟨{ MonoidHom.mk' (fun γ => (t γ)⁻¹) fun γ δ => by rw [hmul, mul_inv_rev] with
    continuous_toFun := htc.inv }, fun γ => ?_⟩
  change γ • x = (t γ)⁻¹⁻¹ • x
  rw [inv_inv, ht]

/-- For a numerable bundle there is a locally constant function on the fixed point set `B^Γ` which
sends `p x` to the conjugacy class of the homomorphism of `x`. -/
theorem IsNumerable.exists_isLocallyConstant {h : IsTwistedBundle (1 : Γ →* MulAut G) p}
    (hn : h.IsNumerable) :
    ∃ f : {b : B // ∀ γ : Γ, γ • b = b} → Quotient (conjugateHomSetoid Γ G), IsLocallyConstant f ∧
      ∀ (x : X) (hx : ∀ γ : Γ, γ • p x = p x) (ρ : Γ →ₜ* G), (∀ γ : Γ, γ • x = (ρ γ)⁻¹ • x) →
        f ⟨p x, hx⟩ = Quotient.mk _ ρ := by
  choose s hs using h.principal.surjective
  have hs' (b : {b : B // ∀ γ : Γ, γ • b = b}) (γ : Γ) : γ • p (s b.1) = p (s b.1) := by
    rw [hs, b.2]
  choose r hr using fun b => h.exists_homomorphism (hs' b)
  refine ⟨fun b => Quotient.mk _ (r b), ?_, fun x hx ρ hρ => ?_⟩
  · refine (IsLocallyConstant.iff_exists_open _).2 fun b => ?_
    obtain ⟨V, hV, hb, h1⟩ := hn.exists_isOpen_conjugate b.1
    refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hb, fun b' hb' => ?_⟩
    exact Quotient.sound (s := conjugateHomSetoid Γ G)
      (h1 _ _ (by rwa [hs]) (by rwa [hs]) _ _ (hr b') (hr b))
  · obtain ⟨V, -, hb, h1⟩ := hn.exists_isOpen_conjugate (p x)
    exact Quotient.sound (s := conjugateHomSetoid Γ G)
      (h1 _ _ (by rwa [hs]) hb _ _ (hr ⟨p x, hx⟩) hρ)

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space G]

namespace IsUniversal

variable {h : IsTwistedBundle (1 : Γ →* MulAut G) p}

/-- The total space of a universal bundle is contractible with respect to the graph of `ρ`: there is
a point which belongs to `ρ`, and any two such points are joined by a path of such points. -/
theorem exists_path_of_homomorphism (hu : h.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (ρ : Γ →ₜ* G) :
    ∃ y : {x : X // ∀ γ : Γ, γ • x = (ρ γ)⁻¹ • x}, ∀ x, Joined x y := by
  have hH := graph_mem hΓ (continuous_trivialTwist Γ G) (Λ := ⊤) isClosed_univ (homCocycle ρ)
  let := h.action
  have hmem (γ : Γ) : (⟨ρ γ, γ⟩ : G ⋊[(1 : Γ →* MulAut G)] Γ) ∈ (homCocycle ρ).graph :=
    ((homCocycle ρ).mem_graph_iff _).2 ⟨Subgroup.mem_top γ, (inv_inv (ρ γ)).symm⟩
  have hfix {x : X} (hx : ∀ a ∈ (homCocycle ρ).graph, a • x = x) (γ : Γ) :
      γ • x = (ρ γ)⁻¹ • x := eq_inv_smul_iff.2 (hx _ (hmem γ))
  have hfix' {x : X} (hx : ∀ γ : Γ, γ • x = (ρ γ)⁻¹ • x) :
      ∀ a ∈ (homCocycle ρ).graph, a • x = x := by
    intro a ha
    obtain ⟨_, h1⟩ := ((homCocycle ρ).mem_graph_iff a).1 ha
    have h2 : a.left = ρ a.right := h1.trans (inv_inv _)
    change a.left • (a.right • x) = x
    rw [h2, hx, smul_inv_smul]
  obtain ⟨y₀, k, hk, hk0, hk1⟩ := hu.subgroupContractible hH
  have hy (a) (ha : a ∈ (homCocycle ρ).graph) : a • y₀ = y₀ := by
    rw [← hk1 y₀, ← hk 1 a ha, hk1, hk1]
  refine ⟨⟨y₀, hfix hy⟩, fun x => ⟨⟨⟨fun t => ⟨k (t, x.1), hfix fun a ha => ?_⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · rw [← hk t a ha, hfix' x.2 a ha]
  · exact (k.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  · exact Subtype.ext (hk0 x.1)
  · exact Subtype.ext (hk1 x.1)

/-- **Components of the fixed point set of a classifying space.** Let `x` and `y` be points over
fixed points of `Γ`, with homomorphisms `ρ` and `σ`. Then `p x` and `p y` lie in one path component
of `B^Γ` if and only if `ρ` and `σ` are conjugate. -/
theorem joined_iff (hu : h.IsUniversal) (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    {x y : X} (hx : ∀ γ : Γ, γ • p x = p x)
    (hy : ∀ γ : Γ, γ • p y = p y) {ρ σ : Γ →ₜ* G} (hρ : ∀ γ : Γ, γ • x = (ρ γ)⁻¹ • x)
    (hσ : ∀ γ : Γ, γ • y = (σ γ)⁻¹ • y) :
    Joined (⟨p x, hx⟩ : {b : B // ∀ γ : Γ, γ • b = b}) ⟨p y, hy⟩ ↔
      ∃ c : G, ∀ γ, σ γ = c * ρ γ * c⁻¹ := by
  constructor
  · rintro ⟨P⟩
    obtain ⟨f, hf, h1⟩ := hu.isNumerable.exists_isLocallyConstant
    have h2 := (hf.comp_continuous P.continuous).apply_eq_of_isPreconnected
      isPreconnected_univ (mem_univ 0) (mem_univ 1)
    change f (P 0) = f (P 1) at h2
    rw [P.source, P.target, h1 x hx ρ hρ, h1 y hy σ hσ] at h2
    exact Quotient.exact (s := conjugateHomSetoid Γ G) h2
  · rintro ⟨c, hc⟩
    obtain ⟨z, hz⟩ := hu.exists_path_of_homomorphism hΓ σ
    have h1 : Joined (⟨c • x, h.smul_eq_of_conj hρ hc⟩ : {x : X // ∀ γ : Γ, γ • x = (σ γ)⁻¹ • x})
        ⟨y, hσ⟩ := (hz _).trans (hz _).symm
    let q : {x : X // ∀ γ : Γ, γ • x = (σ γ)⁻¹ • x} → {b : B // ∀ γ : Γ, γ • b = b} :=
      fun x => ⟨p x.1, fun γ => by rw [← h.proj_smul, x.2, h.principal.proj_smul]⟩
    have hq : Continuous q :=
      (h.principal.continuous_proj.comp continuous_subtype_val).subtype_mk _
    have h2 := h1.map hq
    have h3 : q ⟨c • x, h.smul_eq_of_conj hρ hc⟩ = ⟨p x, hx⟩ :=
      Subtype.ext (h.principal.proj_smul c x)
    exact h3 ▸ h2

/-- **The path components of `B(Γ, G)^Γ`** (tom Dieck, *Transformation Groups*, (8.22),
Exercise 13) correspond to the conjugacy classes of continuous homomorphisms `Γ → G`. The component
of `p x` corresponds to the class of the homomorphism `ρ` with `γ x = ρ(γ)⁻¹ x`. -/
theorem exists_fixedComponentsEquiv (hu : h.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) :
    ∃ Φ : ZerothHomotopy {b : B // ∀ γ : Γ, γ • b = b} ≃ Quotient (conjugateHomSetoid Γ G),
      ∀ (x : X) (hx : ∀ γ : Γ, γ • p x = p x) (ρ : Γ →ₜ* G), (∀ γ : Γ, γ • x = (ρ γ)⁻¹ • x) →
        Φ (Quotient.mk _ ⟨p x, hx⟩) = Quotient.mk _ ρ := by
  obtain ⟨f, -, hf⟩ := hu.isNumerable.exists_isLocallyConstant
  have key (b b' : {b : B // ∀ γ : Γ, γ • b = b}) : Joined b b' ↔ f b = f b' := by
    obtain ⟨b, hb⟩ := b
    obtain ⟨b', hb'⟩ := b'
    obtain ⟨x, rfl⟩ := h.principal.surjective b
    obtain ⟨y, rfl⟩ := h.principal.surjective b'
    obtain ⟨ρ, hρ⟩ := h.exists_homomorphism hb
    obtain ⟨σ, hσ⟩ := h.exists_homomorphism hb'
    rw [hf x hb ρ hρ, hf y hb' σ hσ, hu.joined_iff hΓ hb hb' hρ hσ]
    exact (Quotient.eq (r := conjugateHomSetoid Γ G)).symm
  let k : ZerothHomotopy {b : B // ∀ γ : Γ, γ • b = b} → Quotient (conjugateHomSetoid Γ G) :=
    Quotient.lift f fun b b' hb => (key b b').1 hb
  refine ⟨Equiv.ofBijective k ⟨?_, ?_⟩, hf⟩
  · rintro ⟨b⟩ ⟨b'⟩ hb
    exact Quotient.sound ((key b b').2 hb)
  · rintro ⟨ρ⟩
    obtain ⟨x, -⟩ := hu.exists_path_of_homomorphism hΓ ρ
    exact ⟨Quotient.mk _ ⟨p x.1, fun γ => by
      rw [← h.proj_smul, x.2, h.principal.proj_smul]⟩, hf x.1 _ ρ x.2⟩

end IsUniversal

end IsTwistedBundle

end TopComb
