module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TopComb.ConfigurationCells.MayerVietoris
public import TopComb.ConfigurationRestriction.EpicycleMap
public import TopComb.ConfigurationRestriction.LeadingMonomials

/-!
# Injectivity of the map of the iterated spaces and the kernel of the restriction

Let `d = k + 1 ≥ 2` and let `ρ_m : Pe(ℝ^d, 2^m)/𝒮_m → F(ℝ^d, 2^m)/𝔖_{2^m}` be the map given by the
Ptolemaic epicycles. Let `K_{m+1}` be the kernel of the restriction
`H*(F(ℝ^d, 2^{m+1})/𝔖) → H*(F(ℝ^d, 2^m)/𝔖 × F(ℝ^d, 2^m)/𝔖)` along the map `μ_s` that places two
configurations in disjoint balls.

* `configurationMonomial_mem`: the products `∏ w_{2^{m+1} - 2^j}(ξ)^{e_j}` with `e_0 ≥ 1` lie in
  `K_{m+1}`;
* `linearIndependent_configurationMonomial`: the products with `∑ e_j ≤ k` are linearly independent,
  and so are their images under `ρ_{m+1}^*`;
* `choose_le_finrank_ker`: hence `dim K_{m+1} ≥ C(m + k, m + 1)`;
* `pull_orbitSphereEpicycles_injective_of_finrank_le`: **if `dim K_{m+1} ≤ C(m + k, m + 1)` for all
  `m`, then `ρ_m` is injective in mod-2 cohomology for all `m`**, by induction on `m`. This is a
  criterion with an explicit numerical premise; with `M = m + 1` the number is `C(M + d - 2, M)`.

This is the argument for Theorem 4.1 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350,
apart from the computation of the dimension of the kernel.
-/

@[expose] public section

noncomputable section

open Module Topology
open TopComb.Examples TopComb.Height TopComb.RegularMaps TopComb.ProjectionBundle
open TopComb.WreathSquare TopComb.WreathTower
open TopComb.Postnikov (pull pull_comp pull_id)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Configuration

namespace TopComb.ConfigurationRestriction

/-! ### Exponent vectors -/

/-- The vectors of `m + 2` natural numbers with sum `n`. -/
abbrev ExponentVector (m n : ℕ) : Type := {f : Fin (m + 2) → ℕ // ∑ i, f i = n}

instance (m n : ℕ) : Fintype (ExponentVector m n) :=
  .ofEquiv _ (Sym.equivNatSumOfFintype (Fin (m + 2)) n)

theorem card_exponentVector (m k : ℕ) :
    Fintype.card (ExponentVector m k) = (m + (k + 1)).choose (m + 1) := by
  rw [← Fintype.card_congr (Sym.equivNatSumOfFintype (Fin (m + 2)) k), Sym.card_sym_eq_choose,
    Fintype.card_fin, show m + 2 + k - 1 = m + (k + 1) by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- The exponent vector `(f_1 + 1, f_2, …, f_{m+1})`. -/
def ExponentVector.exponent {m n : ℕ} (f : ExponentVector m n) : Fin (m + 1) → ℕ :=
  Fin.tail f.1 + Pi.single 0 1

theorem ExponentVector.exponent_zero {m n : ℕ} (f : ExponentVector m n) : f.exponent 0 ≠ 0 := by
  simp [exponent]

theorem ExponentVector.sum_exponent {m n : ℕ} (f : ExponentVector m n) :
    ∑ i, f.exponent i ≤ n + 1 := by
  have h := f.2
  rw [Fin.sum_univ_succ] at h
  simp only [exponent, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true, Fin.tail]
  omega

theorem ExponentVector.exponent_injective {m n : ℕ} :
    Function.Injective (exponent (m := m) (n := n)) := fun f g h ↦ by
  have h1 : Fin.tail f.1 = Fin.tail g.1 := add_right_cancel h
  refine Subtype.ext (funext fun i ↦ Fin.cases ?_ (fun i ↦ congrFun h1 i) i)
  have h2 := (Fin.sum_univ_succ f.1).symm.trans
    ((f.2.trans g.2.symm).trans (Fin.sum_univ_succ g.1))
  have h3 : ∑ i : Fin (m + 1), f.1 i.succ = ∑ i : Fin (m + 1), g.1 i.succ :=
    Finset.sum_congr rfl fun i _ ↦ congrFun h1 i
  rw [h3] at h2
  exact Nat.add_right_cancel h2

/-! ### Finite dimension -/

/-- If the groups `Hⁱ(X; 𝔽₂)` have finite dimension and vanish for `i > n`, then the cohomology ring
has finite dimension. -/
theorem finite_hRing {X : Type} [TopologicalSpace X] (hX : ∀ i, Module.Finite F (H X i)) {n : ℕ}
    (hn : ∀ i, n < i → Subsingleton (H X i)) : Module.Finite F (HRing X) := by
  let φ : (∀ i : Fin (n + 1), H X i) →ₗ[F] HRing X :=
    ∑ i : Fin (n + 1), (cls (i : ℕ)).comp (LinearMap.proj i)
  refine Module.Finite.of_surjective φ fun x ↦ ⟨fun i ↦ x i, DFinsupp.ext fun j ↦ ?_⟩
  have h1 : φ (fun i ↦ x i) = ∑ i : Fin (n + 1), cls (i : ℕ) (x i) := by
    simp only [φ, LinearMap.sum_apply]
    rfl
  rw [h1]
  refine (DFinsupp.finsetSum_apply _ _ _).trans ?_
  by_cases hj : j < n + 1
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin (n + 1))]
    · exact cls_apply_same _ _
    · exact fun i _ h ↦ cls_apply_ne (fun h' ↦ h (Fin.ext h'.symm)) _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have := hn j (by omega)
    exact Subsingleton.elim _ _

theorem finite_hRing_unordered (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Module.Finite F (HRing (UnorderedEuclidean d n)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  exact finite_hRing (ConfigurationCells.finite_unordered d N) (n := N * (d - 1)) fun i hi ↦
    ConfigurationCells.subsingleton_unordered hi

/-! ### The products of classes over the configuration space -/

variable {ε : ℝ} {k : ℕ}

variable (k) in
/-- The product `∏ w_{2^m - 2^j}(ξ)^{e_j}` in `H*(F(ℝ^d, 2^m)/𝔖; 𝔽₂)`, `d = k + 1`. -/
def configurationMonomial {m : ℕ} (e : Fin m → ℕ) : HRing (UnorderedEuclidean (k + 1) (2 ^ m)) :=
  ∏ j : Fin m, cls (2 ^ m - 2 ^ (j : ℕ))
    ((hasRank_configurationBundle (k + 1) (2 ^ m)).sw (2 ^ m - 2 ^ (j : ℕ))) ^ e j

theorem pullRing_configurationMonomial (h0 : 0 < ε) (h1 : ε < 1 / 3) {m : ℕ} (e : Fin m → ℕ) :
    pullRing (orbitSphereEpicycles k h0 h1 m) (configurationMonomial k e) = swMonomial k e := by
  rw [configurationMonomial, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [map_pow, pullRing_cls, pull_orbitSphereEpicycles_sw]
    rfl

/-- **The products with `e_0 ≥ 1` lie in the kernel of the restriction.** -/
theorem configurationMonomial_mem (m : ℕ) (s : Sphere k) {e : Fin (m + 1) → ℕ} (he : e 0 ≠ 0) :
    configurationMonomial k e ∈ LinearMap.ker (pullLinear (halfMap k m s)) := by
  rw [LinearMap.mem_ker, pullLinear_apply, configurationMonomial, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
  have h : pullRing (halfMap k m s) (cls (2 ^ (m + 1) - 2 ^ ((0 : Fin (m + 1)) : ℕ))
      ((hasRank_configurationBundle (k + 1) (2 ^ (m + 1))).sw
        (2 ^ (m + 1) - 2 ^ ((0 : Fin (m + 1)) : ℕ)))) = 0 := by
    rw [pullRing_cls]
    exact (congrArg _ (pull_halfMap_sw m s)).trans (map_zero _)
  rw [map_pow, h, zero_pow he]

/-- The products with `∑ e_j ≤ k` have linearly independent images under `ρ_m^*`. -/
theorem linearIndependent_pullRing_configurationMonomial (hk : 1 ≤ k) (h0 : 0 < ε) (h1 : ε < 1 / 3)
    (m : ℕ) : LinearIndependent F (pullLinear (orbitSphereEpicycles k h0 h1 m) ∘
      fun e : {e : Fin m → ℕ // ∑ i, e i ≤ k} ↦ configurationMonomial k e.1) := by
  have h : (pullLinear (orbitSphereEpicycles k h0 h1 m) ∘
      fun e : {e : Fin m → ℕ // ∑ i, e i ≤ k} ↦ configurationMonomial k e.1) =
        fun e ↦ swMonomial k e.1 := funext fun e ↦ pullRing_configurationMonomial h0 h1 e.1
  rw [h]
  exact linearIndependent_swMonomial hk m

/-- **Independence over the configuration space**: the products `∏ w_{2^m - 2^j}(ξ)^{e_j}` with
`∑ e_j ≤ d - 1 = k` are linearly independent in `H*(F(ℝ^d, 2^m)/𝔖_{2^m}; 𝔽₂)`. -/
theorem linearIndependent_configurationMonomial (hk : 1 ≤ k) (m : ℕ) :
    LinearIndependent F fun e : {e : Fin m → ℕ // ∑ i, e i ≤ k} ↦ configurationMonomial k e.1 :=
  .of_comp _ (linearIndependent_pullRing_configurationMonomial hk (ε := 1 / 4) (by norm_num)
    (by norm_num) m)

/-- The products in the kernel, for the exponent vectors with `e_0 ≥ 1` and `∑ e_j ≤ k`. -/
def kernelMonomial (m : ℕ) (s : Sphere k) (f : ExponentVector m (k - 1)) :
    LinearMap.ker (pullLinear (halfMap k m s)) :=
  ⟨configurationMonomial k f.exponent, configurationMonomial_mem m s f.exponent_zero⟩

theorem linearIndependent_pullRing_kernelMonomial (hk : 1 ≤ k) (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ)
    (s : Sphere k) : LinearIndependent F (((pullLinear (orbitSphereEpicycles k h0 h1 (m + 1))).comp
      (LinearMap.ker (pullLinear (halfMap k m s))).subtype) ∘ kernelMonomial m s) := by
  let φ : ExponentVector m (k - 1) → {e : Fin (m + 1) → ℕ // ∑ i, e i ≤ k} := fun f ↦
    ⟨f.exponent, f.sum_exponent.trans (by omega)⟩
  exact (linearIndependent_pullRing_configurationMonomial hk h0 h1 (m + 1)).comp φ fun f g h ↦
    ExponentVector.exponent_injective (congrArg Subtype.val h)

instance finite_ker (m : ℕ) (s : Sphere k) :
    Module.Finite F (LinearMap.ker (pullLinear (halfMap k m s))) := by
  have := finite_hRing_unordered (k + 1) (Nat.one_le_two_pow (n := m + 1))
  infer_instance

/-- **The kernel of the restriction has dimension at least `C(m + k, m + 1)`.** -/
theorem choose_le_finrank_ker (hk : 1 ≤ k) (m : ℕ) (s : Sphere k) :
    (m + k).choose (m + 1) ≤ finrank F (LinearMap.ker (pullLinear (halfMap k m s))) := by
  have h := (LinearIndependent.of_comp _ (linearIndependent_pullRing_kernelMonomial hk
    (ε := 1 / 4) (by norm_num) (by norm_num) m s)).fintype_card_le_finrank
  rwa [card_exponentVector, Nat.sub_add_cancel hk] at h

/-! ### The induction -/

instance pathConnectedSpace_unordered_one (d : ℕ) :
    PathConnectedSpace (UnorderedEuclidean d 1) := by
  let f : Vec d → UnorderedEuclidean d 1 := fun x ↦
    proj d 1 ⟨fun _ ↦ x, Function.injective_of_subsingleton _⟩
  have hf : Continuous f := (proj d 1).continuous.comp
    ((continuous_pi fun _ ↦ continuous_id).subtype_mk _)
  have hs : Function.Surjective f := fun z ↦ by
    obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj d 1).surjective z
    exact ⟨p.1 0, congrArg (proj d 1) (Subtype.ext (funext fun i ↦
      congrArg p.1 (Subsingleton.elim 0 i)))⟩
  exact hs.pathConnectedSpace hf

theorem pull_orbitSphereEpicycles_zero_injective (h0 : 0 < ε) (h1 : ε < 1 / 3) (i : ℕ) :
    Function.Injective (pull (orbitSphereEpicycles k h0 h1 0) R i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : PathConnectedSpace (UnorderedEuclidean (k + 1) (2 ^ 0)) :=
      pathConnectedSpace_unordered_one (k + 1)
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    refine (ConfigurationCells.valueEquiv (orbitSphereEpicycles k h0 h1 0 default)).injective ?_
    change ConfigurationCells.value _ x = ConfigurationCells.value _ 0
    rw [← ConfigurationCells.value_pull, hx, map_zero, map_zero]
  · have : Subsingleton (H (UnorderedEuclidean (k + 1) (2 ^ 0)) i) :=
      ConfigurationCells.subsingleton_unordered (N := 0) (by omega)
    exact Function.injective_of_subsingleton _

/-- The restriction of `ρ_{m+1}^*` to the kernel `K_{m+1}` is injective, if the dimension of
`K_{m+1}` is at most `C(m + k, m + 1)`. -/
theorem injective_on_ker_of_finrank_le (hk : 1 ≤ k) (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ)
    (s : Sphere k) (hK : finrank F (LinearMap.ker (pullLinear (halfMap k m s))) ≤
      (m + k).choose (m + 1)) :
    Function.Injective ((pullLinear (orbitSphereEpicycles k h0 h1 (m + 1))).comp
      (LinearMap.ker (pullLinear (halfMap k m s))).subtype) := by
  have h := linearIndependent_pullRing_kernelMonomial hk h0 h1 m s
  have h2 := h.of_comp _
  have hcard : Fintype.card (ExponentVector m (k - 1)) = (m + k).choose (m + 1) := by
    rw [card_exponentVector, Nat.sub_add_cancel hk]
  have hspan := h2.span_eq_top_of_card_eq_finrank' (hcard.trans
    (le_antisymm (choose_le_finrank_ker hk m s) hK))
  exact injective_of_linearIndependent_basis _ (.mk h2 hspan.ge) (by rwa [Basis.coe_mk])

/-- **A criterion for injectivity.** Let `d = k + 1 ≥ 2`, let `s` be a unit vector and suppose that
for all `m` the kernel of the restriction of `H*(F(ℝ^d, 2^{m+1})/𝔖_{2^{m+1}}; 𝔽₂)` along `μ_s` has
dimension at most `C(m + k, m + 1)`. Then `ρ_m` is injective in mod-2 cohomology for all `m`. -/
theorem pull_orbitSphereEpicycles_injective_of_finrank_le (hk : 1 ≤ k) (h0 : 0 < ε) (h1 : ε < 1 / 3)
    (s : Sphere k) (hK : ∀ m, finrank F (LinearMap.ker (pullLinear (halfMap k m s))) ≤
      (m + k).choose (m + 1)) (m i : ℕ) :
    Function.Injective (pull (orbitSphereEpicycles k h0 h1 m) R i) := by
  induction m generalizing i with
  | zero => exact pull_orbitSphereEpicycles_zero_injective h0 h1 i
  | succ m ih =>
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have h2 := pull_halfMap_eq_zero h0 h1 m (fun p _ ↦ ih p) hx s
    let y : LinearMap.ker (pullLinear (halfMap k m s)) := ⟨cls i x, by
      rw [LinearMap.mem_ker, pullLinear_apply, pullRing_cls, h2, map_zero]⟩
    have h3 : y = 0 := (injective_iff_map_eq_zero _).1
      (injective_on_ker_of_finrank_le hk h0 h1 m s (hK m)) y (by
        change pullRing _ (cls i x) = 0
        rw [pullRing_cls, hx, map_zero])
    exact cls_injective i ((congrArg Subtype.val h3).trans (map_zero _).symm)

end TopComb.ConfigurationRestriction
