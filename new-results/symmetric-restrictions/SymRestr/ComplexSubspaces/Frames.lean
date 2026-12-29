module

public import SymRestr.ComplexSubspaces.Forms
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The restriction of a tuple of forms to the span of a frame

Let `f = (f₁, …, f_m)` be a tuple of complex forms on `ℂⁿ`. For vectors `z₁, …, z_k` let `Γ(z)` be
the tuple of the forms `t ↦ f_i(∑_j t_j z_j)` in `k` variables. If the `z_j` are a basis of `V`,
then `f|_V = 0` if and only if `Γ(z) = 0`.

* `SymRestr.zeroSubspaces f k`: the set of the subspaces `V` of dimension `k` with `f|_V = 0`;
* `SymRestr.IsRegularTuple f k`: all these subspaces are nondegenerate, that is, for every such `V`
  the linear map `h ↦ (y ↦ Df(y)(h y))` on `Hom(V, ℂⁿ/V)` is injective;
* `SymRestr.isOpen_dense_isRegularTuple`: if `k(n-k)` is the number of the coefficients of `Γ(z)`,
  this holds for an open dense set of tuples `f`;
* `SymRestr.countable_zeroSubspaces`: for such an `f` the set of the subspaces `V` is countable.
-/

@[expose] public section

noncomputable section

open Module Topology Set

namespace SymRestr

variable {n k m : ℕ} {d : Fin m → ℕ}

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)

/-- The set of the `k`-dimensional complex subspaces of `ℂⁿ` on which the forms `f₁, …, f_m`
vanish. -/
def zeroSubspaces (f : ∀ i, CForm n (d i)) (k : ℕ) : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n))) :=
  {V | finrank ℂ V = k ∧ ∀ i, ∀ y ∈ V, (f i).eval y = 0}

/-- All `k`-dimensional subspaces on which the forms `f₁, …, f_m` vanish are nondegenerate. -/
def IsRegularTuple (f : ∀ i, CForm n (d i)) (k : ℕ) : Prop :=
  ∀ V ∈ zeroSubspaces f k, IsNondegenerateOn (𝕜 := ℂ) (evalTuple n d f) V

theorem mem_zeroSubspaces {f : ∀ i, CForm n (d i)} {V : Submodule ℂ (𝔼 n)} :
    V ∈ zeroSubspaces f k ↔ finrank ℂ V = k ∧ ∀ y ∈ V, evalTuple n d f y = 0 :=
  and_congr_right fun _ ↦ ⟨fun h y hy ↦ funext fun i ↦ h i y hy, fun h i y hy ↦ congrFun (h y hy) i⟩

/-- **Generic tuples of forms are regular.** If `k(n - k)` is the number of the coefficients of
forms of degrees `d₁, …, d_m` in `k` variables, then the tuples `f` of forms on `ℂⁿ` for which all
`k`-dimensional subspaces `V` with `f|_V = 0` are nondegenerate form an open dense set. -/
theorem isOpen_dense_isRegularTuple (hk : 1 ≤ k)
    (hdim : k * (n - k) = ∑ i, (d i + k - 1).choose (k - 1)) :
    IsOpen {f : ∀ i, CForm n (d i) | IsRegularTuple f k} ∧
      Dense {f : ∀ i, CForm n (d i) | IsRegularTuple f k} := by
  have h := isOpen_dense_forall_isNondegenerateOn (isFormSystem_evalTuple n d) (k := k)
    fun V hV ↦ by rw [finrank_euclideanSpace_fin, hdim, finrank_vanishing_evalTuple d hk V hV]
  simpa only [IsRegularTuple, mem_zeroSubspaces, and_imp] using h

/-- The tuple of the forms `t ↦ f_i(∑_j t_j z_j)`. -/
def restrTuple (f : ∀ i, CForm n (d i)) (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    ∀ i, CForm k (d i) := fun i ↦ (f i).comp fun j ↦ z j

theorem evalTuple_restrTuple (f : ∀ i, CForm n (d i)) (z : Fin k → 𝔼 n) (t : 𝔼 k) :
    evalTuple k d (restrTuple f z) t = evalTuple n d f (∑ j, t j • z j) := funext fun i ↦ by
  rw [evalTuple_apply, restrTuple, CForm.eval_comp, evalTuple_apply]
  congr 1
  simp

theorem contDiff_restrTuple (f : ∀ i, CForm n (d i)) {r : WithTop ℕ∞} :
    ContDiff ℂ r (restrTuple (k := k) f) := by
  refine contDiff_pi.2 fun i ↦ CForm.contDiff_of_eval fun t ↦ ?_
  have h (z : Fin k → 𝔼 n) : (restrTuple f z i).eval t =
      (f i).eval (EuclideanSpace.equiv (Fin n) ℂ (∑ j, t j • z j)) := by
    rw [restrTuple, CForm.eval_comp]
    congr 1
    simp only [map_sum, map_smul]
    rfl
  simp_rw [h]
  exact (f i).contDiff_eval.comp ((EuclideanSpace.equiv (Fin n) ℂ).contDiff.comp (by fun_prop))

/-- `f` vanishes on the span of the `z_j` if and only if `Γ(z) = 0`. -/
theorem restrTuple_eq_zero_iff {f : ∀ i, CForm n (d i)} {z : Fin k → 𝔼 n} :
    restrTuple f z = 0 ↔ ∀ y ∈ Submodule.span ℂ (range z), evalTuple n d f y = 0 := by
  constructor
  · intro h y hy
    obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
    rw [← evalTuple_restrTuple f z (WithLp.toLp 2 t), h, map_zero]
    rfl
  · intro h
    refine (isFormSystem_evalTuple k d).injective (funext fun t ↦ ?_)
    rw [evalTuple_restrTuple, map_zero]
    exact h _ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

/-- The derivative of `Γ` in terms of the derivative of `f`. -/
theorem evalTuple_fderiv_restrTuple (f : ∀ i, CForm n (d i)) (z v : Fin k → 𝔼 n) (t : 𝔼 k) :
    evalTuple k d (fderiv ℂ (restrTuple f) z v) t =
      fderiv ℂ (evalTuple n d f) (∑ j, t j • z j) (∑ j, t j • v j) := by
  let L : (Fin k → 𝔼 n) →L[ℂ] 𝔼 n := ∑ j, t j • ContinuousLinearMap.proj j
  have hL (z : Fin k → 𝔼 n) : L z = ∑ j, t j • z j := by simp [L]
  have h1 : HasFDerivAt (fun z ↦ evalTuple k d (restrTuple f z) t)
      ((evalCLM (evalTuple k d) t) ∘L fderiv ℂ (restrTuple f) z) z :=
    (evalCLM (evalTuple k d) t).hasFDerivAt.comp z
      (((contDiff_restrTuple f (r := 1)).differentiable one_ne_zero) z).hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ evalTuple n d f (L z))
      (fderiv ℂ (evalTuple n d f) (L z) ∘L L) z :=
    ((((isFormSystem_evalTuple n d).contDiff f).differentiable one_ne_zero) (L z)).hasFDerivAt.comp
      z L.hasFDerivAt
  have h3 : (fun z ↦ evalTuple k d (restrTuple f z) t) = fun z ↦ evalTuple n d f (L z) :=
    funext fun z ↦ by rw [hL, evalTuple_restrTuple]
  rw [h3] at h1
  have h4 := DFunLike.congr_fun (h1.unique h2) v
  simpa only [ContinuousLinearMap.comp_apply, hL, evalCLM_apply] using h4

/-- If the span of the frame `z` is nondegenerate for `f`, then `DΓ(z)(v) = 0` only for vectors
`v_j` in this span. -/
theorem mem_span_of_fderiv_restrTuple_eq_zero {f : ∀ i, CForm n (d i)} {z v : Fin k → 𝔼 n}
    (hz : LinearIndependent ℂ z)
    (hn : IsNondegenerateOn (𝕜 := ℂ) (evalTuple n d f) (Submodule.span ℂ (range z)))
    (h : fderiv ℂ (restrTuple f) z v = 0) (j : Fin k) : v j ∈ Submodule.span ℂ (range z) := by
  let b := Basis.span hz
  have hb (j : Fin k) : (b j : 𝔼 n) = z j := congrArg Subtype.val (Basis.span_apply _ j)
  have h1 := hn (b.constr ℂ v) (fun y ↦ ?_) (b j)
  · rwa [b.constr_basis] at h1
  · have h2 : (y : 𝔼 n) = ∑ j, b.repr y j • z j := by
      conv_lhs => rw [← b.sum_repr y, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg (b.repr y j • ·) (hb j)
    have h3 := evalTuple_fderiv_restrTuple f z v (WithLp.toLp 2 (b.repr y))
    rw [h, map_zero] at h3
    rw [h2, b.constr_apply_fintype ℂ v y]
    exact h3.symm

/-- If `z⁰` is a basis of a subspace which meets `W₀` only in `0` and `h_j ∈ W₀`, a combination of
the vectors `z⁰_j + h_j` is in `W₀` only if it is trivial. -/
theorem frame_add_mem {W₀ : Submodule ℂ (𝔼 n)} {z₀ : Fin k → 𝔼 n} (hz₀ : LinearIndependent ℂ z₀)
    (h₀ : Disjoint (Submodule.span ℂ (range z₀)) W₀) {h : Fin k → 𝔼 n} (hh : ∀ j, h j ∈ W₀)
    {c : Fin k → ℂ} (hc : ∑ j, c j • (z₀ + h) j ∈ W₀) : c = 0 := by
  have h1 : ∑ j, c j • z₀ j ∈ W₀ := by
    have h2 := W₀.sub_mem hc (W₀.sum_mem (t := Finset.univ) fun j _ ↦ W₀.smul_mem (c j) (hh j))
    simpa [smul_add, Finset.sum_add_distrib] using h2
  have h2 : ∑ j, c j • z₀ j ∈ Submodule.span ℂ (range z₀) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact funext (Fintype.linearIndependent_iff.1 hz₀ c (Submodule.disjoint_def.1 h₀ _ h2 h1))

/-- The solutions of `Γ(z) = 0` which are complementary to a fixed subspace `W₀`, in the chart
`h ↦ z⁰ + h`, are isolated if `f` is regular. -/
theorem countable_zeros_chart {f : ∀ i, CForm n (d i)} (hf : IsRegularTuple f k)
    {W₀ : Submodule ℂ (𝔼 n)} {z₀ : Fin k → 𝔼 n} (hz₀ : LinearIndependent ℂ z₀)
    (h₀ : Disjoint (Submodule.span ℂ (range z₀)) W₀) {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℂ M] [FiniteDimensional ℂ M] (L : M →L[ℂ] (Fin k → 𝔼 n))
    (hL : Function.Injective L) (hLW : ∀ h j, L h j ∈ W₀) :
    {h : M | restrTuple f (z₀ + L h) = 0}.Countable := by
  have : ProperSpace M := FiniteDimensional.proper ℂ M
  refine (HereditarilyLindelofSpace.isLindelof _).countable (discreteTopology_subtype_iff.2
    fun h hh ↦ ?_)
  set z : Fin k → 𝔼 n := z₀ + L h with hz
  have hli : LinearIndependent ℂ z := Fintype.linearIndependent_iff.2 fun c hc ↦
    congrFun (frame_add_mem hz₀ h₀ (hLW h) (c := c) (by rw [← hz, hc]; exact W₀.zero_mem))
  have hV : Submodule.span ℂ (range z) ∈ zeroSubspaces f k :=
    mem_zeroSubspaces.2 ⟨by rw [finrank_span_eq_card hli, Fintype.card_fin],
      restrTuple_eq_zero_iff.1 hh⟩
  have h1 : HasFDerivAt (fun h : M ↦ restrTuple f (z₀ + L h))
      (fderiv ℂ (restrTuple f) z ∘L L) h :=
    HasFDerivAt.comp (g := restrTuple f) (f := fun h : M ↦ z₀ + L h) h
      ((contDiff_restrTuple f (r := 1)).differentiable one_ne_zero z).hasFDerivAt
      (L.hasFDerivAt.const_add z₀)
  let T : M →ₗ[ℂ] ∀ i, CForm k (d i) := (fderiv ℂ (restrTuple f) z ∘L L).toLinearMap
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun w hw ↦ hL ?_
    rw [map_zero]
    funext j
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (mem_span_of_fderiv_restrTuple_eq_zero hli (hf _ hV) hw j)
    have h3 := frame_add_mem hz₀ h₀ (hLW h) (c := c) (by rw [← hz, hc]; exact hLW w j)
    rw [h3] at hc
    simpa using hc.symm
  obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hT)
  rw [← disjoint_iff, Filter.disjoint_principal_right]
  exact (h1.eventually_ne ⟨K, hK⟩).mono fun h' hh' h0 ↦ hh' h0

/-- If `f` is regular, the set of the subspaces `V` of dimension `k` with `f|_V = 0` is
countable. -/
theorem countable_zeroSubspaces {f : ∀ i, CForm n (d i)} (hf : IsRegularTuple f k) :
    (zeroSubspaces f k).Countable := by
  obtain ⟨𝒲, h𝒲, h⟩ := exists_finite_isCompl (𝕜 := ℂ) (X := 𝔼 n)
  have h1 (W : Submodule ℂ (𝔼 n)) : {V ∈ zeroSubspaces f k | IsCompl V W}.Countable := by
    rcases eq_empty_or_nonempty {V ∈ zeroSubspaces f k | IsCompl V W} with h0 | ⟨V₀, hV₀, h₀⟩
    · rw [h0]
      exact countable_empty
    let b := finBasisOfFinrankEq ℂ V₀ hV₀.1
    let z₀ (j : Fin k) : 𝔼 n := b j
    have hz₀ : LinearIndependent ℂ z₀ :=
      b.linearIndependent.map' V₀.subtype V₀.ker_subtype
    have hspan : Submodule.span ℂ (range z₀) = V₀ := by
      have h2 : range z₀ = V₀.subtype '' range b := (range_comp _ _)
      rw [h2, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    let e : (Fin (finrank ℂ W) → ℂ) ≃ₗ[ℂ] W := (finBasis ℂ W).equivFun.symm
    let L : (Fin k → Fin (finrank ℂ W) → ℂ) →ₗ[ℂ] (Fin k → 𝔼 n) :=
      LinearMap.pi fun j ↦ W.subtype ∘ₗ e.toLinearMap ∘ₗ LinearMap.proj j
    have hL (h j) : L h j = e (h j) := rfl
    have hLi : Function.Injective L := fun h h' hh ↦ funext fun j ↦
      e.injective (Subtype.ext (congrFun hh j))
    refine ((countable_zeros_chart hf hz₀ (hspan ▸ h₀.disjoint) L.toContinuousLinearMap hLi
      fun h j ↦ (e (h j)).2).image fun h ↦ Submodule.span ℂ (range (z₀ + L h))).mono ?_
    rintro V ⟨hV, hVW⟩
    obtain ⟨g, hg⟩ := exists_graph h₀ hVW
    have h2 : z₀ + L (fun j ↦ e.symm (g (b j))) = fun j ↦ z₀ j + g (b j) := funext fun j ↦ by
      rw [Pi.add_apply, hL, e.apply_symm_apply]
    have h3 : Submodule.span ℂ (range fun j ↦ z₀ j + g (b j)) = V := by
      refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j ↦ (hg _).2 ⟨b j, rfl⟩))
        fun y hy ↦ ?_
      obtain ⟨x, rfl⟩ := (hg y).1 hy
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b.repr x, ?_⟩
      simp only [smul_add, Finset.sum_add_distrib]
      have h4 := congrArg (V₀.subtype + W.subtype ∘ₗ g) (b.sum_repr x)
      rw [map_sum] at h4
      simp only [map_smul, LinearMap.add_apply, smul_add, Finset.sum_add_distrib] at h4
      exact h4
    refine ⟨fun j ↦ e.symm (g (b j)), ?_, (congrArg _ (congrArg _ h2)).trans h3⟩
    refine (congrArg (restrTuple f) h2).trans (restrTuple_eq_zero_iff.2 ?_)
    rw [h3]
    exact (mem_zeroSubspaces.1 hV).2
  refine (h𝒲.countable.biUnion fun W _ ↦ h1 W).mono fun V hV ↦ ?_
  obtain ⟨W, hW, hVW⟩ := h V
  exact mem_biUnion hW ⟨hV, hVW⟩

end SymRestr
