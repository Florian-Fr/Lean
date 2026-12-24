module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
public import TopComb.Trisp.Cells

/-!
# The points of the realization of a simplicial set

Let `X` be a simplicial set. Every point of `|X|` is an interior point of exactly one nondegenerate
simplex, and `|X|` is a Hausdorff space. Both statements follow from one family of continuous
functions on `|X|`, the *sample functions*. Choose `k + 1` vertices of a simplex `x` independently,
with the barycentric coordinates of a point `t` as probabilities, and sort them; this gives a random
`k`-simplex of `X`, a face of `x` with repeated vertices. The probability `sampleWeight σ x t` that
this simplex is `σ` is a polynomial in `t`, and it is compatible with all simplicial operators, so
that it defines a continuous function `sampleFun σ` on `|X|`. For a nondegenerate simplex the sample
functions of its degenerations with one repeated vertex determine the barycentric coordinates.

## Main definitions and results

* `TopComb.descRealization`: maps out of `|X|` from compatible maps on the simplices;
* `TopComb.realization_isClosed_iff`: the weak topology of `|X|`;
* `TopComb.sampleFun`: the sample functions;
* `TopComb.toTopObjMk_injective_of_isInterior`: interior points of nondegenerate simplices are equal
  only if the simplices and the barycentric coordinates are equal;
* `TopComb.realizationPointEquiv`: the bijection between the points of `|X|` and the pairs of a
  nondegenerate simplex and an interior point of the standard simplex;
* `TopComb.instT2SpaceRealization`: `|X|` is a Hausdorff space.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Convexity Topology SSet

open scoped Simplicial

namespace TopComb

open GluingData

variable {X : SSet.{u}}

/-! ### Maps out of the realization -/

section Desc

/-- The map out of the realization given by compatible continuous maps on the simplices. -/
def descRealization {Z : TopCat.{u}}
    (g : ∀ n : ℕ, X _⦋n⦌ → C(StdSimplex ℝ (Fin (n + 1)), Z))
    (hg : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : _),
      g m (X.map θ.op x) t = g n x (t.map θ.toOrderHom)) : |X| ⟶ Z :=
  (sSetTopAdj.homEquiv X Z).symm
    { app := fun n => ↾fun x : X.obj n =>
        (TopCat.toSSetObjEquiv Z (op ⦋n.unop.len⦌)).symm (g n.unop.len x)
      naturality := fun m n f => by
        ext x
        refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun t => ?_)
        exact hg n.unop.len m.unop.len f.unop x t }

theorem descRealization_mk {Z : TopCat.{u}}
    (g : ∀ n : ℕ, X _⦋n⦌ → C(StdSimplex ℝ (Fin (n + 1)), Z))
    (hg : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : _),
      g m (X.map θ.op x) t = g n x (t.map θ.toOrderHom)) {n : ℕ} (x : X _⦋n⦌)
    (t : StdSimplex ℝ (Fin (n + 1))) : descRealization g hg (SSet.toTopObjMk x t) = g n x t := by
  rw [SSet.apply_toTopObjMk, descRealization, Equiv.apply_symm_apply]
  rfl

/-- Every point of the realization lies in a simplex. -/
theorem exists_toTopObjMk (z : |X|) : ∃ (n : ℕ) (x : X _⦋n⦌) (t : _), SSet.toTopObjMk x t = z := by
  let c (f : |X| → ULift.{u} Prop) : |X| ⟶ TopCat.trivial.obj (ULift.{u} Prop) :=
    @TopCat.ofHom |X| (ULift Prop) _ ⊤ (@ContinuousMap.mk _ _ _ ⊤ f continuous_top)
  let g₁ := c fun z => ULift.up (∃ (n : ℕ) (x : X _⦋n⦌) (t : _), SSet.toTopObjMk x t = z)
  let g₂ := c fun _ => ULift.up True
  have h : g₁ = g₂ := SSet.toTop_hom_ext fun n x w =>
    congrArg ULift.up (eq_true ⟨n, x, w, rfl⟩)
  exact of_eq_true (congrArg ULift.down (ConcreteCategory.congr_hom h z))

/-- The realization has the weak topology: a set is open if its preimage in every simplex is. -/
theorem realization_isOpen_iff {A : Set |X|} :
    IsOpen A ↔ ∀ (n : ℕ) (x : X _⦋n⦌), IsOpen (SSet.toTopObjMk x ⁻¹' A) := by
  refine ⟨fun h n x => h.preimage (SSet.continuous_toTopObjMk x), fun h => ?_⟩
  let g : |X| ⟶ TopCat.of (ULift.{u} Prop) := descRealization
    (fun n x => ⟨fun t => ULift.up (SSet.toTopObjMk x t ∈ A),
      continuous_uliftUp.comp (isOpen_iff_continuous_mem.mp (h n x))⟩)
    fun m n θ x t => congrArg (fun z => ULift.up (z ∈ A)) (SSet.toTopObjMk_map θ x t)
  have hg : ∀ z, (g z).down = (z ∈ A) := fun z => by
    obtain ⟨n, x, t, rfl⟩ := exists_toTopObjMk z
    exact congrArg ULift.down (descRealization_mk _ _ x t)
  exact isOpen_iff_continuous_mem.mpr
    ((continuous_uliftDown.comp g.hom.continuous).congr hg)

/-- The realization has the weak topology: a set is closed if its preimage in every simplex is. -/
theorem realization_isClosed_iff {A : Set |X|} :
    IsClosed A ↔ ∀ (n : ℕ) (x : X _⦋n⦌), IsClosed (SSet.toTopObjMk x ⁻¹' A) := by
  simp only [← isOpen_compl_iff, realization_isOpen_iff, Set.preimage_compl]

/-- A function on the realization is continuous if it is continuous on every simplex. -/
theorem realization_continuous_iff {Z : Type*} [TopologicalSpace Z] {g : |X| → Z} :
    Continuous g ↔ ∀ (n : ℕ) (x : X _⦋n⦌), Continuous fun t => g (SSet.toTopObjMk x t) := by
  refine ⟨fun h n x => h.comp (SSet.continuous_toTopObjMk x), fun h => ?_⟩
  refine continuous_def.mpr fun U hU => realization_isOpen_iff.mpr fun n x => ?_
  exact hU.preimage (h n x)

end Desc

/-! ### Sample functions -/

section Sample

/-- The operator given by a sequence of vertices, after sorting. -/
def sortHom {k n : ℕ} (f : Fin (k + 1) → Fin (n + 1)) : ⦋k⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨f ∘ Tuple.sort f, Tuple.monotone_sort f⟩

theorem toOrderHom_sortHom {k n : ℕ} (f : Fin (k + 1) → Fin (n + 1)) :
    ((sortHom f).toOrderHom : Fin (k + 1) → Fin (n + 1)) = f ∘ Tuple.sort f := rfl

theorem sortHom_comp {k m n : ℕ} (f : Fin (k + 1) → Fin (m + 1)) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    sortHom (θ.toOrderHom ∘ f) = sortHom f ≫ θ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  exact Tuple.unique_monotone (f := θ.toOrderHom ∘ f) (Tuple.monotone_sort _)
    (θ.toOrderHom.monotone.comp (Tuple.monotone_sort f))

open Classical in
/-- The probability that `k + 1` independent vertices of the simplex `x`, chosen with the
barycentric coordinates of `t` as probabilities and sorted, give the simplex `σ`. -/
def sampleWeight {k n : ℕ} (σ : X _⦋k⦌) (x : X _⦋n⦌) (t : StdSimplex ℝ (Fin (n + 1))) : ℝ :=
  ∑ f : Fin (k + 1) → Fin (n + 1),
    if X.map (sortHom f).op x = σ then ∏ i, t.weights (f i) else 0

theorem continuous_sampleWeight {k n : ℕ} (σ : X _⦋k⦌) (x : X _⦋n⦌) :
    Continuous (sampleWeight σ x) := by
  classical
  refine continuous_finsetSum _ fun f _ => ?_
  split_ifs
  · fun_prop
  · exact continuous_const

theorem sampleWeight_map {k m n : ℕ} (σ : X _⦋k⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌)
    (t : StdSimplex ℝ (Fin (m + 1))) :
    sampleWeight σ (X.map θ.op x) t = sampleWeight σ x (t.map θ.toOrderHom) := by
  classical
  have h (g : Fin (k + 1) → Fin (n + 1)) : ∏ i, (t.map θ.toOrderHom).weights (g i) =
      ∑ f : Fin (k + 1) → Fin (m + 1) with θ.toOrderHom ∘ f = g, ∏ i, t.weights (f i) := by
    have h1 (i : Fin (k + 1)) : (t.map θ.toOrderHom).weights (g i) =
        ∑ j ∈ Finset.univ.filter (fun j => θ.toOrderHom j = g i), t.weights j :=
      StdSimplex.weights_map_apply _ _ _
    simp only [h1]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f
    simp [funext_iff]
  unfold sampleWeight
  simp only [h]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun f : Fin (k + 1) → Fin (m + 1) =>
    θ.toOrderHom ∘ f)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hf (f) (hf : f ∈ Finset.univ.filter fun f : Fin (k + 1) → Fin (m + 1) =>
      θ.toOrderHom ∘ f = g) : X.map (sortHom f).op (X.map θ.op x) = X.map (sortHom g).op x := by
    obtain rfl := (Finset.mem_filter.mp hf).2
    rw [sortHom_comp, op_comp, Functor.map_comp]
    rfl
  split_ifs with hx
  · exact Finset.sum_congr rfl fun f h' => ite_eq_left ((hf f h').trans hx)
  · exact Finset.sum_eq_zero fun f h' => ite_eq_right fun h'' => hx ((hf f h').symm.trans h'')

/-- **The sample function** of a simplex `σ`, a continuous function on the realization. -/
def sampleFun {k : ℕ} (σ : X _⦋k⦌) (z : |X|) : ℝ :=
  ULift.down ((descRealization (Z := TopCat.of (ULift.{u} ℝ))
    (fun _ x => ⟨fun t => ULift.up (sampleWeight σ x t),
      continuous_uliftUp.comp (continuous_sampleWeight σ x)⟩)
    fun _ _ θ x t => congrArg ULift.up (sampleWeight_map σ θ x t) : |X| ⟶ _) z)

theorem continuous_sampleFun {k : ℕ} (σ : X _⦋k⦌) : Continuous (sampleFun σ) :=
  continuous_uliftDown.comp (TopCat.Hom.hom _).continuous

theorem sampleFun_mk {k n : ℕ} (σ : X _⦋k⦌) (x : X _⦋n⦌) (t : StdSimplex ℝ (Fin (n + 1))) :
    sampleFun σ (SSet.toTopObjMk x t) = sampleWeight σ x t :=
  congrArg ULift.down (descRealization_mk _ _ x t)

/-- For a nondegenerate simplex `y` and an epimorphism `θ`, the sample function of the degeneration
`θ^* y` is a monomial on `y`, with the number of the sequences that are sorted to `θ` as
coefficient. -/
theorem sampleWeight_map_of_epi {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) [Epi θ] (y : X.nonDegenerate n)
    (t : StdSimplex ℝ (Fin (n + 1))) : sampleWeight (X.map θ.op y.1) y.1 t =
      (Nat.card {f : Fin (k + 1) → Fin (n + 1) // sortHom f = θ} : ℝ) *
        ∏ j, t.weights (θ.toOrderHom j) := by
  classical
  have h (f : Fin (k + 1) → Fin (n + 1)) :
      (if X.map (sortHom f).op y.1 = X.map θ.op y.1 then ∏ i, t.weights (f i) else 0) =
        if sortHom f = θ then ∏ j, t.weights (θ.toOrderHom j) else 0 := by
    by_cases hf : sortHom f = θ
    · rw [ite_eq_left (by rw [hf]), ite_eq_left hf, ← hf]
      exact (Equiv.prod_comp (Tuple.sort f) fun i => t.weights (f i)).symm
    · rw [ite_eq_right hf, ite_eq_right]
      exact fun h => hf (X.unique_nonDegenerate_map _ θ y rfl (sortHom f) y h.symm).symm
  unfold sampleWeight
  rw [Finset.sum_congr rfl fun f _ => h f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sortHom_toOrderHom {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) : sortHom θ.toOrderHom = θ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  exact Tuple.unique_monotone (f := θ.toOrderHom) (τ := Equiv.refl _) (Tuple.monotone_sort _)
    θ.toOrderHom.monotone

theorem card_sortHom_pos {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    0 < Nat.card {f : Fin (k + 1) → Fin (n + 1) // sortHom f = θ} :=
  have : Nonempty {f : Fin (k + 1) → Fin (n + 1) // sortHom f = θ} :=
    ⟨⟨_, sortHom_toOrderHom θ⟩⟩
  Nat.card_pos

/-- An interior point of a nondegenerate simplex is determined by the sample functions of the
degenerations with one repeated vertex. -/
theorem eq_of_sampleWeight_eq {n : ℕ} (y : X.nonDegenerate n)
    {s t : StdSimplex ℝ (Fin (n + 1))} (ht : IsInterior t)
    (h : ∀ i : Fin (n + 1), sampleWeight (X.map (SimplexCategory.σ i).op y.1) y.1 s =
      sampleWeight (X.map (SimplexCategory.σ i).op y.1) y.1 t) : s = t := by
  have key (i : Fin (n + 1)) (w : StdSimplex ℝ (Fin (n + 1))) :
      ∏ j, w.weights ((SimplexCategory.σ i).toOrderHom j) = w.weights i * ∏ j, w.weights j := by
    rw [Fin.prod_univ_succAbove _ i.succ]
    congr 1
    · exact congrArg w.weights (Fin.predAbove_succ_self i)
    · refine Finset.prod_congr rfl fun j _ => congrArg w.weights ?_
      exact congrArg (fun φ : ⦋n⦌ ⟶ ⦋n⦌ => φ.toOrderHom j) (SimplexCategory.δ_comp_σ_succ (i := i))
  have h1 (i : Fin (n + 1)) :
      s.weights i * ∏ j, s.weights j = t.weights i * ∏ j, t.weights j := by
    have := h i
    rw [sampleWeight_map_of_epi, sampleWeight_map_of_epi] at this
    rw [← key, ← key]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (card_sortHom_pos _).ne') this
  have h2 : ∏ j, s.weights j = ∏ j, t.weights j := by
    have := Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ => h1 i
    rwa [← Finset.sum_mul, ← Finset.sum_mul, ← Finsupp.sum_fintype _ (fun _ r => r) (fun _ => rfl),
      ← Finsupp.sum_fintype _ (fun _ r => r) (fun _ => rfl), s.total, t.total, one_mul,
      one_mul] at this
  have hpos : ∏ j, t.weights j ≠ 0 := (Finset.prod_pos fun j _ => ht j).ne'
  apply StdSimplex.ext
  ext i
  refine mul_right_cancel₀ hpos ?_
  exact (congrArg _ h2.symm).trans (h1 i)

theorem dim_le_of_sampleWeight_ne_zero {m n : ℕ} (y : X.nonDegenerate m) (y' : X.nonDegenerate n)
    {t : StdSimplex ℝ (Fin (n + 1))} (h : sampleWeight y.1 y'.1 t ≠ 0) :
    ∃ f : ⦋m⦌ ⟶ ⦋n⦌, X.map f.op y'.1 = y.1 := by
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨sortHom f, by_contra fun h' => hf (ite_eq_right h')⟩

theorem sampleWeight_self_ne_zero {n : ℕ} (y : X.nonDegenerate n)
    {t : StdSimplex ℝ (Fin (n + 1))} (ht : IsInterior t) : sampleWeight y.1 y.1 t ≠ 0 := by
  have h := sampleWeight_map_of_epi (𝟙 _) y t
  rw [op_id, X.map_id] at h
  refine ne_of_eq_of_ne h (mul_ne_zero (Nat.cast_ne_zero.mpr (card_sortHom_pos _).ne') ?_)
  exact (Finset.prod_pos fun j _ => ht _).ne'

/-- Interior points of nondegenerate simplices that agree in all sample functions are equal. -/
theorem eq_of_forall_sampleWeight_eq {m n : ℕ} (y : X.nonDegenerate m) (y' : X.nonDegenerate n)
    {s : StdSimplex ℝ (Fin (m + 1))} {t : StdSimplex ℝ (Fin (n + 1))} (hs : IsInterior s)
    (ht : IsInterior t)
    (h : ∀ (k : ℕ) (σ : X _⦋k⦌), sampleWeight σ y.1 s = sampleWeight σ y'.1 t) :
    (⟨m, y, s⟩ : Σ n : ℕ, X.nonDegenerate n × StdSimplex ℝ (Fin (n + 1))) = ⟨n, y', t⟩ := by
  obtain ⟨f, hf⟩ := dim_le_of_sampleWeight_ne_zero y y' (h m y.1 ▸ sampleWeight_self_ne_zero y hs)
  obtain ⟨g, hg⟩ := dim_le_of_sampleWeight_ne_zero y' y
    ((h n y'.1).symm ▸ sampleWeight_self_ne_zero y' ht)
  have hf' := X.mono_of_nonDegenerate y f _ hf
  have hg' := X.mono_of_nonDegenerate y' g _ hg
  obtain rfl : m = n :=
    le_antisymm (SimplexCategory.len_le_of_mono f) (SimplexCategory.len_le_of_mono g)
  obtain rfl : y = y' := by
    have := SimplexCategory.eq_id_of_mono f
    subst this
    rw [op_id, X.map_id] at hf
    exact Subtype.ext hf.symm
  rw [eq_of_sampleWeight_eq y ht fun i => h _ _]

/-- **Uniqueness of the carrier.** Interior points of nondegenerate simplices of `X` that are equal
in the realization belong to the same simplex and have the same barycentric coordinates. -/
theorem toTopObjMk_injective_of_isInterior {m n : ℕ} {y : X.nonDegenerate m}
    {y' : X.nonDegenerate n} {s : StdSimplex ℝ (Fin (m + 1))} {t : StdSimplex ℝ (Fin (n + 1))}
    (hs : IsInterior s) (ht : IsInterior t)
    (h : (SSet.toTopObjMk y.1 s : |X|) = SSet.toTopObjMk y'.1 t) :
    (⟨m, y, s⟩ : Σ n : ℕ, X.nonDegenerate n × StdSimplex ℝ (Fin (n + 1))) = ⟨n, y', t⟩ :=
  eq_of_forall_sampleWeight_eq y y' hs ht fun k σ => by rw [← sampleFun_mk, h, sampleFun_mk]

end Sample

/-! ### The carrier of a point -/

section Carrier

theorem isInterior_map_of_surjective {m n : ℕ} {t : StdSimplex ℝ (Fin (m + 1))} (ht : IsInterior t)
    {θ : ⦋m⦌ ⟶ ⦋n⦌} (hθ : Function.Surjective θ.toOrderHom) : IsInterior (t.map θ.toOrderHom) := by
  classical
  intro i
  obtain ⟨j, rfl⟩ := hθ i
  rw [StdSimplex.weights_map_apply]
  exact Finset.sum_pos (fun j _ => ht j) ⟨j, by simp⟩

/-- Every point of a simplex `x` is an interior point of a nondegenerate simplex, which is a face
of `x`; if the point is not an interior point of `x`, this simplex has a smaller dimension. -/
theorem exists_nonDegenerate_isInterior {n : ℕ} (x : X _⦋n⦌) (t : StdSimplex ℝ (Fin (n + 1))) :
    ∃ (m : ℕ) (y : X.nonDegenerate m) (s : StdSimplex ℝ (Fin (m + 1))), IsInterior s ∧
      (SSet.toTopObjMk y.1 s : |X|) = SSet.toTopObjMk x t ∧
      (∃ f : ⦋m⦌ ⟶ ⦋n⦌, X.map f.op x = y.1) ∧ (¬ IsInterior t → m < n) := by
  obtain ⟨k, f, _, u, hu, rfl⟩ := exists_isInterior_map t
  obtain ⟨m, p, _, y, hy⟩ := X.exists_nonDegenerate (X.map f.op x)
  refine ⟨m, y, u.map p.toOrderHom,
    isInterior_map_of_surjective hu (SimplexCategory.epi_iff_surjective.mp ‹_›), ?_, ?_, ?_⟩
  · exact (SSet.toTopObjMk_map p y.1 u).symm.trans
      ((congrArg (SSet.toTopObjMk · u) hy.symm).trans (SSet.toTopObjMk_map f x u))
  · obtain ⟨⟨i⟩⟩ := isSplitEpi_of_epi p
    refine ⟨i.section_ ≫ f, ?_⟩
    rw [op_comp, X.map_comp, ConcreteCategory.comp_apply, hy, ← ConcreteCategory.comp_apply,
      ← X.map_comp, ← op_comp, i.id, op_id, X.map_id]
    rfl
  · intro h
    have h1 := SimplexCategory.len_le_of_mono f
    have h2 := SimplexCategory.len_le_of_epi p
    refine lt_of_le_of_ne (h2.trans h1) fun h3 => h ?_
    obtain rfl : k = n := le_antisymm h1 (h3 ▸ h2)
    exact isInterior_map_of_surjective hu
      (Finite.surjective_of_injective (SimplexCategory.mono_iff_injective.mp ‹_›))

/-- Every point of the realization is an interior point of a nondegenerate simplex. -/
theorem exists_toTopObjMk_nonDegenerate (z : |X|) :
    ∃ (n : ℕ) (y : X.nonDegenerate n) (t : _), IsInterior t ∧ SSet.toTopObjMk y.1 t = z := by
  obtain ⟨n, x, t, rfl⟩ := exists_toTopObjMk z
  obtain ⟨m, y, s, hs, h, -⟩ := exists_nonDegenerate_isInterior x t
  exact ⟨m, y, s, hs, h⟩

variable (X) in
/-- **The points of the realization** of a simplicial set are the interior points of its
nondegenerate simplices. -/
def realizationPointEquiv :
    (Σ n : ℕ, X.nonDegenerate n × {t : StdSimplex ℝ (Fin (n + 1)) // IsInterior t}) ≃ |X| :=
  Equiv.ofBijective (fun p => SSet.toTopObjMk p.2.1.1 p.2.2.1) (by
    constructor
    · rintro ⟨m, y, s, hs⟩ ⟨n, y', t, ht⟩ h
      have := toTopObjMk_injective_of_isInterior hs ht h
      cases this
      rfl
    · intro z
      obtain ⟨n, y, t, ht, h⟩ := exists_toTopObjMk_nonDegenerate z
      exact ⟨⟨n, y, t, ht⟩, h⟩)

@[simp]
theorem realizationPointEquiv_apply (p : Σ n : ℕ, X.nonDegenerate n ×
    {t : StdSimplex ℝ (Fin (n + 1)) // IsInterior t}) :
    realizationPointEquiv X p = SSet.toTopObjMk p.2.1.1 p.2.2.1 := rfl

/-- Points of the realization with the same sample functions are equal. -/
theorem eq_of_forall_sampleFun_eq {z z' : |X|}
    (h : ∀ (k : ℕ) (σ : X _⦋k⦌), sampleFun σ z = sampleFun σ z') : z = z' := by
  obtain ⟨m, y, s, hs, rfl⟩ := exists_toTopObjMk_nonDegenerate z
  obtain ⟨n, y', t, ht, rfl⟩ := exists_toTopObjMk_nonDegenerate z'
  have := eq_of_forall_sampleWeight_eq y y' hs ht fun k σ => by
    rw [← sampleFun_mk, h, sampleFun_mk]
  cases this
  rfl

/-- **The realization of a simplicial set is a Hausdorff space.** -/
instance instT2SpaceRealization (X : SSet.{u}) : T2Space |X| :=
  T2Space.of_injective_continuous
    (f := fun (z : |X|) (σ : Σ k : ℕ, X _⦋k⦌) => sampleFun σ.2 z)
    (fun _ _ h => eq_of_forall_sampleFun_eq fun k σ => congrFun h ⟨k, σ⟩)
    (continuous_pi fun σ => continuous_sampleFun σ.2)

end Carrier

end TopComb
