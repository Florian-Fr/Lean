module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TopComb.Hom.Support
public import TopComb.Nerve.ProductChains

/-!
# The order complex of the cells of a Hom complex is its space

A complex `K` of products of simplices with factors indexed by a finite set `V` and vertices in a
finite set `W` has two descriptions as a space: the realization of the order complex of its poset
of cells, and the space `K.pointSet` of the families `(x_v)_{v ∈ V}` of probability vectors on `W`
whose supports lie in the factors of some cell. The barycentric subdivision identifies them: the
vertex `η` of the order complex goes to the family of the uniform probability vectors on the sets
`η v`, and the map is affine on every simplex.

* `ProductComplex.toPointSet`: this map; `ProductComplex.realizationHomeomorph`: it is a
  homeomorphism. The proof uses the marginals of `TopComb.Nerve.ProductChains` and the barycentric
  subdivision of the simplex on `W`.
* `HomComplex.HomSp.ofRealization`, `HomComplex.HomSp.realizationHomeomorph`: the case of the
  complex `Hom(r, s)`, whose space is `HomSp r s`.
* `HomSp.ofRealization_comap`: naturality for homomorphisms of the first argument;
  `HomSp.ofRealization_map`: naturality for injective homomorphisms of the second argument.
* `HomSp.homotopic_of_cell_eq`: two maps to `Hom(r, s)` such that the images of every point have the
  same cell are homotopic. So the square for an arbitrary homomorphism of the second argument
  commutes up to homotopy (`HomSp.ofRealization_map_homotopic`).
* `HomSp.not_exists_natural_map`: for homomorphisms that are not injective, no choice of
  homeomorphisms makes these squares commute.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: observations (2), (3) and (6)
  after Definition 9.23, p. 141; Section 18.3, pp. 315–319.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap

namespace TopComb

/-! ### Points of order complexes as functions -/

section OrderComplexPoints

variable {P : Type*} [PartialOrder P]

/-- The support of a point of the realization of an order complex is a chain. -/
theorem isChain_support_realization (z : (orderComplex P).Realization) :
    IsChain (· ≤ ·) (z.1.support : Set P) :=
  (mem_orderComplex_iff.1 (support_mem _ z)).2

theorem support_realization_nonempty (z : (orderComplex P).Realization) : z.1.support.Nonempty :=
  (mem_orderComplex_iff.1 (support_mem _ z)).1

/-- The support of a point of the realization of an order complex has a largest element. -/
theorem exists_max_support_realization (z : (orderComplex P).Realization) :
    ∃ p ∈ z.1.support, ∀ q ∈ z.1.support, q ≤ p := by
  obtain ⟨p, hp⟩ := z.1.support.exists_maximal (support_realization_nonempty z)
  refine ⟨p, hp.1, fun q hq => ?_⟩
  rcases (isChain_support_realization z).total (mem_coe.2 hp.1) (mem_coe.2 hq) with h | h
  · exact hp.2 hq h
  · exact h

/-- A finitely supported nonnegative function of sum `1` whose support is a chain is a point of the
realization of the order complex. -/
def orderComplexPoint (z : P →₀ ℝ) (h₀ : ∀ p, 0 ≤ z p) (h₁ : z.sum (fun _ t => t) = 1)
    (hc : IsChain (· ≤ ·) (z.support : Set P)) : (orderComplex P).Realization :=
  ⟨z, TauCeti.mem_standardGeometricComplex_space_iff.2 ⟨h₀, h₁, mem_orderComplex_iff.2 ⟨by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    simp at h₁, hc⟩⟩⟩

@[simp] theorem orderComplexPoint_val (z : P →₀ ℝ) (h₀ : ∀ p, 0 ≤ z p)
    (h₁ : z.sum (fun _ t => t) = 1) (hc : IsChain (· ≤ ·) (z.support : Set P)) :
    (orderComplexPoint z h₀ h₁ hc).1 = z := rfl

/-- The coordinates of the image of a point under the simplicial map induced by a monotone map. -/
theorem realizationMap_orderComplexMap_val {Q : Type*} [PartialOrder Q] [DecidableEq Q]
    (f : P →o Q) (z : (orderComplex P).Realization) :
    ((orderComplexMap f).realizationMap z).1 = z.1.mapDomain f := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]

end OrderComplexPoints

namespace NonemptyFinset

/-! ### Uniform probability vectors -/

variable {W W' : Type*}

open scoped Classical in
/-- The uniform probability vector on a nonempty finite set, the barycenter of the simplex. -/
def uniform (A : NonemptyFinset W) (w : W) : ℝ := if w ∈ A.1 then (#A.1 : ℝ)⁻¹ else 0

theorem uniform_of_mem {A : NonemptyFinset W} {w : W} (h : w ∈ A.1) :
    uniform A w = (#A.1 : ℝ)⁻¹ := ite_eq_left h

theorem uniform_of_notMem {A : NonemptyFinset W} {w : W} (h : w ∉ A.1) : uniform A w = 0 :=
  ite_eq_right h

theorem uniform_nonneg (A : NonemptyFinset W) (w : W) : 0 ≤ uniform A w := by
  unfold uniform
  split_ifs <;> positivity

@[simp] theorem uniform_ne_zero_iff {A : NonemptyFinset W} {w : W} :
    uniform A w ≠ 0 ↔ w ∈ A.1 := by
  refine ⟨fun h => by_contra fun hw => h (uniform_of_notMem hw), fun h => ?_⟩
  rw [uniform_of_mem h]
  exact inv_ne_zero (Nat.cast_ne_zero.2 A.2.card_pos.ne')

theorem sum_uniform [Fintype W] (A : NonemptyFinset W) : ∑ w, uniform A w = 1 := by
  classical
  unfold uniform
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.2.card_pos.ne')]

/-- The image of the uniform probability vector under an injective map is uniform. -/
theorem uniform_image_apply [DecidableEq W'] {f : W → W'} (hf : Function.Injective f)
    (A : NonemptyFinset W) (w : W) : uniform (image f A) (f w) = uniform A w := by
  by_cases h : w ∈ A.1
  · rw [uniform_of_mem h, uniform_of_mem (mem_image_of_mem f h), coe_image,
      card_image_of_injective _ hf]
  · rw [uniform_of_notMem h, uniform_of_notMem]
    rw [coe_image, hf.mem_finset_image]
    exact h

section Simplex

variable [Fintype W]

/-- A point of the barycentric subdivision of the simplex on `W`, given by a function on the
nonempty subsets of `W`. -/
theorem exists_subdivision_point {m : NonemptyFinset W → ℝ} (h₀ : ∀ A, 0 ≤ m A)
    (h₁ : ∑ A, m A = 1) (hc : IsChain (· ≤ ·) {A | m A ≠ 0}) :
    ∃ z : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (⊤ : AbstractSimplicialComplex W).toPreAbstractSimplicialComplex).Realization,
      ∀ A : NonemptyFinset W, z.1 A = m A :=
  ⟨orderComplexPoint (P := NonemptyFinset W) (Finsupp.equivFunOnFinite.symm m) h₀
    ((Finsupp.sum_fintype _ _ fun _ => rfl).trans h₁)
    (hc.mono fun _ h => Finsupp.mem_support_iff.1 (mem_coe.1 h)), fun _ => rfl⟩

theorem subdivision_apply (z : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (⊤ : AbstractSimplicialComplex W).toPreAbstractSimplicialComplex).Realization) (w : W) :
    (barycentricSubdivisionRealizationMap _ z).1 w =
      ∑ A : NonemptyFinset W, z.1 A * uniform A w := by
  rw [barycentricSubdivisionRealizationMap_val, barycentricSubdivisionLinearMap_apply]
  have h (S : Finset (NonemptyFinset W)) (F : NonemptyFinset W → ℝ) (hS : ∀ A ∉ S, F A = 0) :
      ∑ A ∈ S, F A = ∑ A, F A := sum_subset (subset_univ _) fun A _ hA => hS A hA
  refine Eq.trans ?_ (h z.1.support (fun A => z.1 A * uniform A w) fun A hA => ?_)
  · refine sum_congr rfl fun A _ => ?_
    unfold uniform
    congr
  · rw [Finsupp.notMem_support_iff.1 hA, zero_mul]

/-- **Barycentric subdivision of a simplex**: every point of the simplex on `W` is a convex
combination of the barycenters of a chain of faces. -/
theorem exists_sum_mul_uniform_eq {x : W → ℝ} (h₀ : ∀ w, 0 ≤ x w) (h₁ : ∑ w, x w = 1) :
    ∃ m : NonemptyFinset W → ℝ, (∀ A, 0 ≤ m A) ∧ ∑ A, m A = 1 ∧
      IsChain (· ≤ ·) {A | m A ≠ 0} ∧ ∀ w, ∑ A, m A * uniform A w = x w := by
  classical
  let K : AbstractSimplicialComplex W := ⊤
  have hx : x ∈ Set.range (fun y : K.Realization => (y.1 : W → ℝ)) := by
    refine mem_range_realization_coe_iff.2 ⟨h₀, h₁, mem_top_iff.2 ?_⟩
    rw [Finsupp.support_nonempty_iff]
    intro h
    have : x = 0 := (Equiv.symm_apply_eq _).1 h
    simp [this] at h₁
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨z, rfl⟩ := (barycentricSubdivisionRealizationMap_bijective K).2 y
  refine ⟨fun A => z.1 A, fun A => Realization.nonneg _ z A, ?_, ?_, fun w => ?_⟩
  · rw [← Realization.sum_eq_one _ z]
    exact (Finsupp.sum_fintype (α := NonemptyFinset W) z.1 (fun _ t => t) fun _ => rfl).symm
  · exact (isChain_support_realization (P := NonemptyFinset W) z).mono fun A hA =>
      mem_coe.2 (Finsupp.mem_support_iff.2 hA)
  · exact (subdivision_apply z w).symm

/-- **Barycentric subdivision of a simplex**: the representation of a point as a convex combination
of the barycenters of a chain of faces is unique. -/
theorem eq_of_sum_mul_uniform_eq {m m' : NonemptyFinset W → ℝ} (h₀ : ∀ A, 0 ≤ m A)
    (h₁ : ∑ A, m A = 1) (hc : IsChain (· ≤ ·) {A | m A ≠ 0}) (h₀' : ∀ A, 0 ≤ m' A)
    (h₁' : ∑ A, m' A = 1) (hc' : IsChain (· ≤ ·) {A | m' A ≠ 0})
    (h : ∀ w, ∑ A, m A * uniform A w = ∑ A, m' A * uniform A w) : m = m' := by
  obtain ⟨z, hz⟩ := exists_subdivision_point h₀ h₁ hc
  obtain ⟨z', hz'⟩ := exists_subdivision_point h₀' h₁' hc'
  have : z = z' := by
    refine (barycentricSubdivisionRealizationMap_bijective _).1 (Subtype.ext (Finsupp.ext ?_))
    intro w
    rw [subdivision_apply, subdivision_apply]
    simpa only [hz, hz'] using h w
  funext A
  rw [← hz, ← hz', this]

end Simplex

/-! ### Mixtures of uniform probability vectors -/

section Mixture

variable {P Q : Type*}

/-- The combination `∑_p z_p u_{c(p)}` of the uniform vectors `u_{c(p)}` on the sets `c p`. -/
def mixture (c : P → NonemptyFinset W) (z : P →₀ ℝ) (w : W) : ℝ :=
  z.sum fun p t => t * uniform (c p) w

theorem mixture_nonneg (c : P → NonemptyFinset W) {z : P →₀ ℝ} (hz : ∀ p, 0 ≤ z p) (w : W) :
    0 ≤ mixture c z w := sum_nonneg fun p _ => mul_nonneg (hz p) (uniform_nonneg _ _)

theorem sum_mixture [Fintype W] (c : P → NonemptyFinset W) (z : P →₀ ℝ) :
    ∑ w, mixture c z w = z.sum fun _ t => t := by
  unfold mixture Finsupp.sum
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by rw [← mul_sum, sum_uniform, mul_one]

/-- The support of a mixture is the union of the sets that occur in it. -/
theorem mixture_ne_zero_iff {c : P → NonemptyFinset W} {z : P →₀ ℝ} (hz : ∀ p, 0 ≤ z p) {w : W} :
    mixture c z w ≠ 0 ↔ ∃ p ∈ z.support, w ∈ (c p).1 := by
  unfold mixture Finsupp.sum
  rw [Ne, sum_eq_zero_iff_of_nonneg fun p _ => mul_nonneg (hz p) (uniform_nonneg _ _)]
  push Not
  refine exists_congr fun p => and_congr_right fun hp => ?_
  rw [mul_ne_zero_iff, uniform_ne_zero_iff]
  exact and_iff_right (Finsupp.mem_support_iff.1 hp)

theorem mixture_single (c : P → NonemptyFinset W) (p : P) (w : W) :
    mixture c (Finsupp.single p 1) w = uniform (c p) w := by
  unfold mixture
  rw [Finsupp.sum_single_index (zero_mul _), one_mul]

theorem mixture_mapDomain (c : Q → NonemptyFinset W) (g : P → Q) (z : P →₀ ℝ) :
    mixture c (z.mapDomain g) = mixture (c ∘ g) z :=
  funext fun _ => Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

/-- The image of a mixture under an injective map. -/
theorem sum_filter_mixture [Fintype W] [DecidableEq W'] {f : W → W'} (hf : Function.Injective f)
    (c : P → NonemptyFinset W) (z : P →₀ ℝ) (w' : W') :
    ∑ w ∈ univ.filter (fun w => f w = w'), mixture c z w =
      mixture (fun p => image f (c p)) z w' := by
  by_cases h : ∃ w, f w = w'
  · obtain ⟨w, rfl⟩ := h
    have : univ.filter (fun u => f u = f w) = {w} := by ext; simp [hf.eq_iff]
    rw [this, sum_singleton]
    unfold mixture
    simp only [uniform_image_apply hf]
  · have : univ.filter (fun u => f u = w') = ∅ := by
      rw [filter_eq_empty_iff]
      exact fun u _ hu => h ⟨u, hu⟩
    rw [this, sum_empty]
    refine (sum_eq_zero fun p _ => ?_).symm
    change z p * uniform (image f (c p)) w' = 0
    rw [uniform_of_notMem, mul_zero]
    rw [coe_image, mem_image]
    exact fun ⟨u, _, hu⟩ => h ⟨u, hu⟩

/-- A mixture depends continuously on the point of a realization. -/
theorem continuous_mixture (K : AbstractSimplicialComplex P) (c : P → NonemptyFinset W) (w : W) :
    Continuous fun z : K.Realization => mixture c z.1 w := by
  refine continuous_iff_faceInclusion.2 fun σ => ?_
  have h : (fun z : K.Realization => mixture c z.1 w) ∘ faceInclusion K σ =
      fun x => ∑ p ∈ σ.1, x.1 p * uniform (c p) w := by
    funext x
    simp only [Function.comp_apply, faceInclusion_val]
    exact Finsupp.sum_of_support_subset _ (StandardSimplex.support_subset x) _
      fun _ _ => zero_mul _
  rw [h]
  refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ continuous_const
  exact (continuous_apply p).comp continuous_induced_dom

end Mixture

end NonemptyFinset

namespace ProductComplex

open NonemptyFinset

/-! ### The space of a complex of products of simplices -/

variable {V W : Type*} [Fintype W]

/-- The space of a complex `K` of products of simplices: the families `(x_v)` of probability vectors
on `W` for which there is a cell `η` of `K` such that `x_v` is a convex combination of elements
of `η v` for all `v`. -/
def pointSet (K : ProductComplex V W) : Set (V → W → ℝ) :=
  {x | (∀ v w, 0 ≤ x v w) ∧ (∀ v, ∑ w, x v w = 1) ∧ ∃ η ∈ K, ∀ v w, x v w ≠ 0 → w ∈ (η v).1}

variable {K : ProductComplex V W}

theorem mem_pointSet {x : V → W → ℝ} : x ∈ K.pointSet ↔
    (∀ v w, 0 ≤ x v w) ∧ (∀ v, ∑ w, x v w = 1) ∧ ∃ η ∈ K, ∀ v w, x v w ≠ 0 → w ∈ (η v).1 :=
  Iff.rfl

/-- The mixtures of the factors of the cells of a chain form a point. -/
theorem mixture_mem_pointSet (z : (orderComplex K).Realization) :
    (fun v => mixture (fun η : K => η.1 v) z.1) ∈ K.pointSet := by
  have h₀ := Realization.nonneg _ z
  obtain ⟨η, -, hη⟩ := exists_max_support_realization z
  refine ⟨fun v => mixture_nonneg _ h₀, fun v => ?_, η.1, η.2, fun v w hw => ?_⟩
  · exact (sum_mixture _ _).trans (Realization.sum_eq_one _ z)
  · obtain ⟨θ, hθ, hw⟩ := (mixture_ne_zero_iff h₀).1 hw
    exact hη θ hθ v hw

variable (K) in
/-- The map from the realization of the order complex of the cells of `K` to the space of `K`. It
sends the vertex `η` to the family of the barycenters of the simplices `η v`, and is affine on every
simplex. -/
def toPointSet : C((orderComplex K).Realization, K.pointSet) where
  toFun z := ⟨_, mixture_mem_pointSet z⟩
  continuous_toFun := (continuous_pi fun _ => continuous_pi fun w =>
    continuous_mixture _ _ w).subtype_mk _

@[simp] theorem coe_toPointSet (z : (orderComplex K).Realization) (v : V) :
    (toPointSet K z).1 v = mixture (fun η : K => η.1 v) z.1 := rfl

/-- The vertex `η` of the order complex goes to the barycenter of the cell `η`. -/
theorem toPointSet_vertex (η : K) (v : V) (w : W) :
    (toPointSet K (AbstractSimplicialComplex.vertex _ η)).1 v w = uniform (η.1 v) w := by
  rw [coe_toPointSet, vertex_val, mixture_single]

section Homeomorph

variable [Finite V]

omit [Finite V] in
open ProductChains in
/-- The weights of a mixture of uniform vectors are recovered from the marginals. -/
private theorem sum_marg_mul_uniform [Fintype V] [DecidableEq V] [DecidableEq (NonemptyFinset W)]
    (Z : (V → NonemptyFinset W) → ℝ) (v : V) (w : W) :
    ∑ A, marg Z v A * uniform A w = ∑ c, Z c * uniform (c v) w := by
  rw [← sum_fiberwise univ (fun c : V → NonemptyFinset W => c v)]
  refine sum_congr rfl fun A _ => ?_
  rw [marg, sum_mul]
  exact sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2]

omit [Finite V] in
private theorem mixture_eq_sum_mapDomain [Fintype V] [DecidableEq V] (z : K →₀ ℝ) (v : V) (w : W) :
    mixture (fun η : K => η.1 v) z w =
      ∑ c, z.mapDomain Subtype.val c * uniform (c v) w := by
  classical
  have h := congrFun (mixture_mapDomain (fun c : V → NonemptyFinset W => c v)
    (Subtype.val : K → V → NonemptyFinset W) z) w
  exact h.symm.trans (Finsupp.sum_fintype _ _ fun _ => zero_mul _)

omit [Finite V] in
private theorem isChain_supp_mapDomain [Fintype V] [DecidableEq V]
    (z : (orderComplex K).Realization) :
    IsChain (· ≤ ·)
      (supp (z.1.mapDomain (Subtype.val : K → V → NonemptyFinset W))  :
        Set (V → NonemptyFinset W)) := by
  classical
  intro c hc d hd hcd
  have (e) (he : e ∈ supp (z.1.mapDomain (Subtype.val : K → V → NonemptyFinset W))) :
      ∃ η ∈ z.1.support, η.1 = e := by
    have := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 (mem_supp.1 he))
    simpa using this
  obtain ⟨η, hη, rfl⟩ := this c hc
  obtain ⟨θ, hθ, rfl⟩ := this d hd
  exact (isChain_support_realization z) hη hθ fun h => hcd (congrArg _ h)

open ProductChains in
theorem toPointSet_injective : Function.Injective (toPointSet K) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro z z' h
  rcases isEmpty_or_nonempty V with hV | hV
  · have (y : (orderComplex K).Realization) (η : K) : y.1 η = 1 := by
      rw [← Realization.sum_eq_one _ y, Finsupp.sum_fintype _ _ fun _ => rfl,
        Fintype.sum_eq_single η fun θ hθ => (hθ (Subtype.ext (Subsingleton.elim _ _))).elim]
    exact Subtype.ext (Finsupp.ext fun η => (this z η).trans (this z' η).symm)
  let Z (y : (orderComplex K).Realization) : (V → NonemptyFinset W) → ℝ :=
    y.1.mapDomain Subtype.val
  have h₀ (y) (c) : 0 ≤ Z y c := by
    change 0 ≤ y.1.mapDomain Subtype.val c
    rw [Finsupp.mapDomain_apply]
    refine sum_nonneg fun η _ => ?_
    · change 0 ≤ Finsupp.single η.1 (y.1 η) c
      rw [Finsupp.single_apply]
      split_ifs
      exacts [Realization.nonneg _ y η, le_rfl]
  have h₁ (y) : ∑ c, Z y c = 1 := by
    rw [← Realization.sum_eq_one _ y]
    refine (Finsupp.sum_fintype _ (fun _ t => t) fun _ => rfl).symm.trans ?_
    exact Finsupp.sum_mapDomain_index (h := fun _ t => t) (fun _ => rfl) fun _ _ _ => rfl
  have hc (y : (orderComplex K).Realization) := isChain_supp_mapDomain y
  have hm : ∀ v, marg (Z z) v = marg (Z z') v := by
    intro v
    refine eq_of_sum_mul_uniform_eq (marg_nonneg (h₀ z) v) ((sum_marg _ v).trans (h₁ z)) ?_
      (marg_nonneg (h₀ z') v) ((sum_marg _ v).trans (h₁ z')) ?_ fun w => ?_
    · exact (isChain_supp_marg (h₀ z) (hc z) v).mono fun A hA => mem_coe.2 (mem_supp.2 hA)
    · exact (isChain_supp_marg (h₀ z') (hc z') v).mono fun A hA => mem_coe.2 (mem_supp.2 hA)
    · rw [sum_marg_mul_uniform, sum_marg_mul_uniform]
      have := congrFun (congrFun (congrArg Subtype.val h) v) w
      rw [coe_toPointSet, coe_toPointSet, mixture_eq_sum_mapDomain,
        mixture_eq_sum_mapDomain] at this
      exact this
  have hZ := eq_of_marg_eq (h₀ z) (h₀ z') (hc z) (hc z') hm
  exact Subtype.ext (Finsupp.mapDomain_injective Subtype.val_injective (DFunLike.coe_injective hZ))

open ProductChains in
theorem toPointSet_surjective : Function.Surjective (toPointSet K) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rintro ⟨x, hx₀, hx₁, θ, hθ, hx⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨AbstractSimplicialComplex.vertex _ ⟨θ, hθ⟩, Subtype.ext (funext fun v => isEmptyElim v)⟩
  choose m hm₀ hm₁ hmc hm using fun v => exists_sum_mul_uniform_eq (hx₀ v) (hx₁ v)
  have hmem (v : V) : m v ∈ Realization (chains (NonemptyFinset W)) :=
    ⟨hm₀ v, hm₁ v, AKS.supp_nonempty_of_sum (hm₁ v),
      (hmc v).mono fun A hA => mem_supp.1 (mem_coe.1 hA)⟩
  obtain ⟨Z, ⟨hZ₀, hZ₁, -, hZc⟩, hZ⟩ := exists_marg_eq hmem
  -- the support of `Z` consists of cells of `K`
  have hK (c) (hc : c ∈ supp Z) : c ∈ K := by
    refine K.lower (fun v w hw => ?_) hθ
    refine hx v w ?_
    have h₁ : c v ∈ supp (m v) := by
      rw [← hZ v]
      exact (mem_supp_marg hZ₀ v (c v)).2 ⟨c, hc, rfl⟩
    rw [← hm v w, Ne, sum_eq_zero_iff_of_nonneg fun A _ =>
      mul_nonneg (hm₀ v A) (uniform_nonneg A w)]
    intro h
    exact mul_ne_zero (mem_supp.1 h₁) (uniform_ne_zero_iff.2 hw) (h (c v) (mem_univ _))
  let z : K →₀ ℝ := Finsupp.equivFunOnFinite.symm fun η => Z η.1
  have hz : ⇑(z.mapDomain Subtype.val) = Z := by
    funext c
    by_cases hc : c ∈ K
    · exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective z ⟨c, hc⟩
    · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨η, h⟩ => hc (h ▸ η.2)]
      by_contra h
      exact hc (hK c (mem_supp.2 (Ne.symm h)))
  have hz₁ : z.sum (fun _ t => t) = 1 := by
    rw [← hZ₁, ← hz]
    refine Eq.trans ?_ (Finsupp.sum_fintype _ (fun _ t => t) fun _ => rfl)
    exact (Finsupp.sum_mapDomain_index (h := fun _ t => t) (fun _ => rfl) fun _ _ _ => rfl).symm
  refine ⟨orderComplexPoint z (fun η => hZ₀ η.1) hz₁ ?_, Subtype.ext ?_⟩
  · intro η hη θ' hθ' hne
    exact hZc (mem_coe.2 (mem_supp.2 (Finsupp.mem_support_iff.1 (mem_coe.1 hη))))
      (mem_coe.2 (mem_supp.2 (Finsupp.mem_support_iff.1 (mem_coe.1 hθ'))))
      fun h => hne (Subtype.ext h)
  · funext v w
    refine (mixture_eq_sum_mapDomain z v w).trans ?_
    rw [hz, ← sum_marg_mul_uniform, hZ, hm]

variable (K) in
/-- **The order complex of the cells is the space.** For finite `V` and `W`, the realization of the
order complex of the poset of cells of a complex `K` of products of simplices is homeomorphic to the
space of `K`. The homeomorphism sends the vertex `η` to the barycenter of the cell `η` and is affine
on every simplex. -/
def realizationHomeomorph : (orderComplex K).Realization ≃ₜ K.pointSet :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (toPointSet K) ⟨toPointSet_injective, toPointSet_surjective⟩)
    (toPointSet K).continuous

@[simp] theorem realizationHomeomorph_apply (z : (orderComplex K).Realization) :
    realizationHomeomorph K z = toPointSet K z := rfl

end Homeomorph

end ProductComplex

namespace HomComplex

open NonemptyFinset

variable {V V' W W' : Type} [Fintype W] [Fintype W'] {r : V → V → Prop} {r' : V' → V' → Prop}
  {s : W → W → Prop} {s' : W' → W' → Prop}

/-- The points of `Hom(r, s)` are the points of its complex of cells. -/
theorem homRelSet_eq_pointSet (r : V → V → Prop) (s : W → W → Prop) :
    homRelSet r s = (homCells r s).pointSet := Set.ext fun _ => mem_homRelSet_iff_exists_cell

namespace HomSp

/-! ### The homeomorphism for Hom complexes -/

variable (r s) in
/-- The map from the realization of the order complex of the cells of `Hom(r, s)` to the space
`Hom(r, s)`: the vertex `η` goes to the barycenter of the cell `η`, and the map is affine on every
simplex. -/
def ofRealization : C((orderComplex (HomCell r s)).Realization, HomSp r s) where
  toFun z := mk (fun v => mixture (fun η : HomCell r s => η.1 v) z.1)
    ((homRelSet_eq_pointSet r s).symm ▸ ProductComplex.mixture_mem_pointSet z)
  continuous_toFun := continuous_of_continuous_pt <| continuous_pi fun _ => continuous_pi fun w =>
    continuous_mixture _ _ w

@[simp] theorem pt_ofRealization (z : (orderComplex (HomCell r s)).Realization) (v : V) :
    (ofRealization r s z).pt v = mixture (fun η : HomCell r s => η.1 v) z.1 := rfl

theorem pt_ofRealization_vertex (η : HomCell r s) (v : V) (w : W) :
    (ofRealization r s (AbstractSimplicialComplex.vertex _ η)).pt v w = uniform (η.1 v) w := by
  rw [pt_ofRealization, vertex_val, mixture_single]

variable (r s) in
/-- **The two descriptions of `Hom(r, s)` as a space.** For finite `V` and `W` the realization of
the order complex of the poset of cells is homeomorphic to the space `HomSp r s` of families of
probability vectors. -/
def realizationHomeomorph [Finite V] : (orderComplex (HomCell r s)).Realization ≃ₜ HomSp r s :=
  (ProductComplex.realizationHomeomorph (homCells r s)).trans
    (Homeomorph.setCongr (homRelSet_eq_pointSet r s).symm)

@[simp] theorem realizationHomeomorph_apply [Finite V]
    (z : (orderComplex (HomCell r s)).Realization) :
    realizationHomeomorph r s z = ofRealization r s z := rfl

/-! ### Cells -/

theorem mem_cell_ofRealization {z : (orderComplex (HomCell r s)).Realization} {v : V} {w : W} :
    w ∈ ((ofRealization r s z).cell.1 v).1 ↔ ∃ η ∈ z.1.support, w ∈ (η.1 v).1 := by
  rw [mem_cell, pt_ofRealization, mixture_ne_zero_iff (Realization.nonneg _ z)]

/-- The cell of the image of `z` is the largest cell in the support of `z`. -/
theorem isGreatest_cell_ofRealization (z : (orderComplex (HomCell r s)).Realization) :
    IsGreatest (z.1.support : Set (HomCell r s)) (ofRealization r s z).cell := by
  obtain ⟨η, hη, hmax⟩ := exists_max_support_realization z
  have : (ofRealization r s z).cell = η := le_antisymm
    (fun v w hw => by
      obtain ⟨θ, hθ, hw⟩ := mem_cell_ofRealization.1 hw
      exact hmax θ hθ v hw)
    fun v w hw => mem_cell_ofRealization.2 ⟨η, hη, hw⟩
  rw [this]
  exact ⟨hη, fun θ hθ => hmax θ hθ⟩

/-- The closed cell of `η` corresponds to the order complex of the cells `θ ≤ η`. -/
theorem ofRealization_mem_closedCell_iff {z : (orderComplex (HomCell r s)).Realization}
    {η : HomCell r s} : ofRealization r s z ∈ closedCell η.1 ↔ ∀ θ ∈ z.1.support, θ ≤ η := by
  rw [mem_closedCell_iff]
  exact isLUB_le_iff (isGreatest_cell_ofRealization z).isLUB

/-- Two maps to `Hom(r, s)` are homotopic if the images of every point have the same cell. -/
theorem homotopic_of_cell_eq {X : Type*} [TopologicalSpace X] (f g : C(X, HomSp r s))
    (h : ∀ x, (f x).cell = (g x).cell) : f.Homotopic g := by
  refine homotopic_of_joined f g fun x a b hab u w hu hw => ?_
  have hc (v : V) (w : W) (hw : (f x).pt v w ≠ 0 ∨ (g x).pt v w ≠ 0) :
      w ∈ ((f x).cell.1 v).1 := by
    rcases hw with hw | hw
    · exact mem_cell.2 hw
    · rw [h x]
      exact mem_cell.2 hw
  exact (f x).cell.2 a b hab u (hc a u hu) w (hc b w hw)

/-! ### Naturality -/

/-- **Naturality in the first argument**: for a homomorphism `f : r → r'`, the map
`Hom(r', s) → Hom(r, s)` of spaces corresponds to the simplicial map of the order complexes induced
by the map of cells. -/
theorem ofRealization_comap [DecidableEq (HomCell r s)] (f : r →r r')
    (z : (orderComplex (HomCell r' s)).Realization) :
    ofRealization r s ((orderComplexMap (HomCell.comap f)).realizationMap z) =
      comap f (ofRealization r' s z) := by
  refine ext (funext fun v => ?_)
  rw [pt_ofRealization, realizationMap_orderComplexMap_val, mixture_mapDomain]
  rfl

/-- **Naturality in the second argument**: for an injective homomorphism `f : s → s'`, the map
`Hom(r, s) → Hom(r, s')` of spaces corresponds to the simplicial map of the order complexes induced
by the map of cells. -/
theorem ofRealization_map [DecidableEq W'] [DecidableEq (HomCell r s')] (f : s →r s')
    (hf : Function.Injective f) (z : (orderComplex (HomCell r s)).Realization) :
    ofRealization r s' ((orderComplexMap (HomCell.map f)).realizationMap z) =
      map f (ofRealization r s z) := by
  refine ext (funext fun v => funext fun w => ?_)
  rw [pt_ofRealization, realizationMap_orderComplexMap_val, mixture_mapDomain]
  exact (sum_filter_mixture hf _ _ w).symm

/-- For every homomorphism `f : s → s'`, the images of a point under the two ways around the
square have the same cell. -/
theorem cell_ofRealization_map [DecidableEq W'] [DecidableEq (HomCell r s')] (f : s →r s')
    (z : (orderComplex (HomCell r s)).Realization) :
    (ofRealization r s' ((orderComplexMap (HomCell.map f)).realizationMap z)).cell =
      (map f (ofRealization r s z)).cell := by
  rw [cell_map]
  have h₀ := Realization.nonneg _ z
  refine Subtype.ext <| funext fun v => Subtype.ext <| Finset.ext fun w' => ?_
  rw [mem_cell, pt_ofRealization, realizationMap_orderComplexMap_val, mixture_mapDomain,
    mixture_ne_zero_iff h₀, HomCell.map_apply, mem_image]
  simp only [Function.comp_apply, HomCell.map_apply, mem_image, mem_cell_ofRealization]
  constructor
  · rintro ⟨η, hη, w, hw, rfl⟩
    exact ⟨w, ⟨η, hη, hw⟩, rfl⟩
  · rintro ⟨w, ⟨η, hη, hw⟩, rfl⟩
    exact ⟨η, hη, w, hw, rfl⟩

/-- For every homomorphism `f : s → s'`, the map `Hom(r, s) → Hom(r, s')` of spaces and the
simplicial map of the order complexes induced by the map of cells correspond up to homotopy. -/
theorem ofRealization_map_homotopic [DecidableEq W'] [DecidableEq (HomCell r s')] (f : s →r s') :
    ((ofRealization r s').comp (orderComplexMap (HomCell.map f)).realizationMap).Homotopic
      ((map f).comp (ofRealization r s)) :=
  homotopic_of_cell_eq _ _ fun z => cell_ofRealization_map f z

/-- **Homomorphisms that identify vertices.** For the graph `T` with one vertex and the graphs with
`n` vertices and no edges, `Hom(T, G)` is a simplex. There is no choice of maps from the
realizations of the order complexes of the cells to the spaces `Hom(T, G)`, and so no choice of
homeomorphisms, for which the squares of all maps of vertices commute: the barycenter of a triangle
does not go to the midpoint of the edge if two vertices are identified. -/
theorem not_exists_natural_map : ¬ ∃ e : ∀ n : ℕ,
    (orderComplex (HomCell (⊥ : SimpleGraph Unit).Adj (⊥ : SimpleGraph (Fin n)).Adj)).Realization →
      HomSp (⊥ : SimpleGraph Unit).Adj (⊥ : SimpleGraph (Fin n)).Adj,
    ∀ (m n : ℕ) (f : (⊥ : SimpleGraph (Fin m)).Adj →r (⊥ : SimpleGraph (Fin n)).Adj)
      [DecidableEq (HomCell (⊥ : SimpleGraph Unit).Adj (⊥ : SimpleGraph (Fin n)).Adj)]
      (z : (orderComplex (HomCell (⊥ : SimpleGraph Unit).Adj
        (⊥ : SimpleGraph (Fin m)).Adj)).Realization),
      e n ((orderComplexMap (HomCell.map f)).realizationMap z) = map f (e m z) := by
  classical
  rintro ⟨e, he⟩
  let τ (n : ℕ) : HomCell (⊥ : SimpleGraph Unit).Adj (⊥ : SimpleGraph (Fin (n + 1))).Adj :=
    ⟨fun _ => ⟨univ, univ_nonempty⟩, fun _ _ h => h.elim⟩
  let y (n : ℕ) : Fin (n + 1) → ℝ := (e (n + 1) (AbstractSimplicialComplex.vertex _ (τ n))).pt ()
  have key (m n : ℕ) (f : Fin (m + 1) → Fin (n + 1)) (hf : Function.Surjective f) :
      y n = HomK.push f (y m) := by
    have h := he (m + 1) (n + 1) ⟨f, fun h => h.elim⟩ (AbstractSimplicialComplex.vertex _ (τ m))
    have hτ : HomCell.map (⟨f, fun h => h.elim⟩ : (⊥ : SimpleGraph (Fin (m + 1))).Adj →r
        (⊥ : SimpleGraph (Fin (n + 1))).Adj) (τ m) = τ n :=
      Subtype.ext <| funext fun _ => Subtype.ext (image_univ_of_surjective hf)
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex, orderComplexMap_apply,
      hτ] at h
    exact congrFun (congrArg pt h) ()
  have hsum (n : ℕ) : ∑ w, y n w = 1 := sum_pt _ _
  have hconst (n : ℕ) (a b : Fin (n + 1)) : y n a = y n b := by
    have h := congrFun (key n n (Equiv.swap a b) (Equiv.surjective _)) a
    rw [HomK.push, show univ.filter (fun w => Equiv.swap a b w = a) = {b} by
      ext w
      rw [mem_filter, mem_singleton, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      exact and_iff_right (mem_univ _), sum_singleton] at h
    exact h
  have h₂ := hsum 2
  have h₁ := hsum 1
  have h := congrFun (key 2 1 ![0, 0, 1] (by decide)) 1
  rw [HomK.push, show univ.filter (fun w : Fin 3 => (![0, 0, 1] : Fin 3 → Fin 2) w = 1) = {2} by
    decide, sum_singleton] at h
  rw [Fin.sum_univ_three, hconst 2 0 2, hconst 2 1 2] at h₂
  rw [Fin.sum_univ_two, hconst 1 0 1] at h₁
  linarith

end HomSp

end HomComplex

end TopComb
