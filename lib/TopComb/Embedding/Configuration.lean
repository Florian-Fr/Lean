module

public import TopComb.Embedding.Spaces
public import TopComb.Index.Products.HeightGE
public import TopComb.Index.Relations
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section

/-!
# The two-point configuration space and the height obstruction

`Config2 X` is the ordered configuration space `F₂(X) = {(x, y) | x ≠ y}` of
arXiv:2010.11996, Section 5, with the swap `(x, y) ↦ (y, x)` as action of `ℤˣ`.

* `not_coindexGE_emb_of_heightGE`: if `ht F₂(X) ≥ p` and `p`, `q` have disjoint binary digits,
  then `coind Emb_{p+q}(X, ℝ^{p+q}) < q`. The map `(x, y, z) ↦ F(x, z) - F(y, z)` built from an
  equivariant family of embeddings would contradict `hopf_heightGE`.
* `exists_sphere_config2`: a nonempty Hausdorff space locally homeomorphic to `ℝ^{p+1}` admits a
  `ℤ/2`-map `S^p → F₂(X)`: the inverse of a chart on a small round sphere. Hence
  `coind F₂(X) ≥ p` and `ht F₂(X) ≥ p` (`coindexGE_config2_of_chartedSpace`,
  `heightGE_config2_of_chartedSpace`).
-/

noncomputable section

open Topology

namespace TopComb.Embedding

open Examples

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The ordered configuration space of two distinct points. -/
def Config2 (X : Type*) : Type _ := Conf₂ X

namespace Config2

variable {X : Type*}

instance [TopologicalSpace X] : TopologicalSpace (Config2 X) :=
  inferInstanceAs (TopologicalSpace (Conf₂ X))

instance [TopologicalSpace X] [T2Space X] : T2Space (Config2 X) :=
  inferInstanceAs (T2Space (Conf₂ X))

/-- The swap of the two points. -/
def swap (z : Config2 X) : Config2 X := Conf₂.swap z

theorem swap_swap (z : Config2 X) : swap (swap z) = z := rfl

theorem continuous_swap [TopologicalSpace X] : Continuous (swap (X := X)) :=
  (_root_.continuous_swap.comp continuous_subtype_val).subtype_mk _

theorem swap_ne (z : Config2 X) : swap z ≠ z := by
  intro h
  have h1 := congrArg (fun w : Config2 X => (w : Conf₂ X).val.1) h
  exact z.property h1.symm

/-- The swap as action of `ℤˣ`. -/
instance : MulAction ℤˣ (Config2 X) := Z2.ofInvolution swap swap_swap

theorem neg_one_smul (z : Config2 X) : (-1 : ℤˣ) • z = swap z :=
  ite_eq_right (by decide)

instance [TopologicalSpace X] : ContinuousConstSMul ℤˣ (Config2 X) := ⟨fun g => by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact continuous_id
  · exact (continuous_swap (X := X)).congr fun z => (neg_one_smul z).symm⟩

instance : IsCancelSMul ℤˣ (Config2 X) :=
  ⟨fun g h z hz => by
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl
    · rfl
    · exact absurd hz.symm (swap_ne z)
    · exact absurd hz (swap_ne z)
    · rfl⟩

/-- The pair of points of a configuration. -/
def mk (x y : X) (h : x ≠ y) : Config2 X := (⟨(x, y), h⟩ : Conf₂ X)

/-- The first point. -/
def fst (z : Config2 X) : X := (z : Conf₂ X).val.1

/-- The second point. -/
def snd (z : Config2 X) : X := (z : Conf₂ X).val.2

theorem continuous_fst [TopologicalSpace X] : Continuous (fst (X := X)) :=
  _root_.continuous_fst.comp continuous_subtype_val

theorem continuous_snd [TopologicalSpace X] : Continuous (snd (X := X)) :=
  _root_.continuous_snd.comp continuous_subtype_val

theorem fst_ne_snd (z : Config2 X) : fst z ≠ snd z := (z : Conf₂ X).property

@[simp] theorem fst_swap (z : Config2 X) : fst (swap z) = snd z := rfl

@[simp] theorem snd_swap (z : Config2 X) : snd (swap z) = fst z := rfl

end Config2

/-- A map `e : S^p → X` with `e (-v) ≠ e v` gives an equivariant map `S^p → F₂(X)`,
`v ↦ (e v, e (-v))`. -/
theorem coindexGE_config2_of_sphere {X : Type*} [TopologicalSpace X] {p : ℕ}
    (e : C(Sphere p, X)) (hne : ∀ v, e v ≠ e (-v)) : Z2.CoindexGE (Config2 X) p := by
  refine ⟨⟨fun v => Config2.mk (e v) (e (-v)) (hne v), ?_⟩, fun v => ?_⟩
  · exact ((e.continuous.prodMk (e.continuous.comp continuous_neg)).subtype_mk _)
  · change Config2.mk (e (-v)) (e (- -v)) _ = Config2.swap (Config2.mk (e v) (e (-v)) _)
    simp only [neg_neg]
    rfl

/-- A nonempty space locally homeomorphic to `ℝ^{p+1}` contains a sphere `S^p`: the inverse of a
chart on a small round sphere around a chart point. Its antipodal points are distinct. -/
theorem exists_sphere_map_of_chartedSpace {X : Type*} [TopologicalSpace X] {p : ℕ}
    [ChartedSpace (E (p+1)) X] (x₀ : X) : ∃ e : C(Sphere p, X), ∀ v, e v ≠ e (-v) := by
  let c := chartAt (E (p+1)) x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c x₀) (mem_chart_target _ x₀)
  let a (v : Sphere p) : E (p+1) := c x₀ + (r/2) • (v : E (p+1))
  have ha : Continuous a := by fun_prop
  have hmem (v : Sphere p) : a v ∈ c.target := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [a, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    rw [show ‖(v : E (p+1))‖ = 1 from by simp]
    linarith
  refine ⟨⟨fun v => c.symm (a v), c.continuousOn_symm.comp_continuous ha hmem⟩, fun v h => ?_⟩
  have h2 : a v = a (-v) := by
    have := congrArg c h
    simp only [ContinuousMap.coe_mk] at this
    rwa [c.right_inv (hmem v), c.right_inv (hmem (-v))] at this
  have h3 : (r/2) • (v : E (p+1)) = (r/2) • (-(v : E (p+1))) := add_left_cancel h2
  have h4 : (v : E (p+1)) = -(v : E (p+1)) := smul_right_injective _ (half_pos hr).ne' h3
  have h5 : (v : E (p+1)) = 0 := by
    have : (2 : ℝ) • (v : E (p+1)) = 0 := by rw [two_smul]; nth_rw 2 [h4]; exact add_neg_cancel _
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have h6 : ‖(v : E (p+1))‖ = 1 := by simp
  rw [h5, norm_zero] at h6
  exact zero_ne_one h6

/-- A nonempty space locally homeomorphic to `ℝ^{p+1}` has `coind F₂(X) ≥ p`. -/
theorem coindexGE_config2_of_chartedSpace {X : Type*} [TopologicalSpace X] {p : ℕ}
    [ChartedSpace (E (p+1)) X] [Nonempty X] : Z2.CoindexGE (Config2 X) p := by
  obtain ⟨e, he⟩ := exists_sphere_map_of_chartedSpace (p := p) (Classical.arbitrary X)
  exact coindexGE_config2_of_sphere e he

/-- A nonempty Hausdorff space locally homeomorphic to `ℝ^{p+1}` has `ht F₂(X) ≥ p`. -/
theorem heightGE_config2_of_chartedSpace {X : Type} [TopologicalSpace X] [T2Space X] {p : ℕ}
    [ChartedSpace (E (p+1)) X] [Nonempty X] : Z2.HeightGE (Config2 X) p :=
  coindexGE_config2_of_chartedSpace.heightGE

/-- **The height obstruction.** If `ht F₂(X) ≥ p` and `p`, `q` have disjoint binary digits, there
is no equivariant family of embeddings `S^q → Emb_{p+q}(X, ℝ^{p+q})`. Lemma 5.2 of
arXiv:2010.11996. -/
theorem not_coindexGE_emb_of_heightGE {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    {p q : ℕ} (hht : Z2.HeightGE (Config2 X) p) (hbits : DisjointBits p q) :
    ¬ CoindexGE (embFlip X (p+q) (p+q)) q := by
  intro h
  obtain ⟨F, ho, he⟩ := coindexGE_emb_iff.mp h
  have hS : Z2.HeightGE (Sphere q) q := (Z2.coindexGE_sphere q).heightGE
  let G (w : Config2 X × Sphere q) : E (p+q) :=
    F (w.2, Config2.fst w.1) - F (w.2, Config2.snd w.1)
  have hG : Continuous G :=
    (F.continuous.comp (continuous_snd.prodMk (Config2.continuous_fst.comp continuous_fst))).sub
      (F.continuous.comp (continuous_snd.prodMk (Config2.continuous_snd.comp continuous_fst)))
  obtain ⟨⟨z, y⟩, hz⟩ := hopf_heightGE hht hS hbits G hG
    (fun z y => by
      simp only [G, Config2.neg_one_smul, Config2.fst_swap, Config2.snd_swap]
      abel)
    (fun z y => by
      simp only [G, TauCeti.Sphere.neg_one_smul, ho, flipFirst_all]
      abel)
  exact Config2.fst_ne_snd z ((he y).injective (sub_eq_zero.mp hz))

end TopComb.Embedding
