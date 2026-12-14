module

public import SignRank.Defs
public import TopComb.Index.Subdivision
public import TopologicalFLM.FacetAction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

@[expose] public section

/-!
# The sign complex as an abstract simplicial complex

The sign complex `S(A)` of a partial sign matrix as a Mathlib `AbstractSimplicialComplex` on its
vertices, the signed columns hit by some signed row (`Vert A`), with the free simplicial
involution `j^± ↦ j^∓` (`flipMap A`, and `signInvolution A` in the form of arXiv:2609.10402).

* `realizationOfPoints`: the barycentric realization `Sign.points A` maps continuously and
  equivariantly into the realization of `signComplex A`.
* `indexLE_neg_of_flipMap`: hence an index bound for the realization of `signComplex A` is one
  for `Sign.neg A`.
-/

noncomputable section
open Set Finset

namespace SignRank
open TopComb TopologicalFLM Signed

variable {I J : Type*}

theorem hit_flip_right (A : I → J → ℝ) (a : Label I) (x : Label J) :
    Sign.hit A a (flip J x) ↔ Sign.hit A (flip I a) x := by
  rw [← Sign.hit_flip A (flip I a) x, twice]

/-- No signed row hits both `x` and its negative. -/
theorem not_hit_flip {A : I → J → ℝ} {a : Label I} {x : Label J} (h : Sign.hit A a x) :
    ¬ Sign.hit A a (flip J x) := by
  intro h'
  unfold Sign.hit at h h'
  rw [Sign.val_flip, h] at h'
  norm_num at h'

/-- The vertices of `S(A)`: the signed columns hit by some signed row. -/
abbrev Vert (A : I → J → ℝ) : Type _ := {x : Label J // ∃ a : Label I, Sign.hit A a x}

instance [Finite J] (A : I → J → ℝ) : Finite (Vert A) := Subtype.finite

/-- The sign complex `S(A)` as an abstract simplicial complex on its vertices: the nonempty sets
of vertices hit by one signed row. -/
def signComplex (A : I → J → ℝ) : AbstractSimplicialComplex (Vert A) where
  faces := {σ | σ.Nonempty ∧ ∃ a : Label I, ∀ x ∈ σ, Sign.hit A a x.1}
  isRelLowerSet_faces := fun {_} ⟨_, a, ha⟩ =>
    ⟨‹_›, fun _ hτ hτne => ⟨hτne, a, fun x hx => ha x (hτ hx)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, v.2.choose, fun x hx => by
    rw [Finset.mem_singleton.mp hx]
    exact v.2.choose_spec⟩

theorem mem_signComplex {A : I → J → ℝ} {σ : Finset (Vert A)} :
    σ ∈ signComplex A ↔ σ.Nonempty ∧ ∃ a : Label I, ∀ x ∈ σ, Sign.hit A a x.1 := Iff.rfl

/-- The vertex involution `j^± ↦ j^∓`. -/
def vflip (A : I → J → ℝ) (x : Vert A) : Vert A :=
  ⟨flip J x.1, flip I x.2.choose, (Sign.hit_flip A _ _).mpr x.2.choose_spec⟩

@[simp] theorem vflip_val (A : I → J → ℝ) (x : Vert A) : (vflip A x).1 = flip J x.1 := rfl

theorem vflip_vflip (A : I → J → ℝ) (x : Vert A) : vflip A (vflip A x) = x :=
  Subtype.ext (twice x.1)

theorem vflip_injective (A : I → J → ℝ) : Function.Injective (vflip A) :=
  Function.LeftInverse.injective (vflip_vflip A)

theorem image_vflip_mem [DecidableEq J] {A : I → J → ℝ} {σ : Finset (Vert A)}
    (h : σ ∈ signComplex A) : σ.image (vflip A) ∈ signComplex A := by
  obtain ⟨hne, a, ha⟩ := h
  refine ⟨hne.image _, flip I a, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact (Sign.hit_flip A a y.1).mpr (ha y hy)

/-- The free involution of `S(A)` as a simplicial map. -/
def flipMap [DecidableEq J] (A : I → J → ℝ) :
    PreAbstractSimplicialComplex.SimplicialMap (signComplex A).toPreAbstractSimplicialComplex
      (signComplex A).toPreAbstractSimplicialComplex where
  toFun := vflip A
  map_face' _ h := image_vflip_mem h

@[simp] theorem flipMap_apply [DecidableEq J] (A : I → J → ℝ) (x : Vert A) :
    flipMap A x = vflip A x := rfl

/-- The action is free: no face contains a vertex and its negative. -/
theorem vflip_not_mem {A : I → J → ℝ} {σ : Finset (Vert A)} (h : σ ∈ signComplex A)
    {v : Vert A} (hv : v ∈ σ) : vflip A v ∉ σ := by
  obtain ⟨-, a, ha⟩ := h
  exact fun h' => not_hit_flip (ha v hv) (ha _ h')

/-- `S(A)` with its free involution, as a free simplicial involution in the sense of
arXiv:2609.10402. -/
def signInvolution {I J : Type} [DecidableEq J] (A : I → J → ℝ) :
    Algorithms.Involution (signComplex A) where
  s := ⟨vflip A, vflip A, vflip_vflip A, vflip_vflip A⟩
  ss := vflip_vflip A
  simplicial _ h := image_vflip_mem h
  noPair _ h _ hv := vflip_not_mem h hv

theorem signInvolution_map {I J : Type} [DecidableEq J] (A : I → J → ℝ) :
    (signInvolution A).map = (flipMap A).realizationMap := rfl

/-! ### From the realization to barycentric coordinates -/

section Bridge

variable [Fintype J]

/-- A point of `Sign.points A` is a point of the realization of `signComplex A`, written in
barycentric coordinates. -/
theorem points_mem_range (A : I → J → ℝ) (p : Sign.points A) :
    (fun v : Vert A => p.1 v.1) ∈
      range fun x : (signComplex A).Realization => (x.1 : Vert A → ℝ) := by
  classical
  have : Fintype (Vert A) := Fintype.ofFinite _
  obtain ⟨⟨hp0, hp1⟩, a, ha⟩ := p.2
  have hsum : ∑ v : Vert A, p.1 v.1 = 1 := by
    rw [← hp1, ← Finset.sum_subtype (univ.filter fun x => ∃ a : Label I, Sign.hit A a x)
      (fun x => by simp) (fun x => p.1 x)]
    exact Finset.sum_filter_of_ne fun x _ hx => ⟨a, ha x hx⟩
  let σ : Finset (Vert A) := univ.filter fun v => p.1 v.1 ≠ 0
  have hne : σ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    simp only [Finset.mem_univ, true_implies, not_not] at h
    simp [h] at hsum
  have hσ : σ ∈ signComplex A := ⟨hne, a, fun v hv => ha v.1 (Finset.mem_filter.mp hv).2⟩
  let y : Vert A →₀ ℝ := Finsupp.equivFunOnFinite.symm fun v => p.1 v.1
  have hy : y ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set (Vert A))) := by
    rw [AbstractSimplicialComplex.mem_standardSimplex_iff]
    refine ⟨fun v => hp0 v.1, ?_, fun v hv => ?_⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hsum
    · simpa [σ, y] using hv
  refine ⟨AbstractSimplicialComplex.faceInclusion _ ⟨σ, hσ⟩
    ⟨y, by simpa only [Finset.coe_image] using hy⟩, ?_⟩
  ext v
  simp [y]

theorem finite_faces_signComplex (A : I → J → ℝ) : (signComplex A).faces.Finite :=
  Set.toFinite _

/-- The barycentric realization `Sign.points A` mapped into the realization of `signComplex A`
(a homeomorphism onto it). -/
def realizationOfPoints (A : I → J → ℝ) : C(Sign.points A, (signComplex A).Realization) :=
  ⟨fun p => ((signComplex A).realizationHomeomorphRange (finite_faces_signComplex A)).symm
      ⟨_, points_mem_range A p⟩,
    ((signComplex A).realizationHomeomorphRange (finite_faces_signComplex A)).symm.continuous.comp
      ((continuous_pi fun v => (continuous_apply v.1).comp continuous_subtype_val).subtype_mk _)⟩

theorem realizationOfPoints_apply (A : I → J → ℝ) (p : Sign.points A) (v : Vert A) :
    (realizationOfPoints A p).1 v = p.1 v.1 :=
  congrFun (AbstractSimplicialComplex.coe_realizationHomeomorphRange_symm_apply _ _ _) v

theorem realizationOfPoints_neg [DecidableEq J] (A : I → J → ℝ) (p : Sign.points A) :
    realizationOfPoints A (Sign.neg A p) =
      (flipMap A).realizationMap (realizationOfPoints A p) := by
  apply Subtype.ext
  ext v
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, realizationOfPoints_apply]
  have h := Finsupp.mapDomain_apply_of_injective (vflip_injective A)
    (realizationOfPoints A p).1 (vflip A v)
  rw [vflip_vflip] at h
  change _ = Finsupp.mapDomain (vflip A) _ v
  rw [h, realizationOfPoints_apply]
  rfl

/-- An index bound for the realization of `signComplex A` with its free involution is one for the
sign complex `Sign.points A`. -/
theorem indexLE_neg_of_flipMap [DecidableEq J] {A : I → J → ℝ} {d : ℕ}
    (h : IndexLE (flipMap A).realizationMap d) : IndexLE (Sign.neg A) d :=
  h.pullback (realizationOfPoints A) (realizationOfPoints_neg A)

end Bridge

end SignRank
