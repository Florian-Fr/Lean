module

public import TopComb.PseudosphereArrangements.BallPairs
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Spheres that consist of two balls

* `IsTopSphere.eq_of_subset`: a sphere that is contained in a sphere of the same dimension is equal
  to it.
* `IsBallPair.boundary_unique`: the boundary of a ball is determined by the ball.
* `IsBallPair.boundary_eq`: for a ball in a sphere of the same dimension it is the frontier.
* `isBallPair_of_union`: if a sphere of dimension `n` is the union of two closed subsets that are
  homeomorphic to the closed ball of dimension `n` and that meet in a sphere of dimension `n - 1`,
  then this sphere is the boundary of both balls.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

variable {X : Type*} [TopologicalSpace X] {C D B B' Z : Set X} {n : ℕ}

private theorem sq_eq_one (x : UnitSphere 0) : x.1 (0 : Fin 1) = 1 ∨ x.1 (0 : Fin 1) = -1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq] at h
  simp only [Nat.reduceAdd, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_one] at h
  have h1 : (x.1 (0 : Fin 1) - 1) * (x.1 (0 : Fin 1) + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

instance : Finite (UnitSphere 0) := by
  refine Finite.of_injective (fun x : UnitSphere 0 => SignType.sign (x.1 (0 : Fin 1)))
    fun x y hxy => ?_
  have h : x.1 (0 : Fin 1) = y.1 (0 : Fin 1) := by
    rcases sq_eq_one x with h1 | h1 <;> rcases sq_eq_one y with h2 | h2 <;> simp_all
  refine Subtype.ext (PiLp.ext fun k => ?_)
  rwa [show k = 0 from Subsingleton.elim (α := Fin 1) k 0]

private theorem surjective_of_injective {f : UnitSphere n → UnitSphere n} (hf : Continuous f)
    (h : Function.Injective f) : Function.Surjective f := by
  rcases n with _ | n
  · exact Finite.surjective_of_injective h
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1 + 1))) = n + 1 + 1) := ⟨by simp⟩
    have h1 : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :=
      isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
        norm_cast
        omega) 0 1
    have : PreconnectedSpace (UnitSphere (n + 1)) := isPreconnected_iff_preconnectedSpace.1 h1
    have : Nonempty (UnitSphere (n + 1)) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    exact Continuous.surjective_of_injective (E := EuclideanSpace ℝ (Fin (n + 1)))
      (F := EuclideanSpace ℝ (Fin (n + 1))) hf h rfl

/-- A sphere that is contained in a sphere of the same dimension is equal to it. -/
theorem IsTopSphere.eq_of_subset (h : IsTopSphere n C) (h' : IsTopSphere n D) (hCD : C ⊆ D) :
    C = D := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  refine hCD.antisymm fun x hx => ?_
  have h1 := surjective_of_injective (f := fun x => e'.symm ⟨e x, hCD (e x).2⟩) (by fun_prop)
    fun x y hxy => e.injective (Subtype.ext (congrArg (fun z : D => (z : X))
      (e'.symm.injective hxy)))
  obtain ⟨y, hy⟩ := h1 (e'.symm ⟨x, hx⟩)
  have h2 : (e y : X) = x := congrArg Subtype.val (e'.symm.injective hy)
  exact h2 ▸ (e y).2

/-- The boundary of a ball is determined by the ball. -/
theorem IsBallPair.boundary_unique (h : IsBallPair n C B) (h' : IsBallPair n C B') : B = B' := by
  obtain ⟨hB, e, he⟩ := h
  obtain ⟨hB', e', he'⟩ := h'
  have key : ∀ y : C, (y : X) ∈ B ↔ (y : X) ∈ B' := by
    intro y
    have h1 := (e.trans e'.symm).coe_apply_mem_interior_iff (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n)) rfl (e.symm y)
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, mem_ball_zero_iff] at h1
    have h2 := he (e.symm y)
    have h3 := he' (e'.symm y)
    rw [e.apply_symm_apply] at h2
    rw [e'.apply_symm_apply] at h3
    simp only [Homeomorph.trans_apply, e.apply_symm_apply] at h1
    have h4 := mem_closedBall_zero_iff.1 (e.symm y).2
    have h5 := mem_closedBall_zero_iff.1 (e'.symm y).2
    rw [h2, h3]
    constructor
    · exact fun h => h5.antisymm (not_lt.1 fun h6 => (h1.1 h6).ne h)
    · exact fun h => h4.antisymm (not_lt.1 fun h6 => (h1.2 h6).ne h)
  ext y
  exact ⟨fun hy => (key ⟨y, hB hy⟩).1 hy, fun hy => (key ⟨y, hB' hy⟩).2 hy⟩

/-- The boundary of a ball in a sphere of the same dimension is its frontier. -/
theorem IsBallPair.boundary_eq [T2Space X] (h : IsBallPair n C B) (hZ : IsTopSphere n Z)
    (hCZ : C ⊆ Z) : B = C ∩ closure (Z \ C) :=
  h.boundary_unique (isBallPair_of_homeomorph hZ hCZ h.2.choose)

/-- **A sphere that consists of two balls.** Let the sphere `Z` of dimension `n` be the union of the
closed sets `C` and `D`, where `C` is homeomorphic to the closed ball of dimension `n`. If `C ∩ D`
is a sphere of dimension `n - 1`, or empty for `n = 0`, then it is the boundary of `C`. -/
theorem isBallPair_of_union [T2Space X] (hZ : IsTopSphere n Z) (hCD : C ∪ D = Z) (hD : IsClosed D)
    (e : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ C)
    (hB : (n = 0 ∧ C ∩ D = ∅) ∨ ∃ i, n = i + 1 ∧ IsTopSphere i (C ∩ D)) :
    IsBallPair n C (C ∩ D) := by
  have h := isBallPair_of_homeomorph hZ (hCD ▸ subset_union_left) e
  have h1 : C ∩ closure (Z \ C) ⊆ C ∩ D := by
    refine inter_subset_inter_right C (closure_minimal ?_ hD)
    rw [← hCD, union_sdiff_left]
    exact sdiff_subset
  rcases hB with ⟨-, h0⟩ | ⟨i, rfl, hi⟩
  · rw [h0] at h1 ⊢
    rwa [subset_empty_iff.1 h1] at h
  · rwa [h.isTopSphere.eq_of_subset hi h1] at h

/-- The complement of a point in a sphere of dimension zero. -/
theorem IsBallPair.sdiff_of_isTopSphere_zero [T2Space X] (h : IsBallPair 0 C B)
    (hZ : IsTopSphere 0 Z) (hCZ : C ⊆ Z) : IsBallPair 0 (Z \ C) ∅ := by
  obtain ⟨p, hp⟩ := h.nonempty
  have hC : ∀ x ∈ C, x = p := by
    obtain ⟨-, e, -⟩ := h
    intro x hx
    have h1 : e.symm ⟨x, hx⟩ = e.symm ⟨p, hp⟩ :=
      Subtype.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
    exact congrArg Subtype.val (e.symm.injective h1)
  classical
  obtain ⟨e⟩ := hZ
  let g : X → SignType := fun x =>
    if hx : x ∈ Z then SignType.sign ((e.symm ⟨x, hx⟩).1 (Fin.last 0)) else 0
  have hg : IsCut 0 Z g := ⟨e, fun x => by simp [g]⟩
  have h0 : ∀ x ∈ Z, g x ≠ 0 := fun x hx hx0 => by
    have := hg.zeros_eq_empty.subset ⟨hx, hx0⟩
    exact this
  have hinj : ∀ x ∈ Z, ∀ y ∈ Z, g x = g y → x = y := by
    intro x hx y hy hxy
    have hs := h0 x hx
    obtain ⟨-, e₁, -⟩ := hg.isBallPair hs
    have h1 : e₁.symm ⟨x, hx, Or.inr rfl⟩ = e₁.symm ⟨y, hy, Or.inr hxy.symm⟩ :=
      Subtype.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
    exact congrArg Subtype.val (e₁.symm.injective h1)
  have hpZ := hCZ hp
  have h2 : IsBallPair 0 _ _ := hg.isBallPair (s := -g p)
    fun h' => h0 p hpZ (SignType.neg_eq_zero_iff.1 h')
  rw [hg.zeros_eq_empty] at h2
  convert h2 using 1
  have aux : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a ≠ b → a = -b := by decide
  have aux' : ∀ b : SignType, b ≠ 0 → ¬(b = 0 ∨ b = -b) := by decide
  ext x
  constructor
  · rintro ⟨hx, hxC⟩
    exact ⟨hx, Or.inr (aux _ _ (h0 x hx) (h0 p hpZ) fun h3 => hxC (hinj x hx p hpZ h3 ▸ hp))⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨hx, fun hxC => ?_⟩
    rw [hC x hxC] at hx'
    exact aux' _ (h0 p hpZ) hx'

end TopComb.PseudosphereArrangements
